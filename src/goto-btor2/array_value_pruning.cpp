// SPDX-License-Identifier: BSD-4-Clause
// SPDX-FileCopyrightText: 2026 C2BTOR contributors
#include "array_value_pruning.h"

#include <util/arith_tools.h>
#include <util/bitvector_types.h>
#include <util/namespace.h>
#include <util/replace_expr.h>
#include <util/simplify_expr.h>
#include <util/std_expr.h>
#include <util/symbol.h>

#include <goto-programs/goto_program.h>

#include "pre_state_optimization.h"

#include <algorithm>
#include <deque>
#include <iterator>
#include <map>
#include <optional>
#include <set>
#include <string>
#include <unordered_map>
#include <vector>

namespace
{
using instructiont = goto_programt::instructiont;
struct intervalt
{
  mp_integer lo, hi;
};
using envt = std::map<irep_idt, intervalt>;
using factst = std::map<irep_idt, exprt>;

bool integer(const typet &t)
{
  return (t.id() == ID_signedbv || t.id() == ID_unsignedbv) &&
         !t.get_bool(ID_C_volatile) && !t.get_bool(ID_C_atomic);
}
bool fits(const intervalt &v, const typet &t)
{
  return integer(t) && v.lo >= to_integer_bitvector_type(t).smallest() &&
         v.hi <= to_integer_bitvector_type(t).largest();
}
std::optional<intervalt> evaluate(const exprt &e, const envt &env)
{
  if(!integer(e.type()))
    return {};
  if(e.id() == ID_constant)
  {
    mp_integer v;
    if(!to_integer(to_constant_expr(e), v))
      return intervalt{v, v};
    return {};
  }
  if(e.id() == ID_symbol)
  {
    const auto f = env.find(to_symbol_expr(e).get_identifier());
    return f != env.end() && fits(f->second, e.type())
             ? std::optional<intervalt>(f->second)
             : std::nullopt;
  }
  if(
    e.operands().size() == 1 &&
    (e.id() == ID_typecast || e.id() == ID_unary_minus))
  {
    auto v = evaluate(e.operands()[0], env);
    if(v && e.id() == ID_unary_minus)
      *v = {-v->hi, -v->lo};
    return v && fits(*v, e.type()) ? v : std::nullopt;
  }
  if(
    e.operands().size() < 2 ||
    (e.id() != ID_plus && e.id() != ID_minus && e.id() != ID_mult))
    return {};
  auto v = evaluate(e.operands()[0], env);
  if(!v)
    return {};
  for(std::size_t i = 1; i < e.operands().size(); ++i)
  {
    const auto r = evaluate(e.operands()[i], env);
    if(!r)
      return {};
    if(e.id() == ID_plus)
      *v = {v->lo + r->lo, v->hi + r->hi};
    else if(e.id() == ID_minus)
      *v = {v->lo - r->hi, v->hi - r->lo};
    else
    {
      const std::vector<mp_integer> p{
        v->lo * r->lo, v->lo * r->hi, v->hi * r->lo, v->hi * r->hi};
      const auto b = std::minmax_element(p.begin(), p.end());
      *v = {*b.first, *b.second};
    }
    if(!fits(*v, e.type()))
      return {};
  }
  return v;
}
bool harmless(const instructiont &i)
{
  return i.is_skip() || i.is_location();
}
bool contains(const exprt &e, const irep_idt &id)
{
  if(e.id() == ID_symbol && to_symbol_expr(e).get_identifier() == id)
    return true;
  return std::any_of(
    e.operands().begin(),
    e.operands().end(),
    [&](const exprt &x) { return contains(x, id); });
}
irep_idt root(const exprt &e)
{
  const exprt *p = &e;
  while(p->id() == ID_index)
    p = &to_index_expr(*p).array();
  return p->id() == ID_symbol ? to_symbol_expr(*p).get_identifier()
                              : irep_idt{};
}
struct arrayt
{
  symbol_exprt symbol;
  mp_integer length;
  // For a symbolic extent the formula is conditional on extent_symbol>0.
  // Reads are then rewritten only inside a matching 0<=counter<extent loop.
  irep_idt extent_symbol;
};
struct loopt
{
  std::size_t init, head, back, step;
  symbol_exprt counter;
  mp_integer initial, last;
  irep_idt extent_symbol;
};
struct summaryt
{
  std::size_t head, exit, store;
  irep_idt destination;
  exprt index;
  exprt value;
  exprt inverse;
  loopt loop;
  std::set<irep_idt> parameters;
  std::set<irep_idt> destinations;
  std::set<irep_idt> scalar_effects;
};

// The index cast must preserve every possible nonnegative loop value.
bool same_counter(
  const exprt &e,
  const symbol_exprt &counter,
  const mp_integer &maximum)
{
  if(!fits({0, maximum}, e.type()))
    return false;
  if(e == counter)
    return true;
  return e.id() == ID_typecast && e.operands().size() == 1 &&
         same_counter(e.operands()[0], counter, maximum);
}
bool in_bounds(
  const exprt &index,
  const arrayt &array,
  const envt &env,
  const std::vector<const loopt *> &active)
{
  if(array.extent_symbol.empty())
  {
    const auto range = evaluate(index, env);
    return range && range->lo >= 0 && range->hi < array.length;
  }
  for(const auto loop : active)
    if(
      loop->extent_symbol == array.extent_symbol && loop->initial == 0 &&
      same_counter(index, loop->counter, loop->last))
      return true;
  return false;
}

// Copy aliases of an immutable scalar are useful for compiler-created VLA
// dimension snapshots. Every followed assignment must dominate the use and
// its source must retain the same value/lifetime until that use. Casts are
// accepted only on the nonnegative part of the source domain. Negative bounds
// therefore never establish an unconditional whole-array value.
struct bound_resolvert
{
  const std::vector<goto_programt::targett> &order;
  const std::vector<std::set<std::size_t>> &dominators;
  const std::map<irep_idt, std::vector<std::size_t>> &definitions;
  const std::set<irep_idt> &addressed;
  const std::set<irep_idt> &reentered_symbols;

  bool unchanged(const irep_idt &id, std::size_t first, std::size_t last) const
  {
    for(std::size_t i = first + 1; i <= last; ++i)
    {
      const auto &ins = *order[i];
      if(
        (ins.is_assign() && root(ins.assign_lhs()) == id) ||
        (ins.is_decl() && ins.decl_symbol().get_identifier() == id) ||
        (ins.is_dead() && ins.dead_symbol().get_identifier() == id))
        return false;
    }
    return true;
  }
  std::optional<symbol_exprt> resolve(
    const exprt &e,
    std::size_t at,
    unsigned depth = 0,
    bool positive_only = true) const
  {
    if(depth > 16 || !integer(e.type()))
      return {};
    const exprt *leaf = &e;
    std::vector<typet> conversions;
    while(leaf->id() == ID_typecast && leaf->operands().size() == 1)
    {
      conversions.push_back(leaf->type());
      leaf = &leaf->operands()[0];
    }
    if(leaf->id() != ID_symbol || !integer(leaf->type()))
      return {};
    auto symbol = to_symbol_expr(*leaf);
    if(
      addressed.count(symbol.get_identifier()) ||
      reentered_symbols.count(symbol.get_identifier()))
      return {};
    const auto definition = definitions.find(symbol.get_identifier());
    if(definition != definitions.end() && definition->second.size() == 1)
    {
      const auto where = definition->second.front();
      if(where < at && dominators[at].count(where))
      {
        const auto source =
          resolve(order[where]->assign_rhs(), where, depth + 1, positive_only);
        if(source && unchanged(source->get_identifier(), where, at))
        {
          conversions.push_back(symbol.type());
          symbol = *source;
        }
      }
    }
    const auto maximum = to_integer_bitvector_type(symbol.type()).largest();
    if(maximum <= 0 || maximum > 2147483647)
      return {};
    const auto minimum =
      positive_only ? mp_integer(0)
                    : to_integer_bitvector_type(symbol.type()).smallest();
    for(const auto &type : conversions)
      if(!fits({minimum, maximum}, type))
        return {};
    return symbol;
  }
};

// Polynomial normalization uses only same-width BV ring identities. It never
// moves arithmetic across a narrowing/widening cast or compares mathematical
// integers in place of machine integers. Degree/term limits bound expansion.
using polynomialt = std::map<unsigned, mp_integer>;
std::optional<polynomialt>
polynomial(const exprt &e, const typet &type, const symbol_exprt &index_symbol)
{
  if(e.type() != type || !integer(type))
    return {};
  if(
    e == index_symbol || (e.id() == ID_typecast && e.operands().size() == 1 &&
                          e.operands()[0] == index_symbol))
    return polynomialt{{1, 1}};
  if(e.id() == ID_constant)
  {
    mp_integer v;
    if(!to_integer(to_constant_expr(e), v))
      return polynomialt{{0, v}};
    return {};
  }
  if(e.id() == ID_unary_minus && e.operands().size() == 1)
  {
    auto p = polynomial(e.operands()[0], type, index_symbol);
    if(p)
      for(auto &term : *p)
        term.second = -term.second;
    return p;
  }
  if(
    e.operands().size() < 2 ||
    (e.id() != ID_plus && e.id() != ID_minus && e.id() != ID_mult))
    return {};
  auto p = polynomial(e.operands()[0], type, index_symbol);
  if(!p)
    return {};
  for(std::size_t i = 1; i < e.operands().size(); ++i)
  {
    const auto q = polynomial(e.operands()[i], type, index_symbol);
    if(!q)
      return {};
    if(e.id() == ID_mult)
    {
      polynomialt product;
      for(const auto &x : *p)
        for(const auto &y : *q)
        {
          if(x.first + y.first > 8)
            return {};
          product[x.first + y.first] += x.second * y.second;
        }
      p = std::move(product);
    }
    else
      for(const auto &x : *q)
        (*p)[x.first] += (e.id() == ID_minus ? -x.second : x.second);
    if(p->size() > 16)
      return {};
  }
  return p;
}
exprt normalize(exprt e, const namespacet &ns, const symbol_exprt &index_symbol)
{
  e = simplify_expr(e, ns);
  const auto p = polynomial(e, e.type(), index_symbol);
  if(!p)
    return e;
  exprt result = from_integer(0, e.type());
  for(const auto &term : *p)
  {
    auto coefficient = from_integer(term.second, e.type());
    if(coefficient.is_zero())
      continue;
    exprt monomial = from_integer(1, e.type());
    for(unsigned i = 0; i < term.first; ++i)
      monomial = mult_exprt(
        monomial, simplify_expr(typecast_exprt(index_symbol, e.type()), ns));
    result = plus_exprt(result, mult_exprt(coefficient, monomial));
  }
  return simplify_expr(result, ns);
}
std::size_t nodes(const exprt &e)
{
  std::size_t n = 1;
  for(const auto &o : e.operands())
  {
    n += nodes(o);
    if(n > 512)
      break;
  }
  return n;
}
exprt substitute_index(
  exprt value,
  const exprt &index,
  const namespacet &ns,
  const symbol_exprt &index_symbol)
{
  replace_expr(
    index_symbol,
    simplify_expr(typecast_exprt(index, index_symbol.type()), ns),
    value);
  return simplify_expr(value, ns);
}

std::optional<exprt> resolve_value(
  const exprt &e,
  const summaryt &s,
  const factst &facts,
  const envt &constants,
  const std::map<irep_idt, arrayt> &arrays,
  const namespacet &ns,
  const symbol_exprt &index_symbol)
{
  if(!integer(e.type()))
    return {};
  if(e.id() == ID_constant)
    return e;
  if(e.id() == ID_symbol)
  {
    const auto id = to_symbol_expr(e).get_identifier();
    if(id == s.loop.counter.get_identifier())
      return e;
    const auto c = constants.find(id);
    if(c != constants.end() && c->second.lo == c->second.hi)
      return from_integer(c->second.lo, e.type());
    if(s.parameters.count(id))
      return e;
    return {};
  }
  if(e.id() == ID_index && to_index_expr(e).array().id() == ID_symbol)
  {
    const auto &read = to_index_expr(e);
    const auto id = root(e);
    const auto f = facts.find(id);
    if(f == facts.end() || !arrays.count(id))
      return {};
    if(s.destinations.count(id) && id != s.destination)
      return {};
    auto body = constants;
    body[s.loop.counter.get_identifier()] = {s.loop.initial, s.loop.last};
    if(!in_bounds(read.index(), arrays.at(id), body, {&s.loop}))
      return {};
    // A source with unknown contents can still supply its existing Array
    // value as a state parameter. Keep the indexed read itself: the ordinary
    // backend retains the source's complete access guards. This is not a new
    // independent sample, nor an assumption about the array's contents.
    exprt value = e;
    if(f->second.is_nil())
    {
      if(s.destinations.count(id))
        return {};
    }
    else
    {
      // Before its unique write this destination cell still has its entry
      // value; a different cell may contain an earlier iteration's update.
      if(
        id == s.destination &&
        simplify_expr(read.index(), ns) != simplify_expr(s.index, ns))
        return {};
      const auto index = same_counter(read.index(), s.loop.counter, s.loop.last)
                           ? exprt(s.loop.counter)
                           : read.index();
      value = substitute_index(f->second, index, ns, index_symbol);
    }
    // Indirect cycles are as unsafe as direct self reads: if a prior source
    // formula refers to a destination changed by this loop, its old value
    // cannot be represented by the destination's new state.
    for(const auto &destination : s.destinations)
      if(contains(value, destination))
        return {};
    return value;
  }
  if(
    e.id() != ID_plus && e.id() != ID_minus && e.id() != ID_mult &&
    e.id() != ID_unary_minus && e.id() != ID_typecast)
    return {};
  exprt result = e;
  for(auto &o : result.operands())
  {
    const auto v =
      resolve_value(o, s, facts, constants, arrays, ns, index_symbol);
    if(!v)
      return {};
    o = *v;
  }
  return result;
}

// Pure straight-line scalar bindings are expanded in execution order. A
// DECL without a preceding assignment remains unknown, and no nondet/call or
// other side effect is duplicated by substitution.
std::optional<exprt> expand_temporaries(const exprt &e, const factst &bindings)
{
  if(!integer(e.type()))
    return {};
  if(e.id() == ID_constant)
    return e;
  if(e.id() == ID_symbol)
  {
    const auto found = bindings.find(to_symbol_expr(e).get_identifier());
    if(found == bindings.end())
      return e;
    return found->second.is_nil() ? std::nullopt
                                  : std::optional<exprt>(found->second);
  }
  if(e.id() == ID_index && to_index_expr(e).array().id() == ID_symbol)
  {
    const auto index = expand_temporaries(to_index_expr(e).index(), bindings);
    if(!index)
      return {};
    return index_exprt(to_index_expr(e).array(), *index);
  }
  if(
    e.id() != ID_plus && e.id() != ID_minus && e.id() != ID_mult &&
    e.id() != ID_unary_minus && e.id() != ID_typecast)
    return {};
  exprt result = e;
  for(auto &operand : result.operands())
  {
    const auto expanded = expand_temporaries(operand, bindings);
    if(!expanded)
      return {};
    operand = *expanded;
  }
  return nodes(result) <= 512 ? std::optional<exprt>(result) : std::nullopt;
}

factst meet(const factst &a, const factst &b)
{
  factst result;
  for(const auto &f : a)
  {
    const auto other = b.find(f.first);
    if(other != b.end())
      result.emplace(
        f.first, other->second == f.second ? f.second : exprt(nil_exprt()));
  }
  return result;
}
void invalidate_dependencies(const irep_idt &id, factst &facts)
{
  for(auto &fact : facts)
    if(!fact.second.is_nil() && contains(fact.second, id))
      fact.second = nil_exprt();
}
void transfer(
  const instructiont &ins,
  factst &facts,
  const std::map<irep_idt, arrayt> &arrays,
  const symbol_exprt &index_symbol)
{
  if(ins.is_decl())
  {
    const auto id = ins.decl_symbol().get_identifier();
    invalidate_dependencies(id, facts);
    if(arrays.count(id))
      facts[id] = nil_exprt();
    else
      facts.erase(id);
  }
  else if(ins.is_dead())
  {
    const auto id = ins.dead_symbol().get_identifier();
    invalidate_dependencies(id, facts);
    facts.erase(id);
  }
  else if(ins.is_assign())
  {
    const auto &lhs = ins.assign_lhs();
    const auto &rhs = ins.assign_rhs();
    if(
      ins.code().get_bool("c2btor_certified_array_copy") &&
      lhs.id() == ID_symbol && rhs.id() == ID_symbol &&
      lhs.type() == rhs.type())
    {
      const auto to = to_symbol_expr(lhs).get_identifier();
      const auto from = to_symbol_expr(rhs).get_identifier();
      if(
        arrays.count(to) && arrays.count(from) && facts.count(to) &&
        facts.count(from) && arrays.at(to).length == arrays.at(from).length &&
        arrays.at(to).extent_symbol == arrays.at(from).extent_symbol)
      {
        if(to == from)
          return;
        exprt captured = facts.at(from);
        if(captured.is_nil())
        {
          const auto &source = arrays.at(from);
          const auto &index_type =
            to_array_type(source.symbol.type()).size().type();
          // A fresh indexed view must preserve the source dimension's
          // original integer representation. Only seed a fixed legal domain
          // whose complete nonnegative index range fits that representation;
          // otherwise retain unknown and keep the actual destination store.
          // Destination/source extents and types match above, and every use
          // of this formula is separately proved in bounds before substituting
          // its query index. Negative/OOB queries therefore never flow through
          // a potentially narrowing index cast.
          if(
            source.extent_symbol.empty() && source.length > 0 &&
            fits({0, source.length - 1}, index_type))
            captured = index_exprt(
              source.symbol, typecast_exprt(index_symbol, index_type));
        }
        invalidate_dependencies(to, facts);
        // A copy into a root mentioned by the captured expression would
        // retarget an old snapshot to the new state; retain unknown instead.
        facts[to] = contains(captured, to) ? exprt(nil_exprt()) : captured;
        return;
      }
    }
    const auto id = root(ins.assign_lhs());
    if(!id.empty())
      invalidate_dependencies(id, facts);
    if(
      lhs.id() == ID_symbol && arrays.count(id) && facts.count(id) &&
      lhs.type() == rhs.type() && lhs.type().id() == ID_array &&
      rhs.id() == ID_array_of && rhs.operands().size() == 1 &&
      rhs.operands()[0].type() == to_array_type(lhs.type()).element_type() &&
      rhs.operands()[0].id() == ID_constant &&
      integer(rhs.operands()[0].type()))
    {
      facts[id] = rhs.operands()[0];
      return;
    }
    if(!id.empty() && facts.count(id))
      facts[id] = nil_exprt();
    if(ins.assign_lhs().id() == ID_dereference)
      facts.clear();
  }
  else if(
    ins.is_function_call() || ins.is_other() || ins.is_start_thread() ||
    ins.is_end_thread())
    facts.clear();
}

exprt normalize_at(
  exprt value,
  const envt &at,
  const std::vector<const loopt *> &active,
  const namespacet &ns,
  const symbol_exprt &index_symbol)
{
  const auto constants = [&](const auto &self, exprt &e) -> void
  {
    if(e.id() == ID_symbol && integer(e.type()))
    {
      const auto found = at.find(to_symbol_expr(e).get_identifier());
      if(
        found != at.end() && found->second.lo == found->second.hi &&
        fits(found->second, e.type()))
      {
        e = from_integer(found->second.lo, e.type());
        return;
      }
    }
    for(auto &operand : e.operands())
      self(self, operand);
  };
  constants(constants, value);
  for(const auto loop : active)
  {
    if(!contains(value, loop->counter.get_identifier()))
      continue;
    replace_expr(
      loop->counter, typecast_exprt(index_symbol, loop->counter.type()), value);
    const auto normalize_tree = [&](const auto &self, exprt &e) -> void
    {
      for(auto &operand : e.operands())
        self(self, operand);
      if(integer(e.type()))
        e = normalize(e, ns, index_symbol);
    };
    normalize_tree(normalize_tree, value);
    replace_expr(
      index_symbol, typecast_exprt(loop->counter, index_symbol.type()), value);
    value = simplify_expr(value, ns);
  }
  return simplify_expr(value, ns);
}

void rewrite(
  exprt &e,
  const factst &facts,
  const envt &at,
  const std::map<irep_idt, arrayt> &arrays,
  const namespacet &ns,
  std::size_t &count,
  const std::vector<const loopt *> &active,
  const symbol_exprt &index_symbol)
{
  if(e.id() == ID_address_of)
    return;
  if(e.id() == ID_index && to_index_expr(e).array().id() == ID_symbol)
  {
    const auto id = root(e);
    const auto fact = facts.find(id);
    if(fact != facts.end() && !fact->second.is_nil() && arrays.count(id))
    {
      const auto &index = to_index_expr(e).index();
      if(in_bounds(index, arrays.at(id), at, active))
      {
        exprt canonical = index;
        for(const auto loop : active)
          if(same_counter(index, loop->counter, loop->last))
          {
            canonical = loop->counter;
            break;
          }
        e = normalize_at(
          substitute_index(fact->second, canonical, ns, index_symbol),
          at,
          active,
          ns,
          index_symbol);
        ++count;
        return;
      }
    }
  }
  for(auto &o : e.operands())
    rewrite(o, facts, at, arrays, ns, count, active, index_symbol);
}
} // namespace

std::size_t
prune_pointwise_array_reads(goto_programt &program, const namespacet &ns)
{
  // Both fixed and symbolic candidates below originate at an array DECL.
  // Without one, building per-instruction dominator sets cannot yield a rewrite.
  if(std::none_of(
       program.instructions.begin(),
       program.instructions.end(),
       [](const goto_programt::instructiont &ins) {
         return ins.is_decl() && ins.decl_symbol().type().id() == ID_array;
       }))
    return 0;
  const auto memory = scan_pre_state_memory_symbols(program, ns);
  if(memory.arbitrary_pointer_input)
    return 0;
  for(const auto &ins : program.instructions)
    if(
      ins.is_function_call() || ins.is_other() || ins.is_start_thread() ||
      ins.is_end_thread() ||
      (ins.is_assign() && root(ins.assign_lhs()).empty()))
      return 0;
  std::vector<goto_programt::targett> order;
  std::map<const instructiont *, std::size_t> positions;
  std::map<irep_idt, std::size_t> writes, declarations;
  std::map<irep_idt, std::vector<std::size_t>> definitions;
  std::set<irep_idt> ended_lifetimes;
  for(auto it = program.instructions.begin(); it != program.instructions.end();
      ++it)
  {
    positions[&*it] = order.size();
    order.push_back(it);
    if(it->is_assign() && it->assign_lhs().id() == ID_symbol)
    {
      const auto id = to_symbol_expr(it->assign_lhs()).get_identifier();
      ++writes[id];
      definitions[id].push_back(order.size() - 1);
    }
    if(it->is_decl())
      ++declarations[it->decl_symbol().get_identifier()];
    if(it->is_dead())
      ended_lifetimes.insert(it->dead_symbol().get_identifier());
  }
  envt constants;
  std::set<irep_idt> static_constants, referenced;
  const auto gather = [&](const auto &self, const irept &tree) -> void
  {
    if(tree.id() == ID_symbol)
      referenced.insert(tree.get(ID_identifier));
    for(const auto &operand : tree.get_sub())
      self(self, operand);
    for(const auto &named : tree.get_named_sub())
      self(self, named.second);
  };
  for(const auto instruction : order)
  {
    gather(gather, instruction->code());
    if(instruction->has_condition())
      gather(gather, instruction->condition());
  }
  // This is a per-analysis internal binder, never a user scalar or a new
  // backend input. Include program symbols embedded in types and query the
  // complete namespace as well, so even an otherwise unused global cannot
  // collide. Passing the selected binder explicitly also keeps concurrent
  // converter invocations independent.
  std::string index_identifier = "__c2btor_pointwise_index";
  for(std::size_t suffix = 0;;)
  {
    const irep_idt candidate(index_identifier);
    const symbolt *occupied = nullptr;
    if(!referenced.count(candidate) && ns.lookup(candidate, occupied))
      break;
    index_identifier = "__c2btor_pointwise_index$" + std::to_string(++suffix);
  }
  const symbol_exprt index_symbol(index_identifier, signedbv_typet(64));

  for(const auto &id : referenced)
  {
    const symbolt *symbol = nullptr;
    if(
      ns.lookup(id, symbol) || !symbol || !symbol->is_static_lifetime ||
      !integer(symbol->type) || symbol->value.is_nil() || writes[id] != 0 ||
      declarations[id] != 0 || ended_lifetimes.count(id) ||
      memory.addressed_symbols.count(id))
      continue;
    const auto value = evaluate(simplify_expr(symbol->value, ns), {});
    if(value && value->lo == value->hi)
    {
      constants[id] = *value;
      static_constants.insert(id);
    }
  }
  std::map<irep_idt, arrayt> arrays;
  for(const auto ins : order)
  {
    if(ins->is_goto() || ins->is_assume() || ins->is_end_function())
      break;
    if(ins->is_assign() && ins->assign_lhs().id() == ID_symbol)
    {
      const auto id = to_symbol_expr(ins->assign_lhs()).get_identifier();
      const auto v = evaluate(ins->assign_rhs(), constants);
      if(v && v->lo == v->hi && !memory.addressed_symbols.count(id))
        constants[id] = *v;
      else
        constants.erase(id);
    }
    if(ins->is_decl())
    {
      const auto &symbol = ins->decl_symbol();
      const auto id = symbol.get_identifier();
      constants.erase(id);
      if(
        symbol.type().id() != ID_array || declarations[id] != 1 ||
        memory.addressed_symbols.count(id) ||
        symbol.type().get_bool(ID_C_volatile) ||
        symbol.type().get_bool(ID_C_atomic))
        continue;
      const auto &type = to_array_type(symbol.type());
      const auto length = evaluate(type.size(), constants);
      if(
        integer(type.element_type()) && length && length->lo == length->hi &&
        length->lo > 0 && length->lo <= 2147483647)
      {
        const auto declaration = positions.at(&*ins);
        bool reentered = false;
        for(std::size_t source = 0; source < order.size(); ++source)
          for(const auto &target : order[source]->targets)
          {
            const auto destination = positions.at(&*target);
            if(
              destination <= declaration && declaration <= source &&
              destination <= source)
              reentered = true;
          }
        if(!reentered)
          arrays.emplace(id, arrayt{symbol, length->lo, {}});
      }
    }
  }
  // Full-CFG dominance is needed when a VLA declaration follows an assume
  // wrapper/branch. A lexical earlier copy alone is not a snapshot proof.
  std::vector<std::vector<std::size_t>> predecessors(order.size());
  std::set<std::size_t> reachable;
  std::deque<std::size_t> queue{0};
  while(!queue.empty())
  {
    const auto i = queue.front();
    queue.pop_front();
    if(!reachable.insert(i).second)
      continue;
    for(const auto next : program.get_successors(order[i]))
    {
      const auto j = positions.at(&*next);
      predecessors[j].push_back(i);
      queue.push_back(j);
    }
  }
  std::vector<std::set<std::size_t>> dominators(order.size(), reachable);
  dominators[0] = {0};
  for(bool changed = true; changed;)
  {
    changed = false;
    for(const auto i : reachable)
    {
      if(i == 0)
        continue;
      auto before = reachable;
      for(const auto predecessor : predecessors[i])
      {
        std::set<std::size_t> common;
        std::set_intersection(
          before.begin(),
          before.end(),
          dominators[predecessor].begin(),
          dominators[predecessor].end(),
          std::inserter(common, common.end()));
        before = std::move(common);
      }
      before.insert(i);
      if(before != dominators[i])
      {
        dominators[i] = std::move(before);
        changed = true;
      }
    }
  }
  std::set<irep_idt> reentered_symbols;
  for(std::size_t source = 0; source < order.size(); ++source)
    for(const auto &target : order[source]->targets)
    {
      const auto destination = positions.at(&*target);
      if(destination > source)
        continue;
      for(std::size_t i = destination; i <= source; ++i)
      {
        const auto &ins = *order[i];
        if(ins.is_assign())
          reentered_symbols.insert(root(ins.assign_lhs()));
        if(ins.is_decl())
          reentered_symbols.insert(ins.decl_symbol().get_identifier());
        if(ins.is_dead())
          reentered_symbols.insert(ins.dead_symbol().get_identifier());
      }
    }
  const bound_resolvert bounds{
    order,
    dominators,
    definitions,
    memory.addressed_symbols,
    reentered_symbols};
  for(std::size_t declaration = 0; declaration < order.size(); ++declaration)
  {
    const auto &ins = *order[declaration];
    if(!ins.is_decl())
      continue;
    const auto &symbol = ins.decl_symbol();
    const auto id = symbol.get_identifier();
    if(
      arrays.count(id) || declarations[id] != 1 ||
      memory.addressed_symbols.count(id) || symbol.type().id() != ID_array ||
      symbol.type().get_bool(ID_C_volatile) ||
      symbol.type().get_bool(ID_C_atomic))
      continue;
    const auto &type = to_array_type(symbol.type());
    if(!integer(type.element_type()))
      continue;
    bool reentered = false;
    for(std::size_t i = 0; i < order.size(); ++i)
      for(const auto &target : order[i]->targets)
        if(positions.at(&*target) <= declaration && declaration <= i)
          reentered = true;
    if(reentered)
      continue;
    const auto extent = bounds.resolve(type.size(), declaration);
    if(
      !extent || writes[extent->get_identifier()] != 1 ||
      declarations[extent->get_identifier()] > 1)
      continue;
    const auto extent_id = extent->get_identifier();
    const auto definition = definitions.at(extent_id).front();
    if(!dominators[declaration].count(definition))
      continue;
    bool stable_lifetime = true;
    for(std::size_t i = 0; i < order.size(); ++i)
    {
      const bool is_decl =
        order[i]->is_decl() &&
        order[i]->decl_symbol().get_identifier() == extent_id;
      const bool is_dead =
        order[i]->is_dead() &&
        order[i]->dead_symbol().get_identifier() == extent_id;
      if(is_decl && !dominators[declaration].count(i))
        stable_lifetime = false;
      if(is_decl || is_dead)
        for(std::size_t j = 0; j < order.size(); ++j)
          for(const auto &target : order[j]->targets)
            if(positions.at(&*target) <= i && i <= j)
              stable_lifetime = false;
    }
    if(declarations[extent_id] == 0 && !ns.lookup(extent_id).is_static_lifetime)
      stable_lifetime = false;
    if(!stable_lifetime)
      continue;
    std::size_t last_use = declaration;
    for(std::size_t i = declaration + 1; i < order.size(); ++i)
      if(
        contains(order[i]->code(), id) ||
        (order[i]->has_condition() && contains(order[i]->condition(), id)))
        last_use = i;
    if(!bounds.unchanged(extent->get_identifier(), declaration, last_use))
      continue;
    arrays.emplace(id, arrayt{symbol, 0, extent->get_identifier()});
  }
  if(arrays.empty())
    return 0;
  for(auto it = constants.begin(); it != constants.end();)
    if(
      (writes[it->first] != 1 && !static_constants.count(it->first)) ||
      declarations[it->first] > 1 || ended_lifetimes.count(it->first))
      it = constants.erase(it);
    else
      ++it;

  // A parameter is represented by its existing scalar state, never by a
  // fresh sample. Its single definition and declaration must dominate each
  // summarized loop, and neither value nor lifetime may be reentered.
  std::map<irep_idt, std::size_t> parameter_definitions;
  for(const auto &id : referenced)
  {
    const symbolt *symbol = nullptr;
    if(
      ns.lookup(id, symbol) || !symbol || !integer(symbol->type) ||
      memory.addressed_symbols.count(id) || reentered_symbols.count(id) ||
      writes[id] != 1 || declarations[id] > 1 || constants.count(id))
      continue;
    parameter_definitions.emplace(id, definitions.at(id).front());
  }
  const auto parameters_before = [&](std::size_t head)
  {
    std::set<irep_idt> result;
    for(const auto &parameter : parameter_definitions)
    {
      if(!dominators[head].count(parameter.second))
        continue;
      bool live = true;
      if(
        declarations[parameter.first] == 0 &&
        !ns.lookup(parameter.first).is_static_lifetime)
        live = false;
      for(std::size_t i = 0; i < order.size(); ++i)
      {
        const auto &ins = *order[i];
        if(
          ins.is_decl() &&
          ins.decl_symbol().get_identifier() == parameter.first &&
          !dominators[head].count(i))
          live = false;
        if(
          i > parameter.second && i < head && ins.is_dead() &&
          ins.dead_symbol().get_identifier() == parameter.first)
          live = false;
      }
      if(live)
        result.insert(parameter.first);
    }
    return result;
  };

  std::vector<loopt> loops;
  for(std::size_t back = 0; back < order.size(); ++back)
  {
    const auto &jump = *order[back];
    if(!jump.is_goto() || jump.condition() != true || jump.targets.size() != 1)
      continue;
    const auto head = positions.at(&*jump.targets.front());
    if(head == 0 || head >= back || back + 1 >= order.size())
      continue;
    const auto &header = *order[head];
    if(
      !header.is_goto() || header.targets.size() != 1 ||
      positions.at(&*header.targets.front()) != back + 1)
      continue;
    exprt relation = header.condition();
    bool negated = false;
    if(relation.id() == ID_not && relation.operands().size() == 1)
    {
      relation = relation.operands()[0];
      negated = true;
    }
    auto comparison = relation.id();
    if(!negated)
      comparison = comparison == ID_gt   ? ID_le
                   : comparison == ID_ge ? ID_lt
                                         : irep_idt{};
    if(
      (comparison != ID_lt && comparison != ID_le) ||
      relation.operands().size() != 2 ||
      relation.operands()[0].id() != ID_symbol ||
      relation.operands()[1].type() != relation.operands()[0].type())
      continue;
    const auto counter = to_symbol_expr(relation.operands()[0]);
    if(
      !integer(counter.type()) ||
      memory.addressed_symbols.count(counter.get_identifier()))
      continue;
    std::size_t init = head - 1, step = back - 1;
    while(init > 0 && harmless(*order[init]))
      --init;
    while(step > head && harmless(*order[step]))
      --step;
    if(
      !order[init]->is_assign() || order[init]->assign_lhs() != counter ||
      !order[step]->is_assign() || order[step]->assign_lhs() != counter)
      continue;
    const auto initial = evaluate(order[init]->assign_rhs(), constants);
    const auto bound = evaluate(relation.operands()[1], constants);
    if(!initial || initial->lo != initial->hi)
      continue;
    irep_idt symbolic_extent;
    std::optional<mp_integer> upper;
    if(bound && bound->lo == bound->hi)
      upper = bound->hi;
    else if(comparison == ID_lt && initial->lo == 0)
    {
      const auto source =
        bounds.resolve(relation.operands()[1], head, 0, false);
      if(source)
      {
        symbolic_extent = source->get_identifier();
        upper = to_integer_bitvector_type(source->type()).largest();
      }
    }
    if(!upper)
      continue;
    const mp_integer last = *upper - (comparison == ID_lt ? 1 : 0);
    if(last < initial->lo || !fits({initial->lo, last + 1}, counter.type()))
      continue;
    exprt difference = minus_exprt(order[step]->assign_rhs(), counter);
    replace_expr(
      counter, typecast_exprt(index_symbol, counter.type()), difference);
    difference = normalize(difference, ns, index_symbol);
    const auto delta = evaluate(difference, constants);
    if(!delta || delta->lo != 1 || delta->hi != 1)
      continue;
    bool valid = true;
    for(std::size_t i = 0; i < order.size() && valid; ++i)
    {
      const auto &ins = *order[i];
      if(
        i > head && i < back && i != step &&
        ((ins.is_assign() &&
          root(ins.assign_lhs()) == counter.get_identifier()) ||
         (ins.is_decl() && ins.decl_symbol() == counter) ||
         (ins.is_dead() && ins.dead_symbol() == counter)))
        valid = false;
      for(const auto &target : ins.targets)
      {
        const auto to = positions.at(&*target);
        if(to > init && to <= back && (i < head || i > back))
          valid = false;
        if(i >= head && i <= back && to > head && to <= back && to <= i)
          valid = false;
      }
    }
    if(valid)
      loops.push_back(
        {init, head, back, step, counter, initial->lo, last, symbolic_extent});
  }
  std::map<std::size_t, std::vector<summaryt>> summaries;
  for(const auto &loop : loops)
  {
    struct storet
    {
      std::size_t position;
      exprt index, value;
    };
    std::vector<storet> stores;
    std::set<irep_idt> destinations, scalar_effects;
    factst bindings;
    bool valid = true;
    for(std::size_t i = loop.head + 1; i < loop.back && valid; ++i)
    {
      const auto &ins = *order[i];
      if(i == loop.step || harmless(ins))
        continue;
      if(ins.is_decl() || ins.is_dead())
      {
        const auto &symbol =
          ins.is_decl() ? ins.decl_symbol() : ins.dead_symbol();
        const auto id = symbol.get_identifier();
        if(!integer(symbol.type()) || memory.addressed_symbols.count(id))
        {
          valid = false;
          break;
        }
        bindings[id] = nil_exprt();
        scalar_effects.insert(id);
        continue;
      }
      if(!ins.is_assign())
      {
        valid = false;
        break;
      }
      const auto &lhs = ins.assign_lhs();
      const auto value = expand_temporaries(ins.assign_rhs(), bindings);
      if(!value || nodes(*value) > 512)
      {
        valid = false;
        break;
      }
      if(lhs.id() == ID_symbol && integer(lhs.type()))
      {
        const auto id = to_symbol_expr(lhs).get_identifier();
        if(memory.addressed_symbols.count(id) || lhs.type() != value->type())
        {
          valid = false;
          break;
        }
        bindings[id] = *value;
        scalar_effects.insert(id);
        continue;
      }
      if(lhs.id() != ID_index || to_index_expr(lhs).array().id() != ID_symbol)
      {
        valid = false;
        break;
      }
      const auto id = root(lhs);
      if(!destinations.insert(id).second)
      {
        valid = false;
        break;
      }
      const auto index =
        expand_temporaries(to_index_expr(lhs).index(), bindings);
      if(!index)
      {
        valid = false;
        break;
      }
      stores.push_back({i, *index, *value});
    }
    if(!valid || stores.empty())
      continue;
    const auto certify =
      [&](
        std::size_t store,
        const exprt &expanded_index,
        const exprt &expanded_value) -> std::optional<summaryt>
    {
      const index_exprt lhs(
        to_index_expr(order[store]->assign_lhs()).array(), expanded_index);
      const auto id = root(lhs);
      if(
        lhs.array().id() != ID_symbol || !arrays.count(id) ||
        lhs.type() != expanded_value.type())
        return {};
      auto env = constants;
      env[loop.counter.get_identifier()] = {loop.initial, loop.last};
      const auto range = evaluate(lhs.index(), env);
      const auto &array = arrays.at(id);
      if(array.extent_symbol.empty())
      {
        if(
          !loop.extent_symbol.empty() || !range || range->lo != 0 ||
          range->hi != array.length - 1 ||
          loop.last - loop.initial + 1 != array.length)
          return {};
      }
      else if(
        loop.extent_symbol != array.extent_symbol || loop.initial != 0 ||
        !same_counter(lhs.index(), loop.counter, loop.last))
        return {};
      const auto step0 = loop.initial, step1 = loop.initial + 1;
      auto at0 = constants, at1 = constants;
      at0[loop.counter.get_identifier()] = {step0, step0};
      at1[loop.counter.get_identifier()] = {step1, step1};
      const auto v0 = evaluate(lhs.index(), at0),
                 v1 = evaluate(lhs.index(), at1);
      if(!v0 || !v1 || v0->lo != v0->hi || v1->lo != v1->hi)
        return {};
      const mp_integer coefficient = v1->lo - v0->lo;
      // Certify the complete mapping algebraically, not from sampled points.
      exprt index_expr = lhs.index();
      replace_expr(
        loop.counter,
        typecast_exprt(index_symbol, loop.counter.type()),
        index_expr);
      for(const auto &c : constants)
        replace_expr(
          symbol_exprt(c.first, ns.lookup(c.first).type),
          from_integer(c.second.lo, ns.lookup(c.first).type),
          index_expr);
      index_expr = normalize(index_expr, ns, index_symbol);
      const auto poly = polynomial(index_expr, index_expr.type(), index_symbol);
      if(!poly || poly->size() > 2 || (coefficient != 1 && coefficient != -1))
        return {};
      bool linear = true;
      for(const auto &term : *poly)
        if(term.first > 1 && term.second != 0)
          linear = false;
      if(!linear || poly->count(1) == 0 || poly->at(1) != coefficient)
        return {};
      const mp_integer offset = v0->lo - coefficient * loop.initial;
      // Construct the inverse in the original counter width. The established
      // no-wrap index mapping gives exactly this bit pattern, while avoiding a
      // spurious widen/subtract/narrow chain in subsequent read substitutions.
      const auto variable =
        simplify_expr(typecast_exprt(index_symbol, loop.counter.type()), ns);
      exprt inverse =
        coefficient == 1
          ? exprt(
              minus_exprt(variable, from_integer(offset, loop.counter.type())))
          : exprt(
              minus_exprt(from_integer(offset, loop.counter.type()), variable));
      inverse = simplify_expr(inverse, ns);

      return summaryt{
        loop.head,
        loop.back + 1,
        store,
        id,
        lhs.index(),
        expanded_value,
        inverse,
        loop,
        parameters_before(loop.head),
        destinations,
        scalar_effects};
    };
    std::vector<summaryt> certified;
    for(const auto &store : stores)
    {
      const auto certificate =
        certify(store.position, store.index, store.value);
      if(!certificate)
      {
        valid = false;
        break;
      }
      certified.push_back(*certificate);
    }
    if(valid)
      summaries.emplace(loop.head, std::move(certified));
  }
  if(summaries.empty())
    return 0;
  std::unordered_map<const instructiont *, factst> before;
  std::deque<std::size_t> pending{0};
  before.emplace(&*order[0], factst{});
  while(!pending.empty())
  {
    const auto i = pending.front();
    pending.pop_front();
    auto after = before.at(&*order[i]);
    std::vector<std::size_t> next;
    const auto summary = summaries.find(i);
    if(summary != summaries.end())
    {
      const auto snapshot = after;
      factst updates;
      for(const auto &s : summary->second)
      {
        if(!snapshot.count(s.destination))
          continue;
        const auto value = resolve_value(
          s.value, s, snapshot, constants, arrays, ns, index_symbol);
        updates[s.destination] = nil_exprt();
        if(value)
        {
          exprt formula = *value;
          replace_expr(s.loop.counter, s.inverse, formula);
          formula = normalize(formula, ns, index_symbol);
          bool independent = true;
          for(const auto &destination : s.destinations)
            if(contains(formula, destination))
              independent = false;
          if(independent && nodes(formula) <= 512)
            updates[s.destination] = formula;
        }
      }
      for(const auto &id : summary->second.front().scalar_effects)
        invalidate_dependencies(id, after);
      for(const auto &s : summary->second)
        invalidate_dependencies(s.destination, after);
      for(const auto &update : updates)
        after[update.first] = update.second;
      next.push_back(summary->second.front().exit);
    }
    else
    {
      transfer(*order[i], after, arrays, index_symbol);
      for(const auto successor : program.get_successors(order[i]))
        next.push_back(positions.at(&*successor));
    }
    for(const auto successor : next)
    {
      const auto old = before.find(&*order[successor]);
      if(old == before.end())
      {
        before.emplace(&*order[successor], after);
        pending.push_back(successor);
      }
      else
      {
        auto joined = meet(old->second, after);
        if(joined != old->second)
        {
          old->second = std::move(joined);
          pending.push_back(successor);
        }
      }
    }
  }
  std::size_t count = 0;
  for(const auto &entry : summaries)
    for(const auto &s : entry.second)
    {
      const auto found = before.find(&*order[s.head]);
      if(found == before.end() || !found->second.count(s.destination))
        continue;
      const auto value = resolve_value(
        s.value, s, found->second, constants, arrays, ns, index_symbol);
      if(value && *value != s.value)
      {
        const auto indexed =
          [&](const auto &self, const exprt &e) -> std::size_t
        {
          std::size_t n = e.id() == ID_index ? 1 : 0;
          for(const auto &o : e.operands())
            n += self(self, o);
          return n;
        };
        count += indexed(indexed, s.value);
        order[s.store]->assign_rhs_nonconst() = simplify_expr(*value, ns);
      }
    }
  for(std::size_t i = 0; i < order.size(); ++i)
  {
    const auto fact = before.find(&*order[i]);
    if(fact == before.end())
      continue;
    auto at = constants;
    std::vector<const loopt *> active;
    for(const auto &loop : loops)
      if(i > loop.head && i <= loop.step)
      {
        at[loop.counter.get_identifier()] = {loop.initial, loop.last};
        active.push_back(&loop);
      }
    if(order[i]->is_assign())
      rewrite(
        order[i]->assign_rhs_nonconst(),
        fact->second,
        at,
        arrays,
        ns,
        count,
        active,
        index_symbol);
    if(order[i]->has_condition())
      rewrite(
        order[i]->condition_nonconst(),
        fact->second,
        at,
        arrays,
        ns,
        count,
        active,
        index_symbol);
  }
  return count;
}
