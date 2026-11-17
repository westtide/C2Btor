# SPDX-License-Identifier: BSD-4-Clause
# SPDX-FileCopyrightText: 2026 C2BTOR contributors

"""Run IC3, bounded WLBMC and IC3-all sequentially, with verified cleanup."""
import json
import os
from pathlib import Path
import re
import sys
import tempfile
import time

from .process_guard import run_owned


# Each stage has its own maximum wall time. Unknown/timeout/crash continues;
# a completed unbounded Safe or a witnessed Unsafe stops the sequence.
CONFIGURATIONS = (
    ("ic3", ("-a", "ic3"), 200),
    ("wlbmc", ("-a", "wlbmc", "-s", "kissat"), 100),
    ("ic3-all", ("-a", "ic3", "--all", "--ctg_max_lvl", "0"), 600),
)
SOLVER_TIME_LIMIT = sum(stage[2] for stage in CONFIGURATIONS)
WLBMC_MEMORY_BYTES = 12_000_000_000


def classify(text, algorithm="ic3", returncode=None):
    verdicts = set(re.findall(r"^(Safe|Unsafe|Unknown)\s*$", text, re.M))
    if len(verdicts) != 1 or (returncode is not None and returncode != 0):
        return "Unknown"
    result = verdicts.pop()
    return "Unknown" if result == "Safe" and algorithm in {"wlbmc", "bmc"} else result


def run_serial(carat, model, directory, deadline):
    """Stop at the first valid decisive stage, after all its children are reaped."""
    model, directory = Path(model).resolve(), Path(directory).resolve()
    stages = Path(tempfile.mkdtemp(prefix="solver-stages-", dir=directory))
    records = []

    def finish(result, stage=None):
        with (stages / "summary.json").open("x") as stream:
            json.dump(dict(result=result, deciding_stage=stage, stages=records), stream, indent=2)
        return result, stage

    for name, options, budget in CONFIGURATIONS:
        remaining = deadline - time.monotonic()
        if remaining <= 0:
            return finish("Unknown")
        work = stages / name
        work.mkdir()
        limit = min(budget, remaining)
        memory = WLBMC_MEMORY_BYTES if name == "wlbmc" else None
        process = run_owned([str(carat), *options, "-w", str(work), str(model)],
                            work / "process", limit, cwd=work, memory_bytes=memory)
        with process.stdout_path.open("rb") as stream:
            verdicts = {line.strip().decode() for line in stream
                        if line.strip() in {b"Safe", b"Unsafe", b"Unknown"}}
        memory_exceeded = process.memory_exceeded or bool(re.search(
            r"std::bad_alloc|out of memory|cannot allocate memory|memory allocation .* failed|MemoryError",
            process.tail("stdout") + process.tail("stderr"), re.I))
        result = ("Unknown" if process.timed_out or memory_exceeded else
                  classify("\n".join(verdicts), options[1], process.returncode))
        reason = ("memory limit" if memory_exceeded else "timeout" if process.timed_out else
                  "crash" if process.returncode else
                  "bounded Safe is not a proof" if options[1] == "wlbmc" and "Safe" in verdicts else result)
        if result == "Unsafe":
            traces = list(work.glob("*.cexb"))
            if len(traces) != 1 or not traces[0].stat().st_size:
                result, reason = "Unknown", "Unsafe without exactly one nonempty counterexample"
            else:
                # Keep the stage artifact and do not replace an older trace.
                os.link(traces[0], directory / "model.cex")
        record = dict(name=name, options=list(options), limit_s=limit,
                      returncode=process.returncode, wall_s=process.wall_s,
                      memory_limit_bytes=memory, memory_exceeded=memory_exceeded,
                      result=result, reason=reason, cleanup_verified=True,
                      cleanup_audit=str(process.audit_path))
        records.append(record)
        with (work / "stage.json").open("x") as stream:
            json.dump(record, stream, indent=2)
        print(f"Carat stage {name}: {reason}; {process.wall_s:.3f}s; "
              "cleanup verified (0 live processes, 0 zombies)", file=sys.stderr, flush=True)
        if process.returncode and not process.timed_out:
            print(process.tail("stderr"), file=sys.stderr)
        if result in {"Safe", "Unsafe"}:
            return finish(result, name)
    return finish("Unknown")
