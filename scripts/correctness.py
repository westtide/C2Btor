# SPDX-License-Identifier: BSD-4-Clause
# SPDX-FileCopyrightText: 2026 C2BTOR contributors

"""Empty YAML 2.1 correctness writer, not an independently checked proof.

TODO: export real Carat inductive invariants and map them to C.
"""
import datetime
import json
import os
from pathlib import Path
import shlex
import tempfile
import uuid

from . import trace_recovery as recovery

def check_document(value):
    if len(value) != 1 or value[0]["entry_type"] != "invariant_set":
        raise ValueError("correctness witness requires one invariant_set")
    if not isinstance(value[0]["content"], list):
        raise ValueError("correctness witness content must be a list")
    if value[0]["metadata"]["format_version"] != "2.1":
        raise ValueError("correctness witness requires YAML version 2.1")
    for item in value[0]["content"]:
        inv = item.get("invariant", {})
        if inv.get("type") not in {"loop_invariant", "location_invariant"} or inv.get("format") != "c_expression":
            raise ValueError("supports loop/location invariants in c_expression format only")
    task = value[0]["metadata"]["task"]
    recovery.error_function(task["specification"])
    if task["language"] != "C" or task["data_model"] not in {"ILP32", "LP64"}:
        raise ValueError("unsupported witness target")
    return task

def correctness_inputs(model_path, map_path):
    """Check task/model/source identity without restricting true to scalar BV."""
    mapping = json.loads(Path(map_path).read_text())
    if mapping.get("format_version") not in {"1", "2"}:
        raise ValueError("correctness witness requires source map version 1 or 2")
    if recovery.digest(model_path) != mapping.get("model_sha256"):
        raise ValueError("model/map hash mismatch")
    files = mapping.get("input_files")
    hashes = mapping.get("source_hashes")
    if not isinstance(files, list) or not files or not isinstance(hashes, dict):
        raise ValueError("correctness witness requires hash-bound task input files")
    if len(set(files)) != len(files) or any(not Path(path).is_absolute() for path in files):
        raise ValueError("task input paths must be unique absolute paths")
    if any(str(Path(path).resolve()) != path for path in files):
        raise ValueError("task input paths must be canonical")
    for path, expected in hashes.items():
        if recovery.digest(path) != expected:
            raise ValueError(f"source hash mismatch: {path}")
    if any(path not in hashes for path in files):
        raise ValueError("task input file is missing its source hash")
    widths = (mapping["int_width"], mapping["long_width"], mapping["pointer_width"])
    data_model = {(32, 32, 32): "ILP32", (32, 64, 64): "LP64"}.get(widths)
    if data_model is None:
        raise ValueError("correctness witness supports ILP32/LP64 only")
    recovery.error_function(mapping["specification"])
    if any(row["kind"] in {"START_THREAD", "END_THREAD", "ATOMIC_BEGIN", "ATOMIC_END"}
           for row in mapping["instructions"]):
        raise ValueError("correctness witness currently supports sequential C only")
    task = {"input_files": files, "input_file_hashes": {p: hashes[p] for p in files},
            "specification": mapping["specification"], "data_model": data_model, "language": "C"}
    return mapping, task

def publish_document(path, document):
    """Check the document structure and publish a complete YAML file."""
    check_document(document)
    path = Path(path)
    temporary = None
    try:
        with tempfile.NamedTemporaryFile(mode="w", encoding="utf-8", dir=path.parent,
                                         prefix="." + path.name + ".", delete=False) as stream:
            temporary = Path(stream.name)
            recovery.dump_witness(document, stream)
            stream.flush()
            os.fsync(stream.fileno())
        os.replace(temporary, path)
    finally:
        if temporary is not None:
            temporary.unlink(missing_ok=True)
    return path

def generate_weak(model_path, map_path, directory, result=None):
    """Export an empty invariant set after an explicit unbounded Safe result.

    The returned path denotes a generated candidate, never independent
    semantic validation. Official format checks run in the test suite.
    """
    if result != "Safe":
        raise ValueError("weak correctness witness requires an explicit unbounded Safe verdict")
    mapping, task = correctness_inputs(model_path, map_path)
    document = [{"entry_type": "invariant_set", "metadata": {
        "format_version": "2.1", "uuid": str(uuid.uuid4()),
        "creation_time": datetime.datetime.now(datetime.timezone.utc).isoformat(),
        "producer": {"name": "C2Btor", "version": mapping.get("producer_version", "development"),
                     "command_line": shlex.join(mapping.get("command_line", [])),
                     "description": "Empty invariant set; no proof invariants exported"},
        "task": task}, "content": []}]
    directory = Path(directory).resolve()
    directory.mkdir(parents=True, exist_ok=True)
    return publish_document(directory / "witness.yml", document)
