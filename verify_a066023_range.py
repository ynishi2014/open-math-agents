#!/usr/bin/env python3
"""Resume the serial Lean kernel check of Mathar's conjecture through 50,000."""

import argparse
from datetime import datetime
import fcntl
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

from a066023_portable_sources import prepare_foundation
from a066023_replay_plan import make_replay_plan
from lean_guard import DeadlineReached, run_lean, seconds_left
from verify_a066023 import (
    ALLOWED_AXIOMS, ROOT, finite_modules, local_module, thousand_block_modules,
)

WORK = ROOT / ".a066023-work" / "range"
PROJECT = ROOT / "open-math-agents"
ENVIRONMENT = PROJECT / ".oma" / "formal-conjectures"
FINAL = "A066023.cube_through_50000"


def file_hash(path):
    digest = hashlib.sha256()
    with path.open("rb") as stream:
        for chunk in iter(lambda: stream.read(1024 * 1024), b""):
            digest.update(chunk)
    return digest.hexdigest()


def sources(stage):
    upstream = {
        "OMAStatements.S_oeis_a066023": "statements/oeis-a066023.lean",
        "OMAReductions.R_oeis_a066023_R1": "reductions/oeis-a066023.R1.lean",
    }
    for name, origin in upstream.items():
        dest = stage / (name.replace(".", "/") + ".lean")
        dest.parent.mkdir(exist_ok=True)
        shutil.copyfile(PROJECT / origin, dest)
    dependencies = ["A066023Branches", "A066023Totient", "A066023Finite",
                    "A066023Pratt", "A066023MultiFinite"]
    prefix_module = "A066023FiniteRangeCore"
    for name in [*dependencies, "A066023Minimum", prefix_module]:
        local_module(stage, name)
    modules = [*upstream, *dependencies]
    # Check the newly recovered rows before rebuilding the already-proven prefix.
    modules += finite_modules(stage, 20001, 50000, "a066023-20001-50000.json.gz")
    modules += finite_modules(stage)
    modules += finite_modules(stage, 5001, 20000, "a066023-5001-20000.json.gz")
    blocks = thousand_block_modules(stage, 1000, 50000)
    return [*modules, "A066023Minimum", prefix_module, *blocks]


def lean_environment():
    command = [shutil.which("lake") or str(Path.home() / ".elan/bin/lake"), "env",
               sys.executable, "-c",
               "import os,shutil,json;print(json.dumps([shutil.which('lean'),os.environ['LEAN_PATH']]))"]
    lean, paths = json.loads(subprocess.check_output(command, cwd=ENVIRONMENT, text=True))
    search = [Path(p) for p in paths.split(os.pathsep)]
    trace = next(p / "Mathlib.trace" for p in search if (p / "Mathlib.trace").is_file())
    # Lake's Mathlib trace includes its transitive dependency hash.
    pins = [Path(lean), ENVIRONMENT / "lean-toolchain", ENVIRONMENT / "lake-manifest.json", trace]
    fingerprint = hashlib.sha256(json.dumps([lean, paths, *map(file_hash, pins)]).encode()).hexdigest()
    return lean, dict(os.environ, LEAN_PATH=f"{WORK}{os.pathsep}{paths}"), fingerprint


def verified(marker, fingerprint):
    if not marker.exists():
        return False
    try:
        record = json.loads(marker.read_text())
        outputs = record["outputs"]
        return (record["input"] == fingerprint
                and marker.with_suffix(".olean").name in outputs
                and all(file_hash(marker.parent / name) == digest for name, digest in outputs.items()))
    except (OSError, ValueError, KeyError):
        return False


def check_modules(stage, modules, lean, env, environment_hash, lock_fd, deadline, proof_inputs=None):
    hashes = {"Mathlib": environment_hash}
    objects = {}
    for i, module in enumerate(modules, 1):
        seconds_left(deadline)
        source = stage / (module.replace(".", "/") + ".lean")
        imports = re.findall(r"^(?:public )?import (?:all )?(\S+)\s*$", source.read_text(), re.MULTILINE)
        imported_hashes = [environment_hash if dep == "Lean" or dep.startswith("Lean.") else hashes[dep]
                           for dep in imports]
        inputs = proof_inputs.get(module, []) if proof_inputs else []
        fingerprint = hashlib.sha256(json.dumps(
            [environment_hash, file_hash(source), *imported_hashes, *inputs]
        ).encode()).hexdigest()
        marker = source.with_suffix(".done")
        if not verified(marker, fingerprint):
            print(f"[{i}/{len(modules)}] Checking {module}", flush=True)
            with tempfile.TemporaryDirectory(dir=stage, prefix="building-") as tmp:
                output = Path(tmp) / source.with_suffix(".olean").name
                run_lean([lean, "-R", str(stage), "-o", str(output), str(source)],
                         cwd=ENVIRONMENT, env=env, check=True, pass_fds=(lock_fd,), deadline=deadline)
                if not output.is_file():
                    raise RuntimeError(f"Missing compiler output for {module}")
                built = sorted(Path(tmp).iterdir())
                record = {"input": fingerprint, "outputs": {p.name: file_hash(p) for p in built}}
                stamp = Path(tmp) / marker.name
                stamp.write_text(json.dumps(record) + "\n")
                # A module is reusable only after every compiler output is published.
                marker.unlink(missing_ok=True)
                sidecars = [*source.parent.glob(output.name + ".*"), source.with_suffix(".ir"),
                            source.with_suffix(".ir.sig")]
                for sidecar in sidecars:
                    if sidecar.name not in record["outputs"]:
                        sidecar.unlink(missing_ok=True)
                for p in built:
                    p.replace(source.parent / p.name)
                stamp.replace(marker)
            print(f"[{i}/{len(modules)}] Verified {module}", flush=True)
        hashes[module] = fingerprint
        objects[module] = json.loads(marker.read_text())["outputs"][source.with_suffix(".olean").name]
    return objects


def verify_range(lock_fd, deadline=None):
    seconds_left(deadline)
    (WORK / "axioms.txt").unlink(missing_ok=True)
    lean, env, environment_hash = lean_environment()
    modules = sources(WORK)
    objects = check_modules(WORK, modules, lean, env, environment_hash, lock_fd, deadline)

    stage = WORK / "compact"
    stage.mkdir(exist_ok=True)
    foundation = prepare_foundation(stage)
    replay, used = make_replay_plan(stage, WORK, modules)
    proof_inputs = {module: [(name, objects[name]) for name in names] for module, names in used.items()}
    # The compact run loads only the new interfaces and the pinned toolchain.
    paths = env["LEAN_PATH"].split(os.pathsep)
    if Path(paths[0]) != WORK:
        raise RuntimeError("Unexpected Lean search path for range aggregation")
    compact_env = dict(env, LEAN_PATH=os.pathsep.join([str(stage), *paths[1:]]))
    check_modules(stage, [*foundation, *replay], lean, compact_env, environment_hash,
                  lock_fd, deadline, proof_inputs)

    audit = stage / "RangeAudit.lean"
    audit.write_text(f"module\nimport A066023Through50000\n#print axioms {FINAL}\n")
    result = run_lean([lean, "-R", str(stage), str(audit)], cwd=ENVIRONMENT, env=compact_env,
                      text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                      pass_fds=(lock_fd,), deadline=deadline)
    print(result.stdout, end="", flush=True)
    result.check_returncode()
    match = re.search(rf"'{re.escape(FINAL)}' depends on axioms: \[([^\]]*)\]", result.stdout)
    if not match or set(match[1].split(", ")) - ALLOWED_AXIOMS:
        raise RuntimeError(f"Unexpected axiom audit for {FINAL}")
    proof_log = WORK / "axioms.tmp"
    proof_log.write_text(result.stdout)
    proof_log.replace(WORK / "axioms.txt")
    archive = ROOT / "certificates" / "a066023-through50000-axioms.txt"
    with tempfile.NamedTemporaryFile("w", dir=archive.parent, delete=False) as record:
        record.write(result.stdout)
    Path(record.name).replace(archive)
    print("Verified all inputs 2..50000 and the final theorem's axioms.", flush=True)


def checkpoint_ranges():
    """Read the uninterrupted sequence of published sections in each input range."""
    spans = []
    for marker in WORK.glob("A066023Section*To*.done"):
        match = re.fullmatch(r"A066023Section(\d+)To(\d+)", marker.stem)
        if match and marker.with_suffix(".olean").is_file():
            spans.append(tuple(map(int, match.groups())))
    spans.sort()
    ranges = {}
    for name, first, last in [("rebuilt_prefix", 2, 20000), ("new_inputs", 20001, 50000)]:
        end = first - 1
        for lo, hi in spans:
            if lo > end + 1:
                break
            if first <= lo <= hi <= last:
                end = max(end, hi)
        ranges[name] = [first, end] if end >= first else None
    return ranges


def write_summary(until, status):
    summary = {
        "timestamp": datetime.now().astimezone().isoformat(timespec="seconds"),
        "until": until.isoformat() if until is not None else None,
        "status": status,
        "checkpoint_ranges": checkpoint_ranges(),
        "final_audit_passed_this_run": status == "completed",
        "progress_log": str(WORK.parent / "range.log"),
    }
    path = WORK / "session-summary.json"
    pending = path.with_suffix(".tmp")
    pending.write_text(json.dumps(summary, indent=2) + "\n")
    pending.replace(path)


def parse_until(value):
    try:
        until = datetime.fromisoformat(value.replace("Z", "+00:00"))
    except ValueError:
        raise argparse.ArgumentTypeError("expected an ISO-8601 date and time with timezone") from None
    if until.tzinfo is None:
        raise argparse.ArgumentTypeError("include the timezone offset, for example +09:00")
    return until


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--until", type=parse_until, help="stop after the active check at this ISO-8601 time")
    args = parser.parse_args()
    WORK.mkdir(parents=True, exist_ok=True)
    with (WORK / "run.lock").open("a") as lock:
        try:
            fcntl.flock(lock, fcntl.LOCK_EX | fcntl.LOCK_NB)
        except BlockingIOError:
            raise SystemExit("A range verification is already running.")
        write_summary(args.until, "running")
        status = "failed"
        try:
            deadline = args.until.timestamp() if args.until is not None else None
            verify_range(lock.fileno(), deadline)
        except DeadlineReached:
            status = "deadline_reached"
            print("Time budget reached. Completed checkpoints are saved.", flush=True)
        else:
            status = "completed"
        finally:
            write_summary(args.until, status)


if __name__ == "__main__":
    main()
