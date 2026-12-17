"""Check the cardinality bounds for a rational polynomial parametrization."""

import argparse
import os
from pathlib import Path
import re
import sys
from tempfile import TemporaryDirectory

from lean_guard import run_lean
from verify_a066023 import ROOT, local_module
from verify_a066023_curve import MODULES, NAMESPACE, audit_axioms, replay
from verify_a066023_range import ENVIRONMENT, lean_environment


NAMES = {
    "A066023CurveOnePoleCount": [
        "curve_pairs_up_to_finite", "curve_parameter_bound", "curve_lattice_count",
        "curve_count_of_degree", "curve_one_pole_count", "curve_one_pole_isBigO",
    ],
}


def check_source(path):
    text = path.read_text(encoding="utf-8")
    if re.search(r"\b(sorry|admit|axiom|native_decide)\b", text):
        raise ValueError(f"Unproved declaration in {path.name}")
    return text


def curve_environment(stage, cache):
    lean, env, _ = lean_environment()
    _, paths = env["LEAN_PATH"].split(os.pathsep, 1)
    print((ENVIRONMENT / "lean-toolchain").read_text().strip(), flush=True)
    if cache is None:
        replay(stage)
        env["LEAN_PATH"] = os.pathsep.join((str(stage), paths))
    else:
        cache = cache.resolve()
        for module in MODULES:
            source = ROOT / f"{module}.lean"
            if not source.is_file():
                source = ROOT / "proofs" / f"{module}.lean"
            if not (cache / f"{module}.olean").is_file():
                raise ValueError(f"No compiled dependency for {module}")
            if (cache / source.name).read_bytes() != source.read_bytes():
                raise ValueError(f"Different dependency source for {module}")
        print(f"Reused {len(MODULES)} compiled dependencies with matching sources.")
        env["LEAN_PATH"] = os.pathsep.join((str(stage), str(cache), paths))
    return lean, env


def rebuild(stage, lean, env, module, expected):
    local_module(stage, module)
    path = stage / f"{module}.lean"
    source = check_source(path)
    if re.findall(r"^(?:theorem|lemma)\s+([\w.]+)", source, re.M) != expected:
        raise ValueError(f"Unexpected public results in {module}")
    run_lean([lean, "-R", str(stage), "-o", str(path.with_suffix(".olean")), str(path)],
             env=env, cwd=ENVIRONMENT, stdout=sys.stderr, check=True)
    print("Rebuilt", module, flush=True)


def verify(stage, cache):
    lean, env = curve_environment(stage, cache)
    names = []
    for module, expected in NAMES.items():
        rebuild(stage, lean, env, module, expected)
        names.extend(expected)
    tests = check_source(ROOT / "tests" / "A066023CurveCountExamples.lean")
    audit = stage / "CurveCountAudit.lean"
    audit.write_text(tests + "\n" + "".join(
        f"#print axioms {NAMESPACE}{name}\n" for name in names
    ), encoding="utf-8")
    audit_axioms(lean, env, audit, NAMESPACE, names)
    print("Checked", tests.count("example "), "examples and theorem signatures.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--reuse", type=Path, metavar="DIR",
                        help="use previously compiled dependencies after comparing their sources")
    args = parser.parse_args()
    with TemporaryDirectory() as directory:
        verify(Path(directory), args.reuse)
