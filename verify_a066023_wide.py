"""Rebuild the degree-eleven classification and audit the counting theorem."""

import argparse
from pathlib import Path
import re
from tempfile import TemporaryDirectory

from verify_a066023 import ROOT
from verify_a066023_curve import MODULES, NAMESPACE, audit_axioms
from verify_a066023_curve_count import check_source, curve_environment, rebuild

REQUIRED = {
    "WideGrid.impossible", "classification_degree_ten_eleven",
    "classification_degree_ten", "classification_degree_eleven",
    "classify_unity_through_eleven", "classify_plus_through_eleven",
    "degree_floor_twelve", "curve_twelfth_from_cover", "curve_twelfth_from_fixed_locus",
}


def sources(entry):
    """Return the local import closure in dependency order."""
    result = {}

    def visit(module):
        if module in result:
            return
        path = ROOT / f"{module}.lean"
        if not path.exists():
            path = ROOT / "proofs" / path.name
        for dependency in re.findall(r"^import (A066023\w+)", check_source(path), re.M):
            visit(dependency)
        result[module] = path

    visit(entry)
    return result


def verify(stage, cache, files):
    if not set(MODULES).issubset(files):
        raise ValueError("Incomplete degree-nine dependencies")
    lean, env = curve_environment(stage, cache)
    names = []
    count = 0
    for module, path in files.items():
        if module in MODULES:
            continue
        expected = re.findall(r"^(?:theorem|lemma)\s+([\w.]+)", check_source(path), re.M)
        rebuild(stage, lean, env, module, expected)
        prefix = "A066023." if module == "A066023Minimum" else NAMESPACE
        names.extend(prefix + name for name in expected)
        count += 1
    if len(names) != len(set(names)):
        raise ValueError("Duplicate theorem name in the audit")
    if missing := {NAMESPACE + name for name in REQUIRED}.difference(names):
        raise ValueError(f"Missing results: {sorted(missing)}")
    tests = check_source(ROOT / "tests" / "A066023WideExamples.lean")
    audit = stage / "WideAudit.lean"
    audit.write_text(tests + "\n" + "".join(
        f"#print axioms {name}\n" for name in names
    ), encoding="utf-8")
    audit_axioms(lean, env, audit, "", names)
    print("Checked", tests.count("example "), "examples and theorem signatures.")
    print(f"Verified {count} additional modules and {len(names)} public results.")
    print(f"Total local import closure: {len(files)} modules.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--reuse", type=Path, metavar="DIR",
                        help="reuse compiled degree-nine dependencies after comparing sources")
    parser.add_argument("--list", action="store_true", help="only list local Lean sources")
    args = parser.parse_args()
    files = sources("A066023WideTwelfth")
    if args.list:
        for path in files.values():
            print(path.relative_to(ROOT))
    else:
        with TemporaryDirectory() as directory:
            verify(Path(directory), args.reuse, files)
