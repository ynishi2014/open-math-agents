"""Rebuild only the import closure for the fixed locus, separate from H1."""

import argparse
from pathlib import Path
import re
import subprocess
import sys
from tempfile import TemporaryDirectory

import verify_a066023_joint_radical as joint

LOCAL = ("JointArithmetic", "SixLines", "IntermediateCurve", "IntermediateResult")


def closure():
    files = {}

    def visit(module):
        if module in files:
            return
        root = joint.PROJECT if module.startswith("OAI.") else joint.LOCAL
        path = root.joinpath(*module.split(".")).with_suffix(".lean")
        for dep in joint.IMPORT.findall(path.read_text()):
            if dep.startswith("OAI.") or dep in LOCAL:
                visit(dep)
            elif dep.split(".")[0] not in {"Lean", "Mathlib"}:
                raise ValueError(f"Unclassified import {dep} in {path}")
        files[module] = root, path

    visit(LOCAL[-1])
    if len(files) != 648 + len(LOCAL) or not set(LOCAL).issubset(files):
        raise ValueError("Unexpected import closure")
    return files


def verify(files, stage, reuse):
    if (joint.PROJECT / "lean-toolchain").read_text().strip() != f"leanprover/lean4:v{joint.VERSION}":
        raise ValueError("Unexpected upstream version")
    search = [stage, *(pkg / joint.LIB for pkg in joint.package_dirs())]
    if reuse:
        search.insert(1, joint.OUT)
    names = [joint.UPSTREAM]
    for i, (module, (root, path)) in enumerate(files.items(), 1):
        if module in LOCAL:
            source = path.read_text()
            if re.search(r"\b(sorry|admit|axiom|native_decide)\b", source):
                raise ValueError(f"Unproved declaration in {path}")
            names.extend(joint.JOINT + name for name in joint.DECL.findall(source))
        elif reuse:
            continue
        if i % 25 == 0 or module in LOCAL:
            print(f"{i}/{len(files)} {module}", file=sys.stderr)
        out = stage.joinpath(*module.split(".")).with_suffix(".olean")
        out.parent.mkdir(parents=True, exist_ok=True)
        joint.lean(["-DautoImplicit=false", "-R", root, "-o", out, path],
                   search, check=True, stdout=sys.stderr)
    if names[-1] != joint.JOINT + "intermediate_fixed_locus":
        raise ValueError("Missing fixed locus")
    audit = stage / "LocusAudit.lean"
    audit.write_text("import IntermediateResult\n" + "".join(
        f"#print axioms {name}\n" for name in names))
    result = joint.lean([audit], search, check=True, text=True, stdout=subprocess.PIPE)
    reports = joint.check_axioms(names, result.stdout)
    print(f"Lean {joint.VERSION} | mathlib {joint.MATHLIB}")
    print(f"openai/math {joint.COMMIT}")
    print(f"{len(files)} modules | {len(reports)} axiom reports | reuse OAI: {reuse}")
    print(*reports, sep="\n")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--list", action="store_true", help="list local and upstream sources")
    parser.add_argument("--reuse", action="store_true", help="use existing OAI object files")
    args = parser.parse_args()
    files = closure()
    if args.list:
        for root, path in files.values():
            if root == joint.PROJECT:
                print("lean/" + str(path.relative_to(root)))
            else:
                print(path.relative_to(joint.ROOT))
    else:
        with TemporaryDirectory() as directory:
            verify(files, Path(directory), args.reuse)
