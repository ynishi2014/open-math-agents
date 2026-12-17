"""Check the one-file proof of infinitely many second-solution exceptions."""

import argparse
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory

from lean_guard import run_lean

ROOT = Path(__file__).resolve().parent
PROJECT = ROOT / "open-math-agents/.oma/formal-conjectures"
SOURCE = ROOT / "proofs/A066023SecondFamily.lean"
THEOREMS = """mark_mul mark_seven seven_product pair linear_factor fourth_lt lt_fifth
two_labels divides family increasing two_solutions infinitely_many""".split()


def verify(project):
    source = SOURCE.read_text(encoding="utf-8")
    if re.search(r"\b(sorry|admit|axiom|native_decide)\b", source):
        raise ValueError("Unproved declaration")
    if re.findall(r"^(?:theorem|lemma)\s+([\w.]+)", source, re.M) != THEOREMS:
        raise ValueError("Unexpected theorem list")
    if re.findall(r"^import (.+)", source, re.M) != ["Mathlib"]:
        raise ValueError("The standalone proof should only import Mathlib")
    lake = shutil.which("lake") or str(Path.home() / ".elan/bin/lake")
    lean, paths = json.loads(subprocess.check_output(
        [lake, "env", sys.executable, "-c",
         "import os,shutil,json;print(json.dumps([shutil.which('lean'),os.environ['LEAN_PATH']]))"],
        cwd=project, text=True))
    names = ["A066023.SecondFamily." + name for name in THEOREMS]
    with TemporaryDirectory() as directory:
        path = Path(directory) / SOURCE.name
        path.write_text(source + "\n" + "".join(f"#print axioms {n}\n" for n in names),
                        encoding="utf-8")
        check = run_lean([lean, str(path)], cwd=project, env=dict(os.environ, LEAN_PATH=paths),
                         stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
    if check.returncode:
        raise RuntimeError(check.stdout)
    print((project / "lean-toolchain").read_text().strip())
    for name in names:
        match = re.search(rf"'{re.escape(name)}' depends on axioms: \[([^\]]+)\]", check.stdout)
        if match:
            axioms = {a.strip() for a in match[1].split(",")}
            if axioms - {"propext", "Classical.choice", "Quot.sound"}:
                raise ValueError(f"Unexpected axioms for {name}: {axioms}")
            print(match.group().replace("\n", " "))
        elif f"'{name}' does not depend on any axioms" in check.stdout:
            print(f"'{name}' does not depend on any axioms")
        else:
            raise ValueError(f"Missing axiom report for {name}")
    print(f"Checked {len(names)} theorems and {source.count('example ')} examples.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--project", type=Path, default=PROJECT, help="prepared Lean project")
    verify(parser.parse_args().project.resolve())
