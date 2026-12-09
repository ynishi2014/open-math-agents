"""Build and audit the third-residue theorem in a pinned Left to Solve environment."""

import argparse
import hashlib
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

from generate_finite import finite_modules
from generate_a066023_pairs import generate
from lean_guard import run_lean

ROOT = Path(__file__).resolve().parent
UPSTREAM = {
    "OMAStatements.S_oeis_a066023": ("statements/oeis-a066023.lean",
        "8516befd9e355174900575a89d4294cd204e06fdcadf0f78378864ce9bcaf54f"),
    "OMAReductions.R_oeis_a066023_R1": ("reductions/oeis-a066023.R1.lean",
        "eda390ead68630414b44b18abfed989532f9a1452d3e9cf223d12f3d4e76523d"),
}
THEOREMS = ("A066023.needs_third_cyclotomic_residue", "A066023.three_prime_factors_except_seven",
            "A066023.cube_of_at_most_two_except_seven")
IMPORT = re.compile(r"^(?:public )?import (?:all )?([\w.]+)", re.MULTILINE)
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


def source_file(stage, name):
    return stage.joinpath(*name.split(".")).with_suffix(".lean")


def prepare(stage, project):
    for name, (relative, digest) in UPSTREAM.items():
        data = (project / relative).read_bytes()
        if hashlib.sha256(data).hexdigest() != digest:
            raise ValueError(f"Upstream file differs from the pinned source: {relative}")
        target = source_file(stage, name)
        target.parent.mkdir(parents=True, exist_ok=True)
        target.write_bytes(data)
    for source in (ROOT / "lean").glob("*.lean"):
        shutil.copyfile(source, stage / source.name)
    finite_modules(stage)
    generate(stage)
    generate(stage, shared=True)
    audit = ["import A066023ThirdResidue", *(f"#print axioms {name}" for name in THEOREMS)]
    source_file(stage, "Audit").write_text("\n".join(audit) + "\n")


def build_order(stage, name, done):
    if name in done:
        return
    done.add(name)
    source = source_file(stage, name)
    for dep in IMPORT.findall(source.read_text()):
        if dep.startswith(("A066023", "OMAStatements.", "OMAReductions.")):
            yield from build_order(stage, dep, done)
    yield source


def verify(project):
    environment = project / ".oma" / "formal-conjectures"
    lake = shutil.which("lake") or str(Path.home() / ".elan/bin/lake")
    def lake_env(*args):
        return subprocess.check_output([lake, "env", *args], cwd=environment, text=True).strip()
    lean_path = lake_env("printenv", "LEAN_PATH")
    lean = lake_env("which", "lean")
    with tempfile.TemporaryDirectory(prefix="a066023-proof-") as tmp:
        stage = Path(tmp).resolve()
        prepare(stage, project)
        env = dict(os.environ, LEAN_PATH=os.pathsep.join([str(stage), lean_path]))
        for source in build_order(stage, "Audit", set()):
            print(source.stem, flush=True)
            result = run_lean([lean, "-R", str(stage), "-o", str(source.with_suffix(".olean")), str(source)],
                              cwd=environment, env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
            if result.returncode:
                raise RuntimeError(result.stdout)
            if source.stem == "Audit":
                print(result.stdout)
                for name in THEOREMS:
                    match = re.search(rf"'{re.escape(name)}' depends on axioms: \[([^\]]*)\]", result.stdout)
                    if not match or set(match[1].split(", ")) - ALLOWED_AXIOMS:
                        raise ValueError(f"Unexpected axiom audit for {name}")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("project", type=Path, help="pinned open-math-agents checkout with its .oma environment")
    verify(parser.parse_args().project.resolve())
