#!/usr/bin/env python3
"""Replay the joint radical specialization and H1 finiteness in Lean 4.34.1.

--prepare installs the isolated toolchain, source archives and mathlib cache.
--interface stops short of the long proof of JointRadicalBound.
By default the actual proof in LinearForms.Bounds is required.
"""

import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
from tempfile import TemporaryDirectory

from lean_guard import run_lean
from verify_a066023 import ALLOWED_AXIOMS
from verify_a066023_output_degree import MODULES, NAMESPACE, SPECIFICATION

ROOT = Path(__file__).resolve().parent
PROOFS = ROOT / "proofs"
LOCAL = PROOFS / "joint-radical"
WORK = Path(os.environ.get("A066023_JOINT_WORK", ROOT / ".a066023-work/joint")).resolve()
PROJECT = WORK / "lean"
PACKAGES = PROJECT / ".lake/packages"
LIB = Path(".lake/build/lib/lean")
OUT = PROJECT / LIB
VERSION = "4.34.1"
TC = WORK / f"lean-{VERSION}-linux"
COMMIT = "0a7d702ba75db81ba09de7600adeefcd637588c1"
MATHLIB = "d13f23b723b8a846827a245b89c10fc7d3f11612"
FORMS = "OAI.NumberTheory.Vojta.Unbounded.LinearForms."
UPSTREAM = FORMS + "jointRadicalBound"
JOINT = "A066023.Joint."
IMPORT = re.compile(r"^(?:(?:public|private|meta|all) )*import (?:all )?([\w.]+)", re.M)
DECL = re.compile(r"^theorem\s+([\w.]+)", re.M)
JOINT_MODULES = ("JointArithmetic", "SixLines", "IntermediateCurve", "CandidateImage",
                 "IntegerPullback", "UniformCover", "CandidateFiniteness", "JointResults")


def sha256(path):
    digest = hashlib.sha256()
    with path.open("rb") as stream:
        for chunk in iter(lambda: stream.read(1 << 20), b""):
            digest.update(chunk)
    return digest.hexdigest()


def archive(name, url):
    hashes = ROOT / "certificates/a066023-joint-archives.sha256"
    expected = {f: h for h, f in (line.split() for line in hashes.read_text().splitlines())}
    path = WORK / name
    if not path.exists():
        tmp = path.with_suffix(path.suffix + ".part")
        subprocess.run(["curl", "-fsSL", "--retry", "2", "-o", tmp, url], check=True)
        if sha256(tmp) != expected[name]:
            raise ValueError(f"SHA-256 mismatch for {tmp}")
        tmp.replace(path)
    elif sha256(path) != expected[name]:
        raise ValueError(f"SHA-256 mismatch for {path}")
    return path


def packages(project):
    return {p["name"]: p for p in json.loads((project / "lake-manifest.json").read_text())["packages"]}


def package_dirs():
    locked = packages(PROJECT)
    if locked["mathlib"]["rev"] != MATHLIB:
        raise ValueError("Unexpected mathlib revision")
    for name, pkg in packages(PACKAGES / "mathlib").items():
        if locked[name]["rev"] != pkg["rev"]:
            raise ValueError(f"Lockfiles disagree on {name}")
        yield PACKAGES / name
    yield PACKAGES / "mathlib"


def install_package(pkg):
    name = pkg["name"]
    url = pkg["url"].removesuffix(".git").replace("github.com", "codeload.github.com")
    path = archive(f"{name}.tar.gz", url + "/tar.gz/" + pkg["rev"])
    target = PACKAGES / name
    target.mkdir(parents=True, exist_ok=True)
    subprocess.run(["tar", "-xzf", path, "-C", target, "--strip-components=1"], check=True)


def lean(args, search, **options):
    env = os.environ.copy()
    env.update(LEAN_SYSROOT=str(TC), LEAN_NUM_THREADS="1",
               PATH=str(TC / "bin") + os.pathsep + env["PATH"],
               MATHLIB_CACHE_DIR=str(WORK / "cache"),
               LEAN_SRC_PATH=os.pathsep.join(map(str, package_dirs())),
               LEAN_PATH=os.pathsep.join(map(str, search)))
    return run_lean([TC / "bin/lean", *args], cwd=PROJECT, env=env, **options)


def mathlib_cache():
    # Run the pinned Cache.Main with the interpreter. No Lake build workers.
    tools = WORK / "cache-tools"
    tools.mkdir(exist_ok=True)
    seen = set()

    def build(name):
        if name in seen or not name.startswith(("Cache.", "Batteries.")):
            return
        seen.add(name)
        base = PACKAGES / ("mathlib" if name.startswith("Cache.") else "batteries")
        rel = Path(*name.split("."))
        path = (base / rel).with_suffix(".lean")
        for dep in IMPORT.findall(path.read_text()):
            build(dep)
        if name != "Cache.Main":
            dest = (tools / rel).with_suffix(".olean")
            dest.parent.mkdir(parents=True, exist_ok=True)
            lean(["-R", base, "-o", dest, path], [tools], check=True)

    build("Cache.Main")
    lean(["--run", PACKAGES / "mathlib/Cache/Main.lean",
          "--repo=leanprover-community/mathlib4", "get"], [tools], check=True)


def prepare():
    WORK.mkdir(parents=True, exist_ok=True)
    tc = archive("lean.tar.zst", "https://github.com/leanprover/lean4/releases/download/"
                 f"v{VERSION}/lean-{VERSION}-linux.tar.zst")
    if not (TC / "bin/lean").is_file():
        subprocess.run(["tar", "--zstd", "-xf", tc, "-C", WORK], check=True)
    src = archive("openai.tar.gz", f"https://codeload.github.com/openai/math/tar.gz/{COMMIT}")
    members = ("lean-toolchain", "lakefile.lean", "lake-manifest.json",
               "OAI/NumberTheory", "OAI/RingTheory/AdditivePolynomial.lean",
               "OAI/LinearAlgebra/Determinant/Jacobi.lean", "OAI/LinearAlgebra/Unitriangular/Basic.lean")
    subprocess.run(["tar", "-xzf", src, "-C", WORK, "--strip-components=1",
                    *(f"math-{COMMIT}/lean/{member}" for member in members)], check=True)
    install_package(packages(PROJECT)["mathlib"])
    for pkg in packages(PACKAGES / "mathlib").values():
        install_package(pkg)
    mathlib_cache()


# Stage only name changes required by the newer mathlib. Leave the original
# 4.33.1 proof modules untouched.
PORT = {
    "A066023OutputMarks": (("prod_le_prod (fun i", "prod_le_prod₀ (fun i"),),
}


def source(name):
    if name.startswith("OAI."):
        return PROJECT, PROJECT.joinpath(*name.split(".")).with_suffix(".lean")
    root = PROOFS if name in MODULES else LOCAL
    path = root / (name + ".lean")
    if name in PORT:
        content = path.read_text()
        for old, new in PORT[name]:
            if content.count(old) != 1:
                raise ValueError(f"Expected one occurrence of {old!r} in {path}")
            content = content.replace(old, new)
        root = WORK / "port"
        root.mkdir(exist_ok=True)
        path = root / path.name
        if not path.exists() or path.read_text() != content:
            path.write_text(content)
    return root, path


def dependency_order(interface):
    graph = {}

    def visit(name):
        if name in graph:
            return
        _, path = source(name)
        deps = [m for m in IMPORT.findall(path.read_text())
                if m.startswith("OAI.") or m in JOINT_MODULES or m in MODULES]
        for dep in deps:
            visit(dep)
        graph[name] = deps

    # OutputRank is a companion proof outside the final theorem’s import chain.
    for module in MODULES:
        visit(module)
    visit("CandidateFiniteness" if interface else "JointResults")
    count = sum(m.startswith("OAI.") for m in graph)
    if count != (22 if interface else 648) or not set(MODULES).issubset(graph):
        raise ValueError(f"Incomplete import graph ({count} OAI modules)")
    return graph


def olean(name):
    return OUT.joinpath(*name.split(".")).with_suffix(".olean")


def compile_module(name, deps, search, rebuild):
    base, path = source(name)
    dest = olean(name)
    if name not in JOINT_MODULES and not rebuild and dest.exists():
        inputs = [path, *(olean(dep) for dep in deps)]
        if all(p.stat().st_mtime_ns <= dest.stat().st_mtime_ns for p in inputs):
            return
    dest.parent.mkdir(exist_ok=True, parents=True)
    options = ["-DmaxHeartbeats=1200000"] if name in MODULES else ["-DautoImplicit=false"]
    lean([*options, "-R", base, "-o", dest, path], search, check=True)


# Besides auditing transitive axioms, require the original quantifiers.
# In particular, the final theorem has no input of type JointRadicalBound.
CHECKS = """
open A066023.Joint
open OAI.NumberTheory.Vojta.Unbounded.LinearForms

example (h : JointRadicalBound) :
    {z : ℕ × ℤ | Candidate z.1 z.2}.Finite := finite_of_joint h
example : ¬ Intermediate 2 8 := by unfold Intermediate; decide
example : rad (factors 1 1) = 2 := by
  rw [rad, show factors 1 1 = 2^2 by decide,
      Nat.primeFactors_pow _ (by decide), Nat.prime_two.primeFactors, Finset.prod_singleton]
example : rad (factors 2 8) = 2 * 3 * 43 * 5419 := by
  rw [rad_cancel (by decide) (by decide) (by decide), rad,
    show 2*8*(8^7+1) = 2^4 * 3^2 * 43 * 5419 by decide]
  have h43 : Nat.Prime 43 := by norm_num
  have h5419 : Nat.Prime 5419 := by norm_num
  rw [Nat.primeFactors_mul (by decide) (by decide), Nat.primeFactors_mul (by decide) (by decide),
    Nat.primeFactors_mul (by decide) (by decide), Nat.primeFactors_pow _ (by decide),
    Nat.primeFactors_pow _ (by decide), Nat.prime_two.primeFactors,
    Nat.prime_three.primeFactors, h43.primeFactors, h5419.primeFactors]
  norm_num [Finset.prod_insert, Finset.union_singleton]
"""

FULL_CHECKS = """
example : ∃ (P : MvPolynomial (Fin 2) ℚ) (B : ℝ), P ≠ 0 ∧
    ∀ n m : ℕ, 2 ≤ n → 2 ≤ m →
      MvPolynomial.aeval ![-(n : ℚ)^7, -(m : ℚ)^7] P ≠ 0 →
      (1 - 1 / 14) * (7 * (Real.log n + Real.log m)) ≤
        Real.log ((∏ p ∈ (n*m*(n^7+1)*(m^7+1)).primeFactors, p : ℕ) : ℝ) + B :=
  sixLines

example : ∃ P : MvPolynomial (Fin 2) ℚ, P ≠ 0 ∧
    ∀ n m : ℕ, 1 < n → n < m → m < n^3 → n^7+1 ∣ m^7+1 →
      MvPolynomial.aeval ![(n : ℚ), (m : ℚ)] P = 0 := by
  obtain ⟨P, hp, hs⟩ := intermediate_on_curve
  exact ⟨P, hp, fun n m hn hm hu hd => hs n m ⟨hn, hm, hu, hd⟩⟩

example : {z : ℕ × ℤ | 2 ≤ z.1 ∧ 1 < z.2 ∧ z.2 ≤ (z.1 : ℤ)^2 - z.1 ∧
    ∃ S : Finset ℕ, S ⊆ Finset.range 7 ∧ S.card = 3 ∧
      (∑ j ∈ Finset.range 7, (-(z.1 : ℤ))^j) ∣
        ∏ i ∈ S, (z.2 - ∑ j ∈ Finset.range i, (-(z.1 : ℤ))^j)}.Finite :=
  h1_finite
"""


def check_axioms(names, report):
    lines = []
    for name in names:
        match = re.search(rf"'{re.escape(name)}' depends on axioms: \[([^\]]+)\]", report)
        if match:
            axioms = [x.strip() for x in match[1].split(",")]
            if set(axioms) - ALLOWED_AXIOMS:
                raise ValueError(f"Unexpected axioms for {name}: {axioms}")
            lines.append(f"'{name}' depends on axioms: [{', '.join(axioms)}]")
        elif f"'{name}' does not depend on any axioms" in report:
            lines.append(f"'{name}' does not depend on any axioms")
        else:
            raise ValueError(f"Missing axiom report for {name}")
    return lines


def audit(interface, search):
    local = JOINT_MODULES[:-1] if interface else JOINT_MODULES
    names = []
    for module in (*MODULES, *local):
        content = source(module)[1].read_text()
        if re.search(r"\b(sorry|admit|axiom)\b", content):
            raise ValueError(f"Unproved declaration in {module}")
        prefix = NAMESPACE if module in MODULES else JOINT
        names.extend(prefix + name for name in DECL.findall(content))
    if not interface:
        names.append(UPSTREAM)
    imports = "".join(f"import {name}\n" for name in (*MODULES, *local))
    checks = SPECIFICATION + CHECKS + ("" if interface else FULL_CHECKS)
    with TemporaryDirectory(dir=WORK) as tmp:
        audit_file = Path(tmp) / "JointAudit.lean"
        audit_file.write_text(imports + checks + "".join(f"#print axioms {n}\n" for n in names))
        result = lean([audit_file], search, text=True, stdout=subprocess.PIPE,
                      stderr=subprocess.STDOUT)
    if result.returncode:
        raise RuntimeError(result.stdout)
    return check_axioms(names, result.stdout)


def verify(interface, rebuild):
    version = (PROJECT / "lean-toolchain").read_text().strip()
    if version != f"leanprover/lean4:v{VERSION}":
        raise ValueError(f"Wrong Lean version: {version}")
    search = [OUT, *(pkg / LIB for pkg in package_dirs())]
    graph = dependency_order(interface)
    for i, (module, deps) in enumerate(graph.items(), 1):
        if module in JOINT_MODULES or i % 25 == 0:
            print(f"{i}/{len(graph)} {module}", file=sys.stderr)
        compile_module(module, deps, search, rebuild)
    lines = audit(interface, search)
    mode = "interface (JointRadicalBound is a premise)" if interface else "full (LinearForms.Bounds)"
    return "\n".join([f"Lean {VERSION} | mathlib {MATHLIB}", f"openai/math {COMMIT}",
                      f"{mode} | {len(graph)} modules | {len(lines)} axiom reports", *lines]) + "\n"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--prepare", action="store_true", help="install pinned dependencies and exit")
    parser.add_argument("--interface", action="store_true", help="check the implication only")
    parser.add_argument("--rebuild", action="store_true", help="ignore OAI and output-degree checkpoints")
    parser.add_argument("--report", type=Path, help="write axiom reports only after successful verification")
    args = parser.parse_args()
    if args.prepare:
        prepare()
        return
    if not (TC / "bin/lean").is_file() or not (PACKAGES / "mathlib" / LIB / "Mathlib.olean").is_file():
        parser.error("Run with --prepare first.")
    report = verify(args.interface, args.rebuild)
    if args.report:
        args.report.write_text(report)
    else:
        print(report, end="")


if __name__ == "__main__":
    main()
