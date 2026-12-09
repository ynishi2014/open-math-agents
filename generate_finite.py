"""Emit Lean verification for the finite base cases from 2 to 5000."""

import gzip
import json
from pathlib import Path

ROOT = Path(__file__).resolve().parent


def power_trace(p, base, exponent):
    residues = []
    while exponent:
        exponent //= 2
        residues.append(pow(base, exponent, p))
    return "[" + ",".join(map(str, residues)) + "]"


def prime_declaration(i, nodes):
    p, base, factors = nodes[i]
    name = f"prime{i}"
    if p < 256:
        return f"private theorem {name} : Nat.Prime {p} := by decide"
    rows, proofs = [], []
    for q, e in factors:
        factor = nodes[q][0]
        exponent = (p-1)//factor
        residues = power_trace(p, base, exponent)
        rows.append(f"⟨{factor},{e},⟨{pow(base, exponent, p)},{residues}⟩⟩")
        proofs.append(f"prime{q}")
    fs = "[" + ",\n  ".join(rows) + "]"
    certified = "⟨" + ", ".join([*proofs, "trivial"]) + "⟩"
    top = power_trace(p, base, p-1)
    return (f"private theorem {name} : Nat.Prime {p} :=\n"
            f"  Pratt.lucas_sound {p} {base} {top} {fs} {certified} (by decide +kernel)")


def array_declaration(name, element_type, items):
    parts = []
    names = []
    for start in range(0, len(items), 48):
        portion = f"{name}Part{start // 48}"
        names.append(portion)
        rows = ",\n  ".join(",".join(items[i:min(i + 4, start + 48)])
                             for i in range(start, min(start + 48, len(items)), 4))
        parts.append(f"private def {portion} : Array {element_type} := #[\n  {rows}]\n")
    while len(names) > 1:
        names = ["(" + " ++ ".join(names[i:i + 2]) + ")" for i in range(0, len(names), 2)]
    parts.append(f"private def {name} : Array {element_type} := {names[0]}\n")
    return "\n".join(parts)


def certificate_dependencies(nodes, indices):
    needed = set()
    pending = list(indices)
    while pending:
        index = pending.pop()
        if index not in needed:
            needed.add(index)
            pending.extend(j for j, _ in nodes[index][2])
    return sorted(needed)


def extra_crt_modulus(n, nodes, row):
    """For an expensive row, find one more certified prime power dividing Φ₁₄(n)."""
    i, a, j, b = row
    step = nodes[i][0]**a * nodes[j][0]**b
    cost = (49 if b else 7) * (n**3 // step + 1)
    if cost <= 5000:
        return None
    remainder = (n**7 + 1) // ((n + 1) * step)
    refs = [(i, a), (j, b)] if b else [(i, a)]
    used = {nodes[k][0] for k, _ in refs}
    largest = 1
    extra = None
    for k, (prime, _, _) in enumerate(nodes):
        if prime in used or remainder % prime:
            continue
        power, exponent = prime, 1
        while remainder % (power * prime) == 0:
            power *= prime
            exponent += 1
        if power > largest:
            largest, extra = power, (k, exponent)
    return [*refs, extra] if extra else None


def prime_proofs(nodes, indices):
    return "\n\n".join(prime_declaration(i, nodes) for i in certificate_dependencies(nodes, indices))


def crt_section(n, nodes, refs, shared_primes=False):
    certs = "" if shared_primes else prime_proofs(nodes, (i for i, _ in refs))
    primes = [f"⟨{nodes[i][0]},prime{i}⟩" for i, _ in refs]
    values = ", ".join(f"({k},{e})" for k, (_, e) in enumerate(refs))
    return f"""{certs}

{array_declaration("primes", "PrimeValue", primes)}
private def refs : List Ref := [{values}]
private theorem checked : checkClasses primes {n} refs 1 0 = true := by decide +kernel

theorem gap {{n m : ℕ}} (hn : {n} ≤ n) (hN : n ≤ {n}) (lo : n < m) (hi : m < n^3) :
    ¬n^7+1∣m^7+1 := by
  have eq : n = {n} := by omega
  subst n
  intro hd
  exact classes_sound primes {n} lo hi hd refs 1 0 (by decide) (Nat.mod_one m).symm checked
"""


def join_section_gaps(cuts, prefix):
    start, end = cuts[0], cuts[-1] - 1
    lines = [f"theorem gap {{n m : ℕ}} (hn : {start} ≤ n) (hN : n ≤ {end}) "
             "(lo : n < m) (hi : m < n^3) : ¬n^7+1∣m^7+1 := by"]
    for lo, stop in zip(cuts[:-2], cuts[1:-1]):
        lines.extend([f"  by_cases h : n ≤ {stop-1}", f"  · exact {prefix}{lo}.gap (by omega) h lo hi"])
    lines.append(f"  exact {prefix}{cuts[-2]}.gap (by omega) hN lo hi")
    return "\n".join(lines)


def pratt_section(start, nodes, rows):
    """Prove each input separately, sharing Pratt witnesses within this module."""
    refs = [[(i, a), (j, b)] if b else [(i, a)] for i, a, j, b in rows]
    parts = [prime_proofs(nodes, (i for row in refs for i, _ in row))]
    for n, row in enumerate(refs, start):
        parts.extend([f"namespace Row{n}", crt_section(n, nodes, row, shared_primes=True), f"end Row{n}"])
    parts.append(join_section_gaps(range(start, start + len(rows) + 1), "Row"))
    return "\n\n".join(parts)


def finite_modules(stage, first=2, last=5000, certificate="a066023-through-5000.json.gz"):
    """Emit five-input Pratt checks before the hundred-input modules that import them."""
    with gzip.open(ROOT / "certificates" / certificate, "rt") as file:
        data = json.load(file)
    nodes, rows = data["nodes"], data["rows"]
    if len(rows) != last - first + 1:
        raise ValueError(f"expected one row for every n from {first} through {last}")
    modules = []
    for end in range(100 * ((first + 99) // 100), last + 1, 100):
        start = max(first, end - 99)
        extra = {}
        cuts = {*range(start, end + 1, 5), end + 1}
        for n in range(start, end + 1):
            refs = extra_crt_modulus(n, nodes, rows[n-first])
            if refs:
                extra[n] = refs
                cuts.update((n, n + 1))
        cuts = sorted(cuts)
        namespace = f"A066023.Finite.Interval{end}"
        header = ["import A066023MultiFinite", "set_option maxRecDepth 100000", "set_option maxHeartbeats 0"]
        parts = []
        for lo, stop in zip(cuts, cuts[1:]):
            if lo in extra:
                section = crt_section(lo, nodes, extra[lo])
            else:
                section = pratt_section(lo, nodes, rows[lo-first:stop-first])
            module = f"A066023Section{lo}To{stop-1}"
            body = [*header, f"namespace {namespace}.Part{lo}", section, f"end {namespace}.Part{lo}"]
            (stage / f"{module}.lean").write_text("\n\n".join(body) + "\n")
            modules.append(module)
            parts.append(f"import {module}")
        parts.append(f"namespace {namespace}")
        parts.extend([join_section_gaps(cuts, "Part"), f"end {namespace}"])
        module = f"A066023Interval{end}"
        (stage / f"{module}.lean").write_text("\n\n".join(parts) + "\n")
        modules.append(module)
    return modules
