"""Reconstruct polynomial witnesses and emit closed Lean kernel calculations.

The compressed input records coordinates on interpolation lattices. Each Lean
module checks its local divisibilities, bounds, factorization and residue test.
"""

import gzip
import itertools
import json
import math
from pathlib import Path
import sys

import flint as f

from verify_a066023_two_primes import (
    TERMS, interpolation_kernel, seven_quotients, require, RING as R, X as x,
    Y as y, U as T, PHI as phi, NONZERO_FACTORS as nz,
)

ROOT = Path(__file__).resolve().parent
sys.set_int_max_str_digits(100000)

def rows(poly, swap=False):
    d = poly.to_dict()
    (a, b) = poly.degrees()
    (a, b) = (int(a), int(b))

    def raw(j):
        arr = [int(d.get((j, i) if swap else (i, j), 0)) for i in range((b if swap else a) + 1)]
        while arr and (not arr[-1]):
            arr.pop()
        return arr
    return [raw(j) for j in range((a if swap else b) + 1)]

def stripped(P):
    es = []
    for h in nz:
        i = 0
        while True:
            (q, r) = divmod(P, h)
            if r:
                break
            i += 1
            P = q
        es.append(i)
    return (P, es)

def homogeneous(Q):
    terms = Q.compose(x - 1, y - 1).to_dict()
    h = min((i + j for (i, j) in terms))
    d = max((i + j for (i, j) in terms))
    return (int(h), [[int(terms.get((w - j, j), 0)) for j in range(w + 1)] for w in range(h, d + 1)])

def taylor(P, label, b):
    if label is None:
        v = rows(P.compose(y - 1, x))
        mod = T ** 7 + 1
    else:
        v = rows(P.compose(x, y - (-x) ** label))
        mod = phi
    for (j, a) in enumerate(v[:b]):
        (q, r) = divmod(f.fmpz_poly(a), mod ** (b - j))
        assert not r
        v[j] = list(map(int, q.coeffs()))
    return v

def positive(P, H, K, sign):
    coeffs = rows(P)
    bas = [(K + (K + 1) * T) ** j * (H * (1 + T)) ** (27 - j) for j in range(28)]
    polys = [(T + 1) ** 4 * phi ** 13 * math.comb(27, j) * H ** 27 for j in range(28)]
    for (j, coef) in enumerate(coeffs):
        A = f.fmpz_poly(coef) * T ** (3 * j) * sign
        for k in range(28):
            polys[k] += bas[j][k] * A
    out = [list(map(int, u.coeffs())) for u in polys]
    for r in out:
        v = 0
        for c in reversed(r):
            v = c + 5000 * v
            assert v >= 0
    assert sum((c * 5000 ** i for (i, c) in enumerate(out[0]))) > 0
    return out

def subset(polys, p):
    pts = [(a, b) for a in range(p) for b in range(p) if a != p - 1 or b != p - 1]
    dirs = [(1, b) for b in range(p)] + [(0, 1)]
    n = len(pts) + len(dirs)
    masks = []
    for P in polys:
        (Q, E) = stripped(P)
        (h, levels) = homogeneous(Q)
        bits = 0
        for (k, (a, b)) in enumerate(pts):
            if int(Q(a, b)) % p:
                bits |= 1 << k
        for (k, (a, b)) in enumerate(dirs):
            if sum((c * pow(a, h - j, p) * pow(b, j, p) for (j, c) in enumerate(levels[0]))) % p:
                bits |= 1 << len(pts) + k
        masks.append(bits)
    for k in range(1, len(polys) + 1):
        for ix in itertools.combinations(range(len(polys)), k):
            v = 0
            for z in ix:
                v |= masks[z]
            if v == (1 << n) - 1:
                return ix
    raise ValueError('failed subset')

def pack(row):
    q = [2 * c if c >= 0 else -2 * c - 1 for c in row]
    b = max(1, max(q, default=0).bit_length())
    v = 0
    for z in reversed(q):
        v = (v << b) + z
    return f'({b},{len(q)},{v})'

def packed_def(name, data, typ='private def'):
    return typ + ' ' + name + ' : Rows := unpackRows [\n' + ',\n'.join((pack(row) for row in data)) + ']\n'

def build(P, i, j, H, K, id, shared):
    compatible = 'SevenCompatible' if shared else 'Compatible'
    s = 'namespace R' + str(id) + '\n'

    def dec(name, d):
        nonlocal s
        s += packed_def(name, d)
    dec('v', rows(P))
    for (lab, order, tag) in [(i, 13, 'i'), (j, 13, 'j'), (None, 4, 'l')]:
        dec('q' + tag, seven_quotients(P) if shared and lab is None else taylor(P, lab, order))
        stmt = f'cycloCert v {lab} 13 q{tag}' if lab is not None else 'sevenCert v ql' if shared else 'linearCert v 4 ql'
        s += f'private theorem check{tag} : {stmt}=true := by decide +kernel\n'
    for (sign, tag) in [(1, 'p'), (-1, 'm')]:
        dec('c' + tag, positive(P, H, K, sign))
        s += f'private theorem check{tag} : cellCert v c{tag} {H} {K} ({sign})=true := by decide +kernel\n'
    (Q, e) = stripped(P)
    (deg, terms) = homogeneous(Q)
    while terms and terms[-1] == []:
        terms.pop()
    dec('hom', terms)
    s += f'def core : Core := ⟨{deg},hom⟩\n'
    s += 'private def factors : List ℕ := [' + ','.join(map(str, e)) + ']\n'
    s += 'private theorem checkc : coreCert v core factors=true := by decide +kernel\n'
    s += f'theorem valid : {compatible} {i} {j} {H} {K} core :=\n  ⟨v,qi,qj,ql,cp,cm,factors,by decide +kernel,checki,checkj,checkl,checkp,checkm,checkc⟩\n'
    return s + 'end R' + str(id) + '\n'

def emit(stage, rec, shared):
    compatible = 'SevenCompatible' if shared else 'Compatible'
    prefix = 'A066023SevenCell' if shared else 'A066023Cell'
    dep = 'A066023SevenContext' if shared else 'A066023Record'
    (i, j) = rec['labels']
    (num, den) = interpolation_kernel(tuple(rec['labels']), rec['pivots'])
    files = []
    for c in rec['cells']:
        (H, K, p) = (c['h'], c['k'], c['prime'])
        name = f'{prefix}{i}{j}H{H}K{K}'
        projected = f.fmpz_mat(c['coordinates']) * num
        v = projected / den
        require(v * den == projected, 'nonintegral witness')
        polys = [R.from_dict({a: z for (a, z) in zip(TERMS, row) if z}) for row in v.tolist()]
        ix = subset(polys, p)
        s = f'import {dep}\nset_option maxRecDepth 100000\nset_option maxHeartbeats 0\nnamespace A066023.Kronecker.' + name + '\n'
        for (k, a) in enumerate(ix):
            s += build(polys[a], i, j, H, K, k, shared)
        cs = [f'R{k}.core' for k in range(len(ix))]
        s += 'def family : List Core := [' + ','.join(cs) + ']\n'
        s += f'theorem valid (c : Core) (hc : c∈family) : {compatible} {i} {j} {H} {K} c := by\n  simp only [family,List.mem_cons,List.not_mem_nil,or_false] at hc\n'
        s += '  rcases hc with ' + '|'.join(['rfl'] * len(ix)) + '\n' + ''.join((f'  · exact R{k}.valid\n' for k in range(len(ix))))
        s += f'theorem separate : isolated {p} family=true := by decide +kernel\n'
        s += 'end A066023.Kronecker.' + name + '\n'
        (stage / (name + '.lean')).write_text(s)
        files.append(name)
    return files

def pair_module(stage, r, shared):
    prefix = 'A066023Seven' if shared else 'A066023'
    gap = 'sevenGap' if shared else 'gap'
    candidate = 'SevenCandidate' if shared else 'Candidate'
    dep = 'A066023SevenContext' if shared else 'A066023PairContext'
    (i, j) = r['labels']
    name = f'{prefix}Pair{i}{j}'
    cells = {(c['h'], c['k']): c['prime'] for c in r['cells']}
    modules = {(h, k): f'{prefix}Cell{i}{j}H{h}K{k}' for (h, k) in cells}
    s = f'import {dep}\n' + ''.join((f'import {m}\n' for m in modules.values()))
    s += f'\nnamespace A066023.Kronecker\nset_option maxHeartbeats 2000000\ntheorem {gap}{i}{j} (w : {candidate} {i} {j}) : False := by\n'
    s += '  have lo : (0:ℤ) ≤ w.m := by positivity\n  have hi : (w.m:ℤ)<(w.n:ℤ)^3 := by exact_mod_cast w.upper\n'

    def tree(h, k, pre):
        nonlocal s
        if (h, k) in cells:
            m = modules[h, k]
            p = cells[h, k]
            s += pre + f'exact w.on_cell (H:={h}) (K:={k}) (p:={p}) (by decide) {m}.family {m}.separate {m}.valid (by decide) (by omega) (by omega)\n'
        else:
            if h >= 64:
                raise ValueError('missing cell')
            s += pre + f'by_cases h{h} : ({h * 2}:ℤ)*w.m < ({k * 2 + 1}:ℤ)*(w.n:ℤ)^3\n'
            for t in (0, 1):
                off = len(s)
                tree(h * 2, k * 2 + t, pre + '  ')
                s = s[:off] + pre + '· ' + s[off + len(pre) + 2:]
    tree(1, 0, '  ')
    s += 'end A066023.Kronecker\n'
    (stage / (name + '.lean')).write_text(s)
    return (name, list(modules.values()))


def generate(stage, shared=False):
    filename = "a066023-with-seven.json.gz" if shared else "a066023-two-primes.json.gz"
    with gzip.open(ROOT / "certificates" / filename, "rt") as stream:
        records = json.load(stream)["pairs"]
    expected = [p for p in itertools.combinations(range(7), 2) if p[1] >= 4]
    require([tuple(r["labels"]) for r in records] == expected, "missing residue pair")
    cells, pairs = [], []
    for record in records:
        cells.extend(emit(stage, record, shared))
        name, _ = pair_module(stage, record, shared)
        pairs.append(name)
    return cells, pairs
