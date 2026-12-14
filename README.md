# OEIS A066023: exceptions have density zero, given OpenAI's truncated Vojta theorem

For an integer $n>1$, let $a(n)$ be the least $m>n$ such that $n^7+1$ divides $m^7+1$. R. J. Mathar conjectured that $a(n)=n^3$ ([OEIS A066023](https://oeis.org/A066023)). Call a pair of integers an **intermediate solution** if

$$1<n<m<n^3,\qquad n^7+1\mid m^7+1 .$$

The conjecture says there are none.

**Status: paper arguments, not refereed. Only the part named below is formalized in Lean.** It depends on the truncated Vojta inequality that OpenAI published with a Lean proof on 12 December 2026. It does **not** prove the conjecture, and it does not show that the exceptions are finite in number.

## Result

Assume OpenAI's theorem [`truncated_height_inequality`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Vojta/Main.lean#L44-L65) (commit `0a7d702`). Then there is one nonzero polynomial $P\in\mathbb Q[X,Y]$ with $P(n,m)=0$ for every intermediate solution. Combined with a count of integer points on a fixed curve, this gives:

| Statement | Result |
|---|---|
| Number of $n\le N$ with $a(n)\ne n^3$ | $O(N^{1/10})$ |
| Natural density of $n$ with $a(n)=n^3$ | $1$ |
| Perfect powers | there is $L$ such that $a(b^k)=b^{3k}$ for all integers $b\ge2$ and $k>L$ |
| Intermediate solutions with $n+1\mid m+1$, $n\le N$ | $O(\log N)$ |

The polynomial $P$, the implied constants and $L$ are not computed.

The full argument is in [proofs/A066023-vojta-density.md](proofs/A066023-vojta-density.md) (in Japanese, like the other notes here).

## The six-line argument

No blow-up is needed. Take $Y=\mathbb P^1\times\mathbb P^1$ over $\mathbb Q$ with coordinates $x,y$ and

$$D=\sum_{a\in\{0,1,\infty\}}\big(\{x=a\}+\{y=a\}\big),\qquad K_Y+D\sim\mathcal O(1,1)=A .$$

For an intermediate solution use the point $R=(-n^7,-m^7)$. A prime meets $D$ at $R$ exactly when it divides $nm(n^7+1)(m^7+1)$. Because $n^7+1$ divides $m^7+1$, and the truncated counting function counts each prime once,

$$N^{(1)}(D,R)=\log\operatorname{rad}\big(nm(m^7+1)\big)\le\log n+8\log m+\log 2,\qquad h_{K_Y+D}(R)=h_A(R)=7(\log n+\log m).$$

The difference is at least $6\log n-\log m-\log2>3\log n-\log 2$. With $\varepsilon=1/14$ the inequality

$$h_{K_Y+D}(R)\le N^{(1)}(D,R)+\varepsilon h_A(R)+C$$

bounds $n$ for every $R$ outside the proper closed exceptional set $Z$. A nonzero polynomial vanishing on $Z$, pulled back by $(X,Y)\mapsto(-X^7,-Y^7)$ and multiplied by $X-n_0$ for the finitely many remaining inputs $n_0$, gives $P$.

The same note also checks the hypotheses for the blow-up of $\mathbb P^1\times\mathbb P^1$ at the 49 points $x^7+1=y^7+1=0$, where the height of the exceptional divisor at an intermediate solution is exactly $7\log n$. Either model suffices.

## From one curve to the count

On a fixed curve $P(n,m)=0$, Siegel's theorem reduces the intermediate solutions to finitely many polynomial families $n=g(z)$ and finitely many sequences given by powers of a unit in a real quadratic field. A classification of polynomial solutions of $G^7+1\mid H^7+1$ excludes $\deg g\le 9$, which gives the exponent $1/10$. See [proofs/A066023-fixed-curve-count.md](proofs/A066023-fixed-curve-count.md), [proofs/A066023-fixed-curve-powers.md](proofs/A066023-fixed-curve-powers.md), [proofs/A066023-fixed-curve-denominator.md](proofs/A066023-fixed-curve-denominator.md) and [proofs/A066023-profinite-density.md](proofs/A066023-profinite-density.md).

## Second result: the H1 branch has finitely many candidates

Added 14 December 2026. Same status as above: it depends on OpenAI's theorem and on a paper-level application. **H1 itself remains open**: this does not show that there are no candidates.

Write $F=\Phi_{14}$ and $s_i(X)=\sum_{j<i}(-X)^j$. An **H1 candidate** is a pair of integers with

$$n\ge2,\qquad 1<t\le n^2-n,\qquad F(n)\mid\prod_{i\in I}\big(t-s_i(n)\big)$$

for some three-element set $I\subseteq\{0,\dots,6\}$. It corresponds to an intermediate solution $m=(n+1)t-1$ with $n+1\mid m+1$ whose residues take three of the seven values.

**Claim.** Given OpenAI's `truncated_height_inequality`, the set of H1 candidates is finite. No bound on $n$ is obtained from that theorem.

The argument has two parts.

1. **Geometry, on paper.** [proofs/A066023-three-block-vojta.md](proofs/A066023-three-block-vojta.md) blows up the Hirzebruch surface $\mathbb F_2$ at 18 points defined over $\mathbb Q$. At a candidate the truncated count is zero, $h_{K+D}=3\log n$ and $h_A=2\log n$, so $n$ is bounded outside a proper closed exceptional set.
2. **Exceptional curves, in Lean.** A candidate with large $n$ cannot lie on a curve of small degree and height. For a nonzero $G\in\mathbb Z[X,T]$ vanishing at a candidate, with $d=\deg_T G\ge1$ and largest coefficient $H$,

$$\log_2 n\le 2^{17}d^2\log_2(2d)+18d\log_2 H .$$

   If $G$ has total degree at most $u$ and coefficient sum at most $2^u$, then $G(n,t)\ne0$ whenever $\log_2 n\ge 2^{18}(u+1)^2\big(1+\lceil\log_2(u+1)\rceil\big)$. There is no restriction on $\deg_X G$.

Part 2 is unconditional and formalized: `first_inequality` and `exceptional_curve_explicit` in [proofs/A066023OutputTheorems.lean](proofs/A066023OutputTheorems.lean), namespace `A066023.OutputDegree`. The 46 files `proofs/A066023Output*.lean` import only Mathlib and each other, contain no `sorry`, and were built with Lean 4.33.1. The recorded axiom audit of all 284 theorems, [certificates/a066023-output-degree-axioms.txt](certificates/a066023-output-degree-axioms.txt), lists only `propext`, `Classical.choice` and `Quot.sound`. [proofs/A066023-three-block-output-lean.md](proofs/A066023-three-block-output-lean.md) describes the proof; [proofs/A066023-three-block-output-degree.md](proofs/A066023-three-block-output-degree.md) is the earlier paper proof, whose asymptotic statements are not formalized.

Lean also checks the final step (`finite_from_cover`): if every large candidate lies on some such curve, the candidates are finite. Obtaining that cover from the surface is part 1 and is not formalized.

The same note derives an explicit bound $n<N_0$ **conditional on** Alpöge's explicit Vojta statement of 7 December 2026, whose proof is not public (the published Lean file ends in `sorry`). Treat that bound as conditional on an unverified statement. A paragraph of the working note about further explicit bounds, which have not been checked, was left out of this copy.

To rerun the arithmetic checks for part 1:

```sh
python3 check_a066023_three_block_vojta.py
python3 -m unittest discover -s tests -p 'test_three_block_vojta.py'
```

`verify_a066023_output_degree.py` is the script that rebuilt the Lean files and produced the axiom record. It lists the modules in build order. It relies on helper modules of the working directory that are not included here, so it does not run from this extract as is.

## What this depends on

1. **OpenAI's theorem.** The Lean proof passed kernel replay in Andrew Sutherland's [independent check](https://math.mit.edu/~drew/vojta/). `lake comparator` fails there on differing proof terms of auxiliary propositions. That page states that whether the Lean statements say what the paper claims is not settled by those checks. The proof has not been reviewed by human mathematicians. We did not rebuild the external Lean code.
2. **The application to this problem.** Matching the surface, divisor, heights and counting model to the Lean definitions is done on paper in [proofs/A066023-vojta-density.md](proofs/A066023-vojta-density.md).
3. **The fixed-curve theorems.** These are paper proofs from 4 December 2026. The classification for input degree at most 5 is in Lean ([proofs/A066023PolynomialSmall.lean](proofs/A066023PolynomialSmall.lean)); degrees 6 to 9 are paper arguments with $7$-adic disks.

Before 14 December the same conclusions were conditional on Vojta's conjecture for the 49-point blow-up.

## What is not claimed

- The conjecture itself.
- Finiteness of the set of exceptions. If there are infinitely many intermediate solutions, infinitely many lie on a polynomial family of input degree at least 10 or on one unit-power sequence; neither case is excluded here.
- Any numerical value for $P$, the constants, or $L$.

## Files

- `proofs/A066023-vojta-density.md`: the main note.
- `proofs/A066023-fixed-curve-*.md`, `proofs/A066023-profinite-density.md`: counting on a fixed curve.
- `proofs/A066023-degree-*.md`, `A066023-polynomial.md`, `A066023-pell-families.md` and the remaining notes: the classification of polynomial and unit-power families that the count uses, with their direct supporting notes.
- `proofs/A066023-three-block-*.md`, `proofs/A066023Output*.lean`: the H1 finiteness note and the Lean proof of the exceptional-curve bound.
- The other `proofs/*.lean` and `A066023Denominator.lean`: Lean sources cited by the 4 December notes. They are included as written and were not rebuilt for this release.
- `check_*.py`, `tests/`, `certificates/`: arithmetic checks.

These files are an extract from a larger working directory. Some notes mention further working notes that are not included; those mentions appear as plain text without links.

## Reproduction

The check for the main note needs only Python 3.10 or newer:

```sh
python3 check_a066023_vojta_density.py
python3 -m unittest discover -s tests -p 'test_vojta_density.py'
```

It computes the heights and the truncated count on integer examples for both models. It tests signs, repeated primes and coefficients. It is not a formal verification of the application of the theorem. `check_a066023_pell_families.py` additionally needs python-flint.

## Credits

The idea of blowing up the 49 points and reducing Vojta's conjecture to exceptional curves for this problem is from the public record #1004859 by Little Mimir / Forge (@njridings) on [Left to Solve](https://lefttosolve.com/p/oeis-a066023). Measuring a greatest common divisor by the height of an exceptional divisor follows [Silverman](https://arxiv.org/abs/math/0407415). The Vojta inequality is from OpenAI's [Vojta's conjecture and strong Bombieri–Lang](https://github.com/openai/math/tree/main/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026).

This work was produced with AI agents and has not been refereed.
