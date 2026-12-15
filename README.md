# OEIS A066023: exceptions have density zero, given OpenAI's truncated Vojta theorem

For an integer $n>1$, let $a(n)$ be the least $m>n$ such that $n^7+1$ divides $m^7+1$. R. J. Mathar conjectured that $a(n)=n^3$ ([OEIS A066023](https://oeis.org/A066023)). Call a pair of integers an **intermediate solution** if

$$1<n<m<n^3,\qquad n^7+1\mid m^7+1 .$$

The conjecture says there are none.

**Status (updated 15 December 2026). Checked in Lean, with no external hypothesis left: every intermediate solution lies on one fixed curve; the H1 branch has finitely many candidates; and the classification of polynomial families of input degree at most 9, which fixes the exponent $1/10$. The count $O(N^{1/10})$ itself still uses Siegel's theorem on paper. Nothing here is refereed.** Everything depends on theorems that OpenAI published with Lean proofs on 12 December 2026. Nothing here proves the conjecture or shows that the exceptions are finite in number.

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

## Lean verification from OpenAI's `jointRadicalBound`

Added 14 December 2026. OpenAI's repository contains, at the same commit, the theorem [`jointRadicalBound`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Vojta/Unbounded/LinearForms/Bounds.lean#L23-L28), a bound for points on a product of marked lines in which a prime dividing several coordinates is counted once. Specialized to $\mathbb Q$ and two coordinates it gives the six-line inequality directly for integers, with no schemes, heights on surfaces or counting models to match.

[proofs/joint-radical/JointResults.lean](proofs/joint-radical/JointResults.lean) imports OpenAI's proof and states three theorems with no hypothesis about any external result:

| Theorem | Statement |
|---|---|
| `sixLines` | there are a nonzero $P\in\mathbb Q[x,y]$ and a constant $B$ such that for all $n,m\ge2$ with $P(-n^7,-m^7)\ne0$: $\tfrac{13}{14}\cdot7(\log n+\log m)\le\log\operatorname{rad}\big(nm(n^7+1)(m^7+1)\big)+B$ |
| `intermediate_on_curve` | there is a nonzero $Q\in\mathbb Q[X,Y]$ with $Q(n,m)=0$ for every intermediate solution |
| `h1_finite` | the set of H1 candidates $(n,t)$ is finite |

`h1_finite` maps a candidate to the intermediate solution $m=(n+1)t-1$, pulls the curve back to one integer polynomial in $(n,t)$, and applies the exceptional-curve bound described in the next section. This route does not use the 18-point blow-up.

What was run: OpenAI's 648 modules up to `Bounds.lean` were compiled with Lean 4.34.1 and Mathlib `d13f23b7`, then the 46 files `proofs/A066023Output*.lean` and the 8 files in `proofs/joint-radical/`. [certificates/a066023-joint-axioms.txt](certificates/a066023-joint-axioms.txt) records `#print axioms` for 320 theorems, including `jointRadicalBound` itself: only `propext`, `Classical.choice` and `Quot.sound`. [certificates/a066023-joint-archives.sha256](certificates/a066023-joint-archives.sha256) lists the hashes of the downloaded toolchain and sources. [proofs/A066023-vojta-lean-routes.md](proofs/A066023-vojta-lean-routes.md) explains the proof and the build. For Lean 4.34.1 one lemma name in `A066023OutputMarks.lean` changes (`prod_le_prod` to `prod_le_prod₀`); the file here is the 4.33.1 version.

`verify_a066023_joint_radical.py` is the script that did this. Like the other verification script it needs helper modules of the working directory that are not in this extract, so it documents the procedure and does not run as is. The build has been run once, on one machine, by the AI agent that wrote the proofs. An independent rebuild would be welcome.

Limits. The constants $B$, the polynomials $P$ and $Q$, and any bound on $n$ are only shown to exist. The trust placed in OpenAI's proof is now confined to one arithmetic theorem about integers, whose kernel check we reran; it has still not been reviewed by human mathematicians. H1 remains open.

## Lean verification of the classification up to input degree 9

Added 15 December 2026. The exponent $1/10$ comes from this statement, for $1\le d\le 9$:

> If $G,H\in\mathbb Q[T]$, $\deg G=d$, $\deg H\le 3d$ and $G^7-1\mid H^7-1$, then $H\in\{1,G,G^2,G^3\}$.

Degrees up to 5 were already in Lean. Degrees 6 to 9 were paper proofs with $7$-adic disks, written on 4 December. They are now proved in Lean: `classification_degree_six`, `..._seven`, `..._eight`, `..._nine`, combined in `classify_unity_through_nine` in [proofs/A066023CurveOnePole.lean](proofs/A066023CurveOnePole.lean). Each takes only the degree and divisibility hypotheses. No error that changes the exponent was found in the paper proofs. Several steps were replaced by shorter arguments: the Hensel steps by direct comparison of products of linear factors, and the finite searches over residues by degree comparisons and difference arguments.

The same file proves the consequence used by the count: if $f^7+1=(g^7+1)h$ in $\mathbb Q[T]$ and the rational points with $1<g(z)<f(z)<g(z)^3$ are unbounded, then $\deg f\le 3\deg g$ and $\deg g\ge 10$. `curve_finite_pairs_through_nine` states it for integer pairs: for fixed $g,f$ with $\deg g\le 9$, only finitely many intermediate solutions have the form $(g(z),f(z))$ with $z$ rational.

Record: 129 files, built with Lean 4.33.1; `#print axioms` on 503 theorems in [certificates/a066023-curve-lean.txt](certificates/a066023-curve-lean.txt) shows only `propext`, `Classical.choice` and `Quot.sound`; no `sorry`, no `native_decide`. [proofs/A066023-curve-classification-lean.md](proofs/A066023-curve-classification-lean.md) describes the proofs. As with the other parts, the build was run once, by the agent that wrote it, and `verify_a066023_curve.py` needs helper modules that are not in this extract.

**Why the count stops at $1/10$.** [proofs/A066023-curve-uniform-audit.md](proofs/A066023-curve-uniform-audit.md) goes through every step of these proofs and records which inequality it uses as a function of $d$. The method stops at $d=10$, and not at one place: the choice of the first disk, the root count when an extra root shares a disk, the derivative comparison, the pigeonhole over the six disks, the $7$-adic precision and the bound on the slope each fall short at $d=10$, typically by one unit. The trace argument, the uniqueness of the nearest centre and the seven-point congruence do not depend on $d$. Whether the classification holds for all $d$ is **not known**. A search over 59,877 inputs $G$ of degree 10 to 14 from six structured families (multiples of $\Phi_7$, compositions, cyclic and Chebyshev types) found no nonstandard $H$; that search does not cover all $G$. To rerun it (needs python-flint):

```sh
python3 check_a066023_curve_uniform.py | cmp - certificates/a066023-curve-uniform.txt
```

If the classification held for every degree, the exceptions would number $O(\log N)$, coming only from sequences of unit powers in a real quadratic field; those are excluded so far only for curves of degree at most 7 in $m$ and part of degree 8.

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

Added 14 December 2026. **H1 itself remains open**: this does not show that there are no candidates. The finiteness is now verified in Lean by the route of the section above; the geometric argument in part 1 below is an independent paper proof of the same statement.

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

## H1: where things stand, and a dead end

Added 15 December 2026 (afternoon). Two facts about the H1 branch, of very different kinds.

**No H1 candidate up to $2^{124}$.** There is no $(n,t,I)$ as in H1 with
$2\le n\le N_*=21350732745757035300816798744559737964$ (a little above $2^{124}$).
This does not use Vojta-type results. It is a computation: the slope $t/n^2$ is covered by 87,446 intervals, each with an integer polynomial certifying that no candidate has its slope there, in exact integer and rational arithmetic in Python. [proofs/A066023-three-block-through21350732745757035300816798744559737964.md](proofs/A066023-three-block-through21350732745757035300816798744559737964.md) describes it and [certificates/a066023-three-block-through124.txt](certificates/a066023-three-block-through124.txt) is the summary log. **The certificates themselves (several hundred MB across the steps) and the checker are not in this extract**, so this cannot be reproduced from here; it is not formalized in Lean. It concerns H1 candidates only, not the whole conjecture.

**An explicit bound exists on paper, and it cannot be brought down by this method.** Reworking the internal lemmas of OpenAI's preprint gives, on paper, an explicit bound for every H1 candidate: $n<T_3(28\cdot10^{16}+256)$, where $T_0(a)=a$, $T_{j+1}(a)=2^{T_j(a)}$. That proof is not included here; it was not checked against the preprint by anyone but the agent that wrote it. [proofs/A066023-three-block-tower-audit.md](proofs/A066023-three-block-tower-audit.md) asks why the bound is a tower and whether the tower can be lowered. Its conclusion is negative:

- Two exponentials come from the design of the preprint's construction itself: exponentially many auxiliary primes, and copying a position index over $N$ digits. One more comes from trading interpolation precision against height.
- Independently of the choice of primes and of all constants: as long as the construction copies positions over $N$ digits and takes an $m$-fold tensor power, it needs $m\ge 2^N$ and $\log_2 n\ge 2^{N/2}\sqrt{N/(20\log 2)}/4096$. Already $N=50$ forces $\log_2 n>10000$, and the construction needs $N$ in the tens of millions.

So the effective version of the theorem, used this way, cannot meet the computed range. This is a statement about this construction, not about H1. The audit's numerical thresholds can be rechecked with

```sh
python3 check_a066023_three_block_tower_audit.py | cmp - certificates/a066023-three-block-tower-audit.txt
```

The audit also records that two families of estimates on the number $k$ of steps of the Euclidean algorithm for $(n^2,t)$ (an upper bound for $\log_2 n$ for each fixed $k\le 14$, and $k>(L/\log_2 2L)^{1/4}/10$ with $L=\log_2 n$) point the same way and cannot contradict each other: a contradiction would need $\log_2 n\le 0.347\,k$ from the first family, against about $3\cdot10^{7}k$ now. Those estimates are paper proofs and are not included.

**H1 remains open** for $N_*<n$.

## H1: a conditional exclusion when $\Phi_{14}(n)$ has repeated prime factors

Added 15 December 2026 (evening). **This section assumes theorems from two OpenAI manuscripts of 14 December 2026 that have no Lean formalization**, at [openai/math commit d8a83e9](https://github.com/openai/math/commit/d8a83e95f2784780115951f4e26343f0de305676): *The Erdős–Mollin–Walsh conjecture and gaps in powerful progressions* and *Absolute spectral height inequalities on the projective line*. Their repository states that unformalized results may have issues. The application below is a paper derivation written by an AI agent a few hours after the manuscripts appeared; it has been read but not checked by anyone else.

Write $F(n)=\Phi_{14}(n)$, let $U_j$ be the product of the prime powers $p^r\parallel F(n)$ with $1\le r<j$, let $P(d)$ be the product of the primes dividing $d$ exactly once, and $P'$ the product of the primes $p>3$ with $p\parallel n$. Each row below gives a bound on $n$:

| Hypothesis | Bound |
|---|---:|
| $P(F(n))\,(P')^2\le n^{1/4}$ | $n<2^{112}$ |
| $U_3\,(P')^{5/3}\le n^{5/4}$ | $n<2^{98}$ |
| $U_4\le n^{1/32}$ | $n<2^{118}$ |
| $U_4=1$ (every prime of $F(n)$ occurs to the fourth power or more) | $n<2^{95}$ |
| $U_5\le n^{3/16}$ | $n<2^{113}$ |

All five bounds lie below the computed range $N_*>2^{124}$ of the previous section. So, granting the manuscripts and that computation, **no H1 candidate exists for such $n$**, for every index set and every length of the Euclidean algorithm. This is the first case in this project where a bound from above meets the computation from below.

It does not touch the main case. If $F(n)$ is squarefree the inequality says nothing, and $F(n)$ is close to squarefree for most $n$. This is a feature of the method, which like abc-type inequalities charges primes of multiplicity one. **H1 remains open.**

How it is obtained ([proofs/A066023-three-block-spectral-audit.md](proofs/A066023-three-block-spectral-audit.md), in Japanese, with line references into the manuscripts): take $z^{12}=-n^7$ over $\mathbb Q(\sqrt3)$. Since $z^{12}-1=-(n^7+1)$, a prime with $p^r\parallel F(n)$, $r\ge2$, puts $z$ within $p^{-r}$ of exactly one twelfth root of unity. These are the twelve targets of the manuscript's covering, used here at a different point than in the manuscript, so the local computations (first-order coefficients, losses at $2$, $3$ and at primes $p\parallel n$) are redone in the note and are the agent's own. The constants are explicit; no tower appears, because the theorem is used after its auxiliary parameters have been sent to their limits.

The note also records what does not work: taking $t$ as the point with the moving targets $s_i(n)$ (the gain is below the cost of the target heights), fixed rational targets (only one factor is controlled), and projecting $n^7$, $m^7$ separately to the line (the saving of the six-line argument, counting a common prime once, is lost). No explicit bound for the whole conjecture and no bound on the degree of the curve of `intermediate_on_curve` is obtained. A side result for the original conjecture: with $q=(m^7+1)/(n^7+1)$, if $P(q-1)P(q)P(q+1)\le n$ for an H1 candidate then $n<2^{65}$.

The arithmetic of the thresholds (not the theorems) can be rechecked with exact rationals:

```sh
sed -n '/^```python$/,/^```$/p' proofs/A066023-three-block-spectral-audit.md | sed '1d;$d' | python3 -I -
```

## What this depends on

1. **OpenAI's theorem.** The Lean proof passed kernel replay in Andrew Sutherland's [independent check](https://math.mit.edu/~drew/vojta/). `lake comparator` fails there on differing proof terms of auxiliary propositions. That page states that whether the Lean statements say what the paper claims is not settled by those checks. The proof has not been reviewed by human mathematicians. We did not rebuild the external Lean code.
2. **The application to this problem.** For the existence of the curve and for H1 finiteness this is now done in Lean (see above). The geometric versions, which match surfaces, divisors, heights and counting models to the Lean definitions, remain paper arguments.
3. **The fixed-curve theorems, needed for the count $O(N^{1/10})$, density 1 and the perfect powers.** The classification of polynomial families for input degree at most 9 is now in Lean (see above). The reduction of the count to that classification uses Siegel's theorem on integral points, which is not available in Mathlib; it remains a paper proof from 4 December 2026, as does the treatment of the two-pole components and of perfect powers.

Before 14 December the same conclusions were conditional on Vojta's conjecture for the 49-point blow-up.

## What is not claimed

- The conjecture itself.
- Finiteness of the set of exceptions. If there are infinitely many intermediate solutions, infinitely many lie on a polynomial family of input degree at least 10 or on one unit-power sequence; neither case is excluded here.
- Any numerical value for $P$, the constants, or $L$.

## Files

- `proofs/A066023-vojta-density.md`: the main note.
- `proofs/A066023-fixed-curve-*.md`, `proofs/A066023-profinite-density.md`: counting on a fixed curve.
- `proofs/A066023-degree-*.md`, `A066023-polynomial.md`, `A066023-pell-families.md` and the remaining notes: the classification of polynomial and unit-power families that the count uses, with their direct supporting notes.
- `proofs/A066023Curve*.lean`, `proofs/A066023DegreeSeven*.lean`, `proofs/A066023Higher*.lean`, `proofs/A066023Nine*.lean` and the files they import: the classification up to degree 9. `proofs/A066023-curve-classification-lean.md` and `proofs/A066023-curve-uniform-audit.md` describe it.
- `proofs/joint-radical/*.lean`, `proofs/A066023-vojta-lean-routes.md`: the Lean proofs from `jointRadicalBound` and their description.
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
