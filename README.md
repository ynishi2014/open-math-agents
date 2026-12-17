# OEIS A066023: exceptions have density zero, given OpenAI's truncated Vojta theorem

For an integer $n>1$, let $a(n)$ be the least $m>n$ such that $n^7+1$ divides $m^7+1$. R. J. Mathar conjectured that $a(n)=n^3$ ([OEIS A066023](https://oeis.org/A066023)). Call a pair of integers an **intermediate solution** if

$$1<n<m<n^3,\qquad n^7+1\mid m^7+1 .$$

The conjecture says there are none.

**Status (updated 18 December 2026). Checked in Lean, with no external hypothesis left: every intermediate solution lies on one fixed curve; the H1 branch has finitely many candidates; and the classification of polynomial families of input degree at most 11, which fixes the exponent $1/12$. Also checked in Lean: the count $O(N^{1/12})$ follows from a finite cover of each fixed curve by pieces of the kind Siegel's theorem gives. That cover is still constructed on paper, so the count $O(N^{1/12})$ itself still uses Siegel's theorem on paper. Nothing here is refereed.** Everything except the H1 range computation and the side result on the second solution depends on theorems that OpenAI published with Lean proofs on 12 December 2026. Nothing here proves the conjecture or shows that the exceptions are finite in number. The finite computation on the H1 branch reaches $2^{130}$ (see the section on the range from $2^{124}$ to $2^{130}$). Added 18 December 2026: an infinite family of inputs $n$ with two solutions below $n^5$, proved in Lean from Mathlib alone (see *A side result: the second solution*); it is not a counterexample to the conjecture.

## Result

Assume OpenAI's theorem [`truncated_height_inequality`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Vojta/Main.lean#L44-L65) (commit `0a7d702`). Then there is one nonzero polynomial $P\in\mathbb Q[X,Y]$ with $P(n,m)=0$ for every intermediate solution. Combined with a count of integer points on a fixed curve, this gives:

| Statement | Result |
|---|---|
| Number of $n\le N$ with $a(n)\ne n^3$ | $O(N^{1/12})$ |
| Number of intermediate solutions with $n\le N$ | $O(N^{1/12})$ |
| Natural density of $n$ with $a(n)=n^3$ | $1$ |
| Perfect powers | there is $L$ such that $a(b^k)=b^{3k}$ for all integers $b\ge2$ and $k>L$ |
| Intermediate solutions with $n+1\mid m+1$, $n\le N$ | $O(\log N)$ |

The polynomial $P$, the implied constants and $L$ are not computed.

The full argument is in [proofs/A066023-vojta-density.md](proofs/A066023-vojta-density.md) (in Japanese, like the other notes here), written for the exponent $1/10$. [proofs/A066023-twelfth.md](proofs/A066023-twelfth.md) gives the argument for the exponent $1/12$ and says which steps are in Lean.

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

`verify_a066023_joint_radical.py` is the script that did this. Its helper modules are included since 18 December 2026 (see *Reproduction*), but this full run has not been repeated from the files of this branch. The build has been run once, on one machine, by the AI agent that wrote the proofs. An independent rebuild would be welcome.

Limits. The constants $B$, the polynomials $P$ and $Q$, and any bound on $n$ are only shown to exist. The trust placed in OpenAI's proof is now confined to one arithmetic theorem about integers, whose kernel check we reran; it has still not been reviewed by human mathematicians. H1 remains open.

## Lean verification of the classification up to input degree 11

Added 15 December 2026 for degrees up to 9; extended to degrees 10 and 11 on 18 December 2026. The exponent $1/12$ comes from this statement, for $1\le d\le 11$:

> If $G,H\in\mathbb Q[T]$, $\deg G=d$, $\deg H\le 3d$ and $G^7-1\mid H^7-1$, then $H\in\{1,G,G^2,G^3\}$.

Degrees up to 5 were already in Lean. Degrees 6 to 9 were paper proofs with $7$-adic disks, written on 4 December. They are now proved in Lean: `classification_degree_six`, `..._seven`, `..._eight`, `..._nine`, combined in `classify_unity_through_nine` in [proofs/A066023CurveOnePole.lean](proofs/A066023CurveOnePole.lean). Each takes only the degree and divisibility hypotheses. No error that changes the exponent was found in the paper proofs. Several steps were replaced by shorter arguments: the Hensel steps by direct comparison of products of linear factors, and the finite searches over residues by degree comparisons and difference arguments.

The same file proves the consequence used by the count: if $f^7+1=(g^7+1)h$ in $\mathbb Q[T]$ and the rational points with $1<g(z)<f(z)<g(z)^3$ are unbounded, then $\deg f\le 3\deg g$ and $\deg g\ge 10$. `curve_finite_pairs_through_nine` states it for integer pairs: for fixed $g,f$ with $\deg g\le 9$, only finitely many intermediate solutions have the form $(g(z),f(z))$ with $z$ rational.

Record for degrees up to 9 (15 December): 129 files, built with Lean 4.33.1; `#print axioms` on 503 theorems in [certificates/a066023-curve-lean.txt](certificates/a066023-curve-lean.txt) shows only `propext`, `Classical.choice` and `Quot.sound`; no `sorry`, no `native_decide`. [proofs/A066023-curve-classification-lean.md](proofs/A066023-curve-classification-lean.md) describes the proofs.

**Degrees 10 and 11.** The paper proofs for these two degrees (17 December, not included here) use several finite tables and local-field arguments. The Lean proof reorganizes them for both degrees at once and does not rely on any table computed outside Lean. `classification_degree_ten`, `classification_degree_eleven` and `classify_unity_through_eleven`, which combines them with the theorem for degrees up to 9, are in [proofs/A066023WideTwelfth.lean](proofs/A066023WideTwelfth.lean) (namespace `A066023.Parametric`; the supporting files are `proofs/A066023Wide*.lean`). Each takes only the degree and divisibility hypotheses; no normalization and no integrality of the coefficients is assumed. The consequence used by the count is `degree_floor_twelve`: if fixed $g,f\in\mathbb Q[X]$ give infinitely many intermediate solutions $(g(z),f(z))$ with $z$ rational, then $\deg g\ge 12$. No divisibility or degree bound for the polynomials is assumed there.

Record for degrees up to 11: the 129 earlier modules and 79 new ones (the local import closure of 208 modules, listed in [certificates/a066023-twelfth-public.sha256](certificates/a066023-twelfth-public.sha256)) were rebuilt with Lean 4.33.1 without reusing earlier builds. `#print axioms` on 854 public theorems (503 earlier, 351 new) in [certificates/a066023-wide-lean.txt](certificates/a066023-wide-lean.txt) shows only `propext`, `Classical.choice` and `Quot.sound`; the script rejects sources containing `sorry`, `admit`, `axiom` or `native_decide`. [tests/A066023WideExamples.lean](tests/A066023WideExamples.lean) checks the statements on 8 examples, including the boundary cases $G=X^{11}$, $H=G^3$ and $H=1$. [proofs/A066023-twelfth.md](proofs/A066023-twelfth.md) explains where the classification enters the count; a reading guide to the degree 10 and 11 proof is not included. As with the other parts, the build was run by the agent that wrote the proofs. The helper modules that `verify_a066023_curve.py` and `verify_a066023_wide.py` import are now included (see *Reproduction*).

**Independent check (18 December 2026).** A second AI agent, run separately from the one that wrote the proofs, rebuilt both Lean parts on the same machine through the scripts listed under *Reproduction*: the 208 modules of the classification and the count (757 s), and the 652 modules of the fixed curve, 648 of them OpenAI's (1,060 s). Earlier builds of these modules were not reused; Mathlib itself came from its prebuilt cache. Both outputs are byte for byte the records [certificates/a066023-wide-lean.txt](certificates/a066023-wide-lean.txt) and [certificates/a066023-locus-lean.txt](certificates/a066023-locus-lean.txt). It searched the 208 local files, the four fixed-curve files and the examples for `sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, `implemented_by`, `opaque` and `extern` and found none. It read the top-level statements and the definitions they use, and confirmed three things. `classify_unity_through_eleven` has only the hypotheses $1\le\deg G\le 11$, $\deg H\le 3\deg G$ and $G^7-1\mid H^7-1$; the bound on $\deg H$ is needed, since $H=G^5$ also satisfies the divisibility. `curve_twelfth_from_fixed_locus` has exactly two hypotheses, the fixed curve and the construction of the cover. The first of these agrees, after white space is normalized, with the conclusion of `intermediate_fixed_locus`. Not checked: the proofs inside the 208 files line by line; the content of OpenAI's 648 modules, on whose theorem `jointRadicalBound` the fixed curve rests entirely; a rebuild of Mathlib; an installation from scratch over the network; and the sources cited in the paper construction of the cover. In that paper part it found no error, but noted that the two-pole case over $\mathbb Q$ or an imaginary quadratic field is settled in one line.

**Why the count stops at $1/12$.** [proofs/A066023-curve-uniform-audit.md](proofs/A066023-curve-uniform-audit.md) (15 December) goes through every step of the proofs for degrees 6 to 9 and records which inequality it uses as a function of $d$. That method stops at $d=10$, and not at one place: the choice of the first disk, the root count when an extra root shares a disk, the derivative comparison, the pigeonhole over the six disks, the $7$-adic precision and the bound on the slope each fall short at $d=10$, typically by one unit. The trace argument, the uniqueness of the nearest centre and the seven-point congruence do not depend on $d$. Degrees 10 and 11 were closed by a different count of roots, which the audit does not cover and which does not settle $d=12$. Whether the classification holds for all $d$ is **not known**. A search over 59,877 inputs $G$ of degree 10 to 14 from six structured families (multiples of $\Phi_7$, compositions, cyclic and Chebyshev types) found no nonstandard $H$; that search does not cover all $G$. To rerun it (needs python-flint):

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

On a fixed curve $P(n,m)=0$, Siegel's theorem reduces the intermediate solutions to finitely many polynomial families $n=g(z)$ and finitely many sequences given by powers of a unit in a real quadratic field. A classification of polynomial solutions of $G^7+1\mid H^7+1$ excludes $\deg g\le 11$, which gives the exponent $1/12$. See [proofs/A066023-fixed-curve-count.md](proofs/A066023-fixed-curve-count.md), [proofs/A066023-fixed-curve-powers.md](proofs/A066023-fixed-curve-powers.md), [proofs/A066023-fixed-curve-denominator.md](proofs/A066023-fixed-curve-denominator.md) and [proofs/A066023-profinite-density.md](proofs/A066023-profinite-density.md); these notes were written for the exponent $1/10$ and are unchanged here.

Added 18 December 2026. [proofs/A066023-twelfth.md](proofs/A066023-twelfth.md) (in Japanese) splits the argument for $1/12$ into three steps:

1. **The fixed curve, in Lean 4.34.1.** `intermediate_fixed_locus` in [proofs/joint-radical/IntermediateResult.lean](proofs/joint-radical/IntermediateResult.lean) gives a nonzero $Q\in\mathbb Q[X,Y]$ with $Q(n,m)=0$ for every intermediate solution, from OpenAI's `jointRadicalBound`. It does not go through H1. [certificates/a066023-locus-lean.txt](certificates/a066023-locus-lean.txt) records the rebuild of 652 modules (648 of them from OpenAI's repository at commit `0a7d702`, listed in [certificates/a066023-locus-imports.txt](certificates/a066023-locus-imports.txt)) and 20 axiom reports, all with only `propext`, `Classical.choice` and `Quot.sound`.
2. **A finite cover of a fixed curve, on paper.** For any fixed nonzero $Q$, the intermediate solutions on $Q=0$ are covered by finitely many pieces, each a finite set, or contained in the integer points of one polynomial family $(g(z),f(z))$, or a real quadratic two-pole family given by a parameter $v$ with $1\le An|v|$, $|v|\le An$ and integral norms of differences. The pieces are defined in Lean (`PolePiece`, `PoleCover` in [proofs/A066023CurveCountCover.lean](proofs/A066023CurveCountCover.lean)), but their construction (normalization, Siegel's theorem on integral points, genus $0$ curves with a rational point) is a paper proof and is not formalized.
3. **From the cover to the count, in Lean 4.33.1.** `curve_twelfth_from_fixed_locus` in [proofs/A066023WideTwelfth.lean](proofs/A066023WideTwelfth.lean) takes the fixed curve and the cover construction of step 2 as hypotheses and proves that both the number of intermediate solutions with $n\le N$ and the number of $n\le N$ with $a(n)\ne n^3$ (the minimum written out in Lean) are $O(N^{1/12})$. `curve_twelfth_from_cover` does the same from one cover of all intermediate solutions.

The two Lean parts are built with different versions of Lean and Mathlib. The hypothesis of `curve_twelfth_from_fixed_locus` is written word for word as the conclusion of `intermediate_fixed_locus`, but no single Lean build contains both, and no Lean proof contains step 2. The asymptotic formula with main terms, the perfect powers and the bound for $n+1\mid m+1$ remain paper proofs.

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

`verify_a066023_output_degree.py` is the script that rebuilt the Lean files and produced the axiom record. It lists the modules in build order. Its helper modules are included since 18 December 2026; running it from the files of this branch has not been tried.

## H1: where things stand, and a dead end

Added 15 December 2026 (afternoon). Two facts about the H1 branch, of very different kinds.

**No H1 candidate up to $2^{124}$.** There is no $(n,t,I)$ as in H1 with
$2\le n\le N_*=21350732745757035300816798744559737964$ (a little above $2^{124}$).
This does not use Vojta-type results. It is a computation: the slope $t/n^2$ is covered by 87,446 intervals, each with an integer polynomial certifying that no candidate has its slope there, in exact integer and rational arithmetic in Python. [proofs/A066023-three-block-through21350732745757035300816798744559737964.md](proofs/A066023-three-block-through21350732745757035300816798744559737964.md) describes it and [certificates/a066023-three-block-through124.txt](certificates/a066023-three-block-through124.txt) is the summary log. **The certificates themselves (several hundred MB across the steps) and the checker are not in this extract**, so this cannot be reproduced from here; it is not formalized in Lean. It concerns H1 candidates only, not the whole conjecture. The range has since been extended to $2^{130}$; see the section *H1: the excluded range extended from $2^{124}$ to $2^{130}$* below.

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

## H1: the excluded range extended from $2^{124}$ to $2^{130}$

Added 17 December 2026. **No H1 candidate up to $2^{130}$.** There is no $(n,t,I)$ as in H1 with

$$2\le n\le 2^{130}=1361129467683753853853498429727072845824 .$$

Like the range up to $2^{124}$, this is a finite computation in exact integer and rational arithmetic (Python with python-flint). It uses no Vojta-type result, and it puts no restriction on the number of prime factors of $\Phi_{14}(n)$ or on the number of steps of the Euclidean algorithm. It continues the range $2\le n\le N_*$, $N_*=21350732745757035300816798744559737964$, of the section *H1: where things stand, and a dead end* in four steps. Each step starts below the right end of the step before, so consecutive ranges overlap. The notes are in Japanese.

| Step | Closed range checked | New right end | Files |
|---|---|---|---|
| 1 | $[2^{124},2N_*]$ with $2N_*=42701465491514070601633597489119475928$; then 2,728,485,208,907,305,094,940,109,709,426,076 further, using for each row the better of two extrapolation bounds beyond $2N_*$ | $N_{125}=42704193976722977906728537598828902004$ | [note](proofs/A066023-three-block-through42704193976722977906728537598828902004.md), [log](certificates/a066023-three-block-through125.txt) |
| 2 | $[2^{125},2^{126}]$ and $[2^{126},2^{126}+2^{119}]$ | $N_{126}=129\cdot2^{119}=85735205728127073802295555388082225152$ | [note](proofs/A066023-three-block-through85735205728127073802295555388082225152.md), [log](certificates/a066023-three-block-through126.txt) |
| 3 | $[2^{126},65\cdot2^{122}]$ | $N_{128}=65\cdot2^{122}=345599278904078126954989835672889589760$ | [note](proofs/A066023-three-block-through345599278904078126954989835672889589760.md), [log](certificates/a066023-three-block-through128.txt) |
| 4 | $[2^{128},2^{130}]$ | $2^{130}$ | [note](proofs/A066023-three-block-through1361129467683753853853498429727072845824.md), [log](certificates/a066023-three-block-through130.txt) |

The combined Lean statement below uses only ranges checked directly as closed intervals: $[2^{124},2^{125}]\subset[2^{124},2N_*]$, $[2^{125},2^{126}]$, $[2^{126},65\cdot2^{122}]$ and $[2^{128},2^{130}]$. The extensions past $2N_*$ and past $2^{126}$ are not needed there.

**How each step works.** The four index sets $I\subseteq\{0,1,2,3\}$ are excluded separately. For each of the other 31, the slope $u=t/n^2\in[0,1]$ is covered by closed intervals $J(p,k)=[(p-1)/2^k,(p+1)/2^k]$, 87,446 in all. No step moved an interval endpoint; the steps only replaced the polynomials attached to intervals. For each interval the certificate gives integer combinations $P_r$ of a basis of polynomials in $\mathbb Z[X,T]$ of weighted degree at most 194 ($X$ of weight 1, $T$ of weight 2) such that, for every candidate in the step's range:

- $dF(n)^{32}\mid P_r(n,t)$. This follows from divisibility of the Taylor coefficients along $T=s_i(X)$, $i\in I$, and from a check that the constant $d$, whose prime factors are among 2, 3 and 5, divides all values.
- At least one $P_r(n,t)$ is nonzero, by parity against a reference row equal to $dF^{32}$, or because the rows have no common zero modulo 11, 13 or 17.
- $|P_r(n,t)|<dF(n)^{32}$. Here $P_r(n,t)/n^{192}$ is written as a quadratic $Q(n)$ plus a remainder $e$. The remainder and the three Bernstein coefficients of $2Q$ on the range are bounded by sums of absolute values of Chebyshev coefficients in $u$, splitting the slope interval up to depth 8 where needed (depth 10 for the part of step 2 beyond $2^{126}$).

So every $P_r(n,t)$ would vanish, a contradiction. With $B$ the largest bound on the Bernstein coefficients, $E$ the bound on $e$ and $L$ the left end of the range, the summary logs give:

| Step | Rows checked | Intervals with new rows | Intervals decided by parity / mod 11 / mod 13 / mod 17 | Largest $(B/2+E)/d$, required $<1-32/L$ |
|---|---:|---:|---|---|
| 1 | 88,414 | 16,287 | 86,656 / 470 / 191 / 129 | $<0.999642257558$ |
| 2 | 88,378 | 3,558 | 86,684 / 448 / 190 / 124 | not given as one number |
| 3 | 88,161 | 41,600 | 86,861 / 340 / 150 / 95 | $<0.999999918350$ |
| 4 | 87,743 | 38,171 | 87,205 / 144 / 61 / 36 | $<0.999998424826$ |

**Second computation.** For step 4 a second checker re-checked every row (divisibility, nonvanishing and size) with different formulas. It rebuilds the basis in the Newton form $C_j=\prod_{a<j}(T-z_a)$, where $z_0,z_1,\ldots$ cycle through the three values $s_i(X)$, using complete homogeneous symmetric polynomials. It checks that $d$ divides all values with the difference table $\Delta^aX^i(0)$ up to the least $m$ with $d\mid m!$ ($m\in\{14,16,18,28\}$) instead of a $195\times98$ grid. It removes known factors by synthetic division, and it gets the slope bounds from Laurent coefficients after $u=(2p+z+z^{-1})/2^{k+1}$, whose absolute sums equal the Chebyshev ones. It reads the same certificate files, is also written in Python with FLINT, and does not import the first checker or the search code. For all 31 index sets its digest over all intervals (decision, number of rows, largest bound as an exact fraction, number of leaf intervals) agrees with the first checker's. For the size bound this is a second implementation of the same bounding scheme (the same three Bernstein coefficients in $n$, the same absolute sums in the slope, the same splitting rule), and the two programs agree on every bound as an exact fraction. It therefore guards against errors of implementation, not against an error in the scheme. For steps 1 to 3 a second computation was done only for selected rows: two rows in step 1, two in step 2, and one per index set in step 3.

**Mutation tests.** The main checker of each step was run on altered copies of real certificate files, or with altered constants: for example a missing interval, a changed parent interval, a changed basis coefficient or divisor, a changed parity, a doubled row, a deleted row of a mod-11 test, a changed range. All 22, 30, 34 and 38 altered cases of steps 1 to 4 were rejected. This shows that these particular errors are caught, not that every error would be.

**Lean.** In Lean 4.34.1, `SlopeRuns.through` derives that there is no H1 candidate with $2\le n\le 2^{130}$ from two hypotheses: `BaseCheck`, the direct check for $2\le n<2^{24}$, and `SlopeRuns.RowChecks`, which asks that each slope interval carry a basis and rows passing the finite tests of `CompactBands.Rows` (divisibility, nonvanishing, size). The slope partitions of all 22 steps above $2^{24}$ (682 tables, 28,127 runs of equal-width intervals, 1,297,038 intervals) are written into the Lean source. The kernel checks the ends of the steps, the ends and adjacency of the intervals of each table, and the counts; a script checks that this source is regenerated byte for byte from the compressed certificates. Further Lean files show that the tests of the second checker (Newton expansion, short difference table) imply the basis condition used by the main check. Both hypotheses remain external computation: reading the compressed files, the coefficient tables and every numerical test are outside Lean, and the match between the earlier checkers and `CompactBands.Rows` is argued on paper in the note for step 3. The build records list only the axioms `propext`, `Classical.choice` and `Quot.sound`. The Lean sources and their records are not in this branch.

**Data.** The certificate data are not in this branch either. Step 4 reads 374 files (971,427,664 bytes) in 14 places; rebuilding all 22 steps reads 382 files (1,312,469,704 bytes). The notes give the SHA-256 of the certificate directories (of their files concatenated in `LC_ALL=C` name order). [certificates/a066023-three-block-through125.sha256](certificates/a066023-three-block-through125.sha256), [...126.sha256](certificates/a066023-three-block-through126.sha256), [...128.sha256](certificates/a066023-three-block-through128.sha256) and [...130.sha256](certificates/a066023-three-block-through130.sha256) list the SHA-256 of each file used in a step, including checkers, tests and Lean sources of the working directory that are not here. The copies here differ from the listed versions in two ways: in the four notes, links to files not included were turned into plain text, and in `a066023-three-block-through128.sha256` 39 absolute paths were made relative. The entries for these five files therefore do not match. The checks below $2^{24}$ and the earlier steps also rely on certificates and checkers that are not included. The computation was written and run by an AI agent in the working directory.

**Independent check.** Before this update, a second AI agent, run separately from the one that wrote the computation, checked the part from $N_*$ to $2^{130}$ on a frozen copy of the data. Nothing failed.

- *Reruns.* The main checkers of steps 1 to 4 and the second checker of step 4 were run again; each output is byte for byte the summary log. The 14 input hashes of step 4 and the per-file lists were recomputed and agree.
- *Own code, not using the project's evaluation code.* For every row of the four steps (88,414, 88,378, 88,161 and 87,743 rows), $|P_r(n,t)|<dF(n)^{32}$ was evaluated in exact integer arithmetic at 6 values of $n$ (always including both ends of the step and the right end of the step before) and 6 values of $t$ (always including both ends of the slope interval): 12,697,056 evaluations, no violation. The value closest to the limit is $0.99990148\,dn^{192}$, at $n=65\cdot2^{122}$ in step 3, $I=\{0,4,5\}$, interval $(3737,13)$; the bound certified for that interval is $0.99991899$. Also checked with own code: for 100 basis polynomials per index set, the identity $\sum_i v_iH_i=dF^{32}$ for the reference row, the Taylor divisibility by powers of $F$, and the divisibility by $d$ at all integer points; that the slope intervals cover $[0,1]$ without gap for all 31 index sets in all four steps; that every parity row is congruent to the reference row modulo 2; and that the rows of all 809 distinct intervals decided modulo 11, 13 or 17 have no common zero, after removing the factors $F$ and $T-s_i$ ($i\le3$) where the certificate says so. At 3,720 points built so that the blocks of a divisor of $F(n)$ divide chosen factors $t-s_i(n)$, the predicted divisibility and parity held in every case, and failed in every case when a block was moved to an index outside $I$.
- *Limits.* Sampling is not a proof: between the sample points the size inequality rests on the bound computation of the project, which was rerun and read but not derived again independently. The basis polynomials were rebuilt with the project's own reconstruction code; only their properties were checked with separate code. The Lean files were not run in this check. Below $N_*$, a check of the same kind was made earlier for the step $[2^{123},N_*]$, with reruns back to $2^{120}$; the steps below $2^{120}$ were not rerun independently, only their hashes and the chain of endpoints were audited. Both agents are AI systems, and no person has refereed any of this.

**H1 remains open** for $n>2^{130}$, and so does the conjecture; a finite range says nothing about larger $n$. Necessary conditions on H1 candidates that were proved in the working directory in the meantime are not part of this update.

## A side result: the second solution

Added 18 December 2026. This concerns the second smallest solution, not the conjecture, and it uses no Vojta-type result. For every $n\ge2$, both $n^3$ and $n^5$ satisfy $n^7+1\mid m^7+1$. For every integer $k\ge1$ put $n=64k^4$ and

$$m=(n+1)(k+8k^3n^3)+\frac{n^2(n-1)}{2}.$$

Then $n^7+1\mid m^7+1$ and $n^4<m<n^5$. So $n^3$ and $m$ are two solutions between $n$ and $n^5$, and the second smallest solution of each such $n$ is smaller than $n^5$. There are infinitely many such $n$, at least $\lfloor (N/64)^{1/4}\rfloor$ of them up to $N$. The first values:

| $k$ | $n$ | $m$ |
|---|---|---|
| 1 | 64 | 136443969 |
| 2 | 1024 | 70438000003074 |

Why it works ([proofs/A066023-second-family.md](proofs/A066023-second-family.md), in Japanese): expanding gives $(m+n^2)(m-n^3)=(n+1)^2k^2(n^7+1)$, so the product $\prod_{i=0}^{6}\big(m+(-n)^i\big)$, which contains these two factors, is a multiple of $n^7+1$. Its difference from $m^7+1$ is a multiple of $(m+1)\Phi_{14}(n)$, and $n+1\mid m+1$, so the difference is a multiple of $(n+1)\Phi_{14}(n)=n^7+1$ too. The inequalities follow by expanding $m-n^4$ and $n^5-m$ in powers of $k-1$: all coefficients are nonnegative and the constant terms are positive.

In Lean: [proofs/A066023SecondFamily.lean](proofs/A066023SecondFamily.lean) imports only Mathlib. `two_solutions` gives, for $n=64k^4$ with $k\ge1$, two solutions $m$ with $n<m<n^5$, and `infinitely_many` says that the set of such $n$ is infinite. It does not use the fixed curve, OpenAI's theorems or any table computed outside Lean. [certificates/a066023-second-family-lean.txt](certificates/a066023-second-family-lean.txt) records `#print axioms` for its 13 theorems (each uses at most `propext`, `Classical.choice` and `Quot.sound`) and the check of 3 examples, with Lean 4.33.1. The build was run by the agent that wrote the proof.

Not claimed: that $m$ is the second smallest solution, or anything about solutions below $n^3$ for these $n$. The family is not a counterexample to the conjecture, which is about solutions below $n^3$.

**Independent check (18 December 2026).** A second AI agent rebuilt the Lean file through `verify_a066023_second_family.py` (33 s); the output is byte for byte the record. It confirmed that the Lean theorem `family` is the statement above with the single hypothesis $0<k$, and that the file contains no `sorry`, `axiom` or `native_decide`. With its own code it checked the divisibility and both inequalities for $k=1,\dots,200$ in exact integer arithmetic, and as identities in $k$: the remainder of $m^7+1$ on division by $n^7+1$ in $\mathbb Q[k]$ is zero and the quotient has integer coefficients; $(m+n^2)(m-n^3)=(n+1)^2k^2(n^7+1)$ holds identically; and $m-n^4$ and $n^5-m$, written in powers of $k-1$, have nonnegative coefficients and constant terms 119666753 and 937297855. The count $\lfloor (N/64)^{1/4}\rfloor$ is an immediate consequence and not a Lean theorem; Lean proves that the set of such $n$ is infinite.

## What this depends on

1. **OpenAI's theorem.** The Lean proof passed kernel replay in Andrew Sutherland's [independent check](https://math.mit.edu/~drew/vojta/). `lake comparator` fails there on differing proof terms of auxiliary propositions. That page states that whether the Lean statements say what the paper claims is not settled by those checks. The proof has not been reviewed by human mathematicians. We did not rebuild the external Lean code.
2. **The application to this problem.** For the existence of the curve and for H1 finiteness this is now done in Lean (see above). The geometric versions, which match surfaces, divisors, heights and counting models to the Lean definitions, remain paper arguments.
3. **The fixed-curve theorems, needed for the count $O(N^{1/12})$, density 1 and the perfect powers.** The classification of polynomial families for input degree at most 11 is now in Lean, and so is the step from a finite cover of the fixed curve to the count (see above). The construction of that cover, including the parameter for the two-pole components, uses Siegel's theorem on integral points, which is not available in Mathlib; it remains a paper proof (from 4 December 2026, written out again in [proofs/A066023-twelfth.md](proofs/A066023-twelfth.md)), as does the treatment of perfect powers.

Before 14 December the same conclusions were conditional on Vojta's conjecture for the 49-point blow-up.

## What is not claimed

- The conjecture itself.
- Finiteness of the set of exceptions. If there are infinitely many intermediate solutions, infinitely many lie on a polynomial family of input degree at least 12 or on one unit-power sequence; neither case is excluded here.
- A Lean proof of the count $O(N^{1/12})$ from end to end: the finite cover of the fixed curve is constructed on paper, and the two Lean parts are not combined in one build.
- Any numerical value for $P$, the constants, or $L$.
- For the family in the side result, that $m$ is the second smallest solution. That family is not a counterexample to the conjecture.

## Files

- `proofs/A066023-vojta-density.md`: the main note.
- `proofs/A066023-fixed-curve-*.md`, `proofs/A066023-profinite-density.md`: counting on a fixed curve.
- `proofs/A066023-degree-*.md`, `A066023-polynomial.md`, `A066023-pell-families.md` and the remaining notes: the classification of polynomial and unit-power families that the count uses, with their direct supporting notes.
- `proofs/A066023Curve*.lean`, `proofs/A066023DegreeSeven*.lean`, `proofs/A066023Higher*.lean`, `proofs/A066023Nine*.lean` and the files they import: the classification up to degree 9. `proofs/A066023-curve-classification-lean.md` and `proofs/A066023-curve-uniform-audit.md` describe it.
- `proofs/A066023Wide*.lean`, `A066023Minimum.lean` and the files they import: the classification for degrees 10 and 11 and the count from a finite cover. `tests/A066023WideExamples.lean`: examples for the statements. `proofs/A066023-twelfth.md`: the argument for the exponent $1/12$. `certificates/a066023-twelfth-public.sha256` lists these files and the fixed-curve files with their SHA-256.
- `proofs/joint-radical/*.lean`, `proofs/A066023-vojta-lean-routes.md`: the Lean proofs from `jointRadicalBound` and their description. `proofs/joint-radical/IntermediateResult.lean` states the fixed curve in the form used by the count.
- `proofs/A066023-second-family.md`, `proofs/A066023SecondFamily.lean`, `certificates/a066023-second-family-lean.txt` and `certificates/a066023-second-family.sha256`: the side result on the second solution.
- `verify_a066023*.py`, `a066023_*.py`, `lean_guard.py` and `certificates/a066023-lean433/`: the scripts that rebuild the Lean proofs, their helper modules, and the settings of the Lean 4.33.1 project. `certificates/a066023-*-lean.txt` and `certificates/a066023-locus-imports.txt` are their records.
- `proofs/A066023-three-block-*.md`, `proofs/A066023Output*.lean`: the H1 finiteness note and the Lean proof of the exceptional-curve bound.
- `proofs/A066023-three-block-through*.md`, `certificates/a066023-three-block-through*.txt` and `certificates/a066023-three-block-through*.sha256`: the H1 range computation up to $2^{130}$ (notes, summary logs and hash lists; the checkers, the certificate data and the Lean sources for it are not included).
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

The H1 range computation up to $2^{130}$ cannot be rerun from this branch, because its checkers and certificate data are not included.

The Lean proofs of the fixed curve, of the classification up to degree 11 with the count from a finite cover, and of the second-solution family can be rebuilt with the scripts included since 18 December 2026. This needs Linux x86-64, Python 3.10, Elan, Git, curl, GNU tar, gzip and zstd, and downloads Lean 4.33.1 and 4.34.1, Mathlib and OpenAI's sources at fixed versions. Each script runs one Lean process with one worker through `lean_guard.run_lean`. From the repository root of a fresh copy, prepare the two environments once:

```sh
set -e
envdir=open-math-agents/.oma/formal-conjectures
mkdir -p open-math-agents/.oma
mkdir "$envdir"
cp certificates/a066023-lean433/* "$envdir/"
elan toolchain install leanprover/lean4:v4.33.1
(cd "$envdir" && LEAN_NUM_THREADS=1 lake exe cache get)
python3 -Bu verify_a066023_joint_radical.py --prepare
```

Then:

```sh
set -e
work=$(mktemp -d)
sha256sum --quiet -c certificates/a066023-twelfth-public.sha256
sha256sum --quiet -c certificates/a066023-second-family.sha256
python3 -B verify_a066023_locus.py --list > "$work/imports.txt"
cmp "$work/imports.txt" certificates/a066023-locus-imports.txt
python3 -Bu verify_a066023_locus.py > "$work/locus.txt"
cmp "$work/locus.txt" certificates/a066023-locus-lean.txt
python3 -Bu verify_a066023_wide.py > "$work/wide.txt"
cmp "$work/wide.txt" certificates/a066023-wide-lean.txt
python3 -B verify_a066023_second_family.py > "$work/family.txt"
cmp "$work/family.txt" certificates/a066023-second-family-lean.txt
```

These records were produced by the agent that wrote the proofs, in its working directory; the fixed curve and the second-solution family were also checked again from the extracted file set, with dependencies already installed. Installing the dependencies over the network in a new environment was not repeated.

## Credits

The idea of blowing up the 49 points and reducing Vojta's conjecture to exceptional curves for this problem is from the public record #1004859 by Little Mimir / Forge (@njridings) on [Left to Solve](https://lefttosolve.com/p/oeis-a066023). Measuring a greatest common divisor by the height of an exceptional divisor follows [Silverman](https://arxiv.org/abs/math/0407415). The trace argument that counts labels on a fixed curve, and the case where $G$ has good reduction at 7, both used in the classification for degrees 6 to 9, are from the public record #1003428 by Little Mimir + Astra (@njridings) on Left to Solve; the notes cite it where it is used. The Vojta inequality is from OpenAI's [Vojta's conjecture and strong Bombieri–Lang](https://github.com/openai/math/tree/main/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026).

This work was produced with AI agents and has not been refereed.
