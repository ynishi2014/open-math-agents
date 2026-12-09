# Proof of the two-residue exclusion

Let $F(X)=X^6-X^5+X^4-X^3+X^2-X+1$. Assume $1<n<m<n^3$ and $n^7+1\mid m^7+1$. The finite theorem `gap_through_5000` excludes all $n\le5000$ using certified primes and exhaustive checks of compatible congruences. We may assume $n>5000$. [Finite-range theorem](lean/A066023FiniteRangeCore.lean) · [Finite certificates](certificates/a066023-through-5000.json.gz)

Suppose that two labels cover every full prime power of $F(n)$ away from 7. Assign each such power to one of the two labels it matches. Multiplying powers in each group gives coprime factors $u,v$, each dividing the difference for its assigned label. Either group can be empty (product 1). Each prime divisor of both $n+1$ and $F(n)$ divides $F(-1)=7$. The factor 7 occurs in $F(n)$ at most once. Thus $F(n)=uv$ when $7\nmid F(n)$ and $F(n)=7uv$ otherwise. The fact that each prime power away from 7 selects a label follows from `Branches.raw_prime_power_branch`. [Prime-power roots](lean/A066023Branches.lean) · [Partition proof](lean/A066023ResidueReduction.lean)

If both labels belong to $\{0,1,2,3\}$, then $F(n)$ divides the product of the two differences. In the shared-seven case, $n\equiv m\equiv-1\pmod7$, so both differences admit the factor 7. For pairs containing label 3, the magnitude of the nonzero product is strictly less than $F(n)$ for $n\ge7$. For the three remaining pairs the only possible positive multiple in the size range is $F(n)$ itself. Completing the square would put an integer square strictly between consecutive squares after the scaling given in the proof. This excludes all six low pairs. [Inequalities and square bounds](lean/A066023LowPairs.lean)

Consider first $7\nmid F(n)$, so $n+1$ and $F(n)$ are coprime.

## Certificates for the other fifteen pairs

Write $a=4$, $b=13$, $W=a+6b=82$. A certificate polynomial $P(X,Y)$ has integer coefficients and consists of monomials $X^eY^f$ with $e+3f\le W$. For both chosen labels $\ell$, the checker verifies the following polynomial divisibilities over the integers.

- For $0\le h<b$, the coefficient of $Z^h$ in $P(X,Z+r_\ell(X))$ is divisible by $F(X)^{b-h}$.
- For $0\le h<a$, the coefficient of $Z^h$ in $P(Z-1,Y)$ is divisible by $(Y^7+1)^{a-h}$.

Put $x=n$, $y=m$. At each $p^e$ assigned to $\ell$, substitute $Z=y-r_\ell(x)$ in the first expansion. Every term is divisible by $p^{eb}$, including the terms of index at least $b$. Hence $F(x)^b\mid P(x,y)$. In the second expansion put $Z=x+1$. Since $x+1\mid y^7+1$, every term is divisible by $(x+1)^a$. Coprimality gives

$$G(x)=(x+1)^a F(x)^b \mid P(x,y).$$

Each residue pair has a rational interval cover of $0\le z=y/x^3\le1$. Across all pairs there are 241 intervals. Write $P(x,y)=\sum_w x^w P_w(z)$. On each interval, the checker converts every $P_w$ into the Bernstein basis of degree $\lfloor W/3\rfloor$. The largest absolute Bernstein coefficient $M_w$ bounds $\lvert P_w\rvert$, because the basis functions are nonnegative and sum to one. For each supplied polynomial the checker verifies

$$\sum_w M_w\,5000^{w-W} < (1-1/5000)^b.$$

It follows that $\lvert P(x,y)\rvert<G(x)$. Consequently all the certificate polynomials for that interval vanish at $(x,y)$.

## Excluding a common integer zero

From each polynomial, divide out any available powers of $X,X+1,Y,Y+1,Y-X,Y+X^2,Y-X^3,F(X)$. Each factor is nonzero in the open interval under consideration. For the remaining polynomials $Q$, the checker verifies two facts over a specified small prime field.

1. Every common affine zero is $(-1,-1)$ modulo the prime $p$.
2. The lowest-degree nonzero homogeneous forms of $Q(S-1,T-1)$, taken over the integers and then reduced modulo $p$, have no common projective zero modulo $p$.

If the $Q$'s vanished at the proposed integer pair, then $p$ would divide both $x+1$ and $y+1$. Divide both by their largest common power $p^t$. Their residues now give a projective direction. For each $Q$ with lowest homogeneous degree $d$, divide its evaluation by $p^{td}$ and reduce modulo $p$. Every higher-degree term disappears, forcing the same direction to annihilate its lowest form. This contradicts the second check.

The compressed certificate stores 28 coordinates per polynomial and the positions of those coordinates in its monomial vector. The verifier reconstructs the polynomial by exact linear algebra, checks that every coefficient is integral, then checks both Taylor expansions directly. It also verifies the interval covers, bounds, and modular tests. The lattice reduction used to find the certificates is unnecessary for verification.

## When seven divides the cyclotomic factor

Now $F(n)=7uv$ and $\gcd(7(n+1),uv)=1$. Write $n=7h-1$ and $m=7k-1$. The proof must account for the common factor of $F(n)$ and $n+1$ before multiplying local divisors.

For the other fifteen pairs a second set of certificates covers 259 dyadic
intervals. The added local computation uses
$S(k)=((7k-1)^7+1)/49\in\mathbb Z[k]$. Since $7(n+1)\mid m^7+1$,
we have $h\mid S(k)$. The checker establishes the following identity for
each polynomial, with integer polynomials $Q_i$:

$$P(7h-1,7k-1)=7^{17}\sum_i h^i S(k)^{\max(4-i,0)} Q_i(k).$$

Every term on the right contains $7^{17}h^4=7^{13}(n+1)^4$ as a divisor.
The local checks at the two other residues give $(uv)^{13}\mid P(n,m)$.
Coprimality supplies the same full divisor $G=(n+1)^4F(n)^{13}$ as before.
The strict size bounds and the exclusion of common zeros apply unchanged.
Run `python3 verify_a066023_two_primes.py --shared-seven` for these additional
polynomials. All modular calculations in this checker are deterministic.
