# Polynomial families on a Pell conic

**Theorem.** Fix a positive nonsquare integer $D$ and polynomials $g,h\in\mathbb Q[x,y]$. Suppose $g$ is nonconstant on $x^2-Dy^2=1$ and has total degree at most two. Only finitely many integral points on the conic give integers $n=g(x,y)$ and $m=h(x,y)$ satisfying
\[
 1<n<m<n^3,\qquad n^7+1\mid m^7+1.
\]
There is no degree bound on $h$. The result concerns each fixed pair of polynomials. It does not compute the finite exceptional set. The affine conic has two conjugate poles at infinity, allowing distinct leading ratios that do not occur on the polynomial line. [Polynomial-line results](A066023-polynomial.md)

The conclusion extends to every input polynomial of total degree at most **three** on this conic, even for rational-function outputs defined at the points in question. The input has map degree at most six on the normalization because it has pole order at most three at either end. The minimal equation of the output over the input line has ordinate degree dividing this map degree, so the fixed-equation theorem gives finiteness. [Sextic proof](proofs/A066023-sextic-two-poles.md)

## From infinitely many exceptions to divisibility of functions

Put $K=\mathbb Q(\sqrt D)$ and $u=x+y\sqrt D$, so $u^{-1}=x-y\sqrt D$. The coordinate ring over $K$ is $K[u,u^{-1}]$. Rational functions defined over $\mathbb Q$ are invariant under conjugation of their coefficients accompanied by $u\mapsto u^{-1}$. Write $G=-g$ and $H=-h$. If infinitely many points satisfy the conditions, pass to a subsequence along which $|u|\to\infty$, interchanging $u,u^{-1}$ if necessary. Bounded $|u|$ and $|u^{-1}|$ bound $|x|,|y|$. The two pole orders of $G$ coincide, say $a\ge1$. Those of $H$ also coincide, say $b$, and the inequalities give $a\le b\le3a$. The map $G$ from the projective conic to the projective line has degree $d=2a$.

At every point in the subsequence, $J=(H^7-1)/(G^7-1)$ takes integer values. At $u=\infty$ write its positive-power polynomial part as $P(u)$ and its constant term as $\gamma\in K$. Then $J-P(u)-\bar P(u^{-1})\to\gamma$. A single integer clears the algebraic denominators of the coefficients of $P$. On integral Pell points $u,u^{-1}$ are algebraic integers, so $P(u)+\bar P(u^{-1})$ lies in a fixed lattice $L^{-1}\mathbb Z$. A convergent sequence in this lattice is eventually constant. A rational function taking the same value infinitely often is constant. Thus $J$ is Laurent polynomial and $G^7-1\mid H^7-1$ in the affine coordinate ring.

The pullback divisibility includes all multiplicities. At a point above $G=z$ with $z^7=1$ and ramification index $e$, the local vanishing order of $H-H(P)$ is at least $e$, since the seven roots of unity are distinct. If $d<6$, each residue field at a point above $G=1$ has degree at most $d$. A primitive seventh root has degree six. Therefore $H=1$ on this fiber and $G-1\mid H-1$.

## The first two traces

Assume initially that $G-1\mid H-1$. At a fixed primitive seventh root $z$, write $c_j$ for the multiplicity of $H=z^j$ in the fiber of $G=z$, so $\sum_{j=0}^6 c_j=d$. The traces $P_1(Z)=\operatorname{Tr}(H)$ and $P_2(Z)=\operatorname{Tr}(H^2)$ in the extension $\mathbb Q(x,y)/\mathbb Q(G)$ are rational polynomials of degrees at most $3,6$. They have no finite poles because $G$ and $H$ have the same poles, and comparison of pole orders gives the degree bounds. At a finite fiber, the trace specializes to the sum of the values counted with multiplicity.

At $Z=z$ the polynomial $\sum c_j Z^j-P_1(Z)$ vanishes, so it is a scalar multiple of $\Phi_7(Z)$. Its value at $1$ is zero. Hence $c_4=c_5=c_6=0$, $P_1(Z)=\sum_{j=0}^3c_jZ^j$, and $P_2(Z)=\sum_{j=0}^3c_jZ^{2j}$ follows by agreement at all seven roots.

When $b<3a$, the coefficient of $Z^3$ gives $c_3=0$. If $r$ distinct labels occur, the product of their $H-G^j$ is divisible by $(G-1)^r\Phi_7(G)$. Each factor has pole order strictly below $3a$ and $r\le3$. The denominator has pole order $(r+6)a$ at each end, so the product vanishes identically. Every resulting identity $H=G^j$ gives a value outside the open interval.

When $b=3a$, let $\lambda,\lambda'$ be the respective leading values of $H/G^3$ at the two poles. Each occurs $a$ times on the sheets of $G$ at infinity. The leading trace coefficients give
\[
 a(\lambda+\lambda')=a(\lambda^2+\lambda'^2)=c_3.
\]
If the two are equal, they are one, since they are nonzero. Thus $c_3=d$ and $\Phi_7(G)\mid H-G^3$ forces equality by pole orders. Otherwise, writing $\mu=c_3/d$, the two conjugates are $\mu\pm\sqrt{\mu(1-\mu)}$. In particular $c_3>0$ and $c_3(d-c_3)$ is not a square.

One or two occurring labels again force a vanishing factor by the product argument. With exactly three labels, the quotient of that product by $(G-1)^3\Phi_7(G)$ is a constant. Its values at the two poles are $\lambda^2(\lambda-1)$ and $\lambda'^2(\lambda'-1)$. Equality, together with the two trace equations, gives $\lambda\lambda'=0$, impossible. Thus all four labels occur. This already excludes $d=2$. At $d=4$ each occurs once, $\mu=1/4$ and $K=\mathbb Q(\sqrt3)$.

## Excluding the degree-four map

Set $T=(H-1)/(G-1)$, regular on the affine conic. In the primitive fiber, its four distinct values are the specializations of $S_0=0$, $S_1=1$, $S_2=1+Z$, $S_3=1+Z+Z^2$. Hence $T$ generates the degree-four function field over $\mathbb Q(G)$. Its monic minimal polynomial $F(Z,Y)$ has $k$th elementary coefficient of degree at most $2k$ by the pole orders of $T,G$. Subtract $\prod_{j=0}^3 (Y-S_j)$. All remaining coefficients are divisible by $\Phi_7(Z)$. At infinity the leading polynomial in $T/Z^2$ is $(Y^2-Y/2-1/8)^2$. Degree comparison gives exactly
\[
 F(Z,Y)=\prod_{j=0}^3(Y-S_j)+\Phi_7(Z)\bigl(Y/8+Z^2/64+BZ+C\bigr),\qquad B,C\in\mathbb Q.
\]

Write $\mathcal D=\operatorname{disc}_Y F$. Its square class in $\mathbb Q(Z)$ must have a representative of degree at most four. Indeed the conic has a rational parameter $v$ since it has a rational point. Choose $v=\infty$ away from the poles of $G$. Then $G=P(v)/q(v)^2$ with $q$ a monic irreducible quadratic and $\deg P\le4$. Write $L=P-Zq^2$, of degree four in $v$, with leading coefficient $\ell(Z)$. The polynomial $W=qP'-2Pq'$ has degree at most four by leading cancellation. At a root of $L$, $qL'=W$. The product formula for the resultant therefore gives
\[
 \operatorname{disc}_v(L)=\ell(Z)^{4-\deg W}\operatorname{Res}_v(L,W)/\operatorname{Res}_v(L,q).
\]
The denominator is the nonzero constant $\operatorname{Res}(P,q)$, and the numerator has degree at most four in $Z$. The discriminants of the two degree-four generators have square ratio by the Vandermonde determinant. Consequently the sum of degrees of irreducible factors of $\mathcal D$ having odd multiplicity is at most four.

The same degree bound holds in any nonzero primitive reduction of $\mathcal D$ modulo three. Over $\mathbb Q[Z]$ write it as a scalar times a polynomial of degree at most four times a square. Make both factors primitive at three and use multiplicativity of the Gauss norm. In the reduction the odd part divides the first factor.

If $B,C$ are integral at three, the odd-part degrees for the nine residue pairs $(B,C)$ are the rows
\[
 \begin{pmatrix}15&21&21\\17&9&19\\17&21&19\end{pmatrix}.
\]
If instead $-e=\min(v_3(B),v_3(C))<0$, reduce $3^{3e}\mathcal D$. The discriminant of a monic quartic has degree three in its constant term, with highest coefficient $256$. All other quartic coefficients here are integral at three. The reduction is therefore $256\Phi_7(Z)^3(\beta Z+\gamma)^3$, where $\beta,\gamma$ are the residues of $3^e B,3^e C$, not both zero. The polynomial $\Phi_7$ is separable and has no linear factor in $\mathbb F_3[Z]$. The odd-part degree is thus six or seven. Both alternatives contradict the bound of four. Since total degree at most two gives $a\le2$, this proves the theorem.

## Additional contact obstructions in larger degrees

Continue to assume $G-1\mid H-1$ and $b=3a$, with all four labels occurring. Let $F$ now denote the degree-$d$ characteristic polynomial of $T$, including any multiplicity from a proper subfield. Put $F_0=\prod(Y-S_j)^{c_j}$ and $F=F_0+\Phi_7 Q$. Its coefficient on $Y^{d-k}$ has degree at most $2k$ in $Z$. Thus $Q$ has no terms for $k<3$, and the remaining $Z$-degrees are at most $2k-6$. The top coefficients are fixed by comparing
\[
 (Y^2-2\mu Y+\mu(2\mu-1))^{d/2}-Y^{d-c_3}(Y-1)^{c_3}.
\]
For each $j$ and each $h<c_j-1$, the $h$th divided $Y$-derivative of $Q$ at $Y=S_j$ must vanish modulo $\Phi_7^{c_j-1-h}$. Indeed each sheet of label $j$ has $T-S_j(G)=O(G-z)$ in its local Puiseux expansion. Differentiating the product over sheets leaves at least $c_j-h$ such factors, while passing to $Q$ cancels one factor $\Phi_7$. These are rational linear conditions in the remaining coefficients of $Q$.

The exact row reductions exclude all nine candidate multiplicities in degree six, all 29 in degree ten, and all 271 in degree fourteen. In degree eight the only surviving tuple is $(2,2,2,2)$ and the linear system then has eight free parameters. Degree four has the two parameters $B,C$ eliminated above. In particular an infinite Pell counterfamily with $G-1\mid H-1$ is impossible for pole order $a=3,5,7$ as well. The condition on the fiber at one is an additional hypothesis in these larger degrees.

The octic eight-parameter family also has no rational normalization with the required poles. This resolves the ordinary fiber in degree eight and gives a criterion for quartic and quintic inputs in the first Pell coordinate below. [Octic discriminants and ramification](proofs/A066023-octic-ordinary.md)

The following command checks the quartic resultants, factorizations modulo three and rational row reductions using Python 3.10+ and `python-flint` 0.9.0. [Verifier](check_a066023_pell_families.py)

```sh
python3 -m pip install python-flint==0.9.0
python3 check_a066023_pell_families.py
```

## Inputs that are powers of the Pell coordinate

**Theorem.** For every integer $k\ge1$, the same finiteness conclusion holds with $n=x^k$ and any fixed $h\in\mathbb Q(x,y)$. More generally, the preceding theorem also permits rational $h$. Indeed, a rational function taking integer values along an infinite sequence of integral Pell points is Laurent polynomial by the same discrete-lattice argument applied directly to that function. An invariant Laurent polynomial belongs to the rational affine coordinate ring, since this ring extends to $K[u,u^{-1}]$ over $K$.

For $n=x^k$, write $h=P(x)+yQ(x)$ in this ring. Its pole order is $\max(\deg P,\deg Q+1)$, since a cancellation of equal-order leading terms would equate a nonzero rational ratio with $\pm1/\sqrt D$. Thus $\deg P\le3k$ and $\deg Q\le3k-1$ on any hypothetical infinite exceptional sequence.

If $\alpha$ is a root of $\Phi_{14}(x^k)$, its order $N$ is divisible by seven. We claim that $(\alpha^2-1)/D$ is not a square in $E=\mathbb Q(\alpha)$. Otherwise write it as $w^2$. Complex conjugation gives $(\bar w/w)^2=-\alpha^{-2}$ and therefore $i\in E$. When $4\nmid N$, the cyclotomic automorphism given by an integer congruent to $1\bmod N$ and $3\bmod4$ fixes $E$ and moves $i$, a contradiction. When $4\mid N$, choose an embedding with $\alpha=\exp(2\pi i/N)$. Now $w\bar w=\pm i(\alpha-\alpha^{-1})/D$ is totally positive. Yet an automorphism fixing $i$ reverses the sign of the expression on the right. For $8\mid N$ take the exponent $r=N/2+1$. Otherwise $N=4d$ with odd $d\ge7$. Take $r=4d-(d+2)$ if $d\equiv1\pmod4$ and $r=4d-(d+4)$ if $d\equiv3\pmod4$. In both cases $r$ is a unit modulo $N$, $r\equiv1\pmod4$ and $N/2<r<N$. This proves the claim.

Above $x=\alpha$ the two points have $y=\pm\sqrt{(\alpha^2-1)/D}$. All roots of $Z^7+1$ lie in $E$, since $\alpha^k$ is a primitive fourteenth root. The divisibility of functions forces both $P(\alpha)\pm yQ(\alpha)$ into this field. The nonsquare claim forces $Q(\alpha)=0$. There are $6k$ distinct such $\alpha$, so $Q=0$.

Finally, $P(\alpha)^7=-1$ holds at **all** $7k$ roots of $x^{7k}+1$. They lie on the unit circle, so $P(\alpha)P(\alpha^{-1})=1$. The Laurent polynomial $P(X)P(X^{-1})-1$ has support in $[-3k,3k]$. Its $7k$ zeros force it to vanish identically. Hence $P$ is a Laurent unit, and since it is a polynomial it equals $cX^j$ with $c=\pm1$. Evaluation at a primitive $14k$th root forces $j=ak$ and $c=(-1)^{a+1}$. The degree bound leaves $-1,x^k,-x^{2k},x^{3k}$, as required.

## Quartic and quintic polynomials in the first Pell coordinate

Let \(v^2-Dw^2=1\) with positive nonsquare integer \(D\). Fix \(g\in\mathbb Z[V]\) of degree four or five and any rational function \(H(v,w)\) defined at the samples. Only finitely many integral Pell points give interior pairs \(n=g(v),m=H(v,w)\) if the absolute leading coefficient of \(g\) is at most **12**. This includes all monic quartics and quintics, with arbitrary other coefficients. The same holds for arbitrarily large squarefree leading coefficients all of whose prime factors are \(2,3,4,5\bmod7\).

Here is a criterion for general leading coefficients. An infinite family requires a primitive irreducible cubic factor \(f(V)=aV^3+bV^2+cV+d\) of \(g(V)+1\), with \(a>0\). It must generate the real cubic field \(L^+=\mathbb Q(\zeta_7)^+\). All its roots must lie strictly between \(-1\) and 1. At a root \(v\), the field \(L^+\) must contain a square root of \((1-v^2)/(7D)\).

Indeed \(g(v)\) has map degree eight or ten on the conic. If \(\mathbb Q(g,H)\) were a proper subfield of its function field, then \([\mathbb Q(g,H):\mathbb Q(g)]\le5\) and the fixed-curve result would give finiteness. In degree eight or ten the ordinary fiber over \(-g=1\) has now been excluded. The six primitive output values there have multiplicity one, so the six corresponding points form a closed point with residue field \(L=\mathbb Q(\zeta_7)\). Its coordinate \(v\) satisfies \(g(v)=-1\) and adjoining \(w\) to \(\mathbb Q(v)\) gives \(L\) with relative degree at most two. Thus \(v\) has degree three, since its degree divides six and is at most five. The unique cubic subfield is \(L^+\), while \(L=L^+(\sqrt{-7})\). The element \(w\) is outside the cubic field and has square in it, so \(w=z\sqrt{-7}\) for some nonzero \(z\in L^+\). This proves \(1-v^2=7Dz^2\) and the strict bounds at all three real embeddings. For monic \(g\), the nonzero algebraic integer \(v\) would then have norm strictly between \(-1\) and 1, already impossible. [Ordinary octic and degree-ten exclusion](proofs/A066023-octic-ordinary.md) · [Seventh cyclotomic field](https://www.lmfdb.org/NumberField/6.0.16807.1) · [Real cubic subfield](https://www.lmfdb.org/NumberField/3.3.49.1)

By Gauss's lemma \(a\) divides the absolute leading coefficient of \(g\). The discriminant of \(f\) is 49 times a square: the basis \(1,av,av^2+bv\) of an order in \(L^+\) has discriminant \(\operatorname{disc}f\), and the field discriminant is 49. Closure under multiplication follows from \((av)^2=a(av^2+bv)-b(av)\), \((av)(av^2+bv)=-c(av)-ad\), and \((av^2+bv)^2=-c(av^2+bv)-d(av)-bd\). If a prime \(p\equiv2,3,4,5\bmod7\) divides \(a\), its exponent in \(a\) is a multiple of three. Indeed it is inert and unramified in \(L^+\); the three conjugates have the same integral \(p\)-adic valuation. The primitive polynomial's Gauss norm then gives \(v_p(a)=-3\min(0,v_p(v))\). This proves the asserted squarefree case.

For the uniform bound 12 one may replace \(v\) by \(-v\) so \(b\ge0\), and, if \(b=0\), choose \(d>0\). The embeddings imply \(|b|,|c|<3a\), \(0<|d|<a\), \(f(-1)<0<f(1)\), and \(f'(\pm1)>0\). Put \(r=-f(1)f(-1)>0\). The norm of \(1-v^2\) is \(r/a^2\); its square class must be \(7D\), and \(r(1-v^2)\) must be a square in \(L^+\). Exact enumeration of the preceding coefficient bounds, irreducibility and discriminant leaves the following four candidates. The last column gives the degrees of the rational factors of \(\operatorname{Res}_V(f,Z^2-r(1-V^2))\).

| \((a,b,c,d)\) | \(r\) | Factor degrees |
|---|---:|---|
| \((7,7,0,-1)\) | 13 | 6 |
| \((8,4,-4,-1)\) | 7 | 3, 3 |
| \((11,3,-8,-3)\) | 9 | 6 |
| \((12,9,-3,-2)\) | 32 | 6 |

An irreducible sextic rules out a square root in the cubic field. In the other row the norm condition forces \(D\) to be a rational square. The coefficient bound for this fiber test is sharp. At 13 let \(s=\zeta_7+\zeta_7^{-1}\), \(v=(1-s^2)/(1+s^2)\) and \(w=2s\sqrt{-7}/(7(1+s^2))\). Then \(v^2-7w^2=1\), and the cubic of \(v\) is \(f=13V^3+V^2-5V-1\). Both \(g=Vf-1\) and \(g=V^2 f-1\) have a point of residue field \(L\) in the required fiber. This example verifies the boundary of the fiber test; the existence of an integer counterexample remains open. Run `python3 check_a066023_octic_ordinary.py` from the repository root with python-flint 0.9.0 to reproduce the coefficients, factorizations and boundary resultant. [Verifier](check_a066023_octic_ordinary.py)
