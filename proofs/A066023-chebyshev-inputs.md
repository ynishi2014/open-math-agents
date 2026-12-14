# Chebyshev inputs of unrestricted degree

Write \(D_0=2,\ D_1=X,\ D_{j+2}=XD_{j+1}-D_j\), so \(D_j(z+z^{-1})=z^j+z^{-j}\). Let \(q,b\in\mathbb Q,\ b\ne0,\ k\ge1\), and set
\[
                G_k(T)=1+(D_k(T)-q)/b .
\]
Call a rational polynomial \(H\) admissible if \(\deg H\le3k\) and \(G_k^7-1\mid H^7-1\). The four standard outputs are \(1,G_k,G_k^2,G_k^3\). Changing signs \(n=-G_k(t),\,m=-H(t)\) gives the A066023 convention. Rational invertible affine changes of the parameter preserve these statements.

* If \(7\nmid k\), all outputs are standard for every rational \(q,b\). For arbitrary \(k\), a nonstandard output requires \(|q|>2\) and \(q=D_7(w)\) for some rational \(w\).
* For **integer** \(q,b\), the same classification holds for every \(k\) if \(0<|b|\le10^9\) or \(1218\nmid b\). More generally, the number of nonzero integers \(|b|\le B\) allowing any nonstandard output, for **any** integer \(q\) and **any** degree \(k\), is \(O_\epsilon(B^{1/6+1/117649+\epsilon})\). [Count over all shifts](A066023-chebyshev-count.md)
* For rational \(q,b\), a nonstandard output requires the least common denominator to be a seventh power or seven to the sixth power times a seventh power. In particular every pair of squarefree common denominator greater than one gives only standard outputs. The number of exceptional rational pairs of projective height at most \(H\) is \(O_\epsilon(H^{2/7+1/117649+\epsilon})\). [Height count](A066023-chebyshev-count.md#rational-pairs-of-bounded-projective-height) Each rational affine line in the \((q,b)\)-plane contains only finitely many exceptional pairs. For a fixed pair, the set of exceptional degrees is a computable finite union of sets of multiples.

These conclusions concern identities of polynomials. For each fixed pair of input and output polynomials, infinitely many integer specializations satisfying the divisibility force the polynomial identity by division with remainder. The conclusions for degrees and coefficient families use the existing trace theorem that \(G-1\mid H-1\) forces a standard output. [Trace theorem and specialization](../A066023-polynomial.md)

## The ordinary fiber

Take a nonstandard output. Some root \(s\) of \(G_k-1\) must have \(H(s)\) a primitive seventh root. Otherwise \(G_k-1\mid H-1\), with multiplicities since the outer seventh powers have simple roots. Put \(K=\mathbb Q(\zeta_7)\). In particular \(K\subset\mathbb Q(s)\). If \(|q|\le2\), the roots of \(Z^2-qZ+1\) have absolute value one, as do all their \(k\)-th roots \(z\). Every \(s=z+z^{-1}\) is then real, which is impossible.

For \(|q|>2\), take \(U+U^{-1}=q\), so \(F=\mathbb Q(U)\) is rational or real quadratic. Write \(s=z+z^{-1}\) with \(z^k=U\), interchanging \(U\) and \(U^{-1}\) if necessary. Write \(k=7^a m,\ 7\nmid m\), and let \(M=F(\mu_m,U^{1/m})\). Then \(K\not\subset M\). Indeed \(F(\mu_m)\) has ramification index at most two at 7, whereas the real cubic subfield of \(K\) has index three there. The group of \(M/F(\mu_m)\) acts by multiplying a chosen radical by an \(m\)-th root of unity. Complex conjugation fixes \(F\) and acts by inversion on this group, so its image in every abelian quotient of \(\mathrm{Gal}(M/F)\) has exponent at most two. If \(K\subset M\), restriction to \(FK/F\) would give an image of order divisible by three, since \([KF(\mu_m):F(\mu_m)]\) is divisible by three.

Thus \(a>0\). If \(U\) is not a seventh power in \(F\), \(X^7-U\) is irreducible there. Taking a field norm of any root of degree \(j<7\) would give \(U^j\in F^{\times7}\), a contradiction. The normal field \(M/F\) cannot contain a root since it would then contain \(K\). Hence \(v=z^{7^a}\in M\) is not a seventh power, as \(v^m=U\). Taking the norm of \(z\) over \(M\) gives \([M(z):M]=7^a\). In detail, if the degree has 7-part \(7^h\) with \(h<a\), cancel \(7^h\) in the norm identity using the absence of nontrivial seventh roots of unity in \(M\). A prime-to-seven power of \(v\) would be a seventh power. Now \(K\subset M(z)\) is impossible because \([MK:M]>1\) divides six. Consequently \(U=v_0^7\) for \(v_0\in F\). In the quadratic case \(N(v_0)=1\), so \(w=v_0+v_0^{-1}\) is rational in both cases and \(D_7(w)=q\).

## Fourier coefficients on the primitive fiber

Expand \(H\) in the rational basis \(1,D_1,D_2,\ldots\). Let \(l\) be the gcd of \(k\) and all its positive indices with nonzero coefficient. The identity \(D_{jl}=D_j\circ D_l\) expresses \(H=H_0(D_l)\) and \(G_k=G_r(D_l)\) for \(r=k/l\). Division with remainder shows that divisibility descends to \(G_r,H_0\); a standard output downstairs gives one upstairs. Thus the ordinary-fiber argument applies to the reduced degree \(r\), so \(7\mid r\), and the gcd of \(r\) with the remaining indices is one.

Write \(Q=q+b(\zeta_7-1)\), choose \(U+U^{-1}=Q\), and take \(u^r=U\). For every \(\omega\in\mu_r\),
\(H_0(u\omega+(u\omega)^{-1})\in\mu_7\). Write the Laurent polynomial \(H_0(Z+Z^{-1})=\sum a_j Z^j\), supported on \([-3r,3r]\). The Fourier coefficient at \(0<i<r\) is
\[
 u^i U^{-3} h_i(U)
 =\frac1r\sum_{\omega\in\mu_r}\omega^{-i}H_0(u\omega+(u\omega)^{-1})
 \in E=\mathbb Q(\mu_r),\qquad
 h_i(V)=\sum_{j=i+tr}a_j V^{t+3}.
\]
Here \(t=-3,\ldots,2\), so \(\deg h_i\le5\). Because \(\zeta_7=1+(U+U^{-1}-q)/b\), the degree of \(U\) is at least six. No nonzero \(h_i\) vanishes there. Thus \(u^i\in E(U)\) for all occupied nonzero classes and their gcd with \(r\) is one. Using \(u^r=U\) gives \(u\in E(U)\).

It follows that at least one of the following holds:

1. \(Q^2-4\) is a square in \(K\).
2. \(Q=D_7(x)\) for some \(x\in K\).

Indeed, when \(K(U)/K\) is quadratic, \(L=E(U)\) is abelian over \(K\). Set \(v=u^{r/7}\). For \(\sigma\in\mathrm{Gal}(L/K(U))\) write \(\sigma v=\xi v\), and choose \(\tau\) acting by \(U\mapsto U^{-1}\), so \(\tau v=\eta/v\). Both multipliers belong to \(\mu_7\subset K\). Commutativity gives \(\xi=\xi^{-1}\), hence \(\xi=1\), so \(v\in K(U)\). Multiplication by a seventh root of unity makes \(v\) have relative norm one, since squaring permutes \(\mu_7\). Now \(x=v+v^{-1}\in K\) gives the second alternative.

## Denominators of rational coefficient pairs

Write \(d\) for the least common denominator of \(q,b\) in lowest terms. A nonstandard output requires
\[
                      d=t^7\quad\text{or}\quad d=7^6t^7
                     \qquad(t\in\mathbb Z_{>0}).
\]
In particular squarefree common denominators greater than one are completely excluded, for all degrees and all numerators. The denominator of \(q=D_7(w)\) is itself a seventh power since \(D_7\) is monic integral.

To treat \(b\), we first record a consequence in the square alternative. There \(U\in K\) and \(v=u^{r/7}\in E=\mathbb Q(\mu_r)\) satisfies \(v^7=U\). Lift the automorphism \(\zeta\mapsto\zeta^2\) of \(K\) to \(\tau\in\mathrm{Gal}(E/\mathbb Q)\). For every \(\sigma\in\mathrm{Gal}(E/K)\), writing \(\sigma(v)=\xi v\) gives \(\sigma(\tau(v)/v^2)=\tau(\xi)\tau(v)/(\xi^2v^2)=\tau(v)/v^2\), by commutativity. Thus \(\tau(U)/U^2\) is a seventh power in \(K\).

Fix a rational prime \(p\) at which the denominator exponent \(h\) of \(b\) strictly exceeds that of \(q\), so \(h>0\). Normalize prime-ideal valuations in \(K\) to have value group \(\mathbb Z\). For \(p\ne7\) the extension is unramified and \(\zeta-1\) is a unit, so \(Q=q+b(\zeta-1)\) has valuation \(-h\) at **every** prime over \(p\). For \(p=7\) there is one prime and the valuation is \(1-6h<0\). Write \(-H_p\) for this common negative valuation. In the alternative \(Q=D_7(x)\), monicity gives \(7\mid H_p\). In the square alternative, \(U+U^{-1}=Q\) forces the valuation of \(U\) to be \(\pm H_p\) at every such prime. Hence the valuation of \(\tau(U)/U^2\) is one of \(\pm H_p,\pm3H_p\), all of which can be divisible by seven only if \(7\mid H_p\). This gives \(7\mid h\) for \(p\ne7\) and \(h\equiv6\pmod7\) for \(p=7\). At all other poles of the pair, the denominator exponent of \(q\) attains the maximum and is a multiple of seven. This proves the displayed restriction.

## All integral parameters

Suppose \(q,b\in\mathbb Z\). Then \(w\) is an integer because \(D_7\) is monic. The square alternative can be excluded completely. Write \(Q_i=q+b(\zeta^i-1),\ 1\le i\le6,\ M=\max(|q|,|b|)\). Since \(|\sin(2\pi i/7)|>2/7\), one has \(|b|<7|Q_i|/2,\ |q|\le |Q_i|+2|b|\). Thus \(M/8\le|Q_i|\le3M\). Suppose \(\delta^2=Q^2-4\) in \(K\). Then \(\delta\) is integral. For each embedding the two factors \(\delta_i\pm Q_i\) have product of absolute value 4. The larger is at least \(|Q_i|\), so the smaller is at most \(32/M\) and both are at most \(7M\) for \(M\ge16\). Complex conjugate embeddings have the same smaller sign. There are three pairs, so one sign is smaller in at least four embeddings. The absolute norm for that sign is a positive integer at most \((32/M)^4(7M)^2\). Hence \(M\le7168\).

The identity \(D_7(z+z^{-1})=z^7+z^{-7}\) shows strict increase for real inputs at least two, and \(D_7\) is odd. Since \(|q|>2\), \(D_7(3)=843,\ D_7(4)=10084\) leave only \(q=\pm843\). In every one of the 28,672 remaining pairs the following positive integer fails the integer-square test:
\[
 N_{K/\mathbb Q}(Q^2-4)=
 \prod_{s=q-2,q+2}\frac{(s-b)^7+b^7}{s}.
\]
This excludes any square in \(K\). Exact norm checks

In the second alternative \(x\) is integral. At \(p=2,3,29\), take \(f=\mathrm{ord}_7(p)\) and a primitive seventh root \(z\) in \(\mathbb F_{p^f}\). Necessarily \(q\in D_7(\mathbb F_p)\) and
\[
             q+b(z^i-1)\in D_7(\mathbb F_{p^f})\qquad(1\le i\le6).
\]
All six embeddings are available since \(\mathbb Z[\zeta_7]\) is the full integer ring. Exact polynomial root tests retain only \(b=0\bmod p\) at each of the three primes. At 7 the quotient \(\mathbb Z[\zeta_7]/7=\mathbb F_7[\pi]/(\pi^6)\) with \(\pi=\zeta_7-1\) gives \(D_7(x)=x^7\bmod7\), always in the constant field. Thus \(q+b\pi\) requires \(7\mid b\). Together these give \(1218\mid b\). For example \(q=843,\ b=7\) passes the ordinary test at \(w=3\), yet all degrees have only standard outputs.

## Deciding every degree for one rational pair

Since \(Q\) is nonreal, \(U\) cannot be a root of unity. In the absolute logarithmic Weil height, \(r h(u)=h(U)\). We have \(u\in E(U)\), an abelian extension of \(\mathbb Q(U)\) of base degree at most twelve. Theorem 1.2 of Amoroso–Zannier therefore gives \(h(u)\ge3^{-174}\). With \(d>0\) a common denominator for \(q,b\), \(dU\) is an algebraic integer and every conjugate of \(U\) has magnitude at most \(1+|q|+2|b|\) by its quadratic equation. Consequently
\[
             r\le 3^{174}\log\!\big(d(1+|q|+2|b|)\big).
\]
[Amoroso–Zannier, Theorem 1.2](https://iris.unito.it/retrieve/5b05af7c-a919-4761-8619-e3353b682320/AbelianoLMS2.pdf#page=2)

For each integer \(r\) up to this effective bound one may enumerate all seventh-root labels on the distinct roots of \(G_r^7-1\) in its splitting field. At a root of multiplicity \(e\), the prescribed output must equal its label modulo the \(e\)-th power of the linear factor. Interpolation with these congruences gives one representative of degree \(<7r\); retain precisely the rational polynomials of degree at most \(3r\). Each nonstandard representative pulls back to every multiple of \(r\), and the gcd reduction proves that their union exhausts the exceptional degrees. This finite decision procedure has a large bound; the integral conditions above do not require running it.

## Rational lines of coefficient pairs

On a nonvertical rational line write \(b=\lambda q+\mu\), omitting \(b=0\). Put \(P=1+\lambda(\zeta-1)\ne0,\ R=\mu(\zeta-1)\). In the second alternative the pair \(w,x\) is on \(D_7(x)=P D_7(w)+R\). The two finite critical values of \(D_7\) are \(\pm2\), with three simple critical points over each. This follows by differentiating the Laurent identity at the nontrivial fourteenth roots other than \(\pm1\). At most one of \(\pm2\) maps to \(\pm2\) under \(t\mapsto Pt+R\): an equality at \(t\) forces \(\lambda t+\mu=0\) by taking imaginary parts. Two such equalities would give \(b=0\) on the whole line.

The degree-seven plane curve is smooth at its seven points at infinity. In the affine part there are at most nine ordinary nodes, given by pairs of simple critical points over the one possible shared value. The curve is absolutely irreducible. Otherwise Bézout forces intersection multiplicity at least ten between components unless there is a line component (and a repeated component is impossible since the singularities are isolated). A line component would give \(D_7(aw+c)=P D_7(w)+R\). Comparing degrees six, seven and five yields \(c=0,\ a^7=a^5=P,\ a=\pm1,\ R=0\), which would give two shared values. The genus is therefore at least \(15-9=6\). In the square alternative the curve \(\delta^2=(P D_7(w)+R)^2-4\) has at most three double roots in its degree-fourteen right side and all other roots are simple. Its smooth model has genus at least three.

On a vertical line \(q\) is fixed, and only \(|q|>2\) matters. In the second alternative use the conjugate \(\zeta\mapsto\zeta^2\). The two output values of \(D_7\) are related by \(t\mapsto(1+\zeta)t-\zeta q\), which has no shared critical value since \(q\ne\pm2\). This gives a smooth septic as above, and its points determine \(b\). In the square alternative the product \(\prod_{i=1}^3[(q+b(\zeta^i-1))^2-4]\) is a square in \(K\). As a polynomial in \(b\) it has six distinct roots: the nonzero real numerators \(\pm2-q\) cannot compensate for the nonreal ratios of any two of \(\zeta^i-1,\ 1\le i\le3\). The resulting double cover has genus two. Faltings's theorem over \(K\) now gives finiteness in all cases. [Faltings's theorem over number fields](https://www.cambridge.org/core/books/abs/mordell-conjecture/proof-of-faltingss-theorem/F57D9BD62F84A4C9A128C87C19D9C9DE)

## Verification

From the repository root with PARI/GP 2.13.3:

~~~sh
gp -fq check_a066023_chebyshev.gp
~~~

## An integer minimum outside the verified range

Take \(k=14,\ t=3,\ q=D_7(-28)=-13372763068,\ b=-35\). The identity \(D_{14}(3)=D_7(3)^2-2=710647\) gives \(n=-G_{14}(3)=382099248\). For this individual input the exact minimum over **all** positive integer outputs is
\[
                  a(382099248)=55786427284723276809940992=382099248^3 .
\]
The primes \(824260411077391\) and \(80565662704157544649\) both divide \(\Phi_{14}(n)\). Modulo each prime, \(-n\) has order seven, and the seven possible residues of \(m\) are \(-(-n)^j\) for \(0\le j<7\). Their product modulus exceeds \(n^3\). Testing the least representatives of the 49 CRT classes against the original divisibility leaves precisely the cube in \((n,n^3]\). The PARI/GP check above verifies the specialization, prime tests, and CRT calculation; the Lean proof independently verifies primality and the minimum over all integers. Lean certificate

Using the repository's installed Lean environment and range imports, run from the repository root:

~~~sh
python3 -u verify_a066023_range.py
python3 -u verify_a066023_cube_crt_examples.py --chebyshev
~~~
