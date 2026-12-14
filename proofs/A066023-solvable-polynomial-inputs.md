# Indecomposable inputs with solvable monodromy

Let \(G,H\in\mathbb Q[T]\), with \(d=\deg G>1,\ \deg H\le3d,\ G^7-1\mid H^7-1\). Suppose \(G\) is indecomposable even over \(\mathbb C\), and the splitting field of \(G(T)-Z\) over \(\mathbb C(Z)\) has solvable Galois group. Then \(H=1,G,G^2\), or \(G^3\). The coefficients and degree of \(G\) are unrestricted.

There is also a composition result. Take any finite composition of rational affine changes and factors \(D_j(T,B)\), each with \(B\in\mathbb Q\) and \(\gcd(j,21)=1\). Here \(D_j(z+B/z,B)=z^j+(B/z)^j\) for \(B\ne0\), and \(D_j(T,0)=T^j\). The classification holds for the resulting \(G\), irrespective of the number of factors. For example,
\[
       G(T)=\frac{D_{11}((D_5(T,-2)-3)/7,\,5)+1}{49}
\]
is covered; both intermediate constants and the input degree can be varied as above. [Dickson recurrence and composition](https://www.algebra.uni-linz.ac.at/~xbx/pub/DA/DA.pdf#page=43)

## Ramification of the preimages of 1

It suffices to show that no root \(s\) of \(G-1\) generates a field containing \(K=\mathbb Q(\zeta_7)\). Indeed \(H(s)\in\mu_7\) must then be 1, and the original divisibility supplies the multiplicities. The trace theorem applied to \(G-1\mid H-1\) gives the classification. [Trace argument](../A066023-polynomial.md)

Start over \(\mathbb Q_7\) at the value 1 and take preimages one factor at a time. Rational affine changes introduce no extension. For \(D_j(T,B)=v\) with \(B\ne0\), first adjoin a root \(U\) of \(U^2-vU+B^j=0\), then \(\mu_j\), then a \(j\)-th root \(z\) of \(U\). All preimages are of the form \(z\omega+B/(z\omega)\) for \(\omega\in\mu_j\). The successive ramification indices divide two, equal one, and divide \(j\), respectively. In the middle step roots of unity of order prime to 7 lie in an unramified extension. In the last step adjoining a radical in the presence of \(\mu_j\) gives a cyclic group of order dividing \(j\). For \(B=0\) only the last two steps are needed, and the preimage of zero is rational. Repeated extensions have ramification index prime to three. In contrast \(\mathbb Q_7(\zeta_7)\) is totally ramified of degree six, by the Eisenstein polynomial \(\Phi_7(X+1)\). Taking a completion of any proposed root field proves the assertion for compositions.

## From the geometric Galois group to the polynomial

The classical classification of indecomposable polynomials with solvable geometric monodromy gives degree four, or a prime degree with a power or Chebyshev polynomial up to affine changes. The following derivation also determines the rational form needed by the local argument. [Müller, *Primitive Monodromy Groups of Polynomials*](https://ypfmde.github.io/Papers/mon.pdf) · [Indecomposability and primitivity, Lemma 3.2](https://pmc.ncbi.nlm.nih.gov/articles/PMC6314277/)

The group acts primitively on the \(d\) roots. A minimal nontrivial normal subgroup \(V\) of a finite solvable group is elementary abelian, of some prime exponent \(p\). Its orbits form a block system; it is transitive, since the action is faithful. An abelian transitive subgroup acts regularly, because a point stabilizer fixes every point. Identifying the roots with \(V=\mathbb F_p^h\), the whole group acts by affine transformations. The inertia at the unique pole of the polynomial is a \(d\)-cycle in characteristic zero. Hence \(\mathrm{AGL}(h,p)\) has an element of order \(d=p^h\). In its linear realization of dimension \(h+1\), a \(p\)-element is unipotent and has order at most \(p^{\lceil\log_p(h+1)\rceil}\). This leaves only \(h=1\) or \(p=h=2\).

Degree four and all degrees through nine are already classified. In the remaining case \(d=p\ge11\), each nontrivial affine permutation of \(\mathbb F_p\) is a translation of index \(p-1\) or has one fixed point and index \((p-1)(1-1/e)\), with \(e\ge2\) its multiplier's order. Here index means \(p\) minus the number of cycles. Riemann–Hurwitz, after the pole contributes \(p-1\), leaves total finite index \(p-1\). Thus there is a single finite translation, or exactly two finite involutions. [Classification through input degree nine](A066023-degree-nine-polynomials.md)

In the first case \(G=c+A(T-h)^p\) with \(h,c,A\) rational by uniqueness of the finite critical point and its value. In the second case let \(v_1,v_2\) be the critical values, \(c=(v_1+v_2)/2,\ \delta=(v_1-v_2)^2/4\). Both are rational by Galois symmetry. Each finite involution gives \((p-1)/2\) simple critical points and one unramified preimage. Hence
\[
          (G-c)^2-\delta=P(T)G'(T)^2/p^2
\]
with \(P\) a monic rational quadratic whose two roots are the distinct unramified preimages. Write \(P=(T-h)^2-4B\), with \(h,B\in\mathbb Q,\ B\ne0\). Differentiating and cancelling \(G'\) gives
\[
      ((T-h)^2-4B)G''+(T-h)G'=p^2(G-c).
\]
The Laurent identity shows that \(D_p(T-h,B)\) satisfies this equation for \(G-c\). Alternatively differentiate after \(T-h=z+B/z\). A nonzero difference of solutions of degree \(j<p\) would have \(j^2=p^2\) on its leading term. Thus \(G=c+A D_p(T-h,B)\), with rational leading coefficient \(A\). Since \(p\ge11\) is prime, both forms fall under the local ramification argument. This proves the claimed result for all indecomposable inputs with solvable geometric monodromy.

## Compositions with unit Dickson parameters at 7

A second unrestricted composition result includes indices divisible by three. Allow affine maps whose slope is a 7-adic unit and whose translation is 7-integral, and allow \(D_j(T,B)\) with rational \(B\) a 7-adic unit and \(7\nmid j\). Any finite composition again admits only the four standard rational outputs. Indeed start at the integral value 1. At each Dickson step, \(U\) and \(B^j/U\) are both integral by their quadratic equation, with unit product, so both are units. Adjoining a root of \(X^j-U\) adds no ramification: its reduction has only simple nonzero roots, all of which lift over a finite unramified extension by Hensel's lemma. The quadratic step may contribute an index two, and the preimages \(z+B/z\) stay integral. Inverse affine changes also preserve integrality. Thus all ramification indices in the tower are powers of two. For instance every iterate of \(D_{15}(T,5)+1\) satisfies the classification. The same proof permits other factors from the earlier composition theorem whenever the successive target values remain integral and the possible indices remain prime to three.
