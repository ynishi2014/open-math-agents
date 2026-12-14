# Counting the integer coefficients that admit a nonstandard Chebyshev output

Let \(B\ge2\). Among **all** \((q,b)\in\mathbb Z^2\) with \(0<|b|\le B\), the number for which at least one degree \(k\) admits a nonstandard output for \(G_k=1+(D_k-q)/b\) is
\[
                    O_\epsilon(B^{1/6+1/117649+\epsilon}).
\]
There is no bound on \(q\) or \(k\) in the count. In particular, for a set of positive integers \(b\) of natural density one, every integer \(q\) and every \(k\) give only the four standard outputs. This is a density statement about the coefficients of the polynomial inputs. Its starting point is the unconditional reduction
\[
 \qquad q=D_7(w),\quad |q|>2,\quad
       D_7(x)=D_7(w)+b(\zeta-1),\quad
             w\in\mathbb Z,\ x\in\mathbb Z[\zeta],\quad \zeta=\exp(2\pi i/7).
                                                               \tag{1}
\]
[Descent and exclusion of the square alternative](A066023-chebyshev-inputs.md)

## Controlling the shift by the multiplier

Write \(W=|w|\ge3\), and write \(\sigma_a(\zeta)=\zeta^a\), \(1\le a\le6\). The seven roots of \(D_7(X)=D_7(w)\) are
\[
       x_j=\zeta^j z+\zeta^{-j}/z,\qquad
       z+z^{-1}=w,\quad z\in\mathbb R,\quad |z|>1.
\]
They have magnitude at most \(W\). For \(j\ne l\),
\[
 |x_j-x_l|\ge |\zeta^j-\zeta^l|(|z|-|z|^{-1})
          \ge 2\sin(\pi/7)\sqrt{W^2-4}> W/3 .
\]
If \((W/6)^7\le2B\) the claimed bound \(W\ll B^{2/11}\) already holds. Otherwise the product \(\prod_j|\sigma_a(x)-x_j|\le2B\) gives a unique nearest root within \(W/6\), and its distance is at most \(2B(6/W)^6\). Write its index as \(a j_a\bmod7\). Conjugation gives \(j_{-a}=j_a\). Also \(|x_j-\zeta^j w|\le 2/|z|\le4/W\). Therefore
\[
 \max_a|\sigma_a(x)-w\zeta^{a j_a}|\le E_W=4/W+2\cdot6^6B/W^6 .        \tag{2}
\]

If all \(j_a=j\), the norm of \(x-w\zeta^j\) shows that \(E_W\ge1\) unless this algebraic integer vanishes. Vanishing is impossible. For \(j=0\), (1) gives \(b=0\). For \(j\ne0\), the exponents \(j,3j,5j\bmod7\) are distinct and nonzero in \(D_7(w\zeta^j)\), with nonzero coefficients. At least two differ from 1, and at least one residue is absent after subtracting \(q+b(\zeta-1)\). A degree-six polynomial vanishing at \(\zeta\) must have all seven coefficients equal. Thus this case gives \(W\ll 1+B^{1/6}\).

In the other cases put
\[
 v_h=\sum_{a=1}^6\zeta^{a(j_a-h)},\qquad
 p_h=\operatorname{Tr}_{K/\mathbb Q}(\zeta^{-h}x)\in\mathbb Z
                 \quad (0\le h\le6).
\]
The \(v_h\) are integers of the real cubic field \(K^+\); all conjugates have absolute value at most six. Equation (2) gives \(|p_h-wv_h|\le6E_W\). The numbers \(1,v_0,\ldots,v_6\) span \(K^+\) over \(\mathbb Q\). To see this, if their span has dimension at most two, the three vectors of conjugates \((\sigma_c(v_h))_h\) are all equal or lie on one real affine line, with coordinates of the form \(A_h+B_h\sigma_c(\lambda)\) for rational \(A_h,B_h\). For a nonrational \(\lambda\in K^+\) its three conjugates are distinct. Apply the real-linear map \((t_h)\mapsto 7^{-1}\sum_h\zeta^h t_h\). Finite Fourier inversion gives the three images \(\zeta^{j_{1/c}}\), taking \(c\) modulo sign. If the \(j_a\) take two values, the images have a repetition without all being equal, which an affine-linear function of three distinct real numbers cannot do. If they take three values, these are three distinct points on the unit circle, which are not collinear.

Choose indices \(i,j\) such that \(1,v_i,v_j\) form a basis. The three rows of conjugates of this basis form a nonsingular matrix \(V\). Replace one row at a time by \((w,p_i,p_j)\) and take the three determinants. They are algebraic integers permuted by the order-three Galois group (cyclic row permutations have positive sign). All are nonzero: one zero would make all three zero, impossible by Cramer's rule and \(w\ne0\). Two determinants have magnitude \(O(E_W)\), by subtracting \(w\) times the identity-embedding row. The third is \(O(W+E_W)\). Their product has magnitude at least one. Since there are only \(7^3\) label choices, the constants are absolute; in fact all the entries of \(V\) are bounded by six. This gives \(E_W\gg W^{-1/2}\) when \(E_W\le W\); for \(E_W>W\) the inequality holds as well. Combining with (2), absorbing \(4/W\) for large \(W\), yields
\[
                          |w|\ll 1+B^{2/11}.                         \tag{3}
\]

## How many shifts can occur

There are \(O(B^{1/6})\) possible \(w\), an improvement over counting each integer up to (3). Values \(|w|\ll B^{1/6}\) and all constant-label cases already satisfy the assertion. For the others, group positive and negative \(w\) separately by a dyadic interval \(W_0\le |w|<2W_0\) with \(W_0\ge B^{1/6}\), and fix the labels. Equation (2) applies once \(W_0\gg B^{1/6}\). In that interval each \((p_i,p_j)\) differs from \(w(v_i,v_j)\) by \(O(E)\), where \(E=W_0^{-1}+B/W_0^6\). Subtract two distinct such approximations. The same three-determinant argument, with their nonzero difference \(w-w'\) in the first coordinate, shows \(|w-w'|\gg E^{-2}\) if \(E\) is sufficiently small. Indeed two determinants are \(O(E)\) and the third is \(O(|w-w'|+E)\). For larger \(E\) the same spacing, with a sufficiently small implied constant, follows from integer spacing alone. Each group contains
\[
 O(1+W_0E^2)=O(1+1/W_0+B^2/W_0^{11})
\]
distinct \(w\). The finitely many label choices only change the constant. Sum over dyadic intervals through (3). The constant terms give \(O(\log(2B))\) and the other terms form geometric sums of size \(O(B^{1/6})\).

## Complete range through one billion

For \(0<|b|\le10^9\) there are no exceptional integer coefficient pairs, with \(q\) and \(k\) unrestricted. First we make the archimedean cutoff explicit. Suppose \(W=|w|\ge10^9\). Equations (1)–(2) give \(E_W\le5/W<1\), which excludes constant labels. For nonconstant labels, in the determinant argument above each of the two small determinants is at most \(144E_W\): the subtracted row has entries \((0,e_i,e_j)\) with absolute errors at most \(6E_W\), and each relevant cofactor has absolute value at most twelve. Since \(|\det V|\le6\cdot6^2\), the third determinant is at most \(432W+144E_W\le576W\). The nonzero integer product forces \(E_W\ge1/(3456\sqrt W)\). But \(5/W<1/(3456\sqrt W)\) throughout this range. Thus \(|w|<10^9\).

By changing \((w,x,b)\) to \((-w,-x,-b)\), we may take \(b>0\). The preceding local proof gives \(1218\mid b\). For each such multiplier and each of the 16 split primes in the checker, fix a seventh root \(z\ne1\) and retain the residues \(w\bmod p\) for which all six values \(D_7(w)+b(z^i-1)\) lie in \(D_7(\mathbb F_p)\). Intersect these sets using the Chinese remainder theorem. Once the product exceeds \(2\cdot10^9\), every class contains at most one integer in the full signed interval. No multiplier retains a \(w\) with \(3\le|w|\le10^9\). The computation verifies primality of the moduli, includes both signs of \(w\), and compares its CRT implementation with direct enumeration on a smaller interval. Run with Python 3.10 from the repository root:

~~~sh
python3 -u check_a066023_chebyshev_sieve.py
~~~

## A trace curve for each ordinary value

Fix \(q=D_7(w)\), and regard \(b\) as an indeterminate. Work first over \(\mathbb C(b)\). For \(1\le a\le6\) consider \(D_7(X)=q+b(\zeta^a-1)\). Each splitting field has dihedral group of order fourteen. Indeed \(X=z+z^{-1}\) and the right side is \(z^7+z^{-7}\); \(z\mapsto\zeta z,\ z\mapsto z^{-1}\) generate fourteen distinct automorphisms of this degree-fourteen rational function field extension and act faithfully on the seven roots. Its two finite branch points are \((\pm2-q)/(\zeta^a-1)\), with reflection inertia. The twelve branch points for the six fields are distinct because \(q\) is real and different from \(\pm2\) and the ratios of distinct \(\zeta^a-1\) are nonreal.

The six splitting fields are linearly disjoint in succession. The intersection of one with the compositum of its predecessors is Galois, and unramified at its two finite branch points because the predecessors are unramified there. The corresponding normal subgroup contains a reflection; the conjugates of a reflection generate this odd dihedral group. This makes the intersection the base field. The geometric Galois group of the compositum is consequently \(D_{14}^6\), where each \(D_{14}\) denotes the group of order fourteen.

Choose one root \(x_a\) per field. All \(7^6\) sums \(T=\sum_a x_a\) from these choices are distinct. If two sums agree, in each coordinate the difference of the two roots must be fixed by every automorphism acting on that coordinate alone. The reflection fixing the first root moves any different second root. The product over these choices of the factors \(Y-T\) is therefore geometrically irreducible, of degree \(7^6=117649\) in \(Y\), by transitivity of the product group. Its coefficients are polynomials in \(b\), since all roots are integral over \(\mathbb C[b]\). Its total degree is bounded uniformly in \(q\): each root is \(O_q(1+|b|^{1/7})\) at infinity and the coefficient of \(Y^{7^6-j}\) is \(O_q(1+|b|^{j/7})\). The total degree is in fact exactly \(7^6\).

Each solution of (1) gives an integer point \((b,\operatorname{Tr}_{K/\mathbb Q}x)\) on this plane curve by taking all six conjugates. Different multipliers give different points. By (2), (3), or directly the monic polynomial equation, the trace has absolute value \(O(1+B^{2/11})\). The uniform Bombieri–Pila theorem in a square of side \(O(B)\) bounds the number for a fixed \(w\) by \(O_\epsilon(B^{1/117649+\epsilon})\); the constant depends on the fixed degree and \(\epsilon\), not the coefficients. Summing over the \(O(B^{1/6})\) possible shifts proves the stated bound. [Bombieri–Pila, Theorem 5](https://people.maths.ox.ac.uk/pila/Ovals.pdf)

## Uniform exclusion for individual integer parameters

Fix \(0<\epsilon<1/7\). Let the positive integer \(t\) tend to infinity, allowing \(k=k(t)=o(\log t)\) and integer \(q,b\) with \(b\ne0\) and \(1+|q|+2|b|=t^{o(1)}\). Suppose \(n=-G_k(t)>1\) is integral. For every sufficiently large \(t\), any integer solution \(n<m<n^3\) represented by \(m=-H(t)\) with \(H\in\mathbb Z[T]\) and \(\deg H\le3k\) has some coefficient of absolute value exceeding \(t^{1/7-\epsilon}\). The output polynomial may change at every parameter. There is no divisibility restriction on \(b\).

More generally write \(H=J/h\) with \(J\in\mathbb Z[T],\ h\ge1\) and set \(A=\max(1,h,\|J\|_\infty)\). The same conclusion \(A>t^{1/7-\epsilon}\) holds if any of the following is true: \(7\nmid h\), \(1218\nmid b\), \(7\nmid k\), \(q\notin D_7(\mathbb Z)\), or \(|q|\le2\).

**Local argument for an integral output at 7.** In fact, replace \(D_k-q\) by any monic \(F\in\mathbb Z_7[T]\), set \(G=1+F/b\), and take \(b\in\mathbb Z_7\setminus\{0\}\). Here the input and output still have rational coefficients when applying the rational trace classification. Suppose \(G^7-1\mid H^7-1\) and \(H\in\mathbb Z_7[T]\). The monic polynomial \(L=(F+b)^7-b^7\) divides \(H^7-1\) over \(\mathbb Z_7\) by monic division. Modulo 7 this says \(\bar F^7\mid(\bar H-1)^7\), hence \(\bar F\mid\bar H-1\). At each root \(s\) of \(F\), integral in \(\overline{\mathbb Q}_7\), we obtain \(v_7(H(s)-1)\ge1\). But \(H(s)^7=1\), and for each primitive seventh root \(\xi\) one has \(v_7(\xi-1)=1/6\), by the Eisenstein polynomial \(\Phi_7(1+X)\). Thus \(H(s)=1\) at every such root. The original divisibility supplies the full multiplicity since the outer seventh power has simple roots. Consequently \(G-1\mid H-1\) and the trace theorem gives the four standard outputs, also when \(7\mid b\). [Trace theorem](../A066023-polynomial.md)

**Explicit specialization bound.** Put \(M=1+|q|+2|b|\), and set
\[
    C=2^{49k+3}|b|^7 M^{21}(3k+1)^7 A^7.
\]
If \(t>C\), integrality of \(n,m\) and \(n^7+1\mid m^7+1\) force the polynomial identity \(G_k^7-1\mid H^7-1\) for all \(q,b,k,h\) in their indicated domains. Under any of the sufficient conditions above, this gives \(H=1,G_k,G_k^2,G_k^3\), whose values give \(m=-1,n,-n^2,n^3\). This proves the asymptotic assertion, since \(A\le t^{1/7-\epsilon}\) gives \(C\le t^{1-7\epsilon+o(1)}\).

To prove the explicit assertion, divide \(P=b^7(J^7-h^7)\) by the monic integer polynomial \(L=(D_k+b-q)^7-b^7\), calling the remainder \(E\). Since \(P(t)/L(t)=h^7(m^7+1)/(n^7+1)\), integer divisibility gives \(L(t)\mid E(t)\). Write \(d=7k,\ N=3d\). Every root \(s=z+z^{-1}\) of \(L\) can be written with \(|z|\ge1\) and \(z^k+z^{-k}=q+b(\xi-1)\) for \(\xi^7=1\). Thus \(|s|\le R=2M^{1/k}\). The coefficient sum norm satisfies \(\|L\|_1\le(1+R)^d\le3^{7k}M^7<C/2\).

After scaling \(T\mapsto RT\), the monic divisor \(L(RT)/R^d\) has all roots \(\lambda_i\) of modulus at most one and norm at most \(2^d\). Its reversed polynomial is \(\prod_i(1-\lambda_i T)\). The first \(N-d+1\) coefficients of its reciprocal have total absolute value at most \(\sum_{j=0}^{N-d}\binom{d+j-1}{j}=\binom Nd\). Reversed polynomial division, padding the dividend with zeros through degree \(N\), therefore bounds the norm of the scaled quotient by \(2^N\|P(RT)\|_1\). Subtracting the product of quotient and divisor gives
\[
 \|E\|_1\le\|E(RT)\|_1\le(1+2^{d+N})R^N\|P\|_1\le C/2.
\]
Here \(R^N=2^{21k}M^{21}\) and \(\|P\|_1\le2|b|^7(3k+1)^7A^7\). If \(E\ne0\), its integer leading coefficient has absolute value at least one, so \(t>\|E\|_1+1\) implies \(E(t)\ne0\) (also immediate for a nonzero constant). But \(|E(t)|\le\|E\|_1t^{d-1}<t^d/2<L(t)\), contradicting the divisibility. Thus \(E=0\), as claimed.

## Rational pairs of bounded projective height

Write \(q=A/d,\ b=C/d\) with \(d>0\), \(\gcd(A,C,d)=1\), and \(C\ne0\). Among triples with \(\max(|A|,|C|,d)\le H\), the number for which **some** degree has a nonstandard output is
\[
                  O_\epsilon(H^{2/7+1/117649+\epsilon}).
\]
In particular the count permits all denominators as well as all degrees. The square alternative alone contributes \(O_\epsilon(H^{1/7+\epsilon})\).

By the rational-denominator restriction, \(d=t^7\) or \(d=7^6t^7\). The denominator of \(w\) divides \(t\) since its seventh power divides \(d\). At fixed \(d\), there are \(O(H^{1/7})\) possible \(w\): the real equation \(D_7(w)=A/d\) gives \(|w|\ll 1+(H/d)^{1/7}\), and \(tw\) is integral. There are \(O(H^{1/7})\) denominators.

In the square alternative \(Q=q+b(\zeta-1)\), \(\delta^2=Q^2-4\), and \(\lambda=d(\delta+Q)\) is a nonzero algebraic integer in \(K\) dividing \(4d^2\), since \(d(\delta-Q)\lambda=-4d^2\). Every conjugate of both factors has absolute value at most \(8H\); hence each conjugate of \(\lambda\) lies in absolute value between \(1/(8H)\) and \(8H\). There are \(O_\epsilon(H^\epsilon)\) integral ideal divisors of \((4d^2)\). Indeed each rational prime has at most six primes above it with ramification index at most six, so the usual divisor bound, applied to a fixed power of \(4d^2\), suffices. Generators of any one ideal in this box differ by a unit whose conjugate absolute values lie between \((8H)^{-2}\) and \((8H)^2\). The logarithms of the units form a fixed rank-two lattice, with finite kernel, so there are \(O((1+\log H)^2)\) possible generators per ideal. Each \(\lambda\) recovers \(2dQ=\lambda+4d^2/\lambda\), which uniquely determines \(A,C\). This proves the square-case bound after summing over \(d\).

In the other alternative set \(s=t\) if \(d=t^7\) and \(s=7t\) otherwise. Then \(s^7/d\) is respectively one or seven. Let \(y=sx\), \(v=sw\), \(c=s^7 b\). One has \(v,c\in\mathbb Z\), and
\[
 D_7(y,s^2)=D_7(v,s^2)+c(\zeta-1),\qquad
 D_7(Z,s^2)=s^7D_7(Z/s).
\]
This monic polynomial makes \(y\) integral. Here \(|c|\le7H\). All conjugates of \(y\) are \(O(H^{1/7})\): at a conjugate write \(y=s(z+z^{-1})\), \(|z|\ge1\), so \(|z|^7\le1+3H/d\) and \(s^7\le7d\). For each \(d,w\) the trace curve already constructed undergoes the invertible scaling \(b\mapsto c=s^7b,\ T\mapsto sT\). Its geometric irreducibility and degree \(117649\) are preserved. Apply the same uniform integral-point bound in a square of side \(O(H)\) to \((c,\operatorname{Tr} y)\). This gives \(O_\epsilon(H^{1/117649+\epsilon})\) possible \(b\) for each of the \(O(H^{2/7})\) pairs \(d,w\), as required. [Denominator restriction and the two alternatives](A066023-chebyshev-inputs.md#denominators-of-rational-coefficient-pairs) · [Bombieri–Pila, Theorem 5](https://people.maths.ox.ac.uk/pila/Ovals.pdf)

## Actual integer solutions on any fixed algebraic curve

Fix rational \(q,b\), with \(b\ne0\), and an integer \(k\ge1\). Let \(P(t,m)\) be a fixed nonzero rational polynomial. Count the integer pairs with \(1\le t\le X\), \(n=-G_k(t)\in\mathbb Z\), \(n<m<n^3\), \(n^7+1\mid m^7+1\) and \(P(t,m)=0\). The following estimates place no bound on the coefficients in a representation of \(m\).

* Whenever the polynomial-input classification gives only four outputs for \(G_k\), the count is \(O_{P,k,q,b}(X^{1/2})\).
* If \(q\) is 7-integral and \(7\nmid k\), the count is \(O_{P,k,q,b}(X^{1/3})\).
* If, in addition, \(q=\pm2\) or \(v_7(q^2-4)\) is even, the count is \(O_{P,k,q,b}(X^{1/6})\). In particular this applies to every integer \(q\not\equiv\pm2\pmod7\). If \(\deg_m P\le5\) in this case, the count is \(O_{P,k,q,b}(1+\log X)\).

To see this, adjoin the integral quotient \((m^7+1)/(n^7+1)\) to the curve. On every component with infinitely many of the counted points its smooth completion has genus zero, and the union of poles of \(t,m\) and the quotient consists of one or two points, by Siegel's theorem. These are the fixed-curve reductions already proved for the original input; here the affine coordinates include \(t\), and \(n\) is its fixed polynomial. Vertical components contribute only finitely many points by the strict interval. The two-pole components contribute \(O(1+\log X)\) even with a bound on \(t\) alone. Indeed infinite integral points require two conjugate real quadratic poles (otherwise the relevant unit group is finite); a nonconstant rational \(t\) then has equal positive pole orders there. On each of finitely many unit sequences its absolute value grows geometrically in either unbounded direction. [Siegel reduction and unit count](A066023-fixed-curve-count.md)

With one pole, write \(t=S(z),\ -m=H(z)\) for rational polynomials and put \(e=\deg S\ge1\). Integrality of the quotient as a function gives the polynomial divisibility with input \(G_k(S(z))\), and an infinite sequence in the interval gives \(\deg H\le3ke\). The rational parameters \(z\) lie in a fixed bounded-denominator lattice by the rational root theorem for \(S(z)-t\), so there are \(O(1+X^{1/e})\) of them. For \(e=1\) the assumed classification is invariant under this affine reparametrization and excludes the component.

For the sharper bounds, at the place 7 take any root \(s\) of \(D_k(s)=q\), written as \(s=z_0+z_0^{-1},\ z_0^k=U,\ U+U^{-1}=q\). The two values of \(U\) are integral units. Over \(\mathbb Q_7(U)\) all \(k\)-th roots of \(U\) are in an unramified extension, since their residue roots are simple. Consequently \(\mathbb Q_7(s)\) has ramification index at most two. If the discriminant \(q^2-4\) vanishes or has even valuation, the quadratic step itself is unramified or trivial: divide the discriminant by an even power of seven and lift the square root of the resulting unit in the unramified quadratic extension. In that case \(\mathbb Q_7(s)\) is unramified. No restriction on the denominator of \(b\) enters at the value 1.

On a nonstandard one-pole component some root \(z_1\) of \(D_k(S(z_1))=q\) must have \(H(z_1)\) a primitive seventh root, by the trace theorem. With \(s=S(z_1)\), the local field \(\mathbb Q_7(z_1)\) contains \(\mathbb Q_7(\zeta_7)\) of ramification index six, and its degree over \(\mathbb Q_7(s)\) is at most \(e\). Thus \(e\ge3\), or \(e\ge6\) in the unramified case. This gives the stated counts. Finally \(e\le\deg_m P\) on a nonvertical one-pole component because adjoining the quotient does not change its function field \(\mathbb Q(t,m)\). Thus in the last case no one-pole component remains for \(\deg_m P\le5\).

One may take \(P(t,m)=R(-G_k(t),m)\) for **any** fixed nonzero equation \(R(n,m)=0\), since nonconstant substitution is injective. For example on the integer sequence \(n=D_k(t)-1\) with \(7\nmid k\), the number of intermediate solutions on \(R\) with \(n\le N,\ t\ge1\) is \(O_{R,k}(N^{1/(6k)})\), or \(O_{R,k}(1+\log N)\) if \(\deg_m R\le5\). Here \(q=0, b=-1\), and \(t=O_k(1+N^{1/k})\). This statement counts actual divisibility solutions, including outputs with no rational polynomial expression in \(t\).
