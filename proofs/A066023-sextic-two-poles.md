# Finiteness on every fixed equation of ordinate degree at most seven

Let \(1<n<m<n^3\), \(n^7+1\mid m^7+1\). Every fixed nonzero rational equation \(R(n,m)=0\) of degree at most seven in \(m\) contains only finitely many such integer pairs. There is no restriction on the degree in \(n\). Through degree nine only an irreducible factor of ordinate degree eight can still contain infinitely many pairs.

In degree eight the ordinary fiber over one has since been excluded. Every surviving octic requires \((n+1)/\gcd(n+1,m+1)\asymp_R n^{3/4}\). [Octic reduction at three](A066023-octic-ordinary.md)

It suffices to exclude the last two sextic cases. On the normalization of an infinite component the signed coordinates \(x=-n,y=-m\) and the seventh-power quotient are regular outside one pole or two conjugate real poles. The one-pole classification excludes input map degree at most nine. Two conjugate poles force even input degree, equal to the ordinate degree of the irreducible plane equation. Degrees two and four were excluded previously. For degree six the two poles of \(x\) have order three. Earlier arguments leave just pole orders \(b=7,8\) for \(y\) on a rational projective line. Above \(x=1\) the six ordinates are the primitive seventh roots, each with multiplicity one. Above \(x=\zeta\), write \(c_j\) for the multiplicity of \(y=\zeta^j\). Then \(c_3=c_4=c_5=c_6=1\): the trace of \(y\) has degree at most two, agrees with \(\sum c_j X^j\) at primitive inputs and equals \(-1\) at 1. These properties suffice for the local contradiction. [Reduction and cubic-growth sextics](A066023-five-sheet-curves.md#what-can-persist-in-degrees-six-through-nine) · [Quadratic barrier](A066023-quadratic-jet.md)

## Six disks with seven prescribed values

Work over \(K=\mathbb Q_7(\zeta)\), normalized by \(w(\pi)=1,\ \pi=\zeta-1\), with residue field \(\mathbb F_7\). Valuations on \(\mathbb Q_7^\times\) belong to \(6\mathbb Z\). Choose a rational parameter \(t\) avoiding both poles and the six points over 1 at infinity. The poles are roots of a monic quadratic \(q\in\mathbb Q_7[t]\); no good reduction assumption on \(q\) is made. Write
\[
 x=P/q^3,\qquad y=N/q^b,\qquad P-q^3=A\prod_{s=1}^6(t-\alpha_s).
\]
Here \(\deg P\le6,\ \deg N\le2b,\ A\in\mathbb Q_7^\times\). The point \(\alpha_s\) over \((1,\zeta^s)\) is \(K\)-rational by uniqueness. Galois acts by multiplication on \(s\). The point \(\beta\) over \((\zeta,\zeta^4)\) is likewise unique and finite, since \(x(\infty)\) is rational over \(\mathbb Q_7\). We have
\[
         1=w(A)+\sum_s w(\beta-\alpha_s)-3w(q(\beta)).                 \tag{1}
\]

Let \(c\) be the mean of the centers \(\alpha_s\), and \(\delta\) their minimum pairwise valuation. In the outer disk \(t=c+\ell Z,\ w(\ell)=\delta\), choose \(\ell\) to be a rational unit times \(\pi^\delta\). The residues can be normalized to \(z_s=s^\delta\): \(\sigma_s(\pi)/\pi\) reduces to \(s\), and the scaled centers cannot all coincide by definition of \(\delta\). The number \(r\) of residues is 2, 3 or 6. If the six distances from \(\beta\) have equal valuation, (1) is impossible modulo three. Hence \(\beta\) lies in a center residue. At every successive integer depth, nonempty classes of centers have equal size by transitivity, and the size of each deeper class divides its predecessor. The number \(m_0\) attaining the maximum depth divides six and the sum of the six valuations: subtract their minimum, then sum the class sizes around \(\beta\) at each successive depth. By (1), \(3\nmid m_0\). For \(r=2,6\) the outer groups have size three or one, so \(m_0=1\). For \(r=3\) the depth \(\delta\) is even. The minimum coefficient valuation of \(q(c+\ell Z)\) is even by its three terms with valuations in \(6\mathbb Z,\delta+6\mathbb Z,2\delta\), omitting zero coefficients. After normalization its reduction cannot vanish at any center residue: otherwise there is a pole in that residue over the algebraic closure and by conjugacy one in each of the three, although \(\deg q=2\). Thus \(w(q(\beta))\) is even and \(m_0=2\) contradicts (1) modulo two.

Put \(k=\max_s w(\beta-\alpha_s)\). The six closed disks of depth \(k\) around the centers are disjoint by unique closeness and conjugation. None contains a pole by transitivity. On each of them \((x-1)/\pi\) has integral expansion reducing to a nonzero multiple of \((t-\alpha_s)/\pi^k\). In the numerator all other linear factors reduce to units after scaling, as does the denominator. The size of the linear coefficient follows from (1) at \(\beta\) and conjugation. Hensel's lemma supplies points \(t_{a,s}\) with \(x=\zeta^a\) for every \(a\in\mathbb F_7\), occupying seven distinct residues in each disk. Regularity of the quotient forces \(y\) to be a seventh root there. The normalized reduction of \(y-1\) has degree at most \(\lfloor2b/6\rfloor=2\) by counting numerator zeros on the six conjugate disks. Its Gauss valuation is one: the seven values have valuation at least one, equality holds at the center, and a nonzero reduction of degree at most two cannot vanish on all seven residues. We use that the degree of a Gauss-normalized polynomial's reduction counts its zeros in the closed disk, by reducing the linear factors. [Disk root counting](https://swc-math.github.io/aws/2010/2010BenedettoNotes-09Mar.pdf#page=17)

Since \((\zeta^a-1)/\pi\equiv a\bmod\pi\), the output exponent \(b_s(a)\) is quadratic or lower in \(a\). Galois gives \(b_s(a)=s b_1(a/s)\), so \(b_s(1)=s+v+u/s\). For \(u\ne0\) the involution \(s\mapsto u/s\) allows at most two outputs having a single preimage, contrary to the four singleton labels. Hence \(u=0\); the missing label \(v\) lies in \(\{0,1,2\}\). At all seven points in each disk we have the exact equalities
\[
 y=\zeta^s x^v,\qquad C=\kappa_s B,\qquad
 B=P^v q^{b-3v},\quad C=(N-B)/\pi,\quad \kappa_s=(\zeta^s-1)/\pi.     \tag{2}
\]
The polynomials \(B,C\) are nonzero of degree at most \(2b\le16\); their zero multisets are Galois invariant, since their numerators before scalar normalization are rational.

## Seven-point factors

Consider a disk containing \(g\) centers in distinct residues \(z_s\), where \(g=6\) or 3. For \(g=3\) use the smallest disk around a three-center group, which splits into three singletons by transitivity of its stabilizer. In either case no pole reduces to a center residue. Normalize \(q,P\) separately to Gauss norm one when referring to \(\bar q,\bar P\). The normalized reduction of \(P-q^3\) has its \(g\) simple zeros exactly at the \(z_s\). Its Gauss norm is at least that of \(q^3\): at a point \(t_{1,s}\) the matching linear factor has valuation at least one above its disk minimum, while \(q\) takes precisely its disk minimum there. Consequently \(\bar P\) is a nonzero scalar multiple of the normalized reduction of \(P-q^3\), possibly plus a multiple of \(\bar q^3\). There is no complete cancellation since \(\bar q\) is nonzero at the centers. Thus \(\bar P\) and \(\bar q\) are coprime and \(\bar P\) is a unit or has a simple zero at every \(z_s\).

Let \(M_s\) be the monic polynomial in the disk coordinate \(Z\) for the seven \(t_{a,s}\). In \(S[Z]\), with \(S=\mathcal O_K/(7)=\mathbb F_7[\pi]/(\pi^6)\), we have
\[
                              M_s=Z^7-z_s .                            \tag{3}
\]
Scale \(P,q^3\) by the same scalar so both are integral with maximal norm one. By the norm comparison, their difference has a simple zero at \(z_s\) in reduction. Thus in \(P^7-(q^3)^7=M_s D_s\) the reduction has multiplicity exactly seven there, and \(D_s\) is a unit modulo \(M_s\) over the valuation ring. Differentiation gives \(7\mid M_s'\) coefficientwise as its degree is below seven. All intermediate coefficients disappear in \(S\); the seventh power of any root in \(S\) is its prime-field residue \(z_s\). [Polynomial seven-point factor](A066023-degree-six-rigidity.md#円板での七点因子)

Normalize \(B\) to Gauss norm one and apply the same scalar to \(C\). Then \(C\) is integral: otherwise its normalized nonzero reduction has a zero of order at least seven at each of \(g\ge3\) residues by (2), exceeding degree 16. Equations (2) and (3) now give
\[
                    C(Z)=\kappa_s B(Z)\pmod{Z^7-z_s}\quad\text{in }S[Z].  \tag{4}
\]
We may use the separate Gauss normalizations of \(P,q\) in \(B=P^v q^{b-3v}\), choosing precisely the corresponding scalar for \(C\).

## Three or six outer residues

For three outer groups of two, work modulo \(\pi\). No pole is in a center residue. The Gauss norm of \(P-q^3\) strictly exceeds that of \(q^3\): at \(t_{1,s}\) two center factors improve by at least one from their disk minima. Thus normalized \(\bar P\) has multiplicity two at each group residue. After normalizing \(B\), \(C\) is integral as before, since otherwise its reduction would have degree at least 21. For two centers sharing residue \(z\), the two seven-point factors in (2) both reduce to \((Z-z)^7\). Subtracting the congruences gives \((Z-z)^7\mid\bar B\), but its order there is \(2v\le4\).

For six distinct outer residues \(z_s=s^{\pm1}\), group powers of \(Z\) in (4) by exponent modulo seven, writing \(C=\sum_{i=0}^6 Z^i C_i(Z^7)\) and likewise for \(B\). All \(C_i,B_i\) have degree at most two and some \(B_i\) has a unit coefficient. This gives polynomials \(D,E\in S[U]\) of degree at most two with \(E\) nonzero modulo \(\pi\) and \(D(s)=\kappa_s E(s)\) for \(1\le s\le6\). For \(z_s=1/s\), reverse both polynomials by multiplying after substitution by \(s^2\).

Interpolate \(\kappa_s\) by \(\sum_{j=0}^5 L_j U^j\) at \(U=s\). For \(1\le j\le5\), \(L_j\) starts with \(\pi^{j-1}/j!\), by the expansion \(\kappa_s=\sum_{i=1}^6\binom{s}{i}\pi^{i-1}\). In \(S[U]/(U^6-1)\) the coefficients of powers 3,4,5 of its product with \(E\) vanish. The three rows on the coefficients of \(E\) are \(L_{i-j}\), \(i=3,4,5,\ j=0,1,2\). Lift the \(L_j\) to the valuation ring. Every determinant term has valuation at least six, and the coefficient at valuation six is \(\det(1/(i-j)!)\ne0\bmod7\): multiply each row by \(i!\) to obtain the Vandermonde determinant in \(3,4,5\) in the falling-factorial basis. All two-row minors have valuation at least two by the entry weights. Multiplication by the adjugate forces every lifted coefficient of \(E\) to have valuation at least \(6+2-6=2\), contradicting primitivity.

## Two outer groups of three

Use the smallest disk around one three-center group. Its depth is at least \(\delta+1\) and its conjugate is disjoint. For a Gauss-normalized polynomial \(V=\sum V_i Z^i\) on it with Galois-invariant zero multiset of total size at most \(2h\), we have
\[
                          w(V_i)\ge\max(0,i-h).                         \tag{5}
\]
Enlarge both disks by a radius factor \(|\pi|^{-\epsilon}\) with rational \(0<\epsilon<1\). They remain disjoint and conjugate, hence contain at most \(h\) zeros each. The minimum \(w(V_i)-i\epsilon\) is attained in degree at most \(h\), so is at least \(-h\epsilon\). Take \(\epsilon\uparrow1\). This also works for an integral polynomial of norm less than one by first normalizing. Apply it with \(h=b,3,1\) to \(C\) (and \(B\)), \(P\), and \(q\) respectively. Thus \(B,C\) have degree at most 13 in \(S[Z]\), and each \(B_i,C_i\) in the residue-class decomposition of (4) is affine in \(U=Z^7\).

First work modulo \(\pi\). At each of the three singleton residues, \(\bar C-s\bar B\) vanishes to order at least seven and \(\bar B\) has order at most \(v\le2\). The derivative \(\bar B\bar C'-\bar C\bar B'\) has three zeros of order at least seven in characteristic seven and degree at most \(2b-1<21\), so vanishes. Thus \(\bar C/\bar B\in\mathbb F_7(Z^7)\). After cancellation it takes the three distinct values \(s\) at the three residues. Its degree is exactly seven since \(\deg\bar C,\deg\bar B\le b\le8\). In particular \(\bar B\) is a factor of degree at most one times either a constant or the seventh power of a linear factor.

If \(\bar q\) is constant, \(\bar P\) has degree three by the simple center roots of \(P-q^3\). For \(v>0\), \(\bar B\) then has degree \(3v\) between three and six, impossible. If \(\bar q\) is linear, its zero has multiplicity exactly \(b-3v\) in \(\bar B\), since \(\bar P,\bar q\) are coprime. For \(v=1\) this is four or five, and for \(v=2,b=8\) it is two, all impossible. For \(v=2,b=7\), each zero contributed by \(\bar P^2\) has multiplicity at most six and differs from the simple zero of \(\bar q\). Hence \(\bar P\) must be constant. We are left with \(v=0\), or \(b=7,v=2,\deg\bar P=0,\deg\bar q=1\).

For \(v=0\), write \(B=q^7J\) with \(J=1\) or \(q\). In \(S[Z]\), \(q^7=h(Z^7)\) with \(h\) of degree at most one **over the prime field**: seventh powers kill nilpotents and \(q_2\) has positive valuation. The three values \(h(z_s)\) are nonzero. Choose a unit coefficient \(J_i\); (4) gives \(\kappa_s h(z_s)=C_i(z_s)/J_i\), affine in \(z_s\) over \(S\). Its first three digits in \(\pi\) would put all three vectors \((\binom{s}{j}h(z_s))_s,\ j=1,2,3\), in the two-dimensional evaluation space of affine polynomials. But they are independent: divide each row by \(s h(z_s)\) and use the degrees \(0,1,2\) with nonzero leading coefficients on three distinct \(s\).

In the remaining case \(B=P^2q\) has \(B_1(0)=[Z]B\) a unit whereas \(w([Z^8]B)\ge2\). By (5), \(P_i\) for \(i>0\) has valuation at least \(\max(1,i-3)\), \(\deg P\le6\), and \(w(q_2)\ge1\). In a term \(P_iP_jq_k\) with \(i+j+k=8\), both \(i,j\) are positive if \(k\le1\); if \(k=2\) at least one is positive. Hence \(B_1(U)\) is constant and invertible modulo \(\pi^2\). Equation (4) makes \(\kappa_s=C_1(z_s)/B_1(0)\bmod\pi^2\) affine on the three \(z_s\). Its first digit makes \(s\) a nonconstant affine function of \(z_s\), whereas its next digit would make \(\binom{s}{2}\) affine too. A quadratic with nonzero leading coefficient cannot agree with an affine polynomial at three distinct points. This excludes the final configuration.

## Consequences for varying equations and for small polynomial values

In the uniform count for bounded input degree and coefficient sum \(H\ge2\), the bound \(H^{O(1)}\) with **no input cutoff** holds through ordinate degree seven and also for degree-nine equations without a degree-eight factor. The two-pole exception in the earlier family argument requires a rational curve with real conjugate poles. On a sextic the function identities just excluded are the only remaining orders \(b=7,8\); the cubic-growth obstruction excludes \(b=9\). At smaller ratios the quadratic differential excludes \(1<b/3<2\), identifies the graph at ratio two, and the constant quotient excludes ratio one. For \(b<3\), monicity and the pole orders give \(|y|\le H^{O(1)}|x|^{b/3}\), bounding every interior input polynomially. The higher-genus and other pole cases already have the cutoff-free count, even when individual heights are ineffective. For any fixed nonconstant integer \(A(X,Y)\) of ordinate degree at most seven, the seventh-root grid argument also gives \(|A(-n,-m)|+\|A\|_1\ge(n^7+1)^{1/r}\) eventually, with \(r\le49\) the number of distinct grid values. [Uniform curve count](A066023-five-sheet-curves.md#allowing-moving-equations-of-higher-degree) · [Grid specialization](A066023-five-sheet-curves.md#a-lower-bound-for-the-value-of-any-fixed-polynomial-of-ordinate-degree-at-most-five)

The disk argument is a paper proof. The finite linear algebra can be reproduced with Python 3.10+ from the repository root using the command below. It checks the six-residue obstruction by solving the entire coefficient system over the residue field and separately checks the three-residue digit conditions. Verification script

    python3 check_a066023_sextic_two_poles.py

Lean 4.33.1 also checks the six-residue denominator obstruction and the determinant used in the three-residue argument. Run the following from the repository root. Formal statements

    python3 -u verify_a066023_cube_shifted_crt.py A066023SexticInterpolation
