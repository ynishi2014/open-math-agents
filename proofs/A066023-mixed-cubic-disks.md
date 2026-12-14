# Excluding degrees nineteen and twenty for cubic successors

Take a nonzero rational multiplier \(a\), a rational center \(\beta\), and a monic sextic \(S\in\mathbb Q[t]\). Consider rational polynomials
\[
 x=1-a(t-\beta)^r S(t)^3,\qquad y=H(t),\qquad d=18+r,\quad r\in\{1,2\},
 \qquad x^7-1\mid H^7-1,\quad \deg H\le 3d ,
\]

**Theorem.** The only outputs are \(1,x,x^2,x^3\). Thus on any fixed nonzero polynomial equation \(P(n,m)=0\) over the rationals with \(\deg_m P\le20\), there are only finitely many integer pairs with \(n+1=b^3\), \(n<m<n^3\), and \(n^7+1\mid m^7+1\). The fixed-curve reduction already excludes component degrees through eighteen and gives precisely the two displayed polynomial shapes in the next two degrees.

The same finiteness holds with \(n+1=b^j\) for **all exponents \(j\ge3\) together**. On a fixed equation the exponent is bounded. The earlier degree lower bounds for an infinite component are \(6j+1\) for \(j=4,5\) and at least \(4j\) for every \(j\ge6\). Each exceeds twenty. [Bound for the exponents](A066023-fixed-curve-powers.md) · [Bounds for exponents four and five](A066023-sextic-successor-boundary.md#consequences-for-the-conjecture)

For an output outside \(1,x,x^2,x^3\), the six roots \(\alpha_i\) of \(S\) belong to \(K=\mathbb Q_3(\zeta_7)\), have distinct primitive seventh roots as ordinates, and form a single orbit under Frobenius. Indeed a primitive ordinate above 1 forces all six conjugates, exhausting the sextic. The rational center \(\beta\) has ordinate 1. At each primitive center the prescribed contact with its ordinate has order at least three. The equality case in the degree bound already gives \(H=x^3\), so write \(e=\deg H\le 3d-1\le59\). [Ordinary fiber and equality case](../A066023-polynomial.md) · [Application to cubic successors on a fixed curve](A066023-sextic-successor-boundary.md#prime-powers-and-the-first-degrees-above-the-boundary)

Use \(v(3)=1\). Write \(h=v(\alpha_i-\beta)\in\mathbb Z\), and normalize by \(t=\beta+3^h T\), making the six new centers units. Write \(S_0\) for the normalized monic sextic, \(a'=a3^{dh}\), and \(\nu=-v(a')\). In the following, \(\alpha_i\) denotes a **normalized** center. The earlier reduction proves \(\nu>0\). Set
\[
 L=\sum_{j\ne i}v(\alpha_i-\alpha_j),\quad
 \delta=\max_{i\ne j}v(\alpha_i-\alpha_j),\quad
 J=a^6 S(\beta)^d,\quad D=\operatorname{disc}(S)/S(\beta)^5.
\]
Transitivity makes \(L\) independent of \(i\). We have \(-v(J)=6\nu\) and \(v(D)=6L\). [Earlier 3-adic normalization](A066023-mixed-cubic-reduction.md)

**Necessary conditions.** The equation
\[
          3\sum_{j=1}^6\min\{\tau,v(\alpha_i-\alpha_j)\}=\nu
          \qquad(v(0)=+\infty)                                      \tag{1}
\]
has a unique positive solution. Its denominator in lowest terms is three, \(\tau>1\), and exactly three or six centers have distance valuation at least \(\tau\) from \(\alpha_i\). Consequently
\[
       v(J)\in18\mathbb Z_{<0},\qquad
       0<-v(J)<18(\delta+L)\le 6v(D).
\]
In particular every center shares its residue modulo 9 with at least two others. For \(S=\Phi_7(T)\) and \(\beta=0\) the six residues modulo 3 are distinct. For \(S=3^6\Phi_7((T-1)/3)\), \(\beta=0\), every center is 1 modulo 3, but they are all distinct modulo 9. In **both** examples the only polynomial outputs are \(1,x,x^2,x^3\) for every nonzero rational multiplier \(a\) and both values of \(r\).

## Counting points in a disk

We work in an algebraic closure with its 3-adic valuation. On a closed disk use a coordinate which makes it the unit disk. The valuation of a polynomial on that disk is the minimum of its coefficient valuations. After scaling it to valuation zero, the degree of its reduction counts its zeros on the disk, including multiplicities. The order of a residue root counts the zeros reducing to that root. These facts follow by factoring into linear factors and reducing each factor after scaling it to valuation zero. Thus a rational polynomial of degree \(E\) has at most \(Eb/6\) zeros on each of a disjoint conjugate family of \(6/b\) disks. For a fixed \(\xi\in\mu_7\) all roots of \(x-\xi\) are counted with multiplicity; the ordinate equals a seventh root with at least the same contact order.

The disks \(v(T-\alpha_i)\ge\tau\) in (1) are equal or disjoint. Each contains \(b\in\{1,2,3,6\}\) centers, and contains \(3b\) points of every marked input \(\xi\in\mu_7\). In its unit coordinate, the norm of \(1-x\) is 1 by the product formula (1), and its reduction has degree \(3b\). The remaining \(r\) points for each input are in the disk at the ordinary center (use \(v(T)\ge\nu/r\)). The trace \(P(x)=\operatorname{Tr}_{T/x}H\) has degree at most 2 and \(P(1)=r-3\). At every primitive \(\xi\), the four ordinates \(\xi^3,\xi^4,\xi^5,\xi^6\) therefore each occur exactly \((d-P(1))/7=3\) times. This follows by subtracting \(P(X)\) from the degree-six polynomial of ordinate multiplicities and evaluating at \(\xi\); the result is a constant multiple of \(\Phi_7(X)\). [Trace identity](../A066023-polynomial.md)

## A disk containing a single center

If \(b=1\), then \(\tau>\delta\). On the larger disk \(T=\alpha_i+3^\delta Z\) put \(M=\nu-3(\delta+L)>0\), \(h_1=3^M\), \(X=h_1 x=h_1-P\). The polynomial \(P\) is integral there with norm 1. Let \(g\) denote the number of primitive centers on this larger disk. It is at least two, these centers have distinct residues, and the \(6/g\) conjugate disks are disjoint (one disk when \(\delta=0\)). At each of their centers \(Z=z_s\), \(P=(Z-z_s)^3 Q(Z)\) with \(Q\) integral and \(Q(z_s)\) a unit. In a small disk use \(Z=z_s+\gamma V\), \(\gamma^3=h_1\). Then \(x=1-V^3Q(z_s+\gamma V)\). Its seven marked inputs reduce to seven distinct directions, each occupied with multiplicity three.

First \(H\) is integral on each small disk. Otherwise both \(H\) and all \(H-\eta\), \(\eta\in\mu_7\), have the same nonzero reduction after normalization. Its degree is at most \(\lfloor e/6\rfloor\le9\). It has order at least three at the center and at least one in each of the other six directions. Thus all three points in each of these six directions have different ordinates, for a repeated ordinate would require order at least two. In particular the points are simple. Each is fixed by the Galois group over \(K\), since the small disk and the ordinate distinguish it among the roots of its given input. Their distances to the center imply \(M/3\in\mathbb Z\); take \(\gamma=3^{M/3}\). The three integral \(K\)-points in each direction coincide modulo 3, so \(x'\) in coordinate \(V\) vanishes modulo 9 at each, by dividing out their three monic linear factors. But modulo 3, \((1-x)'/3\) is of the form \(V^2(\bar Q(z_s)+cV)\), with \(c=\overline{(\gamma/3)Q'(z_s)}\). It can vanish in at most one of the six nonzero directions. This proves integrality.

On the small disk the three ordinates in any direction are now equal, since the seven possible ordinates have distinct reductions. Interpolate the seven residues as a polynomial \(B\) of degree at most six in \(\bar x\). Then \(B(\bar x)=\bar H\): the difference has degree at most 18 and vanishes to order three at seven distinct points. Here contact for \(\bar H\) follows by reducing the three monic factors for the common ordinate. Thus \(\deg B\le3\). If \(B^{[27]}\) denotes raising its coefficients to the 27th power, \(B(U)B^{[27]}(1/U)=1\) on \(\mu_7\), since \(27\equiv-1\pmod7\). Multiplying by \(U^3\) shows this Laurent identity holds everywhere. Hence \(B\) is a monomial and the exact ordinate profile is \(\eta_s x^v\), where \(\eta_s=H(\alpha_s)\) and the common exponent \(0\le v\le3\) follows by Frobenius conjugacy. At a primitive input the six small disks supply all labels except \(\xi^v\), each three times. Only \(r<3\) other points exist, so the trace condition forces \(v\le2\).

On the larger disk put \(A=h_1^v H\). This polynomial is integral. If it had norm exceeding 1, all \(A-\eta_s X^v\) would share its normalized reduction. In direction \(z_s\) this reduction has order at least 21 by the small-disk profile with contact. But its degree is at most \(eg/6<10g\), whereas these directions need \(21g\). For each \(s\), the monic polynomial \(F_s\) cutting out the 21 marked points in that small disk divides \(A_s=A-\eta_s X^v\), with integral quotient by monic division. It also divides \(F=(h_1-P)^7-h_1^7\); in \(\mathcal O_K[[Z-z_s]]\) the complementary factor is a unit, since \(\bar F\) has order precisely 21 there. In particular \(A_s\) is a power-series multiple of \(F\).

At \(u=Z-z_s\), reduction modulo \(3^i\) for \(1\le i\le4\) gives order at least \(m_i=3(8-\lceil i/M\rceil)\) for \(F\), and hence for \(A_s\), by expanding in \(h_1^{7-j}P^j\), \(1\le j\le7\). Form \(W=XA'-vX'A=XA_s'-vX'A_s\). Modulo 81 it has order at least 14 in every direction \(z_s\). Indeed the terms with \(P,P'\) have order at least \(m_4+2\), and the term \(h_1 A_s'\), when \(M<4\), has order at least \(m_{4-M}-1\). The polynomial is a constant multiple in this coordinate of the rational polynomial \(x H'-vx'H\) of degree at most \(e+d-1\le78\). If its coefficient valuation were \(j<4\), its reduction after division by \(3^j\) would have degree at most \(78g/6=13g\), but would have zeros of total multiplicity at least \(14g\). Thus \(81\mid W\) on the disk.

Expand \(A/X^v\) around a point of a finite unramified extension where \(\bar X\ne0\). Its derivative is \(W/X^{v+1}\), divisible by 81. Consequently the first 80 nonconstant power-series coefficients reduce to zero (each index has valuation at most three). The reduced rational function has degree at most 59, so it is constant, by subtracting its value and counting the order of the numerator. Yet at \(\bar z_s\) its value is \(\bar\eta_s\), since \(\bar A_s\) has order at least 21 and \(\bar X^v\) has order \(3v<21\). The \(g\ge2\) values differ. This excludes every singleton disk.

## An integral contact depth

Suppose \(\tau\in\mathbb Z\), \(b\ge2\). A given disk is invariant over the unramified subfield of degree \(6/b\). Choose its center \(c\) in that subfield by taking the first \(\tau\) Teichmüller digits of a primitive center (through the coefficient of \(3^{\tau-1}\)). In \(Z=(T-c)/3^\tau\) write
\[
  1-x=u(1+3^\tau Z/c)^r B(Z)^3,
\]
with unit \(u\) in the subfield and an integral polynomial \(B\) whose reduction has degree \(b\). Indeed one divides the substituted sextic by its coefficient content, a power of 3, and absorbs the constant multiplier into \(u\). The \(b\) centers occupy \(h_1'\) different residue directions with common multiplicity \(m=b/h_1'\). Thus \(\bar B\) is a unit times \(R^m\) for squarefree \(R\) of degree \(h_1'\).

When \(3\nmid m\), the derivative of \(\bar B\) is nonzero. Across the six primitive inputs there are at least \(6b-(h_1'-1)\) distinct directions: after removing the cube Frobenius, ramification defects off the zeros of \(R\) are bounded by \(\deg R'\le h_1'-1\). Each such direction contains at least three marked points. If the common normalized reduction of a nonintegral \(H\) had only a simple zero there, all the points at the given input in that direction would have distinct ordinates. They would be simple and rational over the maximal unramified extension, since inertia fixes both the direction and the ordinates. Their pairwise differences have valuation at least one, forcing \(9\mid x'\) there. But \(\overline{x'/3}\) off the zeros of \(\bar B\) has the zeros of \(\bar B'+k\bar B\) with a constant \(k\), by the displayed formula. This nonzero polynomial has at most \(b\) zeros (for nonzero \(k\) compare leading degrees). At each of the \(h_1'\) center directions contact contributes at least three. The resulting lower bound for the reduction degree is
\[
 3h_1'+2(6b-h_1'+1)-b=11b+h_1'+2>eb/6.
\]
So \(H\) is integral. Distinct center ordinates then force \(m=1\).

Put \(q=3^{6/b}\). In the residue field \(\bar x=g^3\), with \(g=1-u_0s\), \(u_0\in\mathbb F_q^\times\), and \(s\) monic irreducible of degree \(b\), since the stabilizer cycles all center residues. The quotient of \(H^7-1\) by \(x^7-1\) is integral by multiplicativity of the coefficient norm, so \((g^7-1)^3\mid\bar H^7-1\). The derivative \(\bar H'\) is divisible by \((g^7-1)^2\) (differentiate and use coprimality with \(\bar H\)). Its degree is less than \(14b\); hence \(\bar H=H_1^3\), \(\deg H_1\le\lfloor59b/18\rfloor\). Necessarily \(g^7-1\mid H_1^7-1\), and \(H_1\bmod s\) is a primitive seventh root.

The exact enumeration below has no solution. Under affine changes of variable over \(\mathbb F_q\), rescale \(s\) to be monic and let \(u_0\) range over all units. In the residue field at \(s\) there are six primitive options. At each primary factor of \(\Phi_7(g)\) the seven options are the powers of \(g\) with exponents zero through six; their residues are distinct, and a simple seventh root lifts uniquely through the primary powers. Combine the residues by the Chinese remainder theorem. Once the modulus degree exceeds the cutoff, each remainder of permissible degree is uniquely determined.

| Centers \(b\) | Residue field size | Monic irreducibles | Affine representatives times units | Required degree cutoff | Solutions |
|---:|---:|---:|---:|---:|---:|
| 2 | 27 | 351 | 26 | 6 | 0 |
| 3 | 9 | 240 | 32 | 9 | 0 |
| 6 | 3 | 116 | 44 | 19 | 0 |

The shared verifier checks through degrees 6, 10 and 20 respectively, also covering the degree-seven base polynomial.

It remains in the integral-depth case to treat \(3\mid m\), so \(b=3\) or 6. For each primitive \(\xi\), in each disk there is a point of degree at most three over \(K\). Indeed twelve sheets, the four high labels, have that degree bound by their multiplicity three. If \(b=3\) the complement of a disk contains only \(9+r<12\) sheets, and if \(b=6\) only \(r\). At such a point choose an unramified Teichmüller lift of its residue whenever needed. Write \([z]\) for that lift. Since \(\bar B\) is a cube, write \(B=C^3+3E\) with integral coefficients. We have \(B^3\equiv C^9\pmod9\). Moreover \(C^9\equiv[\bar C]^9\pmod9\) at the chosen point, since the difference \(C-[\bar C]\) has valuation at least \(1/3\). This follows by cubing twice.

For an unramified unit \(w\) define \(\Delta(w)=\overline{(w/[\bar w]-1)/3}\). The factorization of \(1-x\) now gives
\[
  \Delta(1-\xi)=
  \begin{cases}
   \Delta(u) & \tau\ge 2,\\
   \Delta(u)+(r/\bar c)\bar Z & \tau=1.
  \end{cases}
\]
Multiplication by a Teichmüller unit preserves \(\Delta\), so the left side agrees at \(\xi\) and \(\xi^{-1}\). When \(\tau=1\) these inputs would have the same \(\bar Z\), contradicting the polynomial expression for \(\bar x\). When \(\tau\ge2\), the left side cannot be constant at six primitive inputs. In fact \(\Delta(1-\xi)^3=\bar\xi/(1-\bar\xi)^2\), by applying unramified Frobenius to \(1-\xi\) and comparing \((1-\xi)^3\) with \(1-\xi^3\) modulo 9. A fixed value of that rational function occurs at most twice. This excludes all integral depths.

## A fractional contact depth

Write \(\ell\) for the reduced denominator of \(\tau\). Center differences have integral valuation, so all centers in a given disk have equal residue in the scaled coordinate and every point above a primitive input lies at distance valuation exactly \(\tau\) from them. Consequently its local degree over \(K\) is divisible by \(\ell\). The four high labels supply twelve sheets of degree at most three, while the ordinary disk accounts for at most two. Thus \(\ell\le3\); if \(\ell=2\), each of the four labels with odd total multiplicity would require at least one ordinary sheet. This is impossible, leaving \(\ell=3\).

If \(b=2\), use \(Z=(T-\alpha_i)/\lambda\) with \(\lambda^3=3^{3\tau}\). The reduction of \(x\) has the form \(1-u_0Z^6\), so there are two distinct noncenter directions at each primitive input. Inertia fixes these directions: conjugates of \(\lambda\) differ by a cube root of unity, which reduces to 1. Each direction has three sheets, and every inertia orbit in it has size divisible by three (over the maximal unramified field the value group is still \(\mathbb Z\)). Thus every direction has a single ordinate with contact at least three in total. Nonintegrality of \(H\) would require its normalized reduction to have degree at least \(12\cdot3+3>2e/6\); integrality would force both center ordinates to agree. Hence \(b=3\) or 6.

Finally if \(\tau<1\), take a small-degree point \(T\) at a primitive input in a primitive disk, and choose an unramified unit \(c\) congruent modulo 3 to the disk centers. We have \(v(T-c)=\tau\). The valuation of \(S_0(T)\) is integral, since its \(b\) inner factors each have valuation \(\tau\) and the other factors have integral valuation. Divide by the corresponding power of 3 to obtain a unit \(U\). Then \(U^3/[\bar U]^3\) differs from 1 by an element of valuation at least 1, because the local ramification index is at most three. Meanwhile \((T/c)^r-1\) has valuation exactly \(\tau<1\). Their product therefore differs from 1 by the same fractional valuation, although the equation for \(1-\xi\) makes the product unramified. This rules out \(\tau<1\).

In (1) the sum is now an integer because \(3\mid b\) and \(3\tau\) is integral. Thus \(3\mid\nu\). Moreover \(\tau<\delta\), since \(b\ge 3\) and \(\delta\) is integral. Strict monotonicity in (1) gives \(\nu<3(\delta+L)\). The only configuration left at this stage has fractional depth greater than one and three or six centers per disk.

## The two inverse inputs at fractional depth

Fix one primitive disk. Write \(\tau=s+i/3\), with \(s\ge1\) and \(i=1,2\), and \(b=3k\) with \(k=1,2\). Choose one center \(c\) of this disk. For **each** primitive \(\xi\) the disk contains a point \(T\) above \(\xi\) with \([K(T):K]\le3\), by the twelve-sheet count used at integral depth. Since \(v(T-c)=\tau\), its extension is totally ramified cubic. For inner centers put \(e_j=(\alpha_j-c)/3^{s+1}\), which is integral. For outer centers put \(l_j=v(c-\alpha_j)\le s\). Define constants independent of the input,
\[
 \sigma=b\tau+\sum_{\rm out} l_j\in\mathbb Z,\quad
 U=a'3^{3\sigma}c^r,\qquad
 C=\prod_{\rm out}(c-\alpha_j)/3^{l_j},\qquad E=\sum_{\rm in}\bar e_j.
\]
Both \(U\) and \(C\) are unramified units. Set \(z=S_0(T)/3^\sigma\), and
\[
     D_\xi=\Delta((1-\xi)/U)=\Delta(1-\xi)-\Delta(U).
\]
There are three distinct values of \(D_\xi\), one for each inverse pair of primitive inputs. Indeed the previous formula for \(\Delta(1-\xi)^3\) pairs inverses and each value has at most two preimages. Choose an inverse pair for which \(D_\xi\) is neither 0 nor \(-ki\) in the residue field. Call its common value \(D_*\).

At either input write \(\pi=z/[\bar z]-1\). Then
\[
 (1+\pi)^3=
 \frac{(1-\xi)/U}{[\overline{(1-\xi)/U}]}\,(T/c)^{-r}.
\]
The right side differs from 1 with valuation exactly 1 because \(D_*\ne0\) and \(\tau>1\). The binomial expansion gives \(v(\pi)=1/3\). Put \(V=\pi^3/3\), \(w=(T-c)/(3^s\pi^i)\), \(w_0=\bar w\ne0\). Then \(\bar V=D_*\). All the following first-order expansions are in the valuation ring of this cubic field, modulo \(\pi^2\); residue-field coefficients may be lifted by any unramified representatives. Writing \(D_0=((1-\xi)/U\,/\,[\overline{(1-\xi)/U}]-1)/3\), division of the last displayed equation minus one by 3 yields
\[
      V\equiv D_0-\pi\bigl(1+\epsilon r w_0/\bar c\bigr)\pmod{\pi^2},
      \qquad \epsilon=\mathbf 1_{s=i=1}.
\]
In detail the linear part of \(((T/c)^{-r}-1)/3\) is \(-r3^{s-1}\pi^i w/c\); the quadratic and higher terms have valuation at least \(2\tau-1>2/3\). All unramified constants, including \(D_0\), agree with their Teichmüller lifts modulo \(\pi^2\).

Factoring the sextic in the expression for \(z\) gives the exact identity
\[
 z=C V^{ki}w^b
       \prod_{\rm in}\left(1-\frac{3 e_j}{\pi^i w}\right)
       \prod_{\rm out}\left(1+\frac{3^s\pi^i w}{c-\alpha_j}\right).
\]
The outer product is 1 modulo \(\pi^2\). A linear term could only arise for \(i=1,l_j=s\). In that case the outer centers are the three members of the other disk, all congruent modulo \(3^{s+1}\), so the three coefficients of \(\pi\) are equal in characteristic three. The inner product contributes a linear term only for \(i=2\), when \(3/\pi^2=\pi/V\). Since \(3\mid b\), \(w^b\) agrees with \([w_0]^b\) modulo \(\pi^2\). Comparing the constant and linear terms with \(z=\bar z\) gives
\[
   \bar z=\bar C D_*^{ki} w_0^{b},\qquad
   D_*=-ki\bigl(1+\epsilon r w_0/\bar c\bigr)
              -\mathbf1_{i=2}\,E/w_0.                                 \tag{2}
\]
When \(i=1, s>1\) the second equality already contradicts the choice \(D_*\ne-ki\). When \(i=s=1\) it determines \(w_0\) uniquely since \(kr/\bar c\ne0\). When \(i=2\) it likewise determines \(w_0=-E/(D_*+2k)\) uniquely (if zero there is no point). Thus both inverse inputs would have the same \(\bar z\) by the first equality. But \(1-\bar\xi=\bar U\bar z^3\), and the two inputs have distinct residues. This contradiction eliminates the final configuration and proves the theorem.

## Verification

Run from the repository root with Python 3.10 or later and the existing Lean 4.33.1 environment. The Python check includes a positive interpolation example at its witness degree and the zero-degree boundary. It independently computes the first digits of the six primitive inputs in the cyclotomic ring modulo 9 and verifies the three inverse pairs. Lean verifies the ninth-power congruence in an arbitrary commutative ring under the hypothesis \(3\mid u^3\) for the increment \(u\), and the algebraic identity giving the first unit digit. The disk and trace arguments above are paper proofs. Finite-field verifier · Lean lemma

```sh
python3 -m pip install python-flint==0.9.0
python3 -u check_a066023_mixed_cubic_disks.py
python3 -u verify_a066023_cube_shifted_crt.py A066023CurveRigidity
```
