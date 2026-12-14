# 完全冪入力で境界に残る六次写像の排除

固定した非零方程式 \(P(n,m)=0\) の \(m\) に関する次数を \(d\) とする。途中の解は \(1<n<m<n^3,\ n^7+1\mid m^7+1\) を満たす整数の組である。

* \(n+1=b^3\) なら **\(d\le18\)** の各固定方程式上で途中の解は有限である。同様に平方数は \(d\le12\)、四乗は \(d\le24\) で有限となる。一般に前の四次写像の排除が適用されるすべての指数 \(k\) では、無限個の解には **\(d\ge6k+1\)** が必要である。
* \(n+1=p^3\) で底が素数なら **\(d\le23\)**、さらに \(p\nmid m+1\) なら **\(d\le35\)** まで有限である。任意の底でも \(\gcd(n+1,m+1)\) に固定上限があると、すべての指数 \(k\ge2\) で必要次数は \(12k\) になる。
* 任意の \(P\) について、\(2\le b\le X,\ k\ge2\) を同時に動かした \(n=b^k-1\) の途中の解の三つ組 \((b,k,m)\) は **\(O_P(X^{1/7})\)** 個以下である。指数の種類に制限はない。OpenAI の公開定理から得られる共通の曲線を使うと、ある指数で等式 \(a(b^k-1)=(b^k-1)^3\) が破れる底 \(b\le X\) の総数も \(O(X^{1/7})\) 個以下である。

四次写像がまだ排除されていない指数についても、以下の六次写像の排除自体は無条件である。[四次の対象指数と以前の次数評価](A066023-quartic-successor-powers.md)・[公開定理からの帰着](A066023-vojta-density.md)

## The remaining degree-six map

Use \(x=-n,\ y=-m\). The earlier fixed-curve reduction gives a rational projective normalization, with one pole or two real quadratic conjugate poles. All of \(y\) and \((y^7-1)/(x^7-1)\) are regular over finite \(x\). On an infinite component let \(d_0\) be the degree of \(x\). On adjoining the base \(B\), with \(x=1-B^k\), the cover of that line has degree \(s\mid k\); the lifted component with infinitely many integral points is again rational with at most two poles. If a primitive ordinate occurs over \(x=1\), the multiplicity of each of the six primitive ordinates is divisible by \(k\). At equality \(d_0=6k\) all six occur with multiplicity \(k\). No point above a finite zero of \(1-x\) can ramify in the cyclic cover, because each has at least six conjugates and there are at most two branch values. The pole orders are \(6k\) or \(3k,3k\), also divisible by \(k\). Thus \(s=1\), and the six zeros of the degree-six function \(B\) are simple. At the zero \(\alpha_s\) the ordinate is \(\zeta^s\), \(s\in\mathbb F_7^\times\), for a fixed primitive seventh root \(\zeta\). Each point has residue field \(\mathbb Q(\zeta)\). From now on \(s\) indexes a zero; the covering has already been removed. We exclude this configuration for every \(k\ge2\). [Cover, pole orders and equality case](A066023-quartic-successor-powers.md#底を変数にした四次方程式)

For two poles the orders of \(B\) are both three. Choose a rational coordinate \(t\) avoiding the poles and marked centers at infinity. Then
\[
 B=P_0/q^3,\qquad y=N/q^b,\qquad
 P_0=A\prod_s(t-\alpha_s),\quad \deg q=2,\quad \deg N\le2b .
\]
The two poles are the roots of \(q\). The quadratic barrier and the upper endpoint give \(6k<b\le9k\). In the one-pole case take a polynomial coordinate, \(q=1\), \(\deg B=6\) and \(\deg y<18k\); equality in the last bound would give an endpoint by the polynomial cubic-growth theorem. For clearing denominators we may put \(b=9k\) in the one-pole case. [Quadratic barrier](A066023-quadratic-jet.md) · [One-pole cubic growth](../A066023-polynomial.md#最高次数がちょうど三倍の場合)

Write \(F=\Phi_7(1-B^k)\). It is Eisenstein at 7. Hence above any root \(B=\theta\) of \(F\), the multiplicities \(c_j\) of the ordinates \(y=x^j\) are independent of \(\theta\). The trace of \(y\) over \(\mathbb Q(B)\) agrees modulo \(F\) with \(\sum_{j=0}^5(c_j-c_6)x^j\). At \(B=0\) it equals \(-1\), giving \(c_6=1\) since its degree is at most \(3k<6k\). In subcubic growth its degree is strictly below \(3k\), so \(c_3=c_4=c_5=c_6=1\). At cubic growth at least \(c_4=c_5=c_6=1\). In particular a point over \(B=\theta\) with label 4 is unique and defined over \(\mathbb Q(\theta)\). [Irreducibility of the marked input polynomial](A066023PrimeSuccessorDensity.lean)

## Disks about the six zeros

Let \(K=\mathbb Q_7(\zeta)\), \(\pi=\zeta-1\), and \(w(\pi)=1\). The residue field is \(\mathbb F_7\). Put \(\theta_0^k=1-\zeta\) and \(E=K(\theta_0)\), with integral valuation \(w_E=kw\). The unique label-4 point \(t_0\) lies in \(E\). The coordinate at infinity can be chosen away from this point too. Its distances from the centers satisfy
\[
 1=w_E(A)+\sum_s w_E(t_0-\alpha_s)-3w_E(q(t_0)).
\]
The centers form a single orbit under the local Galois group, acting by multiplication on their indices. Their smallest common closed disk has center their mean \(c\in\mathbb Q_7\) and depth \(\delta=\min_{s\ne s'}w(\alpha_s-\alpha_{s'})\in\mathbb Z\). With \(t=c+\lambda Z\) and \(\lambda\) a rational unit times \(\pi^\delta\), its center residues have the form \(s^\delta\): the action on the residue of \((\alpha_1-c)/\lambda\) provides this formula after a common scaling. There are two, three or six distinct residues. The same statement applies to a group of three with its own mean and the stabilizer of order three. On the group containing \(\alpha_1\), the indices are \(1,2,4\) and the three residues can be normalized to \(s\) or \(s^{-1}\).

For clarity, the closest center to \(t_0\) is unique even for two poles. The number attaining maximum distance valuation divides six and the sum of the six distance valuations. Indeed each successive nonempty class of centers in the disk about \(t_0\) has size divisible by the final class size, by transitivity on the centers. Subtract the minimum valuation and sum the sizes at successive integral depths in \(E\). The displayed identity excludes divisibility of the final class size by three. Equal distances are thus impossible, and \(t_0\) lies in a center direction. For two outer groups of three, or six singletons, the final class therefore has size one. For three outer groups of two, \(\delta\) is even. The Gauss valuation of \(q(c+\lambda Z)\) in \(K\) is even: its terms have valuations in \(6\mathbb Z,\delta+6\mathbb Z,2\delta+6\mathbb Z\). No pole specializes into any of the three center directions, by conjugacy and the pole count. Thus \(w_E(q(t_0))\) is even and the identity excludes a final class of size two. This also covers \(q=1\). [Unpowered two-pole distance argument](A066023-sextic-two-poles.md#six-disks-with-seven-prescribed-values)

At the resulting maximum depth the six disks are disjoint and contain no pole. On each, \(B/\theta_0\) has integral power series with nonzero linear reduction in a scaled parameter. Factor the numerator into its six linear factors: only its central factor varies in reduction and the denominator reduces to a nonzero constant after scaling. The displayed valuation identity supplies the unit leading coefficient. Consequently each of the inputs \(\theta^k=1-\zeta^a\), \(a\ne0\), has exactly one preimage in each disk. For fixed \(s,a\), the \(k\) inputs are conjugate over \(K\) by Eisenstein, and the disk is fixed over \(K\). Their ordinates are therefore the same \(\zeta^{b_s(a)}\). At the center set \(b_s(0)=s\). The order of \(y-\zeta^s\) there is at least \(k\) by regularity of the quotient.

In the residual coordinate \(U=\overline{B/\theta_0}\), the inputs for a given \(a\) have residue polynomial \(U^k-a\), including multiplicity. The numerator of \(y-1\) has at most \(\lfloor\deg(N-q^b)/6\rfloor\) zeros in each disk by conjugacy (use \(y-1\) for the polynomial case). This is at most \(3k\), strictly less in subcubic growth. The reduction of \((y-1)/\pi\) is an actual polynomial in \(U\) of that degree bound. To see integrality, a larger norm would make every \((y-\zeta^{b_s(a)})/\pi\) have the same nonzero normalized reduction, divisible by all seven \(U^k-a\). The center ensures norm at least one; the pole denominator has constant reduction. With the actual normalization the polynomial is congruent to \(b_s(a)\) modulo each \(U^k-a\). Interpolation at the seven values of \(a\) identifies it as a polynomial in \(U^k\), since the interpolant and the reduction both have degree below \(7k\). Thus \(b_s\) has degree at most two in subcubic growth and at most three otherwise. These statements use equal values on conjugate inputs before reduction; distinct residue roots are not required. [Power substitution and the disk calculation](A066023-quartic-successor-powers.md#境界の一極六次写像で欠ける七乗根) · [Disk root counting, Proposition 3.10](https://swc-math.github.io/aws/2010/2010BenedettoNotes-09Mar.pdf#page=17)

In the quadratic case Galois gives \(b_s(1)=s+v+w_2/s\). For nonzero \(w_2\) the involution \(s\mapsto w_2/s\) allows at most two singleton outputs, contrary to the four known singletons. Consequently \(b_s(a)=s+va\), with \(v\in\{0,1,2\}\). The exact equalities \(y=\zeta^s x^v\) hold on all marked inputs of the disk, with order at least \(k\) at its center.

## Cubic growth at two poles

Here \(b=9k\). Put \(j=c_3-1\). The traces of \(y\) and \(y^2\) over \(B\) are respectively \(\sum_{i=0}^3(c_i-1)x^i\) and \(\sum_{i=0}^3(c_i-1)x^{2i}\). For the second equality both sides agree modulo \(F\), and modulo \(B^k\) by the order-\(k\) contact at each of the six centers. Their degrees are at most \(6k\). At infinity the two nonzero real conjugate values \(\lambda,\lambda'\) of \(y/x^3\) therefore satisfy \(3(\lambda+\lambda')=3(\lambda^2+\lambda'^2)=j\). The nonzero norm of \(y-x^3\) over \(B\) has degree at most \(18k\) and is divisible by \(F^{c_3}\). Hence \(j=1\) or 2.

For \(j=2\) the norm equals a constant times \(F^3\). Its value at zero is 7, giving constant \(1/49\). Its leading coefficient relative to \(x^{18}\) instead gives \(((1-\lambda)(1-\lambda'))^3=(2/9)^3\). For \(j=1\) there are four singleton labels and a double label; neither an affine profile nor a quadratic profile on the disks can give these counts. Thus on every disk the reduction of \((y-1)/\pi\) has degree exactly \(3k\). All \(18k\) zeros of \(y-1\) are accounted for. The two leading values are \((1\pm\sqrt5)/6\). As 5 is nonsquare modulo 7, a rational 7-adic coordinate puts the two poles at conjugate finite residues in \(\mathbb F_{49}\setminus\mathbb F_7\) and puts the common residue of the six centers at a finite rational residue. Indeed one can first put the poles at \(\pm\sqrt5\) and apply an integral projective coordinate change. In this chart \(t_0\) has the same residue as the centers: otherwise the numerator and denominator of \(B\) cancel their valuation for nonintegral \(t_0\), or are both units for any other finite rational residue, contrary to \(w_E(B(t_0))=1\) and \(w_E(A)\in6k\mathbb Z\). The six disjoint disks are thus all inside the common residue disk. At either pole, divide \(y-1\) by \((x-1)^3=-B^{3k}\) and pair each center \(3k\) times with the zeros of \(y-1\). All ratios of the corresponding linear factors reduce to one. Both leading values therefore have the same reduction, contradicting the distinct reductions of \((1\pm\sqrt5)/6\). [Leading values and choice of local coordinate in degree six](A066023-five-sheet-curves.md#excluding-the-last-cubic-growth-ratio-in-degree-six)

## Hermite conditions on three or six distinct residues

We now have subcubic growth. On a disk containing center groups in at least three distinct residue directions there is no pole in those directions. Let \(c=-w_{\rm Gauss}(B)\). This integer is nonnegative: at a marked input \(w(B)=1/k\), the numerator has strictly gained valuation in a center direction, while the denominator takes its Gauss valuation. Normalize \(q\) by a scalar to have norm one, and write
\[
 \pi^c B=P/q^3,\qquad X=\pi^{ck}q^{3k}-P^k,\qquad
 C=X^v q^{b-3kv},\qquad A=\pi^{ckv}q^b(y-x^v)/\pi .
\]
These are polynomials in the disk coordinate, except for the displayed rational representation of \(B\). In the one-pole case \(q=1\). The normalized numerator \(P\) has precisely the center residues as its reduction's zeros, with multiplicity equal to the number of centers there. \(C\) has norm one. On the marked points belonging to center \(s\), \(A=\kappa_s C\) with \(\kappa_s=(\zeta^s-1)/\pi\), with order at least \(k\) at the center. If \(A\) had norm greater than one, its normalized reduction would have zeros of multiplicity at least \(7k\) at each of the three or more different residues. This exceeds its global degree, bounded by \(18k-1\). So \(A\) is integral. Three outer groups of two are impossible: subtracting the two congruences at a shared residue would make \(\bar C\) vanish there to order \(7k\), whereas its order there is either zero or \(2kv\le4k\).

Use the full outer disk for six singleton residues, or the smallest disk of the three-center group containing \(\alpha_1\) if there are two outer groups. Denote the number of distinct singleton residues used by \(g=6\) or 3, their values by \(z_s=s^{\pm1}\), and put \(m=g/3\). In \(R_6=\mathcal O_K/(7)=\mathbb F_7[\pi]/(\pi^6)\) the exact congruences are
\[
              A(Z)\equiv\kappa_s C(Z)\pmod{(Z^7-z_s)^k}.                \tag{1}
\]
Indeed the monic local factor of the marked divisor from this center has degree \(7k\), with the center counted \(k\) times. It is defined over \(K\). The entire scaled numerator of \(x^7-1\) reduces modulo 7 to \(-P^{7k}=-\bar P(Z^7)^k\). Here seventh powers in \(R_6\) remove the nilpotent digits. In the quotient by that monic local factor, the factors at all other residues are units, because they already are units modulo \(\pi\). The factor therefore divides \((Z^7-z_s)^k\) and equals it by monicity and degree. This proves (1) and also applies after truncating the precision.

For \(g=6\) the original degrees of \(P,q,A,C\) are at most \(6,2,18k-1,18k-1\), respectively (for polynomial input \(\deg C\le12k\)). For \(g=3\) and a normalized polynomial with a Galois-invariant zero multiset of total size at most \(2h\), the coefficient of \(Z^i\) has valuation at least \(i-h\). Enlarge the two disjoint conjugate disks by the radius factor \(|\pi|^{-\epsilon}\), \(0<\epsilon<1\). They remain disjoint, so each contains at most \(h\) zeros. Thus the minimum of \(w(a_i)-i\epsilon\) is attained at \(i\le h\); integrality gives a lower bound of \(-h\epsilon\). Take \(\epsilon\) up to one. This applies also after scalar normalization, or to an integral polynomial of smaller norm. For the numerator \(A\), the numerator of \(y-x^v\) before scalar multiplication has rational coefficients in the original parameter. In particular, writing digits over \(\mathbb F_7\), the coefficients of \(\pi^j\) in \(P,q,A\) have degrees at most
\[
                 g+j,\qquad m+j,\qquad d+j,
\]
where \(d=18k-1\) for \(g=6\), and \(d\le9k-1\) for \(g=3\). For the two-pole case in the inner disk one can take \(d=b\) for both \(A,C\). For the polynomial case one can take \(d=9k-1\) for both. The same bounds on the digits hold at every precision through \(\pi^5\). [Disk enlargement estimate](A066023-sextic-two-poles.md#two-outer-groups-of-three)

## A coordinate change that works for arbitrarily large powers

Use \(R_g=\mathbb F_7[\pi]/(\pi^g)\), and set \(r=g-1,\ D_*=2g-1\). Write \(P_*,q_*\) for the reductions of \(P,q\) modulo \(\pi\), viewed as prime-field polynomials. We change the coordinate inside \(R_g(Z)\), the rational function ring obtained by extending constants from \(\mathbb F_7\) to \(\mathbb F_7(Z)\). There is a rational expression \(T=Z+\sum_{j=1}^r\pi^j t_j\) satisfying
\[
 P(T)q_*^3=P_*q(T)^3,\qquad
 D=q_*^3P_*'-3P_*q_*^2q_*'.
\]
Here \(\deg D\le D_*\) and \(D(z_s)\ne0\), since each \(z_s\) is a simple zero of \(P_*\) away from the zeros of \(q_*\). The equation follows by solving successively for its digits, the derivative for the unknown digit being \(D\). Its effect on (1) is particularly simple: \(T^7=Z^7\) because \(g\le7\). All denominators are units at the marked points.

We give the degree cost of this change, since it must be independent of \(k,b\). In \(P(Z+H)q_*^3-P_*q(Z+H)^3\), the coefficient of \(H^i\pi^l\) has degree at most \(2g+l-i\) in \(Z\), by the preceding digit bounds and \(3m=g\). Inductively write \(t_j\) over \(D^{2j-1}\) with numerator degree at most \((2j-1)D_*+j+1\). In the equation for digit \(n\), a term involving \(i\) earlier corrections of orders adding to \(n-l\) has denominator \(D^{2(n-l)-i}\); the direct term with \(i=0\) has \(l=n\). To bring it over \(D^{2n-2}\) multiply by \(D^{2l+i-2}\), a nonnegative power since the linear term \(Dt_n\) is taken to the other side. Its numerator degree is at most
\[
 (2g+l-i)+(2(n-l)-i)D_*+(n-l+i)+(2l+i-2)D_*
       =(2n-1)D_*+n+1 .
\]
Division by \(D\) now proves the claimed bound.

More generally if \(J\) has digit degrees \(\le h+j\), digit \(j>0\) of \(J(T)\) has denominator \(D^{2j-1}\) with numerator degree \(\le (2j-1)D_*+h+j\). Expand in divided Taylor coefficients: a term with \(i>0\) corrections of total order \(j-l\) has the numerator contributions \(h+l-i\) and \(j-l+i\) in addition to the denominator-degree allowance. Terms without corrections satisfy the same bound directly. Apply this to \(A\) and \(q\). All digits of
\[
 A^\sharp=D^{2r-1}q_*^r A(T)\left(\frac{q_*}{q(T)}\right)^b
\]
are polynomials of degree at most
\[
                         d+(2r-1)D_*+r(m+1).                            \tag{2}
\]
Indeed expand \((1+(q(T)-q_*)/q_*)^{-b}\) only to order \(r\). At order \(j\), a product of corrections has total denominator exponent in \(D\) at most \(2j-1\) and in \(q_*\) at most \(j\). Each denominator-digit factor has numerator-degree allowance \(m\) in addition to its order and the corresponding \(D\)-allowance. Multiplying by the displayed common denominator gives (2). Finite binomial expansion is valid for every positive integer \(b\).

For \(k\ge g\), the same transformation of \(C\) gives a polynomial **entirely in the prime field**. In fact the transformed \(\pi^c B\) equals \(P_*/q_*^3\), and \(\pi^{ck}\) is 1 for \(c=0\), zero otherwise. Thus the transformed right factor is
\[
 C^\sharp=D^{2r-1}q_*^{r+b-3kv}
              (\epsilon q_*^{3k}-P_*^k)^v,\qquad \epsilon\in\{0,1\}.
\]
It has order zero or \(kv\) at each \(z_s\). In particular it is nonzero modulo \((Z^7-z_s)^k\). Equation (1) gives \(A^\sharp\equiv\kappa_s C^\sharp\) there. The first \(g\) digits of the \(g\) elements \(\kappa_s\) give an invertible matrix: its entries are \(\binom{s}{j}\) with \(j=1,\ldots,g\); divide each column by its nonzero \(s\) and use the successive polynomial degrees \(0,\ldots,g-1\) and nonzero leading coefficients. Apply a prime-field linear combination to the digits of \(A^\sharp\) which selects just one center. The resulting polynomial is nonzero at the level of that center's congruence, but has \((g-1)7k\) zeros with multiplicity at the other centers. This contradicts (2) whenever
\[
 \begin{array}{ll}
 g=3,\ k\ge4: & 9k-1+19<14k,\\
 g=6,\ k\ge7: & 18k-1+114<35k .
 \end{array}
\]
The substitution, denominator clearing and degree bound apply equally to polynomials and to two-pole functions.

## The small exponents

Use (1) at the full precision \(\pi^6\). Sort the coefficients of \(A,C\) by the exponent of \(Z\) modulo seven, writing \(A=\sum Z^i A_i(Z^7)\) and likewise for \(C\). With \(U=Z^7\), each pair satisfies
\[
                 A_i(U)=\kappa_s C_i(U)\pmod{(U-z_s)^k}.                 \tag{3}
\]
This equivalence follows by monic division in \(U\) in each of the seven residue classes.

For six centers, \(k=2,3,4,5,6\), both degree bounds in (3) may be taken to be \(n=\lfloor(18k-1)/7\rfloor\), respectively \(5,7,10,12,15\). For each orientation the projection of the exact solution space to the constant digit of \(C_i\) has dimension zero. This contradicts the unit norm of \(C\).

For three centers only \(k=2,3\) remain. Here \(q_*\) is, up to a scalar, 1 or a monic linear polynomial \(Q\) nonzero on \(1,2,4\); \(P_*\) is a scalar times \(S=\prod_s(Z-z_s)\). The reduction of \(C\), up to a nonzero scalar, therefore belongs to
\[
       Q^{b-3kv} H^v,\qquad H=S^k\quad\text{or}\quad Q^{3k}-u S^k,
       \quad u\in\mathbb F_7^\times .
\]
Allow \(6k<b<9k\) and \(v=0,1,2\), and use degree bound \(b+5\) for both polynomials modulo \(\pi^6\). Include the polynomial case by taking \(b=9k, Q=1\) with bound \(9k+4\). For each candidate, each \(i\), compute the projected space in (3) for degree bound \(\lfloor(\mathrm{bound}-i)/7\rfloor\). For every candidate at least one residue class lies outside the required space. This excludes all 1,092 parameter choices for \(k=2\) and 1,722 for \(k=3\), including both orientations. Distinct choices may give the same polynomial.

The verifier constructs (3) over \(\mathbb F_7\) using the Hasse derivative entries \(\binom{j}{l}z_s^{j-l}\), \(0\le l<k\), and multiplication by the six digits of \(\kappa_s\). It independently checks the Hasse coefficients by Euclidean remainders of every monomial. It projects a kernel basis and uses its orthogonal complement to test the prescribed vectors. It also checks a one-center system with constant unit denominator and a two-center obstruction in degree zero. [Exact finite calculation](../check_a066023_sextic_power_boundary.py)

## Consequences for the conjecture

At \(d_0=6k\) both possibilities for an infinite component have now been excluded. The primitive case is the sextic boundary just proved impossible. In the ordinary case the cover degree is one (both pole orders are \(3k\)), and the six-sheet contact system is inconsistent. At \(d_0<6k\) only an ordinary component with \(d_0=4k\) can remain, by the earlier contact and divisibility constraints. Thus for the exponents where the ordinary quartic has been excluded, any fixed equation of ordinate degree at most \(6k\) contains only finitely many points. If infinity consists of two poles, the cover has no finite ramification: if nontrivial each of the two poles already has a single totally ramified preimage. Hence \(k\mid d_0\) there, and the necessary degree in this case rises to \(7k\). Even allowing arbitrary exponents, every fixed equation through degree twelve has only finitely many interior pairs for which \(n+1\) is a nontrivial perfect power. The exponent is bounded on each fixed curve. [General degree alternatives](A066023-fixed-curve-powers.md) · [Quartic exclusion and its index set](A066023-quartic-successor-powers.md)

There is also an arithmetic condition valid for **every** exponent, including those outside the quartic table. On a fixed equation of ordinate degree \(d\), all sufficiently large interior solutions with \(6k\ge d\) have \((n+1)/\gcd(n+1,m+1)\) dividing a fixed positive integer. Indeed only ordinary components with \(d_0=4k\) can survive. There \((y-1)/(x-1)\) is integral over \(\mathbb Q[x]\). Clearing the finitely many coefficient denominators of its monic equation makes a fixed multiple of this ratio integral at integer samples. Thus prime-power successors \(n+1=p^k\) with \(p\nmid m+1\) give only finitely many points with \(6k\ge d\), even allowing the prime and exponent to vary.

For the count by base, on any one-pole lifted component the primitive fiber must occur, since an ordinary one-pole component in the original curve is excluded by polynomial rigidity. Thus \(\deg B\ge6\). Equality would give \(6k=s d_0\) and \(d_0\ge6k\), hence \(s=1,d_0=6k\), just excluded. Now \(\deg B\ge7\), and the bounded-denominator rational parameters for \(0<B\le X\) number \(O_P(X^{1/7})\). Two-pole components already contribute \(O_P(1+\log X)\). Summing over the finitely many indices gives the stated bound for triples. Under the indicated Vojta conjecture all exceptional inputs lie on one fixed equation. Adding \(k=1\) with \(b-1>1\) costs only \(O(X^{1/10})\) under the same assumption. [Integer parameters and the earlier count](A066023-quartic-successor-powers.md#底を数えるときはすべての指数を同時に扱える)

## Prime powers and the first degrees above the boundary

Fix a positive integer \(H\). On any fixed equation, infinitely many samples with \(n+1=b^k\) and \(\gcd(n+1,m+1)\le H\) require \(d_0\ge12k\) on some infinite component (for a fixed \(k\)). Indeed \((n+1)/\gcd(n+1,m+1)\mid\Phi_7(y)\), so adjoining \(H!\,\Phi_7(y)/(x-1)\) as an integer coordinate preserves these samples. This coordinate has a pole at every ordinary point over \(x=1\). A curve already having two poles cannot acquire a third. A curve originally having one pole has a rational pole, so even one additional pole either gives at least three poles or gives two rational poles. Both alternatives have finitely many integral points. Thus every ordinate above \(x=1\) is primitive, and \(6k\mid d_0\) by the equal conjugate multiplicities and the unramified primitive centers. The first multiple \(6k\) was excluded above. Applying \(k\deg B=s d_0\) gives \(\deg B\ge12\) on the lift. Hence all triples with this bounded gcd, even as \(k\ge2\) varies, contribute only \(O_{P,H}(X^{1/12})\) for \(b\le X\). [Finiteness with two rational poles](A066023-fixed-curve-count.md)

In particular let \(n+1=p^k\) with arbitrary prime \(p\). If \(p\nmid m+1\), the gcd is one, so for **every** \(k\ge2\) any fixed equation of degree below \(12k\) has only finitely many such points. If \(p\mid m+1\), then \(p^k\mid m+1\): for \(p\ne7\) the other factor \(\Phi_7(y)\) is a unit at \(p\), and for \(p=7\) the two seventh-power differences both gain exactly one in valuation. Thus \(u=1\), and the ordinary-component bound is \(d_0\ge8k\) for each exponent in the quartic table. Indeed adjoining \((y-1)/(x-1)\) excludes every primitive point above \(x=1\) by the same pole argument. For cubes of primes these two bounds give finiteness through degree **23 for all primes**, and through degree **35** if \(p\nmid m+1\). [Ordinary degrees](A066023-quartic-successor-powers.md#底を変数にした四次方程式)

For a fixed equation the total number of triples \((p,k,m)\) for \(p\le X,\ k\ge1,\ p^k>2\) is \(O_P(X^{1/12})\). For \(k\ge2\) use the bounded-gcd estimate above; the ordinary part contributes \(O_P(1+\log X)\) since \(k\) is bounded. For \(k=1\) the same proof works: in the purely primitive case \(6\mid d_0\) by conjugacy, and the previously proved exclusion of degree six gives \(d_0\ge12\). This count also applies to prime-power bases \(b\le X\) in place of prime bases. Under the same Vojta assumption, at most \(O(X^{1/12})\) primes \(p\le X\) can violate \(a(p^k-1)=(p^k-1)^3\) for even one \(k\ge1\) with \(p^k>2\). [Count with bounded denominator](A066023-fixed-curve-denominator.md) · [Degree six for unpowered input](A066023-sextic-two-poles.md)

For arbitrary bases the next window \(d_0=6k+r,\ 0<r<k\) has a specific remaining shape. There is one rational pole, since two poles require \(k\mid d_0\). A polynomial coordinate \(t\) puts this pole at infinity. The case of entirely ordinary ordinates is excluded by polynomial rigidity. Each of the six primitive ordinates then uses exactly one zero of multiplicity \(k\), since every such multiplicity is divisible by \(k\). The remaining zeros of \(1-x\) are ordinary and have total multiplicity \(r\). Each is ramified in the cyclic cover, and infinity is also ramified since \(k\nmid d_0\). A nontrivial cyclic map between projective lines has exactly two branch values, both totally ramified. There is therefore just one remaining zero, rational by uniqueness. In particular
\[
  1-x=a(t-\beta)^r S(t)^k,\qquad
  \beta\in\mathbb Q,\quad a\in\mathbb Q^\times ,
\]
where the six simple roots of the monic irreducible sextic \(S\) are the primitive centers in \(\mathbb Q(\zeta)\). The cover has degree \(s=k/\gcd(k,r)\), the ramification index at infinity. The sole lifted pole gives \(\deg B=(6k+r)/\gcd(k,r)\ge13\). Consequently any fixed equation with \(\deg_Y P<7k\) contributes \(O_{P,k}(X^{1/13})\) triples for this exponent: smaller-degree ordinary two-pole components contribute only logarithmically. For prime \(k\) the exponent of \(X\) improves to \(1/(6k+1)\). In particular, for cubes and degree at most twenty, the only possible infinite components have \(r=1,2\); their combined count is \(O_P(X^{1/19})\). [Ramification formula and cyclic covers](A066023-fixed-curve-powers.md#完全冪の指数を方程式の次数で制限する)

In that window one can read off the gcd itself. The polynomial gcd of \(1-x\) and \(1-y\) is \((t-\beta)^r\) up to a constant: at \(\beta\) the order of \(1-y\) is at least \(r\), and no primitive center is a zero. The parameter has bounded denominator on the integral samples. After scaling it to an integer, divide the two polynomials by their common polynomial factor and clear fixed denominators. A Bézout identity bounds the gcd of the resulting integer values by a fixed constant. It follows that \(\gcd(n+1,m+1)\asymp_P(n+1)^{r/(6k+r)}\) on the component. Every prime power in \(b\) supported on primes other than \(1\bmod 7\) contributes its full \(k\)-th power to this gcd by the valuation argument above and the uniqueness of a seventh root of unity in the prime field. Hence for cubes on equations of degree at most twenty, all sufficiently large interior solutions have the part of \(b\) supported on those primes at most \(O_P(b^{1/10})\).

## Polynomial outputs and signed digits at integer inputs

The degree 19 and 20 cubic window is now excluded. The earlier obstruction requires \(v_3(a^6S(\beta)^{18+r})<0\); the subsequent disk argument excludes this remaining case. Consequently the count for cubes on any fixed equation through degree twenty is finite. [First local obstruction](A066023-mixed-cubic-reduction.md) · [Negative valuation and finiteness](A066023-mixed-cubic-disks.md)

There is a polynomial identity consequence that does not require an infinite sequence of integers. For any \(B,H\in\mathbb Q[T]\), \(1\le\deg B\le6\), \(k\ge2\), put \(G=1-B^k\). Then
\[
 G^7-1\mid H^7-1,\quad \deg H\le3\deg G
 \quad\Longrightarrow\quad H\in\{1,G,G^2,G^3\}.
\]
Indeed, if \(H=1\) at every zero of \(B\), the divisibility hypothesis gives \(G-1\mid H-1\) with full multiplicity, and the ordinary polynomial classification applies. Otherwise a zero of \(B\) has a residue field containing a primitive seventh root. Its six conjugates use the entire degree of \(B\); each is simple with a different ordinate. This is exactly the one-pole situation excluded above. The local argument used only the stated polynomial identities and degree bound; the integral sample was used earlier solely to obtain that situation from a fixed plane curve. [Ordinary polynomial classification](../A066023-polynomial.md)

This yields an explicit obstruction even when both polynomials are chosen separately at each integer input. Let \(t\ge2\) be an integer, take \(B,H\in\mathbb Z[T]\) with the same degrees and put \(d=k\deg B\), \(U=(1-B^k)^7-1\). If \(n=B(t)^k-1>1\) and \(m=-H(t)\) is an interior solution, then, with \(\|\cdot\|_1\) the sum of absolute coefficients,
\[
              t\le 2(2\|U\|_1)^{14d+1}(1+\|H\|_1^7).                  \tag{4}
\]
Start with \(V=H^7-1\). While \(\deg V\ge7d\), subtract the leading term by replacing it with \(\operatorname{lc}(U)V-\operatorname{lc}(V)T^{\deg V-7d}U\). Each step preserves divisibility by \(U(t)\) at the chosen sample and increases the coefficient norm by a factor of at most \(2\|U\|_1\). At most \(21d-7d+1\) steps are needed. The final remainder \(R\) is nonzero: a zero remainder would give the polynomial identity just classified, whose four outputs all miss the open interval. If \(R(t)=0\), comparison of its leading term with the rest gives \(t\le\|R\|_1\). Otherwise \(|U(t)|\le|R(t)|\le\|R\|_1 t^{7d-1}\); for \(t\ge2\|U\|_1\) the leading term of \(U\) gives \(|U(t)|\ge t^{7d}/2\). The smaller \(t\) already satisfy (4).

In particular, for fixed \(B,k\), every signed base-\(t\) representation of a possible interior output using powers through \(t^{3d}\) must have a coefficient of magnitude \(\gg_{B,k}t^{1/7}\) for sufficiently large \(t\). For example this applies to \(n=(406\Phi_7(t))^3-1\) with powers through \(t^{54}\). The leading coefficient 406 is divisible by all three primes in the earlier good-reduction test. For moving bases one may use \(\|U\|_1\le(1+\|B\|_1^k)^7+1\) in (4).

## Reproduction

From the repository root run the following with Python 3.10+ and the existing Lean 4.33.1 environment. Lean checks the Frobenius identity preserving the Hermite moduli, the implicit degree arithmetic, the degree lower bound from vanishing at distinct centers with multiplicity, and both cutoffs. The geometry, coordinate change and its application to the degree-six map are paper proofs.

```sh
python3 -m pip install python-flint==0.9.0
python3 -u check_a066023_sextic_power_boundary.py
python3 -u verify_a066023_cube_shifted_crt.py A066023SexticPowerBoundary
```

[Lean source](A066023SexticPowerBoundary.lean)
