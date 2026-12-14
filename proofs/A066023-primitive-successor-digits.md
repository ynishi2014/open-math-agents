# One to twelve low digits of the quotient at a prime-power successor

Let \(1<n<m<n^3\), with \(K=(m^7+1)/(n^7+1)\) integral. Set \(h=n+1\), \(g=\gcd(h,m+1)\), and choose signed integers \(a_i\) such that
\[
 K\equiv\sum_{i=0}^{s-1}a_i h^i\pmod{h^s},\qquad
 H=\max(2,|a_0|,\ldots,|a_{s-1}|).
\]
For \(1\le s\le12\) and rational \(1\le b\le3\) with \(b<\beta_s=6/7+(s+1)/6\), there is a computable constant \(C(s,b)\) such that
\[
                  m\le n^b\quad\Longrightarrow\quad
                  n\le(2gH)^{C(s,b)}.                              \tag{1}
\]
In particular \(C(12,3)=10^{45}\) suffices. There is no constraint on the upper quotient \(\lfloor K/h^s\rfloor\).

When \(n+1\) is a prime power, either \(g=1\) or \(g=h\). In the latter case the ordinary successor bound already gives \(m>n^{13/7-\epsilon}\) eventually. Two small signed digits in that case give \(h\ll H^{14}\), and six give \(h\le2^{220}(H+1)^3\). Consequently on prime-power successors with \(H=n^{o(1)}\), one, two and three signed digits respectively give limiting lower exponents \(25/21,\ 19/14,\ 32/21\) for \(m\). For every interior solution on these inputs, the height of the first twelve signed digits satisfies the explicit inequality \(2H\ge n^{1/10^{45}}\). These statements allow the prime and its exponent to vary. Earlier weighted bounds covered moving residues of length at least four and gave no numerical height exponent on the primitive branch. [Successor splitting](A066023OcticOrdinary.lean) · Ordinary digit estimates · Earlier weighted estimates

## Interpolation at the primitive successor

Use \(x=-n,\ y=-m,\ U=X^7-1,\ F=1+X+\cdots+X^6,\ T=X-1\), and put \(A(X)=\sum a_i(1-X)^i\), \(V=1+UA\). Write \(u=h/g\). The original divisibility gives \(u\mid F(y)\), and every prime dividing \(u\) is \(1\bmod7\) and prime to \(g,F(x),y-1\). Indeed at a prime of \(h\) dividing \(y-1\), the valuation of \(y^7-1\) equals the valuation of \(y-1\) plus that of 7, and the same formula holds for \(x\). Thus the full prime power in \(h\) divides \(y-1\). At the other primes of \(h\), \(y\) has order seven in the residue field. Successor valuations

Let \(f(T)\) be the Taylor polynomial through degree \(s\) of \(V(1+T)^{1/7}\) with constant term one. Write
\[
 E(T,Y)=\sum_{i=0}^6 f(T)^iY^{6-i}.
\]
The denominators of \(f\) divide \(7^s s!\), a unit at every prime of \(u\), since the smallest prime \(1\bmod7\) is 29. At the sample \(y^7-f(x-1)^7\) is divisible locally by \(u^{s+1}\), because \(y^7-V(x)\) is divisible by \(h^{s+1}\). Also \(y-f(x-1)\) is a unit there. Therefore \(E(x-1,y)\) is divisible locally by \(u^{s+1}\).

Take columns \(X^iY^j\) with \(i+bj\le W\). Expand each in \(T,E,Y\), with the remaining exponent of \(Y\) below six, by division by the monic sextic defining \(E\). Impose zero coefficients for \(T^i E^kY^r\) with \(i+(s+1)k<l\). These are at most \(6\sum_{k\ge0}\max(l-(s+1)k,0)\) rational conditions. To ensure divisibility by \(F(x)^t\), also expand in \(F(X),Y^7-1,X,Y\), with remaining degrees below six and seven respectively. Impose zero coefficients for total degree below \(t\) in the first two generators. These cost \(42\binom{t+1}{2}\) conditions.

Set \(l=\lfloor7(s+1)t/6\rfloor,\ W=l+6t-1\). The number of columns is \(W^2/(2b)+O_b(W)\), while the number of rows is at most \(3l^2/(s+1)+21t^2+O_s(l+t)\). With this choice their leading terms give strictly more columns whenever \(b<\beta_s\). Increase \(t\) until the exact counts have that inequality. Clearing the row denominators and taking maximal minors yields a nonzero integer polynomial \(B\) of bounded degree and coefficient sum \((2H)^{O_{s,b}(1)}\). The exponent is computable by the indicated finite divisions and determinant bounds. At the sample \(u^l F(x)^t\mid B(x,y)\). As \(F(-n)\ge n^6/2\) and \(u\ge n/g\), comparison with \(\|B\|_1 n^W\) proves (1) unless \(B(x,y)=0\).

## Excluding the zero of the interpolating polynomial

Take a primitive irreducible factor \(R\) through the sample. Its height is bounded by a computable power of \(2H\) by the univariate factor bound after Kronecker substitution. Univariate factors directly bound the input. Write \(d=\deg_Y R\), \(e=\deg_X R\). Apply the explicit Runge tests to \(R\) and then to the minimal equations of the three quantities
\[
    K=\frac{Y^7-1}{U},\qquad J=\frac{K-A}{T^s},\qquad
    L=\frac{gF(Y)}{T}.
\]
All three take integer values at the sample, including \(L\) since \(u\mid F(y)\). If the tests give no height bound, \(R\) has constant leading \(Y\)-coefficient and \(di+ej\le de\) for every occurring monomial. If \(e>bd\), \(X^e\) dominates at the sample up to the coefficient sum of \(R\), since each other weight \(i+bj\) is at most \(e-\min(1,e/d-b)\). This again gives (1). In the remaining case the conjugates of \(Y\) have pole order at most \(b\) times that of \(X\) at infinity, and \(Y,K,J,L\) are integral over \(\mathbb Q[X]\). For the latter assertion eliminate \(Y\) against the primitive factor. In each resultant the leading coefficient in the new variable is a nonzero constant times a power of the displayed denominator, which does not vanish at the sample. The primitive minimal factor therefore vanishes there. A nonconstant leading coefficient in that variable triggers Runge. Fixed degrees throughout give polynomial height bounds in \(2gH\). Resultant and height argument · [Walsh, Corollary (1.4)](https://matwbn.icm.edu.pl/ksiazki/aa/aa62/aa6225.pdf#page=2)

Over \(X=1\), integrality of \(L\) forces every ordinate to be a primitive seventh root. Each of the six values occurs with the same multiplicity \(v=d/6>0\). Over a primitive input \(\xi\) let \(c_j\) count the sheets of ordinate \(\xi^j\), including ramification multiplicity. The counts are independent of the primitive input by conjugacy. Let \(P=\operatorname{Tr}(Y)\). The traces of \(Y,Y^2\) have degrees at most \(\lfloor b\rfloor,\lfloor2b\rfloor\). Their values at the seven inputs, and the fact that squaring permutes the roots, give
\[
 P=\sum_{j=0}^6(c_j-v)X^j,\qquad P(1)=-v,\qquad
 \operatorname{Tr}(Y^2)=P(X^2).
\]
For the first identity the difference from \(\sum c_j X^j\) is a constant multiple of \(F\), determined at one. In a local branch at one with ordinate \(\eta\), integrality of \(J\) gives \(Y=\eta f(T)\bmod T^{s+1}\), since the other factors in the difference of seventh powers are units. Taking traces works with ramification, since a trace of an integral error is integral. In particular
\[
       P(X)\equiv-v f(T),\qquad P(X^2)\equiv-v f(T)^2
                                        \pmod {T^{s+1}}.               \tag{2}
\]

For \(s\le3\) the hypothesis on \(b\) gives \(b<2\), so that \(c_2=\cdots=c_6=v,\ c_0+c_1=v\) and \(P=-c_1-c_0X\). Since \(f'(0)=A(1)=a_0\), (2) gives \(v a_0=c_0\). The integer \(a_0\) lies between zero and one. Thus \(P=-vX^j\) for \(j=a_0\). This step uses the integrality of the first digit even if its allowed magnitude increases.

For \(s\ge4\), (2) gives the same monomial conclusion. In detail set \(G(z)=P(e^z)/P(1)\). Taking the formal logarithm of \(G(2z)=G(z)^2\bmod z^5\) gives \(G(z)=e^{jz}\bmod z^5\) with \(j=a_0\). Thus summation against the coefficients of \(P/P(1)\) on the four indices \(0,1,2,3\) agrees with evaluation at \(j\) on all polynomials of degree at most four. The polynomial \(\prod_{i=0}^3(Z-i)\) gives \(j\in\{0,1,2,3\}\), and the four Lagrange basis polynomials give \(P=-v X^j\). In both cases \(j\le b\), \(c_j=0\), and (2) implies \(f(T)\equiv X^j\bmod T^{s+1}\). Four-moment calculation

The complementary factor \(S=\sum_{i=0}^6Y^{6-i}X^{ji}\) is nonzero in the function field. Otherwise \(R\) divides it and it vanishes at the sample, impossible since \(y/x^j\) is real and the cyclotomic sextic has no real zero. Over each primitive input, all ordinates differ from \(X^j\) since \(c_j=0\). Its product with \(Y-X^j\) is \(Y^7-X^{7j}\), divisible by \(U\) in the integral closure. At one the same denominator is a unit and the numerator vanishes to order at least \(s+1\) in \(T\). Thus the nonzero norm of \(S\) is divisible by \(F^d T^{(s+1)d}\), but its degree is at most \(6bd\) by the pole bounds. This requires \(b\ge(s+7)/6=\beta_s+1/7\), a contradiction.

## Explicit exponent at twelve digits

Take \(s=12,b=3,t=100,l=1517,W=2116\) (here \(l\) is rounded up). There are 748007 columns and at most 747726 rows. Indeed \(0\le j\le705\) for the columns, and \(0\le k\le116\) for the successor conditions. Set \(M=2gH\ge4\), \(D=2116\) and \(D_0=7^{12}12!\). In the coefficient sum norm in \(T\) we have \(\|V(1+T)-1\|_1\le 1524H\). Truncating \(\sum_{k=0}^{12}\binom{1/7}{k}(V-1)^k\) gives \(\|D_0 f\|_1\le M^{500}\). The nonleading part of \(E\), after multiplication by \(D_0^6\), has coefficient sum at most \(M^{3100}\).

At each division step replace \(Y^6\) by \(E\) minus that nonleading part. A monomial column needs at most 705 nested replacements, because each reduces the remaining \(Y\)-degree. Each step after clearing its denominator increases the coefficient sum by at most \(M^{3200}\). After translating \(X=1+T\), multiplying every column by the common \(D_0^{6\cdot705}\) consequently bounds each successor matrix entry by \(M^{4\cdot10^6}\) (one can pad shorter branches by \(D_0^6\) per missing step). For the other rows the two monic replacements cost at most \(7^{2116}2^{705}\). Hadamard's inequality on minors of order below 750000 therefore gives \(\|B\|_1\le M^{5\cdot10^{12}}\). The nonzero-value case has \(n\le 2^{100}g^{1517}\|B\|_1\).

An irreducible integer factor of \(B\) has coefficient sum at most \(2^{(D+1)^2}\|B\|_1\le M^{6\cdot10^{12}}\). The polynomials used to eliminate \(Y\) have degree at most 19 in \(X\), seven in \(Y\), and coefficient sum at most \(M^{100}\). The input degree of each resultant is at most \(26D\) and the new ordinate degree at most \(D\). Its coefficient sum is bounded by \((D+7)!\|R\|_1^7(M^{100})^D\). The Kronecker substitution with exponents \(1,26D+1\) adds a factor at most \(2^{(26D+1)(D+1)}\) in passing to a primitive factor. Thus every Runge test has degree at most \(D_*=60000\) in each variable and height at most \(M^{10^{14}}\). In applying Walsh's corollary use height \((1+D_*)M^{10^{14}}\). The extra factor absorbs the factor \((1+\deg_X R)^2\) multiplying the squared height inside the corrected Eisenstein constant in the theorem underlying the corollary. The bound \((2D_*)^{18D_*^7}((1+D_*)M^{10^{14}})^{12D_*^6}\) is below \(M^{10^{45}}\). In the dominance case \(e/d-3\ge1/d\), so the bound \(\|R\|_1^d\) suffices. [Walsh's 1995 correction, p. 397](https://doi.org/10.4064/aa-73-4-397-398)

## Four or six digits on a fixed equation

Fix an irreducible \(R(X,Y)\) of ordinate degree \(d>0\). For its interior samples with \(n\) sufficiently large, the six-digit height satisfies
\[
                             H_6\gg_R n^{1/d}.                       \tag{3}
\]
If \(n+1\) is a prime power, **four digits already satisfy (3)**. More generally, an infinite sequence with \(H_4=o(n^{1/d})\) on this equation requires \(7\mid d\), \(\log_n m\) bounded strictly below three, and the denominator \(u\) and all seven primitive blocks of \(F(x)\) to have logarithmic exponent tending to \(6/7\). In particular four digits suffice on every fixed irreducible equation of degree prime to seven. The implicit constant and the starting input need not be uniform in \(R\).

First, small signed digits on a fixed equation must take values in a fixed finite list. Obtain a primitive relation \(Q(h,K)=0\) by eliminating \(Y\) over the input line. Its degree in the second variable is at most \(d\), and any exceptional zeros of the cleared denominators give finitely many inputs. Remove the largest power of the first variable dividing every term so that \(Q(0,Z)\ne0\). Since \(h\mid Q(0,a_0)\), the alternative \(Q(0,a_0)\ne0\) gives \(h\le\|Q(0,Z)\|_1 H_s^d\). Otherwise \(a_0\) belongs to the finite list of integer roots. For each such root replace \(Q(H',Z)\) by \(Q(H',a_0+H'Z)\) divided by its common power of \(H'\), where \(H'\) is the formal base variable. This gives a nonzero relation for the next upper quotient, still of ordinate degree at most \(d\). Iterate through the prescribed length. The finite list of polynomial norms at the nodes gives an effective \(c=c(R,s)>0\) such that \(H_s<c n^{1/d}\) requires one of finitely many complete digit vectors. The argument allows signed digits, any choices at ties and a varying upper quotient.

For six fixed digits each vector gives only finitely many interior samples on \(R\), by the six-coefficient differential argument. This proves (3). For four fixed digits keep an infinite subsequence and apply Siegel and Runge to the coordinates \(X,Y,K,(K-A(X))/(X-1)^4\). The smooth projective curve is rational with one or two geometric poles of \(X\) in a single Galois orbit, and all coordinates are regular over finite \(X\). The common pole-order ratio of \(Y\) and \(X\) is \(\kappa\le3\). The limiting denominator exponent is \(6v/d\), where now \(v\) is the common multiplicity of each primitive ordinate at one. The normalized masses of the seven primitive blocks are \(6c_j/d\). The trace computations above give \(P(1)=d-7v\) in this general case. If \(P(1)=0\), the local trace congruence gives \((X-1)^5\mid P\), so \(P=0\). Then \(c_j=v\) for all \(j\), giving precisely the asserted exponents and divisibility of \(d\). Six-coefficient argument · [Identification of the block exponents](A066023-universal-profile.md#determining-the-seven-block-exponents)

If \(\kappa=3\), the coefficient of \(X^6\) in \(\operatorname{Tr}(Y^2)=P(X^2)\) is strictly positive. Indeed the residues of \(Y/X^3\) at its one or two poles are nonzero and real, since the samples approach a real pole and its only possible conjugate is real. The coefficient is the sum of their squares with ramification weights. This excludes \(\kappa=3\) in the case \(P=0\).

If \(P(1)\ne0\), the four-moment argument gives \(P=P(1)X^j\) and \(Y=\eta X^j\bmod (X-1)^5\) on each branch at one. Consider
\[
                        \omega=\frac{X\,dY-jY\,dX}{(X-1)^4}.
\]
At a point with \(\operatorname{ord}(X-1)=e\) the numerator has order at least \(5e-1\), by differentiating the local error. This makes the differential regular there. At a pole of \(X\) of order \(p\), its order is at least \(3p-\kappa p-1\), nonnegative if \(\kappa<3\). If \(\kappa=3\), the positive leading trace just proved forces \(j=3\), and the numerator's leading terms then cancel, again giving regularity. The differential is regular everywhere on a genus-zero curve and must vanish. Hence \(Y/X^j\) is a rational constant, whose seventh power is one by evaluating at a seventh-root fiber. All such graphs miss the open interval. Thus only the balanced case survives. A prime-power successor has \(u=1\) or \(h\), incompatible with that case. The finitely many choices of digit vectors in the preceding argument yield the four-digit lower bound. This also excludes imbalance on any convergent subsequence under the little-oh hypothesis.

At the lower endpoint \(m=n\) the quotient is one. At \(m=n^3\) the quotient is \(n^{14}-n^7+1\), whose coefficients in \(h=n+1\) are fixed, and \(h\mid m+1\). For a primitive local example outside the interval take \(n=28,m=930546793\). Then \(y=-m\) is 16 modulo 29 and one modulo \(F(-28)\), so the original quotient is integral. Its first signed digit is \(-4\), giving \(f(-29)=117\) for \(s=1\). The sextic \(\sum_{i=0}^6(-m)^{6-i}117^i\) has 29-adic valuation exactly two. The module below checks the sextic cancellation, the integral slope implication, the degree margin and the exact triangular sums. Interpolation, traces and the height bounds are paper proofs. Run from the repository root with Lean 4.33.1 and the shared single-worker guard. Lean lemmas

~~~sh
python3 -u verify_a066023_cube_shifted_crt.py A066023PrimitiveSuccessorDigits
~~~
