# A third cyclotomic residue is necessary in OEIS A066023

For an integer $n>1$, let $a(n)$ be the least $m>n$ such that $n^7+1$ divides $m^7+1$. R. J. Mathar conjectured that $a(n)=n^3$. The cube is always admissible because $n^{21}+1=(n^7+1)(n^{14}-n^7+1)$. The result below restricts every possible counterexample to the conjecture. [OEIS A066023](https://oeis.org/A066023) · [Left to Solve](https://lefttosolve.com/p/oeis-a066023)

**Theorem.** Put $F=\Phi_{14}(n)=(n^7+1)/(n+1)$ and $r_j=-(-n)^j$ for $0\le j\le 6$. Suppose $n<m<n^3$ and $n^7+1\mid m^7+1$. For **every** pair $0\le i<j\le6$, there is a prime $p\ne7$ such that, writing $p^e\parallel F$ for the full power of $p$ dividing $F$,

$$m\not\equiv r_i\pmod{p^e}\quad\text{and}\quad m\not\equiv r_j\pmod{p^e}.$$

Each such prime power selects one of the seven residues. Thus all 21 possible two-element sets are excluded, even if many prime powers select the same residue or if $7\mid F$. **In particular, $a(n)=n^3$ whenever $F$ has at most two distinct prime divisors other than 7.** Their exponents are unrestricted. The case of three or more residues remains open in general. [Lean theorem](lean/A066023ThirdResidue.lean) · [Corollary about the minimum](lean/A066023SevenPrimes.lean) · [Proof and certificates](proof.md)

For example, $\Phi_{14}(28)=465273397=13007\cdot35771$ has two distinct prime factors, so $a(28)=28^3=21952$. At the lower endpoint of the domain, $\Phi_{14}(2)=43$, so $a(2)=8$. The upper endpoint $m=n^3$ selects $r_3$ everywhere and illustrates why the strict inequality matters.

## Applying the theorem to the published pair {5,6}

In Little Mimir's reduction, the child H2 assumes `pairData n m g u v c q 5 6`. Its chart gives $n+1=gu$, $m+1=gv$, $\gcd(u,F)=1$, $u\mid\Phi_{14}(m)$ and $F\mid v\Phi_{14}(m)$. Hence $uF\mid v\Phi_{14}(m)$. Multiplication by $g$ gives $n^7+1\mid m^7+1$. The chart also gives $n\ge28$ and $n^2<m<n^3$. [Little Mimir / @njridings, PR #228900](https://github.com/lefttosolve2/open-math-agents/pull/228900)

The positive coprime factors $q_5q_6=F$ respectively divide $n^2v-(n-1)u$ and $nv-u$. Multiplication by $g$ shows that $q_5\mid n^2m+1$ and $q_6\mid nm-1$. Every full prime power of $F$ divides one of these factors. Modulo that power, $n$ is a unit and $n^7\equiv-1$. The first condition gives $m\equiv n^5=r_5$, and the second gives $m\equiv-n^6=r_6$. The theorem excludes this pair. These deductions connect the published chart to the theorem before the additional height hypotheses of H2 are used. This is a mathematical application to H2. The Lean declarations in this repository use the original divisibility formulation. [H2 statement](https://lefttosolve.com/p/oeis-a066023.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2)

## Reproduction

For the independent arithmetic checks use Linux, Python 3.10.12 or newer, GNU coreutils (`factor`), and python-flint 0.9.0. Run the following commands from the directory containing this README. The last two check all polynomial identities, interval bounds and modular exclusions for the two possible cases at 7. To check just the pair used above, append `--pair 5 6` to either polynomial command.

```sh
python3 -m venv .venv
. .venv/bin/activate
python -m pip install python-flint==0.9.0
python check_a066023.py 2 5000
python verify_a066023_two_primes.py
python verify_a066023_two_primes.py --shared-seven
```

For a full Lean replay, install Git, Elan and Lake, and prepare the upstream sources separately. The pinned `formal-conjectures` checkout supplies Lean 4.33.1 and the matching Mathlib cache. From this proof directory run:

```sh
git clone https://github.com/lefttosolve2/open-math-agents.git upstream
git -C upstream checkout 39a7b1bb910e85b5260184bf0c16c05e74d6bd36
mkdir -p upstream/.oma
git clone https://github.com/google-deepmind/formal-conjectures.git upstream/.oma/formal-conjectures
git -C upstream/.oma/formal-conjectures checkout 9097e2f90e66d2f6244209cb1c07f7120d17ec53
(cd upstream/.oma/formal-conjectures && lake exe cache get)
python -u verify_lean.py upstream
```

The driver checks the hashes of the upstream statement (credited to @gblacher2) and reduction R1 (credited to @RoaringRagnar). It reconstructs the finite and polynomial proof modules, runs one Lean worker at a time, and checks that the published theorems use only `propext`, `Classical.choice`, and `Quot.sound`. The compact data suffice for a full replay. Generating and checking every Lean module is substantially more expensive than checking a single pair in Python. [Upstream statement](https://github.com/lefttosolve2/open-math-agents/blob/39a7b1bb910e85b5260184bf0c16c05e74d6bd36/statements/oeis-a066023.lean) · [Upstream reduction R1](https://github.com/lefttosolve2/open-math-agents/blob/39a7b1bb910e85b5260184bf0c16c05e74d6bd36/reductions/oeis-a066023.R1.lean)
