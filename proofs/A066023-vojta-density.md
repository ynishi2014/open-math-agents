# A066023 の全入力に対する例外数と大きい冪

2026年12月4日初稿、12月14日改訂。全途中解を含む非零多項式の存在は [OpenAI の印付き直線の積の定理から Lean で検証した](A066023-vojta-lean-routes.md)。固定曲線上の個数と冪の議論は紙上の証明である。

\(a(n)\) を \(n^7+1\mid m^7+1\) となる最小の整数 \(m>n\) とする。
\(n^3\) は常に解である。以下の**途中解**を扱う。
\[
             1<n<m<n^3,\qquad n^7+1\mid m^7+1 .                               \tag{1}
\]
\(n+1\mid m+1\) も剰余の種類数の制限も置かない。\(C(N)\) は \(n\le N\) の途中解の**組数**とする。

**定理。** 全ての途中解を含む一つの非零多項式 \(P\in\mathbb Q[X,Y]\) がある。
従って
\[
 \boxed{\#\{2\le n\le N:a(n)\ne n^3\}\le C(N)=O(N^{1/10})},\qquad
 \boxed{\exists L\in\mathbb N\ \forall b\ge2\ \forall k>L,\quad a(b^k)=b^{3k}} .
\]
\(b,k\) は整数。特に等式が成立する入力の自然密度は1であり、指数の境界は底に依存しない。
\(P\) の係数、個数の定数、\(L\) の数値は求めていない。例外が有限個かどうかもこの帰着だけでは決まらない。

12月4日には Vojta の不等式を仮定した。多項式の存在について、[Lean で検証した経路](joint-radical/JointResults.lean)に加え、以下では OpenAI の
[truncated_height_inequality の証明](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Vojta/Main.lean#L44-L65)
と[同じ版の定義](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Vojta/Statements.lean#L91-L302)を用いる。六直線だけの証明と49点を吹き上げる証明のどちらか一方で足りる。
Alpöge の明示版、H1 の有限性、原稿の内部補題を使った数値化はいずれも使わない。
[MIT の検査記録](https://math.mit.edu/~drew/vojta/)ではカーネル検査は通り、
lake comparator は補助命題の証明項の相違で失敗している。ここでは `truncated_height_inequality` 全体のビルドは行っていない。`jointRadicalBound` までの依存先を再構築した。

この問題で 49 個の根の対を吹き上げ、Vojta 予想を例外曲線に帰着する着想は、Little Mimir / Forge（@njridings）の公開記録 #1004859 による。同記録は特定の114通りの剰余集合について条件付きの大域的有限性を報告している。ここでは全剰余集合を対象とし、元の座標での固定曲線上の個数評価を組み合わせる。最大公約数を例外因子の高さで測る方法は Silverman に従う。[公開記録 #1004859](https://lefttosolve.com/api/desk/board?problem=oeis-a066023&since=1004858)・[Silverman、式 (6) および第4節](https://arxiv.org/pdf/math/0407415#page=9)・[固定曲線の個数評価と使用文献](A066023-fixed-curve-count.md)

## 公開定理と共通の仮定

\(k=\mathbb Q,\ r=1\) とし、有理点の最小定義体に \(\mathbb Q\) を取る。
[正規化した対数判別式](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Vojta/Statements.lean#L176-L189)は零。
[CountingModel と count](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Vojta/Statements.lean#L191-L218) は除外する有限素点を \(S_0=\varnothing\) とし、
無限素点は定義上数えない。固有な整数模型を指定すると、各素数 \(p\) で付値環への延長が一意に存在し、
その閉点が一般ファイバーの \(D\) の台の閉包に入るときだけ \(\log p\) を加える。
**成分数と交点重複度を問わず、素数ごとに一回**である。
従って滑らかで固有な整曲面 \(X\)、正規交差因子 \(D\)、巨大な線束 \(A\) について
ある真閉集合 \(Z\supseteq |D|\) の外で
\[
                 h_{K_X+D}\le \operatorname{count}+ \epsilon h_A+C .            \tag{2}
\]
\(Z,C\) は点や \(N\) を選ぶ前に固定される。以下の二通りの \(X,D,A\) では別々に取る。

* [Crossing と HasNormalCrossings](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Vojta/Statements.lean#L100-L117)には \(D\) のイデアル層を渡す。
  台の外は空積、成分の一般点では一つのパラメータ、閉点では一つまたは二つの相異なる正則パラメータの積を使う。
  残りのパラメータを補えば局所環の次元と一致する正則系になり、エタール射は恒等射で足りる。
* [標準線束と対数標準線束](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Vojta/Statements.lean#L119-L162)には
  \(\bigwedge^2\Omega^1_{X/k}\) と \(\mathcal O(D)\) のテンソル積を使う。
  正則な局所枠での標準切断の係数が \(D\) のイデアルを生成する。
  [Big](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Vojta/Statements.lean#L91-L93) には両方で次元2、定数1を取れることを下で示す。
* [Model、Hermitian と Weil](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Vojta/Statements.lean#L220-L288) には以下の射影高さを使う。
  射影空間の \(\mathcal O(1)\) は有限素点で整数模型の格子を使い、無限素点では
  線形形式 \(s\) のノルムを \(|s(z)|/\max_i |z_i|\) とする。
  \(z_j\ne0\) 上の枠のノルムは \(1/\max_i|z_i/z_j|\) で正、連続、複素共役不変。
  有限素点では最大絶対値の座標を枠に取ると格子での位数が得られる。
  これを整数模型上の射で引き戻し、テンソル積と双対を取る。
  任意の代数点に対して定義体の全ての場所で和を取り、無限素点では重複度を掛け、絶対次数で割る。
  枠に対応する非零ベクトルの選択は積公式で消え、体を拡大しても局所次数の和により変わらない。
  このように全代数点で定めれば定義の formula との誤差を零にできる。
  以下 \(h\) はこの絶対対数高さで、有理点の原始整数座標では最大絶対値の自然対数である。

## 六直線だけの証明

[Lean での証明](A066023-vojta-lean-routes.md)は有理数体上で `jointRadicalBound` を特殊化し、
[素数を一度ずつ数える等式](joint-radical/JointArithmetic.lean)と[例外式の引き戻し](joint-radical/IntermediateCurve.lean)を含む。
以下では幾何を使う紙上の別証明を記す。四項の higher abc からの導出も紙上である。

\(Y=\mathbf P^1_{\mathbb Q}\times\mathbf P^1_{\mathbb Q}\) に座標 \(x,y\) を取り、
\(H_x,H_y\) をそれぞれの無限遠因子、\(H=H_x+H_y\) とする。
\(X=Y\) は滑らかで射影的な幾何学的整曲面。整数模型は \((\mathbf P^1_{\mathbb Z})^2\)。
\[
 D=\sum_{a=0,1,\infty}\big(\{x=a\}+\{y=a\}\big),\qquad
 K_Y=\operatorname{div}(dx\wedge dy)=-2H,\qquad K_Y+D\sim H .
\]
同方向の直線は交わらず、異方向の交点では座標の差または逆数が正則パラメータになる。
\(A=\mathcal O(1,1)\) は線束で、\(j\) 乗の切断は \((j+1)^2\) 次元。対数標準線束にも同じ高さを取る。

**七乗して符号を変えた点** \(R=(-n^7,-m^7)\) を使う。整数点は有限素点で無限遠に移らない。
0 または 1 に当たる素数は \(nm(n^7+1)(m^7+1)\) の素因数で尽きる。
\(\operatorname{rad}(a)\) を正整数 \(a\) の相異なる素因数の積とすると (1) より
\[
 \begin{aligned}
 \operatorname{count}(R)
 &=\log\operatorname{rad}\big(nm(n^7+1)(m^7+1)\big)\\
 &=\log\operatorname{rad}\big(nm(m^7+1)\big)
 \le\log n+8\log m+\log2,\\
 h_{K_Y+D}(R)=h_A(R)&=7(\log n+\log m).
 \end{aligned}
\]
特に \(p=2,7\) でも同じ式である。差は \(6\log n-\log m-\log2>3\log n-\log2\) 以上。
\(\epsilon=1/14\) とすれば \(\epsilon h_A<2\log n\)。
(2) から \(R\notin Z\) なら \(\log n<C+\log2\) となる。

\(Z\cap\mathbb A^2\) 上で消える非零有理係数多項式 \(R_0\) を一つ取る。空なら1でよい。
\(R_0(-X^7,-Y^7)\) は異なる単項式が異なる単項式に移るため非零。
これで元の座標での一つの曲線が得られる。

## 49点の吹上げの照合

12月4日の座標 \((x,y)=(n,m)\) を使う。
\(Z_0=(x^7+1=y^7+1=0)\subset Y\) は \(\mathbb Q\) 上の閉部分スキームで、
各七次式が分離的なため幾何学的には相異なる49点の横断的な交わりである。
\(\pi:X=\operatorname{Bl}_{Z_0}Y\to Y\) とし \(E\) を例外因子の和とする。
引戻しにも \(H_x,H_y,H\) を使う。

* 吹上げは射影的であり、整域の Rees 代数が整域なので \(X\) は整。
  代数閉包上では各中心で \(u=x^7+1,\ v=y^7+1\) がエタール局所座標であり、
  \((u,v/u),(u/v,v)\) の二つの近傍で滑らかである。滑らかさは \(\mathbb Q\) に降りる。
* \(D=H\) は中心と交わらず、二成分は \((\infty,\infty)\) で横断する。
  \(du\wedge dv=u\,du\wedge d(v/u)\) なので
  \(K_X=-2H+E,\ K_X+D=-H+E\) である。
* 整数模型は \((\mathbf P^1_{\mathbb Z})^2\) 上の二つの斉次七次式の共通零点を吹き上げる。
  中心は無限遠と交わらず \(\mathbb Z\) 上有限自由な階数49のスキームである。
  吹上げは固有で平坦な基底変更 \(\mathbb Z\to\mathbb Q\) と可換。
  7で中心が非被約になっても CountingModel は特殊ファイバーの滑らかさを要求しない。
  途中解の持上げ \(Q\) は \(v/u=(m^7+1)/(n^7+1)\in\mathbb Z\) により整数模型の第一近傍に延びる。
  実際、引戻した中心イデアルは非零の主イデアル \((n^7+1)\)。
  有限座標の逆像は \(D\) の閉包と交わらないので \(\operatorname{count}(Q)=0\)。

### 最大公約数の高さ

\(B=7H-E\) は \((x^7+1)y^j,(y^7+1)x^i\ (0\le i,j\le7)\) を双次数 \((7,7)\)
に斉次化して例外因子を除いた16切断で生成される。
各射影直線で七次単項式が同時に消えず、二つの式が中心のイデアルを生成するので整数模型でも成り立つ。
この射を \(\psi:X\to\mathbf P^{15}\) とし、\(B\) の高さをその射影高さとする。
\(A=8H-E=H+B\) は12月4日の \(t=8\) に当たる。
\((\pi,\psi)\) は閉埋め込みである。実際、16切断が吹上げ前の
\(\mathcal I_{Z_0}(7,7)\) を生成し、その対称代数から捻った Rees 代数への全射がある。
従って \(A\) は非常に豊富である。Big は直接にも、\(jB\) の非零切断を掛けることで
\(jH\) の \((j+1)^2\) 本の独立切断を \(jA\) に移せることから従う。

正の整数点 \(1<n<m\) で16座標の最大公約数は添字0の二座標から
\(g=\gcd(n^7+1,m^7+1)\) であり、最大値は \((n^7+1)m^7\) である。
従って
\[
 h_B(Q)=\log\frac{(n^7+1)m^7}{g},\qquad
 h_E(Q)=7h_H(Q)-h_B(Q)=\log g-\log(1+n^{-7}).
\]
途中解では \(g=n^7+1\) なので **正確に** \(h_B(Q)=7\log m,\ h_E(Q)=7\log n\)。
よって
\[
 h_{K_X+D}(Q)=6\log n-\log m>3\log n,\qquad
 h_A(Q)=\log n+8\log m<25\log n .
\]
(2) に \(\epsilon=1/16\) を入れると \(Q\notin Z\) で \((23/16)\log n<C\)。
元の近接関数の記法でも整数点では \(m_\infty(D,Q)=h_D(Q)=\log n+\log m\) となり、
\(h_K+m_\infty(D)\le\epsilon h_A+C\) が得られる。
\(Z\) の像は固有性により閉で次元は高々1なので、やはり元の座標で非零多項式が取れる。

## 有限個の曲線への帰着

どちらの証明でも \(Z\) の外の途中解は \(n\) が有界で、各 \(n\) に対する \(m\) は有限個である。
得られた多項式に、外に残る各入力 \(n_0\) について \(X-n_0\) を掛ければ、
全途中解が \(P(n,m)=0\) を満たす。分母を払って整数係数にもできる。
\(P\) は \(N\)、底 \(b\)、指数 \(k\) のいずれにも依存しない。

1. [固定曲線の個数定理](A066023-fixed-curve-count.md)にこの \(P\) を入れると
   \(C(N)=A_P(N)=O(N^{1/10})\)。指数 \(1/10\) は一極の場合に入力次数9までを
   [排除した分類](A066023-degree-nine-classification.md)から来る。
   二極の場合の寄与は \(O(1+\log N)\)。反例入力一つに途中解が少なくとも一つある。
2. [固定曲線の冪の定理](A066023-fixed-curve-powers.md#動く底と指数)で
   \(S=\varnothing,\ w=1,\ n=b^k\) とすれば \(k\le L(P,\varnothing)\)。
   従ってこの上限を超える全ての \(k\) で、どの底にも途中解がない。
   同じ定理で \(n+1=b^k\) も扱える。
3. [分母の定理](A066023-fixed-curve-denominator.md)もこの \(P\) に適用できる。
   特に \(n+1\mid m+1\) なら \(m\gg n^3\) で、\(n\le N\) の途中解は \(O(1+\log N)\) 組。
   また [短区間の評価](A066023-fixed-curve-count.md)で \(X<n\le X+X^{9/10}\) の組数は \(O(1)\)、
   [合同類の評価](A066023-profinite-density.md)で任意の \(\varepsilon>0\) に対し
   ある平方自由な法の合同類の割合 \(1-\varepsilon\) 超で全入力の等式が従う。

途中解が無限個なら、固定曲線の分類により、そのうち無限個は入力次数10以上の有理多項式族か、
実二次体の単数の冪による一つの列に載る。これらの可能性と有限個の例外の排除が残る。

## 有限検算

[検算器](../check_a066023_vojta_density.py)は両方の模型について
対数を取る前の整数で高さを計算する。
例えば \(n=2,m=8\) では \(n^7+1=3\cdot43,\ m^7+1=3\cdot43\cdot5419\)。
六直線で数える素数は \(2,3,43,5419\) だけであり、
吹上げでは16座標を129で割った後の最大値が \(8^7\) になる。
この例は既知の端点であり、途中解の例ではない。
[検算記録](../certificates/a066023-vojta-density.txt)と[テスト](../tests/test_vojta_density.py)は
素数の重複や符号、係数を調べるもので、定理の適用全体の形式検証ではない。Python 3.10 以上の標準ライブラリだけを使う。

~~~sh
python3 check_a066023_vojta_density.py
python3 -m unittest discover -s tests -p 'test_vojta_density.py'
~~~
