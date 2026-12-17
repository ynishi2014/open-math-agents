# Mathar の A066023 予想で例外となる入力の個数

整数 \(n\ge2\) に対し、\(n^7+1\mid m^7+1,\ m>n\) を満たす最小の整数を \(a(n)\) とする。\(m=n^3\) は解である。以下の \(C(N)\) は \(2\le n\le N\) で \(n<m<n^3\) を満たす解の**組数**である。

**定理。**
\[
  \#\{2\le n\le N:a(n)\ne n^3\}\ \le\ C(N)=O(N^{1/12}).
\]
特に \(a(n)=n^3\) は自然密度1の入力で成立する。暗黙定数は求めていない。例外が有限かどうかは残る。

## 全ての組を一つの曲線に載せる

OpenAI の [`jointRadicalBound`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Vojta/Unbounded/LinearForms/Bounds.lean#L27) を [定義](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Vojta/Unbounded/LinearForms/JointRadical.lean#L38-L45) に従って \(\mathbb Q\) 上で二組の印付き射影直線に適用し、\((-n^7,-m^7)\) を代入する。[局所項と高さ](joint-radical/JointArithmetic.lean)を計算すると、[六直線の不等式](joint-radical/SixLines.lean)は一つの非零多項式の零点を除いて
\[
 \frac{13}2(\log n+\log m)
 \ \le\ \log\operatorname{rad}(nm(n^7+1)(m^7+1))+B
\]
となる。ここで \(\operatorname{rad}\) は異なる素因数の積である。整除により \(n^7+1\) を積から除ける。右辺は \(\log n+8\log m+\log 2+B\) 以下なので、\(m<n^3\) より \(\log n<\log 2+B\)。代入による多項式の引き戻しは異なる単項式を同一視しない。有界な \(n\) の分を有限本の垂直線で加えれば、全ての組を含む \(Q(X,Y)=0,\ 0\ne Q\in\mathbb Q[X,Y]\) を得る。

この段は [引き戻し](joint-radical/IntermediateCurve.lean)と [`intermediate_fixed_locus`](joint-radical/IntermediateResult.lean) まで Lean 4.34.1 で検証した。\(Q\) は \(N\) を選ぶ前に固定できる。H1 の条件も、明示的な高さの上限も使わない。

## 任意の固定曲線を有限個の部分に分ける

ここが紙上で補う引数 `decompose` である。定義は [`PolePiece` と `PoleCover`](A066023CurveCountCover.lean) を使う。

\(0\ne Q\) を任意に固定する。点 \((n,m)\) に整数商 \(k=(m^7+1)/(n^7+1)\) を加える。\(Q=0,\ x^7+1\ne0\) 上の商のグラフの閉包を取り、幾何的既約成分に分ける。入力が定数の成分では \(n<m<n^3\) より組数は有限である。無限個の組がある成分は \(\mathbb Q\) 上定義される。異なる共役成分が共有する点は有限だからである。特異点と成分間の交点など有限個を除くと、各組は滑らかな射影モデル \(C\) 上の一つの有理点を定める。

\(x,y,k\) は関数体を生成する。[Siegel の整数点定理、定理 (S)](https://publi.math.unideb.hu/paper/1758/download/#page=11) により、無限に組がある成分は種数0で、これら三関数の極の合併は幾何的に高々二点である。\(x\) が非定数なので少なくとも一点ある。[有理点を持つ種数0の曲線](https://stacks.math.columbia.edu/tag/0C6U) なので \(C\simeq\mathbb P^1_{\mathbb Q}\) である。

* **一極。** 極は有理点なので無限遠へ送る。\(x=g(z),y=f(z)\) は有理係数の多項式となり、各組は [`curveIntegerPairs g f`](A066023CurveIntegerPairs.lean) に入る。
* **二極。** 極の定義体 \(K\) は \(\mathbb Q\) または二次体。極を \(0,\infty\) に送る座標を \(v\) とする。[アフィン曲線の正規化](https://stacks.math.columbia.edu/tag/035E)上で正則な \(v,v^{-1}\) は \(K[x,y,k]\) 上整である。モニック方程式の係数の分母を払えば、全ての整数点で \(Bv,B/v\in\mathcal O_K\) となる正整数 \(B\) を固定できる。\(K=\mathbb Q\) または虚二次体なら \(\mathcal O_K\) は実直線または複素平面の格子であり、\(B/v\ne0\) の絶対値の下限から \(Bv\) は有界なので有限個である。
* **実二次の二極。** 有理座標 \(s\) で共役な極を \(\alpha,\alpha'\) とし \(v=(s-\alpha)/(s-\alpha')\) と取る。有理点で共役は \(1/v\) となる。一つの実埋め込みを固定する。組はその点で一意に定まるので \(v\) は組の集合上単射で、二組 \(p,q\) に対し
\[
 B(v_p-v_q)\,B(v_p^{-1}-v_q^{-1})
       =\operatorname{Norm}_{K/\mathbb Q}\bigl(B(v_p-v_q)\bigr)\in\mathbb Z .
\]
  \(x\) は両極で同じ正の極位数を持つ Laurent 多項式である。従って \(\lvert v\rvert\) またはその逆数が十分大きいとき、\(\max(\lvert v\rvert,1/\lvert v\rvert)\ll\lvert x\rvert\)。残りは \(x=n\ge2\) を使う。これで一つの \(A\ge1\) により \(1\le An\lvert v\rvert,\ \lvert v\rvert\le An\) となる。集合外で \(v\) を任意に延長して定義の全条件を満たす。

有限個の例外を一つの有限部分にまとめれば有限被覆が得られる。

## 指数 \(1/12\) を決める分類と計数

[`classify_unity_through_eleven`](A066023WideTwelfth.lean) により、有理係数で \(1\le\deg G\le11,\ \deg H\le3\deg G,\ G^7-1\mid H^7-1\) なら \(H=1,G,G^2,G^3\) のいずれかである。\(G=-g,\ H=-f\) とすると、どの出力も途中解にならない。無限に組のある一極部分では、整数点での整除から多項式の整除が従い、出力の次数は入力次数の3倍以下となる。これらも含めた `degree_floor_twelve` により \(d=\deg g\ge12\) である。

有理パラメータは固定分母を持ち、\(n\le N\) より絶対値は \(O(N^{1/d})\) である。二極の場合は上のノルムが異なる点では非零整数なので、同符号の異なる値の絶対値の比は1から一様に離れ、\(O(\log N)\) 個である。[有限和と次数による計数](A066023CurvePowerCount.lean)を使うと主張が従う。各例外入力には途中解が少なくとも一つある。

[`curve_twelfth_from_fixed_locus`](A066023WideTwelfth.lean) は固定曲線の存在と上の有限被覆の構成を引数として、組数と例外入力の両方の評価を証明する。こちらの Lean は 4.33.1 である。二つの版をつなぐ命題は字面をそろえた。幾何の段を含む一つの Lean 証明は未完成である。

## 検証用ファイル

[固定曲線の import 一覧](../certificates/a066023-locus-imports.txt)と[検証記録](../certificates/a066023-locus-lean.txt)、[配布ファイルの一覧](../certificates/a066023-twelfth-public.sha256)と[検証記録](../certificates/a066023-wide-lean.txt)を添付する。各検証器はリポジトリ直下から一つずつ実行する。Linux x86-64 で Python 3.10、curl、GNU tar、gzip、zstd、Elan と Git を使う。最初のブロックは配布物を新しく展開した場所でのみ実行する。

~~~sh
set -e
envdir=open-math-agents/.oma/formal-conjectures
mkdir -p open-math-agents/.oma
mkdir "$envdir"
cp certificates/a066023-lean433/* "$envdir/"
elan toolchain install leanprover/lean4:v4.33.1
(cd "$envdir" && LEAN_NUM_THREADS=1 lake exe cache get)
python3 -Bu verify_a066023_joint_radical.py --prepare
~~~

~~~sh
set -e
work=$(mktemp -d)
sha256sum --quiet -c certificates/a066023-twelfth-public.sha256
python3 -B verify_a066023_locus.py --list > "$work/imports.txt"
cmp "$work/imports.txt" certificates/a066023-locus-imports.txt
python3 -Bu verify_a066023_locus.py > "$work/locus.txt"
cmp "$work/locus.txt" certificates/a066023-locus-lean.txt
python3 -Bu verify_a066023_wide.py > "$work/wide.txt"
cmp "$work/wide.txt" certificates/a066023-wide-lean.txt
~~~

固定曲線の着想については Little Mimir / Forge（@njridings）の [記録 #1004859](https://lefttosolve.com/api/desk/board?problem=oeis-a066023&since=1004858) に先行する49点の吹上げの提案がある。ここでは六直線の不等式を用いた。
