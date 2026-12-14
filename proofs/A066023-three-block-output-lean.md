# H1 の出力次数と例外曲線の Lean 検証

2026年12月14日。[出力次数 (1) の第一式](A066023-three-block-output-degree.md#結論) の \(v=t\) と
[例外曲線の補題 (3)](A066023-three-block-vojta.md#例外曲線を除く有効な補題) を **Lean で証明した**。
[最終定理](A066023OutputTheorems.lean)の名前空間は `A066023.OutputDegree`。
どちらにも補助多項式の存在や外部の高さ不等式を仮定していない。
今回の検証範囲で、紙上の証明に訂正を要する誤りは見つかっていない。

## 検証した命題

`Bi` は \(\mathbb Z[X][T]\)、`Candidate` は \(n\in\mathbb N,\ t\in\mathbb Z\) とし、
\(n\ge2,\ 1<t\le n^2-n,\ |S|=3,\ S\subseteq\{0,\dots,6\},\ F(n)\mid\prod_{i\in S}(t-s_i(n))\) を課す。\(s_i=\sum_{j<i}(-X)^j,\ F=s_7\)。
`height` は係数絶対値の最大、`mass` は係数絶対値の総和。`TotalDegreeLE` は非零係数の添字対について全次数を制限する。

[定義](A066023OutputDegree.lean)の `value G n t` は \(G(n,t)\) である。
`cyclotomic_fourteen` は \(F=\Phi_{14}\) を確認する。`candidate_of_blocks` は、原稿にある
\(P_i\mid t-s_i(n),\ \prod_i P_i=\Phi_{14}(n)\) から `Candidate` の整除条件を導く。
\(P_i\) の正値性や互いに素という追加条件はこの含意には不要である。

* `first_inequality` は候補で消える非零の \(G\) に対し、\(d=\deg_T G\ge1,\ H=H(G)\) として
  \[
   \log_2 n\le2^{17}d^2\log_2(2d)+18d\log_2 H
  \]
  を与える。入力次数 \(\deg_X G\) に上限はない。`output_estimate` は同じ主張を自然数の冪で表す。
* `exceptional_curve_explicit` は候補と非零式 \(G\) に対し、全次数 \(\le u\)、係数絶対値和 \(\le 2^u\) の下で
  \[
   \log_2 n\ge \Lambda(u)=2^{18}(u+1)^2(1+\lceil\log_2(u+1)\rceil)
   \quad\Longrightarrow\quad G(n,t)\ne0
  \]
  を与える。\(d=0\) では最低次の入力係数を \(n\) が割るので \(n\le H\) となる。
  \(u=0\) と閾値での等号も含む。`exceptional_curve` は同じ閾値を `Nat.clog` で書いた形である。
* `bound_from_cover` と `finite_from_cover` は、ある \(N,u\) に対して \(n\ge N\) の各候補で
  上記の次数・係数上限を満たす非零式が消えると仮定すれば、全候補が \(n<\max(N,2^{\Lambda(u)})\) を満たし、
  有限個になることを示す。[被覆の定義](A066023OutputCoverBound.lean)では候補ごとに違う式を使える。

**残る範囲。** この被覆を与える幾何は未形式化。H1 の候補の有限性は OpenAI の公開証明を使った紙上の帰結で、
\(N_0\) は引き続き Alpöge の明示版に依存する条件付きの上限である。
六直線への適用は調査のみ。漸近式と \(v=m\) は検証対象外である。
H1 は未解決で、新たに提出できる結果は増えていない。

## 証明の流れ

原稿の \(b=d+1\) を \(b=2d\) に変え、独立な \(b+4\) 本を使う。
[構成](A066023OutputMatchConstruction.lean)から
`BuildMatched → BuildResidual → BuildScaledPair → Estimate` と進む。
中間命題を引数に取る定理には `_of_matched`、`_of_residual`、`_of_scaled_pair` などが付いている。
最終定理では `build_matched` を適用して全ての構成を証明している。
[別経路](A066023OutputBridge.lean)の `BuildPair` と `SelectMember` は不要である。

### 上二層を合わせる

[`BuildMatched n t`](A066023OutputMatched.lean) は次の主張である。候補で消える \(P\) について
\(P(0,T)\ne0,\ d=\deg_T P>0,\ H=H(P)<n\) とし、\(b=2d,\ W=6b+2,\ y=t/n^2\) を取る。
任意の三添字 \(S\subseteq\{0,\ldots,6\}\) に対して、\(w\ge\operatorname{wt}P\) と
整数上独立な \(b+4\) 本の \(Q\in (F,D)^b\) が存在する。ここで \(D=\prod_{i\in S}(T-s_i)\)。
各 \(Q\) の重みは \(W\) 以下、\(T\) 次数は \(3b\) 以下とし、実数 \(a_0,a_1\) が存在して
\[
 Q_0=P_0a_0,\qquad Q_1=P_1a_0+P_0a_1,\qquad
 \|Q\|_1+2(d+1)H(|a_0|+|a_1|)\le (2d)^{4000d}H^6 .
\]
\(Q_\ell,P_\ell\) はそれぞれ重み \(W-\ell,w-\ell\) の項を \(X=1,T=y\) で評価した値である。
負の重みの層は零とする。`build_matched` では \(w=\operatorname{wt}P\) とし、二層を \(y\) の多項式として合わせる。
以降の議論には上記の評価値だけで足りる。

1. [`BuildMatched.residual`](A066023OutputMatched.lean) は候補から高い添字を含む \(S\) を取り、
   \(c=Q(n,t)/F(n)^b\) を引く係数とする。[冪の係数評価](A066023OutputCycloPower.lean)により
   \(H(F^b)\le7^b\)。\(Q'=Q-cF^b\) は同じイデアルに属し、候補で消え、重みと出力次数の上限を保ち、
   \(H(Q')\le(2d)^{4096d}H^6\) となる。独立性は減算前の \(Q\) について使う。
2. [`BuildResidual.pair`](A066023OutputSelection.lean) は以下で説明する共通因子の除去と
   二本の選択により (C) を証明する。
3. [`BuildScaledPair.estimate`](A066023OutputMixed.lean) が正規化を戻して第一式を与え、(3) も従う。

### 循環基底の整数係数を抑える

[原稿の降順構成](A066023-three-block-output-degree.md#全次数で有効な評価)に相当する処理を、
補助的な重み \(h(i,j)=i+6j\) での消去に置き換えた。定理の重み \(i+2j\) はそのままである。
\(C=(2b)^4,\ k=\min(b,\lfloor j/3\rfloor)\) とし、\(i\ge6(b-k)\) なら
\[
 X^{i-6(b-k)}T^{j-3k}D^kF^{b-k}=X^iT^j+E\ \in(F,D)^b.
\]
[`pivot_relation`](A066023OutputPivot.lean) は、\(E\) の各項の補助重みが真に小さく、符号付き単項式に展開した総費用が
\(C^{i+6j}\) 以下と示す。費用は単項式 \(X^aT^r\) 一つにつき \(C^{a+6r}\) で、符号で変わらない。
[`Expansion`](A066023OutputSupport.lean) はこの評価を加算と乗算で伝播する。

[`Lead`](A066023OutputLeading.lean) は先頭項以外の費用 \(K\) を \(CK\le tC^h\) で管理する。
\(F,T-s_i\) の先頭項は \(X^6,T\) であり、いずれも \(t=6\) を取れる。
\(t\le C\) のとき、係数 \(t,u\) の二式の積には \(t+2u\) が使える。
これで \(D\) に36、\(D^k\) に \(72k\)、\(F^{b-k}\) に \(12(b-k)\)、
上の積に \(72k+24(b-k)\le72b\le C\) が使える。最後の不等式は \(b\ge2\) から従う。

[`straighten`](A066023OutputStraighten.lean) は重み超過項で \(i\ge6(b-k)\) のものを
\(-E\) で置き換え、補助重みの帰納法で、合同類を保ちながら費用を増やさずに補正する。
残る項は \(i+2j\le6b+2\) または \(i<6(b-\lfloor j/3\rfloor)_+\) を満たす。
従って超過項は \(j=3r+2,\ 0\le r<b,\ i+2j=6b+3\) の \(b\) か所だけである。

[`cycle_family`](A066023OutputCycles.lean) は \(0\le r\le b\) ごとに先頭項を
\[
 X^{6(b-r)+a}T^{3r}\ (a=0,1,2),\qquad X^{6(b-r)}T^{3r+1}
\]
とする。先頭項自体は許されるので、上の合同式の \(E\) だけを補正する。
補助重み \(6b+12r+\{0,1,2,6\}\) が全て異なり、各先頭係数は1である。従って \(4b+4\) 本は整数上独立。
各列の高さは \(2C^{18b+6}\) 以下。項数を \((6b+4)^2\) で抑えると係数絶対値和は
\(B=(2b)^{96b}\) 以下になる。

### 行列から独立な \(b+4\) 本を得る

[各層の係数](A066023OutputSlices.lean)を整数多項式として取り出し、
[行列](A066023OutputSystem.lean)には、上記の \(4b+4=8d+4\) 列と、
\(Y\) 次数 \(3b-d=5d\) 以下の乗数 \(A_0,A_1\) の \(10d+2\) 列を入れる。
超過項を消す \(b\) 行と上二層を合わせる \(6b+3\) 行で、列数 \(N=18d+6\)、行数 \(M=14d+3\)。
前者の列の成分は \(B\) 以下、後者は \(BH\) 以下である。

\(K=(3NB)^9,\ L=KH^6,\ J=KH^5\) とし、前者は \(0,\ldots,L\)、後者は \(0,\ldots,J\) から選ぶ。
\(HJ=L\) なので各行の絶対値は \(NBL\) 以下。[`scaled_count`](A066023OutputScaledBox.lean) は
\[
 (2NBL+1)^{14d+3}(L+1)^{2d+3}<(L+1)^{8d+4}(J+1)^{10d+2}
\]
を証明する。\(H\) の指数の比較 \(6(14d+3)\le6(6d+1)+5(10d+2)\) は \(d=1\) でも成立する。
[箱内の差](A066023OutputPigeonhole.lean)を取って独立な \(2d+4\) 組の整数解を得る。

[解の復元](A066023OutputDecode.lean)と[核の条件](A066023OutputKernel.lean)により
\(Q_0=P_0A_0,\ Q_1=P_1A_0+P_0A_1\) が従う。右辺の次数が \(6d\) 以下なので
\(T^{6d+1}\) の項は消える。\(P_0\ne0\) なので \(Q=0\) なら \(A_0=A_1=0\)。
従って [\(Q\) だけでも独立](A066023OutputIndependent.lean)になる。

[定数の比較](A066023OutputBudget.lean)と[評価値への変換](A066023OutputMatchConstruction.lean)では
\(\|Q\|_1\le(W+1)^2(8d+4)LB,\ |a_0|+|a_1|\le2(5d+1)J\) を使う。
\(3N\le(2d)^7,\ B\le(2d)^{384d}\) と合わせると `BuildMatched` の上限に収まる。

## 減算と共通因子

* [出力次数と係数](A066023OutputDegree.lean)では \(X\) の最低次非零係数を \(n\) が割ること、
  全次数・係数絶対値和からの評価、自然数の冪による第一式と実対数での第一式の同値を証明した。
  [入力の正規化](A066023OutputReduction.lean)では \(X\) の共通冪の除去と \(H\ge n\) の処理も済んでいる。
* [低い添字の排除](A066023OutputMarks.lean)では低い各差が非零で絶対値 \(\le n^2\)、
  \(i\ne2\) なら \(\le n^2-n\)。三つの積の絶対値は \((n^2-n)n^4\) 以下で、これは \(F(n)\) より小さく、整除と矛盾する。
* [整除](A066023OutputIntegral.lean)は \(D=\prod_{i\in S}(T-s_i)\) として
  \(Q\in(F,D)^b\) なら \(c=Q(n,t)/F(n)^b\in\mathbb Z\) で、\(Q-cF^b\) が同じイデアルに属し候補で消えること。
  循環基底の各項は \(k\) 周分の \(D^k\) と \(F^{(b-k)_+}\) を含むので使える。
  これにより \(P_i\) への分解を省ける。
* [二層の評価](A066023OutputLayers.lean)は重み別に全単項式の和を組み直す。
  \(z=1/n,\ y=t/n^2,\ M=(d+1)H\) とすると、上二層を除き \(z^2\) で割った残りは
  \(P\) について \(2M\) 以下、\(Q\) について \(\|Q\|_1\) 以下。
  \(a_0,a_1\) を乗数の二層の \(y\) での値とし、上二層が合えば
  \(|c|\le2^b(\|Q\|_1+2M(|a_0|+|a_1|))\)。全係数に共通の \(H\) を使う場合の (5) である。

### 三点の位数と次元上限

共通因子を調べるために使う次元上限 **\(b+2\)** は [`jets_rank`](A066023OutputJetRank.lean) で証明した。
\(S\) は高い添字を含む。\(a_i\in[0,b]\) とし、\(s=\sum a_i,\ m=\min a_i\) とする。
各 \(I_i=(F,T-s_i)\) で位数 \(a_i\) 以上、重み \(2s+1\) 以下の空間を \(E(a)\) と書く。
\(F\) を一つ除くごとに位数を1ずつ下げ、まず \(m\) 段進む。
各段で残りの位数を \(v_i\)、その和を \(q\) とする。法 \(F\) で非零なら
\[
  H(X,T)\equiv(AX+B)\prod_i(T-s_i(X))^{v_i}\pmod{F}.
\]
実際、\(\deg_T H\le q\) で、法 \(F\) の三根は相異なり、\(T^q\) の係数は次数1以下である。
全 \(v_i>0\) の段では、\(T^{q-1}\) の係数の次数は3以下なので
\((AX+B)\sum v_i s_i\) は法 \(F\) で次数3以下になる。
最大添字が4なら \(X^4\) の係数から \(A=0\) となるので \(B\) だけ読めばよい。
最大添字が5か6なら \(A=0\) とした時に \(B\ne0\) は不可能である。
実際 \(B\sum v_i s_i\) の次数は4か5で、次数6の \(F\) を法としても変わらない。
従ってこの場合は \(A\) だけ読めばよい。いずれも一つの係数を零とすれば \(F\) を除ける。

\(m\) 段後には少なくとも一つの \(v_i\) が零で、法 \(F\) の像の次元は高々2。
この最後の制限は単射である。さらに \(F\) で割れる非零式があれば、商の重みは \(2q-5\) 以下、
残りの位数の和は \(q-2\) 以上となって
重みの下界に反する。
以上で \(\dim E(a)\le m+2\le b+2\) である。
[Lean の線形写像](A066023OutputProbes.lean)は商を作らず、\(F^\ell\) を除く段の \(B,A\) を元の式の
\(X^0T^q,X^{6\ell+1}T^q\) から直接読む。\(F\) の定数項と最高次係数はともに1である。
[法 \(F\) の体](A066023OutputResidue.lean)、[三つの根の重複度](A066023OutputJets.lean)、
[上二項の比較](A066023OutputFibreTop.lean)、[段ごとの判定](A066023OutputObservation.lean)を用いて
\(b+2\) 個の整数値線形写像の共通核が零になることを示した。

### 共通因子と二本の選択を Lean で検証

* [位数の計算](A066023OutputOrders.lean)は \(T=s_i\) での Taylor 展開の係数について、
  次の位数を満たさない最小添字を二つ取る。それらの和の位置で、他の積の項は全て \(F\) で一回余分に割れる。
  これで積の位数から一方を差し引ける。各位数は \(b\) で打ち切れば足りる。
* [重みの下界](A066023OutputWeightLower.lean)は法 \(F\) での次数と \(F\) を除く帰納法から得る。
  [重みの加法性](A066023OutputWeightProduct.lean)は最上層で \(T\) の指数が最大の項を使う。
  [等号の場合](A066023OutputEquality.lean)、\(F\) で割れなければ高い添字の位数は零。
  位数和 \(q>0\) なら、ある低い添字 \(i\) で \(3a_i>q\) となる。
  \(P(X,s_i)\) は次数が \(2q\) 以下で \(F^{a_i}\) の倍数なので零。従って \(T-s_i\) を除ける。
* [`common_weight`](A066023OutputCommon.lean) は任意の非零共通因子 \(U\) の重みが
  \(2\sum_i\min(b,\nu_i(U))\) に等しいことを示す。商の位数は \(a_i=b-\min(b,\nu_i(U))\) 以上。
  重みが真に大きいと仮定すると、各商の重みは \(6b+2-\operatorname{wt}U\le 2\sum_i a_i+1\) となる。
  そこで各商の上記 \(b+2\) 座標に
  減算係数 \(c\) を加えた \(b+3\) 座標の中に \(b+4\) 本の独立なベクトルができる。
  [整数係数の最大公約式で割る操作](A066023OutputQuotient.lean)は整数定数も取り除き、商の高さを
  \(2^{4W}H(Q')\) 以下に抑える。全ての商の \(T\) 次数が零なら \(X-n\) を共有するので、正次数の一本 \(R\) が取れる。
* [因子の除去](A066023OutputFactors.lean)では \(U\) が \(F,T-s_0,\ldots,T-s_3\) の積なら
  \(U(n,t)\ne0\) を示し、\(k\) 因子、\(\operatorname{wt}P\le w,\ k+w\le W\) のとき
  \(H(P)\le2^{4W}H(UP)\) を得た。具体的には \(|p_{ij}|\le B16^{i+j}\) の形の上界を伝播する。
  \(T\) で割るときの \(B\) の増加は16倍、残りの因子は定数項が \(\pm1\) で他に高々六項なので
  全次数に関する帰納法で2倍に収まる。Mahler 測度の一般論は要らない。
* [二本目の選択](A066023OutputSeparate.lean)では \(\operatorname{Frac}(\mathbb Z[X])\) に移す。
  全ての商の共通根があれば、その最小多項式の分母を払い原始部分を取ると整数係数の非自明な共通因子になる。
  よって \(R\) の各根で少なくとも一つの商が消えない。
  [一座標ずつ変更する補題](A066023OutputAvoid.lean)では、既に避けた根に一つ加えるたびに、
  一つの係数を \(0,\ldots,r\) のいずれかだけ増やす。\(r\) はその時点の根の個数である。
  一つの根が禁止する増分は高々一つなので、全係数の絶対値を \((\deg_T R)^2\) 以下にできる。
  これで終結式は非零になる。二本目の次数を一本目に合わせる条件も不要である。
  [`selection_constants`](A066023OutputSelection.lean) は
  \((b+4)(3b)^2 2^{4W}(2d)^{4096d}\le(2d)^{8192d}\) を検証する。

## 消去と最終定数

[`ScaledPair`](A066023OutputMixed.lean) は候補で消える \(R,S\) の終結式が非零で、
重みがともに \(14d\) 以下、さらに
\[
 \deg_T R>0,\quad \deg_T R+\deg_T S\le12d,\qquad
 H(R),H(S)\le(2d)^{8192d}H^6                                               \tag{C}
\]
を満たすという条件である。この節の \(S\) は二本目の多項式を表す。
[行列式の係数評価](A066023OutputElimination.lean)では、\(X^k\) の係数を抑えるために
各成分の \(X^0,\ldots,X^k\) の係数だけを使う。

\(m=\deg_T R+\deg_T S\) とし、
\(B_0\) を \(R,S\) の \(m\) 次 Sylvester 行列とする。
\(P(0,T)\) の最低次の非零項を \(T^a\) とすると \(a\le d\)。
最初は単位行列の列番号 \(a+j\) を \(T^jP\) の係数ベクトルで置き換える
（列と行は0から数え、\(0\le j<\max(m-d,0)\)）。
[この行列](A066023OutputColumns.lean)は \(X=0\) で下三角になり、対角は全て非零である。
\(m\le d\) なら最初は単位行列のままでよい。

残りの \(s=\min(m,d)\) 列を \(B_0\) の列に一つずつ置き換える。
[列の交換補題](A066023OutputExchange.lean)は、現在の行列 \(D\) の第 \(j\) 列を \(v\) とし、
\(c=\operatorname{adj}(B_0)v\) と置いたときの恒等式
\[
 \det(B_0)\det(D)=\sum_i c_i\det\big(D[j\leftarrow(B_0)_i]\big)
\]
を使う。左辺が非零なら、右辺の行列式のうち一つは非零で位数は左辺以下。
全交換後の行列式の位数 \(k\) は \(s\operatorname{ord}_0\det(B_0)\) 以下になる。
最終行列の各列は \(P,R,S\) のいずれかの単項式倍の係数であり、
\(X=n\) で左から \((1,t,\ldots,t^{m-1})\) を掛けると零になる。従って \(n\) が最低次の非零係数を割る。

\(J_0=(2d)^{8192d}H^5\) とすると、各列の係数上限は \(H\) または \(J_0H\) である。
`mixed_elimination` と `mixed_constants` は
\[
 n\le m!(k+1)^m J_0^s H^m,\qquad
 m\le12d,\quad k\le s\,m\,14d,\quad 5s+m\le17d
\]
から第一式を導く。元の \(P\) の入力次数に制限はない。この経路には局所交点数 (7)、位数比較 (9)、
複素数体上の根の連続性の議論のいずれも必要ない。

## 再検査

Linux / WSL、Python 3.10 以上、[既存の Lean 4.33.1 と Mathlib](../README.md) を使う。
必要な場合の環境準備はリポジトリ直下で `(cd open-math-agents && tools/oma.sh setup)`。
検査は次の通りで、有限範囲の再計算は不要である。

~~~sh
python3 -u verify_a066023_output_degree.py
~~~

[検査スクリプト](../verify_a066023_output_degree.py)は新規の一時ディレクトリに46ファイルをコピーし、
`lean_guard.run_lean` で順にコンパイルして全284定理の `#print axioms` を検査する。
[公理の記録](../certificates/a066023-output-degree-axioms.txt)では
`propext`、`Classical.choice`、`Quot.sound` 以外への依存はない。

`#print axioms` には定理の引数が表示されない。このため検査スクリプトは、補助式を作る仮定を加えず、
上の二つの結論を `example` として再度型検査する。最終定理と検査はいずれも OpenAI 側の Lean コードを読み込まない。

