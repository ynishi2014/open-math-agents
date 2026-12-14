# 六直線の不等式から H1 の候補の有限性までの Lean 検証

2026年12月14日。OpenAI の [指定コミット](https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean)
の `JointRadicalBound` から、[六直線の不等式](A066023-vojta-density.md#六直線だけの証明)、全途中解の曲線、H1 の候補の有限性を導いた。
**[最終3定理](joint-radical/JointResults.lean)には外部定理を仮定する引数がない。**
`Bounds.lean` の `jointRadicalBound` と依存先を Lean 4.34.1 でコンパイルし、実際の証明項を使った。
[公理検査の記録](../certificates/a066023-joint-axioms.txt)は出力次数の既存284定理、今回の35定理、OpenAI の公開定理1件の計320件。
`propext`、`Classical.choice`、`Quot.sound` 以外の公理は出なかった。

| 定理 | Lean で確認した結論 |
|---|---|
| `sixLines` | 非零多項式と定数を先に固定した不等式 (A) |
| `intermediate_on_curve` | 全ての途中解で消える非零の \(\mathbb Q[X,Y]\) の元の存在 |
| `h1_finite` | [`Candidate`](A066023OutputDegree.lean) を満たす組 \((n,t)\) 全体の有限性 |

## 主張

**`jointRadicalBound` を有理数体の二成分に使う。** これは印付き直線の積そのものを扱う定理で、
有理数体上で座標に整数を入れられる。整数の組と自然数の根基に直した定理が [SixLines](joint-radical/SixLines.lean) である。
`sharp_higher_abc` も四項への変換で同じ目的に使える。
どちらでも、今回の特殊化のためにスキームや `CountingModel` を構成する作業は省ける。

\(n,m\ge2,\ x=-n^7,\ y=-m^7\) とし、
\(D=nm(n^7+1)(m^7+1),\ h=7(\log n+\log m)\) とする。
必要な形は、ある非零の二変数有理係数多項式 \(P\) と定数 \(C\) があって
\[
             P(x,y)\ne0\quad\Longrightarrow\quad
             (1-1/14)h\le\log\operatorname{rad}(D)+C.                     \tag{A}
\]
対数は自然対数。例外式と定数は \(n,m\) に依存しない。

## 印付き直線の積

[JointArithmetic.lean](joint-radical/JointArithmetic.lean) の `mean_eq_log_rad` と `height_sum` が計数等式と高さの等式を与える。

[JointRadical.lean の定義](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Vojta/Unbounded/LinearForms/JointRadical.lean#L24-L45)と
[Bounds.lean の証明](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Vojta/Unbounded/LinearForms/Bounds.lean#L23-L28)は区別できる。
`OAI.NumberTheory.Vojta.Unbounded.LinearForms.jointRadicalBound` は
`JointRadicalBound.of_forms uniformFormsBound` による公開定理である。
[線形形式からの導出](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Vojta/Unbounded/LinearForms/JointRadicalBound.lean)も同じ版にある。

1. \(\iota=\mathrm{Fin}\,2,\ \eta=1/14\) で非零な \(P\) を得る。次に \(u=1\) で定数を取り、
   \(K=\mathbb Q,\ z=(x,y)\) とする。両座標は負なので 0, 1 を避ける。
   [cost](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Vojta/Unbounded/FieldTerms.lean#L11-L14) は体と \(u\) を固定すれば定数なので、
   \(C\) に含めればよい。絶対判別式の計算も不要である。
2. [height_intCast](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Arith/AlgHeight/Int.lean#L90-L92) は
   \(h(a)=\log\max(1,|a|)\) を与える。従って左辺は (A) の左辺と一致する。
3. [Gauge.mean_place](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Arith/Gauge/NF.lean#L39-L43) は場所の重み付き和である。
   [step](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Vojta/Geometry/ArithmeticJacobian/HeightCriterion.lean#L48-L50)
   は無限素点で零、有限素点で \(\log p/e\)。
   [FinPlace.resPrime_surjective, resPrime_injective, deg_one](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Arith/Place/QBot.lean#L23-L42)
   により \(\mathbb Q\) では各素数にちょうど一つの有限素点が対応する。
   局所次数 \(ef=1\) と絶対次数 1 から [重み](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Arith/Place/Defs.lean#L186) と \(e\) は共に 1。
4. [FinPlace.abv_eq_one_iff](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Arith/Place/Value.lean#L100-L107) と
   [intCast_mem, natCast_mem](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Arith/Place/Defs.lean#L62-L66) により、
   有限素点での `jointRad` の寄与が零になる条件は \(x,1-x,y,1-y\) のどれも
   \(p\) で割れないこと。従って寄与は \(p\mid D\) のとき一回の \(\log p\)、
   それ以外では零である。重複、指数、\(p=2,7\) の別扱いはいらない。
   [radical_eq_mean の証明](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Vojta/Unbounded/RadicalProperties.lean#L79-L101)にある
   `finsum_mem_range` の使い方が有限素点への制限に使える。
   最後に `Nat.primeFactors` 上の和に移して積の対数を取る。

よって (A) を得る。特に \(n^7+1\mid m^7+1\) なら
\(\operatorname{rad}(D)=\operatorname{rad}(nm(m^7+1))\) である。
\(n<m<n^3\) の下で \(\log\operatorname{rad}(D)\le\log n+8\log m+\log2\)、
\(h/14<2\log n\) なので例外式の外では \(\log n<C+\log2\)。
有限個の小さい入力は必要に応じて \(\prod_a(X-a)\) を掛けて含められる。
\(P(-X^7,-Y^7)\ne0\) は指数対の写像 \((i,j)\mapsto(7i,7j)\) の単射性による。

## H1 への接続

[途中解の曲線](joint-radical/IntermediateCurve.lean)から[候補の有限性](joint-radical/CandidateFiniteness.lean)までを同じ Lean 環境でつないだ。
この経路では18点の吹上げも、明示上限を得るための内部補題も使わない。

1. [候補の像](joint-radical/CandidateImage.lean)。[`Candidate`](A066023OutputDegree.lean) の条件をそのまま使う。
   \(F=s_7,\ s_i=\sum_{j<i}(-n)^j,\ y=(n+1)t-1\) と置くと \(n<y<n^3\) である。
   \((n+1)(t-s_i)=y+(-n)^i\) なので、三因子の積の整除条件を七因子に拡大し、
   \((n+1)^7\) を掛ければ \(n^7+1=(n+1)F(n)\) は
   \(\prod_{i=0}^6(y+(-n)^i)\) を割る。
   `seven_product` は整数の恒等式で
   \[
   \left(\sum_{i=0}^6 a^i\right)(y+1)\ \bigm|\ 
   \prod_{i=0}^6(y+a^i)-(y^7+1)
   \]
   を示す。\(a=-n\) とすると左辺は \((n^7+1)t\) で、従って \(n^7+1\mid y^7+1\)。
   この証明では \(7\mid\gcd(n+1,F(n))\) の場合にも共通因子を失わない。
2. [変数変換と整数化](joint-radical/IntegerPullback.lean)。途中解の曲線を \(Q(X,Y)=0\) とする。
   `clear_denominators` は多項式の帰納法により
   \(G(X,T)=dQ(X,(X+1)T-1)\in\mathbb Z[X][T]\) となる固定の \(d\in\mathbb Z\setminus\{0\}\) を作る。
   \(x\ne-1\) では \(t=(y+1)/(x+1)\) を代入できるため、
   \(G=0\) なら \(Q\) が無限集合の直積上で恒等的に消える。これは \(Q\ne0\) に反する。
   全ての候補で消える**共通の一本**が得られる。
3. [一様な次数と係数](joint-radical/UniformCover.lean)。\(G=\sum G_j(X)T^j\) に対し
   \(u=\max(\sum_{ij}|G_{ij}|,\max_{j:G_j\ne0}(\deg G_j+j))\) を取る。
   全次数は \(u\) 以下、係数絶対値の和は \(2^u\) 以下なので、全候補に同じ `Covered n t u` の証人を使える。
4. [出力次数の定理](A066023OutputTheorems.lean)の `finite_from_cover` を \(N=0\) で適用する。
   `finite_of_joint` の引数は `JointRadicalBound` だけである。
   これに [`Bounds.lean` の証明を渡す最終ファイル](joint-radical/JointResults.lean)を分けている。

得られるのは H1 の候補集合の有限性である。候補の不存在、全途中解の有限性、
例外曲線の係数や閾値の具体値は得ていない。
元の予想の \(O(N^{1/10})\) と大きい冪については、共通曲線を得た後に
[固定曲線上の個数](A066023-fixed-curve-count.md)と[冪の議論](A066023-fixed-curve-powers.md)が必要で、そこは紙上の証明である。

## 再現方法

Linux x86-64、Python 3.10 以上の標準ライブラリ、curl、GNU tar、gzip、zstd を使う。
[検証器](../verify_a066023_joint_radical.py)は `.a066023-work/joint` に Lean 4.34.1、
Mathlib `d13f23b7` と依存先を置く。別の保存先を使う場合は `A066023_JOINT_WORK` を設定する。
リポジトリ直下から次を実行できる。

~~~sh
python3 -u verify_a066023_joint_radical.py --prepare
python3 -u verify_a066023_joint_radical.py --interface
python3 -u verify_a066023_joint_radical.py --report certificates/a066023-joint-axioms.txt
python3 -m unittest discover -s tests -p 'test_joint_radical.py'
~~~

* `--prepare` は[取得物11件の SHA-256](../certificates/a066023-joint-archives.sha256)を照合し、
  指定版の `Cache.Main` で mathlib のコンパイル済みキャッシュを展開する。通常の Lean 4.33.1 環境を変更しない。
* `--interface` は OpenAI 側22モジュールの定義・既存補題を使い、`JointRadicalBound` を明示的な前提として残す。
  既存46ファイルと新規7ファイルを含む75モジュール、316定理を検査する。前提を置いた含意の公理検査だけではその前提の証明を検査できない。
* 通常の検証では OpenAI 側648モジュールを読み、`jointRadicalBound` と最終3定理を含めて検査する。
  `ComparatorChallenges` の提出用定義はインポートしない。全てのコンパイルは `lean_guard.run_lean` を経由し、
  1プロセス・1ワーカーで実行する。検証器は既存の依存先のチェックポイントを再利用する。
  `--rebuild` を付けると OpenAI 側の対象と既存の出力次数証明もソースから再構築する。
* 既存の46ファイル中 `A066023OutputMarks.lean` の `prod_le_prod` 一箇所を、
  4.34.1 用の作業コピーでは `prod_le_prod₀` とする。既存ファイルには通常の自動暗黙引数を有効にし、
  ハートビート上限を1,200,000に設定した。証明の仮定と結論は変えていない。
* 最終型の検査では `SixLines`、`OnCurve`、`Candidate` を展開した命題も直接要求する。
  境界例 \(n=m=1\) の根基は2。\(n=2,m=8\) では根基は \(2\cdot3\cdot43\cdot5419\)、
  \(m=n^3\) のため途中解には含まれない。

## 四項の higher abc からも導ける

[比較用の宣言](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/ComparatorChallenges/SharpHigherABC.lean#L49-L64)の末尾には `sorry` がある。
参照する証明は [Unbounded/SharpHigherAbc.lean の sharp_higher_abc](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Vojta/Unbounded/SharpHigherAbc.lean#L9-L24) である。
項数パラメータを \(3\)、次数上限を \(1\)、\(F=E=\mathbb Q,\ u=1,\ \epsilon=1/13\) とする。
比が生成する体の次数は 1 で、`charge` と `cost` は定数に含められる。

\[
             (a_0,a_1,a_2,a_3)=(-xy,-x(1-y),x-1,1).
\]

四つとも非零で和は零。最後が 1 なので [tupleHeight_eq](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Vojta/Unbounded/RadicalProperties.lean#L16-L17)
と [projectiveHeight_intCast_of_one](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Arith/AlgHeight/Int.lean#L48-L52) が使える。
射影高さは最大絶対値の対数であり、第一成分だけでも \(h\) 以上である。
[radical の定義](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Vojta/Unbounded/ProjectiveRadical.lean#L12-L22)で付値が不揃いになるのは、
少なくとも一成分が素数で割れる場合に限る。積の素因数集合は \(D\) のものに一致する。
従って \(h\le (14/13)\log\operatorname{rad}(D)+C'\) であり、\(13/14\) 倍すれば (A) になる。

**例外式を引き戻すときの確認。** 三変数の非零斉次式 \(P_3\) について
\(P(x,y)=P_3(-xy,-x(1-y),x-1)\) は非零である。実際、独立変数 \(A,B,C\) に対し
\(s=A+B+C\) と置き、有理関数体で
\[
           x=(A+B)/s,\qquad y=A/(A+B)
\]
を代入すると三成分は \((-A/s,-B/s,-C/s)\) となる。
\(P\) が零なら \((-1/s)^{\deg P_3}P_3(A,B,C)=0\) となり矛盾する。
特に、例外式の条件を落としたり、二組の三項式を連結したりする必要はない。

## EffectiveABC の範囲

[EffectiveABC.lean の宣言](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/ComparatorChallenges/EffectiveABC.lean#L57-L104)に対応する
[証明側の各定理](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/ABC/Effective/Main.lean#L22-L96)は、互いに素な正整数の和
\(a+b=c\) に対する高さの下限、明示的不等式、最適乗数と有限探索、その原始再帰性を扱う。
\(n^7+1,\ m^7+1\) を二つの三項式として別々に扱うと、両方に現れる素数の寄与が足し合わされる。
この使い方では (A) が出ない。上の四項に対する明示定数もこれらの定理からは読めない。

## 着手時点の見積もり

指定版の Lean 4.34.1、Mathlib `d13f23b7` を別作業ディレクトリで使い、
必要な外部モジュールが既にビルド済みの場合の一人分の概算。実測ではない。
範囲は (A) の特殊化、整除条件での簡約、例外式の七乗代入まで。
曲線上の個数評価やべき指数の証明、外部環境の初回構築・検査は含めない。

| 経路 | 追加 Lean 行数 | 作業日数 | 主な作業 |
| --- | ---: | ---: | --- |
| `jointRadicalBound` | 350–750 | 2–4日 | 高さと二点の条件 50–100 行、場所と素数・有限和 180–400 行、残りの変形と例外式 120–250 行 |
| `sharp_higher_abc` | 550–1,150 | 3–6日 | 共通部分に加えて四項の射影高さ、比の体、斉次式の有理逆写像 |
| 六直線のスキームによる照合 | 5,000–15,000 | 25–80日 | 数体版が使えるため予備的な規模感のみ。下記の幾何と算術の接続が必要 |

幾何の経路では [Statements.lean](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Vojta/Statements.lean) と
[Main.lean](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Vojta/Main.lean#L20-L65) の一般論を使える。
それでも積スキームのチャートと滑らかさ・固有性・幾何学的整性、境界の `HasNormalCrossings`、
対数標準線束の同定と `Big`、Weil 高さの比較、整数模型の `CountingModel` と
素点での計数、真閉集合から方程式への変換を、この具体例に接続する必要がある。

実装では計数等式から全途中解の曲線までが3ファイル274行、H1 への接続と最終定理を合わせて8ファイル497行となった。
ここで得られる定数と例外式は存在にとどまる。H1 の明示上限や Alpöge の条件付き \(N_0\) の検証には使っていない。
