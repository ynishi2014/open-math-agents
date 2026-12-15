# H1 と12月14日付のスペクトル高さ不等式

2026年12月15日。**判定は 2（一部の場合）。この文書の新しい上限は、Lean で形式化されていない OpenAI の原稿の定理を仮定する。H1 も元の予想も未解決。**
論文の仮定と定数を照合し、適用部分を紙上で導出した。原稿内部の証明全体を独立に検証したわけではない。

## 結論と範囲

\(F(n)=\Phi_{14}(n)=(n^7+1)/(n+1)\) とし、\(p^r\parallel d\) は指数がちょうど \(r\) であることを表す。
自然対数を使う。空積は 1 とする。

\[
 P(d)=\prod_{p\parallel d}p,\qquad P_{>3}(d)=\prod_{p>3,\ p\parallel d}p,\qquad
 U_j(d)=\prod_{\substack{p^r\parallel d\\1\le r<j}}p^r .
\]

**今回の条件付き定理（SP の `thm:V` と `lem:V-base` に依存）。** \(n\ge2\) を整数、\(U_j=U_j(F(n)),\,P'=P_{>3}(n)\) とすると、次の各行が独立に成り立つ。

| 十分条件 | 得られる上限 | 使用する区間の右端 \(b\) |
|---|---:|---:|
| \(P(F(n))\cdot(P')^2\le n^{1/4}\) | \(n<2^{112}\) | \(7/4\) |
| \(U_3\cdot(P')^{5/3}\le n^{5/4}\) | \(n<2^{98}\) | \(25/16\) |
| \(U_4\le n^{1/32}\) | \(n<2^{118}\) | \(25/16\) |
| \(U_4=1\) | \(n<2^{95}\) | \(25/16\) |
| \(U_5\le n^{3/16}\) | \(n<2^{113}\) | \(25/16\) |

この表は **\(n\) だけ** について示す。H1 では \(U_j=\prod_{i\in I} U_j(P_i)\) なので三因子の素因数分解に対する条件になる。
例えば三因子のすべての素数が指数4以上で現れれば、\(n\) が平方自由でも4行目が使える。
どの行も[既存の連続排除](A066023-three-block-through21350732745757035300816798744559737964.md)の端 \(N_*>2^{124}\) より下に入る。
従って原稿の定理を仮定すれば、いずれかの行の条件を満たす H1 候補は、添字や互除法の回数によらず存在しない。別に、整除で生じる整数商に対する必要条件も得た（§4）。

均等な三因子が平方自由に近いとき、この評価では大きな正の項が出ない。
添字、\(\log P_i/\log n\)、互除法の回数だけで決まる区間を新たに埋めたわけではない。
6回なら \(2^{1400}\) 未満、7回なら \(2^{15585}\) 未満という上限と合わせても、残りの全排除には届かない。
[全候補に対する従来の塔の上限](A066023-three-block-tower-audit.md)は据え置く。

## 1　原稿と出典

[openai/math の固定コミット](https://github.com/openai/math/commit/d8a83e95f2784780115951f4e26343f0de305676) の
各 `build/main.tex` とルート README を独立の空ディレクトリに取得した。
旧取得物は使わず、ファイルをデータとしてのみ読み、Git blob ID を照合した。表中のリンクと以下の行番号はすべてこの版。
[README 7–12](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/README.md#L7-L12) に検証段階に関する注意がある。

| 略号と対象 | SHA-256 |
|---|---|
| [EM 13015–13033](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/The-Erdos-Mollin-Walsh-conjecture-and-gaps-in-powerful-progressions-December-14-2026/build/main.tex#L13015-L13033)　Erdős–Mollin–Walsh と強力数の等差数列 | `a6ae72988f22b0873eb662d173e20f0e939a14cfc46873d2794f2cd01e0a2a9a` |
| [SP 844–868](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Absolute-spectral-height-inequalities-on-the-projective-line-December-14-2026/build/main.tex#L844-L868)　射影直線の絶対スペクトル高さ | `4d673ba425def965b955bb45a11b4313a7dc436b6a56e2169c65fb58eb5eb98e` |
| [SA 215–245](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Simultaneous-adelic-comparison-and-arithmetic-tensor-geometry-December-14-2026/build/main.tex#L215-L245)　同時アデール比較 | `78ff160248ae96732f1a6a4c3867ff9fd77dc1ef1d1c607d367c2d4595332d98` |
| [AD 386–418](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Adelic-comparison-for-tensors-and-Hodge-filtrations-December-11-2026/build/main.tex#L386-L418)　テンソルと Hodge フィルトレーションのアデール比較 | `d64a5cd89ef50873c2619a3e85d5bc05fe3cc1f5b1ad7ab1a95e39b751949f9c` |
| [AT 7023–7044](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Arithmetic-tensor-geometry-December-11-2026/build/main.tex#L7023-L7044)　算術的テンソル幾何 | `e2535996d9b9d318fd527f56fff8e0480a20027220c37a196bc02f98a44dee23` |
| [README 1–12](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/README.md#L1-L12) | `a108f2267bd98236c3941ab1f56003672675e9f356911f298134fbd99f7dac9c` |

訂正点が二つある。`A:spectral` は **EM** 内の定理。**SP** の主定理は `thm:E`、代数的な目標まで扱うものは `thm:V` で、仮定が異なる。
また SA が同時比較の出発点に使う Theorem A.1 は **AD** にある。AT にも別の A.1 がある。[SA 704–735](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Simultaneous-adelic-comparison-and-arithmetic-tensor-geometry-December-14-2026/build/main.tex#L704-L735)、[SA 12182–12192](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Simultaneous-adelic-comparison-and-arithmetic-tensor-geometry-December-14-2026/build/main.tex#L12182-L12192)、[AD 1724–1742](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Adelic-comparison-for-tensors-and-Hodge-filtrations-December-11-2026/build/main.tex#L1724-L1742)。
以下、§2 は原稿の主張、§3 は当てはめの監査、§4–6 は今回の導出、末尾は依存関係と検算である。

## 2　原稿が主張する不等式

### 2.1　EM の `A:spectral`

[EM 1141–1172](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/The-Erdos-Mollin-Walsh-conjecture-and-gaps-in-powerful-progressions-December-14-2026/build/main.tex#L1141-L1172)、[EM 1193–1291](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/The-Erdos-Mollin-Walsh-conjecture-and-gaps-in-powerful-progressions-December-14-2026/build/main.tex#L1193-L1291)、[EM 1328–1367](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/The-Erdos-Mollin-Walsh-conjecture-and-gaps-in-powerful-progressions-December-14-2026/build/main.tex#L1328-L1367)、[EM 1396–1410](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/The-Erdos-Mollin-Walsh-conjecture-and-gaps-in-powerful-progressions-December-14-2026/build/main.tex#L1396-L1410)。
混同を避け、EM の基礎体を \(K_0\) と書く。\(K_0\subset E\) は数体、\(E/\mathbb Q\) は総虚 Galois、
\(f=[K_0:\mathbb Q],\ k=[E:K_0]\ge2,\ e=fk\)。
\(v\mid p\) で \(n_v=[E_v:\mathbb Q_p]/e,\ \nu_v=-\log|\cdot|_v,\ \nu_v(p)=\log p,\ \nu_v(0)=+\infty\)。
\(D_{K_0}=\log|\operatorname{disc}K_0|/f\)。平均は \(E\) の全 \(e\) 個の複素埋め込みで取る。

区間 \(I_0=[a,b]\), \(0<a<b\) について、\(\gamma\) を Euler 定数として
\[
 B=\log(b/a),\quad R=1/a-1/b,\quad
 \psi(x)=\frac{x(1-\gamma+\log(x/(x-1)))+\log(x-1)}{2(x-1)},\qquad
 \Theta\ge\psi(b/a)-\tfrac12\log(2\pi\exp(1)).
\]

* \(\lambda\in\mathcal O_E^2\setminus\{0\}\) を行とし、行 \(\tau\lambda\), \(\tau\in\operatorname{Gal}(E/K_0)\) を積む行列 \(T_\lambda\) の階数を 2 とする。射影点が \(K_0\) 上で定義されていれば階数は 1。 \(\delta_v=\min_j\nu_v(\lambda_j)\)。
* 各有限 \(v\) に \(\mathrm{GL}_2(\mathcal O_{K_0})\) の二行 \(\alpha_v,\beta_v\) を与える。第一行が目標で、このような基底がある条件は座標が生成する分数イデアルが単項であること。
  \(w_v,c_v\ge0,\ d_v\le c_v\) は実数で有限個を除いてゼロ。次の**狭義**の余裕が必要である。
  \[
  \rho=\tfrac12\sum_v n_vw_v-\max_\ell\sum_{K_0\alpha_v=\ell}n_vw_v>R/f.
  \]
  目標が二つだけなら不可。入力ごとに目標を選べるが、同一直線への質量の集中と各目標の高さを計算する。
* 重みゼロの場所を含め、\(\lambda=r(\alpha_v+s\beta_v),\ r\ne0,\ s\in E,\ \nu_v(s)\ge c_v\) と書け、
  \(v\) を誘導する**各** \(p\) 進埋め込みで次の一次の条件を課す。\(K\) を \(K_0\) の像の完備化、\(\pi_K\) をその素元とする。
  \(S=\mathcal O_{\mathbb C_p^\flat}\) は \(p\) 乗で整合する根の列の環、\(x^\sharp\) は第0成分。
  \(A_K=W_K(S)\) は \(K\) の分岐 Witt 環（素元 \(\pi_K\)、剰余体濃度 \(Q\) に対し Witt 多項式 \(\sum_{j=0}^i\pi_K^j X_j^{Q^{i-j}}\) を使う）。
  乗法的持上げを \([x]\)、評価を \(\theta([x])=x^\sharp\) とし、\(\xi=\pi_K-[\pi_K^\flat]\) は評価の核の生成元。
  \(\mathcal D_K=A_K[1/p]/(\xi^2)\) における代数的な元の一意な \(\mathbb Q_p\) 代数持上げについて
  \[
     \widetilde s=[s^\flat]+\xi b_s,\qquad(s^\flat)^\sharp=s,\qquad
     b_s\in\mathcal D_K,\quad \nu_v(\theta b_s)\ge d_v
  \]
  を満たす選択を要求する。\(s\) は \(v\) で固定し、根の列は埋め込みごとに選べる。通常の多項式の微分とは別の量である。
  [EM 659–685](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/The-Erdos-Mollin-Walsh-conjecture-and-gaps-in-powerful-progressions-December-14-2026/build/main.tex#L659-L685)、[EM 743–801](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/The-Erdos-Mollin-Walsh-conjecture-and-gaps-in-powerful-progressions-December-14-2026/build/main.tex#L743-L801)、[EM 880–887](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/The-Erdos-Mollin-Walsh-conjecture-and-gaps-in-powerful-progressions-December-14-2026/build/main.tex#L880-L887)、[EM 925–955](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/The-Erdos-Mollin-Walsh-conjecture-and-gaps-in-powerful-progressions-December-14-2026/build/main.tex#L925-L955)、[EM 1085–1106](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/The-Erdos-Mollin-Walsh-conjecture-and-gaps-in-powerful-progressions-December-14-2026/build/main.tex#L1085-L1106)。

各埋め込みで \(\Xi=I_2+\exp(-4B/e)T_\lambda^*T_\lambda\) とし、
\[
 j_\lambda=\tfrac12\operatorname{avg}\log\det\Xi,\qquad
 S_v=\tfrac12 j_\lambda+\operatorname{avg}\log\|\alpha_v\Xi^{-1/2}\|_2,\qquad
 \Psi_v=\int_a^b\min\{w_v,2c_v/u-w_v,d_v/u\}\frac{du}{u}.
\]
結論は
\[
 \boxed{\sum_{v\ {\rm finite}}n_v(\Psi_v+2R\delta_v-fw_v S_v)
 \le R(j_\lambda+2B/f+4B/e+2D_{K_0}+4\Theta).} \tag{EM}
\]
ここで \(d_v=0\) なら \(\Psi_v\le0\)、\(w_v=c_v=0,\ d_v<0\) なら \(\Psi_v=Rd_v\)。
重複度が近さに入っても、それをすべて正の利得として数えることはできない。
定数は明示され、「十分大きい点」という制限はない。\(D_E\) は消えるが、式には \(e,f\) や行列の項が残る。

### 2.2　EM の `A:progression` と `A:cut`

[EM 1476–1515](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/The-Erdos-Mollin-Walsh-conjecture-and-gaps-in-powerful-progressions-December-14-2026/build/main.tex#L1476-L1515)、[EM 12976–13054](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/The-Erdos-Mollin-Walsh-conjecture-and-gaps-in-powerful-progressions-December-14-2026/build/main.tex#L12976-L13054)。\(K_0=\mathbb Q(\sqrt3)\) で使う二つの区間は
\[
 b_*=1+\sqrt{5/8},\quad (b,\Theta)=(\sqrt3,-0.962)\ \text{又は}\ (b_*,-0.9752),
 \quad a=3/(8b),\ B=\log(8b^2/3),\ R=8b/3-1/b .
\]
\(Y=2-2/b,\ A=Y-R/6,\ A_0=A|_{b=\sqrt3}\)。
\(W_*(d)=d\prod_{p^r\parallel d}p^{b_r}\) で、\(r\le2\) なら \(b_r=0\)、\(r\ge3\) なら
\(b_r=3.09+1.801(r-3)\)。任意の互いに素な整数 \(N>D>0\) で
\[
 A\log N+A_0\log(W_*(N)/N)
 < C_2+Y\log P(N)+\tfrac R2\log P(N^2-D^2)+\tfrac{5R}6\log D . \tag{P}
\]

| \(b\) | 偶数 \(D\) | 奇数 \(D,\ v_2(N)=0\) | 同 1 | 同 2 | 同 3 以上 |
|---|---:|---:|---:|---:|---:|
| \(\sqrt3\) | 12.823642 | 15.625 | 14.22431 | 13.1952 | 13.3491 |
| \(b_*\) | 13.436237 | 16.35881 | 14.89752 | 13.8339 | 13.9872 |

\(d=1,2,\ N>d\) で \(N-d,N,N+d\) がどれも強力数（全素因数の指数が2以上）なら、
\(N=r^2s^3,\ s\) 平方自由として \(Ns^3\le W_*(N)\) かつ \(W_*(N)<2^{112.15}\)（\(d=1\)）、\(W_*(N)<2^{127.35}\)（\(d=2\)）。
前者は \(4\mid N\)、後者は \(N\) が奇数。従って既約で両方の \(P\) が 1 になる。[EM 14007–14028](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/The-Erdos-Mollin-Walsh-conjecture-and-gaps-in-powerful-progressions-December-14-2026/build/main.tex#L14007-L14028)。
H1 はこの仮定を含まない。

**12目標と証明中の条件。** \(x=N/D,\ \eta^2=1-x^2,\ z^6=ix+\eta\) と置く。
\(z^{12}-1=2ixz^6\) なので、零点上の12目標は \(\mu_{12}\) である。
\[
 \zeta=\exp(\pi i/6),\quad
 P_0=\begin{pmatrix}1&\zeta\\1&\zeta^{-1}\end{pmatrix},\quad
 L(y)=(y,1)P_0 .
\]
共役で行が交換されるので \([L(\omega)]\), \(\omega\in\mu_{12}\) は全て \(K_0\) 上の固定直線となる。
\(P_0\) の行列式は \(-i\)。有限では最大値ノルム、無限では \(P_0^{-1}\) を右から掛けた Euclid ノルムでの高さは、目標が \(l=\frac12\log2\)、点が
\[
 h_{\rm sp}=h+\tfrac12\log(1+\exp(-4h))+\tfrac1{12}\log(D/\gcd(2,D)),\qquad
 h=\tfrac1{12}\log(x+\sqrt{x^2-1}).
\]
\(E=K_0([L(z)])\) は総虚 Galois、\(k\ge2\) は偶数で \(24\) を割り \(k\le12\)。[EM 13063–13136](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/The-Erdos-Mollin-Walsh-conjecture-and-gaps-in-powerful-progressions-December-14-2026/build/main.tex#L13063-L13136)、[EM 13171–13220](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/The-Erdos-Mollin-Walsh-conjecture-and-gaps-in-powerful-progressions-December-14-2026/build/main.tex#L13171-L13220)。

\(r=v_p(N)\ge2\) のとき全ての \(v\mid p\) を使う。
\((c_v,d_v)/\log p\) は \(p>3\) で \((r,r-1)\)、3 で \((r-1,r-3/2)\)、2 で \((r-1,r-1)\)。
\(p>3\) なら12根のうちただ一つに指数 \(r\) の近さを得る。
\(q=d_v/c_v\)、\(w_v=(2/\sqrt3)\sqrt{q(2-q)}\,c_v\) にすると、目標の費用を引いた \(\Psi_v-w_v\log2\) は
\(p>3\) で \(rJ_r\log p\)、
\[
 J_r=\frac4{\sqrt3}\sqrt{1-r^{-2}}-\frac2b,\qquad J_2=Y .
\]
\(r\ge3\) での \(r(J_r-Y)\ge A_0 b_r\) が \(W_*\) の加点を与える。
指数1を有効な総量から外すと \(Y(\log N-\log P(N))\) になる。[EM 13380–13422](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/The-Erdos-Mollin-Walsh-conjecture-and-gaps-in-powerful-progressions-December-14-2026/build/main.tex#L13380-L13422)、[EM 13539–13561](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/The-Erdos-Mollin-Walsh-conjecture-and-gaps-in-powerful-progressions-December-14-2026/build/main.tex#L13539-L13561)、[EM 13904–13937](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/The-Erdos-Mollin-Walsh-conjecture-and-gaps-in-powerful-progressions-December-14-2026/build/main.tex#L13904-L13937)。

一方、\(p>3,\ p\nmid D\) で重みゼロのときは、\(\eta\) の平方根から
\(v_p(N^2-D^2)=1\) の場合だけ一次係数に \(\frac12\log p\) の損失を見込む。指数2以上でこの損失は消える。
\(p>3,\ \kappa=v_p(D)>0\) なら \((1-\kappa/6)_+\log p\) を \(5\kappa\log p/6\) で抑える。
2 と 3 の補正を含めた表と和は [EM 13646–13658](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/The-Erdos-Mollin-Walsh-conjecture-and-gaps-in-powerful-progressions-December-14-2026/build/main.tex#L13646-L13658)、[EM 13938–13971](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/The-Erdos-Mollin-Walsh-conjecture-and-gaps-in-powerful-progressions-December-14-2026/build/main.tex#L13938-L13971)。従って \(P\) は根基 \(\operatorname{rad}\) と異なる。
例えば \(P(10)P(12)=30,\ P(120)=15\)。

証明中の \(\log(N/D)\ge27.4,\ \log N\ge6\log D,\ \log P(N)\le0.42\log N\) は
(P) が破れると仮定して導く範囲である。ここでは行列式から一目標への集中を抑え、
\(\rho>3.9>R/2\) を確認する。それ以外は既に (P) を満たす。
[EM 13775–13805](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/The-Erdos-Mollin-Walsh-conjecture-and-gaps-in-powerful-progressions-December-14-2026/build/main.tex#L13775-L13805)、[EM 13844–13883](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/The-Erdos-Mollin-Walsh-conjecture-and-gaps-in-powerful-progressions-December-14-2026/build/main.tex#L13844-L13883)、[EM 13973–14005](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/The-Erdos-Mollin-Walsh-conjecture-and-gaps-in-powerful-progressions-December-14-2026/build/main.tex#L13973-L14005)。この導出には未知の開始点は残らない。

### 2.3　SP の `thm:E` と安定性

[SP 675–725](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Absolute-spectral-height-inequalities-on-the-projective-line-December-14-2026/build/main.tex#L675-L725)、[SP 758–853](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Absolute-spectral-height-inequalities-on-the-projective-line-December-14-2026/build/main.tex#L758-L853)。\(E/\mathbb Q\) は有限 Galois、\(L_0\in\mathrm{SL}_2(\mathbb R)\)、
\(h(x)=\operatorname{avg}_\tau\log\|\tau(x)L_0\|_2-\sum_v n_v\min_j\nu_v(x_j)\)。
旗は \(\mathrm{GL}_2(\mathbb Z)\) の行。\(dB=du/u,\ dR=du/u^2\) とし、正の周波数上にコンパクトな台をもつ非負整数階段関数 \(a(u)\) と、
正の各区間で点 \(P(u)\in\mathbb P^1(E)\) を階段状に与える。この節での \(P(u)\) は点を表す。
各旗に \(n_vw_v\)、点の共役に \(a\,dR\) を等分して足し、各直線の質量が総量の半分以下なら安定。等号可で、有理点も許す。
\(B(a)=\int a\,dB,\ R(a)=\int a\,dR\) とする。

素数 \(p\) で周波数 \(p^su\ (1\le u<p)\) をまとめる。通常の Witt 環で
\(\theta_s=\theta\varphi^s,\ \xi_s=\varphi^{-s}\xi\)（\(\varphi\) は Frobenius）、
\(T_x\) を付値 \(x\) の乗法的持上げとする。旗座標の二列の入力を \(T_{\pm uw_v/2}\) 倍し、
原始代表の行を作用させる。各周波数で次数 \(a_s=a(p^su)\) 未満の層を順に読み、先行出力がゼロの入力で
\(\xi_s^j\) で割って \(\theta_s\) で評価した非零出力の最小付値を \(m_{s,j}(u)\) とする。実シフトには連続延長する。
\[
 G_v=\int_1^p\sum_s p^{-s}\sum_{0\le j<a_s}m_{s,j}(u)\,dR
 -\tfrac{\log p}{2}\sum_{j\ge1}\int a(z)a(z/p^j)\,dR(z).
\]
点を \([\alpha_v+t_v\beta_v]\)、\(c=\nu_v(t_v)\ge0\) と書き、\(d=\min(c,\nu_v(\theta((\widetilde t_v-[t_v^\flat])/\xi)))\) とする。
単独の周波数 \(z\) なら \(x=zw_v\) として一層で \(\min(x/2,c-x/2)\)、二層で \(\min(x,d,2c-x)\)。
従って一層と二層では単純素因数の扱いも異なる。[SP 1104–1119](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Absolute-spectral-height-inequalities-on-the-projective-line-December-14-2026/build/main.tex#L1104-L1119)、[SP 1120–1195](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Absolute-spectral-height-inequalities-on-the-projective-line-December-14-2026/build/main.tex#L1120-L1195)。

\[
 \sum_v n_v(G_v-w_v h(\alpha_v))
 \ \le\ \int a\,h(P)\,dR+\tfrac12(C_P(a)+D_P(a)). \tag{S}
\]
点と次数が一定の区間 \(I\) ごとに \(T_I=\sup I/\inf I\)、
\(\mathcal H(T)=(T\log T-(T-1)\log(T-1))/(T-1)\)、\(\Gamma_0=\gamma+\log(2\pi)\) と置くと
\[
 \begin{aligned}
 C_P(a)&=\tfrac12\sum_I a_I^2R(I)(\mathcal H(T_I)-\Gamma_0)
 -\tfrac12\sum_{\{I,J\}}\epsilon_{IJ}a_Ia_J\int_{I\times J}\frac{dB\,dB'}{|u-u'|},\\
 D_P(a)&=\tfrac14\iint \eta(u,u')\,\frac{a(u)a(u')}{u+u'}\,dB\,dB'.
 \end{aligned}
\]
異なる区間の無順序対で、同一点なら \(\epsilon=1\)、他は \(-1\)。
全ての複素共役が前の点を後の点へ送るなら \(\eta=-1\)、他は \(+1\)。
\(D_P\) は常に正符号で上から抑えてよい。点の次数に比例する誤差はない。

**不安定なとき。** 全点が非有理なら旗の費用を \(\max(h(\alpha_v),-B(a)/2)\) に置き換えて任意の重みを使える。
過大な直線に点がなければ行列式による直接評価もある。過大な直線が点でもあり、質量が \((M+\varepsilon)/2\)（総量 \(M\)）なら、
別の有理直線 \(\beta\) に不足分 \(\varepsilon\) を補い、右辺に
\(\varepsilon(h(\beta)+B(a)/2-\int_{P=\beta}a\,dB)\) を加える方法がある。
[SP 1580–1595](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Absolute-spectral-height-inequalities-on-the-projective-line-December-14-2026/build/main.tex#L1580-L1595)、[SP 1638–1686](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Absolute-spectral-height-inequalities-on-the-projective-line-December-14-2026/build/main.tex#L1638-L1686)。非有理点用の一変数最適化 [SP 1708–1729](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Absolute-spectral-height-inequalities-on-the-projective-line-December-14-2026/build/main.tex#L1708-L1729) は有理数 \(t\) に直用できない。
(EM) の \(\rho\) 条件をこの方法で勝手に外すこともできない。

## 3　H1 への当てはめと境界

\(n\ge2,\ 1<t\le n^2-n,\ m=(n+1)t-1,\ s_i(X)=\sum_{0\le j<i}(-X)^j\)。
\(I\subseteq\{0,\ldots,6\},\ |I|=3\) で対ごとに互いに素な正整数 \(P_i\) が
\(\prod P_i=F(n),\ P_i\mid t-s_i(n)\) を満たすとする。以下 \(H=\log n\)、
\(\log F=6H+\log(1+n^{-7})-\log(1+n^{-1})\)。
\(P_i\) の添字と単純素因数積 \(P(d)\) を区別する。

| 方法 | 点 | 目標 | 保証される近さ | 仮定 | 得られる評価 | 自明な評価との比較 |
|---|---|---|---|---|---|---|
| (a) | \(t\) | 動く \(s_i(n)\) | 合計 \(\log F\) 以上 | EM は階数1。S は安定なら可 | 下の (a) の式 | 自然な一、二層のテストでは不足 |
| (b) | \(t/n^2,\ m/n^3\) | 固定有理数 | 無制限に寄与し得るのは順に \(i=0,3\) | EM は階数1。S は一目標なら質量調整が必要 | 行列式で一つの因子を抑える | 積の制約を回収できない |
| (b′) | 同上 | 固定代数的数 | 各素点で共役を選べば \(\log F\)（7を別扱い） | SP §V、埋め込み別に評価 | 共通次数では共役平均、選択時は旗費用 | そのまま全量を有理旗として数えるのは不可 |
| (c) | \(x^7\), \(x=n,m\) | \(0,\pm1,\infty\) の被覆 | \(7\log x\)、隣では単純素因数だけが費用に入る | (P) で \(D=1\) | §4 の (1) | 単純素因数の下限。共通因子だけでは不足 |
| (c′) | \(q=(m^7+1)/(n^7+1)\) | 同上 | \(\log q\) が中心 | (P) で \(D=1\) | §4 の (2) | 商の3数に条件を付ければ排除可 |
| (d) | \([L(z)],\ z^{12}=-n^7\) | 固定した12直線 | \(p^r\parallel F\) ごとに \(r\log p\) 以上 | EM または SP §V、§5 で照合 | §5–6 の (3)–(6) | 指数分布によって既存の連続排除内まで下がる |

### (a)　動く整数と二次形式

\(\alpha_i=(s_i,1),\ \beta=(1,0)\) はユニモジュラーで、点を入力ごとに取り直せる。\(h_{I_2}(\alpha_i)=\frac12\log(1+s_i^2)\) は \(i\ge2\) で \((i-1)H+O(1)\)。
\(c_p=v_p(P_i)\log p,\ p\mid P_i\) とし、区間 \([1,2)\) で一層、\(w_p=c_p/\sqrt2\) とすると周波数の重なりはない。
質量が安定のとき、(S) は
\[
 (1/\sqrt2-1/2)\log F
 \le \tfrac12 h(t,1)+\sum_i\frac{\log P_i}{\sqrt2} h(\alpha_i)
      +\tfrac12(C_P+D_P)
\]
を与える。安定性は \(\log F/\sqrt2\ge1/2,\ 2\max\log P_i\le\log F+1/\sqrt2\)。
均等配分では大きな余裕があるが、標準計量では右辺に \(H^2\) の項が生じる。

**計量を最適化してもこの区間で不足する理由。**
安定な任意の重みを \(p\mid F\) に置き、一定次数 \(r=1,2\) とする。点の質量は \(M_t=r/2\)。
H1 から保証された \(c_p\) だけを用いる。各素数の保証利得は高々
\(r\min\{w_p\log 2/2,(1/\sqrt2-1/2)c_p\}\)。
実際、\(w_p=0\) なら利得はゼロで、正なら一層の折れ点は \(u=c_p/w_p\)、積分の最大は \(w_p=c_p/\sqrt2\) で、二層の下界に使う最小値は一層の2倍以下。
低い二目標 \(0,1\) の \(P_i\) はそれぞれ \(t,t-1\) 以下で、合計利得は高々
\(4(\sqrt2-1)M_t H\)。残りの重みの和を \(W_h\) とすればその利得は高々 \(rW_h\log 2/2\)。

一方、安定なら異なる行の間に非負の辺質量を置き、各行に接する質量の和をその行の質量にできる
（[SP 1316–1343](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Absolute-spectral-height-inequalities-on-the-projective-line-December-14-2026/build/main.tex#L1316-L1343) の \(M q_{ij}/2\)）。行列式の絶対値の対数を各辺で加重すると、任意の計量で高さの合計の下界になる。
両端評価から \(n>2^{124}\) では全 \(i\) で
\(|t-s_i|\ge n^{31/16}/2\)（\(i=3\) は上端からの距離）。旗どうしの差は \(0,1\) の対を除き \(n-1\) 以上。
従って高さの合計は少なくとも
\[
 M_t(31H/16-\log2)+\tfrac12(W_h-M_t)_+(H-\log2).
\]
これは上記の保証利得を上回る。差は \(W_h=M_t\) で最小でも
\(M_t((31/16-4(\sqrt2-1))H-2\log2)>10\)。
この区間の \(|(C_P+D_P)/2|<2\) も吸収する。これは指定したテストの限界であり、全ての周波数設計の不可能性を証明してはいない。

**境界の意味。** 依頼にある未検証の \(M=\sum a_j^2/r_j\) の \(1+12/6=3\) と、
SP の \(C_P,D_P\) は異なる。後者の変数は周波数上の次数、核は差と和の逆数である。
三因子均等なら (a) の安定性は内側、EM でも仮に旗だけなら \(\rho=W/6\) だが、点の階数を満たさない。
(d) の利得も \(\log P_i\) の配分だけでは決まらない。均等という理由で補間の境界を越えたとはいえない。

### (b)　固定目標と 7

\(p\mid F\) では \(n\) は単元。\(p\ne7\) なら \(-n\) は位数7、\(n\) は位数14で \(p\equiv1\pmod {14}\)。
\(p^r\parallel P_i\) で
\[
 \frac{t}{n^2}\equiv\frac{s_i(n)}{n^2},\qquad
 \frac{m}{n^3}\equiv-(-1)^i n^{i-3}\pmod {p^r}.
\]
固定有理数 \(A/B\) に対しては、それぞれ \(Bs_i(X)-AX^2,\ -B(-X)^i-AX^3\) と \(F(X)\) の終結式を取る。
次数6以下の後者でも項が二つ以下なので、零多項式以外は \(F\) の倍数にならない。
従って一致する部分の最大公約数は固定した非零整数を割る。恒等的に一致するのは順に \(i=0\) の 0、\(i=3\) の 1 だけ。
無限遠も分母が単元なので寄与しない。単一の固定目標なら、点と旗が異なる場合、安定には二つの質量が等しいことが必要である。

\(\omega\) を原始14乗根とすれば代数的な候補は \(s_i(\omega)/\omega^2,\ -(-1)^i\omega^{i-3}\)。
\(p\ne7\) は完全分解し、各場所で \(\omega\equiv n\bmod p^r\) となる共役を選べる。
ただし共通の有理点を全埋め込みで測ると、[SP 16483–16497](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Absolute-spectral-height-inequalities-on-the-projective-line-December-14-2026/build/main.tex#L16483-L16497) の平均に入るのは共役ごとの利得である。
例えば後者の \(i\ne3\) では非自明な7乗根のうち一致するのは六つに一つ。
他の五つの一層は \(-x/2\) で、一致した一つでも \(x/2\) 以下。
前者も非有理な目標は共役が少なくとも二つあり、有限個の共役差を割る素数以外で一致は高々半分。
一埋め込みだけを使うと、体の次数倍で正規化した式では旗費用も次数倍になる。例えば後者の単位根で標準計量なら \(6w\log2/2\)。
区間 \([1,2)\) では二層でも \(w\log2\) 以下の利得しかない。このため §5 では係数体の次数が2の別の被覆を使う。

\(7\mid F\) は \(7\mid n+1\) と同値で、このとき \(v_7(n^7+1)=v_7(n+1)+1\) より \(v_7(F)=1\)。
\(s_i(n)\equiv i\bmod7\) なので所属は一意。\(m/n^3\) は全添字で \(1\bmod7\) になり、ここは共役の分離に使わない。
(d) では \(7\nmid12\) で、指数1のため \(F\) 側の正の項には入らない。

## 4　(c) 一次元への直接の射影

**整除の確認。** \(m\equiv-(-n)^i\bmod P_i\) より \(F(n)\mid m^7+1\)。また \(n+1\mid m+1\)。
この二つの法の共通素数は 7 に限られ、重なる場合は \(7\mid m+1\) なので \(v_7(m^7+1)=v_7(m+1)+1\)。
従って \(n^7+1\mid m^7+1\)。\(1<t\le n^2-n\) から \(n<m<n^3\)。

**各座標。** (P) に \(N=x^7,D=1,\ x=n,m\) を代入する。\(P(x^7)=1\) で
\(b_{7r}=3.09+1.801(7r-3)\ge10.294r\) より
\[
 \tfrac R2\log P(x^{14}-1)>(7A+10.294 A_0)\log x-C_2. \tag{1}
\]
\(x^7+1\) と \(x^7-1\) の寄与は分離できない。二点の和を取っても共通素数の費用が二度入る。
\(-x^7\) の符号変更は二つの隣を交換するだけである。
\(g=\gcd(n,m)\) として比を取ると \(N=(m/g)^7,D=(n/g)^7\) で、
\(N-D\) は \(n^7+1\) の倍数だが、その素数が二重に現れる保証はない。さらに \(5R\log D/6\) の費用が付く。
\(N=m^7+1,D=n^7+1\) は既約化が必要である。

**整数商についての別の部分結果。** \(q=(m^7+1)/(n^7+1)\) は 2 以上の整数。
\(b=b_*\) で \(2A/R=\chi=5/3-\sqrt{5/2}\)。
[EM 14056–14105](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/The-Erdos-Mollin-Walsh-conjecture-and-gaps-in-powerful-progressions-December-14-2026/build/main.tex#L14056-L14105) で \(D=1,N=q\) とし、\(W_*/q\ge1,\ 1-2Y/R>0\) を使うと
\[
 1173\,P(q-1)P(q)P(q+1)>q^\chi . \tag{2}
\]
奇数 \(q\) のとき \(P(q-1)P(q+1)=2P(q^2-1)\) である点を含む。
H1 の端点評価から \(m>n^{47/16}\)、従って \(q>n^{217/16}/2\)。
よって \(P(q-1)P(q)P(q+1)\le n\) なら
\[
 \log_2 n<\frac{\log_2 1173+\chi}{(217/16)\chi-1}<65 .
\]
この場合も既存の連続排除で閉じる。H1 の整除だけからこの追加条件は得ていない。

## 5　(d) 今回の被覆と局所計算

(1) の不要な隣を避けるため、**EM の \(z^6-z^{-6}=2ix\) を使う段階から変更する**。
以下の新しい点に対して (P) やその \(C_2\) を流用しない。EM と SP の二つの評価を同じ局所データに適用する。

### 5.1　体、計量、旗と質量

\(K_0=\mathbb Q(\sqrt3),\ K_1=K_0(i)=\mathbb Q(\zeta)\) とし、
\[
 z^{12}=-n^7,\qquad E=K_1(z),\qquad X=[L(z)] .
\]
\(E\) は分解体で総虚 Galois、\(2\le k=[E:K_0]\le24\)。\(K_0\) は総実体で、実射影点の分解座標の比は絶対値1。
ここでは \(M=n^{7/12}>1\) なので \(X\) は \(K_0\) 上にない。EM の階数は2。
\(P_0\) は有限でユニモジュラーで、\(z\) は代数的整数。
各複素埋め込み \(\iota\) の計量を \(\|y\,\iota(P_0)^{-1}\|_2\) とすると行列式の絶対値は1で共役と整合する。
\(K_0\) への制限が同じなら \(P_0\) の二行が入れ替わるだけなので同じ計量になる。
全ての \(\tau\in\operatorname{Gal}(E/K_0)\) に対し
\[
 h(\tau X)=h_{\rm sp}=\tfrac12\log(1+n^{7/6})
      =\tfrac7{12}H+\tfrac12\log(1+n^{-7/6}),\qquad h([L(\omega)])=l .
\]
実際、同じ \(P_0\) で各共役の分解座標を測ると、\((\tau z,1)\) 又はその交換で、比の絶対値は \(M^{\pm1}\) となる。
これは [EM 13222–13237](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/The-Erdos-Mollin-Walsh-conjecture-and-gaps-in-powerful-progressions-December-14-2026/build/main.tex#L13222-L13237) の一般の点に対する仮定である。

\(p^r\parallel F(n),\ r\ge2\) の全 \(v\mid p\) だけを有効にする。このとき \(p>3\)。
\(z^{12}-1=-(n^7+1)\) で12根は相異なるから、唯一の \(\omega\in\mu_{12}\) で \(v_p(z-\omega)\ge r\)。
ここで局所的な \(v_p\) は \(v_p(p)=1\) とする。目標 \([L(\omega)]\) に原始旗基底を取れる。
実際 \(\mathcal O_{K_0}=\mathbb Z[\sqrt3]\) では二係数を最寄りの整数に丸めた差の絶対ノルムが \(3/4\) 以下なので Euclid 整域である。
\(L(\omega)\) の原始行との比例係数は局所単元。旗行列と \(P_0\) の可逆性から、局所座標 \(s\) は \(v_p(s)\ge r\)。
他の場所では \(L(z)\) の単元の成分を先にして座標旗を選ぶ。どの選択も \(v\) で固定できる。

\[
 c_v=r\log p,\quad d_v=(r-1)\log p,\quad
 t_r=\frac2{\sqrt3}\sqrt{1-r^{-2}},\quad w_v=t_r c_v,\qquad
 C_F=\sum_{\substack{p^r\parallel F(n)\\r\ge2}}r\log p .
\]
無効な場所で \(c_v=w_v=0\)。§5 以下は \(n\ge2^{50}\) で示す。小さい \(n\) は冒頭の全上限より小さい。
\(C_F\ge3H\) なら [EM 13239–13266](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/The-Erdos-Mollin-Walsh-conjecture-and-gaps-in-powerful-progressions-December-14-2026/build/main.tex#L13239-L13266) の行列式評価から
\[
 \rho\ \ge\ C_F/2-\tfrac2{\sqrt3}(h_{\rm sp}+l)>R/2
\]
が \(b=25/16,7/4,\ a=3/(8b)\) の両方で成り立つ。
実際 \(H>34,\ h_{\rm sp}<7H/12+0.001,\ l<0.35,\ R<4.1\)。
SP で追加する点の総質量は後述の \(R\) なので、全質量を一つの直線に付けたとしても半分以下に収まる。
\(C_F<3H\) の場合は §6 の式を直接確認する。

### 5.2　一次係数と損失

EM では §2.1 の局所環、SP では [SP 6071–6095](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Absolute-spectral-height-inequalities-on-the-projective-line-December-14-2026/build/main.tex#L6071-L6095)、[SP 6126–6166](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Absolute-spectral-height-inequalities-on-the-projective-line-December-14-2026/build/main.tex#L6126-L6166)、[SP 16314–16369](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Absolute-spectral-height-inequalities-on-the-projective-line-December-14-2026/build/main.tex#L16314-L16369) の
\(S_{K_0}=W(\mathcal O_{\mathbb C_p^\flat})\otimes_{\mathbb Z}\mathcal O_{K_0}\) の評価成分を使う。
両者で必要な計算を以下に記す。周波数を \(p^s u\) と書くときの整数 \(s\) と局所座標は別物なので、ここでは座標を \(y\) と書く。
\(V=\nu_v/\log p,\ g_0=V(\pi)=1/2\)（2,3）、その他は 1。評価の核は \(\xi=\pi-\langle\pi\rangle\) で生成される。
\(\langle\cdot\rangle\) は当該評価を持つ乗法的持上げ。チルダを代数的持上げとし
\(\partial y=\theta((\widetilde y-\langle y\rangle)/\xi)\) と書く。
SP の各シフトでも対応する \(\theta_\tau,\xi_\tau\) と根の列を使えば、以下の評価はシフト補正前の \(V\) で同一である。

* ある整数環内の持上げ \(Y\) を使って \(V(\theta((\widetilde y-Y)/\xi))\ge-\Delta,\ \Delta\ge0\) なら、
  他の整数環内の持上げとの差は \(\xi\) の整倍なので同じ下限を持つ。和、積、単元の逆数でもこの下限を保つ。逆数には単元の乗法的持上げを用いる。
  非分岐整元は係数環内に代数的な持上げを持つ（SP では非分岐定数の Witt 持上げ）。特に \(K_1/K_0\) は有限で非分岐である。[EM 13119–13122](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/The-Erdos-Mollin-Walsh-conjecture-and-gaps-in-powerful-progressions-December-14-2026/build/main.tex#L13119-L13122)、[EM 13484–13537](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/The-Erdos-Mollin-Walsh-conjecture-and-gaps-in-powerful-progressions-December-14-2026/build/main.tex#L13484-L13537)、[SP 6097–6125](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Absolute-spectral-height-inequalities-on-the-projective-line-December-14-2026/build/main.tex#L6097-L6125)。
* 有効な \(p\) では \(p\nmid12n\) なので \(z\) は単元で非分岐（剰余体上の単根を持ち上げる）。\(y\) も非分岐で、\(y=p^h u_0,\ h\ge r,\ u_0\) 単元と書ける。
  \(p^h-\langle p\rangle^h\) を因数分解すれば一次係数の付値は \(h-1\) 以上で、単元の寄与は \(h\) 以上。従って \(V(\partial y)\ge r-1\)。
* 無効な場所で \(a_z=V(z)=7v_p(n)/12\) と置く。 \(-n^7=\pi^h u_0,\ h g_0=12a_z\) である。
  \(\pi^h-\langle\pi\rangle^h\) の同じ展開により、\(-n^7\) の一次係数の付値は \(\max(0,12a_z-g_0)\) 以上。
  ここで持上げを \(\langle z\rangle^{12}\) に替えてもよい。二つの乗法的持上げの比は評価 1 の単元で、その差の一次係数の付値は \(12a_z\) 以上だからである。
  \(\widetilde z^{12}=-n^7\) を \(\xi^2\) まで展開し \(12z^{11}\) で割ると
  \[
     V(\partial z)\ \ge\ \max(0,12a_z-g_0)-11a_z-v_p(12).
  \]
  \(p>3\) では \(p\parallel n\) のときだけ \(-5/12\) まで下がり得る。
  \(p=2,3\) で \(p\mid n\) なら \(a_z\ge7/12>g_0\)、\(p\nmid n\) なら \(a_z=0\)。
  従って無効な場所では下表の \(d_v=-\Delta_p\log p\) で十分である。
  \(L(z)\) は非分岐係数の一次式で、座標を取る分母は単元なので同じ評価が移る。

| \(p\) | 2 | 3 | \(p>3,\ p\parallel n\) | その他の無効な場所 |
|---|---:|---:|---:|---:|
| \(\Delta_p\) | 2 | 1 | \(5/12\) | 0 |

従って損失の和は \(R(\log12+\frac5{12}\log P')\) 以下。
全ての埋め込みで同じ議論ができる。例えば \(p=7\) も \(7\parallel n\) ならこの損失の側にあり、\(7\mid n+1\) なら損失ゼロである。

### 5.3　積分と EM 単独での評価

\(q_r=1-1/r\) とする。\(ab=3/8\)、\(q_r/t_r,(2-q_r)/t_r\in[1/2,3/2]\subset[a,b]\) より
\[
 \int_a^b\min(t_r,q_r/u,2/u-t_r)\frac{du}u-t_r\log2
 =t_r\log\frac{4q_r(2-q_r)}{3t_r^2}+2t_r-\frac2b=J_r .
\]
[EM 13405–13422](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/The-Erdos-Mollin-Walsh-conjecture-and-gaps-in-powerful-progressions-December-14-2026/build/main.tex#L13405-L13422) の三つの区間の積分であり、今回の \(b\) でも直接成り立つ。
以下、\(S_b=\sum_{p^r\parallel F(n),\,r\ge2}rJ_r\log p\) とする。
\(b=25/16\) の場合は \(\Theta=-0.9158\) を取れる。§5.1 の安定な場合、局所データは代表に依存せず、
任意の整数代表に (EM) を適用できる。[EM 13276–13372](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/The-Erdos-Mollin-Walsh-conjecture-and-gaps-in-powerful-progressions-December-14-2026/build/main.tex#L13276-L13372) の `A:frame` に \(\epsilon=2/M\le1/2\) を入れ、
\(\log(k/2)\le\log12,\ 2D_{K_0}=\log12,\ \sum n_vw_v\le(2/\sqrt3)6H\) を使うと
\[
 S_b\le R\left(\tfrac76H+\tfrac5{12}\log P'+3\log12+B+4\Theta+
       \log(1+n^{-7/6})\right)+\frac{48H}{\sqrt3\,M}. \tag{3}
\]
ここでは \(\log F<6H\) を使った。\(U_4=1\) なら \(C_F=\log F>3H\) であり、
\(S_b\ge J_4(6H-1/n)\)。\(H\ge50\log2\) で最後の誤差は \(0.001\) 未満（\(H\exp(-7H/12)\) は減少）。
従って \((6J_4-19R/12)H<19.99\)、\(n<2^{190}\)。ここまでが EM だけに依存する評価である。

## 6　SP の代数的な旗を使った上限の証明

### 6.1　使う定理と埋め込み

使う原稿の命題は [SP 16157–16209](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Absolute-spectral-height-inequalities-on-the-projective-line-December-14-2026/build/main.tex#L16157-L16209)、[SP 16222–16284](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Absolute-spectral-height-inequalities-on-the-projective-line-December-14-2026/build/main.tex#L16222-L16284) の `thm:V` と [SP 16292–16381](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Absolute-spectral-height-inequalities-on-the-projective-line-December-14-2026/build/main.tex#L16292-L16381) の `lem:V-base`。
前者は埋め込みごとに共役と整合する行列式1の Hermite 計量を許す。
**実計量を一つに固定する** [SP 16859–16883](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Absolute-spectral-height-inequalities-on-the-projective-line-December-14-2026/build/main.tex#L16859-L16883) の `thm:V-relative` を、埋め込みで変わる \(P_0^{-1}\) に適用することはしない。

\(\mathcal G=\operatorname{Gal}(E/\mathbb Q)\)、\(G_0=\operatorname{Gal}(E/K_0)\)。
各 \(g\in G_0\) に次数 \(a_g=2\mathbf1_{[a,b]}\)、高さと安定性のための直線 \(\Lambda_g=g^{-1}X\) を置く。
評価される点は \(g\Lambda_g=X\)。他の \(g\) は次数ゼロ。
複素共役は \(K_0\) を固定するので、全ての \(g\mapsto cg\) で台と次数が保たれる。
従って包絡関数 \(b_g=a_g\) が許され、各片を単独のクラスにできる。[SP 15602–15612](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Absolute-spectral-height-inequalities-on-the-projective-line-December-14-2026/build/main.tex#L15602-L15612)。
旗に質量 \(n_vw_v\)、\(\Lambda_g\) に \(e^{-1}\int a_g\,dR\) を置くと点の総質量は \(k\cdot2R/e=R\)。
\(C_F\ge3H\) なら §5.1 により安定である。

ここで `thm:V` は
\[
 \sum_v n_v(G_v^E-w_v h(\alpha_v))
 \le \frac1e\sum_g\int a_g h(\Lambda_g)\,dR+\frac1{2e}A_{*,\mathbf b}(\mathbf a)
\]
を主張する。右辺第一項は \(Rh_{\rm sp}\)。全体を **2倍** して係数体の二つの埋め込みの平均を外す。
\(u_+=1/a,\ u_-=1/b,\ R=u_+-u_-,\ f_1(x)=x\log x\) と置く。
2倍後の無限素点の二次形式は
\[
 \begin{aligned}
 C_\infty={}& f_1(u_+)-f_1(u_-)-f_1(R)-\Gamma_0 R\\
 &+\tfrac12\{f_1(2u_+)+f_1(2u_-)-2f_1(u_++u_-)\}.
 \end{aligned} \tag{4}
\]
実際、各有効な \(g\) の対角項は第1行の2倍。各複素埋め込みで \(g,cg\) は有効な無順序対を \(k/2\) 個作る。
別クラスなので各対に正符号で \(2\int_{[u_-,u_+]^2}ds\,dt/(s+t)\) が入る。
共通の係数 \(1/e=1/(2k)\) を掛けると第2行を得る。
[SP 3253–3278](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Absolute-spectral-height-inequalities-on-the-projective-line-December-14-2026/build/main.tex#L3253-L3278)、[SP 12086–12098](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Absolute-spectral-height-inequalities-on-the-projective-line-December-14-2026/build/main.tex#L12086-L12098)、[SP 16245–16265](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Absolute-spectral-height-inequalities-on-the-projective-line-December-14-2026/build/main.tex#L16245-L16265)、[SP 16681–16696](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Absolute-spectral-height-inequalities-on-the-projective-line-December-14-2026/build/main.tex#L16681-L16696)。負の反射項は仮定しない。

### 6.2　有限素点で差し引く項

旗は \(K_0\) 上で、次数と評価点が \(g|_{K_0}\) だけで決まるので `lem:V-base` の引戻し条件が成り立つ。
その結論は \(G_v^E=G_v^{K_0}\)。[SP 16350–16381](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Absolute-spectral-height-inequalities-on-the-projective-line-December-14-2026/build/main.tex#L16350-L16381) の定義により
\[
 2G_v^{K_0}=V_v^{K_0}-\tfrac12 C_v^{K_0}-R\,\delta_{v,\mathrm{id}},
 \qquad \sum_v n_v\delta_{v,\mathrm{id}}=\tfrac12\log12 .
\]
\(V_v^{K_0}\) は各層の最小付値を \(p^{-s}\) 倍し基礎区間で積分した和、\(C_v^{K_0}\) は異なる周波数間の接触項、
\(\delta_{v,\mathrm{id}}\) は \(K_0\) の対応する局所拡大の different の付値である。
次数2の二乗が \(4\) で、different に掛かる \(1/4\) と相殺する。[SP 16828–16837](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Absolute-spectral-height-inequalities-on-the-projective-line-December-14-2026/build/main.tex#L16828-L16837)。

**局所下界の移し方。** 他の周波数の先行条件を外すと入力集合が広がるので、単独の二層の和を足せば \(V_v^{K_0}\) の下界になる。
[SP 1137–1195](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Absolute-spectral-height-inequalities-on-the-projective-line-December-14-2026/build/main.tex#L1137-L1195) は有理旗の記述なので、ここで必要な係数環での計算も記す。
周波数 \(z_0=p^s u\)、\(x=z_0w_v\) で、旗座標の行の定数部分は付値 \(x/2,V_1-x/2\) の二つの乗法的持上げで、\(V_1=\nu_v(y)\)。
値群内のシフトで \(r_0=\min(x/2,V_1-x/2)\) を選ぶ。
大きい側を小さい側で割った比が整数環に入るので列消去できる。
最初の出力をゼロにすると、選択列の係数は評価核 \((\xi_\tau)\) に入る。次の層で選択列の付値は再び \(r_0\)、
他列は \(\nu_v(\partial y)-r_0\)（第二列を選択した場合は消去比の付値 \(x-V_1\) が入る）。
従って和は \(\min(x,2V_1-x,\nu_v(\partial y))\)。
この計算では §5.2 の核と乗法的持上げの可除性しか使わない。実シフトには連続性で移す。
\(p^{-s}dR(u)=dR(p^su)\) より積分は \(\Psi_v\) 以上となる。
よって旗費用 \(2w_v l=w_v\log2\) を引いた和は \(S_b-R(\log12+\frac5{12}\log P')\) 以上である。

**接触項。** [SP 6126–6136](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Absolute-spectral-height-inequalities-on-the-projective-line-December-14-2026/build/main.tex#L6126-L6136)、[SP 6180–6189](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Absolute-spectral-height-inequalities-on-the-projective-line-December-14-2026/build/main.tex#L6180-L6189)、[SP 7550–7566](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Absolute-spectral-height-inequalities-on-the-projective-line-December-14-2026/build/main.tex#L7550-L7566)、[SP 16324–16339](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Absolute-spectral-height-inequalities-on-the-projective-line-December-14-2026/build/main.tex#L16324-L16339)。
\(K_0\) の恒等埋め込み一つなので同シフトの対はない。\(s<s+j\) で同一成分なら
接触は \(p^{-s-j}(\log p)/e_p\)、別成分ならゼロ。\(e_p\) は \(K_0\) での分岐指数。
二つの次数の積が4で、積分した各無順序対の \(C_v^{K_0}/2\) への寄与は、同じ差 \(j\) について足すと
\(2(\log p)(u_+/p^j-u_-)_+/e_p\) 以下。
両区間とも \(b/a<9\) で、5 と 7 は \(X^2-3\) が既約なので惰性次数2。
この二素数では \(j=1\) だけがあり得るが、剰余体埋め込みが Frobenius で変わるため別成分となる。
2 と 3 は \(e_p=2\)。従って
\[
 \tfrac12\sum_v n_v C_v^{K_0}\le
 K_b=\sum_{p=2,3}\log p\sum_{j\ge1}(u_+/p^j-u_-)_+ . \tag{5}
\]

### 6.3　合計と閾値

以上を足すと
\[
 \boxed{ S_b\le R\left(\tfrac76 H+\tfrac5{12}\log P'+\log(1+n^{-7/6})\right)
             + C_b,\qquad
 C_b=\tfrac32R\log12+C_\infty+K_b. } \tag{6}
\]
\(\tfrac32\log12\) のうち \(\log12\) は 2,3 の一次係数、残りが different である。
\(C_F<3H\) のときも \(S_b\le(4/\sqrt3-2/b)3H<(7R/6)H\) なので (6) は成立する。
この場合の (3) も同様。両式とも補助パラメータの極限を取った後の定理を使い、候補ごとの桁数やテンソル積の回数を選ぶ必要はない。

| \(b\) | \(R\) | \(C_\infty\) の近似 | \(K_b\) の近似 | \(C_b\) の上界 |
|---|---:|---:|---:|---:|
| \(7/4\) | \(86/21\) | \(-6.330\) | \(2.7233\) | \(11.66\) |
| \(25/16\) | \(529/150\) | \(-5.284\) | \(2.1016\) | \(9.963\) |

\(J_r\) は増加する。\(S_b\ge J_j(\log F-\log U_j)\) と
\(\log F>6H-1/n\) を使う。\(R\log(1+n^{-7/6})+J_j/n<0.001\) なので
\[
 (6J_j-7R/6)H < J_j\log U_j+\tfrac{5R}{12}\log P'+C_b^+,\qquad
 C_{7/4}^+=11.67,\quad C_{25/16}^+=9.97 . \tag{7}
\]
\(j=2,\ b=7/4\) では \(5R/(12J_2)<2\)、\(j=3,\ b=25/16\) では \(5R/(12J_3)<5/3\)。
そこで最初の二行は右辺の対数二項をそれぞれ \(J_2 H/4,\ 5J_3 H/4\) で抑える。
残りは \(P'\le n\) でよい。右辺の \(H\) の項を左に移した係数を \(\sigma\) とすると、順に
\[
 \sigma>0.15079,\ 0.14784,\ 0.12264,\ 0.15251,\ 0.12829 .
\]
\(H<C_b^+/\sigma\) から冒頭の表を得る。
例えば \(U_4=1\) では \(J_4=\sqrt5-32/25\) で
\(6J_4-19R/12>0.15251\)、\(9.97/(0.15251\log2)<95\)。
数値は下の有理数検算で上向き、下向きを確認した。

逆に \(F(n)\) が平方自由なら \(S_b=0\) で (6) は何も制限しない。
(2) も \(P(q)\) が既に大きければ弱い。これらの上限は、素因数の指数が小さい場合を別の方法で排除する必要を残す。

## 7　元の予想と例外曲線

(1)、(2)、(6) は整数の \(t\) がない元の予想でも成立する。ただし (2) からの \(2^{65}\) は H1 の端点評価を使用した。
[六直線の命題](joint-radical/SixLines.lean)では、二座標の高さの和に対し、共通の素数を一回に切り詰めることが重要である。
別々の射影直線の (1) を足してもその節約は得られず、商では新たに \(q\pm1\) が生じる。
今回の照合では全入力の明示的上限も、`intermediate_on_curve` の \(Q\) の次数・係数の上界も得られない。
[固定曲線の分類を有限個の次数にする条件](A066023-curve-uniform-audit.md)は未達である。

## 8　依存関係と検査の限界

直接使った命題と、主定理の証明に入る主要な比較定理を区別する。リンクは証明箇所を含む範囲を示す。
原稿の主定理を仮定するところで依存を切っており、その内部の全補題の正しさを保証しない。

| 用途 | 原稿の命題 | 証明箇所 |
|---|---|---|
| 冒頭の表、(6) | SP `thm:V`、`lem:V-base` | [SP 16498–16651](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Absolute-spectral-height-inequalities-on-the-projective-line-December-14-2026/build/main.tex#L16498-L16651)、[SP 16383–16481](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Absolute-spectral-height-inequalities-on-the-projective-line-December-14-2026/build/main.tex#L16383-L16481) |
| その局所計算 | SP の成分・核・接触、`lem:E1layers` の列消去 | [SP 6097–6198](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Absolute-spectral-height-inequalities-on-the-projective-line-December-14-2026/build/main.tex#L6097-L6198)、[SP 1154–1195](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Absolute-spectral-height-inequalities-on-the-projective-line-December-14-2026/build/main.tex#L1154-L1195)。係数体での二層の導出は §5.2、§6.2 |
| 両方の被覆評価 | EM の分解座標、`A:wedge`、`A:optimal` の積分 | [EM 13088–13122](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/The-Erdos-Mollin-Walsh-conjecture-and-gaps-in-powerful-progressions-December-14-2026/build/main.tex#L13088-L13122)、[EM 13239–13266](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/The-Erdos-Mollin-Walsh-conjecture-and-gaps-in-powerful-progressions-December-14-2026/build/main.tex#L13239-L13266)、[EM 13395–13422](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/The-Erdos-Mollin-Walsh-conjecture-and-gaps-in-powerful-progressions-December-14-2026/build/main.tex#L13395-L13422)。新しい点の体、区間、局所評価は §5 |
| EM だけでの (3) | `A:spectral`、`A:frame`、`L:prism`、`A:transfer` | [EM 12319–12956](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/The-Erdos-Mollin-Walsh-conjecture-and-gaps-in-powerful-progressions-December-14-2026/build/main.tex#L12319-L12956)、[EM 13301–13372](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/The-Erdos-Mollin-Walsh-conjecture-and-gaps-in-powerful-progressions-December-14-2026/build/main.tex#L13301-L13372)、[EM 957–1081](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/The-Erdos-Mollin-Walsh-conjecture-and-gaps-in-powerful-progressions-December-14-2026/build/main.tex#L957-L1081)、[EM 13519–13537](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/The-Erdos-Mollin-Walsh-conjecture-and-gaps-in-powerful-progressions-December-14-2026/build/main.tex#L13519-L13537) |
| (1)、(2)、原稿の例 | EM `A:progression`、`A:simple`、`A:cut` | [EM 13973–14005](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/The-Erdos-Mollin-Walsh-conjecture-and-gaps-in-powerful-progressions-December-14-2026/build/main.tex#L13973-L14005)、[EM 14067–14105](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/The-Erdos-Mollin-Walsh-conjecture-and-gaps-in-powerful-progressions-December-14-2026/build/main.tex#L14067-L14105)、[EM 14007–14028](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/The-Erdos-Mollin-Walsh-conjecture-and-gaps-in-powerful-progressions-December-14-2026/build/main.tex#L14007-L14028)。有限探索の結論は使わない |
| (P) の内部 | `A:descent`、有効・無効な素点、`A:contradict` | [EM 13138–13184](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/The-Erdos-Mollin-Walsh-conjecture-and-gaps-in-powerful-progressions-December-14-2026/build/main.tex#L13138-L13184)、[EM 13539–13774](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/The-Erdos-Mollin-Walsh-conjecture-and-gaps-in-powerful-progressions-December-14-2026/build/main.tex#L13539-L13774)、[EM 13844–13971](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/The-Erdos-Mollin-Walsh-conjecture-and-gaps-in-powerful-progressions-December-14-2026/build/main.tex#L13844-L13971) |
| (a) の監査 | SP `thm:E`、`thm:W-metric`、`thm:W-stability`、`prop:W-balance` | [SP 13748–16136](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Absolute-spectral-height-inequalities-on-the-projective-line-December-14-2026/build/main.tex#L13748-L16136)、[SP 1344–1438](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Absolute-spectral-height-inequalities-on-the-projective-line-December-14-2026/build/main.tex#L1344-L1438)、[SP 1597–1636](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Absolute-spectral-height-inequalities-on-the-projective-line-December-14-2026/build/main.tex#L1597-L1636)、[SP 1647–1686](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Absolute-spectral-height-inequalities-on-the-projective-line-December-14-2026/build/main.tex#L1647-L1686) |

* EM の比較の主要部分は窓の積公式、局所の重なり、置換、エントロピー評価である。
  [EM 3538–5145](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/The-Erdos-Mollin-Walsh-conjecture-and-gaps-in-powerful-progressions-December-14-2026/build/main.tex#L3538-L5145)、[EM 7768–8111](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/The-Erdos-Mollin-Walsh-conjecture-and-gaps-in-powerful-progressions-December-14-2026/build/main.tex#L7768-L8111)、[EM 8837–8918](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/The-Erdos-Mollin-Walsh-conjecture-and-gaps-in-powerful-progressions-December-14-2026/build/main.tex#L8837-L8918)、[EM 11094–12318](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/The-Erdos-Mollin-Walsh-conjecture-and-gaps-in-powerful-progressions-December-14-2026/build/main.tex#L11094-L12318) から [EM 12341–12406](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/The-Erdos-Mollin-Walsh-conjecture-and-gaps-in-powerful-progressions-December-14-2026/build/main.tex#L12341-L12406) を経て [EM 12929–12951](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/The-Erdos-Mollin-Walsh-conjecture-and-gaps-in-powerful-progressions-December-14-2026/build/main.tex#L12929-L12951) に至る。
* SP の比較、局所ジェット、較正、体積評価の証明は [SP 5768–5903](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Absolute-spectral-height-inequalities-on-the-projective-line-December-14-2026/build/main.tex#L5768-L5903)、[SP 6969–7495](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Absolute-spectral-height-inequalities-on-the-projective-line-December-14-2026/build/main.tex#L6969-L7495)、[SP 11681–11892](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Absolute-spectral-height-inequalities-on-the-projective-line-December-14-2026/build/main.tex#L11681-L11892)、[SP 13571–13747](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Absolute-spectral-height-inequalities-on-the-projective-line-December-14-2026/build/main.tex#L13571-L13747)。
  SP の `thm:V` はこれらの構成を用いる。§6 の上限に EM の等差数列定理や探索の正しさは要らない。
* 基礎の参照関係は [EM 2086–2126](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/The-Erdos-Mollin-Walsh-conjecture-and-gaps-in-powerful-progressions-December-14-2026/build/main.tex#L2086-L2126) の同時比較、SA `thm:A3` の証明 [SA 704–817](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Simultaneous-adelic-comparison-and-arithmetic-tensor-geometry-December-14-2026/build/main.tex#L704-L817)、
  AD `thm:Aprices` の証明 [AD 504–1906](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Adelic-comparison-for-tensors-and-Hodge-filtrations-December-11-2026/build/main.tex#L504-L1906)、その中で使う AT の Gaussian cut formula の証明 [AT 7341–7384](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Arithmetic-tensor-geometry-December-11-2026/build/main.tex#L7341-L7384)。
  同じラベル `thm:A3` が AT では別の命題を指す。分野全体の外部参照の再証明は行っていない。

## 9　数値検算

Python 3.11 以上の標準ライブラリのみを使う。リポジトリ直下で次を実行すると、この文書末尾の検算だけを実行する。
取得原稿のコードやビルドは実行しない。

```sh
sed -n '/^```python$/,/^```$/p' proofs/A066023-three-block-spectral-audit.md | sed '1d;$d' | python3 -I -
```

\(\log x\) は \(1\le x\le2\) に還元し、\(z=(x-1)/(x+1)\) の奇数次級数を49次で止めて幾何級数で余りを囲む。
\(\pi\) には Machin の公式と交代級数、\(\gamma\) には原稿と同じ調和和の台形下界を使う。
\(\psi\) は減少するので、区間比の下端を使う。EM の両行の \(C_2\) は [EM 13809–13841](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/The-Erdos-Mollin-Walsh-conjecture-and-gaps-in-powerful-progressions-December-14-2026/build/main.tex#L13809-L13841) の \(C(\delta)\) と \(\lambda_2\) から検算する。
検査対象は EM の定数表の丸め、(2) の閾値、(3) と (6) の定数、(7) からの5個の上限で、スペクトル定理自体の検証は含まない。
出力は冒頭の表の順に `2 112 OK`、`3 98 OK`、`4 118 OK`、`4 95 OK`、`5 113 OK` となる。

```python
from fractions import Fraction as Q
from math import isqrt

scale = 10**20

def root(x):
    """Return rational endpoints for a nonnegative square root."""
    t = Q(isqrt(int(x * scale**2)), scale)
    return t, t + Q(1, scale)

def series(x):
    z = (x - 1) / (x + 1)
    assert 0 <= z <= Q(1, 3)
    s = 2 * sum(z**j / j for j in range(1, 50, 2))
    return s, s + 2*z**51 / (51*(1-z*z))

def log_bounds(x):
    x = Q(x)
    assert x > 0
    if x < 1:
        l, h = log_bounds(1 / x)
        return -h, -l
    k = 0
    while x > 2:
        x /= 2
        k += 1
    l, h = series(x)
    a, b = series(Q(2))
    return (Q(int((l + k*a)*scale), scale),
            Q(int((h + k*b)*scale) + 1, scale))

def lo(x):
    return log_bounds(x)[0]

def hi(x):
    return log_bounds(x)[1]

def atan_sum(q, n):
    return sum(Q((-1)**j, (2*j+1)*q**(2*j+1)) for j in range(n))

assert root(Q(0))[0] == 0 and root(Q(4))[0] == 2
assert lo(1) == 0 and lo(8) <= 3*hi(2) and hi(8) >= 3*lo(2)
assert lo(Q(1, 2)) == -hi(2)
pi0, gamma0 = Q("3.14159"), Q("0.57720")
assert 16*atan_sum(5, 8)-4*atan_sum(239, 3) > pi0
assert sum(Q(1, j) for j in range(1, 101))-hi(100)-Q(1, 200) > gamma0

def theta_upper(t):
    return ((t*(1-gamma0+hi(t/(t-1)))+hi(t-1))/(2*(t-1))
            - (lo(2*pi0)+1)/2)

# EM, both rows, in column order.
s, t = root(Q(3))
x, y = root(Q(5, 8))
A0 = 2-2/t-(8*s/3-1/s)/6  # upper bound
for bl, bh, theta, cells in [
    (s, t, "-0.962", "12.823642 15.625 14.22431 13.1952 13.3491"),
    (1+x, 1+y, "-0.9752", "13.436237 16.35881 14.89752 13.8339 13.9872")
]:
    assert theta_upper(8*bl**2/3) < Q(theta)
    R, Y = 8*bh/3-1/bh, 2-2/bh
    Jinf = 4/t-2/bl  # lower bound
    base = R*(hi(72)+hi(8*bh**2/3)+4*Q(theta)+hi(2)/6
              + hi(3)/2+Q("0.00009"))
    losses = [0, R, R/2, 2*Y-Jinf, 3*Y+Q("3.09")*A0-2*Jinf]
    for loss, cell in zip(losses, cells.split()):
        assert 0 <= loss and base + loss*hi(2) < Q(cell)

rmin = 8*(1+x)/3-1/(1+x)
assert 2*Q("16.35881") < rmin*lo(2345)
assert 2*Q("14.89752") < rmin*lo(Q(2345, 2))
chi = Q(5, 3)-root(Q(5, 2))[1]
assert 65*(Q(217, 16)*chi-1)*lo(2) > hi(1173)+chi*hi(2)

def j_lower(j, b):
    return 4*root((1-Q(1, j*j))/3)[0]-2/b

def check_interval(b, cap, rows):
    a = 3/(8*b)
    u, v = 1/a, 1/b
    R = u-v
    assert a < Q(1, 2) and b > Q(3, 2) and b/a < 9
    assert 3*(4/s-2/b) < 7*R/6
    c = (u*hi(u)-v*lo(v)-R*lo(R)-R*(gamma0+lo(2*pi0))
         + u*hi(2*u)+v*hi(2*v)-(u+v)*lo(u+v))
    contact = sum(hi(p)*max(0, u/p**j-v)
                  for p in (2, 3) for j in range(1, 4))
    total = 3*R*hi(12)/2+c+contact
    assert total < Q(cap) and Q(cap)+Q("0.001") < rows[0][-1]
    if b == Q(25, 16):
        assert theta_upper(b/a) < Q("-0.9158")
        em = R*(3*hi(12)+hi(b/a)-4*Q("0.9158"))
        assert 48*50*hi(2)/s/2**29 < Q("0.001")
        assert em + Q("0.002") < Q("19.99")
        assert Q("19.99") < (6*j_lower(4, b)-19*R/12)*190*lo(2)
    for j, power, weight, exponent, floor, cplus in rows:
        J = j_lower(j, b)
        if weight:
            assert weight*J > 5*R/12
        slope = (6-power)*J-7*R/6-(0 if weight else 5*R/12)
        assert slope > Q(floor) and Q(floor)*exponent*lo(2) > cplus
        print(j, exponent, "OK")

check_interval(Q(7, 4), "11.66", [
    (2, Q(1, 4), 2, 112, "0.15079", Q("11.67")),
])
check_interval(Q(25, 16), "9.963", [
    (3, Q(5, 4), Q(5, 3), 98, "0.14784", Q("9.97")),
    (4, Q(1, 32), 0, 118, "0.12264", Q("9.97")),
    (4, 0, 0, 95, "0.15251", Q("9.97")),
    (5, Q(3, 16), 0, 113, "0.12829", Q("9.97")),
])
```

