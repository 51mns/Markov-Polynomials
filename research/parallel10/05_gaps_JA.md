# 大きな連分数間隔：固定剰余と希薄な切替え

固定基準は `294154e8` の `fibonacci/REPORT_JA.md` と
`jacobi/GAP_JA.md`。以下はその固定コピーから独立に導いた証明候補であり、
Lean 形式化・外部査読はしていない。固定した深さを列挙する議論ではない。

## 1. 結果と量化

正整数 (r) と (0<\varepsilon<1/2) を固定する。

\[
 D\longrightarrow\infty,\quad (D,r)=1,\quad
 a=QD+r,
 \quad b=a+D,\quad
 \varepsilon D\le m\le(1-\varepsilon)D.
\]

(Q\ge1) は固定しない。(s=rm\bmod D\in\{1,\ldots,D-1\}) とし、
\[
 h=s+nD,\qquad
 \frac{n}{\log D}\longrightarrow\infty,
 \qquad \frac nD\longrightarrow0,
 \qquad h+D<a.
 \tag{1}
\]
このとき十分先で、高さ (h) の係数について元の三主方向すべての
厳密な対数凹性が成立する。非自明なのは対角方向
\[
 C_h^2>C_{h-D}C_{h+D}.
 \tag{2}
\]
横・縦方向は下側の高さが負になるので従う。
各定数は (r,\varepsilon) だけに依存する。
同じ証明を定数で述べるなら、ある
(C_{r,\varepsilon},\delta_{r,\varepsilon}>0,D_0) があり、
(D\ge D_0, C_{r,\varepsilon}\log D\le n\le\delta_{r,\varepsilon}D)
と他の条件から結論が従う。数値定数はここでは求めていない。

これは全剰余の定理ではない。一方 (r) を一つ固定すれば、
分子・分母・深さ・(Q) に上限はない。特に `jacobi/GAP_JA.md` に残る
\[
 r=2,\quad n=\lfloor\sqrt D\rfloor,\quad
 Q=4(n+1),\quad m=(D-1)/2
 \tag{3}
\]
を含む。この列では旧評価の間隔比 (R\asymp D^{1/4}) が発散する。

## 2. 有限個の挿入を除いて同一行列になる厳密な式

`global_attack/STRIP_JA.md` の占有数表示を使う。
\[
 \epsilon_j=\left\lceil\frac{(j+1)r}{D}\right\rceil
             -\left\lceil\frac{jr}{D}\right\rceil,
 \qquad 0\le j<D.
\]
(D>r) なら (\epsilon_j\in\{0,1\})、1 はちょうど (r) 個である。
その位置は (j_k=\lfloor kD/r\rfloor (0\le k<r))。
二値列 (x=(x_0,\ldots,x_{D-1})) に対し、占有数を (m)、切替え数を (p)、
(1\to0) の数を (N_{10}) とすると、帯分子の指数は
\[
 q(x)=\left\lfloor\frac{rm}{D}\right\rfloor
          +N_{10}-\sum_j\epsilon_jx_j.
 \tag{4}
\]
実際 (N_{10}=m-x_{D-1}-\sum_{j=1}^{D-1}x_{j-1}x_j) を帯の指数式に代入すればよい。

(t) を高さの商の変数、(y) を占有数の変数として
\[
 Y=\frac{y}{(1-t)^2},\quad
 M=\begin{pmatrix}1&2Y\\2t&Y(1+t)^2\end{pmatrix},\quad
 E=\operatorname{diag}(t,1).
\]
初期行は ((t,Y(1+t)))、終端列は ((1,1+t)^{\mathsf T}) とする。
通常の位置は (M)、(j>0) で (\epsilon_j=1) の位置は (ME) を使い、
得た正係数母関数を (\mathcal Z(y,t)) とする。初期の (t) と (r-1) 個の
(E) は、(4) の負指数を (t^r) で払ったもの。従って厳密に
\[
 C_{s+nD}=[y^m t^\nu]\mathcal Z(y,t),\qquad
 \nu=n+r-\left\lfloor rm/D\right\rfloor=n+O_r(1),
 \tag{5}
\]
が (s+nD<a) で成立する。(y,t) の係数は非負である。

次の対角相似変換が重要になる。
\[
 A=y\left(\frac{1+t}{1-t}\right)^2,
 \quad c=\frac{2\sqrt t}{1+t},\quad
 S=\operatorname{diag}\left(1,\sqrt{t/Y}\right),
 \quad B=S^{-1}MS
   =\begin{pmatrix}1&c\sqrt A\\c\sqrt A&A\end{pmatrix}.
\]
両端の相似因子は相殺され、(v=(\sqrt t,\sqrt A)) と置くと
\[
 \mathcal Z=v B^{\ell_0}E B^{\ell_1}E\cdots E B^{\ell_{r-1}}v^{\mathsf T},
 \qquad \sum\ell_j=D-1,
 \qquad \ell_j=D/r+O_r(1).
 \tag{6}
\]
これは近似ではない。(r=1) なら挿入なしである。

## 3. 鞍点の存在と正しい小パラメータ

(\sigma=\tfrac12\log A) とする。(B) の大きい固有値は
\[
 \lambda_+=e^\sigma\bigl(\cosh\sigma+
             \sqrt{\sinh^2\sigma+c^2}\bigr).
 \tag{7}
\]
(c\to0, \sigma=\alpha c)、(\alpha) が有界な範囲では
\[
 \log\lambda_+=c\bigl(\alpha+\sqrt{1+\alpha^2}\bigr)+O(c^2).
 \tag{8}
\]
固有射影とその逆変換は有界で、正の主固有ベクトルの両成分は一様に正。
副固有値との比は (1-\Theta(c))。各 (\ell_j\asymp D) なので、
(Dc\to\infty) では (6) の各べき乗を主射影に置き換えた相対誤差は
(O_r(e^{-\kappa Dc}))。挿入 (E\to\operatorname{diag}(0,1)) と
(v\to(0,1)) の主射影への内積も一様に正である。従って
\[
 \log\mathcal Z=(D-1)\log\lambda_+ + O_r(1).
 \tag{9}
\]
この評価は、以下で使う縮尺の複素近傍で正則で、固定階数の導関数にも成立する。
具体的には (y\mapsto ye^{cz_1},,t\mapsto te^{z_2}) の小さい固定複素円板で
根号の枝と固有値の比を一様に選べる。

(\xi=m/D\in[\varepsilon,1-\varepsilon])、(c=(n/D)w)、
(\sigma=\alpha c) とする。目的関数
\[
 \Psi=\log\mathcal Z-m\log y-\nu\log t
\]
からパラメータによらない定数を引いて (n) で割ると、コンパクト集合上で
(C^2) 一様に
\[
 \Psi/n\longrightarrow
 w\{\sqrt{1+\alpha^2}+(1-2\xi)\alpha\}-2\log w.
 \tag{10}
\]
誤差とその二階までの導関数は (O(n/D+1/n))。ここでは
(\log t=2\log c-2\log2+O(c^2))、(\nu=n+O_r(1)) を使った。
右辺は内部に非退化な最小点
\[
 \alpha_0=\frac{2\xi-1}{2\sqrt{\xi(1-\xi)}},\qquad
 w_0=\frac1{\sqrt{\xi(1-\xi)}}
 \tag{11}
\]
を持ち、Hessian の下界は (\varepsilon) に一様。
小さい固定近傍の境界では最小点より値が大きいので、(10) の一様性から
真の目的関数も内部に最小点を持つ。そこで二つの平均条件が成立する。
目的関数は元の ((\log y,\log t)) で凸であり、後述の格子張りから厳密凸。
従ってこの鞍点は一意で、
\[
 c\asymp n/D,\qquad \log A=O(c),\qquad
 \mathbb EM=m,quad\mathbb EV=\nu.
 \tag{12}
\]

縮尺付き変数は ((cM,V))。固定複素近傍で (9) を微分すると、
その全ての固定階数の累積量は (O(n))。共分散の下界も直接確認できる。
先頭の圧力は、摂動 (z=(z_1,z_2)) に対し
\[
 Dc\left[\alpha+z_1/2+
          \sqrt{(\alpha+z_1/2)^2+e^{z_2}}\right].
\]
根号の Hessian は
\[
 \frac1{4(1+\alpha^2)^{3/2}}
 \begin{pmatrix}1&-\alpha\\-\alpha&2\alpha^2+1\end{pmatrix},
 \qquad\det=\frac1{16(1+\alpha^2)^2}>0.
\]
よって (\Sigma=\operatorname{Cov}(cM,V)) には
\[
 \kappa n I\preceq\Sigma\preceq K n I
 \tag{13}
\]
が成立する。

## 4. 全トーラスの位相抑制と格子の副ピーク

(K_0=\lceil1/c\rceil) とする。実軸で (S^{-1}M^{K_0}S=B^{K_0}) の
全成分は正の定数の間にある。実際 (7) と (K_0c\asymp1)、
(\sigma/c) の有界性から従う。全成分の上界は、行列ノルムが
(1+O(c)) であることからも従う。

長さ (3K_0) の通常ブロックを任意の始終状態で条件付ける。
左右 (K_0) の接続部分を使って、中央 (K_0) の始終状態を 0,0 に
固定する事象は確率が一様に正である。この中央部分で次を比較する。

* 全て0：増分 ((M,V)=(0,0))、条件付き確率は一様に正。
* 一度 (0\to1\) と一度 (1\to0)：1区間の長さを (l) とすれば
  増分は ((l,1))。各 (K_0/4\le l\le K_0/2) には
  (K_0-l\) 通りあり、各経路の最低項の重みは (4ty^l)。

核 ((1-t)^{-2}) 等では最低項を選ぶ。
(t\asymp c^2, y=e^{O(c)}, K_0\asymp1/c) より、各長さ (l) の
経路集合の確率は少なくとも (\kappa/K_0)。分母となる全ブロック重みは
一様有界である。係数核の残りの経路を捨ててもこの下界は失われない。

したがって条件付き特性関数の絶対値には、同一の両端を持つ経路対の
位相差公式から少なくとも
\[
 \kappa\Gamma_{K_0}(\theta_y,\theta_t),\qquad
 \Gamma_K=\frac1{|J_K|}\sum_{l\in J_K}
       |1-e^{i(\theta_t+l\theta_y)}|^2,
 \quad J_K=[K/4,K/2]\cap\mathbb Z
 \tag{14}
\]
の損失がある。

ここで (K\) が十分大きければ、全トーラス ([-\pi,\pi]^2) で
\[
 \Gamma_K\ge\kappa\{\min(1,K^2\theta_y^2)+\theta_t^2\}.
 \tag{15}
\]
証明：(K|\theta_y|) が十分大きい範囲は有限等比和の上界を使う。
有界だが0から離れた範囲は区間上の指数関数の平均が定数1にならないことと
コンパクト性を使う。残る小さい範囲では二乗の平均を展開し、
(l/K) の分散が正であることを使う。これで (\theta_t) の平均への
打消しも同時に処理される。

特に連続した二つの (l) について ((l,1),(l+1,1)) の行列式は (-1)。
従って格子は本当に (\mathbb Z^2) であり、非自明な副ピークを無視していない。
外側の始終状態が01または10でも、左右の正の接続で中央00を実現するので
同じ格子が入る。直接見るなら01,10では1切替えと3切替え、11では0切替えと
2切替えを比較でき、同じ整数張りを得る。

通常の各区間から長さ (3K_0) のブロックを取ると個数は
(J\ge\kappa Dc-O(r)\asymp n)。挿入・端点・余りは絶対値を取って
実軸の行列で押さえるだけでよい。ブロックごとの抑制は成分ごとに成立するので、
全積の中心化特性関数は
\[
 |\phi(\theta_y,\theta_t)|\le
 \exp\left[-\kappa n
    \{\min(1,(\theta_y/c)^2)+\theta_t^2\}\right].
 \tag{16}
\]

## 5. 重み付き Fourier 差分

係数確率を (p(v)=\Pr((M,V)=(m,\nu)+v)) とする。
鞍点なので平均は中心。中央領域で (eta=(\theta_y/c,\theta_t)) とすると
\[
 \phi=\exp(-\eta^{\mathsf T}\Sigma\eta/2)
       +O\left(n|\eta|^3e^{-\kappa n|\eta|^2}\right).
 \tag{17}
\]
固定複素近傍、(13)、三階累積量 (O(n)) から得られる。
十分小さい固定領域の外側は (16) を使う。

対角比較に必要なのは (e=(0,1)) に対する
\[
 \Delta_p=2p(0)-p(e)-p(-e)
\]
である。Fourier 積分では重み (2(1-\cos\theta_t)) を残す。
Gaussian 主項は
\[
 \frac{2c}{2\pi\sqrt{\det\Sigma}}
  \left(1-e^{-e^{\mathsf T}\Sigma^{-1}e/2}\right)
 \ge\kappa c n^{-2}.
 \tag{18}
\]
(17) の積分誤差は、ヤコビアン (c) と
(1-\cos\theta_t\le|\eta|^2/2) を使って
\[
 O\left(cn\int_{\mathbb R^2}
       |\eta|^5e^{-\kappa n|\eta|^2}\,d\eta\right)
       =O(cn^{-5/2}).
 \tag{19}
\]
遠方の全トーラスの絶対誤差は (O(e^{-\kappa n}))。
(c\asymp n/D) と (n/\log D\to\infty) より
\[
 e^{-\kappa n}=o(cn^{-2}).
 \tag{20}
\]
従って (\Delta_p>0)。算術平均は幾何平均以上なので
(p(0)^2>p(e)p(-e))。隣接する二係数の指数傾斜は相殺され、(5) から (2) が従う。

## 6. なぜ従来の小さいブロックの評価より強いか

この族では (q\asymp Q\)、(U=N/q\asymp D\)、
(B=\sqrt h\asymp\sqrt{nD}\)、(R\asymp\sqrt{D/n}\)。
正しい独立に近いブロック数は
\[
 h/U\asymp n\asymp B/R,
\]
であり、(B) や (BR) ではない。小さい (q)-ブロックをそのまま使うと
切替え確率の小ささが定数の指数損失になる。ここでは約 (D/n) 個を
まとめ、実際の切替え尺度に合わせて正の行列にしている。

## 7. さらに全ての (n\to\infty) へ進める際の実在する障害

(16) の遠方を絶対値だけで積分する方法は (n\ll\log D) では足りない。
これは単なる評価の選び方だけの問題ではなく、無切替え経路が端点占有数に
確率 (e^{-O(n)}) の原子を作るためである。全1経路の占有数母関数は
厳密に (A^D=y^D((1+t)/(1-t))^{2D})。従って鞍点で
\[
 p(D,0)=y^D/\mathcal Z\ge e^{-Cn},\qquad
 p(D,1)=4Dt\,p(D,0),\qquad p(D,-1)=0.
 \tag{21}
\]
ここで (p(D,v)) は中心化前の事象 ((M,V)=(D,v)) の確率である。
(\log\mathcal Z=O(n),\log y=O(n/D)) を使った。
(n=o(\log D)) なら (Dt=O(n^2/D)=o(1)) なので、
\(2p(D,0)-p(D,1)-p(D,-1)\ge e^{-Cn}\)。一方、内部の Gaussian
点確率の尺度は (c/n\asymp1/D)、その二階差分の尺度は (c/n^2\asymp1/(Dn))。

この事実は遠方積分の障害を厳密に示す。重み
(2(1-\cos\theta_t)) を付けた特性関数の、端点 ((D,0)) における
Fourier 係数が (21) の二階差分である。中央領域の絶対積分は (16) から
(O(c/n^2))。従って遠方の**重み付き絶対積分**は少なくとも
(e^{-Cn}-O(c/n^2)) であり、内部の主項より大きい。
内部 (m) の係数を取り出すときには端点成分は振動で正確に相殺される。
したがって一般の大間隔を全て扱うには、
端点原子を分離した Fourier 反転、またはラン長の組成公式を使った
振動的な評価が必要になる。ここではその相殺を証明していない。
また (r\to\infty) の場合、有限個の挿入という仮定が失われるため、
本定理だけでは任意の連分数間隔へは拡張できない。

## 8. 検査

`05_gaps_verify.py` は次を独立に確認する。

1. 小さい (D,r) で全二値列を列挙し、(4)--(6) を有理数で照合。
2. 0/2切替え、1/3切替えの全始終状態における整数格子張り。
3. 固定剰余の有限サイズで (7)--(13) の鞍点尺度・共分散尺度を数値照合。
4. 小さい (D,r,m,n) で厳密整数の対角小行列式を照合。

これらの有限検査は上の漸近証明を代用しない。
