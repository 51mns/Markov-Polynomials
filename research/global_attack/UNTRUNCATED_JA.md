# 高さを切断しない固定差の漸化式

\(0<a<b,\ \gcd(a,b)=1,\ d=b-a\) とする。差 \(d\) と剰余 \(a\bmod d\) を保ち、\(a\mapsto a+d,\ b\mapsto b+d\) と進むすべての分子について、三変数多項式全体が次数 \(d+1\) 以下の同一の漸化式を満たす。帯の外でも成り立つ。

## 語順を保った対称冪

二状態表示の行列を
\[
 A=\begin{pmatrix}v&u\\v&u+w\end{pmatrix},\qquad
 D_0=\begin{pmatrix}v+w&u\\v&u\end{pmatrix},\qquad
 P_{a,b}=(v,u)M_H\binom11
\]
と書く。\(a-1=qd+s,\ 0\le s<d\)。内部語で、隣り合う二つの \(A\) の間に切れ目を入れると
\[
 H=\prod_{j=1}^{d}A(D_0A)^{q+c_j},\qquad
 c_j=\mathbf1_{\{r_j\le s\}},\qquad r_j=d-((j-1)a\bmod d).
\]
実際、[剰余の表示](../frontier/BOUNDARY_JA.md)で初期値は \(d\)。ブロック内で \(AD_0\) を読むたび剰余は \(d\) 増え、最初に \(r_j+kd\ge a\) に達した \(A\) がブロックを終える。よって \(k=\lceil(a-r_j)/d\rceil=q+c_j\)。次の剰余は \(r_j+kd-a\) で、正なら次のブロックの代表元、0なら語の終わりである。互いに素なのでちょうど \(d\) ブロックを通る。\(a\mapsto a+d\) で全指数が一つずつ増える。

\(Q=D_0A\) とすると、\(\tau=\operatorname{tr}Q=(u+v)(u+v+w)\)、\(\delta=\det Q=uvw^2\)。Cayley–Hamilton により
\[
 Q^q=\alpha_q I+\beta_q Q,\qquad
 \binom{\alpha_0}{\beta_0}=\binom10,\qquad
 \binom{\alpha_{q+1}}{\beta_{q+1}}=
 \begin{pmatrix}0&-\delta\\1&\tau\end{pmatrix}\binom{\alpha_q}{\beta_q}.
\]
従って
\[
 P_q=\Phi(\alpha_q,\beta_q),\qquad
 \Phi(x,y)=(v,u)\prod_{j=1}^{d}(x A Q^{c_j}+y A Q^{c_j+1})\binom11 .
\]
\(\Phi\) は \(x,y\) について次数 \(d\) の斉次形式。その \(d+1\) 個の単項式に対する遷移は上の二次元行列の第 \(d\) 対称冪である。漸化式の特性多項式は、\(X^2-\tau X+\delta\) の二根を \(\lambda,\mu\) とすると
\[
 \prod_{k=0}^{d}\left(X-\lambda^{d-k}\mu^k\right).
\]
係数は \(\tau,\delta\) の多項式である。一般の不定元で得た多項式恒等式なので、根が重なる特殊化でも成立する。

## 長さの差と係数の差

\(d=1\) の漸化式は \(P_{q+2}=\tau P_{q+1}-\delta P_q\)。\(d=2\) なら
\[
 P_{q+3}=(\tau^2-\delta)P_{q+2}
       -\delta(\tau^2-\delta)P_{q+1}+\delta^3P_q .
\]
符号が混在するため、この式から直接、係数の非負比較を帰納することはできない。

長さ方向の差 \(T_q=P_q^2-P_{q-1}P_{q+1}\) は次数 \(2d+1\) 以下の漸化式を満たす。一般の不定元では根の積は \(\lambda^{2d-k}\mu^k\ (0\le k\le2d)\) に限られ、積で作った消去多項式は特殊化にも降りる。\(d=1,\ u=v=w=1\) では \(q=1\) から \(P_q=29,169,985,5741,33461,\ldots\) で \(T_q=-4\ (q\ge2)\)。最初の差は直接計算、以後は \(\delta=1\) の二次漸化式から一定である。

予想6.3が比較するのは一つの \(P_q\) の内部で、位置を変えた三係数である。上の多項式漸化式では \(\tau,\delta\) を掛ける際に指数も移動する。長さ方向の次数上界から、固定した空間係数の小行列式に同じ定数係数漸化式を結論することはできない。

[整数検算](verify_untruncated.py)で、三変数の直接行列積との一致18件、対称冪の多項式恒等式12件、数値特殊化12族、全多項式での三方向の小行列式1,404件を確認した。全高さでの表現は上の一般恒等式に依存する。小行列式1,404件は有限検算である。
