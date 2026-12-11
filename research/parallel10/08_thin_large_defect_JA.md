# 薄い傾きで欠陥数が分子を上回る一般領域

固定基準は 294154e8fe03b045c5501531ba5b7a25232c83d5。一次レベルは PROOF_CANDIDATE。

互いに素な \(1\le a<b\)、内部 Christoffel 語 \(H=A^{g_0}D\cdots DA^{g_{a-1}}\)、\(g_j=\lfloor b/a\rfloor+O(1)\) とし、
\[
 C(i,k)=[u^iw^k](1,u)M_H(1,1)^T.
\]
**候補定理。** 点列が
\[
 a=o(i),\qquad i=o(b),\qquad k/b\in[\delta,1-\delta],\quad\delta>0
\tag{1}
\]
を満たせば、十分先で三方向 \((1,0),(0,1),(1,-1)\) 全ての係数小行列式が厳密に正。この主張は分子が任意の固定正整数で、欠陥数が増大する列も一括して含む。固定された欠陥数と \(k/b\) が端へ寄る領域は残る。

## 1. 実鞍点と正定値の極限 Hessian

\(\epsilon=i/b\to0\)、\(u=\epsilon^2e^t,\ w=e^{\epsilon s}\)、\(Q=\operatorname{diag}(1,\epsilon^{-1})\) と置く。
\[
 \widetilde A=
 \begin{pmatrix}1&\epsilon e^t\\\epsilon&e^{\epsilon s}+\epsilon^2e^t\end{pmatrix},
 \qquad
 \widetilde D=
 \begin{pmatrix}1+e^{\epsilon s}&\epsilon e^t\\\epsilon&\epsilon^2e^t\end{pmatrix}.
\]
\(A\) の固有値は \(\lambda+\mu=1+u+w,\lambda\mu=w\)。実コンパクトな \(t,s\) と共通複素近傍で
\[
 \epsilon^{-1}\log\lambda=\ell(t,s)+O(\epsilon),\quad
 \ell(t,s)=\frac{s+\sqrt{s^2+4e^t}}2,\quad
 |\mu/\lambda|\le e^{-c\epsilon}.
\tag{2}
\]
共役後の主要射影 \(P\) と \(I-P\) は一様有界、\(r=\operatorname{tr}(P\widetilde D)\) と \(e_0^TPe_0\) は実コンパクトで正の下限を持つ。

長い区間ごとに \(\lambda^{g_j}(P+(\mu/\lambda)^{g_j}(I-P))\) を使う。\(q\epsilon\sim i/a\to\infty\)。ランク1の \(P\) からの摂動を行ベクトルの成分比で追うと、各 \(D\) を越す対数増分は \(\log r+O(e^{-cq\epsilon})\)、終端も \(O(1)\)。実コンパクトを含む一定幅の複素近傍へ縮めれば、同じ射影・成分比更新が正則で、Cauchy によって固定次数の導関数まで
\[
 \mathcal F(t,s):=\log P_H(\epsilon^2e^t,1,e^{\epsilon s})
 =b\log\lambda+O(a),\qquad
 D^r(\mathcal F-i\ell)=O_r(i\epsilon+a).
\tag{3}
\]
固有値の冪の文字数 \(b-1\) と \(b\) の差も含む。指数誤差の導関数は \(a(1+i/a)^r e^{-ci/a}=O_r(a)\)。\(a e^{-ci/a}\to0\) は要求しない。対数誤差を一段ずつ加え、\(a/i\to0\) を用いる。

\(z=k/b\in[\delta,1-\delta]\) に対し、\(\nabla\ell=(1,z)\) の解は
\[
 e^{t_z}=\frac1{z(1-z)},\qquad s_z=\frac{2z-1}{z(1-z)}.
\tag{4}
\]
\(d=\sqrt{s^2+4e^t}\) と書けば
\[
 \ell_{tt}=e^t/d-2e^{2t}/d^3,\quad
 \ell_{ts}=-e^t s/d^3,\quad
 \ell_{ss}=2e^t/d^3,\quad
 \det\nabla^2\ell=e^{2t}/d^4>0.
\]
(3) の誤差が \(o(i)\) なので、実鞍点 \(\nabla\mathcal F=(i,\epsilon k)\) は (4) の一様な近傍に存在する。正規化 Hessian \(\Sigma_i=i^{-1}\nabla^2\mathcal F\) の固有値には共通の正の上下界がある。第二指数は \(\epsilon K\)。

## 2. 全トーラスで必要な二種類の Fourier 抑制

各 \(A\) 区間を、長さ \(R=\lfloor\epsilon^{-1}\rfloor\) のブロックに分け、境界の余りを捨てる。ブロック数は \(\Theta(b\epsilon)=\Theta(i)\)。失う長さは \(O(a/\epsilon)=o(b)\)。端状態と外側の経路を条件づけると内部は独立。

各端状態で、共役後のブロック総重みは \(e^{N(t,s)}\)、\(N=\begin{pmatrix}0&e^t\\1&s\end{pmatrix}\) の正の成分へ収束する。端状態に応じた \(\epsilon,\epsilon^{-1}\) の共通因子を除いた後、総重みには正の上下界がある。次の経路の組を用いる。

- 00 では無欠陥の全0経路と、長さ \(\ell\in[R/4,R/2]\) の1回の1滞在を挿入した経路。後者の \(\ell\) ごとの開始位置は \(\Theta(R)\) 個。
- 11 では全印の経路と、1回の0滞在を挿入した経路。
- 10 では1回の下降経路と、追加の完全な1滞在を入れた3切替え経路。
- 01 では1回の上昇経路と、追加の完全な0滞在を入れた3切替え経路。

後二つでは、滞在の開始・終了時刻を固定した部分区間に制限しても、最少切替え族と追加切替え族はそれぞれ総条件付き確率 \(\ge c\)、接線指数が長さ \(\Theta(R)\) の区間に広がり、各整数値の質量が \(\ge c/R\)。二族の欠陥指数は1だけ違う。前二つでは一方に確率 \(\ge c\) の原子があり、他方の分散した族も同じ性質を持つ。

独立二コピーの特性関数公式、\((1,\ell/R)\) の Gram 行列、および幾何級数の評価により、各条件付き特性関数は
\[
 |\phi_{xy}(\theta,\psi)|\le
 \exp\{-c(\theta^2+\min(1,\psi^2/\epsilon^2))\},
 \qquad |\theta|,|\psi|\le\pi.
\tag{5}
\]
\(|\psi|/\epsilon\) の固定中間域では、有限個の連続滞在時間分布の特性関数の絶対値が1になるには \(\psi=0,\theta\in2\pi\mathbb Z\) が必要。大きい域では分散した族の指数和を \(O((R|\psi|)^{-1})\) で抑える。格子の原始性も確認できる。ブロックの積で全語の中心化特性関数 \(\Phi\) は
\[
 |\Phi(\theta,\psi)|\le
 e^{-ci(\theta^2+\min(1,\psi^2/\epsilon^2))}.
\tag{6}
\]

(6) だけでは \(\epsilon\) が極端に小さいときの積分幅を回収できない。遠方では欠陥指数を先に抽出する。\(\eta=|\psi|/\epsilon\ge M\) とし、\(u\) の円を \(u\eta\) に広げる。固有値方程式は
\[
 (X-1)(X-w e^{\mathrm i\psi})-u'X=0.
\]
1 と \(we^{\mathrm i\psi}\) の半径 \(B\epsilon\) の円に Rouché を適用すると、各根は \(1+O(\epsilon)\) 以下の絶対値、根の差は \(\gg|\psi|\)。\(Q\) 共役後の射影の全成分は有界。ブロック行列と境界も有界なので
\[
 |P_H(u',1,we^{\mathrm i\psi})|\le C^a e^{Ci},
 \qquad
 \left|\sum_l\Pr(I=j,K=l)e^{\mathrm i l\psi}\right|
 \le C^{i+a}\eta^{-j}.
\tag{7}
\]
\(j=i,i\pm1\) を取り、\(a=o(i)\) と十分大きい固定 \(M\) によって、遠方積分は \(O(\epsilon e^{-c_1i})\)。重み \(1-\cos\psi\) を掛けたものは \(O(\epsilon^3e^{-c_1i})\)。接線方向の局所曲率より小さい誤差を与える。

## 3. 係数曲率と誤差の比較

実鞍点で中心化し、\(p_d=\Pr((I,K)=(i,k)+d)\)、\(D_d=p_0-(p_d+p_{-d})/2\) とする。局所変数は
\[
 \theta=X/\sqrt i,\qquad\psi=\epsilon Y/\sqrt i,
 \qquad\widetilde d=(d_1,\epsilon d_2).
\]
(3) の累積量上界と (6)–(7) から、重み \(1-\cos(d\cdot(\theta,\psi))\) 付きの Fourier 反転に支配収束を適用すると
\[
 p_0=\frac{\epsilon(1+o(1))}{2\pi i\sqrt{\det\Sigma_i}},
\qquad
 D_d=\frac{\epsilon(\widetilde d^T\Sigma_i^{-1}\widetilde d+o(\|\widetilde d\|^2))}
 {4\pi i^2\sqrt{\det\Sigma_i}}.
\tag{8}
\]
誤差は \(z\in[\delta,1-\delta]\) に一様。純接線方向では主要曲率が \(\asymp\epsilon^3/i^2=i/b^3\)、遠方誤差が \(O(\epsilon^3e^{-ci})\) なので十分小さい。局所誤差も重みの二次消失を保持したため \(o(\epsilon^3/i^2)\)。各方向で \(D_d>0\)。算術平均と幾何平均を比較すれば \(p_0^2>p_dp_{-d}\)。指数傾斜は対称な積で相殺する。

この候補定理は \(i/a\to\infty\) と \(i/b\to0\) の中間尺度を扱う。主要固有値の縮約に必要な複素領域と、(5) の全端状態での経路族の定量化が査読上の急所である。一般の有界欠陥数についての密度曲率は、別添の spline 還元に残る。
