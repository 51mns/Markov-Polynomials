# 斜め境界に沿う正のせん断行列表示

基準は 先行研究スナップショット。互いに素な \(2\le a<b\)、\(d=b-a\)、\(N=a+b\)、\(m=a-1\)、\(n=b-1\) とする。分子 \(P=P_{a/b}(u,v,w)\) は次数 \(N-1\) の斉次多項式。内部 Christoffel 語 \(H\) は長さ \(N-2\) で、
\[
 P(x,1,w)=(1,x)M_H\mathbf1,\quad
 A=\begin{pmatrix}1&x\\1&x+w\end{pmatrix},\quad
 D=\begin{pmatrix}1+w&x\\1&x\end{pmatrix}.
\]
この一般接続と Newton 多角形には原論文の定理 10.1 と定理 3.2 を使う。[Evans–Veselov–Winn](https://armj.math.stonybrook.edu/Articles/250708-Winn/index.html)

今回の恒等式は斜め境界に対する任意の高さを扱い、分子や深さを固定しない。下に証明する帰結は、斜め境界から整数高さ \(h<a\) の全格子点の支持、全次数の係数上界、および原論文の予想 8.4 の係数 4 の別証明である。Location of 4 の一般証明は Ali Romman の公開リポジトリに既にある。境界層全体の対数凹性は残る。[MarkovNearestFour](https://github.com/aliromman/math/tree/main/conjectures/MarkovNearestFour)

## 1. 三つの初等的な面と斜めの面

\((i,k)\) を \(u,w\) の指数とすると、Newton 多角形の頂点は
\[
(0,0),\quad (0,a-1),\quad(a,b-1),\quad(N-1,0).
\]
三つの座標面の多項式は
\[
P(u,v,0)=(u+v)^{N-1},\quad
P(0,v,w)=v^b(v+w)^{a-1},\quad
P(u,0,w)=u^a(u+w)^{b-1}.
\]
第一式は全遷移を普通の遷移にする階数 1 の積、第二式は状態を 0 に固定して \(D\) だけに印を許すことから従う。第三式は同次性のもとで \(v=0\) の経路を評価して得られ、原論文定理 4.1 とも一致する。

斜め面の外向き法線は \(\nu=(-d,a)\)。対応する整数高さは
\[
 h(i,k)=di-ak+a(a-1)=bi+aj-ab,\qquad j=N-1-i-k.
\]
斜め面に沿う指数差は \((a,d)\) で原始的なので、その面上の格子点は両端だけ。面多項式は
\[
 w^{a-1}+x^a w^{b-1}.
\]
二つの係数が 1 であることは次の正の表示で同時に示す。

## 2. Christoffel の剰余が全ての正の欠陥コストを並べる

\(H\) の最初の \(\ell\) 文字に含まれる \(D\) の数を \(D_\ell\) とし、
\[
 r_\ell=d-a\ell+N D_\ell,\qquad 0\le\ell\le N-2
\]
と置く。完全な Christoffel 語の \(j\) 文字目の \(D\) 指示関数は \(\lfloor aj/N\rfloor-\lfloor a(j-1)/N\rfloor\)。最初の \(A\) を外した内部語では
\[
 r_\ell=b-a(\ell+1)+N\left\lfloor\frac{a(\ell+1)}N\right\rfloor
       =b-\bigl(a(\ell+1)\bmod N\bigr).
\]
\(\gcd(a,N)=1\) により、\(\ell=0,\ldots,N-2\) の \(r_\ell\) は整数区間
\[
 1-a,\ldots,-1,0,1,\ldots,b-1
\]
を一度ずつ通る。最終値だけが 0。次の内部文字は \(r_\ell>0\) なら \(A\)、\(r_\ell<0\) なら \(D\) であり、更新はそれぞれ \(r_{\ell+1}=r_\ell-a\)、\(r_{\ell+1}=r_\ell+b\)。従って \(A\) の直前の \(r\) は \(1,\ldots,b-1\)、\(D\) の直前は \(-1,\ldots,-(a-1)\) をそれぞれ一度ずつ通る。

\[
 L(s)=\begin{pmatrix}1&0\\s&1\end{pmatrix},\qquad
 U(s)=\begin{pmatrix}1&s\\0&1\end{pmatrix}
\]
と置く。\(x=z^d,\ w=z^{-a}\) を代入し、各時点の二状態の基準単項式を
\[
 q_\ell(0)=z^{-aD_\ell},\qquad q_\ell(1)=z^{-aD_\ell+r_\ell}
\]
とする。\(Q_\ell=\operatorname{diag}(q_\ell(0),q_\ell(1))\) と書き、\(T_\ell=Q_\ell M_{H_{\ell+1}}Q_{\ell+1}^{-1}\) と変換する。成分ごとには前時点の行の \(q\) を掛け、次時点の列の \(q\) で割る。すると
\[
 T_\ell=
 \begin{cases}
 L(z^{r_\ell})U(z^{b-r_\ell}),&H_{\ell+1}=A,\\
 U(z^{-r_\ell})L(z^{a+r_\ell}),&H_{\ell+1}=D.
 \end{cases}
\]
例えば \(A\) の場合は
\[
 T_\ell=\begin{pmatrix}1&z^{b-r_\ell}\\z^{r_\ell}&1+z^b\end{pmatrix},
\]
\(D\) の場合は \(\bigl(\begin{smallmatrix}1+z^a&z^{-r_\ell}\\z^{a+r_\ell}&1\end{smallmatrix}\bigr)\)。全ての非自明な指数は正で、行列式は 1。初期行ベクトルと最終列ベクトルの基準単項式も相殺し、
\[
 \boxed{\ \mathcal P(z):=z^{a(a-1)}P(z^d,1,z^{-a})
       =(1,1)\prod_{\ell=0}^{N-3}T_\ell(z)\binom11.\ }
\]
積の順序は内部語の順序。\(A\) が与える初等行列の指数では \(1,\ldots,b-1\) が各二回、\(D\) では \(1,\ldots,a-1\) が各二回現れる。

## 3. 境界に接する任意の有限幅は高々 \(4H\) 因子で決まる

\(\mathcal P(z)\) の \(z^H\) までを求める際、指数 \(e>H\) の初等行列 \(I+z^e E_{rs}\) を単位行列に置き換えてよい。残る因子数は
\[
 2\min(H,a-1)+2\min(H,b-1)\le4H.
\]
\(H<a\) なら各指数 \(1,\ldots,H\) にちょうど四因子ある。したがって任意の高さ上限 \(H\) に対する境界層は、長い語全体から取り出した高々 \(4H\) 個の正の初等行列と、その相対順序に還元される。相対順序は前節の剰余の回転で決まる。因子を任意に並べ替えると行列の積は変わるので、この順序を保つ必要がある。

高さ 0 の係数は \((1,1)I(1,1)^{\mathsf T}=2\)。\(1\le h<a\) では指数 \(h\) の四因子をそれぞれ単独で選ぶ四項があり、他の項も非負なので
\[
 [z^h]\mathcal P(z)\ge4.
\]
方程式 \(bi+aj=ab+h\) はこの範囲で Newton 多角形内に格子点をただ一つ持つ。実際、\(bi\equiv h\pmod a\) から \(1\le i_0\le a-1\) が決まり、\(j_0=(ab+h-bi_0)/a\) は \(1,\ldots,b-1\) に入る。他の整数解は \((i_0+ta,j_0-tb)\) なので非負象限から外れる。従って上の下界は一つの Markov 係数そのものに適用される。これは \(1\le h<a\) の全帯の支持を一括して与える。

## 4. 係数 4 の位置

高さ 1 では積の非定数項に寄与できるのは指数 1 の初等行列を単独で選ぶ四項だけ。従って
\[
 [z]\mathcal P(z)=4.
\]
前節の唯一の格子点における Markov 係数は厳密に 4。

\(b/a=[c_1,\ldots,c_s]\) の最後から二番目の収束分数を \(p/q\) とする。行列式恒等式で \(bq-ap=\pm1\)。符号が \(+1\) なら \((q,b-p)\)、符号が \(-1\) なら \((a-q,p)\) が高さ 1 の点。これは原論文 §8 の Markov sail 上の最後から二番目の収束分数に対応する点で、予想 8.4 の指定した位置である。偶数長の連分数では \(A_m=(q,b-p)\)、奇数長では \(B_m=(a-q,p)\) となる。[原論文の予想 8.4](https://armj.math.stonybrook.edu/Articles/250708-Winn/index.html)

Ali Romman の既存の証明は Farey 交換式と減算型 Euclid 帰納法で最初の二係数を求める。今回の表示は任意の高さまでの正の初等因子と、その次数ごとの個数を与える。[既存証明の本文と Lean ファイル](https://github.com/aliromman/math/tree/main/conjectures/MarkovNearestFour)

最近の Dalinger の主定理は臨界三角形内の全係数の 4 整除性を扱う。[Markov Polynomials and Cohn Matrices](https://arxiv.org/html/2612.09660v1)

## 5. 全次数の平方根上界と境界のエントロピー

\(C_h=[z^h]\mathcal P\)、\(h>0\) とする。初等因子を展開したとき、選ばれた行列単位の積は 0 または一つの行列単位であり、\((1,1)\) と \((1,1)^{\mathsf T}\) に挟むと 0 または 1。各正指数の初等因子は高々四つなので、係数ごとに
\[
 C_h\le [z^h]\prod_{r\ge1}(1+z^r)^4.
\]
\(C_h>0\) のとき、\(z=e^{-\tau}\)、\(\tau>0\) を代入して
\[
 \log C_h
 \le \tau h+4\sum_{r\ge1}\log(1+e^{-\tau r})
 \le \tau h+\frac4{e^\tau-1}
 \le \tau h+\frac4\tau.
\]
\(\tau=2/\sqrt h\) により
\[
 \boxed{\ \log C_h\le4\sqrt h.\ }
\]
これは分子・分母・深さによらない上界。高さ \(h>0\) にある個々の正の係数にも同じ上界が通る。\(a=1\) では \(D\) 因子がなく、同じ上界を二つずつの \(A\) 因子から得られる。

\(b_n\to\infty\)、\(a_n/b_n\to\alpha\) とし、正の係数を持つ点列で \(h_n=o(b_n^2)\) なら、その正規化対数係数は \(0\le\log A_{i_n,j_n}/b_n\le4\sqrt{h_n}/b_n\to0\)。高さ 0 の点の係数は 1 で同じ結論。Evans の飽和定理を使えば Newton 多角形内の全格子点が正なので、この結論は斜め面に近づく全ての許される格子点列に適用できる。[Saturation of Markov Polynomials](https://arxiv.org/html/2604.18333v1)

前の内部エントロピー定理と合わせると
\[
 0\le\mathscr H_\alpha(\xi,\eta)
   \le4\sqrt{\xi+\alpha\eta-\alpha}
\]
が内部で成立し、斜め面 \(\xi+\alpha\eta=\alpha\) へは値 0 で連続に拡張する。上界の定数は傾きにも依存しない。

## 6. 鞍点が発散したときに起きる退化

斜めの法線に沿い \(z\to0\) とすると、初等行列は全て単位行列になる。極限では状態 0 のまま \(D\) だけに印を置く経路と、状態 1 のまま \(A\) だけに印を置く経路が残る。面に沿う係数の位置も記録するため \(x=y z^d,\ w=z^{-a}\) とし、各時点の第二基準単項式に \(y^{D_\ell+1}\) を加える。同じ計算で
\[
 \mathcal P(z,y)=z^{a(a-1)}P(yz^d,1,z^{-a})
 =(1,1)\prod T_\ell(z,y)\binom1{y^a},
\]
\[
 T_\ell(z,y)=
 \begin{cases}
 L(y^{D_\ell+1}z^{r_\ell})U(y^{-D_\ell}z^{b-r_\ell}),&A,\\
 U(y^{-(D_\ell+1)}z^{-r_\ell})L(y^{D_\ell+1}z^{a+r_\ell}),&D.
 \end{cases}
\]
これは \(y\) の Laurent 多項式環上の正の恒等式。最終的な \(y\) 指数は元の \(u\) 指数なので非負。高さ 1 の唯一の点の \(u\) 指数を \(i_*\) とすれば
\[
 \mathcal P(z,y)=1+y^a+4y^{i_*}z+O(z^2).
\]
よって \(z=e^{-s}\) で高さ \(J\) の分散は \(4y^{i_*}e^{-s}/(1+y^a)+O(e^{-2s})\)。単位法線方向に長さ \(t\) の傾斜を掛けた場合は \(s=t/\sqrt{a^2+d^2}\)。最初の励起のギャップが \(1/\sqrt{a^2+d^2}\) に縮むので、語長によらない法線方向の分散下界には算術的な障害がある。

この表示で残る一般課題は、四つずつの低高さ因子の回転順序が作る積に対し、隣接係数の負の交差項をまとめて評価すること。有限幅の因子数削減と係数の平方根上界は得たが、全境界層の小行列式の符号はまだ決めていない。

## 7. 検証範囲

標準 Python の整数多項式演算で \(2\le a<b\le29\) の既約分数241個について、せん断行列の積と直接文字行列積を高さごとに完全照合した。高さ 0 の総係数 2、高さ 1 の係数 4、および \(1\le h<a\) の一意な支持点と係数下界も同時に確認した。別実装の [verify_boundary.py](verify_boundary.py) は代表12分数について接線変数を残した二変数恒等式、有限高さへの切断、薄い帯の支持を再生する。[実行ログ](verification.log)

Lean 4.24.0 と prebuilt mathlib f897ebcf72cd16f89ab4577d0c826cd14afaafc7 で、研究ディレクトリから二変数の検算と定量化の代数補題を一緒に再生できる。ログは macOS arm64・Python 3.14.7 で取得し、終了コードは 0。

~~~sh
./frontier/verify.sh /absolute/path/to/mathlib /absolute/path/to/lean
~~~

有限照合は恒等式の実装確認であり、上の一般証明には各分数の列挙を使わない。Lean の再形式化と外部査読はこのノートの範囲外。
