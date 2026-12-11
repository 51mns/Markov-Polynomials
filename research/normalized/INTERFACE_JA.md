# 任意位相の最初の切断は接線方向の Euler 微分で記述できる

\(D=b-a<a\)、\(\gcd(a,D)=1\)、\(a=QD+A\)、\(Q\ge1,1\le A<D\) とする。\(z\) は height、\(y\) は元の \(u\) 指数を記録し、\(\partial=y\frac{d}{dy}\) と書く。

**一般恒等式。** [任意位相の一回挿入](../spectral/INTERFACE_JA.md)の真の二変数多項式 \(\mathcal P\) と無限帯の表示 \(\mathcal P^\infty\) について
\[
 \boxed{\quad
 \mathcal P-\mathcal P^\infty
 \equiv z^a\bigl((a-1)-2\partial\bigr)\mathcal P^\infty
 \pmod {z^{a+D}}.
 \quad}
 \tag{1}
\]
右辺では height \(<D\) の部分だけを使うため、\(\mathcal P^\infty\) を \(\mathcal P\) に置き換えてもよい。これは有限検算からの推測ではなく、以下の局所的な行列恒等式を足した結果である。

## 1. 一 block 補正式の正規化

先行 note の記号を再掲する。
\[
 r_0=D,\ r_D=0,\ r_j=(-jA\bmod D),\qquad
 q_j=(a+r_{j+1}-r_j)/D,\qquad m_j=\sum_{i<j}q_i.
\]
\(m_0=0,m_D=a-1\)、\(q_j\in\{Q,Q+1\}\)。さらに
\[
 l_j=y^{m_j+1}z^{r_j},\qquad
 u_j=y^{-m_{j+1}}z^{D-r_{j+1}},\qquad Y=yz^D.
 \tag{2}
\]
境界まで記号を拡張して
\[
 l_D=y^a,\qquad u_{-1}=1
 \tag{3}
\]
とする。すべての \(j=0,\ldots,D-1\) で
\[
 l_ju_{j-1}=u_jl_{j+1}=Y,
\qquad \partial l_j=(m_j+1)l_j,\quad
 \partial u_j=-m_{j+1}u_j.
 \tag{4}
\]

以下の局所計算は \(z^D=0\) の係数環で行う。この切断では無限 block を
\[
 C_j=L(2l_j)U(2u_j)
    =I+2l_jE_{21}+2u_jE_{12}+4l_ju_jE_{22}
 \tag{5}
\]
に置き換えられる。\(J=\operatorname{diag}(1,-1)\) とし、先行 note の \(z^{-a}\delta B_j\) を \(D_j\) と書くと
\[
 \begin{split}
 D_j={}&q_jJ+(2q_j-1)(l_jE_{21}+u_jE_{12})
       +4(q_j-1)l_ju_jE_{22}\\
      &-l_{j+1}E_{21}-u_{j-1}E_{12}.
 \end{split}
 \tag{6}
\]
ここで四因子項を \(4(q_j-1)\) と書ける理由は、\(q_j=Q+1\) の block では先行 note と同じ \(4Q\)、\(q_j=Q\) の block では \(\deg_z(l_ju_j)=D+A>D\) となり、その項は消えるためである。tail の二項には正確に
\[
 z^{-a}l_jY^{q_j}=l_{j+1},\qquad
 z^{-a}u_jY^{q_j}=u_{j-1}
\]
を使った。負の \(z\) 次数は残らない。

## 2. 局所ゲージ差がすべて望遠鏡型に消える

\[
 \Gamma_j=(2m_j+1)E_{22}+l_jE_{21}-u_{j-1}E_{12}
 \quad(0\le j\le D)
 \tag{7}
\]
と置く。直接の行列積により
\[
 \boxed{\quad
 D_j=q_jC_j-2\partial C_j+\Gamma_jC_j-C_j\Gamma_{j+1}
 \pmod {z^D}.
 \quad}
 \tag{8}
\]
を得る。検証のために、\(G_j=(2m_j+1)E_{22}\)、\(H_j=l_jE_{21}-u_{j-1}E_{12}\) と分ける。
\[
 \partial C_j=2(m_j+1)l_jE_{21}-2m_{j+1}u_jE_{12}
                  +4(1-q_j)l_ju_jE_{22},
\]
\[
 G_jC_j-C_jG_{j+1}
 =-2q_jE_{22}+2(2m_j+1)l_jE_{21}
       -2(2m_{j+1}+1)u_jE_{12}-8q_jl_ju_jE_{22},
\]
\[
 H_jC_j-C_jH_{j+1}
 =l_jE_{21}+u_jE_{12}+4l_ju_jE_{22}
       -l_{j+1}E_{21}-u_{j-1}E_{12}.
\]
最後の等式では (4) の \(Y=0\) を使った。これらと \(q_jC_j\) を足せば (6) の各成分に一致する。

\(T=\prod_{j=0}^{D-1}C_j\) とする。(8) を全位置に挿入して足すと
\[
 \sum_j\left(\prod_{i<j}C_i\right)D_j\left(\prod_{k>j}C_k\right)
 =(a-1)T-2\partial T+\Gamma_0T-T\Gamma_D.
 \tag{9}
\]
右辺の最後の二項以外、ゲージ差は隣接位置間で全て打ち消し合う。

\(e=(1,1),v=(1,y^a)^T\) と置く。境界で \(l_0\equiv u_{D-1}\equiv0\pmod {z^D}\) だから
\[
 e\Gamma_0=e(E_{22}-E_{12})=0,
\qquad
 \Gamma_Dv=\big((2a-1)E_{22}+y^aE_{21}\big)v
          =(0,2ay^a)^T=2\partial v.
 \tag{10}
\]
従って (9) を \(e,v\) で挟むと、右辺は
\[
 (a-1)eTv-2e(\partial T)v-2eT(\partial v)
 =\big((a-1)-2\partial\big)(eTv)
\]
となる。先行 note の一回挿入公式へ戻し、\(z^a\) を掛ければ (1) を得る。各補正の最低 height は \(a\)、二回挿入は \(2a>a+D\) なので、捨てた相互作用はこの窓に入らない。

## 3. 任意位相の切断補正が一つの実係数の定数倍になる

\(1\le d<D\) とする。height \(d\) は実支持点を一つだけ持つ。係数を \(C_d>0\)、その \(u\) 指数を \(i_d\) と書けば
\[
 [z^d]\mathcal P=[z^d]\mathcal P^\infty=C_dy^{i_d}.
\]
height \(a+d<b\) も一つだけの実支持点を持ち、その \(u\) 指数は同じ \(i_d\)（\(v\) 指数が一つ増える）である。(1) から
\[
 \boxed{\quad
 C_{a+d}^{\rm actual}-C_{a+d}^\infty
      =(a-1-2i_d)C_d.
 \quad}
 \tag{11}
\]
この式は、無限表示の height \(a+d\) に他の Laurent \(y\) 指数がないことも同時に与える。元の実支持と (1) を組み合わせた結論であり、切断外の無限表示を最初から実係数と同一視していない。

\(k\in\{1,\ldots,D-1\}\) を \(Ak\equiv d\pmod D\) で定める。\(L=\lfloor ak/D\rfloor\) とすれば \(ak=DL+d\)。整数解
\[
 i_d=a-L,\qquad j_d=(bL+d)/a
\]
は height \(d\) を持つ。\(0<i_d<a,0<j_d<b\) なのでこれが唯一の支持点である。従って (11) は純粋に算術的な形でも
\[
 \boxed{\quad
 C_{a+d}^{\rm actual}-C_{a+d}^\infty
      =\big(2\lfloor ak/D\rfloor-a-1\big)C_d.
 \quad}
 \tag{12}
\]
と書ける。\(A=1\) では \(k=d\)、\(a=QD+1\) を入れると既存の \(4d\{Q(2d-D)-2\}\)。\(A=D-1\) では \(k=D-d\) となり minus ray の式へ戻る。

height 0 の項 \(1+y^a\) に (1) を適用すると、height \(a\) の補正は \((a-1)-(a+1)y^a\)。従ってその二つの実支持点の扱いも [先行 note](../spectral/INTERFACE_JA.md)と一致する。

## 4. 正確な符号領域と normalized-Q の条件付き適用

(11) より
\[
 i_d\ge(a-1)/2\quad\Longrightarrow\quad
 C_{a+d}^{\rm actual}\le C_{a+d}^\infty.
 \tag{13}
\]
とくに \(k\le D/2\) なら \(\lfloor ak/D\rfloor\le a/2\) なので、(12) の係数は厳密に負である。これは全位相に共通する、有限サイズでも成立する符号領域。

中心を \(h=a+d-D\)、上隣を \(a+d\) とし、上隣の占有数を \(m=k+1\in\{2,\ldots,D\}\) とする。通常の帯の係数を
\[
 F_j=[t^j]G_m(t)(1-t)^{-2m},\qquad M=2m-1
\]
と書く。\(h=s+nD\)、\(s=Am\bmod D\) であり、\(n=\lfloor(a+d)/D\rfloor-1\)。\(n=0\) なら下隣が支持外で比較は自明。\(s=0\) の高さ0は、比較する個別端点の係数1を用い、総係数2を用いない。

\(n\ge1\) で、正規化列 \(F_j/\binom{j+M}{M}\) の隣接三項が中心 \(n\) で対数凹であると仮定する。この仮定から [二項核の余裕](../jacobi/INTERFACE_JA.md)により
\[
 \frac{F_n^2}{F_{n-1}}-F_{n+1}
 \ge\frac{M}{n(n+M+1)}F_{n+1}>0.
 \tag{14}
\]
中心と下隣は切断内の真の係数。上隣だけが (11) の補正を受ける。従って (13) の範囲、特に
\[
 \boxed{\quad m\le\lfloor D/2\rfloor+1\quad}
 \tag{15}
\]
では、正規化対数凹性が既知なら切断をまたぐ厳密不等式が追加の補正評価なしに従う。

正の補正領域でも、次の明示的な非漸近条件で十分である。
\[
 \boxed{\quad
 (a-1-2i_d)_+\,C_d
       <\frac{M}{n(n+M+1)}F_{n+1}.
 \quad}
 \tag{16}
\]
\(C_d\) は占有数 \(k=m-1\) の分子の定数係数 \(g_0^{(A,k)}\) なので、(16) は隣接する二つの占有数の定量的比較である。より粗く \((a-1)C_d\) で左辺を上から押さえてもよい。

例えば \(A\ge2\)、\(q=\lfloor D/A\rfloor\) とすると、principal spectral 範囲 \(m\le q\) と最初の共鳴 \(m=q+1\) は (15) に含まれる。したがって、この範囲で既に得た同じ三つの \(F\) の厳密な帯内不等式を切断へ延ばす場合は、正規化性まで仮定する必要もなく、上隣の非正補正だけで比較が強まる。帯内不等式そのものの全称証明を、この符号補題が代用するわけではない。

## 5. 検証と残る問題

補助的な読み取り専用の一時 Python 実行で、\(D=2,\ldots,16\)、全既約 \(A\)、\(Q=1,\ldots,4\) に対し、元の全せん断積と無限せん断積を比較した。全3,132係数 \(1\le d<D\) が (12) と一致した。これは符号・添字の診断であり、一般証明は (8)–(10) の望遠鏡型恒等式に基づく。

任意位相の normalized-Q 全称定理はここでは仮定として区別する。正の補正が起きる上半分の占有数で (16) を保証するための追加評価も、この note 単独では証明しない。切断をまたぐ行列表示自体は (1) で固定されたが、元の予想の全証明や次の切断窓を主張しない。Lean 形式化・外部独立査読は未実施。
