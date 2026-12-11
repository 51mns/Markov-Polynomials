# Markov 多項式 B1 の Lean 検証

基準コミットは `ead8f298538025b17f5fd9f9f3dc52641dfea01f`。公開 v1.0.0 の B1 は、既約な \(0<a<b\)、\(D=b-a\)、\(2\le D<a\)、\(a\equiv\pm1\pmod D\) のもと、支持内で \(0<h=bi+aj-ab<a\) の中心における三方向の厳密対数凹性を述べる。この文書は B1 のローカル形式化の記録。 [公開定理文](https://github.com/51mns/Markov-Polynomials/blob/v1.0.0/docs/THEOREMS.md#b1-two-residues-of-the-slanted-strip)

## Lean で検証した範囲

| 段階 | 定理と適用範囲 |
| --- | --- |
| Christoffel の分解と残余 | `christoffel_balanced_blocks` は床関数から定義した内部語を \(D\) 個の \((AD)^n A\) に分解する。残余は \(r_0=D\)、\(r_D=0\)、\(r_j=(-aj\bmod D)\)。[ChristoffelBlocks.lean](lean/ChristoffelBlocks.lean) |
| 帯係数 | `christoffel_coeff_eq_band_series` は \(0<h<a\) の二変数 Cohn 係数を、各占有数の形式冪級数の係数和と同定する。この段階は位相を仮定せず、既約性と \(a<b<2a\) を使う。[BandCoefficients.lean](lean/BandCoefficients.lean) |
| 経路数と Jacobi 分子 | `tail_class_count` は初期状態と同じ状態の個数 \(i\)、反対の状態の個数 \(j\)、切替え数 \(p\) を固定した経路を数える。個数は \(\binom{i}{\lfloor p/2\rfloor}\) と、\(j\) を \(\lceil p/2\rceil\) 個の正の部分に分ける組成数の積。経路の重みを足し、`phase_one_band_eq_jacobi` で剰余 \(+1\) の分子を同定する。[PathCounting.lean](lean/PathCounting.lean) · [PhaseOneCount.lean](lean/PhaseOneCount.lean) · [PhaseOneJacobi.lean](lean/PhaseOneJacobi.lean) |
| 両位相の対数凹性 | \(0<m<D\) において剰余 \(-1\) の分子は、次数 \(2m-1\) の剰余 \(+1\) の分子の反転。`jacobi_band_strictLC` が既存の負実根性と畳み込みの証明を両方の位相に適用する。[JacobiBandLC.lean](lean/JacobiBandLC.lean) |
| 剰余 0 と高さ 0 | 剰余 0 の分子は空占有で \(1\)、全占有で \((1+X)^{2D}\)。正の高さには全占有だけが寄与し、高さ 0 の二つの端点はそれぞれ係数 \(1\)。[BoundaryBands.lean](lean/BoundaryBands.lean) · [CohnSupport.lean](lean/CohnSupport.lean) |
| Cohn 行列への接続 | `farey_path_of_reduced` は任意の既約ラベルへの Farey 経路を構成する。`evw_cohn_entry_eq` は EVW 式 (35) の初期行列から計算した上右成分が、内部語の転送スカラーの \(x\) 倍になることを証明する。式 (8) の交換再帰との一致、次数 \(a+b-1\) の斉次性、および \(w=1\) の係数復元も検証した。[FareyTree.lean](lean/FareyTree.lean) · [EVWCohn.lean](lean/EVWCohn.lean) · [EVWRecurrence.lean](lean/EVWRecurrence.lean) · [EVWHomogeneity.lean](lean/EVWHomogeneity.lean) |
| EVW 分子に対する不等式 | `coordinate_minors_actual` は帯内の支持点の横・縦を覆う。`diagonal_minor_upper_below_cutoff` は \(h+D<a\) の対角を、高さ 0 の端点を含めて覆う。`diagonal_minor_lower_outside` は \(h<D\) の対角を、上隣の高さにかかわらず覆う。これらを EVW の係数に移した宣言は `evw_b1_partial`。[EVWHomogeneity.lean](lean/EVWHomogeneity.lean) · [BoundaryComparison.lean](lean/BoundaryComparison.lean) |
| 最初の切断での係数抽出 | \(a<h'<b\) の高さファイバーは一意。\(h'=a\) のファイバーは \((a,1)\) と \((0,b+1)\) で、後者の係数は \(a-1\)。したがって前者を高さ射影から復元できる。上隣の実係数は帯級数の値と、順序付き積への補正一回の和で表せることを両場合で証明した。[FirstCutoff.lean](lean/FirstCutoff.lean) · [CutoffVertex.lean](lean/CutoffVertex.lean) |
| 順序補正と有限の端の補正 | `alternatingPolynomialProduct_orderCorrection` は順序誤差を $X^a$ で因数分解する厳密な漸化式。`christoffel_block_cutoff_closed` は $X^{a+D}$ を法として、有限の端の補正とマイナス位相で必要な右下成分を含む行列の閉形式を証明する。 [BlockOrderCorrection.lean](lean/BlockOrderCorrection.lean) |
| 全積と高さ $a$ の実係数 | `christoffel_cutoff_explicit_insertion` はブロックの閉形式を全積の補正に接続する。高さ $a$ の総補正は $-2$。軸の寄与を引いた $(a,1)$ の実係数は、帯級数の延長値から $a+1$ を引いたものに等しい。 [CutoffInsertion.lean](lean/CutoffInsertion.lean) |
| 実係数の対角比較 | `evw_b1_of_nonpositive_window` は既存の横・縦・対角比較に加え、上隣の高さがちょうど $a$ の対角比較を両位相で覆う。厳密に $a<h+D<b$ の枝では、挿入和の補正が非正であるという明示仮定のもとで比較が成立する。 [CutoffComparison.lean](lean/CutoffComparison.lean) |
| 曲率の下界 | 一般の正規化列に対して、上隣の増分を吸収する二項核の曲率を検証した。公開証明の増分候補との数値比較を、両位相の内部占有、マイナス位相の剰余0、プラス位相の剰余0の二項下界について個別に証明した。 [CutoffCurvature.lean](lean/CutoffCurvature.lean) |
| 両位相の指数と因子順序 | 剰余列とブロック長を両位相で明示し、縮約後の窓に残り得る混合積の順序を証明した。 [CutoffPhases.lean](lean/CutoffPhases.lean) |
| プラス位相の切断補正 | 窓内の混合積の消滅により挿入和を単因子と順序付き対に分解し、間隔で和を取る。全 $1\le j<D$ で補正係数 $4j((2j-D)Q-2)$ を得る。[CutoffPathSum.lean](lean/CutoffPathSum.lean) · [CutoffGapSum.lean](lean/CutoffGapSum.lean) · [PlusCutoffScalar.lean](lean/PlusCutoffScalar.lean) |
| プラス位相の B1 | `evw_b1_plus` は $a=QD+1$ で公開版 B1 の高さ範囲と三方向を覆う。内部占有は Jacobi 分子の定数係数と二項核の曲率、全占有は分子の最初の二項と高さゼロの端点の直接比較を使う。[PlusCutoffComparison.lean](lean/PlusCutoffComparison.lean) · [PlusZeroCutoff.lean](lean/PlusZeroCutoff.lean) |
| マイナス位相の挿入和 | 次数 $D-1$ 未満では、状態を入れ替えた挿入和が端点二つの寄与と内部の挿入和に分かれる。内部の順序付き積と端点の寄与を足すと、全 $1\le j<D-1$ で補正係数 $4j((D-2j)P-2)$ を得る。[MinusCutoffBlocks.lean](lean/MinusCutoffBlocks.lean) · [MinusCutoffCounting.lean](lean/MinusCutoffCounting.lean) |

## 帯の有理式

帯内の各正の高さ \(h\) では、\(am\equiv h\pmod D\) を満たす占有数について、次の級数の \(t^{\lfloor h/D\rfloor}\) の係数を取る。

\[
\frac{G_m(t)}{(1-t)^{2m}},\qquad
G_m(t)=\sum_{\text{占有数}=m}2^p t^{\lfloor V/D\rfloor}(1+t)^{2m-p}.
\]

ここで \(p\) は状態の切替え数、\(V\) は切替えの高さの和。内部占有では一致する占有数は一意。剰余 0 では \(m=0,D\) が一致し、\(m=0\) の級数は定数 \(1\)。

## 公開版 B1 の終端定理

マイナス位相 $a=PD-1$ では、上隣の高さを $a+j$ と書くと、補正は $4j((D-2j)P-2)$ となる。$1\le j<D-1$ では、$j=1$ に全占有の級数、$j\ge2$ に反転 Jacobi 分子を使い、その定数項による二項核の曲率で補正を吸収する。下隣の高さがゼロの場合は、実際の各端点の係数 $1$ を使う。[MinusCutoffComparison.lean](lean/MinusCutoffComparison.lean)

最終次数 $j=D-1$ では、$X^{D-1}$ が $X^D$ を法として二乗ゼロになる。内部ブロックの同時選択と両端の寄与を一度ずつ加え、補正が $-4(D-1)((D-2)P+2)\le0$ となることを `cutoff_minus_scalar_last` で証明した。[MinusCutoffTop.lean](lean/MinusCutoffTop.lean)

`evw_b1` は、EVW の交換再帰で定義した三変数分子の係数に対して、公開版 B1 の両位相・全高さ範囲・三方向を覆う。非零の中心係数から総次数を導き、公開定理の仮定だけで比較を成立させる。`evw_b1_all_reduced` は対象となる全既約分数に対し、再帰がそのラベルに到達することも含む。対数凹性予想 6.3 全体は未解決。[EVWB1.lean](lean/EVWB1.lean)

EVW 原論文では式 (8) と定理 3.1 が交換再帰と分子の次数を、式 (35) と定理 10.1 が Cohn 行列との関係を与える。Lean では初期値を含む交換再帰を実装し、内部語との一致、斉次性、係数の同定を証明した。原論文の定理を外部仮定として加えていない。[EVW 原論文](https://armj.math.stonybrook.edu/Articles/250708-Winn/index.html)

[終端定理の内部レビュー](REVIEW.ja.md)

## 再現

Lean 4.24.0 と Mathlib `f897ebcf72cd16f89ab4577d0c826cd14afaafc7` を使用。既存の依存ファイルは [DEPENDENCIES.sha256](DEPENDENCIES.sha256) の相対パスとハッシュで固定する。リプレイでは成果物用に空の一時ディレクトリを作り、固定された Mathlib 環境で Lean ソースを再コンパイルする。

~~~sh
shasum -a 256 -c SHA256SUMS
./replay.sh /absolute/path/to/mathlib /absolute/path/to/lean
~~~

公理監査の件数と結果は [Lean.log](logs/Lean.log) の末尾に記録する。プラス位相では補正式の括弧内を $-2$ から $-3$ に、マイナス位相の最終次数では $+2$ から $+3$ に変えた対照を Lean が拒否した。[プラス位相の対照ログ](logs/NegativeControl.log) · [マイナス位相の対照ログ](logs/NegativeControlMinus.log)
