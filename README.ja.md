# Markov 多項式の係数エントロピー

*[AIMath Research](https://github.com/51mns/AIMath-Research) の一部 · AI を利用した数学研究*

[English](README.md)

> **v1.0.0 を基にした研究スナップショット・外部査読未実施。** 元のリリースには手証明を収録しています。その後の Lean 4 補足資料では、[E1：内部のエントロピー](formalization/e1/README.md)、[I1：内部の漸近的対数凹性](research/i1_lean/README.md)、[B1：剰余 ±1 の斜め帯](research/b1-lean/README.md) を各定理の記載範囲で形式検証しました。v1.0.0 のタグは変更していません。

主成果は、極限傾きを固定したときに、Markov 多項式の係数エントロピーが近似列によらず定まることです。極限 Newton 多角形の内部で、エントロピーは係数の二つの座標について厳密凹かつ実解析的です。Evans–Veselov–Winn の第7節の漸近的な問いに対応します。**同論文の係数対数凹性予想6.3は未解決です。** [原論文](https://armj.math.stonybrook.edu/Articles/250708-Winn/index.html)

## 英文プレプリント

[PDF](paper/markov.pdf) · [TeX原稿](paper/markov.tex) · [検算と再現手順](paper/README.md)

E1とI1を一つの原稿にまとめ、B1の境界帯がどこを補うかを第8節で説明しています。検算スクリプトは既約分数21件で経路の重みと行列の正規化を照合します。

## 主成果　内部エントロピー

極限傾き `α ∈ [0,1]` を固定します。既約分数 `aₙ/bₙ → α`、`bₙ → ∞` とし、尺度化した係数座標は開いた極限 Newton 多角形の内部へ収束するとします。対応する係数は十分先で正となり、`bₙ⁻¹ log Aᵢⱼ` は傾きと極限の係数座標だけで決まる値に収束します。傾きを固定したときの係数座標に関する Hessian は負定値です。 [正確な定理文](docs/THEOREMS.md#e1-interior-entropy) · [手証明](research/entropy_review/ENTROPY_MANUSCRIPT.md) · [内部レビュー](reviews/ENTROPY.md)

## 対数凹性の部分定理

| 結果 | 現在の範囲 | 限界 |
| --- | --- | --- |
| I1: 内部の最終的な対数凹性 | 相対境界距離 `δ > 0` を固定すると、Newton 多角形の境界から十分離れたすべての係数で、三方向の隣接小行列式が転送語に一様に狭義正となります。`0 < δ ≤ 1` に対する十分条件は `L ≥ exp(800/δ)` です。[I1 の記述](docs/THEOREMS.md#i1-eventual-interior-log-concavity) · [証明と上限](research/middle/REPORT_JA.md) · [定量的主張](research/frontier/QUANTITATIVE_JA.md) · [内部レビュー](reviews/ENTROPY.md) | 内部に限り、境界や閾値未満の全長を扱いません。 |
| B1: 斜め帯の最初の二剰余 | `D = b−a`、`2 ≤ D < a`、`a ≡ ±1 (mod D)` とする。支持内の中心で帯の高さが `0 < h < a` なら、最初の切断が起こる場合を含め三方向の隣接小行列式が狭義正となります。[B1 の記述](docs/THEOREMS.md#b1-two-residues-of-the-slanted-strip) · [因子分解](research/jacobi/REPORT_JA.md) · [切断証明](research/jacobi/INTERFACE_JA.md) · [内部レビュー](reviews/BOUNDARY.md) · [形式証明](research/b1-lean/README.md) | 定理が扱う剰余類はこの二つに限られます。 |

### 追加の部分的な範囲

| 範囲 | 記録された主張 | 限界 |
| --- | --- | --- |
| 疎な占有数と切断 | `p = A/D`、`ν = floor(pm)`、`C = 96·32²·34²` とする。`ν ≥ 1` かつ `D p min(p, 1−p) > C m⁵` なら、すべての `n ≥ ν` で正規化対数凹性が狭義に成り立ちます。`1 ≤ pm < 2`、`m ≥ 3` では `D > C m⁷` が全深さへの十分条件です。別ノートは占有数 `D`、`D−1` の最初の切断比較と、`m = 2,3` の全深さ厳密結果を扱います。 | 一般の低占有数 `n < ν`、後続の切断窓、任意の `m` は含みません。 |
| 薄い傾きと大きな連分数間隔 | 薄い傾きと大きな連分数間隔について、指定された漸近仮定のもとで三方向の比較が最終的に狭義に成り立つことを示す別ノートがあります。 | すべての傾き・深さ・間隔を含まず、全予想に対する一様な有限上限も与えません。 |
| スペクトルチャネルの構造恒等式 | Christoffel 語の対称性から巡回トレース表示と小固有値チャネルの記述が得られます。スペクトル剰余には記載された高次の零点があります。 | 単独のチャネルでは正規化小行列式が負になる場合があります。正値性には全チャネルとその混合小行列式が必要で、この恒等式だけでは全体の対数凹性は証明されません。 |

### 未解決の範囲

現在の十分条件は、すべての既約分数と格子点に対する一様な証明にはまとまりません。低深さ `n < floor(Am/D)` の一般例、高密度の斜め領域、後続の切断窓、複数の角が同時に退化する場合が残っています。固定分子 `a = 2` と `a = 3,4` の別証明候補は追加レビュー待ちであり、この README で主要定理として掲げる範囲には含めません。[保留中の候補レビュー](reviews/BOUNDARY.md)を参照してください。全予想を有限検算に帰着する有効な有限上限も得られていません。[未解決問題](docs/OPEN.md)を参照してください。

### Mirror-Markov との関係

本リポジトリが扱うのは上記原論文の算術的な係数問題です。[Mirror-Markov](https://github.com/51mns/Mirror-Markov)とは別の研究で、同リポジトリは[Bittmann らの論文 arXiv:2602.14802](https://arxiv.org/abs/2602.14802) §§6.1–6.3 に関連する mirror-Markov の再構成を扱います。

### 再現、出典、査読

- [定理一覧](docs/THEOREMS.md)
- [再現手順](docs/REPRODUCE.md)
- [文献と来歴](docs/LITERATURE.md)
- [未解決問題](docs/OPEN.md)
- [レビュー記録](reviews/README.md)
- [ファイルチェックサム](SHA256SUMS)

[従来の Lean 再現ログ](logs/REPLAY.log) は代数補題を対象とし、エントロピーや鞍点解析全体の形式化ではありません。後から公開した形式証明の仮定と再現手順は [E1](formalization/e1/README.md)、[I1](research/i1_lean/README.md)、[B1](research/b1-lean/README.md) を参照してください。厳密な有限証明書と有限検算には、それぞれ明示した適用範囲があります。外部査読は未実施です。

### 帰属と AI の利用

引用名義は **AIMath Project** です。**なしみるく**は人間の貢献者として、研究方針の策定とプロジェクト運営を担当しました。証明探索と原稿の作成支援、内部検証、Lean 証明と Python 検算の実装支援に AI を利用しました。研究内容と主張には人間の貢献者が責任を負います。

### 引用と権利

引用時は **AIMath Project (2026)**, *The Entropy of Markov Polynomial Coefficients and Partial Log-Concavity Results*, [v1.0.0](https://github.com/51mns/Markov-Polynomials/releases/tag/v1.0.0) と表記してください。[引用情報](CITATION.cff) · [ライセンス一覧](LICENSE) · [適用範囲](RIGHTS.md)
