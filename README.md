# The Entropy of Markov Polynomial Coefficients

*Part of [AIMath Research](https://github.com/51mns/AIMath-Research) · AI-assisted mathematics*

[日本語](README.ja.md)

> **Research snapshot based on v1.0.0 · No external peer review.** The original release gives hand proofs. Later, separate Lean 4 supplements formalize the stated results for [E1 interior entropy](formalization/e1/README.md), [I1 eventual interior log-concavity](research/i1_lean/README.md), and [B1 slanted-strip residues ±1](research/b1-lean/README.md). The v1.0.0 tag is unchanged.

The main result is a sequence-independent entropy limit for Markov polynomial coefficients at a fixed limiting slope. The entropy is strictly concave and real analytic in the two interior coefficient coordinates. This addresses the asymptotic questions in §7 of Evans–Veselov–Winn. **Their coefficient log-concavity Conjecture 6.3 remains open.** [Source paper](https://armj.math.stonybrook.edu/Articles/250708-Winn/index.html)

## English preprint

[Read the PDF](paper/markov.pdf) · [LaTeX](paper/markov.tex) · [Coordinate checks and build instructions](paper/README.md)

The new manuscript combines E1 and I1. Section 8 explains where the separate B1 strip result applies. The finite checks reproduce the marked-path and matrix normalizations at 21 reduced slopes.

## Main result: interior entropy

Fix a limiting slope `α ∈ [0,1]`. For reduced `aₙ/bₙ → α` with `bₙ → ∞`, let the scaled coefficient coordinates converge to a point of the open limiting Newton polygon. The coefficients are eventually positive and `bₙ⁻¹ log Aᵢⱼ` converges to a function of the slope and the limiting coordinates alone. At fixed `α`, its Hessian in the coefficient coordinates is negative definite. [Exact statement](docs/THEOREMS.md#e1-interior-entropy) · [Hand proof](research/entropy_review/ENTROPY_MANUSCRIPT.md) · [Internal proof review](reviews/ENTROPY.md)

## Partial log-concavity results

| Result area | Current scope | Limit |
| --- | --- | --- |
| I1: Eventual interior log-concavity | For each fixed relative boundary distance `δ > 0`, all three neighboring coefficient minors are strictly positive sufficiently far inside the Newton polygon, uniformly over the transfer words. A sufficient bound for `0 < δ ≤ 1` is `L ≥ exp(800/δ)`. [I1 statement](docs/THEOREMS.md#i1-eventual-interior-log-concavity) · [Proof and bound](research/middle/REPORT_JA.md) · [Quantified statement](research/frontier/QUANTITATIVE_JA.md) · [Internal review](reviews/ENTROPY.md) | Interior only; not a result for the boundary or for every length below the threshold. |
| B1: First two slanted-strip residues | For `D = b−a`, `2 ≤ D < a`, and `a ≡ ±1 (mod D)`, every supported center with strip height `0 < h < a` has three strictly positive neighboring minors, including the first cutoff when it occurs. [B1 statement](docs/THEOREMS.md#b1-two-residues-of-the-slanted-strip) · [Factorization](research/jacobi/REPORT_JA.md) · [Cutoff proof](research/jacobi/INTERFACE_JA.md) · [Internal review](reviews/BOUNDARY.md) · [Formal proof](research/b1-lean/README.md) | Covers only these two residue classes. |

### Additional partial regimes

| Area | Recorded scope | Limit |
| --- | --- | --- |
| Sparse occupancy and cutoff | With `p = A/D`, `ν = floor(pm)`, and `C = 96·32²·34²`, if `ν ≥ 1` and `D p min(p, 1−p) > C m⁵`, normalized log-concavity is strict for every `n ≥ ν`; if `1 ≤ pm < 2`, `m ≥ 3`, then `D > C m⁷` suffices at all depths. Separate notes cover first-cutoff comparisons at occupancies `D`, `D−1` and all-depth exact results for `m = 2,3`. | General low occupancies `n < ν`, later cutoff windows, and arbitrary `m` remain open. |
| Thin slopes and large continued-fraction gaps | Additional notes prove eventual strict three-direction comparisons under their stated asymptotic hypotheses. | The hypotheses do not cover all slopes, depths, or gap sizes and give no uniform finite bound for the full conjecture. |
| Structural channel identities | Christoffel-word symmetry gives a cyclic-trace representation and describes the small spectral channels; the spectral remainder has a stated high-order zero. | An individual channel can have a negative normalized minor. Positivity requires the combined channels and mixed minors; the identity alone proves no global log-concavity. |

### What remains open

The available sufficient conditions do not combine into a uniform proof over all reduced fractions and lattice points. General cases in the low-depth region `n < floor(Am/D)`, high-density slant regions, later cutoff windows, and simultaneous corner degeneracies remain unresolved. Separate fixed-numerator proof candidates for `a = 2` and `a = 3,4` are held for further review and are not included in the theorem scope advertised here; see [the held-candidate review](reviews/BOUNDARY.md). No effective finite bound reducing the full conjecture to a finite check is known in this work. See [the open-problems note](docs/OPEN.md).

### Relationship to Mirror-Markov

This repository concerns the arithmetic coefficient problem in the source paper above. It is separate from [Mirror-Markov](https://github.com/51mns/Mirror-Markov), which studies a mirror-Markov reconstruction related to §§6.1–6.3 of [Bittmann et al., arXiv:2602.14802](https://arxiv.org/abs/2602.14802).

### Reproduction, sources, and review

- [Theorem inventory](docs/THEOREMS.md)
- [Reproduction guide](docs/REPRODUCE.md)
- [Literature and provenance](docs/LITERATURE.md)
- [Open problems](docs/OPEN.md)
- [Review record](reviews/README.md)
- [File checksums](SHA256SUMS)

The [original replay log](logs/REPLAY.log) covers supporting algebraic lemmas, not the full entropy or saddle-point analysis. For the later formal results and exact hypotheses, see the separate replay guides for [E1](formalization/e1/README.md), [I1](research/i1_lean/README.md), and [B1](research/b1-lean/README.md). Exact finite certificates and diagnostic runs have their own scope in the reproduction guide. External peer review has not been conducted.

### Attribution and AI use

Cite the work under **AIMath Project**. **なしみるく** contributed the human research direction and project coordination. AI systems assisted with proof exploration and drafting, internal verification, and implementation of Lean proofs and Python checks. The human contributors are responsible for the research claims.

### Citation and rights

Cite **AIMath Project (2026)**, *The Entropy of Markov Polynomial Coefficients and Partial Log-Concavity Results*, [v1.0.0](https://github.com/51mns/Markov-Polynomials/releases/tag/v1.0.0). See [citation metadata](CITATION.cff), the [license index](LICENSE), and the [scope of rights](RIGHTS.md).
