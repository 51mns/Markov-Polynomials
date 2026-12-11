# Formal verification of the published B1 theorem

This supplement formalizes the existing [v1.0.0 B1 theorem](https://github.com/51mns/Markov-Polynomials/blob/v1.0.0/docs/THEOREMS.md#b1-two-residues-of-the-slanted-strip), without extending it. For reduced `0<a<b`, let `D=b−a` with `2≤D<a`, and assume `a≡±1 (mod D)`. At any supported center of height `0<h=bi+aj−ab<a`, the three adjacent coefficient minors of the EVW Markov numerator are strictly positive. This includes the first cutoff. Centers at or above the cutoff and other residue classes are not covered. In particular, this is not a proof of EVW Conjecture 6.3 as a whole.

The final declarations are [`evw_b1` and `evw_b1_all_reduced`](reliability-b1-minus/lean/EVWB1.lean). The former applies to the exchange recurrence at any path with the given label. The latter proves that every reduced fraction in scope is reached and that the specified comparisons hold on the resulting numerator. The recurrence, Farey labels, homogeneity, and transfer-coefficient identification are included in the proof. The original paper is a mathematical source, not an extra Lean axiom.

The proof modules derive from the [pinned internal source snapshot](SOURCE-COMMIT.log), including eight hash-pinned companion inputs (seven Lean sources and one Python build helper). Only these inputs, the fixed source modules, and their reproduction material are distributed here. No Mathlib source, dependency caches, binaries, unrelated research, or private review correspondence is included.

## Reproduce

Use Lean 4.24.0 and a built Mathlib checkout at `f897ebcf72cd16f89ab4577d0c826cd14afaafc7`. The relative package directories are required by the replay script. Run:

```sh
cd research/b1-lean/reliability-b1-minus
shasum -a 256 -c SHA256SUMS
./replay.sh /absolute/path/to/mathlib /absolute/path/to/lean
```

The fixed snapshot's [clean replay](reliability-b1-minus/logs/Lean.log) records 53 Lean source files and 171 audited declarations, with only the standard axioms reported by Lean. The changed-formula negative controls are separate [plus-phase](reliability-b1-minus/logs/NegativeControl.log) and [minus-phase](reliability-b1-minus/logs/NegativeControlMinus.log) records; these are expected failures, not errors in the positive replay.

The [internal proof review](reliability-b1-minus/REVIEW.ja.md) is not external peer review. The full Lean claim here concerns B1 only, not the E1 or I1 analytic arguments. Cite AIMath Project; なしみるく provided human research direction and project coordination. The development and internal review used AI assistance.
