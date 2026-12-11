# E1: formal verification of interior coefficient entropy

This addendum formalizes Theorem 1 (E1) in [Markov-Polynomials v1.0.0](https://github.com/51mns/Markov-Polynomials/tree/v1.0.0). It does not replace that release, prove B1/I1 as part of this addendum, or extend the valid region of E1.

`AIMath.Markov.publicEVW_entropy_theorem` in `EntropyPublicCoordinates.lean` accepts any reduced sequence of positive fractions below one, with denominators tending to infinity and slope tending to a fixed α in [0,1]. It works with arbitrary integer coefficient sites whose scaled coordinates converge inside the published open Newton polygon. The original EVW coefficient is eventually positive and the limit of its log divided by the denominator is independent of both approximating sequences. The same canonical entropy is jointly real analytic with a negative definite Hessian in the original two coordinates. The manuscript's strong concavity claim on compact convex interior subsets is included (the formal product norm implies the equivalent Euclidean claim after reducing the positive constant).

Neither uniform convergence of the coefficient exponent over compact sets of moving targets nor regularity in α is claimed. Proof dependencies from the B1 and I1 workstreams are included only as necessary for E1, not to announce a result in either workstream. The Evans–Veselov–Winn paper is [cited at its source](https://armj.math.stonybrook.edu/Articles/250708-Winn/index.html); no paper content or assets are redistributed.

## Replay

Required: Lean 4.24.0, Python 3, Git, `shasum`, and a local checkout of [Mathlib](https://github.com/leanprover-community/mathlib4/tree/f897ebcf72cd16f89ab4577d0c826cd14afaafc7) at the pinned commit, with its Lake dependencies available. Obtain these separately. No upstream source tree, binaries, build objects or unpublished logs are included.

```sh
shasum -a 256 -c SHA256SUMS
./replay-public-theorem.sh /absolute/path/to/mathlib4 /absolute/path/to/lean
```

The optional `E1_MATHLIB_CACHE` may point to matching Mathlib objects. No E1 project object is reused. The audited run built all 80 modules with no errors, warnings, or `sorryAx`. The terminal axioms are `propext`, `Classical.choice`, and `Quot.sound`.

Credit: AIMath Project; AI tools assisted proof development and formalization. This package reports a Lean kernel check, not peer review. See `PROVENANCE.md` and `RIGHTS.md`.
