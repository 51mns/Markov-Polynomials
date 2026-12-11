# I1: strict adjacent minors of the original Markov numerator

This source-only formalization supplement is based on AIMath Project's public
[Markov-Polynomials v1.0.0](https://github.com/51mns/Markov-Polynomials/tree/v1.0.0)
(commit `a4b0c2ead2ac4d282c7354990f1552186db2fb88`) and the verified numerical
I1 source `61996373404f18a8732200dc8b4a01cf1eb62c36`. It is not external peer
review or a new inequality. This supplement verifies I1; B1 and E1 have separate supplements.

## What it proves

In `lean/ExplicitBoundary.lean`, for the actual marked `A,D` word and
`L=H.length`, let `c=(i,k)` be a lattice point in the interior of the
finite Newton polygon. The hypotheses are exactly
`0<δ≤1`, distance from `c` to the Euclidean frontier at least `δL`,
and `L ≥ exp(800/δ)`. The three directions are
`(1,0), (1,-1), (0,-1)`. The two terminal declarations are
`AIMath.Markov.I1.explicitFiniteWord_I1_of_boundary_distance` and
`AIMath.Markov.I1.explicitFiniteEVW_I1_of_boundary_distance`; the latter
constructs both nonnegative integer neighbor triples on the correct
degree plane before proving the strict minor. The equivalent closed-ball
versions are in `lean/ExplicitI1.lean`. For the nonnumerical result,
`uniformFiniteWord_I1` gives one existential cutoff for each positive δ.

### Alignment with the published statement

- The ordinary EVW numerator is the homogeneous polynomial
  `P(u,v,w) = Σ A[i,j] u^i v^j w^(a+b-1-i-j)`. Put
  `k=a+b-1-i-j`; Lean uses the exact unscaled integer
  `MvPolynomial (Fin 3) ℤ`, with variables in the order `(u,v,w)`.
  Farey labels of the Cohn recurrence use `(a,a+b)` for the public slope
  `a/b`; the internal Christoffel word has `a+b-2` letters (after the
  Boolean convention adjustment). Thus the degree is `L+1`. The EVW entry
  takes the finite recurrence path `turns` and its checked Farey-label
  equation as inputs; the included `farey_path_of_reduced` supplies such a
  path for every reduced public slope `0<a<b`.
- The transfer `P_H(x,1,w)=(1,x)M_H(x,w)·1` is the same word expansion;
  `true` selects the matrix with the extra `w` in its bottom-right entry
  (`A` in the published proof), `false` selects `D`. The Newton polygon
  is the convex hull of projected exponent pairs of allowed paths.
  Each allowed path contributes one and each excluded path zero, so this
  equals the hull of precisely the nonzero coefficient sites.
- If `e=(d_i,d_k)`, the positive direction in `(i,j)) is
  `(d_i,-d_i-d_k)`. The three listed `(i,k)` directions are therefore
  `(1,-1), (1,0), (0,1)` in `(i,j)`, respectively. Reversing the sign
  simply exchanges the two neighbors. The distance is *Euclidean in (i,k)*;
  the slope map does not preserve Euclidean distance in the other coordinates.
- The output is the strict, **unscaled** minor
  `Δ = A[i,j]^2 − A[(i,j)-e] A[(i,j)+e] > 0` (with `e` expressed in
  the corresponding coordinates). In the proof, the correlation kernel is
  `2(1−cos(e·θ))`, the torus integral is normalized by `(2π)^−2`,
  and it yields `D=2p0−p−−p+` under the common exponential tilt.
  `D>0` and nonnegativity imply `p0²>p−p+` by AM–GM. The tilt factor
  and partition denominator cancel identically before comparing the original
  integer coefficients. The margin parameter δ is a positive fraction of
  word length, not a distance to a boundary in a transformed metric.
- Outside the coefficient support, the relevant site coefficient is zero.
  Under the asserted cutoff the radius is at least 2, so the two adjacent
  degree-plane triples are not additional assumptions. No claim is made
  for smaller lengths, all coefficient sites, or unproved log-concavity
  conjectures. The prose reformulation with distance at least
  `800L/log L` is not separately named as a declaration in this bundle.

## Replay

Use Lean 4.24.0 (commit `797c613eb9b6d4ec95db23e3e00af9ac6657f24b`),
Mathlib commit `f897ebcf72cd16f89ab4577d0c826cd14afaafc7` with its pinned
Lake dependencies built, and Python 3. Replay is source-only and builds each
project module in a new empty temporary Lean output directory. The tested
system was macOS arm64; no portability claim beyond toolchain compatibility.

~~~sh
shasum -a 256 -c SHA256SUMS
./replay.sh /absolute/path/to/mathlib /absolute/path/to/lean
~~~

Use the pinned Mathlib project's upstream build/cache instructions to
populate its dependencies; the replay compiles any requested Mathlib
objects missing from the local object view. The optional complete
Mathlib-only cache does not supply project oleans.
The audit requires the four named terminal declarations and permits only
`propext`, `Classical.choice`, and `Quot.sound`; no `sorryAx` is accepted.
See [replay results](logs/FRESH-I1.log), [dependency pins](DEPENDENCIES.md)
and [rights and provenance](RIGHTS.md).
