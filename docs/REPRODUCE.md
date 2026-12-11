# Reproduce the release checks

The repository is source-only. Work in a clean checkout or a fresh extraction. The replay scripts use Python's standard library and a prebuilt Mathlib checkout.

| Dependency | Pinned or tested version |
|---|---|
| Lean | 4.24.0, commit 797c613eb9b6d4ec95db23e3e00af9ac6657f24b |
| Mathlib | f897ebcf72cd16f89ab4577d0c826cd14afaafc7, with its pinned Lake dependencies built |
| Python | 3.14.7 used for the clean release replay |
| Runtime | macOS arm64 used for the recorded run |

Build the pinned Mathlib checkout using its own toolchain and instructions. The checkout must contain Mathlib's compiled library and the compiled libraries under its Lake package directories. Then run from the repository root, passing two absolute paths.

~~~sh
./replay.sh /absolute/path/to/mathlib /absolute/path/to/lean core
./replay.sh /absolute/path/to/mathlib /absolute/path/to/lean extended
~~~

Core replays the interior entropy/interior comparison algebra and transfer diagnostics, the quantitative interior algebra and shear checks, and the Jacobi factorization, first cutoff and phase-two certificates. Extended also replays the spectral, normalization and latest strip campaign. The legacy replay files under individual research directories remain available for the indicated proof families. The script reads and checks the [SHA-256 manifest](../SHA256SUMS) first. To replay the separately distributed Farey and fixed-diagonal algebra, run `./research/verify.sh` with the same absolute paths. The results appear in the [foundation log](../logs/FOUNDATIONS.log).

## What each kind of evidence establishes

- **Hand proof** gives the universal or asymptotic statement, including its hypotheses. The complex contraction, pressure limit, saddle point, Fourier integrals and Legendre transform are proved in prose.
- **Lean replay** checks named algebraic lemmas in the distributed sources. Inspect the printed axiom lists in [the clean log](../logs/REPLAY.log). These modules do not encode the complete analytic proofs. The separate [B1 supplement](../research/b1-lean/README.md) provides a complete replay for the B1 theorem only.
- **Exact polynomial certificate** evaluates every coefficient in a proven finite basis, with degree bounds established before interpolation. Its strength depends on the written identification and domain reduction.
- **Finite check** independently compares formulas or data on specified inputs. Floating-point saddle diagnostics are labeled numerical and have no proof role.

The fixed-numerator archives used Python 3.12.13, SymPy 1.14.0 (mpmath 1.3.0) and, for a=2, Lean 4.24.0 with the same Mathlib. See the [separate replay summary](../logs/NUMERATOR-ARCHIVES.md).

The rc3 correction adds two algebraic declarations to the existing Jacobi module. The core replay checks both. See [correction and scope](../reviews/CUTOFF-CORRECTION.md) and [standalone compilation log](../logs/CUTOFF-CORRECTION.log). The earlier full replay log is retained as historical evidence for the unchanged source; it does not include the new declarations.


### Exact interior I1 supplement

Run `./research/i1_lean/replay.sh /absolute/mathlib /absolute/lean` with
the pinned Lean 4.24.0 and Mathlib toolchain. See the [I1 proof supplement](../research/i1_lean/README.md)
for the explicit cutoff, original integer EVW coefficients and replay audit.
This supplement is separate from the legacy core/extended algebraic replay.
