# Fixed-numerator archive replay

The original archive bytes were hash-checked and CRC-tested, then extracted into fresh directories. This summarizes the replay without distributing the private archive or the original runtime paths.

| Archive or original draft | SHA-256 |
| --- | --- |
| AIMath_Markov_a2_2026-12-10.zip | 70cb2f5662a58800f1c1c83db1a8882a5db349da16e1f5b3bc187d4a3398f0f3 |
| AIMath_Markov_a2_Revised_2026-12-10.md | 262772a50ada51bb461844cda6a6a1e727f734ef94e0e8cae389cab6671e1cd1 |
| AIMath_Markov_a34_Replay_2026-12-10.zip | f772b7c63c5e9c91854f3db390d37c43c60851824567345e1d1d2cd1e8d25f37 |

Environment: Python 3.12.13, SymPy 1.14.0 and mpmath 1.3.0; Lean 4.24.0 and the Mathlib pin in [reproduction](../docs/REPRODUCE.md).

- **a=2.** Run the original replay with its Lean option. All 56 manifest records matched, all six Python checks exited 0, and the two original Lean modules freshly compiled. The exact arithmetic and named Lean lemmas were replayed.
- **a=3,4.** Run the original Python replay. All 12 scripts exited 0, the regenerated JSON was byte-identical, and both implementations agreed on all 23 Newton-array hashes. The original certificate set has 507 expressions. The replay confirms those files and computations.

These records accompany the proof candidates. The argument translating the certificates into all reduced denominators and all three coefficient directions is assessed separately in the [boundary review](../reviews/BOUNDARY.md).
