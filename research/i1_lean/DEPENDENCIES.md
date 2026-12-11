# Dependency and edit map

| Pin | Role |
| --- | --- |
| `a4b0c2ead2ac4d282c7354990f1552186db2fb88` | Public v1.0.0 baseline; `MarkovMiddleBounds.lean` is byte-identical to its public source. |
| `0827ecc6dbfd88203d71acdbb646350c7619eeaa` | Frozen B1-origin foundational coding/EVW recurrence dependencies, not a B1 terminal result. |
| `93d075249a14b98fcd2b92c108b0e9ca104571bd` | Shared actual complex-log and Cauchy scaffold. |
| `1ee0dd6ff943c38c1a7cd376e2a2709c8454e782` | Actual finite tilt/saddle and support geometry (local subset only; no entropy limit module). |
| `81ed14042aab946e6c6c0ddff30f73848c2692c7` | Verified qualitative terminal numerical-support scaffold. |
| `61996373404f18a8732200dc8b4a01cf1eb62c36` | Verified explicit I1 and literal Newton-boundary result; basis of this export. |

Lean and Mathlib are external pins (see README). Toolchain binaries, public
repository snapshots, third-party papers, dependency sources and build objects
are not vendored. `MODULES.txt` lists only transitive project dependencies from
the literal boundary terminal module. Of the 52 Lean sources, only
`UniformI1.lean` and `ExplicitBoundary.lean` change relative to the numerical pin:
their import prelude is adjusted and a modification notice is added to remove the qualitative Christoffel sequence
and E1-specific coding dependencies from this release slice. All theorem
bodies are unchanged. Original hashes vs. proposed hashes appear in
`PROJECTION.txt`. Broad historical build scripts and unrelated audit logs are
not part of this publication projection.
