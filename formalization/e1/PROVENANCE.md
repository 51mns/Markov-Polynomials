# Provenance

- Public release baseline: Markov-Polynomials v1.0.0 (a4b0c2ead2ac4d282c7354990f1552186db2fb88). The bundled `fixed-i1/MarkovMiddleBounds.lean` is byte-identical to `research/middle/MarkovMiddleBounds.lean` in that baseline; the standard license texts are also copied unmodified from that release.
- Verified E1 source checkpoint: f1ac3583e5289cf0445191d2ef888ee2c65ac29d (local verification snapshot). All 80 Lean files, the replay script, and the Python build helper are byte-identical to the validated E1 source manifest; no import or theorem body is altered for this projection.
- `fixed-b1/`: frozen original AIMath coding and EVW recurrence dependencies from 0827ecc6dbfd88203d71acdbb646350c7619eeaa.
- `fixed-e1/`: verified pressure, complex analytic branch, and support/saddle dependencies, including E1 checkpoints 1ee0dd6ff943c38c1a7cd376e2a2709c8454e782 and ff4d55cf37297988b8f08a3bea72aefa6264a323.
- `fixed-i1/`: reused original project covariance and Fourier estimates, fixed in the a3c99f9 and 81ed140 slices, with earlier input modules pinned by the source manifest.
- Root Lean files: actual coefficient limit, joint regularity, and public statement. Main intermediate checkpoints are the C²/Hessian slice (ce591a3) and the joint analytic core (3ae7e11bda3e4edfdfc903066e0a7a389f5da378).
- Lean 4.24.0 and pinned Mathlib are external Apache-2.0 code dependencies. Only imports, toolchain references, and mathematical citations are included; no vendored files from either dependency.
