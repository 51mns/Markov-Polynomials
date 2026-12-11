# B1 cutoff correction (release candidate 3)

The rc2 source retained an error in the evaluation at \(Q=2\) of the truncated convolution sum in [INTERFACE_JA.md, §2](../research/jacobi/INTERFACE_JA.md). The previous internal review did not catch this error. The full \(F_3\) includes a fourth term, whereas the displayed lower bound retains three terms. This is an error in the proof's evaluation, not a counterexample to the theorem.

Put \(r=2D\ge8\) and \(B_n=\binom{n+r-1}{r-1}\). The correct sum is
\[
 S=B_3+rB_2+\binom r2 B_1=(7r^3+3r^2+2r)/6.
\]
At \(Q=2\) the lower bound equals \((r-1)S/(4(r+2))\). Since \((r-1)/(r+2)\ge7/10\) and \(S\ge7r^3/6\), this exceeds \(r^3/6\), which in turn exceeds \((r-2)(r-4)\) for all \(r\ge8\).

The monotonicity step preceding this evaluation still holds: the numerator minus denominator in the ratio \((Q+M+1)Q^2/((Q+1)^2(Q+2))\) is \((M-3)Q^2-5Q-2>0\) for \(M\ge7,\ Q\ge2\). The remaining factors are increasing. Hence the corrected base evaluation applies to the same entire range.

The corrected proof is included in the source. [Two new Lean declarations](../research/jacobi/MarkovJacobiAlgebra.lean) (truncated_cutoff_sum, truncated_cutoff_margin) verify the polynomial identity and the strict comparison for every real \(r\ge8\). [Standalone replay log](../logs/CUTOFF-CORRECTION.log) records successful compilation with only the standard three axioms. These checks do not formalize the full boundary proof. The theorem statement B1 is unchanged.

**Assessment:** the specific error has been repaired and the repair checked mathematically and in Lean. The repair author and this targeted recheck are not independent reviewers. This note supplements rather than replaces earlier internal review. No external peer review, canonical claim promotion, priority determination, or license approval is implied.

## Subsequent internal review of rc3

An internal reviewer separate from the repair author rederived the corrected three-term sum and its lower bound. The review checked the monotonicity in `Q`, the base comparison at `Q=2`, and the surrounding branches `Q=1`, `D=2`, and `D=3`. The reviewer found no additional defect in this correction. This targeted check covered the corrected comparison and its branches. External peer review has not taken place.
