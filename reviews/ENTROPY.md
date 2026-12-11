# Entropy and interior proof audit

Reviewed frozen source 5e49b465 at the pinned source snapshot. This is an independent internal, read-only mathematical audit. Source files were preserved. The reviewer read the saved verification records and did not perform a fresh Lean compilation.

**Finding.** No actionable mathematical gap was identified in the entropy theorem or the fixed-relative-interior comparison. The quantitative interior cutoff is consistent with its displayed estimates. Release text must retain denominator growth, the open coefficient domain, fixed-slope analyticity, and the distinction between the analytic proof and the algebraic replay.

## Exact problem and theorem scope

EVW §7 takes reduced fractions converging to a slope alpha, scales coefficient coordinates by the denominator, and places the limit in the open region N_alpha. Q.1 asks for independence from the approximating sequences. The authors explicitly single out irrational slopes in their conjectured answer. Q.2 asks for analytic properties and conjectures strict concavity on that open region. Their definition uses a limsup. [Evans–Veselov–Winn, Section 7, equations (26)–(28), Q.1 and Q.2](https://armj.math.stonybrook.edu/Articles/250708-Winn/index.html)

The manuscript's Theorem 1 at `entropy_review/ENTROPY_MANUSCRIPT.md:36` proves a usual limit for every reduced approximation with b_n tending to infinity and scaled coordinates tending to an interior point. It also proves real analyticity in the two coefficient coordinates and a negative definite Hessian for each fixed alpha in [0,1]. This answers the denominator-growth, open-interior version of Q.1 and Q.2. At irrational alpha, denominator growth is automatic. At rational alpha, it is an additional explicit assumption relative to the literal wording of Q.1. The manuscript already flags this at lines 34 and 363.

The theorem includes endpoint slopes 0 and 1. The arbitrary-word block bounds are uniform, and the transformed finite polygons converge with a positive margin on each compact subset of the limiting interior, including those endpoints. No lower bound on alpha or on 1-alpha is required for this interior statement. Analyticity or differentiability in alpha is not established. Boundary values and all-size coefficient log-concavity are outside the theorem.

## Transfer limit, including rational rotations

The coding and normalization at `ENTROPY_MANUSCRIPT.md:238` pass review.

- The h-th D occurs at ceil((a+b)h/a), yielding the stated floor-difference rotation coding.
- Because gcd(a,a+b)=1, cyclic starting phases visit every point r/(a+b) exactly once. Fixed-block coding is constant on the half-open grid intervals, so the cyclic frequency equals its Lebesgue phase frequency exactly.
- For a limiting rational or irrational rotation parameter, each fixed block coding converges at every phase except finitely many limiting breakpoints. Bounded convergence therefore supplies the block-frequency limit at rational slopes too.
- Boundary removal and cyclic-to-linear windows cost O(R/L). The contracted memory approximation costs O(q^R), uniformly on the real tilt box. The order of limits, first word length and then R, is valid and does not require a frequency-convergence rate uniform in R.

A useful check is the rational pressure formula. At a reduced limiting slope alpha=r/s, the limiting rotation word is periodic of period r+s. Consequently its pressure per denominator is `(1/s) log rho(M_period)`. Cyclic phase shifts give the same Perron eigenvalue. The endpoints give f_0=log rho(A) and f_1=log rho(AD). These formulas agree with the frequency argument and explain why an irrational-mixing hypothesis is unnecessary.

## Analytic convergence and positive Hessian

`ENTROPY_MANUSCRIPT.md:164` constructs the complex logarithm by the row-ratio recurrence. On a compact real box, every letter has positive entries, each new real ratio belongs to one common compact interval, and the derivative of the log-ratio map has modulus uniformly less than one. A fixed small complex perturbation stays within a common tube by the geometric error estimate. The sum of holomorphic normalization increments gives a single logarithm agreeing with the real partition function. Its size is O(L), and its fixed derivatives are O(L) by Cauchy estimates.

At `ENTROPY_MANUSCRIPT.md:256`, local boundedness in this common tube and compact-uniform real convergence justify Montel subsequences. The uniqueness step from an open real rectangle is valid in several complex variables by applying the one-variable identity theorem successively. Thus the whole sequence converges holomorphically and all fixed derivatives converge. This step is necessary for the claimed limiting Hessian and is explicitly present.

The three-letter conditional witnesses at lines 123–162 have exponent differences (1-2h,0) and (-h,1), with determinant of absolute value one. All witness probabilities have a positive box-dependent lower bound. Conditional variances add after fixing block endpoints; total variance dominates their average. This gives the positive definite O(L) covariance lower bound for every word. Cauchy estimates give the upper bound. Dividing by b, using L/b tending to 1+alpha, and passing derivatives to the limit preserves a strictly positive lower Hessian bound on every tilt compact.

## Finite and limiting saddles

The support-function argument at `ENTROPY_MANUSCRIPT.md:282` is complete. Positive integer coefficients yield the coercive lower bound delta L times the tilt norm. The estimate Q_H(1,1)<=2*3^L bounds the objective at zero, so every finite saddle for a target at distance at least delta L lies in one compact box. Full-dimensional covariance gives uniqueness.

The transformed polygon inequalities at lines 264–280 are the correct substitution of k=a+b-1-i-j. At alpha=0 or 1, redundant limiting inequalities do not cause a problem for an interior compact. The ball condition remains uniform after scaling back by b.

Compact saddle subsequences and derivative convergence prove that grad f_alpha reaches every point of the limiting interior. Strict convexity gives uniqueness. The coefficient limit then follows from exact tilting and the local central limit estimate, whose logarithmic contribution is O(log b/b). The Legendre formula has the correct sign, E=inf(f-z dot lambda), and differentiation gives Hess E=-(Hess f)^(-1). The affine coordinate map has invertible Jacobian, so it preserves negative definiteness. The compact upper Hessian bound gives strong concavity on compact convex subsets. No extra essential-smoothness assumption is being used silently.

## Fourier lattice, tails and weighted differences

The determinant-one witnesses establish the full Z^2 lattice directly. The torus-distance estimate controls the characteristic function on the entire square [-pi,pi]^2, excluding additional alias peaks. Conditional independence given all block endpoints is valid, and averaging preserves the uniform modulus bound.

The local Taylor remainder is O(L*norm(theta)^3), while covariance is bounded below by cL. Thus its integrated error in dimension two is O(L^(-3/2)), against a central probability of order L^(-1). This proves eventual positivity even without assuming saturation.

For the coefficient minor, `middle/REPORT_JA.md:82` retains the factor 2(1-cos(e dot theta)) before integration. The Gaussian main term is

    [e^T B_L^(-1)e] / [2 pi L^2 sqrt(det B_L)].

The cubic characteristic remainder receives an additional quadratic factor and integrates to O(L^(-5/2)). The fourth-order cosine replacement costs O(L^(-3)). The whole-torus tails are exponential. Therefore the arithmetic centered difference is positive uniformly for targets at fixed relative boundary distance and any fixed nonzero integer direction. Arithmetic-geometric comparison and exact tilt cancellation give the coefficient log-concavity minor. An unweighted local CLT alone would not suffice, but the weighted estimate is present.

## Explicit interior cutoff

The constants in `frontier/QUANTITATIVE_JA.md:11`–`76` were checked algebraically through their displayed inequalities. In particular the block bounds give Sigma>=4 beta L and characteristic decay exp(-beta L norm(theta)^2). The complex tube radius, contraction budget and Cauchy bounds imply the stated A and V. The weighted integral error is at most `4 A norm(e)^2 beta^(-7/2) L^(-5/2)`, while the main term is at least `norm(e)^2/(2 pi V^2 L^2)`. The resulting sufficient length is bounded by exp(800/delta).

The corollary requiring boundary distance at least 800L/log L follows by taking delta=distance/L. It is an effective interior condition, with very large constants. It gives no uniform bound for boundary layers outside that condition and no effective first index for an arbitrary convergent coefficient sequence without rates of convergence.

## Evidence and release wording

The frozen records identify four middle Lean algebra lemmas, four quantitative Lean algebra lemmas, exact checks of all 32 three-letter endpoint/word cases, 36 rotation-frequency checks, and separately labeled floating-point saddle diagnostics. The printed axiom lists contain propext, Classical.choice and Quot.sound. These records support the algebra and formula checks. Rotation-limit convergence, the common complex tube, Montel convergence, saddle limits and Fourier integrals remain handwritten proofs. This reviewer has not independently rerun those tools or supplied an external mathematical review.

A release-safe result is the following.

> For every fixed limiting slope alpha in [0,1], reduced fractions with denominators tending to infinity and coefficient coordinates converging to an interior point have a sequence-independent normalized logarithmic coefficient limit. At fixed alpha the limit is real analytic in the coefficient coordinates, with negative definite Hessian. Separately, coefficients at fixed relative distance from the finite Newton boundary are eventually strictly log-concave in all three principal directions, with the displayed effective interior condition.

No uncorrected proof blocker was found. Keep the manuscript's pending literature-priority assessment and external-review status explicit. The complete entropy theorem and complex/Fourier analysis have not been formalized in Lean.
