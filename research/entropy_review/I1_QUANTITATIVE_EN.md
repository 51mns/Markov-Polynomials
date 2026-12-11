# I1: an explicit finite-size interior threshold

This is an English rendering, with checked constants, of the fixed I1 quantitative proof in Markov-Polynomials v1.0.0, [research/frontier/QUANTITATIVE_JA.md](../frontier/QUANTITATIVE_JA.md). It does not change the result or constitute a complete Lean proof. Use alongside the [transfer notation and three-letter block lemma](ENTROPY_MANUSCRIPT.md#3-uniform-bounds-for-arbitrary-words). The argument below is mathematical proof text, not a claim of complete Lean coverage.

Let H be an arbitrary word in A and D of length L. Set Q_H(x,w)=(1,x)M_H(x,1,w)1 and let K_H be the convex hull of its support in the (i,k) coordinates. If an integer point μ lies in the interior of K_H and its Euclidean distance to the boundary is at least δL, where 0<δ≤1, then L≥exp(800/δ) suffices for strict coefficient log-concavity in the three directions (1,0), (1,−1), (0,−1).

**Tilt and torus estimates.** At the saddle λ, the support-function estimate gives ||λ||≤(log 3+(log 2)/L)/δ<2/δ. Take T=exp(2/δ). On this tilt box, each of the three chosen block paths has conditional probability at least p=T^(−6)/32. Write β=p²/100. Conditioning on block endpoints, the three-letter variance and torus estimates show that Σ≥4βLI and |φ(θ)|≤exp(−βL||θ||²) on [−π,π]². Indeed the respective constants are at least p²/18 and p²/(9π²), using at least L/6 blocks for L≥6. The selected transitions are those of the three-letter block argument in Lemma 2. Centering does not affect characteristic-function modulus.

**Uniform complex logarithm.** With ζ the logarithmic row ratio, its real trajectory lies in [−log(2T²),log(2T²)]. Each fraction in the difference defining the derivative with respect to ζ has numerator-to-complement ratio between 1/(4T⁴) and 4T⁴; consequently the real derivative has modulus at most 1−2/(5T⁴). Put r=1/(256T⁴). When |Δζ|≤r and the tilt changes by at most r in sup norm, each positive summand is multiplied by exp(z) with |z|≤2r. Hence the absolute change of either fraction is at most 8r/(1−4r)≤16r; the complex derivative stays below 1−1/(4T⁴) in modulus. The logarithms are taken on the right half-plane throughout. Varying the tilt alone at real ζ changes the log-ratio map by at most eight times the tilt perturbation. The smaller tilt radius s=r/(64T⁴) therefore keeps every perturbed ratio within r of the real trajectory by induction: the initial difference is at most s, and the step bound is (1−1/(4T⁴))r+8s<r. The log normalization increments, including the terminal increment, have real baseline arguments in [1/T,6T³], with complex additive logarithmic errors less than one. Their absolute values are at most 8 log T, giving |F_H|≤16L log T on this smaller polydisc. One-variable Cauchy estimates along real unit directions yield Σ/L≤VI and
`|R(θ)|≤A L ||θ||³` for ||θ||≤s/2, where V=32(log T)s^(−2), A=32(log T)s^(−3), and R is the centered logarithm minus its Gaussian quadratic term.

**The weighted comparison.** Put G(θ)=exp(−θᵀΣθ/2), K(θ)=2(1−cos(e·θ)), and r₀=β/A≤s/2. Inside the disc of radius r₀ the cubic remainder absorbs at most βL||θ||² of Gaussian decay, so
`|φ−G|≤A L||θ||³ exp(−βL||θ||²)`.
Outside the disc both characteristic-function modulus on the torus and Gaussian modulus on the plane are bounded by exp(−βL||θ||²). The global inequalities K≤||e||²||θ||² and |K−(e·θ)²|≤||e||⁴||θ||⁴/12 bound the weight and its replacement. Normalize integrals by (2π)^(−2). For j=3,4,5 the normalized radial moment of order j against exp(−q||θ||²) is at most q^(−(j+2)/2), since Γ((j+2)/2)/(4π)≤1. First compare the integrands on the small disc and then bound both tails using 1≤||θ||/r₀:
```
error ≤ ||e||²(A β^(−7/2) + 2 r₀^(−1) β^(−5/2)) L^(−5/2)
       + (||e||⁴/12) β^(−3) L^(−3)
      ≤ 4 A ||e||² β^(−7/2) L^(−5/2).
```
Here the last inequality uses ||e||²≤2 for the three stated directions, A≥1, β≤1, and L≥1. For a fixed nonzero e outside these directions, the displayed first error bound still proves eventual positivity with an e-dependent threshold.

The Gaussian main term is at least ||e||²/(2πV²L²), hence √L≥16πAV²β^(−7/2) makes the error at most half the main term. The remaining arithmetic–geometric-mean and exact tilt cancellation give the stated strict minor.

**Numerical constant.** Substitution gives A=2⁴⁷(log T)T²⁴, V=2³³(log T)T¹⁶ and β^(−1)=102400T¹². Use π<4, 102400<2¹⁷, and log T≤T to get (16πAV²β^(−7/2))²≤2³⁵⁷T²⁰²≤exp(761/δ)<exp(800/δ), as desired. The effective bound is deliberately large and is not a claimed minimal threshold.
