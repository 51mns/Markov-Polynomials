# Primary sources and novelty boundary

## Original problem

S. J. Evans, A. P. Veselov and B. Winn, *Arithmetic and Geometry of Markov polynomials*, Arnold Mathematical Journal 12(3), 2026. DOI 10.56994/ARMJ.012.003.005. Definitions 6.1–6.2 specify the three-direction log-concavity tested in conjecture 6.3. Theorems 3.2 and 10.1 provide the Newton polygon and the generalized Cohn representation. [Journal article](https://armj.math.stonybrook.edu/Articles/250708-Winn/index.html)

- Theorem 6.4 covers Markov–Fibonacci polynomials \(P_{1/b}\). Theorem 6.6 gives \(j=1\) and \(i+j=a+b-2\). Theorem 6.7 gives \(i+j=a+b-3\) for \(a/b\le3/5\). Theorem 4.2 already supplies coefficient formulas for the relevant low-defect slices. Overlap with those coefficient formulas is expected in any new comparison. [EVW Sections 4 and 6](https://armj.math.stonybrook.edu/Articles/250708-Winn/index.html)
- Section 7 formulates the entropy via a limsup, asks about sequence independence and analytic properties, and proves strict concavity for the \(1/b\) sequence. E1 addresses the denominator-growth and open-interior version of Q.1 and Q.2 for each fixed limiting slope. I1 uses a separate local coefficient comparison with a weighted error estimate. [EVW Section 7](https://armj.math.stonybrook.edu/Articles/250708-Winn/index.html)

## Follow-up results

- Sam J. Evans, *Saturation of Markov Polynomials*, arXiv:2604.18333v1, proves that every lattice point of the Newton polygon occurs, using weighted snake graphs. This classifies the support. [Preprint](https://arxiv.org/html/2604.18333v1)
- Mikhail Dalinger, *Markov Polynomials and Cohn Matrices*, arXiv:2612.09660v1, proves the Factor 4 conjecture, an arithmetic divisibility theorem in the critical triangle. The concluding remarks cite Ali Romman's separate proof. [Dalinger](https://arxiv.org/html/2612.09660v1) · [Romman's proof](https://github.com/aliromman/math/tree/main/conjectures/MarkovFactorFour)
- Bittmann et al.'s *Mirror Markov* work concerns a different polynomial tree. The corresponding Lean repository identifies its own conjectures 6.1–6.3. [Mirror Markov paper](https://arxiv.org/html/2602.14802v1) · [Mirror Markov verification repository](https://github.com/51mns/Mirror-Markov)

## Standard inputs and potential contributions

Jacobi orthogonality, zero locations and the explicit finite expansion used in B1 are classical. The specific step to examine for priority is the strip-numerator factorization and its use with the signed cutoff term. The transfer-matrix pressure, exponential tilting, Fourier inversion and Gaussian approximation in E1/I1 are standard methods. The candidate contribution is the uniform control for the varying Christoffel words and the resulting statement about individual coefficients. [NIST DLMF 18.5.8](https://dlmf.nist.gov/18.5.E8) · [DLMF 18.2(vi)](https://dlmf.nist.gov/18.2.vi) · [DLMF 18.3](https://dlmf.nist.gov/18.3)

The focused search found no primary source proving the full EVW conjecture 6.3 and no matching source for the precise E1, I1 and B1 statements. This is a provisional priority assessment. Each mathematical claim has its own proof and review status.
