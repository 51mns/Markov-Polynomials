# Statements and proof scope

Write \(P_{a/b}(u,v,w)=\sum A_{ij}u^iv^jw^{a+b-1-i-j}\) for the ordinary Evans–Veselov–Winn Markov numerator, \(0<a<b\) reduced. Use the adjacent directions \((1,0),(0,1),(1,-1)\) in \((i,j)\). A comparison at a point with a neighbor outside the support uses zero for that neighbor. [Definitions and Cohn representation](https://armj.math.stonybrook.edu/Articles/250708-Winn/index.html)

## E1. Interior entropy

Fix \(\alpha\in[0,1]\). Define
\[
 \mathcal N_\alpha=\{(\xi,\eta):\xi>0,\ \eta>0,\ 
          \xi+\alpha\eta>\alpha,\ \xi+\eta<1+\alpha\}.
\]
If reduced \(a_n/b_n\to\alpha\), \(b_n\to\infty\), and
\((i_n/b_n,j_n/b_n)\to(\xi,\eta)\in\mathcal N_\alpha\), then the corresponding coefficients are eventually positive and
\[
 \lim_{n\to\infty} b_n^{-1}\log A_{i_nj_n}(a_n/b_n)
   = \mathcal H_\alpha(\xi,\eta).
\]
The limit is independent of the sequences under these hypotheses. In the two coefficient coordinates, for fixed \(\alpha\), \(\mathcal H_\alpha\) is real analytic with a negative definite Hessian. The scope is the open scaled polygon. [Complete proof](../research/entropy_review/ENTROPY_MANUSCRIPT.md) · [Internal proof review](../reviews/ENTROPY.md)

## I1. Eventual interior log-concavity

Let \(H\) be any \(A,D\) word, \(L=|H|\), and let \(\mu\) be a lattice point in the interior of its finite Newton polygon in \((i,k)\), where \(k=a+b-1-i-j\) for Markov numerators. Write \(d=\operatorname{dist}(\mu,\partial K_H)\) for its Euclidean distance to the polygon boundary, with \(K_H\) the finite Newton polygon. For each fixed \(\delta>0\), the three adjacent minors are strictly positive for all sufficiently large \(L\) and \(d\ge\delta L\), with a threshold uniform over the words. A sufficient explicit bound for \(0<\delta\le1\) is \(L\ge \exp(800/\delta)\). The directions in \((i,k)\) are \((1,0),(1,-1),(0,-1)\). The finite comparison follows from the centered weighted Fourier difference. The exact theorem is replayable in Lean 4 from the [I1 proof supplement](../research/i1_lean/README.md). [Full proof](../research/middle/REPORT_JA.md) · [English quantitative proof](../research/entropy_review/I1_QUANTITATIVE_EN.md) · [Original explicit bound](../research/frontier/QUANTITATIVE_JA.md) · [Internal proof review](../reviews/ENTROPY.md)

## B1. Two residues of the slanted strip

For reduced \(0<a<b\), let \(D=b-a\), \(2\le D<a\), \(a\equiv1\) or \(-1\pmod D\), and \(h=bi+aj-ab\). At every supported center with \(0<h<a\), the three adjacent minors are strictly positive. This includes the first cutoff \(h+D\ge a\) when it occurs. For \(1\le m<D\) the phase-\(+1\) strip numerator has a Jacobi factorization with negative real roots, and the phase-\(-1\) formal strip numerator is its coefficient reversal; this is not a reversal claim about the actual coefficients above the cutoff. The diagonal step \((i,j)\mapsto(i+1,j-1)\) increases \(h\) by \(D\). The correction compares the coefficient at that specific site, not the sum over its height. For example, when \(h+D=a\), the actual upper coefficient is \(3a-1\), not the layer sum \(4a-2\). There is no assertion for centers at or above height \(a\), or for other residue classes. [Factorization](../research/jacobi/REPORT_JA.md) · [Cutoff proof](../research/jacobi/INTERFACE_JA.md) · [Internal proof review](../reviews/BOUNDARY.md)

## Supporting material

- [Transfer identities and diagonal derivations](../research/REPORT_JA.md) give the two-state and Farey context. The separate third- and fourth-diagonal derivations are recorded as supporting material.
- [Arbitrary-phase channel identities](../research/spectral/CHANNELS_JA.md), [all-channel cyclic expansion](../research/parallel10/04_channels_JA.md), and [normalization preservation](../research/normalized/POISSON_JA.md) describe the exact transfer structure.
- [Quantified high strip quotients](../research/normalized/DEEP_JA.md), [sparse occupancy](../research/parallel10/00_SPARSE_JA.md), [large denominator gaps](../research/parallel10/00_GAPS_RATIO_JA.md), and [thin-slope comparison](../research/parallel10/00_THIN_CLOSURE_JA.md) state additional bounded or asymptotic scopes. These retain the research-level reviews and the hypotheses in the individual notes.
- [Finite Newton certificate example](../research/jacobi/PHASE_TWO_JA.md) explains how an algebraic degree bound plus coefficient computation proves a whole infinite family. The independent finite comparisons have a separate evidentiary role.

E1, I1, and B1 have mathematical proof text and fresh internal reviews. The original snapshot checks named supporting lemmas. The separate B1 and I1 supplements formalize their stated scopes. [Reproduction and evidence labels](REPRODUCE.md) · [Unresolved and held results](OPEN.md)
