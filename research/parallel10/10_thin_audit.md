# Independent audit of the thin-slope, large-defect candidate

Reviewed `parallel10/08_thin_large_defect_JA.md` read-only. The pressure scaling, saddle equations, Hessian determinant, and Fourier error orders are consistent. Two short additions below make the block and weighted-error steps explicit. They supply the needed uniformity when epsilon is arbitrarily small relative to the defect count i.

## Pressure and saddle

With epsilon=i/b, the conjugated A matrix is I+epsilon N+O(epsilon^2), uniformly with fixed-order derivatives on real compact (t,s) sets and a common complex neighborhood. Its two eigenvalues are separated by epsilon times a positive continuous function on the real compact. Thus the major projector and its complement are bounded after conjugation. A long run gives

    Atilde^g = lambda^g [P + (mu/lambda)^g (I-P)].

Here g epsilon is asymptotic to i/a and tends to infinity. The limiting overlap through D is positive, as is the major-projector endpoint overlap. The per-run logarithmic errors are uniformly O(exp(-c i/a)); their fixed derivatives add factors polynomial in i/a. Summing over a runs gives O_r(a), which is o(i). This uses no assumption that a exp(-c i/a) tends to zero.

The formulas for the saddle and Hessian in (4) are correct. In particular det Hess(ell)=exp(2t)/(s^2+4exp(t))^2>0. Because the target is i(1,k/b), the C^2 error o(i) gives the real saddle in a fixed neighborhood of (t_z,s_z). Derivatives through order three are O(i) there. This is enough for the local Fourier estimate below. The complex argument should explicitly retain a fixed neighborhood independent of epsilon and i, as the candidate states.

## A direct route to the block bound

At a block of R=floor(1/epsilon) A letters, retain only paths that use ordinary w on diagonal state 1 visits. Switches have conjugated weights epsilon exp(t) upward and epsilon downward. All retained path weights with at most three switches are a constant times epsilon to the number of switches, times w^K, uniformly on the compact saddle set. The full conditional block entry has positive upper and lower bounds because Atilde^R converges to exp(N).

For endpoint states 00, the all-zero path gives an atom of positive conditional mass. One excursion has I=1, K in an interval of length proportional to R, and order R possible starting positions at each K. Its conditional mass at every such K is at least c/R. Endpoint states 11 have the all-w atom and a zero-state excursion with the same bounds.

For endpoint states 10, the one-switch family has fixed I=0 and mass at least c/R at each K in an interval of length proportional to R. The three-switch family has I=1. To obtain a pointwise lower bound, choose its first two switch times in two disjoint intervals of length R/64, choose K in another interval of length R/64, and solve for the third switch time. The intervals can be centered so that the solved third time remains strictly after the second and before R for every choice. There are order R^2 paths at each K, each of weight comparable to epsilon^3, giving mass at least c/R. Endpoint states 01 follow by interchanging the two states, with the two I levels shifted to 1 and 2. Integer rounding is harmless once R is sufficiently large.

From any lower bound c/R across consecutive K values, carve a submeasure with exactly constant masses c'/R on that interval. This avoids needing any unproved regularity of the full family weights. For each endpoint condition there are two such submeasures, or one atom and one such submeasure, with I values differing by one.

For small (theta,eta), eta=psi/epsilon, the phase differences of these submeasures have a uniformly positive two-dimensional Gram matrix. Hence the squared characteristic modulus loses at least c(theta^2+eta^2). On a fixed compact annulus in (theta,eta), their limiting continuous-time distributions have modulus strictly below one. At large |eta|, the carved uniform submeasure has characteristic modulus bounded by C/(R|psi|), using the geometric sum and |sin(psi/2)|>=|psi|/pi for |psi|<=pi. Its mass is bounded below, so it gives a fixed loss. These statements prove (5), uniformly for all four endpoint conditions, and conditioning on all block endpoints proves (6).

## The far-frequency estimate retains the needed width

For the coefficient row j=i or i plus/minus one, enlarge the u radius by eta=|psi|/epsilon. This argument must be uniform in the argument of u on that enlarged circle. The perturbation term in the eigenvalue equation has size O(epsilon |psi|), while the unperturbed roots are separated by at least c|psi| for |psi|>=M epsilon. On circles of radius B epsilon, first choose B large, then M large. Rouche gives roots of modulus at most 1+C epsilon and separation at least c'|psi|.

After conjugation, the off-diagonal projector entries are bounded by O(|psi|)/|psi| and O(epsilon)/|psi|. The D matrices and the two boundary vectors are also uniformly bounded, including the enlarged u radius. The partition function at the real saddle is at least 1. Cauchy extraction therefore gives the row bound C^(i+a) eta^(-j) in (7).

For the pure K direction, integrate the extracted j=i row with 1-cos(psi)<=psi^2/2. Changing variables psi=epsilon eta gives

    integral_far <= C^(i+a) epsilon^3 integral_M^infinity eta^(2-i) d eta
                 = O(epsilon^3 exp(-c i)).

For the two directions with nonzero I displacement, extract the rows i,i-1,i+1 separately. Their unweighted tail integrals are O(epsilon exp(-c i)). Since a=o(i), a fixed sufficiently large M absorbs the C^(i+a) factor. These estimates impose no lower bound on epsilon in terms of i.

## Local remainder at the pure K direction

Write xi=(theta,psi/epsilon). At the exact saddle, uniformly on a fixed small disk,

    log Phi = -(i/2) xi^T Sigma_i xi + O(i |xi|^3),
    |Phi - Gaussian| <= C i |xi|^3 exp(-c i |xi|^2).

The Fourier Jacobian is epsilon. For a pure K step, retain

    1-cos(psi) <= epsilon^2 eta^2/2.

The local characteristic-function remainder is then bounded by

    C epsilon^3 i integral_R2 |xi|^5 exp(-c i |xi|^2) dxi
      = O(epsilon^3 i^(-5/2)).

Replacing 1-cos(psi) by psi^2/2 costs O(epsilon^5 i^(-3)). Both are o(epsilon^3/i^2)=o(i/b^3). In the remaining bounded-eta annulus, the block bound gives O(epsilon^3 exp(-c i)). The extracted far tail has the same order from the preceding section. The Gaussian quadratic term has a uniformly positive coefficient because Sigma_i and its inverse have bounded positive eigenvalues. Therefore D_(0,1)>0 eventually.

For a step with nonzero I coordinate, the same calculation gives a main term of order epsilon/i^2 and remainder O(epsilon i^(-5/2))+O(epsilon exp(-c i)). Thus the three directions in the candidate have positive centered arithmetic differences, implying their log-concavity minors are positive after the common exponential tilt cancels.

## Finding and scope

No contradiction or remaining error-order obstruction was found. The candidate's full claim still depends on recording the positive path families and the common complex-neighborhood pressure argument as genuine uniform lemmas. The additions above provide bounded proofs of the Fourier points rather than numerical evidence. They do not cover bounded i, k/b approaching 0 or 1, or the transition i comparable to a. No new Lean compilation or external review was performed.
