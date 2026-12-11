# Interior entropy of Markov polynomials

Research manuscript prepared for mathematical review. The starting proof is fixed in the earlier research snapshot, under middle/REPORT_JA.md. This manuscript supplies a standalone argument and adds real analyticity in the coefficient coordinates. The analytic proofs are handwritten. The available Lean files verify several algebraic inequalities used in the underlying argument. External review and a literature priority assessment remain pending.

## Abstract

Let \(P_{a/b}(u,v,w)\) be the numerator of a Markov polynomial and let \(A_{ij}(a/b)\) be its coefficient at \(u^iv^jw^{a+b-1-i-j}\). We prove that, as the denominator tends to infinity, the logarithm of an interior coefficient divided by the denominator has a limit determined by the limiting slope and the limiting coefficient coordinates. For each fixed limiting slope in \([0,1]\), the resulting entropy is real analytic and has negative definite Hessian throughout the interior of the scaled Newton polygon. The proof uses the positive two-state transfer matrices associated with the Christoffel word. Three-letter blocks give a uniform covariance lower bound and uniform decay of the characteristic function away from the origin. Contraction of the row-ratio maps gives a common complex neighborhood for the logarithmic partition functions. Rotation coding determines the limiting pressure, and a uniform saddle-point estimate transfers that pressure to individual coefficients.

## 1. Statement and normalization

For relatively prime integers \(0<a<b\), write
\[
 P_{a/b}(u,v,w)
 =\sum_{i,j} A_{ij}(a/b)\,u^iv^jw^{a+b-1-i-j}.
\tag{1}
\]
The coefficients are nonnegative integers. The Newton polygon in the \((i,j)\) coordinates is
\[
 \Delta_{a/b}
 =\{(i,j)\in\mathbb R_{\ge0}^2:
       bi+aj\ge ab,\quad i+j\le a+b-1\}.
\tag{2}
\]
We use the generalized Cohn representation of these numerators and the Newton polygon description proved by Evans, Veselov and Winn. These are the two inputs from the theory of Markov polynomials. Their Section 7 asks whether the entropy depends only on the limiting slope and coordinates, and whether it is strictly concave. Theorem 1 answers the denominator-growth version of Question 1 and the strict-concavity question on the open polygon. [Evans–Veselov–Winn, Theorems 3.2 and 10.1 and Section 7](https://armj.math.stonybrook.edu/Articles/250708-Winn/index.html)

For \(\alpha\in[0,1]\), define
\[
 \mathcal N_\alpha
 =\{(\xi,\eta)\in\mathbb R^2:
       \xi>0,\ \eta>0,\ \xi+\alpha\eta>\alpha,\
       \xi+\eta<1+\alpha\}.
\tag{3}
\]
The growth assumption on denominators in the following theorem is essential to the stated continuum limit.

**Theorem 1.** Fix \(\alpha\in[0,1]\). There is a function
\[
 \mathcal H_\alpha:\mathcal N_\alpha\longrightarrow\mathbb R
\]
with the following properties. Suppose that \(a_n,b_n\) are relatively prime, \(0<a_n<b_n\), \(b_n\to\infty\), \(a_n/b_n\to\alpha\), and \(i_n,j_n\) are integer coordinates with
\[
 (i_n/b_n,j_n/b_n)\longrightarrow(\xi,\eta)\in\mathcal N_\alpha .
\]
Then \(A_{i_nj_n}(a_n/b_n)>0\) for all sufficiently large \(n\), and
\[
 \lim_{n\to\infty}\frac1{b_n}
          \log A_{i_nj_n}(a_n/b_n)
       =\mathcal H_\alpha(\xi,\eta).
\tag{4}
\]
The function \(\mathcal H_\alpha\) is real analytic, and its Hessian is negative definite at every point of \(\mathcal N_\alpha\). On every compact convex subset it satisfies a strong concavity inequality with a positive constant.

The analyticity assertion concerns \((\xi,\eta)\) with \(\alpha\) fixed. This manuscript establishes no differentiability assertion in the slope parameter.

## 2. Transfer matrices and path measure

Set
\[
 A(u,v,w)=\begin{pmatrix}v&u\\v&u+w\end{pmatrix},
 \qquad
 D(u,v,w)=\begin{pmatrix}v+w&u\\v&u\end{pmatrix}.
\tag{5}
\]
Let
\[
 W_{a/b}=\prod_{h=1}^a
       A^{\lceil bh/a\rceil-\lceil b(h-1)/a\rceil}D.
\tag{6}
\]
Its first letter is \(A\) and its last letter is \(D\). Denote its interior by \(H_{a/b}\), of length \(L=a+b-2\). If \(M_H\) is the matrix product in the order of the letters of \(H\), then
\[
 P_{a/b}(u,v,w)=(v,u)M_{H_{a/b}}\binom11.
\tag{7}
\]

For completeness, the matrix normalization in (7) follows directly from the generalized Cohn construction. Conjugating the matrices there by \(\operatorname{diag}(1,x)\), with \(u=x^2,\ v=y^2,\ w=z^2\), gives the letters in (5). The initial Cohn matrices become \(A\) and \(AD\). The ceiling word in (6) concatenates in the Farey order. To check this, if \(a/b<c/d\) and \(bc-ad=1\), put \(g=a+c,\ h=b+d\). For \(0\le j\le a\) and \(0\le k\le c\),
\[
 \frac{hj}{g}=\frac{bj}{a}-\frac{j}{ag},
 \qquad
 \frac{h(a+k)}g=b+\frac{dk}c-\frac{c-k}{cg}.
\]
The subtracted quantity is smaller than \(1/a\) or \(1/c\), respectively, so it preserves the relevant ceilings. Thus the child word is the ordered concatenation of its parent words. The parent \(0/1\) contributes a single \(A\). The generalized Cohn theorem therefore identifies \(P_{a/b}\) with the upper right entry of \(AM_HD\), divided by \(u\). The first row of \(A\) is \((v,u)\), and the second column of \(D\) is \(u(1,1)^\mathsf T\), which proves (7). [Evans–Veselov–Winn, Theorem 10.1](https://armj.math.stonybrook.edu/Articles/250708-Winn/index.html)

We will first work with any word \(H\) of length \(L\), and set
\[
 Q_H(x,w)=(1,x)M_H(x,1,w)\binom11,\qquad
 F_H(\lambda)=\log Q_H(e^{\lambda_1},e^{\lambda_2}).
\tag{8}
\]
The polynomial \(Q_H\) has nonnegative integer coefficients. A path has states \(s_0,\ldots,s_L\in\{0,1\}\). An ordinary transition into state \(s\) has weight \(x^s\). At a letter \(A\), a transition \(1\to1\) also has a marked choice of weight \(w\). At a letter \(D\), a transition \(0\to0\) has that choice. The initial state has weight \(x^{s_0}\). Expanding the matrix entries into these alternatives gives each path a monomial \(x^Iw^K\). The coefficient of \(x^iw^k\) counts paths with \((I,K)=(i,k)\).

For a real vector \(\lambda\), weighting paths by \(e^{\lambda_1I+\lambda_2K}\) and normalizing by \(Q_H\) defines a probability measure. Write \(Y=(I,K)\) for its exponent vector. Then
\[
 \nabla F_H(\lambda)=\mathbb E_\lambda Y,\qquad
 \nabla^2F_H(\lambda)=\operatorname{Cov}_\lambda(Y).
\tag{9}
\]

## 3. Uniform bounds for arbitrary words

Every constant in this section may depend on a prescribed compact box \(B\subset\mathbb R^2\) of real parameters. It is independent of \(H\) and \(L\).

**Lemma 2.** There are constants \(c,C,r>0\) such that, for every word of length \(L\ge6\) and every \(\lambda\in B\),
\[
 cL I\preceq \nabla^2F_H(\lambda)\preceq CL I,
\tag{10}
\]
and
\[
 \left|\mathbb E_\lambda e^{\,\mathrm i\theta\cdot Y}\right|
       \le e^{-cL\|\theta\|^2}
       \quad(\theta\in[-\pi,\pi]^2).
\tag{11}
\]
The function \(F_H\) extends holomorphically to a common complex neighborhood of \(B\). On a possibly smaller such neighborhood,
\[
 |F_H|\le C(L+1),\qquad
 \|\partial^\beta F_H\|\le C_\beta(L+1)
\tag{12}
\]
for every fixed multi-index \(\beta\).

**Proof.** Consider three consecutive letters, conditioned on the states at both ends. Let \(h=1\) if the central letter is \(A\), and let \(h=0\) if it is \(D\). Let \(s_3\) be the right endpoint. The following three microstates are allowed for every choice of the endpoints. Both internal states are \(h\), and all transitions are ordinary, giving exponent \((2h+s_3,0)\). Replacing the first internal state by \(1-h\), with all transitions ordinary, gives exponent \((1+s_3,0)\). Keeping both internal states at \(h\) and marking the middle transition gives exponent \((h+s_3,1)\). Their two differences from the first are
\[
 (1-2h,0),\qquad(-h,1).
\tag{13}
\]
Their determinant has absolute value one.

Put
\[
 \eta=\min_{\lambda\in B}\min(1,e^{\lambda_1},e^{\lambda_2}),
 \qquad
 \Lambda=\max_{\lambda\in B}\max(1,e^{\lambda_1},e^{\lambda_2}),
 \qquad p=\eta^3/(32\Lambda^3).
\]
For fixed endpoint states the number of three-letter microstates is at most \(4\cdot2^3=32\). Each has weight between \(\eta^3\) and \(\Lambda^3\), so each selected microstate has conditional probability at least \(p>0\).

If \(Z\) is the block exponent and \(Z'\) is an independent copy, the identity
\(\operatorname{Var}(v\cdot Z)=\mathbb E[(v\cdot(Z-Z'))^2]/2\) gives
\[
 \operatorname{Var}(v\cdot Z)\ge
 p^2\{v_1^2+(v_2-hv_1)^2\}\ge p^2\|v\|^2/3.
\tag{14}
\]
Its characteristic function satisfies
\[
 1-|\phi_Z(\theta)|^2\ge
 2p^2\{1-\cos\theta_1+
                 1-\cos(\theta_2-h\theta_1)\}.
\tag{15}
\]
Let \(d(t)\) be the distance to \(2\pi\mathbb Z\). Use
\(1-\cos t\ge2d(t)^2/\pi^2\) and
\(d(\theta_2)\le d(\theta_2-h\theta_1)+d(\theta_1)\).
For \(\theta\in[-\pi,\pi]^2\), (15) implies
\[
 |\phi_Z(\theta)|
   \le\exp\{-2p^2\|\theta\|^2/(3\pi^2)\}.
\tag{16}
\]
Partition the word into \(\lfloor L/3\rfloor\) consecutive blocks and a remainder. Condition on all block endpoints, the initial state, and the complete remainder path. The block microstates are then independent. Conditional variances add, and total variance is at least their conditional average. Conditional characteristic functions multiply, and the triangle inequality gives (11) after averaging. This proves the lower bound in (10).

For the analytic assertions, let \(\zeta\) be the logarithm of the second component divided by the first component of a positive row vector. Multiplication by a letter with entries \(m_{rs}(\lambda)\) changes this logarithm by
\[
 g(\zeta,\lambda)=
 \log(m_{01}+m_{11}e^\zeta)-
 \log(m_{00}+m_{10}e^\zeta).
\tag{17}
\]
The starting value is \(\zeta_0=\lambda_1\). For real parameters, the new ratio lies between \(m_{01}/m_{00}\) and \(m_{11}/m_{10}\). Choose one compact interval containing all these logarithms, all starting values from \(B\), and 0. On this interval,
\[
 \partial_\zeta g=
 \frac{m_{11}e^\zeta}{m_{01}+m_{11}e^\zeta}-
 \frac{m_{10}e^\zeta}{m_{00}+m_{10}e^\zeta}
\]
has absolute value at most \(q_0<1\). Both fractions lie strictly between 0 and 1, and compactness gives the uniform inequality.

By compactness, all logarithms in (17) have holomorphic branches in one complex neighborhood of the real interval and parameter box. Shrink this neighborhood so that \(|\partial_\zeta g|\le q<1\), and bound the parameter derivatives there. Comparing a perturbed iterate with its real counterpart gives
\[
 |\zeta'_j-\zeta_j|
    \le q|\zeta'_{j-1}-\zeta_{j-1}|+C\|\nu\|
\tag{18}
\]
when the parameter perturbation is \(\nu\). The initial difference is \(|\nu_1|\). Choosing a fixed small radius makes the geometric bound from (18) stay inside the neighborhood at every step. The radius is independent of the number and order of letters.

The logarithm of the first component accumulates the increments
\(\log(m_{00}+m_{10}e^{\zeta_{j-1}})\). Therefore
\[
 F_H(\lambda)=
 \sum_{j=1}^L\log(m_{00}^{(j)}+
                         m_{10}^{(j)}e^{\zeta_{j-1}})
       +\log(1+e^{\zeta_L})
\tag{19}
\]
defines a holomorphic logarithm on that fixed neighborhood. Each summand is uniformly bounded, proving the first part of (12). Cauchy estimates on a smaller neighborhood give the derivative bounds. The second derivative bound and (9) prove the upper bound in (10). ∎

**Lemma 3.** Let \(\lambda\in B\) satisfy \(\nabla F_H(\lambda)=\mu\in\mathbb Z^2\), and write \(\Sigma=\nabla^2F_H(\lambda)\). Uniformly over these words and parameters,
\[
 \Pr_\lambda(Y=\mu)
   =\frac{1}{2\pi\sqrt{\det\Sigma}}+O_B(L^{-3/2}).
\tag{20}
\]
In particular this probability is \(\Theta_B(L^{-1})\) for sufficiently large \(L\).

**Proof.** The centered characteristic function is
\[
 \phi(\theta)=
 \exp\{F_H(\lambda+\mathrm i\theta)-F_H(\lambda)
                       -\mathrm i\theta\cdot\mu\}.
\]
Lemma 2 and Taylor's theorem give, in a fixed neighborhood of zero,
\[
 \phi(\theta)
 =\exp\{-\theta^\mathsf T\Sigma\theta/2+R(\theta)\},
 \qquad |R(\theta)|\le CL\|\theta\|^3.
\tag{21}
\]
Choose a fixed radius so small that the cubic bound can absorb at most a fixed fraction of the quadratic decay. The inequality \(|e^R-1|\le |R|e^{|R|}\) then shows that the difference from the Gaussian is bounded by
\[
 CL\|\theta\|^3e^{-c'L\|\theta\|^2}.
\]
Its two-dimensional integral is \(O(L^{-3/2})\). Outside this radius (11) gives an exponentially small integral. Fourier inversion on the full square \([-\pi,\pi]^2\), followed by the usual Gaussian integral, proves (20). The eigenvalue bounds in (10) give the final statement. ∎

## 4. The limiting pressure

**Proposition 4.** For each \(\alpha\in[0,1]\) there is a real analytic function \(f_\alpha:\mathbb R^2\to\mathbb R\) such that, along every sequence in Theorem 1,
\[
 \frac1{b_n}F_{H_{a_n/b_n}}(\lambda)\longrightarrow f_\alpha(\lambda).
\tag{22}
\]
The convergence is uniform on compact real parameter sets and holds holomorphically on a complex neighborhood of each such set. All fixed derivatives converge locally uniformly. On every compact real set,
\[
 0<cI\preceq\nabla^2f_\alpha\preceq CI.
\tag{23}
\]

**Proof.** Put \(T=a+b\), and \(p=a/T\). The \(h\)-th \(D\) in (6) occurs at
\[
 \lceil bh/a\rceil+h=\lceil Th/a\rceil.
\]
Consequently the indicator of \(D\) at position \(j\) is
\(\lfloor jp\rfloor-\lfloor(j-1)p\rfloor\).

For fixed \(R\), the length-\(R\) block beginning at a cyclic position is determined by the coding
\[
 \left(\lfloor x+jp\rfloor-\lfloor x+(j-1)p\rfloor\right)_{j=1}^R,
\tag{24}
\]
with \(x\) the phase of that position. As \(\gcd(a,T)=1\), the cyclic phases run through all points \(r/T\), \(0\le r<T\). The coding is right continuous and all its breakpoints lie on this grid. Thus its cyclic frequency is exactly its Lebesgue phase frequency. If \(p_n\to p_*\), the coding converges pointwise for all phases except its finitely many limiting breakpoints. Each block frequency therefore converges by bounded convergence, including rational \(p_*\) and \(p_*=0\). Here \(p_*=\alpha/(1+\alpha)\). Removing the first and last letters and replacing cyclic windows by ordinary windows changes normalized fixed-block counts by \(O(R/L)\).

Fix a compact real parameter box. The real contraction in (17) implies that the current row ratio can be computed from its preceding \(R\) letters with error at most \(Cq^R\), by resetting the earlier state to 0. The normalization increment in (19) is Lipschitz on the common real interval. Hence \(F_H\), apart from an error \(O(R+1)+O(Lq^R)\), is a sum of functions of blocks of length \(R+1\). Their functions of \(\lambda\) are continuous and uniformly bounded on the box. The terminal term in (19) is uniformly bounded.

For fixed \(R\), divide by \(b_n\), use the block-frequency limits, and use \(L_n/b_n\to1+\alpha\). The resulting limit is uniform in the box. The error \(O(q^R)\) is uniform as well. Letting \(R\to\infty\) proves (22), its compact-uniform version, and independence of the chosen approximating sequence.

Lemma 2 gives a common complex neighborhood on which the holomorphic functions \(F_{H_n}/b_n\) are locally bounded. Montel's theorem gives convergent holomorphic subsequences there. Any two subsequential limits agree on the open real box by (22). The identity theorem in several variables makes them agree throughout each connected neighborhood. One can apply the one-variable identity theorem successively in the two coordinates to justify this uniqueness from the real box. It follows that the whole sequence converges locally uniformly in the complex neighborhood. The limiting functions from intersecting boxes agree. They define the real analytic function \(f_\alpha\), and Cauchy's formula gives convergence of derivatives. Finally (10), \(L_n/b_n\to1+\alpha\), and derivative convergence prove (23). ∎

**Rational normalization.** For comparison, if the reduced limiting slope is \(r/s\), let \(M_{r/s}\) be the positive transfer product over one period of length \(r+s\) of the limiting rotation coding at the given tilt. Then the limiting pressure per denominator is \(f_{r/s}=s^{-1}\log\rho(M_{r/s})\). The Perron pressure per letter is multiplied by the limiting ratio of word length to denominator; cyclic choices of the start of the period do not alter the Perron root. At a real tilt the period product is positive, so its Perron root controls the per-letter pressure for any positive initial and terminal vectors. For example, at slope \(1/2\) and zero tilt the period is \(AAD\), giving \(f_{1/2}(0)=\frac12\log((15+\sqrt{221})/2)\). This is a normalization check, not a restriction of Proposition 4 to periodic approximating words.

## 5. Interior saddles and individual coefficients

Use the exponent coordinates
\[
 (i,k),\qquad k=a+b-1-i-j.
\]
Writing \(\alpha_n=a_n/b_n\), the finite Newton polygon divided by \(b_n\) is
\[
 K_n=\left\{z\in\mathbb R^2:
 \begin{array}{l}
 z_1\ge0,\quad z_2\ge0,\\
 z_1+z_2\le1+\alpha_n-1/b_n,\\
 (1-\alpha_n)z_1-\alpha_n z_2
          \ge-\alpha_n^2+\alpha_n/b_n
 \end{array}\right\}.
\tag{25}
\]
This follows by substituting \(j=a_n+b_n-1-i-k\) into (2). Let \(K_\alpha\) be the limit with \(1/b_n=0\) and \(\alpha_n=\alpha\). Its interior \(D_\alpha\) is the image of \(\mathcal N_\alpha\) under the invertible affine map
\[
 T_\alpha(\xi,\eta)=(\xi,1+\alpha-\xi-\eta).
\tag{26}
\]
For every compact subset of \(D_\alpha\), all inequalities determining the relevant faces have a uniform positive margin for sufficiently large \(n\). Such points have distance at least \(\varepsilon b_n\) from the boundary of the unscaled finite Newton polygon, for some \(\varepsilon>0\). This includes \(\alpha=0\) and \(\alpha=1\).

**Lemma 5.** Suppose that the closed ball of radius \(\delta L\) around \(\mu\in\mathbb R^2\) is contained in the convex hull of the exponent support of \(Q_H\). For \(L\ge3\), there is a unique real \(\lambda_\mu\) with \(\nabla F_H(\lambda_\mu)=\mu\), and
\[
 \|\lambda_\mu\|\le
       \frac{\log3+(\log2)/L}{\delta}.
\tag{27}
\]

**Proof.** Every nonzero coefficient of \(Q_H\) is an integer at least 1. With \(h_K\) the support function of its Newton polygon,
\[
 F_H(\lambda)-\lambda\cdot\mu
       \ge h_K(\lambda)-\lambda\cdot\mu
       \ge\delta L\|\lambda\|.
\tag{28}
\]
Thus this function is coercive and attains a minimum, where its gradient vanishes. The covariance lower bound from the block proof is positive for \(L\ge3\), so the function is strictly convex and the minimum is unique. At \(x=w=1\), every row sum of either letter matrix is at most 3 and the initial row sum is 2. Thus \(F_H(0)\le\log2+L\log3\). At the minimum the objective is no larger than this value. Applying (28) proves (27). ∎

**Proposition 6.** For \(z\in D_\alpha\), the equation
\[
 \nabla f_\alpha(\lambda)=z
\tag{29}
\]
has a unique solution \(\lambda(z)\), and
\[
 E_\alpha(z)=f_\alpha(\lambda(z))-z\cdot\lambda(z)
           =\inf_{\lambda\in\mathbb R^2}
                    \{f_\alpha(\lambda)-z\cdot\lambda\}.
\tag{30}
\]
For every sequence of integer targets \(\mu_n/b_n\to z\),
\[
 \frac1{b_n}\log [x^{\mu_{n,1}}w^{\mu_{n,2}}]Q_{H_n}
           \longrightarrow E_\alpha(z).
\tag{31}
\]

**Proof.** Choose any sequence of reduced fractions approaching \(\alpha\) with denominators tending to infinity. For a fixed \(z\in D_\alpha\), round \(b_nz\) to integer targets. By (25), these targets lie uniformly far inside the finite convex supports. Their finite saddles exist and lie in one compact box by Lemma 5. Along a subsequence, the saddles converge to a real vector \(\lambda\). Local derivative convergence in Proposition 4 gives \(\nabla f_\alpha(\lambda)=z\). The positive definite Hessian in (23) makes \(f_\alpha\) strictly convex, so this solution is unique and gives (30).

Now consider any sequence of fractions and integer targets as in (31). Lemma 5 bounds their finite saddles \(\lambda_n\) in one compact box. Every subsequential limit solves (29) by derivative convergence, so \(\lambda_n\to\lambda(z)\). In particular the limiting saddle depends only on \(\alpha,z\).

Let \(c_n\) be the target coefficient and let \(p_n\) be its probability under the finite saddle tilt. Lemma 3 gives \(p_n=\Theta(1/L_n)\), proving \(c_n>0\) for large \(n\), even if support saturation has not been assumed. Exact tilting gives
\[
 c_n=\exp\{F_{H_n}(\lambda_n)
                         -\lambda_n\cdot\mu_n\}\,p_n.
\tag{32}
\]
After taking logarithms and dividing by \(b_n\), the contribution of \(\log p_n\) is \(O(\log b_n/b_n)\). Compact-uniform pressure convergence and convergence of the saddles prove (31). ∎

## 6. Real analyticity and strict concavity

**Proposition 7.** The function \(E_\alpha\) is real analytic on \(D_\alpha\), and
\[
 \nabla E_\alpha(z)=-\lambda(z),\qquad
 \nabla^2E_\alpha(z)
      =-\bigl(\nabla^2f_\alpha(\lambda(z))\bigr)^{-1}.
\tag{33}
\]

**Proof.** Proposition 4 makes \(\nabla f_\alpha\) real analytic, and its derivative is the positive definite matrix \(\nabla^2f_\alpha\). The analytic inverse function theorem gives a real analytic local inverse at every saddle. Uniqueness from Proposition 6 makes these local inverses agree wherever their domains overlap. Thus \(\lambda(z)\) is real analytic throughout \(D_\alpha\), and so is (30). Differentiating (30) cancels the terms containing \(D\lambda\) by the saddle equation. Differentiating (29) then gives (33). ∎

Define
\[
 \mathcal H_\alpha=E_\alpha\circ T_\alpha .
\tag{34}
\]
Proposition 6 and the identity between coefficients in (1) and (8) prove the limit in Theorem 1. Proposition 7 proves real analyticity. If
\[
 J=DT_\alpha=\begin{pmatrix}1&0\\-1&-1\end{pmatrix},
\]
then
\[
 \nabla^2\mathcal H_\alpha
 =-J^\mathsf T
      \bigl(\nabla^2 f_\alpha(\lambda(T_\alpha(\xi,\eta)))\bigr)^{-1}J.
\tag{35}
\]
This is negative definite because \(J\) is invertible.

On a compact subset of \(D_\alpha\), the limiting saddles stay in a compact parameter set. One way to see this directly is to apply the uniform finite bound (27) to compact sets of targets and pass to the limiting saddle. Proposition 4 bounds the Hessian of \(f_\alpha\) above on that parameter set. Equation (33) therefore bounds the Hessian of \(E_\alpha\) above by a fixed negative multiple of the identity. The invertible map \(T_\alpha\) gives the corresponding bound for \(\mathcal H_\alpha\). Integrating this bound along line segments proves strong concavity on every compact convex subset, and finishes Theorem 1. ∎

## 7. Companion finite-size interior comparison (I1)

**Interior coefficient comparison (companion theorem).** Let \(H\) be any word in \(A,D\) of length \(L\), and let \(c_\nu=[x^{\nu_1}w^{\nu_2}]Q_H(x,w)\), with missing coefficients set to zero. Let \(K_H\) be the convex hull of the exponent support. For every \(0<\delta\le 1\), every lattice point \(\mu\in\operatorname{int}K_H\) with \(\operatorname{dist}(\mu,\partial K_H)\ge\delta L\), and \(L\ge\exp(800/\delta)\), one has \(c_\mu^2>c_{\mu-e}c_{\mu+e}\) in the three directions \(e=(1,0),(1,-1),(0,-1)\). The qualitative eventual result holds for every fixed nonzero lattice direction, with the threshold then allowed to depend on that direction (the proof below uses the same weighted estimate with direction-dependent constants). For the Markov specialization the coordinates are \((i,k)\), where \(k=a+b-1-i-j\).

**Why the local limit estimate is not enough.** Use the saddle at \(\mu\) for all three coefficients. Write \(p_d=\Pr_\lambda(Y=\mu+d)\), \(B_L=\operatorname{Cov}_\lambda(Y)/L\), and let \(\phi\) be the centered characteristic function. Fourier inversion represents \(2p_0-p_e-p_{-e}\) as the torus integral of \(2(1-\cos(e\cdot\theta))\phi(\theta)\), normalized by \((2\pi)^{-2}\). Keep this multiplier in the Gaussian approximation: the integrated cubic remainder is \(O_{\delta,e}(L^{-5/2})\), not merely the unweighted \(O_\delta(L^{-3/2})\). Replacing the multiplier by \((e\cdot\theta)^2\) costs \(O_e(L^{-3})\), and the tails are exponentially small. The resulting main term is \(e^\mathsf{T}B_L^{-1}e/(2\pi L^2\sqrt{\det B_L})\); uniform eigenvalue bounds imply strict positivity for large \(L\). The arithmetic–geometric mean inequality gives \(p_0^2>p_{-e}p_e\), and the identical exponential tilt cancels in the coefficient comparison.

[English quantitative proof, including the explicit constant](I1_QUANTITATIVE_EN.md).

## 8. Scope and evidence accompanying the manuscript

The main theorem concerns interior coefficient sequences with denominators tending to infinity. It includes rational limiting slopes and the endpoint slopes 0 and 1. Its proof gives existence and analyticity on the open scaled polygon. The constants used for the local coefficient estimate are uniform on compact real tilt sets, which correspond to compact sets of interior coefficient coordinates.

The proof uses a common complex neighborhood for all finite words with tilts in a fixed compact box. It does not require periodic words, a mixing hypothesis on the Christoffel coding, or a predetermined saturation result for all lattice points. The fixed-block frequency argument supplies the pressure limit for each limiting slope.

The entropy limit alone implies neither the finite-size comparison in Section 7 nor a comparison at the boundary. The separate [B1 theorem](../../docs/THEOREMS.md#b1-two-residues-of-the-slanted-strip) covers a specified strip for two residue classes, including its first cutoff. This leaves general boundary comparisons and the dependence of \(\mathcal H_\alpha\) on the slope outside the present results.

The source snapshot contains a Lean 4.24.0 replay for the algebraic block bounds and the implication from the tilted probability comparison to a coefficient minor. It also contains exact finite checks of all three-letter boundary configurations and of rotation block frequencies, with floating-point saddle diagnostics labeled separately. These checks accompany the analytic proof and provide reproducible formula checks. The complete complex-analytic and Fourier arguments above have not been formalized in Lean.

The derivation here incorporates the transfer, block and saddle arguments from the fixed research snapshot, and adds Propositions 4 and 7 in a form that explicitly proves holomorphic pressure convergence and real analyticity. This manuscript carries no claim of external certification or priority. The primary source for the problem statement is Evans, Veselov and Winn's *Arithmetic and Geometry of Markov polynomials*. [Primary article](https://armj.math.stonybrook.edu/Articles/250708-Winn/index.html)
