import LogFourierBridge

namespace AIMath.Markov.I1
open Complex
open scoped Topology NNReal

theorem complex_taylor_cubic_cauchy (f : ℂ → ℂ) (r : ℝ≥0) (hr : 0 < r)
    (B : ℝ) (hB₀ : 0 ≤ B) (hD : DifferentiableOn ℂ f (Metric.closedBall 0 r))
    (hB : ∀ w ∈ Metric.closedBall 0 r, ‖f w‖ ≤ B)
    (u : ℂ) (hu : ‖u‖ ≤ (r : ℝ) / 2) :
    ‖f u - (f 0 + deriv f 0 * u + deriv (deriv f) 0 * u^2 / 2)‖ ≤
      2 * B * (r : ℝ)⁻¹ ^ 3 * ‖u‖ ^ 3 := by
  have hr' : 0 < (r : ℝ) := hr
  let a (n : ℕ) := iteratedDeriv n f 0 / (n.factorial : ℂ)
  let q := (r : ℝ)⁻¹ * ‖u‖
  have hq : 0 ≤ q := by positivity
  have hq' : q ≤ 1/2 := by
    dsimp [q]
    rw [inv_mul_eq_div]
    apply (div_le_iff₀ hr').2
    linarith
  have hql : q < 1 := by linarith
  have H := hD.hasFPowerSeriesOnBall hr
  have hp := H.hasFPowerSeriesAt
  have he := hp.eq_formalMultilinearSeries hp.analyticAt.hasFPowerSeriesAt
  have hball : u ∈ EMetric.ball (0:ℂ) (r : ENNReal) := by
    rw [EMetric.mem_ball, edist_dist, dist_zero_right]
    change ENNReal.ofReal (↑‖u‖₊) < (r : ENNReal)
    rw [ENNReal.ofReal_coe_nnreal]
    exact_mod_cast (show ‖u‖₊ < r from by exact_mod_cast (show ‖u‖ < (r:ℝ) by linarith))
  have hs : HasSum (fun n => a n * u^n) (f u) := by
    rw [he] at H
    simpa [a, FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, mul_comm] using H.hasSum hball
  have hterm (n : ℕ) : ‖a n * u^n‖ ≤ B*q^n := by
    have hc := complexIteratedDeriv_norm_le_of_closedBall f 0 r hr B hD hB n
    have hn : 0 < (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n
    have ha : ‖a n‖ ≤ B * (r:ℝ)⁻¹^n := by
      rw [show a n = iteratedDeriv n f 0 / (n.factorial : ℂ) from rfl, Complex.norm_div, Complex.norm_natCast]
      apply (div_le_iff₀ hn).2
      simpa [mul_comm] using hc
    rw [norm_mul, norm_pow, show q^n = (r:ℝ)⁻¹^n * ‖u‖^n by simp [q,mul_pow], ← mul_assoc]
    exact mul_le_mul_of_nonneg_right ha (by positivity)
  have hg := (summable_geometric_of_lt_one hq hql).mul_left (B*q^3)
  have ht (n : ℕ) : ‖a (n+3) * u^(n+3)‖ ≤ (B*q^3)*q^n := by
    simpa [pow_add, mul_left_comm, mul_comm] using hterm (n+3)
  have hn := Summable.of_nonneg_of_le (fun n => norm_nonneg (a (n+3) * u^(n+3))) ht hg
  have hsplit := hs.summable.sum_add_tsum_nat_add 3
  rw [hs.tsum_eq] at hsplit
  have hpoly : (∑ k ∈ Finset.range 3, a k * u^k) =
      f 0 + deriv f 0*u + deriv (deriv f) 0*u^2/2 := by
    simp [Finset.sum_range_succ, a, iteratedDeriv_succ, Nat.factorial]
    ring
  rw [hpoly] at hsplit
  have htail : f u - (f 0 + deriv f 0*u + deriv (deriv f) 0*u^2/2) =
      ∑' n, a (n+3)*u^(n+3) := by rw [← hsplit]; ring
  rw [htail]
  calc
    _ ≤ ∑' n, ‖a (n+3)*u^(n+3)‖ := norm_tsum_le_tsum_norm hn
    _ ≤ ∑' n, (B*q^3)*q^n := Summable.tsum_le_tsum ht hn hg
    _ = (B*q^3)*(1-q)⁻¹ := by rw [tsum_mul_left, tsum_geometric_of_lt_one hq hql]
    _ ≤ 2 * B * (r : ℝ)⁻¹ ^ 3 * ‖u‖ ^ 3 := by
      have hi : (1-q)⁻¹ ≤ 2 := by
        rw [inv_eq_one_div]
        exact (div_le_iff₀ (by linarith)).2 (by linarith)
      calc
        _ ≤ (B*q^3)*2 := mul_le_mul_of_nonneg_left hi (by positivity)
        _ = _ := by dsimp [q]; ring


theorem centeredComplexLogLine_uniform_cubic (M : ℝ) (hM : 0 ≤ M) :
    ∃ r A B : ℝ, 0 < r ∧ 0 ≤ A ∧ 0 ≤ B ∧ ∀ (H : List Bool) (c : Point) (sx sy d e : ℝ),
      |sx| ≤ M → |sy| ≤ M → |d| ≤ 1 → |e| ≤ 1 →
      ∀ u : ℂ, ‖u‖ ≤ r →
      let m := moment Finset.univ (baseTiltWeight H sx sy) (centeredDirectionalScore H c d e)
      ‖centeredComplexLogLine H c sx sy d e u -
        (((m 1 0 / m 0 0 : ℝ):ℂ)*u +
         ((m 2 0 / m 0 0 - (m 1 0 / m 0 0)^2 : ℝ):ℂ)*u^2/2)‖ ≤
         A * ((H.length : ℝ)+1) * ‖u‖^3 ∧
      |m 2 0 / m 0 0 - (m 1 0 / m 0 0)^2| ≤ B*((H.length:ℝ)+1) := by
  obtain ⟨s₁,hs₁,hAn⟩ := complexLogIncrements_common_analytic_domain M hM
  obtain ⟨s₂,D,hs₂,hD,hBd⟩ := complexLogIncrements_norm_bound M hM
  let r : ℝ≥0 := ⟨min s₁ s₂,(lt_min hs₁ hs₂).le⟩
  have hr : 0 < r := lt_min hs₁ hs₂
  have hr' : 0 < (r:ℝ) := hr
  refine ⟨(r:ℝ)/2,2*D*(r:ℝ)⁻¹^3,2*D*(r:ℝ)⁻¹^2,by positivity,by positivity,by positivity,?_⟩
  intro H c sx sy d e hx hy hd he u hu m
  let f (t : ℂ) := complexLogIncrements (logLineParam sx sy d e t) H (logLineParam sx sy d e t).1
  let j : ℂ := ((d*(c.1:ℝ)+e*(c.2:ℝ):ℝ):ℂ)
  have hdist (t : ℂ) (ht : t ∈ Metric.closedBall 0 r) :
      dist (logLineParam sx sy d e t) ((sx:ℂ),(sy:ℂ)) ≤ (r:ℝ) := by
    rw [Metric.mem_closedBall, dist_zero_right] at ht
    rw [Prod.dist_eq]
    apply max_le
    · change dist ((sx:ℂ)+t*d) (sx:ℂ) ≤ _
      rw [dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact (mul_le_of_le_one_right (norm_nonneg _) hd).trans ht
    · change dist ((sy:ℂ)+t*e) (sy:ℂ) ≤ _
      rw [dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact (mul_le_of_le_one_right (norm_nonneg _) he).trans ht
  have hAt (t : ℂ) (ht : t ∈ Metric.closedBall 0 r) : DifferentiableAt ℂ f t := by
    have hL : DifferentiableAt ℂ (logLineParam sx sy d e) t := by unfold logLineParam; fun_prop
    exact ((hAn sx sy hx hy _ ((hdist t ht).trans (min_le_left _ _)) H).1.comp t hL)
  have hBound (t : ℂ) (ht : t ∈ Metric.closedBall 0 r) :
      ‖f t‖ ≤ ((H.length : ℝ)+1)*D :=
    hBd sx sy hx hy _ ((hdist t ht).trans (min_le_right _ _)) H
  have hrem := complex_taylor_cubic_cauchy f r hr (((H.length : ℝ)+1)*D) (by positivity)
    (fun t ht => (hAt t ht).differentiableWithinAt) hBound u hu
  let F := centeredComplexLogLine H c sx sy d e
  have hF (t : ℂ) : F t = f t - f 0 - t*j := by simp [F, f, j, centeredComplexLogLine, logLineParam]
  have hFD : deriv F =ᶠ[nhds (0:ℂ)] fun t => deriv f t - j := by
    have hnh : Metric.closedBall (0:ℂ) (r:ℝ) ∈ nhds 0 := Metric.closedBall_mem_nhds _ hr'
    filter_upwards [hnh] with t ht
    rw [show F = fun t => f t - f 0 - t*j from funext hF]
    exact (((hAt t ht).hasDerivAt.sub_const _).sub ((hasDerivAt_id t).mul_const j)).deriv.trans
      (by simp)
  have h1 := hFD.eq_of_nhds
  have hOn : DifferentiableOn ℂ f (Metric.closedBall 0 r) :=
    fun t ht => (hAt t ht).differentiableWithinAt
  have hfa := (hOn.hasFPowerSeriesOnBall hr).analyticAt
  have h2 : deriv (deriv F) 0 = deriv (deriv f) 0 := by
    rw [hFD.deriv_eq]
    exact (hfa.deriv.differentiableAt.hasDerivAt.sub_const j).deriv
  obtain ⟨hc1,hc2⟩ := centeredComplexLogLine_coefficients H c sx sy d e
  change deriv F 0 = _ at hc1
  change deriv (deriv F) 0 = _ at hc2
  constructor
  · change ‖F u - _‖ ≤ _
    rw [← hc1, ← hc2, h1, h2, hF]
    convert hrem using 2 <;> ring
  · calc
      _ = ‖deriv (deriv f) 0‖ := by
        rw [← h2,hc2,Complex.norm_real,Real.norm_eq_abs]
      _ ≤ _ := by
        have hC := complexIteratedDeriv_norm_le_of_closedBall f 0 r hr
          (((H.length:ℝ)+1)*D) hOn hBound 2
        simp only [iteratedDeriv_succ, iteratedDeriv_zero] at hC
        convert hC using 1
        norm_num [Nat.factorial]
        ring


theorem word_phi_local_cubic_at_stationary (M : ℝ) (hM : 0 ≤ M) :
    ∃ r A : ℝ, 0 < r ∧ 0 ≤ A ∧ ∀ (H : List Bool) (c : Point) (sx sy d e t : ℝ),
      |sx| ≤ M → |sy| ≤ M → |d| ≤ 1 → |e| ≤ 1 → |t| ≤ r →
      let m := moment Finset.univ (baseTiltWeight H sx sy) (centeredDirectionalScore H c d e)
      m 1 0 = 0 → ∃ R : ℂ, ‖R‖ ≤ A*((H.length:ℝ)+1)*|t|^3 ∧
        phi (wordSites H c) (siteProbability H c sx sy) (t*d) (t*e) =
          Complex.exp (-(((m 2 0 / m 0 0)*t^2/2 : ℝ):ℂ) + R) := by
  obtain ⟨r₁,A,B,hr₁,hA,hB,hC⟩ := centeredComplexLogLine_uniform_cubic M hM
  obtain ⟨r₂,hr₂,hL⟩ := word_phi_on_imaginary_log_line M hM
  refine ⟨min r₁ r₂,A,lt_min hr₁ hr₂,hA,?_⟩
  intro H c sx sy d e t hx hy hd he ht m hzero
  let u : ℂ := (t:ℂ)*Complex.I
  have hu : ‖u‖ = |t| := by simp [u, Complex.norm_real, Real.norm_eq_abs]
  have hC' := hC H c sx sy d e hx hy hd he u (hu.trans_le (ht.trans (min_le_left _ _))) |>.1
  change ‖centeredComplexLogLine H c sx sy d e u -
    (((m 1 0 / m 0 0 : ℝ):ℂ)*u +
    ((m 2 0 / m 0 0 - (m 1 0 / m 0 0)^2 : ℝ):ℂ)*u^2/2)‖ ≤ _ at hC'
  let Q : ℝ := m 2 0 / m 0 0 * t^2 / 2
  have hp : u^2 = -((t^2:ℝ):ℂ) := by
    change ((t:ℂ)*Complex.I)^2 = _
    rw [mul_pow, Complex.I_sq]
    push_cast
    ring
  have hnorm : ‖centeredComplexLogLine H c sx sy d e u + (Q:ℂ)‖ ≤
      A*((H.length:ℝ)+1)*|t|^3 := by
    rw [hzero, hp, hu] at hC'
    simpa only [zero_div, Complex.ofReal_zero, zero_mul, zero_add, zero_pow (by decide : 2 ≠ 0),
      sub_zero, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_pow,
      Complex.ofReal_ofNat, mul_neg, neg_div, sub_neg_eq_add, Q] using hC'
  use centeredComplexLogLine H c sx sy d e u + (Q:ℂ), hnorm
  rw [hL H c sx sy d e t hx hy (by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) hd).trans (ht.trans (min_le_right _ _)))
    (by rw [abs_mul]
        exact (mul_le_of_le_one_right (abs_nonneg _) he).trans (ht.trans (min_le_right _ _)))]
  congr 1
  change centeredComplexLogLine H c sx sy d e u = -(Q:ℂ) + (_ + (Q:ℂ))
  ring

#print axioms word_phi_local_cubic_at_stationary
#print axioms centeredComplexLogLine_uniform_cubic
#print axioms complex_taylor_cubic_cauchy
end AIMath.Markov.I1
