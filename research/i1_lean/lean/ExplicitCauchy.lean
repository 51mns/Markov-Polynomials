import ExplicitLogTube
import CubicRemainder

namespace AIMath.Markov.I1
open Complex
open scoped Topology NNReal

theorem explicitSafeLogDisc (T sx sy : ℝ) (hT : 2 ≤ T)
    (hx : |sx| ≤ Real.log T) (hy : |sy| ≤ Real.log T)
    (s : ℝ) (hs : s = 1/(2^14*T^8)) (H : List Bool) (p : ℂ × ℂ)
    (hp : dist p ((sx:ℂ),(sy:ℂ)) ≤ s) :
    complexSafeWord p H p.1 ∧
    ‖complexLogIncrements p H p.1‖ ≤ ((H.length:ℝ)+1)*(8*Real.log T) := by
  let r := 1/(256*T^4)
  have hT0 : 0 < T := by linarith
  have hs' : s = r/(64*T^4) := by
    rw [hs]; dsimp [r]; norm_num; field_simp; norm_num
  exact explicit_complex_safe_log_bound T sx sy hT hx hy p r s rfl hs'
    ((le_max_left _ _).trans hp) ((le_max_right _ _).trans hp) H

theorem explicitCenteredCubic (T sx sy : ℝ) (hT : 2 ≤ T)
    (hx : |sx| ≤ Real.log T) (hy : |sy| ≤ Real.log T)
    (s : ℝ) (hs : s = 1/(2^14*T^8)) (H : List Bool) (c : Point)
    (d e : ℝ) (hd : |d| ≤ 1) (he : |e| ≤ 1) (u : ℂ) (hu : ‖u‖ ≤ s/2) :
    let m := moment Finset.univ (baseTiltWeight H sx sy) (centeredDirectionalScore H c d e)
    ‖centeredComplexLogLine H c sx sy d e u -
        (((m 1 0 / m 0 0 : ℝ):ℂ)*u +
         ((m 2 0 / m 0 0 - (m 1 0 / m 0 0)^2 : ℝ):ℂ)*u^2/2)‖ ≤
         2*(8*Real.log T)*s⁻¹^3 * ((H.length : ℝ)+1) * ‖u‖^3 ∧
      |m 2 0 / m 0 0 - (m 1 0 / m 0 0)^2| ≤ 2*(8*Real.log T)*s⁻¹^2*((H.length:ℝ)+1) := by
  intro m
  have hT0 : 0 < T := by linarith
  have hs₀ : 0 < s := by rw [hs]; positivity
  let r : ℝ≥0 := ⟨s,hs₀.le⟩
  have hr : 0 < r := hs₀
  have hr' : 0 < (r:ℝ) := hr
  let D := 8*Real.log T
  have hD : 0 ≤ D := by dsimp [D]; exact mul_nonneg (by norm_num) (Real.log_nonneg (by linarith))
  have hsafe (p : ℂ × ℂ) (hp : dist p ((sx:ℂ),(sy:ℂ)) ≤ s) :
      DifferentiableAt ℂ (fun v => complexLogIncrements v H v.1) p ∧
      ‖complexLogIncrements p H p.1‖ ≤ ((H.length:ℝ)+1)*D := by
    obtain ⟨hS,hB⟩ := explicitSafeLogDisc T sx sy hT hx hy s hs H p hp
    exact ⟨complexLogIncrements_differentiableAt H Prod.fst p (differentiableAt_fst) hS,hB⟩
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
    exact (((hsafe (logLineParam sx sy d e t) (hdist t ht)).1).comp t hL)
  have hBound (t : ℂ) (ht : t ∈ Metric.closedBall 0 r) :
      ‖f t‖ ≤ ((H.length : ℝ)+1)*D :=
    (hsafe (logLineParam sx sy d e t) (hdist t ht)).2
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
    convert hrem using 2 <;> dsimp [D,r] <;> ring
  · calc
      _ = ‖deriv (deriv f) 0‖ := by
        rw [← h2,hc2,Complex.norm_real,Real.norm_eq_abs]
      _ ≤ _ := by
        have hC := complexIteratedDeriv_norm_le_of_closedBall f 0 r hr
          (((H.length:ℝ)+1)*D) hOn hBound 2
        simp only [iteratedDeriv_succ, iteratedDeriv_zero] at hC
        convert hC using 1
        norm_num [Nat.factorial]
        dsimp [D,r]; ring



#print axioms explicitSafeLogDisc
#print axioms explicitCenteredCubic
end AIMath.Markov.I1
