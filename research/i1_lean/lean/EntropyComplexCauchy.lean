import EntropyComplexLog
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

namespace AIMath.Markov
open Set
open scoped Topology NNReal

/-- Standard one-variable Cauchy estimate with the bound and radius explicit. -/
theorem complexIteratedDeriv_norm_le_of_closedBall (f : ℂ → ℂ) (c : ℂ) (r : ℝ≥0)
    (hr : 0 < r) (B : ℝ) (hD : DifferentiableOn ℂ f (Metric.closedBall c r))
    (hB : ∀ z ∈ Metric.closedBall c r, ‖f z‖ ≤ B) (n : ℕ) :
    ‖iteratedDeriv n f c‖ ≤ (n.factorial : ℝ) * (B * (r : ℝ)⁻¹ ^ n) := by
  have hr' : 0 < (r : ℝ) := hr
  have hR : 0 ≤ (r : ℝ) := r.coe_nonneg
  have hc := hD.hasFPowerSeriesOnBall hr
  have hp := hc.hasFPowerSeriesAt
  have hu := hp.eq_formalMultilinearSeries hp.analyticAt.hasFPowerSeriesAt
  have hnorm := norm_cauchyPowerSeries_le f c r n
  rw [hu, FormalMultilinearSeries.ofScalars_norm, norm_div, Complex.norm_natCast,
    abs_of_nonneg hR] at hnorm
  have hall (x : ℝ) : circleMap c r x ∈ Metric.closedBall c r :=
    Metric.sphere_subset_closedBall (circleMap_mem_sphere _ hR _)
  have hC : Continuous (fun x : ℝ => ‖f (circleMap c r x)‖) := by
    apply Continuous.norm
    exact hD.continuousOn.comp_continuous (continuous_circleMap _ _) hall
  have hu2 : (∫ θ : ℝ in 0..2 * Real.pi, ‖f (circleMap c r θ)‖) ≤ (2*Real.pi)*B := by
    have hh := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) Real.two_pi_pos.le
      (hC.intervalIntegrable _ _) intervalIntegrable_const (fun x _ => hB _ (hall x))
    simpa using hh
  have hbound : ‖iteratedDeriv n f c‖ / (n.factorial : ℝ) ≤ B * (r : ℝ)⁻¹ ^ n := by
    have ha : 0 < 2 * Real.pi := Real.two_pi_pos
    apply hnorm.trans
    calc
      _ ≤ ((2*Real.pi)⁻¹*((2*Real.pi)*B))*(r : ℝ)⁻¹ ^ n :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hu2 (inv_nonneg.mpr ha.le))
          (by positivity)
      _ = _ := by
        rw [← mul_assoc, inv_mul_cancel₀ ha.ne', one_mul]
  have hfac : 0 < (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n
  exact by
    rw [mul_comm (n.factorial : ℝ)]
    exact (div_le_iff₀ hfac).mp hbound

/-- Uniform directional Cauchy derivative bound for the complex log partition of
a word. With a fixed real tilt box and directions of norm at most one, every
derivative of fixed order grows at most linearly in the word length. -/
theorem complexLogIncrements_directional_Cauchy (M : ℝ) (hM : 0 ≤ M) :
    ∃ r : ℝ≥0, 0 < r ∧ ∃ D : ℝ, 0 ≤ D ∧
      ∀ (x w : ℝ), |x| ≤ M → |w| ≤ M → ∀ (d : ℂ × ℂ), ‖d‖ ≤ 1 →
        ∀ (H : List Bool) (n : ℕ),
        ‖iteratedDeriv n (fun t : ℂ =>
          let p := ((x : ℂ),(w : ℂ)) + t • d
          complexLogIncrements p H p.1) 0‖ ≤
          (n.factorial : ℝ) * ((((H.length : ℝ)+1)*D) * (r : ℝ)⁻¹ ^ n) := by
  obtain ⟨s₁,hs₁,hAnalytic⟩ := complexLogIncrements_common_analytic_domain M hM
  obtain ⟨s₂,D,hs₂,hD,hBound⟩ := complexLogIncrements_norm_bound M hM
  let r : ℝ≥0 := ⟨min s₁ s₂,(lt_min hs₁ hs₂).le⟩
  have hr : 0 < r := lt_min hs₁ hs₂
  refine ⟨r,hr,D,hD,?_⟩
  intro x w hx hw d hd H n
  let center : ℂ × ℂ := (x,w)
  let L (t : ℂ) := center + t • d
  have hh (t : ℂ) (ht : t ∈ Metric.closedBall (0 : ℂ) r) :
      dist (L t) center ≤ (r : ℝ) := by
    rw [Metric.mem_closedBall, dist_zero_right] at ht
    rw [dist_eq_norm]
    have eq : L t - center = t • d := by simp [L]
    rw [eq, norm_smul]
    exact (mul_le_of_le_one_right (norm_nonneg _) hd).trans ht
  apply complexIteratedDeriv_norm_le_of_closedBall (r := r) _ 0 hr
  · intro t ht
    have hL : DifferentiableAt ℂ L t := by unfold L; fun_prop
    have he := (hAnalytic x w hx hw (L t) ((hh t ht).trans (min_le_left _ _)) H).1
    exact (he.comp t hL).differentiableWithinAt
  · intro t ht
    exact hBound x w hx hw (L t) ((hh t ht).trans (min_le_right _ _)) H

#print axioms complexIteratedDeriv_norm_le_of_closedBall
#print axioms complexLogIncrements_directional_Cauchy
end AIMath.Markov
