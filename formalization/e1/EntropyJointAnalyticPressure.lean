import EntropyJointPressure
import EntropyAnalyticLimit

namespace AIMath.Markov
open Set Filter Metric
open scoped Topology

/-- The common branch pressure is jointly analytic near each real tilt. -/
theorem complexMarkovPressure_joint_analytic
    (a b : ℕ → ℕ) (α : ℝ)
    (ha : ∀ n, 0 < a n) (hab : ∀ n, a n < b n)
    (hcop : ∀ n, (a n).Coprime (b n))
    (hbInf : Tendsto (fun n => (b n : ℝ)) atTop atTop) (hα : 0 ≤ α)
    (hslope : Tendsto (fun n => (a n : ℝ)/(b n : ℝ)) atTop (𝓝 α))
    (x y : ℝ) :
    AnalyticAt ℂ (complexMarkovPressure α) ((x:ℂ),(y:ℂ)) := by
  let M := max |x| |y|
  have hM : 0 ≤ M := (abs_nonneg x).trans (le_max_left _ _)
  obtain ⟨s,hs,hu⟩ := christoffelComplexPressure_uniformly_canonical M hM
  obtain ⟨t,ht,hSafe⟩ := complexSafeWord_uniform M hM
  let p : ℂ × ℂ := ((x:ℂ),(y:ℂ))
  let H n := (christoffelInternal (a n) (b n)).map Bool.not
  let F := complexNormalizedWordLog H (fun n => (b n:ℝ))
  let G := complexMarkovPressure α
  have hc : ContinuousAt G p :=
    (complexMarkovPressure_joint_C2 a b α ha hab hcop hbInf hα hslope x y).continuousAt
  obtain ⟨d,hd,hClose⟩ := Metric.continuousAt_iff.mp hc 1 zero_lt_one
  let R := min s (min t d)
  have hR : 0 < R := lt_min hs (lt_min ht hd)
  have hRs : R ≤ s := min_le_left _ _
  have hRt : R ≤ t := (min_le_right _ _).trans (min_le_left _ _)
  have hRd : R ≤ d := (min_le_right _ _).trans (min_le_right _ _)
  have hFa (n : ℕ) : AnalyticOnNhd ℂ (F n) (ball p R) := by
    intro z hz
    have h := complexLogIncrements_analyticAt (H n) Prod.fst z analyticAt_fst
      (hSafe x y (le_max_left _ _) (le_max_right _ _) z (hz.le.trans hRt) (H n))
    have h' := (analyticAt_const (v := (((b n : ℝ)⁻¹ : ℝ) : ℂ))).mul h
    convert h' using 1
  have hU : TendstoUniformlyOn F G atTop (ball p R) := by
    refine (hu a b ha hab hcop hbInf α hα hslope).mono ?_
    exact fun z hz => ⟨x,y,le_max_left _ _,le_max_right _ _,hz.le.trans hRs⟩
  apply analyticAt_of_uniform_complex_analytic F G p R (‖G p‖+2) hR (by positivity) hFa _ hU
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hU 1 zero_lt_one] with n hn z hz
  have h₁ := dist_triangle (F n z) (G z) 0
  have h₂ := dist_triangle (G z) (G p) 0
  simp only [dist_zero_right] at h₁ h₂
  have h₃ := hClose (hz.trans_le hRd)
  have h₄ := hn z hz
  rw [dist_comm] at h₄
  linarith

theorem realMarkovPressure_joint_analytic
    (a b : ℕ → ℕ) (turns : ℕ → List Bool) (α : ℝ)
    (ha : ∀ n, 0 < a n) (hab : ∀ n, a n < b n)
    (hcop : ∀ n, (a n).Coprime (b n))
    (hlab : ∀ n, fareyLabel (0,1) (1,2) (turns n) = (a n, a n+b n))
    (hbInf : Tendsto (fun n => (b n : ℝ)) atTop atTop) (hα : 0 ≤ α)
    (hslope : Tendsto (fun n => (a n : ℝ)/(b n : ℝ)) atTop (𝓝 α)) :
    AnalyticOnNhd ℝ (realMarkovPressure α) univ := by
  intro p _
  let e : (ℝ × ℝ) →L[ℝ] (ℂ × ℂ) := Complex.ofRealCLM.prodMap Complex.ofRealCLM
  have hep : e p = ((p.1:ℂ),(p.2:ℂ)) := rfl
  have h := complexMarkovPressure_joint_analytic a b α ha hab hcop hbInf hα hslope p.1 p.2
  rw [← hep] at h
  have h₁ := AnalyticAt.comp (x := p) (h.restrictScalars (𝕜 := ℝ)) (e.analyticAt p)
  have h₂ := AnalyticAt.comp (x := p) (Complex.reCLM.analyticAt _) h₁
  convert h₂ using 1
  funext z
  change realMarkovPressure α z = (complexMarkovPressure α ((z.1:ℂ),(z.2:ℂ))).re
  rw [complexMarkovPressure_restrict_real a b turns ha hab hcop hlab hbInf hα hslope]
  rfl

#print axioms complexMarkovPressure_joint_analytic
#print axioms realMarkovPressure_joint_analytic
end AIMath.Markov
