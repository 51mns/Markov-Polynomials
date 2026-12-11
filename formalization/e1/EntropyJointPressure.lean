import EntropyJointDifferentiability
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.Calculus.FDeriv.Analytic

namespace AIMath.Markov
open Set Filter Metric
open scoped Topology

private theorem complexAffine_analyticAt (f : ℂ × ℂ → ℂ) (p : ℂ × ℂ)
    (hf : AnalyticAt ℂ f p) (a t : Bool) :
    AnalyticAt ℂ (fun u => complexAffine (f u,u) a t) p := by
  have hx : AnalyticAt ℂ (fun u : ℂ × ℂ => u.1) p := analyticAt_fst
  have hy : AnalyticAt ℂ (fun u : ℂ × ℂ => u.2) p := analyticAt_snd
  cases a <;> cases t <;> simp [complexAffine, complexBlockEntry] <;> fun_prop

private theorem complexRatioUpdate_analyticAt (f : ℂ × ℂ → ℂ) (p : ℂ × ℂ)
    (hf : AnalyticAt ℂ f p) (a : Bool)
    (ht : (f p,p) ∈ complexLetterPositive a) :
    AnalyticAt ℂ (fun u => complexRatioUpdate (f u,u) a) p :=
  ((complexAffine_analyticAt f p hf a true).clog (complexLetterPositive_slit ht true)).sub
    ((complexAffine_analyticAt f p hf a false).clog (complexLetterPositive_slit ht false))

theorem complexLogIncrements_analyticAt (H : List Bool) (f : ℂ × ℂ → ℂ) (p : ℂ × ℂ)
    (hf : AnalyticAt ℂ f p) (ht : complexSafeWord p H (f p)) :
    AnalyticAt ℂ (fun u => complexLogIncrements u H (f u)) p := by
  induction H generalizing f with
  | nil =>
    have he : AnalyticAt ℂ (fun u => 1 + Complex.exp (f u)) p := by fun_prop
    exact he.clog (Complex.mem_slitPlane_iff.mpr (Or.inl ht))
  | cons a H ih =>
    have hstep := complexRatioUpdate_analyticAt f p hf a ht.1
    have hinc := (complexAffine_analyticAt f p hf a false).clog
      (complexLetterPositive_slit ht.1 false)
    exact hinc.add (ih _ hstep ht.2)

private theorem nested_ball_margin {X : Type*} [PseudoMetricSpace X] (q : X) (r u v : ℝ)
    (hr : u+2*r ≤ v) (x : X) (hx : x ∈ ball q u) : ball x (2*r) ⊆ ball q v := by
  intro y hy
  have h := dist_triangle y x q
  exact (h.trans_lt (add_lt_add hy hx)).trans_le (by linarith)

theorem complexMarkovPressure_joint_C2
    (a b : ℕ → ℕ) (α : ℝ)
    (ha : ∀ n, 0 < a n) (hab : ∀ n, a n < b n)
    (hcop : ∀ n, (a n).Coprime (b n))
    (hbInf : Tendsto (fun n => (b n : ℝ)) atTop atTop) (hα : 0 ≤ α)
    (hslope : Tendsto (fun n => (a n : ℝ)/(b n : ℝ)) atTop (𝓝 α))
    (x y : ℝ) :
    ContDiffAt ℂ 2 (complexMarkovPressure α) ((x:ℂ),(y:ℂ)) := by
  let M := max |x| |y|
  have hM : 0 ≤ M := (abs_nonneg x).trans (le_max_left _ _)
  obtain ⟨s,hs,hu⟩ := christoffelComplexPressure_uniformly_canonical M hM
  obtain ⟨t,ht,hSafe⟩ := complexSafeWord_uniform M hM
  let r := min s t/5
  let p : ℂ × ℂ := ((x:ℂ),(y:ℂ))
  have hr : 0 < r := div_pos (lt_min hs ht) (by norm_num)
  let H n := (christoffelInternal (a n) (b n)).map Bool.not
  let F := complexNormalizedWordLog H (fun n => (b n:ℝ))
  let G := complexMarkovPressure α
  have h5s : 5*r ≤ s := by dsimp [r]; linarith [min_le_left s t]
  have h5t : 5*r ≤ t := by dsimp [r]; linarith [min_le_right s t]
  have hFa (n : ℕ) : AnalyticOnNhd ℂ (F n) (ball p (5*r)) := by
    intro z hz
    have h := complexLogIncrements_analyticAt (H n) Prod.fst z analyticAt_fst
      (hSafe x y (le_max_left _ _) (le_max_right _ _) z (hz.le.trans h5t) (H n))
    have h' := (analyticAt_const (v := (((b n : ℝ)⁻¹ : ℝ) : ℂ))).mul h
    convert h' using 1
  have hU₀ : TendstoUniformlyOn F G atTop (ball p (5*r)) := by
    refine (hu a b ha hab hcop hbInf α hα hslope).mono ?_
    exact fun z hz => ⟨x,y,le_max_left _ _,le_max_right _ _,hz.le.trans h5s⟩
  obtain ⟨hG₁,hU₁⟩ := uniform_fderiv_of_complex_uniform F G
    (ball p (5*r)) (ball p (3*r)) r hr isOpen_ball
    (nested_ball_margin p r (3*r) (5*r) (by ring_nf; rfl))
    (fun n => (hFa n).differentiableOn) hU₀
  have hDa (n : ℕ) : AnalyticOnNhd ℂ (fderiv ℂ (F n)) (ball p (3*r)) :=
    (hFa n).fderiv.mono (ball_subset_ball (by linarith))
  obtain ⟨hG₂,hU₂⟩ := uniform_fderiv_of_complex_uniform
    (fun n => fderiv ℂ (F n)) (fderiv ℂ G) (ball p (3*r)) (ball p r)
    r hr isOpen_ball (nested_ball_margin p r r (3*r) (by ring_nf; rfl))
    (fun n => (hDa n).differentiableOn) hU₁
  have hCont : ContinuousOn (fderiv ℂ (fderiv ℂ G)) (ball p r) :=
    hU₂.continuousOn (Eventually.of_forall fun n =>
      ((hDa n).fderiv.continuousOn).mono (ball_subset_ball (by linarith)))
  have hCD₂ : ContDiffOn ℂ 2 G (ball p r) := by
    change ContDiffOn ℂ ((1:WithTop ℕ∞)+1) G _
    rw [contDiffOn_succ_iff_fderiv_of_isOpen isOpen_ball]
    refine ⟨hG₁.mono (ball_subset_ball (by linarith)),by simp,?_⟩
    change ContDiffOn ℂ ((0:WithTop ℕ∞)+1) (fderiv ℂ G) _
    rw [contDiffOn_succ_iff_fderiv_of_isOpen isOpen_ball,contDiffOn_zero]
    exact ⟨hG₂,by simp,hCont⟩
  exact hCD₂.contDiffAt (ball_mem_nhds _ hr)

/-- The original real pressure is jointly C² as the signed-real restriction
of the joint complex limit. -/
theorem realMarkovPressure_joint_C2
    (a b : ℕ → ℕ) (turns : ℕ → List Bool) (α : ℝ)
    (ha : ∀ n, 0 < a n) (hab : ∀ n, a n < b n)
    (hcop : ∀ n, (a n).Coprime (b n))
    (hlab : ∀ n, fareyLabel (0,1) (1,2) (turns n) = (a n, a n+b n))
    (hbInf : Tendsto (fun n => (b n : ℝ)) atTop atTop) (hα : 0 ≤ α)
    (hslope : Tendsto (fun n => (a n : ℝ)/(b n : ℝ)) atTop (𝓝 α)) :
    ContDiff ℝ 2 (realMarkovPressure α) := by
  rw [contDiff_iff_contDiffAt]
  intro p
  let e : (ℝ × ℝ) →L[ℝ] (ℂ × ℂ) := Complex.ofRealCLM.prodMap Complex.ofRealCLM
  have hep : e p = ((p.1:ℂ),(p.2:ℂ)) := rfl
  have h := complexMarkovPressure_joint_C2 a b α ha hab hcop hbInf hα hslope p.1 p.2
  rw [← hep] at h
  have h₁ := (h.restrict_scalars ℝ).comp p e.contDiff.contDiffAt
  have h₂ := Complex.reCLM.contDiff.contDiffAt.comp p h₁
  convert h₂ using 1
  funext z
  change realMarkovPressure α z = (complexMarkovPressure α ((z.1:ℂ),(z.2:ℂ))).re
  rw [complexMarkovPressure_restrict_real a b turns ha hab hcop hlab hbInf hα hslope]
  rfl

#print axioms realMarkovPressure_joint_C2
#print axioms complexLogIncrements_analyticAt
#print axioms complexMarkovPressure_joint_C2
end AIMath.Markov
