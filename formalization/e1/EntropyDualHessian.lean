import EntropyJointHessian
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

namespace AIMath.Markov
open Filter Set
open scoped Topology
open ContinuousLinearMap

noncomputable def planeToDual : SaddlePlane →L[ℝ] (SaddlePlane →L[ℝ] ℝ) :=
  (fst ℝ ℝ ℝ).smulRight (fst ℝ ℝ ℝ) + (snd ℝ ℝ ℝ).smulRight (snd ℝ ℝ ℝ)

@[simp] theorem planeToDual_apply (z v : SaddlePlane) :
    planeToDual z v = saddlePairing v z := by
  change z.1*v.1+z.2*v.2 = _
  unfold saddlePairing
  ring

theorem planeToDual_gradient (P : SaddlePlane → ℝ) (x : SaddlePlane) :
    planeToDual (pressureGradient P x) = fderiv ℝ P x := by
  apply ContinuousLinearMap.ext
  intro d
  simp only [planeToDual_apply,pressureGradient,dualToPlane_pairing]

private theorem saddlePair_symm (u v : SaddlePlane) : saddlePairing u v = saddlePairing v u := by
  unfold saddlePairing
  ring

theorem realMarkovPressure_convexOn
    (a b : ℕ → ℕ) (turns : ℕ → List Bool) (α : ℝ)
    (ha : ∀ n, 0 < a n) (hab : ∀ n, a n < b n)
    (hcop : ∀ n, (a n).Coprime (b n))
    (hlab : ∀ n, fareyLabel (0,1) (1,2) (turns n) = (a n, a n+b n))
    (hbInf : Tendsto (fun n => (b n : ℝ)) atTop atTop) (hα : 0 ≤ α)
    (hslope : Tendsto (fun n => (a n : ℝ)/(b n : ℝ)) atTop (𝓝 α)) :
    ConvexOn ℝ univ (realMarkovPressure α) := by
  refine ⟨convex_univ,?_⟩
  intro x _ y _ u v hu hv huv
  let M := max (max |x.1| |x.2|) (max |y.1| |y.2|)
  have hM : 0 ≤ M := (abs_nonneg x.1).trans ((le_max_left _ _).trans (le_max_left _ _))
  have hx : x ∈ pressureBox M :=
    ⟨(le_max_left _ _).trans (le_max_left _ _),(le_max_right _ _).trans (le_max_left _ _)⟩
  have hy : y ∈ pressureBox M :=
    ⟨(le_max_left _ _).trans (le_max_right _ _),(le_max_right _ _).trans (le_max_right _ _)⟩
  have h := realMarkovPressure_strong_jensen a b turns ha hab hcop hlab hbInf hα hslope
    M hM x y hx hy u v hu hv huv
  refine h.trans (sub_le_self _ ?_)
  have := boxCurvature_pos M
  positivity

theorem globalMin_iff_pressureGradient (P : SaddlePlane → ℝ) (hP : Differentiable ℝ P)
    (hConv : ConvexOn ℝ univ P) (x z : SaddlePlane) :
    (∀ y, P x-saddlePairing x z ≤ P y-saddlePairing y z) ↔
      pressureGradient P x = z := by
  let G := fun p => P p-planeToDual z p
  have hD : HasFDerivAt G (fderiv ℝ P x-planeToDual z) x :=
    (hP x).hasFDerivAt.sub (planeToDual z).hasFDerivAt
  have hG : ConvexOn ℝ univ G := by
    refine ⟨convex_univ,?_⟩
    intro u hu v hv a b ha hb hab
    have h := hConv.2 hu hv ha hb hab
    dsimp [G]
    rw [map_add,map_smul,map_smul]
    simp only [smul_eq_mul] at *
    linarith
  constructor
  · intro hmin
    have hm : IsLocalMin G x := Eventually.of_forall (by simpa only [G,planeToDual_apply] using hmin)
    have he := hm.fderiv_eq_zero
    rw [hD.fderiv,sub_eq_zero] at he
    change dualToPlane (fderiv ℝ P x) = z
    rw [he]
    ext <;> simp [dualToPlane,saddlePairing]
  · intro hgrad y
    have he : fderiv ℝ P x = planeToDual z := by rw [← hgrad,planeToDual_gradient]
    have hD0 : HasFDerivAt G (0 : SaddlePlane →L[ℝ] ℝ) x := by
      rwa [he,sub_self] at hD
    let L (t : ℝ) := x+t • (y-x)
    have hC : ConvexOn ℝ univ (G ∘ L) := by
      refine ⟨convex_univ,?_⟩
      intro s _ t _ a b ha hb hab
      have h := hG.2 (Set.mem_univ (L s)) (Set.mem_univ (L t)) ha hb hab
      have hE : L (a • s+b • t) = a • L s+b • L t := by
        simp only [L, smul_eq_mul, smul_add, smul_smul, add_smul]
        have he : a • x+b • x = x := by rw [← add_smul,hab,one_smul]
        calc
          _ = (a • x+b • x)+((a*s) • (y-x)+(b*t) • (y-x)) := by
            rw [he]
          _ = _ := by abel
      rw [← hE] at h
      exact h
    have hline : HasDerivAt L (y-x) 0 := by
      simpa [L] using ((hasDerivAt_id (0:ℝ)).smul_const (y-x)).const_add x
    have hlin := hD0.comp_hasDerivAt_of_eq 0 hline (by simp [L])
    have hh := hC.le_slope_of_hasDerivAt (Set.mem_univ (0:ℝ)) (Set.mem_univ (1:ℝ))
      (by norm_num) hlin
    have h1 : L 1 = y := by simp [L]
    simp only [ContinuousLinearMap.zero_apply,slope,sub_zero,inv_one,one_smul,
      Function.comp_apply,h1] at hh
    have h0 : L 0 = x := by simp [L]
    rw [h0] at hh
    simpa only [G,planeToDual_apply] using sub_nonneg.mp hh

private theorem envelopeDerivative (P : SaddlePlane → ℝ) (hP : Differentiable ℝ P)
    (L : SaddlePlane → SaddlePlane) (z : SaddlePlane)
    (hL : DifferentiableAt ℝ L z) (hgrad : pressureGradient P (L z) = z) :
    HasFDerivAt (fun y => P (L y)-saddlePairing (L y) y) (-planeToDual (L z)) z := by
  let A := fderiv ℝ L z
  have hPL := ((hP (L z)).hasFDerivAt).comp z hL.hasFDerivAt
  have h₁ := ((fst ℝ ℝ ℝ).hasFDerivAt.comp z hL.hasFDerivAt).mul (fst ℝ ℝ ℝ).hasFDerivAt
  have h₂ := ((snd ℝ ℝ ℝ).hasFDerivAt.comp z hL.hasFDerivAt).mul (snd ℝ ℝ ℝ).hasFDerivAt
  have hh := hPL.sub (h₁.add h₂)
  apply hh.congr_fderiv
  apply ContinuousLinearMap.ext
  intro d
  have hgrad' : fderiv ℝ P (L z) = planeToDual z :=
    (planeToDual_gradient P (L z)).symm.trans (congrArg planeToDual hgrad)
  rw [hgrad']
  simp only [planeToDual_apply,neg_apply,comp_apply,sub_apply,add_apply,
    smul_apply,smul_eq_mul,Function.comp_apply]
  change saddlePairing (A d) z -
    ((L z).1*d.1+z.1*(A d).1+((L z).2*d.2+z.2*(A d).2)) = -saddlePairing d (L z)
  unfold saddlePairing
  ring

/-- The local gradient inverse gives the exact Hessian of the canonical
dual value: minus the inverse of the positive pressure Hessian. -/
theorem entropyHessian_of_local_pressure
    (P : SaddlePlane → ℝ) (hP : ContDiff ℝ 2 P) (hConv : ConvexOn ℝ univ P)
    (x z : SaddlePlane) (hz : pressureGradient P x = z)
    (hPos : ∀ d ≠ 0, 0 < saddlePairing d (fderiv ℝ (pressureGradient P) x d)) :
    let value := fun z : SaddlePlane => sInf (Set.range (fun y : SaddlePlane => P y-saddlePairing y z))
    ContDiffAt ℝ 2 value z ∧ ∃ A : SaddlePlane ≃L[ℝ] SaddlePlane,
      (A : SaddlePlane →L[ℝ] SaddlePlane) = fderiv ℝ (pressureGradient P) x ∧
      HasFDerivAt (fderiv ℝ value) (-(planeToDual.comp A.symm.toContinuousLinearMap)) z ∧
      ∀ d ≠ 0, ((fderiv ℝ (fderiv ℝ value) z) d) d < 0 := by
  intro value
  let g := pressureGradient P
  let D := fderiv ℝ g x
  have hker (d : SaddlePlane) (hd : D d = 0) : d = 0 := by
    by_contra! hn
    have hp := hPos d hn
    change 0 < saddlePairing d (D d) at hp
    rw [hd] at hp
    simp [saddlePairing] at hp
  have hInj : Function.Injective D := by
    intro u v h
    exact sub_eq_zero.mp (hker (u-v) (by rw [map_sub,h,sub_self]))
  let A : SaddlePlane ≃L[ℝ] SaddlePlane :=
    (LinearEquiv.ofInjectiveEndo D.toLinearMap hInj).toContinuousLinearEquiv
  have hA : (A : SaddlePlane →L[ℝ] SaddlePlane) = D := rfl
  have hg := pressureGradient_C1 P hP
  have hDf : HasFDerivAt g (A : SaddlePlane →L[ℝ] SaddlePlane) x := by
    rw [hA]
    exact (hg.differentiable le_rfl x).hasFDerivAt
  have hDS := (hg.contDiffAt (x := x)).hasStrictFDerivAt' hDf le_rfl
  let J := hDS.localInverse g A x
  have hJ : ContDiffAt ℝ 1 J (g x) :=
    (hg.contDiffAt (x := x)).to_localInverse hDf le_rfl
  have hJ₀ : HasFDerivAt J (A.symm : SaddlePlane →L[ℝ] SaddlePlane) (g x) :=
    hDS.to_localInverse.hasFDerivAt
  have gz : g x = z := hz
  rw [gz] at hJ hJ₀
  have hRight := hDS.eventually_right_inverse
  change ∀ᶠ y in 𝓝 (g x), g (J y) = y at hRight
  rw [gz] at hRight
  change ∀ᶠ y in 𝓝 z, g (J y) = y at hRight
  let v' := fun y : SaddlePlane => -planeToDual (J y)
  have hval : value =ᶠ[𝓝 z] (fun y => P (J y)-saddlePairing (J y) y) := by
    filter_upwards [hRight] with y hy
    apply IsLeast.csInf_eq
    refine ⟨⟨J y,rfl⟩,?_⟩
    rintro _ ⟨v,rfl⟩
    exact (globalMin_iff_pressureGradient P (hP.differentiable (by norm_num)) hConv _ _).mpr hy v
  have hEnv : ∀ᶠ y in 𝓝 z, HasFDerivAt value (v' y) y := by
    filter_upwards [hRight,hJ.eventually (by simp),hval.eventuallyEq_nhds] with y hy hJy hVy
    exact (envelopeDerivative P (hP.differentiable (by norm_num)) J y
      (hJy.differentiableAt le_rfl) hy).congr_of_eventuallyEq hVy
  have hEq : fderiv ℝ value =ᶠ[𝓝 z] v' := hEnv.mono fun y hy => hy.fderiv
  have hCDval : ContDiffAt ℝ 2 value z := by
    apply (contDiffAt_succ_iff_hasFDerivAt (n := 1)).mpr
    exact ⟨v',⟨_,hEnv,fun y hy => hy⟩,(planeToDual.contDiff.contDiffAt.comp z hJ).neg⟩
  have hv : HasFDerivAt v' (-(planeToDual.comp A.symm.toContinuousLinearMap)) z :=
    (planeToDual.hasFDerivAt.comp z hJ₀).neg
  have hFinal := hv.congr_of_eventuallyEq hEq
  refine ⟨hCDval,A,hA,hFinal,?_⟩
  intro d hd
  rw [hFinal.fderiv]
  simp only [neg_apply,comp_apply,planeToDual_apply]
  have hn : A.symm d ≠ 0 := by intro h; exact hd (by simpa using congrArg A h)
  have hp := hPos (A.symm d) hn
  change 0 < saddlePairing (A.symm d) (D (A.symm d)) at hp
  have he : D (A.symm d) = d := by rw [← hA]; exact A.apply_symm_apply d
  rw [he,saddlePair_symm] at hp
  exact neg_lt_zero.mpr hp

/-- Negative-definite Hessian of the exact canonical coefficient entropy,
not only strict concavity or a linewise pressure estimate. -/
theorem canonicalEntropy_joint_Hessian_neg
    (a b : ℕ → ℕ) (turns : ℕ → List Bool) (α : ℝ)
    (ha : ∀ n, 0 < a n) (hab : ∀ n, a n < b n)
    (hcop : ∀ n, (a n).Coprime (b n))
    (hlab : ∀ n, fareyLabel (0,1) (1,2) (turns n) = (a n, a n+b n))
    (hbInf : Tendsto (fun n => (b n : ℝ)) atTop atTop) (hα : 0 ≤ α)
    (hslope : Tendsto (fun n => (a n : ℝ)/(b n : ℝ)) atTop (𝓝 α))
    (z : SaddlePlane) (hz : z ∈ entropyInterior α) :
    ContDiffAt ℝ 2 (canonicalEntropy α) z ∧
    ∃ x : SaddlePlane, ∃ A : SaddlePlane ≃L[ℝ] SaddlePlane,
      pressureGradient (realMarkovPressure α) x = z ∧
      (A : SaddlePlane →L[ℝ] SaddlePlane) = fderiv ℝ (pressureGradient (realMarkovPressure α)) x ∧
      HasFDerivAt (fderiv ℝ (canonicalEntropy α))
        (-(planeToDual.comp A.symm.toContinuousLinearMap)) z ∧
      ∀ d ≠ 0, ((fderiv ℝ (fderiv ℝ (canonicalEntropy α)) z) d) d < 0 := by
  let z' := saddlePoint z.1 z.2
  let μ (n : ℕ) := (b n:ℝ) • z'
  have hc : Tendsto (fun n => (b n : ℝ)⁻¹ • μ n) atTop (𝓝 z') := by
    have he (n : ℕ) : (b n:ℝ)⁻¹ • μ n = z' := by
      have hb : (0:ℝ) < b n := by exact_mod_cast (ha n).trans (hab n)
      simp [μ,smul_smul,hb.ne']
    simpa only [he] using (tendsto_const_nhds : Tendsto (fun _ : ℕ => z') atTop (𝓝 z'))
  obtain ⟨x,hx,_⟩ := actualChristoffel_saddle_limit a b turns α μ z' ha hab hcop hlab hbInf hα
    hslope hc hz.1 hz.2.1 hz.2.2.1 hz.2.2.2
  let P := realMarkovPressure α
  have hP := realMarkovPressure_joint_C2 a b turns α ha hab hcop hlab hbInf hα hslope
  have hC := realMarkovPressure_convexOn a b turns α ha hab hcop hlab hbInf hα hslope
  have hgrad : pressureGradient P x = z :=
    (globalMin_iff_pressureGradient P (hP.differentiable (by norm_num)) hC x z).mp hx
  obtain ⟨hCD,A,hA,hDeriv,hNeg⟩ := entropyHessian_of_local_pressure P hP hC x z hgrad
    (realMarkovPressure_Hessian_pos a b turns α ha hab hcop hlab hbInf hα hslope x)
  exact ⟨hCD,x,A,hgrad,hA,hDeriv,hNeg⟩

#print axioms canonicalEntropy_joint_Hessian_neg
#print axioms entropyHessian_of_local_pressure
#print axioms globalMin_iff_pressureGradient
#print axioms envelopeDerivative
end AIMath.Markov
