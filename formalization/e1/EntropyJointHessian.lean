import EntropyJointPressure
import EntropyRealLineAnalytic

namespace AIMath.Markov
open Filter Set
open scoped Topology

abbrev SaddlePlane := ℝ × ℝ

noncomputable def dualToPlane : (SaddlePlane →L[ℝ] ℝ) →L[ℝ] SaddlePlane :=
  (ContinuousLinearMap.apply ℝ ℝ (1,0)).prod (ContinuousLinearMap.apply ℝ ℝ (0,1))

theorem dualToPlane_pairing (A : SaddlePlane →L[ℝ] ℝ) (d : SaddlePlane) :
    saddlePairing d (dualToPlane A) = A d := by
  have h : d = d.1 • ((1,0):SaddlePlane) + d.2 • ((0,1):SaddlePlane) := by
    ext <;> simp
  change d.1*A (1,0)+d.2*A (0,1) = _
  simpa only [map_add,map_smul,smul_eq_mul] using (congrArg A h).symm

noncomputable def pressureGradient (P : SaddlePlane → ℝ) (x : SaddlePlane) : SaddlePlane :=
  dualToPlane (fderiv ℝ P x)

theorem pressureGradient_C1 (P : SaddlePlane → ℝ) (hP : ContDiff ℝ 2 P) :
    ContDiff ℝ 1 (pressureGradient P) := by
  have h : ContDiff ℝ ((1:WithTop ℕ∞)+1) P := hP
  have hD := (contDiff_succ_iff_fderiv.mp h).2.2
  exact dualToPlane.contDiff.comp hD

private theorem hasDerivAt_affineLine (x d : SaddlePlane) (t : ℝ) :
    HasDerivAt (fun s : ℝ => x+s • d) d t := by
  simpa using ((hasDerivAt_id t).smul_const d).const_add x

theorem gradientHessian_pairing_eq_line (P : SaddlePlane → ℝ) (hP : ContDiff ℝ 2 P)
    (x d : SaddlePlane) :
    saddlePairing d ((fderiv ℝ (pressureGradient P) x) d) =
      deriv (deriv (fun t : ℝ => P (x+t • d))) 0 := by
  let L := fun t : ℝ => x+t • d
  have hD : Differentiable ℝ P := hP.differentiable (by norm_num)
  have hDD : Differentiable ℝ (fderiv ℝ P) := by
    have h : ContDiff ℝ ((1:WithTop ℕ∞)+1) P := hP
    exact (contDiff_succ_iff_fderiv.mp h).2.2.differentiable le_rfl
  have h₁ : deriv (fun t : ℝ => P (L t)) = fun t => (fderiv ℝ P (L t)) d := by
    funext t
    exact ((hD (L t)).hasFDerivAt.comp_hasDerivAt t (hasDerivAt_affineLine x d t)).deriv
  rw [h₁]
  let A := fderiv ℝ (fderiv ℝ P) x
  have h₂ : HasDerivAt (fun t => (fderiv ℝ P (L t)) d) ((A d) d) 0 := by
    have ht : HasDerivAt (fun t => fderiv ℝ P (L t)) (A d) 0 :=
      (hDD x).hasFDerivAt.comp_hasDerivAt_of_eq 0 (hasDerivAt_affineLine x d 0) (by simp [L])
    exact (ContinuousLinearMap.apply ℝ ℝ d).hasFDerivAt.comp_hasDerivAt 0 ht
  rw [h₂.deriv]
  have hGG : HasFDerivAt (pressureGradient P) (dualToPlane.comp A) x :=
    dualToPlane.hasFDerivAt.comp x (hDD x).hasFDerivAt
  rw [hGG.fderiv]
  exact dualToPlane_pairing _ _

theorem realMarkovPressure_Hessian_pos
    (a b : ℕ → ℕ) (turns : ℕ → List Bool) (α : ℝ)
    (ha : ∀ n, 0 < a n) (hab : ∀ n, a n < b n)
    (hcop : ∀ n, (a n).Coprime (b n))
    (hlab : ∀ n, fareyLabel (0,1) (1,2) (turns n) = (a n, a n+b n))
    (hbInf : Tendsto (fun n => (b n : ℝ)) atTop atTop) (hα : 0 ≤ α)
    (hslope : Tendsto (fun n => (a n : ℝ)/(b n : ℝ)) atTop (𝓝 α))
    (x d : SaddlePlane) (hd : d ≠ 0) :
    0 < saddlePairing d ((fderiv ℝ (pressureGradient (realMarkovPressure α)) x) d) := by
  let P := realMarkovPressure α
  let A := fderiv ℝ (pressureGradient P) x
  have hn : 0 < ‖d‖ := norm_pos_iff.mpr hd
  let v : SaddlePlane := ‖d‖⁻¹ • d
  have hvNorm : ‖v‖ = 1 := by
    dsimp [v]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hn), inv_mul_cancel₀ hn.ne']
  have hv : v ≠ 0 := by intro he; simp [he] at hvNorm
  have hQ : 0 < v.1^2+v.2^2 := by
    by_contra! h
    have h₁ : v.1 = 0 := by nlinarith [sq_nonneg v.2]
    have h₂ : v.2 = 0 := by nlinarith [sq_nonneg v.1]
    exact hv (Prod.ext h₁ h₂)
  have hcurv := realMarkovPressure_directional_curvature a b turns α ha hab hcop hlab hbInf hα hslope
    x v (by rw [hvNorm])
  have hP := realMarkovPressure_joint_C2 a b turns α ha hab hcop hlab hbInf hα hslope
  have hline := gradientHessian_pairing_eq_line P hP x v
  have hpos : 0 < saddlePairing v (A v) := by
    rw [hline]
    exact (mul_pos (div_pos (boxCurvature_pos _) (by norm_num)) hQ).trans_le hcurv
  have he : saddlePairing v (A v) = (‖d‖⁻¹)^2 * saddlePairing d (A d) := by
    dsimp [v]
    rw [map_smul]
    unfold saddlePairing
    simp only [Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
    ring
  rw [he] at hpos
  exact pos_of_mul_pos_right hpos (by positivity)

#print axioms gradientHessian_pairing_eq_line
#print axioms realMarkovPressure_Hessian_pos
end AIMath.Markov
