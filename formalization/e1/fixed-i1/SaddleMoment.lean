import EntropyFiniteSaddle
import QualThreshold

namespace AIMath.Markov.I1
open scoped RealInnerProductSpace

noncomputable def centerVec (c : Point) : MarkovTiltSpace :=
  WithLp.toLp 2 ![(c.1:ℝ),(c.2:ℝ)]

theorem stationary_fderiv_to_word_moment (H : List Bool) (c : Point)
    (τ : MarkovTiltSpace) (d e : ℝ)
    (hs : fderiv ℝ (fun t => Real.log (entropyPartition Finset.univ (fullPathWeight H)
      (fullPathI H) (fullPathK H) (t 0) (t 1)) - ⟪t, centerVec c⟫) τ = 0) :
    moment Finset.univ (baseTiltWeight H (τ 0) (τ 1)) (centeredDirectionalScore H c d e) 1 0 = 0 := by
  let f (t : MarkovTiltSpace) := Real.log (wordZ H (t 0) (t 1)) - ⟪t,centerVec c⟫
  let v : MarkovTiltSpace := WithLp.toLp 2 ![d,e]
  let D : ℝ →L[ℝ] MarkovTiltSpace := (ContinuousLinearMap.id ℝ ℝ).smulRight v
  let L (t : ℝ) := τ + t • v
  have hD : HasDerivAt L v 0 := by
    have hh := D.hasFDerivAt.comp_hasDerivAt 0 (hasDerivAt_id 0)
    simpa [D,L,Function.comp_def] using hh.const_add τ
  have hL : L 0 = τ := by simp [L]
  have hlog : DifferentiableAt ℝ (fun t : MarkovTiltSpace => wordZ H (t 0) (t 1)) τ := by
    unfold wordZ entropyPartition
    fun_prop
  have hF : DifferentiableAt ℝ f τ := by
    have hi : DifferentiableAt ℝ (fun t : MarkovTiltSpace => ⟪t,centerVec c⟫) τ := by
      have h := ((innerSL ℝ) (centerVec c)).differentiableAt (x:=τ)
      change DifferentiableAt ℝ (fun t => ⟪centerVec c,t⟫) τ at h
      convert h using 1
      funext t; exact real_inner_comm _ _
    exact (hlog.log (entropyWordPartition_pos _ _ _).ne').sub hi
  have hFD : HasFDerivAt f (0:MarkovTiltSpace →L[ℝ] ℝ) (L 0) := by
    rw [hL]
    exact hs ▸ hF.hasFDerivAt
  have hh := (hFD.comp_hasDerivAt 0 hD).sub_const (Real.log (wordZ H (τ 0) (τ 1)) - ⟪τ,centerVec c⟫)
  have hEq : (fun t => (f ∘ L) t - (Real.log (wordZ H (τ 0) (τ 1)) - ⟪τ,centerVec c⟫)) =
      centeredRealLogLine H c (τ 0) (τ 1) d e := by
    funext t
    unfold f L centeredRealLogLine
    simp only [Function.comp_apply]
    rw [inner_add_left, real_inner_smul_left]
    simp [v, centerVec, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two,
      add_comm, mul_comm]
    ring
  change HasDerivAt (fun t => (f ∘ L) t - _) _ 0 at hh
  rw [hEq] at hh
  have hz := (centeredRealLogLine_derivatives H c (τ 0) (τ 1) d e).1.unique hh
  have hpos : 0 < moment Finset.univ (baseTiltWeight H (τ 0) (τ 1))
      (centeredDirectionalScore H c d e) 0 0 := by
    rw [centered_moment_partition]
    exact mul_pos (entropyWordPartition_pos _ _ _) (Real.exp_pos _)
  exact (div_eq_zero_iff.mp (by simpa using hz)).resolve_right hpos.ne'

#print axioms stationary_fderiv_to_word_moment
end AIMath.Markov.I1
