import EntropyCovarianceAllTilts

namespace AIMath.Markov
open I1

noncomputable def finitePressureLine (H : List Bool) (x y d e t : ℝ) : ℝ :=
  Real.log (wordZ H (x+t*d) (y+t*e))

theorem finitePressureLine_deriv_at (H : List Bool) (x y d e t : ℝ) :
    DifferentiableAt ℝ (finitePressureLine H x y d e) t := by
  let G := centeredRealLogLine H (0,0) (x+t*d) (y+t*e) d e
  have hG := (centeredRealLogLine_derivatives H (0,0) (x+t*d) (y+t*e) d e).1
  have hh := hG.comp_of_eq t ((hasDerivAt_id t).sub_const t) (by simp)
  have h := hh.add_const (Real.log (wordZ H (x+t*d) (y+t*e)))
  refine h.differentiableAt.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => ?_)
  dsimp [finitePressureLine, centeredRealLogLine, Function.comp_def, id]
  push_cast
  ring_nf

theorem finitePressureLine_curvature (H : List Bool) (x y d e t η Λ : ℝ)
    (hη : 0 < η) (h1 : η ≤ 1) (hΛ : 1 ≤ Λ)
    (hx : η ≤ Real.exp (x+t*d)) (hy : η ≤ Real.exp (y+t*e))
    (hx' : Real.exp (x+t*d) ≤ Λ) (hy' : Real.exp (y+t*e) ≤ Λ)
    (hd : |d| ≤ 1) (he : |e| ≤ 1) :
    let q := η^3/(32*Λ^3)
    ∃ V : ℝ, HasDerivAt (deriv (finitePressureLine H x y d e)) V t ∧
      (4*q^2/(3*Real.pi^2))*((H.length/3:ℕ):ℝ)*(d^2+e^2) ≤ V := by
  intro q
  let G := centeredRealLogLine H (0,0) (x+t*d) (y+t*e) d e
  have hGs := centeredRealLogLine_derivatives H (0,0) (x+t*d) (y+t*e) d e
  have hG : DifferentiableAt ℝ (deriv G) 0 := hGs.2.differentiableAt
  have hTranslate : finitePressureLine H x y d e =
      (fun s => G (s-t) + Real.log (wordZ H (x+t*d) (y+t*e))) := by
    funext s
    dsimp [finitePressureLine, G, centeredRealLogLine]
    push_cast
    ring_nf
  have hDeriv : deriv (finitePressureLine H x y d e) = fun s => deriv G (s-t) := by
    funext s
    have hDs : DifferentiableAt ℝ (finitePressureLine H x y d e) s :=
      finitePressureLine_deriv_at H x y d e s
    have hh : G = (fun v => finitePressureLine H x y d e (v+t) -
        Real.log (wordZ H (x+t*d) (y+t*e))) := by
      funext v
      rw [hTranslate]
      simp
    have hGdiff : DifferentiableAt ℝ G (s-t) := by
      rw [hh]
      have hd : DifferentiableAt ℝ (fun r : ℝ => r+t) (s-t) := by exact differentiableAt_id.add_const t
      exact ((finitePressureLine_deriv_at H x y d e (s-t+t)).comp (s-t) hd).sub_const _
    have hh' := (hGdiff.hasDerivAt.comp s ((hasDerivAt_id s).sub_const t)).add_const
        (Real.log (wordZ H (x+t*d) (y+t*e)))
    rw [hTranslate]
    simpa [Function.comp_def, id] using hh'.deriv
  have hDd := hGs.2.comp_of_eq t ((hasDerivAt_id t).sub_const t) (by simp)
  have hBound := word_covariance_lower_all_tilts H (0,0) (x+t*d) (y+t*e)
    η Λ d e hη h1 hx hy hΛ hx' hy' hd he
  rw [hDeriv]
  have hD : DifferentiableAt ℝ (fun s => deriv G (s-t)) t := by
    simpa [G,Function.comp_def,id] using hDd.differentiableAt
  refine ⟨_,hD.hasDerivAt,?_⟩
  have hv := hDd.deriv
  simp only [Function.comp_def, id_eq, mul_one] at hv
  change deriv (fun s => deriv G (s-t)) t = _ at hv
  rw [hv]
  dsimp [q]
  dsimp at hBound
  convert (le_div_iff₀ (by norm_num : (0 : ℝ) < 2)).mp hBound using 1 ; ring

#print axioms finitePressureLine_curvature
end AIMath.Markov
