import IntegratedContrast
import WordDecay

namespace AIMath.Markov.I1

open MeasureTheory
noncomputable section

def planarPhi (H : List Bool) (c : Point) (sx sy : ℝ) (z : ℂ) : ℂ :=
  phi (wordSites H c) (siteProbability H c sx sy) z.re z.im

theorem planarPhi_continuous (H : List Bool) (c : Point) (sx sy : ℝ) :
    Continuous (planarPhi H c sx sy) := by
  change Continuous ((Function.uncurry (phi (wordSites H c) (siteProbability H c sx sy))) ∘
    (fun z : ℂ => (z.re,z.im)))
  exact (continuous_phi (wordSites H c) (siteProbability H c sx sy)).comp
    (Complex.continuous_re.prodMk Complex.continuous_im)

/-- A positive integral certificate for the same Fourier kernel as the
original EVW minor. The tilt-box bounds provide whole-torus decay by
the genuine finite-word theorem, not as a separate analytic assumption.
Only the local Taylor model and covariance bounds are supplied. -/
theorem word_positive_contrast_of_local (H : List Bool) (c d : Point) (sx sy η Λ : ℝ)
    (hη : 0 < η) (h1 : η ≤ 1) (hx : η ≤ Real.exp sx) (hw : η ≤ Real.exp sy)
    (h1' : 1 ≤ Λ) (hx' : Real.exp sx ≤ Λ) (hw' : Real.exp sy ≤ Λ)
    (hL : 3 ≤ H.length)
    (Q : ℂ → ℝ) (hQ : Continuous Q) (b A B r₀ : ℝ)
    (hb : 0 < b) (hA : 0 ≤ A) (hB : 0 < B) (hr₀ : 0 < r₀) (hrπ : r₀ ≤ Real.pi)
    (hBdecay : b ≤ ((η^3/(32*Λ^3))^2/(9*Real.pi^2))*(H.length:ℝ))
    (hCut : A*r₀ ≤ b)
    (hLower : ∀ z, 2*b*‖z‖^2 ≤ Q z)
    (hActualUpper : ∀ z, Q z ≤ B*‖z‖^2)
    (hLocal : ∀ z ∈ planeSquare, ‖z‖ ≤ r₀ → ∃ R : ℂ,
      ‖R‖ ≤ A*‖z‖^3 ∧ planarPhi H c sx sy z = Complex.exp (-(Q z : ℂ)+R))
    (hGap :
      let E := ((d.1 : ℝ)^2+(d.2 : ℝ)^2)
      (2*E/r₀)*b^(-(5:ℝ)/2)+(E^2/12)*b^(-(6:ℝ)/2)+(E*A)*b^(-(7:ℝ)/2) <
        E/(8*Real.pi*B^2)) :
    0 < (boxIntegral (fun s t => (2 * (1 - (Real.cos
          ((d.1 : ℝ)*s+(d.2 : ℝ)*t) : ℂ))) * phi (wordSites H c) (siteProbability H c sx sy) s t)).re
      / (2*Real.pi)^2 := by
  let E := ((d.1 : ℝ)^2+(d.2 : ℝ)^2)
  let F := planarPhi H c sx sy
  have hF : Continuous F := planarPhi_continuous _ _ _ _
  have htorus : ∀ z ∈ planeSquare, ‖F z‖ ≤ Real.exp (-b*‖z‖^2) := by
    intro z hz
    have h := word_phi_gaussian_torus H c sx sy η Λ z.re z.im
      hη h1 hx hw h1' hx' hw' hz.1 hz.2 hL
    change ‖F z‖ ≤ _
    refine h.trans ?_
    apply Real.exp_le_exp.mpr
    have hn : 0 ≤ z.re^2+z.im^2 := by positivity
    have hdom := mul_le_mul_of_nonneg_right hBdecay hn
    rw [Complex.sq_norm, Complex.normSq_apply]
    simpa [neg_mul, pow_two] using neg_le_neg hdom
  have hl : ∀ z, b*‖z‖^2 ≤ Q z := fun z => by
    have hh := hLower z
    change 2*b*‖z‖^2 ≤ Q z at hh
    have hn : 0 ≤ b*‖z‖^2 := by positivity
    linarith
  have hErr := weightOnSquare_pointwise F Q b A r₀ (d.1:ℝ) (d.2:ℝ)
    hb.le hA hr₀ hrπ hCut hLower htorus hLocal
  have hm : Measurable (weightOnSquare F (d.1:ℝ) (d.2:ℝ)) := by
    apply Measurable.indicator _ planeSquare_measurable
    apply Continuous.measurable
    unfold planarDot weight
    fun_prop
  have hbc := integrated_weighted_comparison _ hm Q hQ b B (d.1:ℝ) (d.2:ℝ)
    (2*E/r₀) (E^2/12) (E*A) hb hB
    (by unfold E; positivity) (by positivity) (by unfold E; positivity) hl hActualUpper hErr
  have hPos : 0 < (∫ z, weightOnSquare F (d.1:ℝ) (d.2:ℝ) z)/(2*Real.pi)^2 :=
    (sub_pos.mpr hGap).trans_le hbc
  rw [weightOnSquare_integral_eq_box _ hF] at hPos
  refine hPos.trans_le ?_
  apply le_of_eq
  congr 3
  funext s t
  simp [F, planarPhi, weight, Complex.ofReal_mul, Complex.ofReal_sub, Complex.mul_re, Complex.mul_im]

#print axioms planarPhi_continuous
#print axioms word_positive_contrast_of_local
end
end AIMath.Markov.I1
