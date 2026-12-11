import CubicCovariance

namespace AIMath.Markov.I1
open Complex

noncomputable def phaseCenteredPhi (H : List Bool) (c : Point)
    (sx sy d e t : ℝ) : ℂ :=
  let m := moment Finset.univ (baseTiltWeight H sx sy) (centeredDirectionalScore H c d e)
  Complex.exp (-((m 1 0 / m 0 0 : ℝ) : ℂ)*((t:ℂ)*Complex.I)) *
    phi (wordSites H c) (siteProbability H c sx sy) (t*d) (t*e)

theorem phaseCenteredPhi_norm (H : List Bool) (c : Point)
    (sx sy d e t : ℝ) :
    ‖phaseCenteredPhi H c sx sy d e t‖ =
    ‖phi (wordSites H c) (siteProbability H c sx sy) (t*d) (t*e)‖ := by
  simp [phaseCenteredPhi, Complex.norm_exp, Complex.mul_re]

theorem word_phi_local_cubic_after_phase (M : ℝ) (hM : 0 ≤ M) :
    ∃ r A : ℝ, 0 < r ∧ 0 ≤ A ∧ ∀ (H : List Bool) (c : Point) (sx sy d e t : ℝ),
      |sx| ≤ M → |sy| ≤ M → |d| ≤ 1 → |e| ≤ 1 → |t| ≤ r →
      let m := moment Finset.univ (baseTiltWeight H sx sy) (centeredDirectionalScore H c d e)
      ∃ R : ℂ, ‖R‖ ≤ A*((H.length:ℝ)+1)*|t|^3 ∧
        phaseCenteredPhi H c sx sy d e t =
          Complex.exp (-(((m 2 0 / m 0 0 - (m 1 0 / m 0 0)^2)*t^2/2 : ℝ):ℂ) + R) := by
  obtain ⟨r₁,A,B,hr₁,hA,hB,hC⟩ := centeredComplexLogLine_uniform_cubic M hM
  obtain ⟨r₂,hr₂,hL⟩ := word_phi_on_imaginary_log_line M hM
  refine ⟨min r₁ r₂,A,lt_min hr₁ hr₂,hA,?_⟩
  intro H c sx sy d e t hx hy hd he ht m
  let u : ℂ := (t:ℂ)*Complex.I
  have hu : ‖u‖ = |t| := by simp [u, Complex.norm_real, Real.norm_eq_abs]
  have hC' := hC H c sx sy d e hx hy hd he u (hu.trans_le (ht.trans (min_le_left _ _))) |>.1
  change ‖centeredComplexLogLine H c sx sy d e u -
    (((m 1 0 / m 0 0 : ℝ):ℂ)*u +
    ((m 2 0 / m 0 0 - (m 1 0 / m 0 0)^2 : ℝ):ℂ)*u^2/2)‖ ≤ _ at hC'
  let Q : ℝ := (m 2 0 / m 0 0 - (m 1 0 / m 0 0)^2) * t^2 / 2
  have hp : u^2 = -((t^2:ℝ):ℂ) := by
    change ((t:ℂ)*Complex.I)^2 = _
    rw [mul_pow, Complex.I_sq]
    push_cast
    ring
  let lin : ℂ := ((m 1 0 / m 0 0 : ℝ):ℂ)*u
  have hquad : (((m 2 0 / m 0 0 - (m 1 0 / m 0 0)^2 : ℝ):ℂ)*u^2/2) = -(Q:ℂ) := by
    rw [hp]
    push_cast [Q]
    ring
  have hnorm : ‖centeredComplexLogLine H c sx sy d e u - (lin - (Q:ℂ))‖ ≤
      A*((H.length:ℝ)+1)*|t|^3 := by
    rw [hquad, hu] at hC'
    simpa only [sub_eq_add_neg, lin] using hC'
  use centeredComplexLogLine H c sx sy d e u - (lin - (Q:ℂ)), hnorm
  unfold phaseCenteredPhi
  rw [hL H c sx sy d e t hx hy (by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) hd).trans (ht.trans (min_le_right _ _)))
    (by rw [abs_mul]
        exact (mul_le_of_le_one_right (abs_nonneg _) he).trans (ht.trans (min_le_right _ _)))]
  rw [← Complex.exp_add]
  congr 1
  ring

theorem word_covariance_lower_all_tilts (H : List Bool) (c : Point)
    (sx sy η Λ d e : ℝ) (hη : 0 < η) (h1 : η ≤ 1)
    (hx : η ≤ Real.exp sx) (hw : η ≤ Real.exp sy)
    (h1' : 1 ≤ Λ) (hx' : Real.exp sx ≤ Λ) (hw' : Real.exp sy ≤ Λ)
    (hd : |d| ≤ 1) (he : |e| ≤ 1) :
    let q := η^3/(32*Λ^3)
    let m := moment Finset.univ (baseTiltWeight H sx sy) (centeredDirectionalScore H c d e)
    (2*q^2/(3*Real.pi^2)) * ((H.length/3:ℕ):ℝ) * (d^2+e^2) ≤ (m 2 0 / m 0 0 - (m 1 0 / m 0 0)^2)/2 := by
  intro q m
  let M := max |sx| |sy|
  have hM : 0 ≤ M := (abs_nonneg sx).trans (le_max_left _ _)
  obtain ⟨r,A,hr,hA,hC⟩ := word_phi_local_cubic_after_phase M hM
  have hsmall : 0 < min r Real.pi := lt_min hr Real.pi_pos
  let k := (2*q^2/(3*Real.pi^2)) * ((H.length/3:ℕ):ℝ) * (d^2+e^2)
  apply quadratic_lower_of_cubic_torus
    (phaseCenteredPhi H c sx sy d e)
    (min r Real.pi) (A*((H.length:ℝ)+1)) k ((m 2 0 / m 0 0 - (m 1 0 / m 0 0)^2) / 2) hsmall (by positivity)
  · intro t ht
    obtain ⟨R,hR,hEq⟩ := hC H c sx sy d e t (le_max_left _ _) (le_max_right _ _)
      hd he (ht.trans (min_le_left _ _))
    refine ⟨R,hR,?_⟩
    rw [hEq]
    congr 3
    dsimp [m]
    ring_nf
  · intro t ht
    rw [phaseCenteredPhi_norm]
    have hd' : |t*d| ≤ Real.pi := by
      rw [abs_mul]; exact (mul_le_of_le_one_right (abs_nonneg _) hd).trans
        (ht.trans (min_le_right _ _))
    have he' : |t*e| ≤ Real.pi := by
      rw [abs_mul]; exact (mul_le_of_le_one_right (abs_nonneg _) he).trans
        (ht.trans (min_le_right _ _))
    have h := word_phi_norm_torus H c sx sy η Λ (t*d) (t*e)
      hη h1 hx hw h1' hx' hw' hd' he'
    change _ ≤ Real.exp (-(2*q^2/(3*Real.pi^2))*((t*d)^2+(t*e)^2))^(H.length/3) at h
    rw [← Real.exp_nat_mul] at h
    refine h.trans (le_of_eq ?_)
    congr 1
    dsimp [k]
    ring_nf

#print axioms phaseCenteredPhi_norm
#print axioms word_phi_local_cubic_after_phase
#print axioms word_covariance_lower_all_tilts
end AIMath.Markov.I1
