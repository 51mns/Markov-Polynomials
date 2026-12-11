import CubicRemainder

namespace AIMath.Markov.I1
open Complex

/-- A local cubic error cannot conceal a quadratic gap in exact torus decay. -/
theorem quadratic_lower_of_cubic_torus (f : ℝ → ℂ) (r A k Q : ℝ)
    (hr : 0 < r) (hA : 0 ≤ A)
    (hlocal : ∀ t : ℝ, |t| ≤ r → ∃ R : ℂ, ‖R‖ ≤ A*|t|^3 ∧
      f t = Complex.exp (-((Q*t^2:ℝ):ℂ)+R))
    (hglobal : ∀ t : ℝ, |t| ≤ r → ‖f t‖ ≤ Real.exp (-k*t^2)) :
    k ≤ Q := by
  by_contra! h
  let t := min r ((k-Q)/(2*(A+1)))
  have ht : 0 < t := lt_min hr (by have : 0 < k-Q := sub_pos.mpr h; positivity : 0 < (k-Q)/(2*(A+1)))
  have htr : |t| ≤ r := by rw [abs_of_pos ht]; exact min_le_left _ _
  obtain ⟨R,hR,hF⟩ := hlocal t htr
  have hG := hglobal t htr
  rw [hF, Complex.norm_exp, Real.exp_le_exp] at hG
  simp only [Complex.add_re, Complex.neg_re, Complex.ofReal_re] at hG
  have hre : -‖R‖ ≤ R.re := by
    have ha := (le_abs_self (-R.re)).trans (by simpa only [abs_neg] using Complex.abs_re_le_norm R)
    linarith
  rw [abs_of_pos ht] at hR
  have ht2 : 0 < t^2 := by positivity
  have hscale : t*(2*(A+1)) ≤ k-Q := by
    apply (le_div_iff₀ (by positivity : 0 < 2*(A+1))).mp
    exact min_le_right _ _
  have hsmall : A*t < k-Q := by nlinarith
  have hbig : (k-Q)*t^2 ≤ (A*t)*t^2 := by nlinarith
  exact (not_lt_of_ge hbig) (mul_lt_mul_of_pos_right hsmall ht2)


theorem word_covariance_lower_from_torus (H : List Bool) (c : Point)
    (sx sy η Λ d e : ℝ) (hη : 0 < η) (h1 : η ≤ 1)
    (hx : η ≤ Real.exp sx) (hw : η ≤ Real.exp sy)
    (h1' : 1 ≤ Λ) (hx' : Real.exp sx ≤ Λ) (hw' : Real.exp sy ≤ Λ)
    (hd : |d| ≤ 1) (he : |e| ≤ 1)
    (hstationary : moment Finset.univ (baseTiltWeight H sx sy)
      (centeredDirectionalScore H c d e) 1 0 = 0) :
    let q := η^3/(32*Λ^3)
    let m := moment Finset.univ (baseTiltWeight H sx sy) (centeredDirectionalScore H c d e)
    (2*q^2/(3*Real.pi^2)) * ((H.length/3:ℕ):ℝ) * (d^2+e^2) ≤ (m 2 0 / m 0 0)/2 := by
  intro q m
  let M := max |sx| |sy|
  have hM : 0 ≤ M := (abs_nonneg sx).trans (le_max_left _ _)
  obtain ⟨r,A,hr,hA,hC⟩ := word_phi_local_cubic_at_stationary M hM
  have hsmall : 0 < min r Real.pi := lt_min hr Real.pi_pos
  let k := (2*q^2/(3*Real.pi^2)) * ((H.length/3:ℕ):ℝ) * (d^2+e^2)
  apply quadratic_lower_of_cubic_torus
    (fun t => phi (wordSites H c) (siteProbability H c sx sy) (t*d) (t*e))
    (min r Real.pi) (A*((H.length:ℝ)+1)) k (m 2 0 / m 0 0 / 2) hsmall (by positivity)
  · intro t ht
    obtain ⟨R,hR,hEq⟩ := hC H c sx sy d e t (le_max_left _ _) (le_max_right _ _)
      hd he (ht.trans (min_le_left _ _)) hstationary
    refine ⟨R,hR,?_⟩
    rw [hEq]
    congr 3
    dsimp [m]
    ring_nf
  · intro t ht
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

#print axioms word_covariance_lower_from_torus
#print axioms quadratic_lower_of_cubic_torus
end AIMath.Markov.I1
