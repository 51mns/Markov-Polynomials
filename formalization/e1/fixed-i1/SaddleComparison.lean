import WeightedFourier
import WeightedBridge

namespace AIMath.Markov.I1

/-- Cubic errors in the centered complex logarithm absorb at most one of
the two units of Gaussian decay. This bound has no smallness-in-L condition. -/
theorem saddle_local_error (q beta L A r : ℝ) (R : ℂ)
    (hL : 0 ≤ L)
    (hq : 2 * beta * L * r^2 ≤ q)
    (hR : ‖R‖ ≤ A * L * r^3) (hdisk : A * r ≤ beta) :
    ‖Complex.exp (-(q : ℂ) + R) - Complex.exp (-(q : ℂ))‖ ≤
      A * L * r^3 * Real.exp (-(beta * L * r^2)) := by
  rw [Complex.exp_add, ← mul_sub_one, norm_mul, Complex.norm_exp]
  simp only [Complex.neg_re, Complex.ofReal_re]
  have h := Complex.norm_exp_sub_sum_le_norm_mul_exp R 1
  simp at h
  have h1 : ‖Complex.exp R - 1‖ ≤ ‖R‖ * Real.exp ‖R‖ := h
  have h2 : A * L * r^3 ≤ beta * L * r^2 := by
    calc
      _ = (A*r) * (L*r^2) := by ring
      _ ≤ beta * (L*r^2) := mul_le_mul_of_nonneg_right hdisk (by positivity)
      _ = _ := by ring
  calc
    _ ≤ Real.exp (-q) * (‖R‖ * Real.exp ‖R‖) :=
      mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
    _ = ‖R‖ * Real.exp (-q + ‖R‖) := by rw [Real.exp_add]; ring
    _ ≤ _ := by
      refine mul_le_mul hR ?_ (Real.exp_pos _).le ((norm_nonneg R).trans hR)
      apply Real.exp_le_exp.mpr
      linarith [hR.trans h2]

/-- Outside the small disc a sum of two Gaussian envelopes controls the
difference. The factor r/r₀ gives an extra inverse-square-root after scaling. -/
theorem saddle_tail_error (f g : ℂ) (beta L r r₀ : ℝ)
    (hr₀ : 0 < r₀) (htail : r₀ ≤ r)
    (hf : ‖f‖ ≤ Real.exp (-(beta * L * r^2)))
    (hg : ‖g‖ ≤ Real.exp (-(beta * L * r^2))) :
    ‖f-g‖ ≤ (2 * (r / r₀)) * Real.exp (-(beta * L * r^2)) := by
  have h1 : 1 ≤ r / r₀ := (le_div_iff₀ hr₀).mpr (by simpa using htail)
  calc
    _ ≤ ‖f‖ + ‖g‖ := norm_sub_le _ _
    _ ≤ 2 * Real.exp (-(beta * L * r^2)) := by linarith
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le

/-- Combine the small-disc and tail estimates into a continuous global
envelope, avoiding a measurable piecewise integrand at the cutoff. -/
theorem saddle_global_error (f : ℂ) (q beta L A r r₀ : ℝ)
    (hbeta : 0 ≤ beta) (hL : 0 ≤ L) (hA : 0 ≤ A) (hr : 0 ≤ r)
    (hr₀ : 0 < r₀) (hCut : A * r₀ ≤ beta)
    (hq : 2 * beta * L * r^2 ≤ q)
    (hf : ‖f‖ ≤ Real.exp (-(beta * L * r^2)))
    (hloc : r ≤ r₀ → ∃ R : ℂ, ‖R‖ ≤ A * L * r^3 ∧
      f = Complex.exp (-(q : ℂ) + R)) :
    ‖f - Complex.exp (-(q : ℂ))‖ ≤
      (A * L * r^3 + 2 * (r / r₀)) * Real.exp (-(beta * L * r^2)) := by
  by_cases h : r ≤ r₀
  · obtain ⟨R, hR, rfl⟩ := hloc h
    have hamb : A * r ≤ beta := (mul_le_mul_of_nonneg_left h hA).trans hCut
    apply (saddle_local_error q beta L A r R hL hq hR hamb).trans
    rw [add_mul]
    exact le_add_of_nonneg_right (by positivity)
  · have hg : ‖Complex.exp (-(q : ℂ))‖ ≤ Real.exp (-(beta * L * r^2)) := by
      rw [Complex.norm_exp]
      simp only [Complex.neg_re, Complex.ofReal_re]
      apply Real.exp_le_exp.mpr
      have hnn : 0 ≤ beta * L * r^2 := by positivity
      linarith
    apply (saddle_tail_error f _ beta L r r₀ hr₀ (le_of_not_ge h) hf hg).trans
    rw [add_mul]
    exact le_add_of_nonneg_left (by positivity)

/-- The exact global fourth-order defect of the cosine weight. -/
theorem weight_quartic_error (x : ℝ) : |weight x - x^2| ≤ x^4 / 12 := by
  have aux {f g : ℝ → ℝ} (h : ∀ t, HasDerivAt f (g t) t)
      (hg : ∀ t ≥ 0, 0 ≤ g t) {t : ℝ} (ht : 0 ≤ t) : f 0 ≤ f t := by
    have hmono : MonotoneOn f (Set.Ici 0) :=
      monotoneOn_of_deriv_nonneg (convex_Ici 0)
        (fun t ht => (h t).continuousAt.continuousWithinAt)
        (fun t ht => (h t).differentiableAt.differentiableWithinAt)
        (fun t ht => (h t).deriv ▸ hg t (interior_subset ht))
    exact hmono (by simp) ht ht
  have hsin (t : ℝ) (ht : 0 ≤ t) : 0 ≤ Real.sin t - t + t^3 / 6 := by
    have hd (y : ℝ) :
        HasDerivAt (fun z : ℝ => Real.sin z - z + z^3 / 6)
          (Real.cos y - 1 + y^2/2) y := by
      convert ((Real.hasDerivAt_sin y).sub (hasDerivAt_id y)).add
        (((hasDerivAt_id y).pow 3).div_const 6) using 1; simp [id]; ring
    simpa using aux hd (fun y hy => by linarith [Real.one_sub_sq_div_two_le_cos (x := y)]) ht
  have hcos (t : ℝ) (ht : 0 ≤ t) : Real.cos t ≤ 1 - t^2/2 + t^4/24 := by
    have hd (y : ℝ) :
        HasDerivAt (fun z : ℝ => 1 - z^2/2 + z^4/24 - Real.cos z)
          (Real.sin y - y + y^3/6) y := by
      convert (((((hasDerivAt_const y (1:ℝ)).sub
        (((hasDerivAt_id y).pow 2).div_const 2)).add
        (((hasDerivAt_id y).pow 4).div_const 24)).sub
        (Real.hasDerivAt_cos y))) using 1; simp [id]; ring
    have h := aux hd hsin ht
    norm_num at h
    linarith
  have hx : Real.cos x ≤ 1 - x^2/2 + x^4/24 := by
    rcases le_total 0 x with h | h
    · exact hcos x h
    · simpa [Real.cos_neg, even_two.neg_pow, (show Even (4:ℕ) by decide).neg_pow]
        using hcos (-x) (neg_nonneg.mpr h)
  rw [abs_of_nonpos (sub_nonpos.mpr (weight_bounds x).2)]
  unfold weight
  linarith

/-- Comparison integrand including the exact quartic weight error.
For x = e·theta and r = ‖theta‖ the hdot hypothesis is Cauchy–Schwarz. -/
theorem weighted_saddle_envelope (f g : ℂ) (A L r r₀ x E B : ℝ)

    (hdot : x^2 ≤ E * r^2)
    (hfg : ‖f-g‖ ≤ (A * L * r^3 + 2*(r/r₀))*B)
    (hg : ‖g‖ ≤ B) :
    ‖(weight x : ℂ)*f - ((x^2 : ℝ) : ℂ)*g‖ ≤
      (E*A*L*r^5 + 2*E/r₀*r^3 + E^2/12*r^4)*B := by
  have hw := weight_bounds x
  have h4 : x^4 ≤ E^2*r^4 := by
    calc
      _ = (x^2)^2 := by ring
      _ ≤ (E*r^2)^2 := pow_le_pow_left₀ (sq_nonneg x) hdot 2
      _ = _ := by ring
  calc
    _ = ‖(weight x : ℂ)*(f-g) + ((weight x : ℂ)-((x^2 : ℝ) : ℂ))*g‖ :=
      congrArg norm (by ring)
    _ ≤ ‖(weight x : ℂ)*(f-g)‖ + ‖((weight x : ℂ)-((x^2 : ℝ) : ℂ))*g‖ :=
      norm_add_le _ _
    _ = weight x * ‖f-g‖ + |weight x-x^2| * ‖g‖ := by
      rw [← Complex.ofReal_sub, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
        Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hw.1]
    _ ≤ (E*r^2)*((A*L*r^3+2*(r/r₀))*B) + (E^2*r^4/12)*B := by
      apply add_le_add
      · exact mul_le_mul (hw.2.trans hdot) hfg (norm_nonneg _) ((sq_nonneg _).trans hdot)
      · exact mul_le_mul ((weight_quartic_error x).trans (div_le_div_of_nonneg_right h4 (by norm_num)))
          hg (norm_nonneg _) (by positivity)
    _ = _ := by ring

#print axioms weighted_saddle_envelope
#print axioms weight_quartic_error
#print axioms saddle_local_error
#print axioms saddle_tail_error
#print axioms saddle_global_error
end AIMath.Markov.I1
