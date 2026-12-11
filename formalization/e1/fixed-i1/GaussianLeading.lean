import GaussianMoments

namespace AIMath.Markov.I1

open MeasureTheory MeasureTheory.Measure Set
open scoped Interval
noncomputable section

def planarDot (u v : ℝ) (z : ℂ) : ℝ := u*z.re + v*z.im

theorem planarDot_bound (u v : ℝ) (z : ℂ) :
    planarDot u v z ^ 2 ≤ (u^2+v^2)*‖z‖^2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  unfold planarDot
  nlinarith [sq_nonneg (u*z.im - v*z.re)]

theorem angular_dot_square (u v : ℝ) :
    (∫ t in -Real.pi..Real.pi, (u*Real.cos t+v*Real.sin t)^2) =
      Real.pi * (u^2+v^2) := by
  have hcos : IntervalIntegrable (fun t : ℝ => Real.cos t ^ 2) volume (-Real.pi) Real.pi :=
    (Real.continuous_cos.pow 2).intervalIntegrable _ _
  have hsin : IntervalIntegrable (fun t : ℝ => Real.sin t ^ 2) volume (-Real.pi) Real.pi :=
    (Real.continuous_sin.pow 2).intervalIntegrable _ _
  have hsc : IntervalIntegrable (fun t : ℝ => Real.sin t * Real.cos t) volume (-Real.pi) Real.pi :=
    (Real.continuous_sin.mul Real.continuous_cos).intervalIntegrable _ _
  have h : ∀ t : ℝ, (u*Real.cos t+v*Real.sin t)^2 =
      (u^2*(Real.cos t)^2 + v^2*(Real.sin t)^2) + (2*u*v)*(Real.sin t*Real.cos t) := by
    intro t; ring
  simp_rw [h]
  rw [intervalIntegral.integral_add ((hcos.const_mul _).add (hsin.const_mul _)) (hsc.const_mul _),
      intervalIntegral.integral_add (hcos.const_mul _) (hsin.const_mul _)]
  simp only [intervalIntegral.integral_const_mul, integral_cos_sq, integral_sin_sq, integral_sin_mul_cos₁,
    Real.sin_pi, Real.sin_neg, neg_zero, mul_zero, zero_mul]
  ring

theorem radial_cubic_halfline (b : ℝ) (hb : 0 < b) :
    (∫ r : ℝ in Ioi 0, r^3 * Real.exp (-b*r^2)) = 1/(2*b^2) := by
  have g2 : Real.Gamma 2 = 1 := by
    rw [show (2:ℝ) = 1+1 by norm_num, Real.Gamma_add_one (by norm_num), Real.Gamma_one, mul_one]
  simp only [← Real.rpow_natCast]
  rw [integral_rpow_mul_exp_neg_mul_rpow (by norm_num) (by norm_num) hb]
  norm_num [g2, Real.rpow_neg hb.le, Real.rpow_natCast, div_eq_mul_inv]

/-- Exact normalized directional moment of the isotropic Gaussian.
This supplies a lower comparator for a genuinely anisotropic exponent. -/
theorem isotropic_directional_moment (b u v : ℝ) (hb : 0 < b) :
    ((∫ z : ℂ, planarDot u v z ^ 2 * Real.exp (-b*‖z‖^2)) / (2*Real.pi)^2)
      = (u^2+v^2)/(8*Real.pi*b^2) := by
  rw [← Complex.integral_comp_polarCoord_symm, polarCoord_target]
  have hpol : ∀ p ∈ Ioi (0:ℝ) ×ˢ Ioo (-Real.pi) Real.pi,
      p.1 • (planarDot u v (Complex.polarCoord.symm p)^2 *
        Real.exp (-b * ‖Complex.polarCoord.symm p‖^2)) =
      (p.1^3 * Real.exp (-b*p.1^2))*((u*Real.cos p.2+v*Real.sin p.2)^2) := by
    intro p hp
    have hr : 0 ≤ p.1 := (mem_Ioi.mp hp.1).le
    rw [Complex.norm_polarCoord_symm, abs_of_nonneg hr, Complex.polarCoord_symm_apply]
    simp only [planarDot, Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, zero_mul, mul_zero,
      mul_one, sub_zero, add_zero, zero_add, smul_eq_mul]
    ring
  rw [setIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo) hpol]
  rw [volume_eq_prod, setIntegral_prod_mul (fun r : ℝ => r^3*Real.exp (-b*r^2))
    (fun t : ℝ => (u*Real.cos t+v*Real.sin t)^2) _ _, radial_cubic_halfline b hb]
  have hang : (∫ t in Ioo (-Real.pi) Real.pi, (u*Real.cos t+v*Real.sin t)^2)
      = Real.pi * (u^2+v^2) := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
    exact angular_dot_square u v
  rw [hang]
  field_simp [Real.pi_ne_zero]
  ring

/-- The radial Gaussian envelopes used for the three weighted errors
are integrable as functions on the full Fourier plane. -/
theorem radial_nat_gaussian_integrable (b : ℝ) (hb : 0 < b) (n : ℕ) :
    Integrable (fun z : ℂ => ‖z‖^n * Real.exp (-b*‖z‖^2)) := by
  let f (x : ℝ) := Real.exp (-b*x^2)
  let g (x : ℝ) := |x|^n*f x
  have hf : Integrable f := integrable_exp_neg_mul_sq hb
  have hg : Integrable g := by
    have h : Integrable (fun x : ℝ => x^n*Real.exp (-b*x^2)) := by
      simpa [Real.rpow_natCast] using
        (integrable_rpow_mul_exp_neg_mul_sq hb (s := n) (show -1 < (n:ℝ) by linarith [Nat.cast_nonneg (α := ℝ) n]))
    simpa [g, f, Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos (Real.exp_pos _)] using h.norm
  let T (z : ℂ) := (2:ℝ)^n * (g z.re * f z.im + f z.re * g z.im)
  have hT : Integrable T := by
    have hprod : Integrable (fun p : ℝ × ℝ => (2:ℝ)^n *
        (g p.1*f p.2 + f p.1*g p.2)) := by
      rw [volume_eq_prod]
      exact ((hg.mul_prod hf).add (hf.mul_prod hg)).const_mul _
    exact (Complex.volume_preserving_equiv_real_prod.integrable_comp_emb
      Complex.measurableEquivRealProd.measurableEmbedding).mpr hprod
  apply hT.mono'
  · exact ((continuous_norm.pow n).mul (Real.continuous_exp.comp
      (continuous_const.mul (continuous_norm.pow 2)))).aestronglyMeasurable
  · filter_upwards [] with z
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have hr : ‖z‖ ≤ 2 * max |z.re| |z.im| :=
      (Complex.norm_le_abs_re_add_abs_im z).trans (by
        have h₁ := le_max_left (abs z.re) (abs z.im)
        have h₂ := le_max_right (abs z.re) (abs z.im)
        linarith)
    have hpow := pow_le_pow_left₀ (norm_nonneg z) hr n
    rw [mul_pow] at hpow
    have hmax : max |z.re| |z.im| ^ n ≤ |z.re|^n+|z.im|^n := by
      rcases le_total |z.re| |z.im| with h | h
      · rw [max_eq_right h]; exact le_add_of_nonneg_left (by positivity)
      · rw [max_eq_left h]; exact le_add_of_nonneg_right (by positivity)
    have hbnd := hpow.trans (mul_le_mul_of_nonneg_left hmax (by positivity : 0 ≤ (2:ℝ)^n))
    have he : Real.exp (-b*‖z‖^2) = f z.re*f z.im := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp only [f, ← Real.exp_add]
      congr 1; ring
    calc
      _ ≤ ((2:ℝ)^n*(|z.re|^n+|z.im|^n))*Real.exp (-b*‖z‖^2) :=
        mul_le_mul_of_nonneg_right hbnd (Real.exp_pos _).le
      _ = T z := by rw [he]; dsimp [T,g]; ring

theorem anisotropic_directional_integrable (Q : ℂ → ℝ) (hQ : Continuous Q)
    (b u v : ℝ) (hb : 0 < b) (hF' : ∀ z, b*‖z‖^2 ≤ Q z) :
    Integrable (fun z : ℂ => planarDot u v z^2 * Real.exp (-Q z)) := by
  have h := (radial_nat_gaussian_integrable b hb 2).const_mul (u^2+v^2)
  apply h.mono'
  · exact (((continuous_const.mul Complex.continuous_re).add
      (continuous_const.mul Complex.continuous_im)).pow 2 |>.mul (Real.continuous_exp.comp hQ.neg)).aestronglyMeasurable
  · filter_upwards [] with z
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), ← mul_assoc]
    apply mul_le_mul (planarDot_bound u v z) _ (by positivity) (by positivity)
    exact Real.exp_le_exp.mpr (by linarith [hF' z])

/-- The anisotropic leading term dominates the exact isotropic comparator
as soon as α‖z‖² ≤ Q(z) ≤ β‖z‖². These are the covariance bounds, not
assumptions about the value or integrability of the resulting moment. -/
theorem anisotropic_directional_lower (Q : ℂ → ℝ) (hq : Continuous Q)
    (α β u v : ℝ) (hα : 0 < α) (hβ : 0 < β)
    (hl : ∀ z, α*‖z‖^2 ≤ Q z) (hu : ∀ z, Q z ≤ β*‖z‖^2) :
    (u^2+v^2)/(8*Real.pi*β^2) ≤
      (∫ z : ℂ, planarDot u v z^2 * Real.exp (-Q z)) / (2*Real.pi)^2 := by
  have hmg (b : ℝ) (hb : 0 < b) (F : ℂ → ℝ) (hF : Continuous F)
      (hF' : ∀ z, b*‖z‖^2 ≤ F z) := anisotropic_directional_integrable F hF b u v hb hF'
  rw [← isotropic_directional_moment β u v hβ]
  apply div_le_div_of_nonneg_right _ (by positivity)
  simp only [neg_mul] at *
  apply integral_mono (hmg β hβ _ (continuous_const.mul (continuous_norm.pow 2)) (fun _ => le_rfl))
    (hmg α hα _ hq hl)
  intro z
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith [hu z])) (sq_nonneg _)

#print axioms radial_nat_gaussian_integrable
#print axioms anisotropic_directional_integrable
#print axioms anisotropic_directional_lower
#print axioms planarDot_bound
#print axioms angular_dot_square
#print axioms radial_cubic_halfline
#print axioms isotropic_directional_moment
end
end AIMath.Markov.I1
