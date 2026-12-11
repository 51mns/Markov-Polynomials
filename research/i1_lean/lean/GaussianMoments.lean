import SaddleComparison
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

open MeasureTheory
namespace AIMath.Markov.I1

/-- Exact normalized radial integral on the complex plane, identified with
the Fourier plane ℝ² with ordinary Lebesgue area. -/
theorem radial_gaussian_normalized (b j : ℝ) (hb : 0 < b) (hj : -2 < j) :
    ((∫ z : ℂ, ‖z‖ ^ j * Real.exp (-b * ‖z‖ ^ (2 : ℝ))) / (2 * Real.pi)^2)
     = (Real.Gamma ((j+2)/2) / (4 * Real.pi)) * b ^ (-(j+2)/2) := by
  rw [Complex.integral_rpow_mul_exp_neg_mul_rpow (by norm_num : (1:ℝ) ≤ 2) hj hb]
  field_simp [Real.pi_ne_zero]
  ring

/-- Constants for the three moments from the local cubic remainder,
the tail, and replacement of the cosine by its quadratic term. -/
theorem gamma_moment_constant (j : ℝ) (hj : j = 3 ∨ j = 4 ∨ j = 5) :
    Real.Gamma ((j+2)/2) ≤ 4*Real.pi := by
  have hs := Real.sq_sqrt Real.pi_pos.le
  have hroot : Real.sqrt Real.pi ≤ Real.pi := by
    by_contra! h
    have hh : Real.pi^2 < (Real.sqrt Real.pi)^2 := pow_lt_pow_left₀ h Real.pi_pos.le (by norm_num)
    rw [hs] at hh
    nlinarith [Real.two_le_pi, mul_nonneg Real.pi_pos.le (show 0 ≤ Real.pi - 1 by linarith [Real.two_le_pi])]
  have h32 : Real.Gamma (3/2) = (1/2) * Real.sqrt Real.pi := by
    rw [show (3/2:ℝ) = 1/2 + 1 by norm_num, Real.Gamma_add_one (by norm_num),
      Real.Gamma_one_half_eq]
  have h52 : Real.Gamma (5/2) = (3/4)*Real.sqrt Real.pi := by
    rw [show (5/2:ℝ) = 3/2 + 1 by norm_num, Real.Gamma_add_one (by norm_num), h32]
    ring
  have h72 : Real.Gamma (7/2) = (15/8)*Real.sqrt Real.pi := by
    rw [show (7/2:ℝ) = 5/2 + 1 by norm_num, Real.Gamma_add_one (by norm_num), h52]
    ring
  rcases hj with rfl | rfl | rfl
  · rw [show ((3+2)/2:ℝ) = 5/2 by norm_num, h52]
    linarith [Real.two_le_pi]
  · rw [show ((4+2)/2:ℝ) = 3 by norm_num, show (3:ℝ) = 2 + 1 by norm_num,
      Real.Gamma_add_one (by norm_num), show (2:ℝ) = 1 + 1 by norm_num,
      Real.Gamma_add_one (by norm_num), Real.Gamma_one]
    linarith [Real.two_le_pi]
  · rw [show ((5+2)/2:ℝ) = 7/2 by norm_num, h72]
    linarith [Real.two_le_pi]

/-- Scaled Gaussian error moments with the unit bound from the manuscript. -/
theorem radial_gaussian_moment_bound (b j : ℝ) (hb : 0 < b)
    (hj : j=3 ∨ j=4 ∨ j=5) :
    ((∫ z : ℂ, ‖z‖ ^ j * Real.exp (-b * ‖z‖ ^ (2 : ℝ))) / (2 * Real.pi)^2)
      ≤ b ^ (-(j+2)/2) := by
  have hJ : -2 < j := by rcases hj with rfl | rfl | rfl <;> norm_num
  rw [radial_gaussian_normalized b j hb hJ]
  have hC : Real.Gamma ((j+2)/2) / (4*Real.pi) ≤ 1 :=
    (div_le_one (by positivity)).2 (gamma_moment_constant j hj)
  simpa only [one_mul] using
    mul_le_mul_of_nonneg_right hC (Real.rpow_nonneg hb.le _)

#print axioms radial_gaussian_normalized
#print axioms gamma_moment_constant
#print axioms radial_gaussian_moment_bound
end AIMath.Markov.I1
