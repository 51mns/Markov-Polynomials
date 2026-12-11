import Mathlib.Tactic

namespace MarkovSpectralAlgebra

theorem residue_jacobian (t x : ℝ) :
    (1+8*t*x)*(1+(1+t)^2*x)-x*(1+4*t*x)*(1+t)^2 =
      1+8*t*x+4*t*(1+t)^2*x^2 := by ring

theorem uniform_first_margin (a m d : ℝ)
    (ha : 0 ≤ a) (hm : 0 ≤ m) (hd : 0 < d) (h : 12*(a+m) ≤ d) :
    8*d^2 + 29*(4*a+m)^2 < (4*d-6*(a+m))^2 := by
  have h1 : 4*a+m ≤ d/3 := by linarith
  have h2 : 0 ≤ d/3+(4*a+m) := by linarith
  have h3 : (7/2)*d ≤ 4*d-6*(a+m) := by linarith
  have h4 : 0 ≤ 4*d-6*(a+m)+(7/2)*d := by linarith
  nlinarith only [mul_nonneg (sub_nonneg.mpr h1) h2,
    mul_nonneg (sub_nonneg.mpr h3) h4, sq_pos_of_pos hd]

theorem first_resonance_small_cases :
    (32 : ℤ)^2-4*124 = 528 ∧
    (72 : ℤ)^2-8*280 = 2944 ∧
    (72 : ℤ)^2-4*332 = 3856 := by decide

#print axioms residue_jacobian
#print axioms uniform_first_margin
#print axioms first_resonance_small_cases

end MarkovSpectralAlgebra
