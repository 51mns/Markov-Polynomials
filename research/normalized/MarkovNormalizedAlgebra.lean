import Mathlib.Tactic

namespace MarkovNormalizedAlgebra

theorem symmetric_kernel (x y m : ℝ) :
    x*(y+m+1)*(y+m)*(x+1) + y*(x+m+1)*(x+m)*(y+1)
      - 2*(x+m)*(y+m)*(x+1)*(y+1) =
    m*((x+y+1)*((m-1)*(x+y)-2*m)-2*(2*m-1)*(x*y)) := by
  ring

theorem kernel_derivative_margin (m n : ℝ) (hm : 2 ≤ m) (hn : 1 ≤ n) :
    0 < (4*m-6)*((n+m)*(n+1))-2*(m-1)^2 := by
  have h1 : 2*(m+1) ≤ (n+m)*(n+1) := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hn) (show 0 ≤ n+m+2 by linarith)]
  have h2 : 0 ≤ 4*m-6 := by linarith
  have h3 : 0 < 6*m^2 - 14 := by
    nlinarith only [sq_nonneg (m-2), hm]
  nlinarith only [mul_nonneg (sub_nonneg.mpr h1) h2, h3]

theorem tilted_constants (x m : ℝ) (hm : 2 ≤ m) (hx : 32*m-1 ≤ x) :
    (15/16 : ℝ)*x ≤ x-2*m+1 ∧
    x+2*m-1 ≤ (16/15 : ℝ)*x ∧ 16*(2*m-1) < x := by
  constructor
  · linarith
  constructor <;> linarith

theorem tilt_numerical_margins :
    4*(15/14 : ℚ)^2*(841/840)^2/840 < 1 ∧
    (60/29 : ℚ)^2/2+1/2 < 3 ∧
    6*(16/15 : ℚ)^4 < 8 ∧
    (1/2 : ℚ) < 2*(2/7)*(15/16)^2 := by norm_num

theorem binomial_margin_base (q : ℝ) (hq : 50 ≤ q) :
    1440*q*(q+6) < (q+2)*(q+3)*(q+4)*(q+5) := by
  have h : 0 ≤ q-50 := sub_nonneg.mpr hq
  calc
    1440*q*(q+6) < 1440*q*(q+6) + 4153320 +
        459614*(q-50) + 15731*(q-50)^2 + 214*(q-50)^3 + (q-50)^4 := by
      have hpos : 0 < 4153320 + 459614*(q-50) +
          15731*(q-50)^2 + 214*(q-50)^3 + (q-50)^4 := by positivity
      linarith only [hpos]
    _ = (q+2)*(q+3)*(q+4)*(q+5) := by ring

#print axioms symmetric_kernel
#print axioms kernel_derivative_margin
#print axioms tilted_constants
#print axioms tilt_numerical_margins
#print axioms binomial_margin_base

end MarkovNormalizedAlgebra
