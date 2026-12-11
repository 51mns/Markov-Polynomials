import Mathlib.Tactic

namespace MarkovQuantitative

set_option exponentiation.threshold 400

theorem tube_contraction_budget (q : ℝ) (hq : 0 < q) :
    1 - 2/(5*q) + 32/(256*q) ≤ 1 - 1/(4*q) := by
  have h : 0 ≤ 1/(40*q) := by positivity
  have he : (1 - 1/(4*q)) - (1 - 2/(5*q) + 32/(256*q)) = 1/(40*q) := by
    field_simp
    ring
  linarith

theorem tube_invariance (q r : ℝ) (hq : 0 < q) (hr : 0 < r) :
    (1-1/(4*q))*r + 8*(r/(64*q)) < r := by
  have h : 0 < r/(8*q) := by positivity
  have he : (1-1/(4*q))*r + 8*(r/(64*q)) = r-r/(8*q) := by
    field_simp
    ring
  linarith

theorem gaussian_cutoff (T t p : ℝ) (ht : 0 ≤ t) (hT : t ≤ T)
    (hp : 0 ≤ p) (hp' : p ≤ 4) :
    (16*p*(2^47*t*T^24)*(2^33*t*T^16)^2)^2*(102400*T^12)^7
      ≤ 2^357*T^202 := by
  have hT₀ : 0 ≤ T := ht.trans hT
  calc
    _ ≤ (16*4*(2^47*T*T^24)*(2^33*T*T^16)^2)^2*(2^17*T^12)^7 := by
      gcongr
      norm_num
    _ = _ := by ring

theorem exponential_cutoff (δ : ℝ) (hd : 0 < δ) (hd₁ : δ ≤ 1) :
    (2 : ℝ)^357*(Real.exp (2/δ))^202 ≤ Real.exp (800/δ) := by
  have h₂ := Real.add_one_le_exp (1 : ℝ)
  norm_num at h₂
  calc
    _ ≤ (Real.exp 1)^357*(Real.exp (2/δ))^202 := by gcongr
    _ = Real.exp (357 + 404/δ) := by
      rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add]
      push_cast
      congr 1
      ring
    _ ≤ _ := Real.exp_le_exp.mpr (by
      apply (le_div_iff₀ hd).2
      have h : (404/δ)*δ = 404 := by field_simp
      nlinarith only [hd₁, h])

#print axioms tube_contraction_budget
#print axioms tube_invariance
#print axioms gaussian_cutoff
#print axioms exponential_cutoff

end MarkovQuantitative
