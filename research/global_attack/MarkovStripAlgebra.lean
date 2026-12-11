import Mathlib.Tactic

namespace MarkovStripAlgebra

theorem kernel_gap (x m : ℝ) :
    (x + m) * (x + 1) - x * (x + m + 1) = m := by ring

theorem backward_width (n r m : ℝ) :
    n * (n - r + m) - (n - r) * (n + m) = m * r := by ring

theorem forward_width (n r m : ℝ) :
    (n-r+m+1)*(n+1) - (n+m+1)*(n-r+1) = m*r := by ring

theorem curvature_from_covariance (meanA meanB meanAB gap err : ℝ)
    (hgap : gap ≤ 1 - meanAB) (hc : -(meanAB - meanA * meanB) ≤ err)
    (hstrict : err < gap) : meanA * meanB < 1 := by linarith

theorem cutoff (m r n : ℝ) (hm : 0 < m)
    (h : m * r^2 < 4 * (n-r+m) * (n-r+1)) :
    m^2 * r^2 < 4 * m * (n-r+m) * (n-r+1) := by
  nlinarith only [mul_lt_mul_of_pos_left h hm]

theorem cubic_derivative_positive (x : ℝ) :
    0 < 24*x^2 + 34*x + 14 := by nlinarith only [sq_nonneg (24*x+17)]

theorem tilt_margin (m n : ℝ) (hm : 0 < m) (hn : 256*m ≤ n) :
    320*m^2*n^2 < (n/2)^4 := by
  have hn0 : 0 < n := by linarith
  have h : 5120*m^2 < n^2 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hn) (show 0 ≤ n+256*m by linarith),
      sq_pos_of_pos hm]
  nlinarith only [mul_lt_mul_of_pos_right h (sq_pos_of_pos hn0)]

theorem exchange_cost (n m : ℝ) (hm : 0 < m) (hn : m ≤ n) :
    1-1/m+1/(2*n) ≤ 1-1/(2*m) := by
  have hn0 : 0 < n := lt_of_lt_of_le hm hn
  have hk := one_div_le_one_div_of_le (by positivity : 0 < 2*m)
      (show 2*m ≤ 2*n by linarith)
  linarith [show 1/m = 1/(2*m)+1/(2*m) by
    field_simp
    norm_num]

#print axioms kernel_gap
#print axioms backward_width
#print axioms forward_width
#print axioms curvature_from_covariance
#print axioms cutoff
#print axioms cubic_derivative_positive
#print axioms tilt_margin
#print axioms exchange_cost

end MarkovStripAlgebra
