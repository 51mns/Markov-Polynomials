import Mathlib.Tactic

namespace MarkovShearCounts

theorem minimum_cost (s r : ℝ) :
    8 * (2*s*(s+1) + r*(s+1)) =
      (4*s+r)*(4*s+r+4) + r*(4-r) := by ring

theorem switch_count_bound (s r height : ℝ) (hr : 0 ≤ r) (hr4 : r ≤ 4)
    (hc : 2*s*(s+1) + r*(s+1) ≤ height) :
    (4*s+r)*(4*s+r+4) ≤ 8*height := by
  have ht : 0 ≤ r*(4-r) := mul_nonneg hr (by linarith)
  have hh := minimum_cost s r
  linarith

theorem pell_height_minor (a : ℝ) (ha : 3 ≤ a) :
    (4*a-2)^2 < (4*a-4)*(8*a-10) := by
  have h : 0 ≤ (a-3)^2 := sq_nonneg (a-3)
  nlinarith

#print axioms minimum_cost
#print axioms switch_count_bound
#print axioms pell_height_minor

end MarkovShearCounts
