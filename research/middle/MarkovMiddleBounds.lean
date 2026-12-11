import Mathlib.Tactic

namespace MarkovMiddleBounds

/-- The ordinary flip and the mark-flip span both lattice directions uniformly. -/
theorem block_variance_bound (x y h : ℝ) (hh : h = 0 ∨ h = 1) :
    (x^2 + y^2) / 3 ≤ x^2 + (y - h*x)^2 := by
  rcases hh with rfl | rfl
  · nlinarith [sq_nonneg x, sq_nonneg y]
  · nlinarith [sq_nonneg (x - 2*(y-x))]

/-- The same bound works with shortest phase distances on the torus. -/
theorem phase_distance_bound (x y z : ℝ) (hy : 0 ≤ y) (hxyz : y ≤ x+z) :
    (x^2 + y^2) / 3 ≤ x^2 + z^2 := by
  have hxz : 0 ≤ x+z := le_trans hy hxyz
  have hsq : y^2 ≤ (x+z)^2 := by gcongr
  nlinarith [sq_nonneg (x-z), sq_nonneg z]

/-- Strict concavity of probabilities at the common saddle implies the coefficient minor. -/
theorem strict_minor (center left right : ℝ) (hl : 0 ≤ left) (hr : 0 ≤ right)
    (h : left + right < 2*center) :
    left*right < center^2 := by
  have hbase : 0 ≤ (left+right)/2 := by positivity
  have hs : ((left+right)/2)^2 < center^2 := by
    exact sq_lt_sq' (by linarith) (by linarith)
  nlinarith [sq_nonneg (left-right)]

/-- For exponential tilts the two neighbor factors have the square of the central weight. -/
theorem tilt_cancellation (a b c l m r : ℝ) (hl : 0 < l) (hr : 0 < r)
    (h : l*r = m^2) (hminor : (l*a)*(r*c) < (m*b)^2) :
    a*c < b^2 := by
  have hp : 0 < m^2 := by
    rw [← h]
    positivity
  have hf : m^2*(a*c) < m^2*b^2 := by
    calc
      _ = (l*a)*(r*c) := by rw [← h]; ring
      _ < (m*b)^2 := hminor
      _ = _ := by ring
  exact lt_of_mul_lt_mul_left hf hp.le

#print axioms block_variance_bound
#print axioms phase_distance_bound
#print axioms strict_minor
#print axioms tilt_cancellation

end MarkovMiddleBounds
