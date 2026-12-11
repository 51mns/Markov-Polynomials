import Mathlib.Tactic
import Mathlib.Data.Nat.Choose.Basic

namespace MarkovJacobiAlgebra

theorem choose_step (m j : ℕ) (hj : j ≤ m) :
    ((j : ℝ)+1)*(m.choose (j+1) : ℝ) = ((m : ℝ)-j)*(m.choose j : ℝ) := by
  have h := Nat.choose_succ_right_eq m j
  have h' := congrArg (fun n : ℕ => (n : ℝ)) h
  push_cast at h'
  rw [Nat.cast_sub hj] at h'
  simpa [mul_comm] using h'

theorem combine_runs (m v j c d cnext dnext t : ℝ)
    (hc : (j+1)*cnext = (m-1-j)*c)
    (hd : (j+1)*dnext = (v-1-j)*d) :
    (j+1)*(t*c*dnext+(1+t)*c*d+cnext*d) = (m+v*t)*c*d := by
  calc
    (j+1)*(t*c*dnext+(1+t)*c*d+cnext*d) =
        t*c*((j+1)*dnext)+(j+1)*(1+t)*c*d+((j+1)*cnext)*d := by ring
    _ = (m+v*t)*c*d := by rw [hc, hd]; ring

theorem quadratic_discriminant (x : ℝ) (hx : 0 < x) :
    0 < (2+x)^2-4 := by nlinarith only [hx, sq_nonneg x]

theorem convolution_margin_ratio (n m : ℝ) (hn : 0 < n) (hm : 0 < m) :
    ((n+1)*(n+m))/(n*(n+m+1)) =
      1 + m/(n*(n+m+1)) := by
  field_simp [ne_of_gt hn, show n+m+1 ≠ 0 by positivity]
  ring

theorem positive_interface_increment_bounded (j d q : ℝ)
    (hj : 0 < j) (hd : j ≤ d) (hq : 0 < q) :
    4*j*((2*j-d)*q-2) < 4*j^2*q := by
  have hp := mul_nonneg (sub_nonneg.mpr hd) (le_of_lt hq)
  nlinarith only [mul_nonneg (le_of_lt hj) hp, hj]

-- The Q=2 lower bound retains exactly the first three convolution terms.
theorem truncated_cutoff_sum (r : ℝ) :
    r*(r+1)*(r+2)/6 + r*(r*(r+1)/2) + (r*(r-1)/2)*r =
      (7*r^3+3*r^2+2*r)/6 := by
  ring

theorem truncated_cutoff_margin (r : ℝ) (hr : 8 ≤ r) :
    (r-2)*(r-4) < (r-1)*(7*r^3+3*r^2+2*r)/(24*(r+2)) := by
  have hr0 : 0 < r := by linarith
  have hr1 : 0 < r-1 := by linarith
  have hr5 : 0 < r-5 := by linarith
  have hr6 : 0 < r-6 := by linarith
  have hden : 0 < 24*(r+2) := by positivity
  have hp : 0 < 3*(r-5)*r^3+(r-1)*(3*r^2+2*r) := by positivity
  have h1 : r^3/6 < (r-1)*(7*r^3+3*r^2+2*r)/(24*(r+2)) := by
    apply (lt_div_iff₀ hden).2
    nlinarith only [hp]
  have hx : 0 < 36*r-48 := by linarith
  have hp2 : 0 < (r-6)*r^2+(36*r-48) := by positivity
  have h2 : (r-2)*(r-4) < r^3/6 := by
    nlinarith only [hp2]
  exact h2.trans h1

#print axioms truncated_cutoff_sum
#print axioms truncated_cutoff_margin

#print axioms choose_step
#print axioms combine_runs
#print axioms quadratic_discriminant
#print axioms convolution_margin_ratio
#print axioms positive_interface_increment_bounded

end MarkovJacobiAlgebra
