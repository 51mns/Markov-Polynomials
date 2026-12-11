import Mathlib.Tactic
namespace MarkovCampaignAlgebra
theorem shifted_kernel_margin (n m : ℝ) :
    n^2*((n+m)^2-1) - (n^2-1)*(n+m)^2 = m*(2*n+m) := by ring
theorem coupling_budget (m : ℝ) (hm : 1 ≤ m) :
    3*m*(m-1)/2 + 2*m ≤ 2*m^2 := by
  have h := mul_nonneg (show 0 ≤ m by linarith) (show 0 ≤ m-1 by linarith)
  linarith only [h]
theorem maximal_switch_slack (a l : ℤ) :
    (a+l)*(l+1)^2 - (a+l+1)*l*(l+2) = a-l*(l+1) := by ring
theorem relative_curvature (r g : ℝ) (hr : 0 ≤ r) (h4 : r ≤ 1/4)
    (hg : 16*r < g) : 0 < (1-r)^2-(1+4*r)^2*(1-g) := by
  have h2 : 16*r^2 ≤ 4*r := by
    nlinarith only [mul_nonneg hr (show 0 ≤ 1-4*r by linarith)]
  have hgain : 0 ≤ ((1+4*r)^2-1)*g := by
    apply mul_nonneg
    · nlinarith [sq_nonneg r]
    · linarith
  nlinarith only [hr, hg, h2, hgain, sq_nonneg r]
theorem full_cutoff_contrast (d q x : ℝ) :
    (d-1)*(q*(d-2)-2) - x*(q*(d-2)+d-x-3) =
      (d-1-x)*(q*(d-2)-2-x) := by ring
#print axioms shifted_kernel_margin
#print axioms coupling_budget
#print axioms maximal_switch_slack
#print axioms relative_curvature
#print axioms full_cutoff_contrast
end MarkovCampaignAlgebra
