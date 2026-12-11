import MarkovMiddleBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real

namespace AIMath.Markov.I1

/-- Exponential tilting about the common center preserves the minor's sign. -/
theorem tilted_minor_of_center_gap (a b c t Z : ℝ) (ha : 0 ≤ a) (hc : 0 ≤ c)
    (hZ : 0 < Z)
    (h : a * Real.exp (-t) / Z + c * Real.exp t / Z < 2 * (b / Z)) :
    a*c < b^2 := by
  have hminor := MarkovMiddleBounds.strict_minor (b / Z)
    (a * Real.exp (-t) / Z) (c * Real.exp t / Z)
    (by positivity) (by positivity) h
  have he : Real.exp (-t) * Real.exp t = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have hleft : a * Real.exp (-t) / Z * (c * Real.exp t / Z) = (a*c) / Z^2 := by
    field_simp
    calc
      _ = a*c*(Real.exp (-t) * Real.exp t) := by ring
      _ = _ := by rw [he, mul_one]
  rw [hleft, div_pow] at hminor
  exact (div_lt_div_iff_of_pos_right (by positivity)).mp hminor

/-- A leading lower bound of order L⁻² dominates a uniform error of order
L⁻⁵ᐟ² beyond the indicated threshold.  This does not assert the Fourier
estimate itself, which must be proved for the Markov transfer words. -/
theorem positive_gap_of_weighted_error (L lead err gap : ℝ)
    (hL : 0 < L) (hLead : 0 < lead) (hErr : 0 ≤ err)
    (hThreshold : (err/lead)^2 < L)
    (happrox : lead / L^2 - err / (L^2 * Real.sqrt L) ≤ gap) :
    0 < gap := by
  have hroot : 0 < Real.sqrt L := Real.sqrt_pos.2 hL
  have hroot2 : (Real.sqrt L)^2 = L := Real.sq_sqrt hL.le
  have hq : 0 ≤ err/lead := div_nonneg hErr hLead.le
  have hsq : (err/lead)^2 < (Real.sqrt L)^2 := by rwa [hroot2]
  have ht : err/lead < Real.sqrt L := by
    by_contra! hf
    exact (not_le_of_gt hsq) (by gcongr)
  have he : err / Real.sqrt L < lead := by
    rw [div_lt_iff₀ hroot]
    have := (div_lt_iff₀ hLead).mp ht
    simpa [mul_comm] using this
  refine lt_of_lt_of_le ?_ happrox
  have hs : 0 < (lead - err / Real.sqrt L) / L^2 :=
    div_pos (sub_pos.2 he) (by positivity)
  rw [sub_div, div_div, mul_comm (Real.sqrt L)] at hs
  exact hs

/-- The final strict-minor implication for I1 given the *weighted* Fourier
estimate at one common saddle, with explicit hypotheses and no E1 limit. -/
theorem strict_minor_of_weighted_error (L lead err a b c t Z : ℝ)
    (hL : 0 < L) (hLead : 0 < lead) (hErr : 0 ≤ err)
    (hThreshold : (err/lead)^2 < L)
    (ha : 0 ≤ a) (hc : 0 ≤ c) (hZ : 0 < Z)
    (happrox : lead / L^2 - err / (L^2 * Real.sqrt L) ≤
        2*(b/Z) - (a * Real.exp (-t) / Z + c * Real.exp t / Z)) :
    a*c < b^2 := by
  apply tilted_minor_of_center_gap a b c t Z ha hc hZ
  have hp := positive_gap_of_weighted_error L lead err _ hL hLead hErr hThreshold happrox
  linarith

#print axioms tilted_minor_of_center_gap
#print axioms positive_gap_of_weighted_error
#print axioms strict_minor_of_weighted_error
end AIMath.Markov.I1
