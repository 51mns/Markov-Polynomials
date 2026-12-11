import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic

namespace AIMath.Markov

/-- The zero-shift binomial-kernel term in the cutoff has a nondecreasing step. -/
theorem cutoff_kernel_step_ge_one (q M : ℝ) (hq : 2 ≤ q) (hM : 7 ≤ M) :
    1 ≤ (q + M + 1) * q ^ 2 / ((q + 1) ^ 2 * (q + 2)) := by
  have hden : 0 < (q + 1) ^ 2 * (q + 2) := by
    positivity
  apply (le_div_iff₀ hden).2
  have hMterm : 0 ≤ (M - 7) * q ^ 2 := mul_nonneg (sub_nonneg.mpr hM) (sq_nonneg q)
  have hqterm : 0 ≤ (q - 2) * (4 * q + 3) :=
    mul_nonneg (sub_nonneg.mpr hq) (by linarith)
  nlinarith only [hMterm, hqterm]

/-- The factors for the one- and two-step shifts are instances of this inequality. -/
theorem cutoff_shift_ratio_step (x M : ℝ) (hx : 0 < x) (hM : 0 ≤ M) :
    x / (x + M) ≤ (x + 1) / (x + M + 1) := by
  apply (div_le_div_iff₀ (by positivity) (by positivity)).2
  nlinarith only [hM]

noncomputable def negativeBinomial (M q : ℕ) : ℝ := ((q + M).choose M : ℝ)

theorem negativeBinomial_step (M q : ℕ) :
    (q + 1 : ℝ) * negativeBinomial M (q + 1) =
      (q + M + 1 : ℝ) * negativeBinomial M q := by
  have h := Nat.choose_mul_succ_eq (q + M) M
  have hsub : q + M + 1 - M = q + 1 := by omega
  rw [hsub] at h
  have hadd : q + 1 + M = q + M + 1 := by omega
  unfold negativeBinomial
  rw [hadd]
  exact_mod_cast (by simpa only [mul_comm] using h.symm :
    (q + 1) * (q + M + 1).choose M = (q + M + 1) * (q + M).choose M)

/-- Actual binomial coefficients satisfy the zero-shift comparison in the cutoff sum. -/
theorem cutoff_negative_binomial_kernel_step (M q : ℕ) (hq : 2 ≤ q) (hM : 7 ≤ M) :
    negativeBinomial M q / ((q : ℝ) ^ 2 * (q + 1)) ≤
      negativeBinomial M (q + 1) / (((q : ℝ) + 1) ^ 2 * (q + 2)) := by
  have hq' : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hM' : (7 : ℝ) ≤ M := by exact_mod_cast hM
  have hq0 : (0 : ℝ) < q := by linarith
  have hq1 : (0 : ℝ) < q + 1 := by positivity
  have hq2 : (0 : ℝ) < q + 2 := by positivity
  have hb0 : 0 ≤ negativeBinomial M q := by unfold negativeBinomial; positivity
  have hratio := cutoff_kernel_step_ge_one q M hq' hM'
  have hrec : negativeBinomial M (q + 1) =
      ((q : ℝ) + M + 1) * negativeBinomial M q / (q + 1) := by
    apply (eq_div_iff (ne_of_gt hq1)).2
    simpa only [mul_comm] using negativeBinomial_step M q
  have hproduct := mul_le_mul_of_nonneg_left hratio
    (show 0 ≤ negativeBinomial M q / ((q : ℝ) ^ 2 * (q + 1)) by positivity)
  rw [mul_one] at hproduct
  convert hproduct using 1
  rw [hrec]
  field_simp [ne_of_gt hq0, ne_of_gt hq1, ne_of_gt hq2]

/-- One adjacent comparison after multiplying the strip numerator by a linear factor. -/
theorem cutoff_add_linear_factor_minor
    (a b d e r s t c : ℝ) (hb : 0 ≤ b) (hd : 0 ≤ d) (hr : 0 ≤ r) (hc : 0 ≤ c)
    (hbase : d ^ 2 ≥ b * e) (hshift : (s * b) ^ 2 ≥ (r * a) * (t * d))
    (hconcave : r + t ≤ 2 * s) (hcross : a * e ≤ b * d) :
    (d + c * s * b) ^ 2 ≥ (b + c * r * a) * (e + c * t * d) := by
  have h1 := mul_nonneg (sub_nonneg.mpr hconcave) (mul_nonneg hb hd)
  have h2 := mul_nonneg hr (sub_nonneg.mpr hcross)
  have hmix : 0 ≤ 2 * s * b * d - t * b * d - r * a * e := by
    nlinarith only [h1, h2]
  have hmixed := mul_nonneg hc hmix
  have hsecond := mul_nonneg (sq_nonneg c) (sub_nonneg.mpr hshift)
  nlinarith only [hbase, hmixed, hsecond]

#print axioms cutoff_kernel_step_ge_one
#print axioms cutoff_shift_ratio_step
#print axioms negativeBinomial_step
#print axioms cutoff_negative_binomial_kernel_step
#print axioms cutoff_add_linear_factor_minor

end AIMath.Markov
