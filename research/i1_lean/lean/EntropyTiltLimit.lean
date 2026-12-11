import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic

namespace AIMath.Markov
open Filter
open scoped Topology

open scoped BigOperators

variable {ι : Type*}

/-- The unnormalised two-coordinate partition for a finite weighted path set. -/
noncomputable def entropyPartition (paths : Finset ι) (w : ι → ℝ)
    (I K : ι → ℤ) (sx sy : ℝ) : ℝ :=
  ∑ j ∈ paths, w j * Real.exp (sx * I j + sy * K j)

/-- Site weight of the untilted polynomial in the exponent coordinates. -/
noncomputable def entropySiteCoefficient (paths : Finset ι) (w : ι → ℝ)
    (I K : ι → ℤ) (i k : ℤ) : ℝ :=
  ∑ j ∈ paths.filter (fun j => I j = i ∧ K j = k), w j

theorem entropyPartition_pos (paths : Finset ι) (w : ι → ℝ)
    (I K : ι → ℤ) (sx sy : ℝ)
    (hw : ∀ j ∈ paths, 0 ≤ w j) (hpos : ∃ j ∈ paths, 0 < w j) :
    0 < entropyPartition paths w I K sx sy := by
  obtain ⟨j, hj, hwj⟩ := hpos
  exact Finset.sum_pos'
    (fun j hj => mul_nonneg (hw j hj) (Real.exp_pos _).le)
    ⟨j, hj, mul_pos hwj (Real.exp_pos _)⟩

/-- Exact finite two-coordinate tilting, as in (32) of the fixed manuscript. -/
theorem entropy_exact_finite_tilting (paths : Finset ι) (w : ι → ℝ)
    (I K : ι → ℤ) (i k : ℤ) (sx sy : ℝ)
    (hZ : 0 < entropyPartition paths w I K sx sy) :
    entropySiteCoefficient paths w I K i k =
      Real.exp (Real.log (entropyPartition paths w I K sx sy) - sx * i - sy * k) *
        ((∑ j ∈ paths.filter (fun j => I j = i ∧ K j = k),
          w j * Real.exp (sx * I j + sy * K j)) / entropyPartition paths w I K sx sy) := by
  classical
  have hs : (∑ j ∈ paths.filter (fun j => I j = i ∧ K j = k),
      w j * Real.exp (sx * I j + sy * K j)) =
      entropySiteCoefficient paths w I K i k * Real.exp (sx * i + sy * k) := by
    rw [entropySiteCoefficient, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j hj
    obtain ⟨hi, hk⟩ := (Finset.mem_filter.mp hj).2
    rw [hi, hk]
  rw [hs, sub_sub, Real.exp_sub, Real.exp_log hZ]
  field_simp [(Real.exp_pos (sx * i + sy * k)).ne', hZ.ne']

/-- The exact tilted site mass is at most one. -/
theorem entropy_finite_site_le_one (paths : Finset ι) (w : ι → ℝ)
    (I K : ι → ℤ) (i k : ℤ) (sx sy : ℝ)
    (hw : ∀ j ∈ paths, 0 ≤ w j) (hZ : 0 < entropyPartition paths w I K sx sy) :
    (∑ j ∈ paths.filter (fun j => I j = i ∧ K j = k),
          w j * Real.exp (sx * I j + sy * K j)) / entropyPartition paths w I K sx sy ≤ 1 := by
  rw [div_le_iff₀ hZ, one_mul]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
    (fun j hj _ => mul_nonneg (hw j hj) (Real.exp_pos _).le)

/-- The site-probability term in Proposition 6 is negligible after
denominator normalization. A lower bound suffices once the upper bound 1
is known; the eventual lower bound also certifies positivity. -/
theorem entropy_site_log_negligible
    (b p : ℕ → ℝ) (c : ℝ) (hc : 0 < c)
    (hb : Tendsto b atTop atTop)
    (hp : ∀ᶠ n in atTop, c / b n ≤ p n ∧ p n ≤ 1) :
    Tendsto (fun n => Real.log (p n) / b n) atTop (𝓝 0) := by
  have hbpos : ∀ᶠ n in atTop, 0 < b n := hb.eventually_gt_atTop 0
  have hlog : Tendsto (fun n => Real.log (b n) / b n) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hb
  have hconst : Tendsto (fun n => Real.log c / b n) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv, Function.comp_def] using
      (tendsto_inv_atTop_zero.comp hb).const_mul (Real.log c)
  have hbelow : Tendsto (fun n => Real.log (c / b n) / b n) atTop (𝓝 0) := by
    have h := hconst.sub hlog
    rw [sub_zero] at h
    apply h.congr'
    filter_upwards [hbpos] with n hn
    simp [Real.log_div hc.ne' hn.ne', sub_div]
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hbelow tendsto_const_nhds
  · filter_upwards [hp, hbpos] with n hn hbn
    exact div_le_div_of_nonneg_right (Real.log_le_log (div_pos hc hbn) hn.1) hbn.le
  · filter_upwards [hp, hbpos] with n hn hbn
    exact div_nonpos_of_nonpos_of_nonneg (Real.log_nonpos ((div_pos hc hbn).le.trans hn.1) hn.2) hbn.le

/-- Conditional coefficient-limit assembly for (32). The site estimate and
pressure-at-saddle convergence are explicit hypotheses, not asserted for
Markov words here. Site lower bound is scaled by b rather than L. -/
theorem entropy_limit_of_tilt_certificate
    (b coefficient pressure sx sy tx ty probability : ℕ → ℝ)
    (c F x y u v : ℝ) (hc : 0 < c)
    (hb : Tendsto b atTop atTop)
    (hF : Tendsto (fun n => pressure n / b n) atTop (𝓝 F))
    (hsx : Tendsto sx atTop (𝓝 x)) (hsy : Tendsto sy atTop (𝓝 y))
    (htx : Tendsto (fun n => tx n / b n) atTop (𝓝 u))
    (hty : Tendsto (fun n => ty n / b n) atTop (𝓝 v))
    (hp : ∀ᶠ n in atTop, c / b n ≤ probability n ∧ probability n ≤ 1)
    (htilt : ∀ᶠ n in atTop,
      coefficient n = Real.exp (pressure n - sx n * tx n - sy n * ty n) * probability n) :
    (∀ᶠ n in atTop, 0 < coefficient n) ∧
      Tendsto (fun n => Real.log (coefficient n) / b n) atTop (𝓝 (F - x * u - y * v)) := by
  have hbpos : ∀ᶠ n in atTop, 0 < b n := hb.eventually_gt_atTop 0
  have hpp : ∀ᶠ n in atTop, 0 < probability n := by
    filter_upwards [hp, hbpos] with n hn hbn
    exact (div_pos hc hbn).trans_le hn.1
  constructor
  · filter_upwards [htilt, hpp] with n hn hpn
    rw [hn]
    exact mul_pos (Real.exp_pos _) hpn
  · have h := ((hF.sub (hsx.mul htx)).sub (hsy.mul hty)).add
      (entropy_site_log_negligible b probability c hc hb hp)
    rw [add_zero] at h
    apply h.congr'
    filter_upwards [htilt, hpp] with n hn hpn
    simp [hn, Real.log_mul (Real.exp_pos _).ne' hpn.ne', sub_div, add_div, mul_div_assoc]

/-- Proposition 6's last step specialized to actual finite path sums.
Only the saddle convergence, pressure limit and local mass lower bound
remain inputs; the tilt identity and the probability upper bound are proved. -/
theorem entropy_finite_paths_limit
    (paths : ℕ → Finset ι) (weight : ℕ → ι → ℝ)
    (I K : ℕ → ι → ℤ) (b sx sy : ℕ → ℝ) (tx ty : ℕ → ℤ)
    (c F x y u v : ℝ) (hc : 0 < c)
    (hw : ∀ n j, j ∈ paths n → 0 ≤ weight n j)
    (hpos : ∀ n, ∃ j ∈ paths n, 0 < weight n j)
    (hb : Tendsto b atTop atTop)
    (hF : Tendsto (fun n => Real.log
      (entropyPartition (paths n) (weight n) (I n) (K n) (sx n) (sy n)) / b n) atTop (𝓝 F))
    (hsx : Tendsto sx atTop (𝓝 x)) (hsy : Tendsto sy atTop (𝓝 y))
    (htx : Tendsto (fun n => (tx n : ℝ) / b n) atTop (𝓝 u))
    (hty : Tendsto (fun n => (ty n : ℝ) / b n) atTop (𝓝 v))
    (hp : ∀ᶠ n in atTop, c / b n ≤
      (∑ j ∈ (paths n).filter (fun j => I n j = tx n ∧ K n j = ty n),
        weight n j * Real.exp (sx n * I n j + sy n * K n j)) /
          entropyPartition (paths n) (weight n) (I n) (K n) (sx n) (sy n)) :
    (∀ᶠ n in atTop, 0 < entropySiteCoefficient (paths n) (weight n) (I n) (K n) (tx n) (ty n)) ∧
      Tendsto (fun n =>
        Real.log (entropySiteCoefficient (paths n) (weight n) (I n) (K n) (tx n) (ty n)) / b n)
        atTop (𝓝 (F - x * u - y * v)) := by
  have hZ n := entropyPartition_pos (paths n) (weight n) (I n) (K n) (sx n) (sy n)
    (hw n) (hpos n)
  let prob n := (∑ j ∈ (paths n).filter (fun j => I n j = tx n ∧ K n j = ty n),
        weight n j * Real.exp (sx n * I n j + sy n * K n j)) /
          entropyPartition (paths n) (weight n) (I n) (K n) (sx n) (sy n)
  refine entropy_limit_of_tilt_certificate b _ _ sx sy (fun n => tx n) (fun n => ty n) prob
    c F x y u v hc hb hF hsx hsy htx hty ?_ ?_
  · filter_upwards [hp] with n hn
    exact ⟨hn, entropy_finite_site_le_one (paths n) (weight n) (I n) (K n) (tx n) (ty n)
      (sx n) (sy n) (hw n) (hZ n)⟩
  · exact Filter.Eventually.of_forall (fun n => entropy_exact_finite_tilting (paths n)
      (weight n) (I n) (K n) (tx n) (ty n) (sx n) (sy n) (hZ n))

#print axioms entropyPartition_pos
#print axioms entropy_exact_finite_tilting
#print axioms entropy_finite_site_le_one
#print axioms entropy_site_log_negligible
#print axioms entropy_limit_of_tilt_certificate
#print axioms entropy_finite_paths_limit
end AIMath.Markov
