import NormalizedConvolution

namespace AIMath.Markov

open PowerSeries

noncomputable section

private theorem binomial_dimension_step (M n : ℕ) :
    (M+1 : ℝ) * negativeBinomial (M+1) n = (n+M+1 : ℝ) * negativeBinomial M n := by
  have e (m : ℕ) : negativeBinomial m n = negativeBinomial n m := by
    unfold negativeBinomial
    rw [Nat.add_comm n m, Nat.choose_symm_add]
  rw [e (M+1), e M]
  rw [add_comm (n : ℝ) M]
  exact negativeBinomial_step n M

private theorem binomial_five_le (n : ℕ) (hn : 1 ≤ n) :
    (n : ℝ)*((n : ℝ)+1)^2 ≤ negativeBinomial 5 n := by
  have hbase : ∀ n : ℕ, 2 ≤ n → (n : ℝ)*((n : ℝ)+1)^2 ≤ negativeBinomial 5 n := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => norm_num [negativeBinomial, Nat.choose]
    | succ n hn ih =>
      have h2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
      have hpos : 0 < (n : ℝ)+1 := by positivity
      have h := negativeBinomial_step 5 n
      have h' : ((n : ℝ)+1) * negativeBinomial 5 (n+1) =
          ((n : ℝ)+6) * negativeBinomial 5 n := by linear_combination h
      have hp : 0 ≤ ((n : ℝ)-2)*((n : ℝ)+1)^2 :=
        mul_nonneg (by linarith) (sq_nonneg _)
      rw [Nat.cast_succ]
      apply (mul_le_mul_iff_right₀ hpos).mp
      rw [h']
      calc
        _ ≤ ((n : ℝ)+6) * ((n : ℝ)*((n : ℝ)+1)^2) := by nlinarith only [hp]
        _ ≤ _ := mul_le_mul_of_nonneg_left ih (by positivity)
  rcases eq_or_lt_of_le hn with rfl | hn
  · norm_num [negativeBinomial, Nat.choose]
  · exact hbase n hn

/-- A single binomial lower bound usable for every interior occupation,
    including the asymmetric zero-residue cutoff in the minus phase. -/
theorem cutoff_binomial_lower {M n : ℕ} (hM : 5 ≤ M) (hn : 1 ≤ n) :
    ((M : ℝ)+1) * ((n : ℝ)*((n : ℝ)+1)^2) / 6 ≤ negativeBinomial M n := by
  induction M, hM using Nat.le_induction with
  | base =>
    norm_num only [Nat.cast_ofNat, show (5 : ℝ)+1 = 6 by norm_num, mul_comm (6 : ℝ), mul_div_cancel_right₀ _ (by norm_num : (6 : ℝ) ≠ 0)]
    exact binomial_five_le n hn
  | succ M hM ih =>
    have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hpos : 0 < (M : ℝ)+1 := by positivity
    have h := binomial_dimension_step M n
    have hp : 0 ≤ ((n : ℝ)-1)*(((M : ℝ)+1) * ((n : ℝ)*((n : ℝ)+1)^2) / 6) :=
      mul_nonneg (by linarith) (by positivity)
    rw [Nat.cast_succ]
    apply (mul_le_mul_iff_right₀ hpos).mp
    rw [h]
    calc
      _ ≤ ((n : ℝ)+M+1) * (((M : ℝ)+1)*((n : ℝ)*((n : ℝ)+1)^2)/6) := by nlinarith only [hp]
      _ ≤ _ := mul_le_mul_of_nonneg_left ih (by positivity)

/-- Allowing a signed change at the upper neighbor uses only the kernel
    curvature and the leading numerator coefficient. -/
theorem cutoff_minor_of_leading_term {M k : ℕ} (hM : 0 < M)
    (f : PowerSeries ℝ) (hf : PositiveLC (normalizeSeries M f))
    {g δ : ℝ}
    (hlead : g * negativeBinomial M (k+2) ≤ coeff (k+2) f)
    (hδ : δ < g*M * (negativeBinomial M (k+1) / (((k : ℝ)+1)*((k : ℝ)+2)))) :
    coeff k f * (coeff (k+2) f + δ) < (coeff (k+1) f)^2 := by
  have hbase : 0 < coeff k f := by
    have hp := hf.1 k
    unfold normalizeSeries at hp
    exact (div_pos_iff_of_pos_right (negativeBinomial_pos M k)).mp hp
  have hm := normalized_series_cutoff_margin M hM f hf k
  have hrec := negativeBinomial_step M (k+1)
  push_cast at hrec
  have he :
      (M : ℝ) / (((k : ℝ)+1)*((k : ℝ)+1+M+1)) * (g*negativeBinomial M (k+2)) =
      g*M * (negativeBinomial M (k+1) / (((k : ℝ)+1)*((k : ℝ)+2))) := by
    have hd : ((k : ℝ)+1+M+1) ≠ 0 := by positivity
    have hk₁ : ((k : ℝ)+1) ≠ 0 := by positivity
    have hk₂ : ((k : ℝ)+2) ≠ 0 := by positivity
    have e : negativeBinomial M (k+2) / ((k : ℝ)+1+M+1) =
        negativeBinomial M (k+1) / ((k : ℝ)+2) := by
      apply (div_eq_div_iff hd hk₂).mpr
      linear_combination hrec
    calc
      _ = g*M * ((negativeBinomial M (k+2) / ((k : ℝ)+1+M+1)) / ((k : ℝ)+1)) := by
        field_simp
      _ = _ := by rw [e]; field_simp
  have hle := mul_le_mul_of_nonneg_left hlead
    (show 0 ≤ (M : ℝ) / (((k : ℝ)+1)*((k : ℝ)+1+M+1)) by positivity)
  rw [he] at hle
  rw [mul_comm]
  apply (lt_div_iff₀ hbase).mp
  linarith only [hm, hle, hδ]

private theorem cutoff_bound_from_five {M n : ℕ} (hM : 5 ≤ M) (hn : 1 ≤ n) :
    ((M : ℝ)+1)*((n : ℝ)+1)/6 ≤
      negativeBinomial M n / ((n : ℝ)*((n : ℝ)+1)) := by
  have hpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  apply (le_div_iff₀ (by positivity)).2
  calc
    _ = ((M : ℝ)+1)*((n : ℝ)*((n : ℝ)+1)^2)/6 := by ring
    _ ≤ _ := cutoff_binomial_lower hM hn

/-- Positive corrections with interior occupation in the plus phase fit
    strictly inside the leading-term curvature. -/
theorem plus_cutoff_interior_margin {d j n : ℕ} (hj : 1 ≤ j) (hjd : j+2 ≤ d)
    (hn : 1 ≤ n) (hδ : 0 < 4*(j : ℝ)*((2*(j : ℝ)-d)*((n : ℝ)+1)-2)) :
    4*(j : ℝ)*((2*(j : ℝ)-d)*((n : ℝ)+1)-2) <
      4*((j : ℝ)+1)*(2*(j : ℝ)+1) *
        (negativeBinomial (2*j+1) n / ((n : ℝ)*((n : ℝ)+1))) := by
  have hj' : (1 : ℝ) ≤ j := by exact_mod_cast hj
  have hd' : (j : ℝ)+2 ≤ d := by exact_mod_cast hjd
  have hn' : (0 : ℝ) ≤ n := by positivity
  have ht : 2 ≤ j := by
    by_contra! he
    have e : j = 1 := by omega
    subst j
    simp only [Nat.cast_one] at *
    have h := mul_nonpos_of_nonpos_of_nonneg (show 2-(d : ℝ) ≤ 0 by linarith)
      (show 0 ≤ (n : ℝ)+1 by positivity)
    nlinarith only [h, hδ]
  have hbound := cutoff_bound_from_five (M := 2*j+1) (by omega) hn
  push_cast at hbound
  have hlow : (n : ℝ)+1 ≤ negativeBinomial (2*j+1) n / ((n : ℝ)*((n : ℝ)+1)) := by
    have he : (2 : ℝ) ≤ j := by exact_mod_cast ht
    have hp := mul_nonneg (show 0 ≤ (j : ℝ)-2 by linarith) (show 0 ≤ (n : ℝ)+1 by positivity)
    nlinarith only [hbound, hp]
  refine lt_of_lt_of_le ?_ (mul_le_mul_of_nonneg_left hlow (by positivity))
  have hj0 : 0 < (j : ℝ) := by positivity
  have hg := mul_nonneg (sub_nonneg.mpr hd') (show 0 ≤ (j : ℝ)*((n : ℝ)+1) by positivity)
  have hv := mul_nonneg (show 0 ≤ (n : ℝ)+1 by positivity)
    (show 0 ≤ (j : ℝ)^2+5*j+1 by positivity)
  nlinarith only [hg, hv, hj0]

/-- Positive corrections away from residue zero in the minus phase also
    fit inside the leading-term curvature. -/
theorem minus_cutoff_interior_margin {d j n : ℕ} (hj : 2 ≤ j) (hjd : j < d)
    (hn : 1 ≤ n) (hδ : 0 < 4*(j : ℝ)*((d-2*(j : ℝ))*((n : ℝ)+1)-2)) :
    4*(j : ℝ)*((d-2*(j : ℝ))*((n : ℝ)+1)-2) <
      4*((j : ℝ)-1)*(2*(d : ℝ)+1-2*j) *
        (negativeBinomial (2*d+1-2*j) n / ((n : ℝ)*((n : ℝ)+1))) := by
  have hj' : (2 : ℝ) ≤ j := by exact_mod_cast hj
  have ht : 2*j < d := by
    by_contra! he
    have he' : (d : ℝ) ≤ 2*(j : ℝ) := by exact_mod_cast he
    have hz := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr he') (show 0 ≤ (n : ℝ)+1 by positivity)
    have hs : (d-2*(j : ℝ))*((n : ℝ)+1)-2 < 0 := by linarith
    exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos (by positivity) hs.le)) hδ
  have hM : 5 ≤ 2*d+1-2*j := by omega
  have hm : ((2*d+1-2*j : ℕ) : ℝ) = 2*(d : ℝ)+1-2*j := by
    rw [Nat.cast_sub (by omega)]
    push_cast
    ring
  have hbound := cutoff_bound_from_five hM hn
  rw [hm] at hbound
  have hM' : (5 : ℝ) ≤ 2*(d : ℝ)+1-2*j := hm ▸ (by exact_mod_cast hM)
  have hlow : (n : ℝ)+1 ≤ negativeBinomial (2*d+1-2*j) n / ((n : ℝ)*((n : ℝ)+1)) := by
    have h := mul_nonneg (show 0 ≤ 2*(d : ℝ)+1-2*j-5 by linarith)
      (show 0 ≤ (n : ℝ)+1 by positivity)
    nlinarith only [h, hbound]
  have hp : 0 ≤ 4*((j : ℝ)-1)*(2*(d : ℝ)+1-2*j) :=
    mul_nonneg (mul_nonneg (by norm_num) (by linarith)) (by linarith)
  refine lt_of_lt_of_le ?_ (mul_le_mul_of_nonneg_left hlow hp)
  have h₁ : 0 ≤ (d : ℝ)*((j : ℝ)-2)*((n : ℝ)+1) :=
    mul_nonneg (mul_nonneg (by positivity) (by linarith)) (by positivity)
  have h₂ : 0 ≤ (3*(j : ℝ)-1)*((n : ℝ)+1) := mul_nonneg (by linarith) (by positivity)
  nlinarith only [h₁, h₂, hj']

/-- At residue zero in the minus phase the higher binomial exponent
    compensates for the leading numerator coefficient being only one. -/
theorem minus_cutoff_zero_margin {d n : ℕ} (hd : 3 ≤ d) (hn : 1 ≤ n) :
    4*(((d : ℝ)-2)*((n : ℝ)+1)-2) <
      (2*(d : ℝ)-1)*(negativeBinomial (2*d-1) n / ((n : ℝ)*((n : ℝ)+1))) := by
  have hm : ((2*d-1 : ℕ) : ℝ) = 2*(d : ℝ)-1 := by
    rw [Nat.cast_sub (by omega)]
    push_cast
    ring
  have hbound := cutoff_bound_from_five (M := 2*d-1) (by omega) hn
  rw [hm] at hbound
  have hd' : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hp := mul_le_mul_of_nonneg_left hbound (show 0 ≤ 2*(d : ℝ)-1 by linarith)
  have hz := mul_nonneg (sq_nonneg (4*(d : ℝ)-13)) (show 0 ≤ (n : ℝ)+1 by positivity)
  have hn' : 0 ≤ (n : ℝ)+1 := by positivity
  nlinarith only [hp, hz, hn']

private def zeroCutoffKernel (M n : ℕ) : ℝ :=
  negativeBinomial M n / ((n : ℝ)^2*((n : ℝ)+1))

private theorem zeroCutoffKernel_step_five (n : ℕ) (hn : 3 ≤ n) :
    zeroCutoffKernel 5 n ≤ zeroCutoffKernel 5 (n+1) := by
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hp : 0 < (n : ℝ)+1 := by positivity
  have hb := (negativeBinomial_pos 5 n).le
  have hf : ((n : ℝ)+1)^2*((n : ℝ)+2) ≤ ((n : ℝ)+6)*(n : ℝ)^2 := by
    have hsq := sq_nonneg ((n : ℝ)-3)
    nlinarith only [hn', hsq]
  have hrec := negativeBinomial_step 5 n
  have he : negativeBinomial 5 (n+1) = ((n : ℝ)+6)*negativeBinomial 5 n / ((n : ℝ)+1) := by
    apply (eq_div_iff hp.ne').mpr
    linear_combination hrec
  unfold zeroCutoffKernel
  push_cast
  rw [he]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  calc
    _ = negativeBinomial 5 n * (((n : ℝ)+1)^2*((n : ℝ)+2)) := by ring
    _ ≤ negativeBinomial 5 n * (((n : ℝ)+6)*(n : ℝ)^2) := mul_le_mul_of_nonneg_left hf hb
    _ = _ := by field_simp

/-- The first two terms of the curvature lower bound, divided by the center index. -/
def zeroCutoffTwoTerms (M n : ℕ) : ℝ :=
  M * (zeroCutoffKernel M n + ((M : ℝ)+1) * zeroCutoffKernel M n * (((n : ℝ)+1)/((n : ℝ)+M+1)))

private theorem zeroCutoffTwoTerms_step (M n : ℕ) (hn : 0 < n)
    (h : zeroCutoffKernel M n ≤ zeroCutoffKernel M (n+1)) :
    zeroCutoffTwoTerms M n ≤ zeroCutoffTwoTerms M (n+1) := by
  have h' : (0 : ℝ) < n := by exact_mod_cast hn
  have hs : ((n : ℝ)+1)/((n : ℝ)+M+1) ≤
      ((n : ℝ)+1+1)/((n : ℝ)+1+M+1) := by
    simpa [add_right_comm (n : ℝ)] using
      cutoff_shift_ratio_step ((n : ℝ)+1) M (by positivity) (by positivity)
  have hb : 0 ≤ zeroCutoffKernel M n :=
    div_nonneg (negativeBinomial_pos M n).le (by positivity)
  unfold zeroCutoffTwoTerms
  push_cast
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply add_le_add h
  have hb' : 0 ≤ zeroCutoffKernel M (n+1) := hb.trans h
  exact mul_le_mul (mul_le_mul_of_nonneg_left h (by positivity)) hs (by positivity)
    (mul_nonneg (by positivity) hb')

private theorem negativeBinomial_two (M : ℕ) :
    negativeBinomial M 2 = ((M : ℝ)+2)*((M : ℝ)+1)/2 := by
  unfold negativeBinomial
  rw [show (2+M).choose M = (M+2).choose 2 from by
    rw [Nat.add_comm 2 M]; exact Nat.choose_symm_add, Nat.cast_choose_two]
  push_cast
  ring

/-- In the plus phase with zero residue, the first two numerator terms
    suffice at every (D\ge4, n\ge2). -/
theorem plus_cutoff_zero_large_margin {d n : ℕ} (hd : 4 ≤ d) (hn : 2 ≤ n) :
    4*((d : ℝ)-1)*((d : ℝ)-2) < zeroCutoffTwoTerms (2*d-1) n := by
  have hM : 7 ≤ 2*d-1 := by omega
  have hmd : ((2*d-1 : ℕ) : ℝ) = 2*(d : ℝ)-1 := by rw [Nat.cast_sub (by omega)]; push_cast; ring
  induction n, hn using Nat.le_induction with
  | base =>
    unfold zeroCutoffTwoTerms zeroCutoffKernel
    rw [negativeBinomial_two, hmd]
    norm_num
    let r := 2*(d : ℝ)
    have hr : 8 ≤ r := by
      have hd' : (4 : ℝ) ≤ d := by exact_mod_cast hd
      dsimp [r]
      linarith
    have hp : 0 < r+2 := by linarith
    have hratio : (3 : ℝ) ≤ 1+3*r/(r+2) := by
      have h := (le_div_iff₀ hp).2 (show (2 : ℝ)*(r+2) ≤ 3*r by linarith)
      linarith
    have hbase : (r-2)*(r-4) < (r-1)*(r*(r+1)/24)*3 := by
      have hx := mul_nonneg (show 0 ≤ r-8 by linarith) (sq_nonneg r)
      nlinarith only [hx, hr]
    have hmain := hbase.trans_le (mul_le_mul_of_nonneg_left hratio
      (show 0 ≤ (r-1)*(r*(r+1)/24) by apply mul_nonneg <;> first | linarith | positivity))
    convert hmain using 1
    · unfold r
      ring
    · unfold r
      ring
  | succ n hn ih =>
    refine ih.trans_le (zeroCutoffTwoTerms_step _ _ (by omega) ?_)
    simpa only [zeroCutoffKernel, Nat.cast_succ, add_assoc, Nat.reduceAdd, show (1 : ℝ)+1 = 2 by norm_num] using
      cutoff_negative_binomial_kernel_step _ _ hn hM

/-- The same two-term comparison begins at (n=3) when (D=3). -/
theorem plus_cutoff_zero_three_margin {n : ℕ} (hn : 3 ≤ n) :
    8 < zeroCutoffTwoTerms 5 n := by
  induction n, hn using Nat.le_induction with
  | base => norm_num [zeroCutoffTwoTerms, zeroCutoffKernel, negativeBinomial, Nat.choose]
  | succ n hn ih =>
    exact ih.trans_le (zeroCutoffTwoTerms_step _ _ (by omega) (zeroCutoffKernel_step_five n hn))

#print axioms plus_cutoff_zero_large_margin
#print axioms plus_cutoff_zero_three_margin

#print axioms cutoff_binomial_lower
#print axioms cutoff_minor_of_leading_term
#print axioms plus_cutoff_interior_margin
#print axioms minus_cutoff_interior_margin
#print axioms minus_cutoff_zero_margin

end

end AIMath.Markov
