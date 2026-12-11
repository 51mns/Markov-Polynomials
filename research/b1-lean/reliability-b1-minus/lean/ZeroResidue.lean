import NormalizedConvolution

namespace AIMath.Markov

open PowerSeries

/-- The fully occupied branch has the numerator `(1+X)^(2*D)`. Its value
    at degree zero is the endpoint coefficient used in the diagonal minor. -/
noncomputable def zeroResidueSeries (D : ℕ) : PowerSeries ℝ :=
  (1 + X)^(2*D) * (invOneSubPow ℝ (2*D)).val

private theorem factored_ones (k : ℕ) :
    factoredSeries 1 (List.replicate k (1 : ℝ)) = (1 + X)^k := by
  induction k with
  | zero => simp [factoredSeries]
  | succ k ih =>
    simp [List.replicate_succ, factoredSeries, linearFactor, ih, pow_succ']

theorem zero_residue_constant (D : ℕ) (hD : 0 < D) :
    coeff 0 (zeroResidueSeries D) = 1 := by
  have hd : 2*D = (2*D-1)+1 := by omega
  unfold zeroResidueSeries
  rw [hd, invOneSubPow_val_succ_eq_mk_add_choose]
  simp

theorem zero_residue_series_strictLC (D : ℕ) (hD : 0 < D) (n : ℕ) :
    coeff n (zeroResidueSeries D) * coeff (n+2) (zeroResidueSeries D) <
      (coeff (n+1) (zeroResidueSeries D))^2 := by
  have hd : 2*D = (2*D-1)+1 := by omega
  have hf : zeroResidueSeries D =
      factoredSeries 1 (List.replicate (2*D) (1 : ℝ)) *
        (invOneSubPow ℝ ((2*D-1)+1)).val := by
    rw [factored_ones, zeroResidueSeries, ← hd]
  rw [hf]
  apply factored_negative_binomial_strictLC (2*D-1) (by omega) 1 one_pos
  intro c hc
  have hc' : c = 1 := List.eq_of_mem_replicate hc
  rw [hc']
  exact zero_le_one

#print axioms zero_residue_constant
#print axioms zero_residue_series_strictLC

end AIMath.Markov
