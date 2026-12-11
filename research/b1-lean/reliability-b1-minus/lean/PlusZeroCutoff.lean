import PlusCutoffComparison

namespace AIMath.Markov

open PowerSeries

noncomputable section

private theorem plus_zero_series_factors (d : ℕ) :
    (1+X : PowerSeries ℝ)^(2*d) =
      factoredSeries 1 (List.replicate (2*d) (1 : ℝ)) := by
  generalize 2*d = k
  induction k with
  | zero => simp [factoredSeries]
  | succ k ih => simp [List.replicate_succ, factoredSeries, linearFactor, ← ih, pow_succ']

private theorem zero_normalized_two_terms (M : ℕ) (hM : 0 < M) (k n : ℕ) :
    1+(k : ℝ)*kernelRatio M n ≤ normalizedProduct M 1 (List.replicate k 1) n := by
  have hp : (0 : ℝ) < M := by exact_mod_cast hM
  induction k generalizing n with
  | zero => simp [normalizedProduct]
  | succ k ih =>
    cases n with
    | zero => simpa [List.replicate_succ, normalizedProduct, multiplyNormalized, kernelRatio] using ih 0
    | succ n =>
      simp only [List.replicate_succ, normalizedProduct, multiplyNormalized, one_mul, Nat.cast_succ]
      have hconst : 1 ≤ normalizedProduct M 1 (List.replicate k 1) n := by
        exact (le_add_of_nonneg_right (mul_nonneg (by positivity) (kernelRatio_nonneg _ hp _))).trans (ih n)
      calc
        _ = 1+(k : ℝ)*kernelRatio M (n+1)+kernelRatio M (n+1)*1 := by ring
        _ ≤ _ := add_le_add (ih (n+1)) (mul_le_mul_of_nonneg_left hconst (kernelRatio_nonneg _ hp _))

private theorem zero_series_curvature_scaled {d n : ℕ} (hd : 0 < d) (hn : 0 < n) :
    let M := 2*d-1
    zeroCutoffTwoTerms M n ≤
      (M : ℝ) / ((n : ℝ)^2*((n : ℝ)+M+1)) * coeff (n+1) (zeroResidueSeries d) := by
  let M := 2*d-1
  have hM : 0 < M := by dsimp [M]; omega
  have eM : M+1 = 2*d := by dsimp [M]; omega
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have e := zero_normalized_two_terms M hM (2*d) (n+1)
  rw [← normalize_factoredSeries, ← plus_zero_series_factors, eM, ← zeroResidueSeries] at e
  have h := (le_div_iff₀ (negativeBinomial_pos M (n+1))).mp e
  dsimp only
  change zeroCutoffTwoTerms M n ≤
    (M : ℝ) / ((n : ℝ)^2*((n : ℝ)+M+1)) * coeff (n+1) (zeroResidueSeries d)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h (by positivity))
  have hrec := negativeBinomial_step M n
  push_cast at hrec
  have hB : negativeBinomial M (n+1) =
      ((n : ℝ)+M+1)*negativeBinomial M n / ((n : ℝ)+1) := by
    apply (eq_div_iff (by positivity : ((n : ℝ)+1) ≠ 0)).2
    linear_combination hrec
  let B := negativeBinomial M n / ((n : ℝ)^2*((n : ℝ)+1))
  change (M : ℝ) * (B+((M : ℝ)+1)*B*(((n : ℝ)+1)/((n : ℝ)+M+1))) ≤ _
  rw [hB, kernelRatio, ← eM]
  push_cast
  dsimp only [B]
  apply le_of_eq
  field_simp
  ring

private theorem zero_series_positiveLC {d : ℕ} (hd : 0 < d) :
    PositiveLC (normalizeSeries (2*d-1) (zeroResidueSeries d)) := by
  rw [zeroResidueSeries, plus_zero_series_factors]
  conv in invOneSubPow ℝ (2*d) => rw [show 2*d = (2*d-1)+1 by omega]
  apply factored_negative_binomial_positiveLC _ (by omega) _ one_pos
  intro c hc
  rw [List.eq_of_mem_replicate hc]
  exact zero_le_one

private theorem zero_series_first_two (d : ℕ) (hd : 0 < d) :
    coeff 1 (zeroResidueSeries d) = 4*(d : ℝ) ∧
    coeff 2 (zeroResidueSeries d) = 8*(d : ℝ)^2 := by
  let M := 2*d-1
  let K := (invOneSubPow ℝ (M+1)).val
  have eM : M+1 = 2*d := by dsimp [M]; omega
  have hc0 : coeff 0 K = 1 := by simp [K, invOneSubPow_val_succ_eq_mk_add_choose]
  have hc1 : coeff 1 K = (M : ℝ)+1 := by
    simp [K, invOneSubPow_val_succ_eq_mk_add_choose, Nat.choose_symm_add]
  have hc2 : coeff 2 K = ((M : ℝ)+1)*((M : ℝ)+2)/2 := by
    simp only [K, invOneSubPow_val_succ_eq_mk_add_choose, coeff_mk]
    rw [Nat.choose_symm_add, Nat.cast_choose_two]
    push_cast
    ring
  have h (r : ℕ) :
      coeff 0 ((1+X)^r*K) = 1 ∧
      coeff 1 ((1+X)^r*K) = (M : ℝ)+1+r ∧
      coeff 2 ((1+X)^r*K) =
        ((M : ℝ)+1)*((M : ℝ)+2)/2 + (r : ℝ)*((M : ℝ)+1) + (r : ℝ)*((r : ℝ)-1)/2 := by
    induction r with
    | zero => simp [hc0, hc1, hc2]
    | succ r ih =>
      rw [pow_succ', mul_assoc, add_mul, one_mul]
      simp only [map_add, coeff_zero_eq_constantCoeff_apply, map_mul, constantCoeff_X, zero_mul, add_zero,
        coeff_succ_X_mul 1, coeff_succ_X_mul 0, Nat.cast_succ]
      constructor
      · simpa only [coeff_zero_eq_constantCoeff_apply, map_mul] using ih.1
      · have h0 := ih.1
        have h1 := ih.2.1
        have h2 := ih.2.2
        simp only [coeff_zero_eq_constantCoeff_apply, map_mul] at h0
        exact ⟨by linarith only [h0, h1], by linarith only [h1, h2]⟩
  have hMd : (M : ℝ)+1 = 2*(d : ℝ) := by exact_mod_cast eM
  have hh := h (2*d)
  unfold zeroResidueSeries
  have hK : (invOneSubPow ℝ (2*d)).val = K := by rw [← eM]
  rw [hK]
  constructor
  · change coeff 1 ((1+X)^(2*d)*K) = _
    rw [hh.2.1, hMd]; push_cast; ring
  · change coeff 2 ((1+X)^(2*d)*K) = _
    rw [hh.2.2, show (M : ℝ)+2=2*(d : ℝ)+1 by linarith only [hMd], hMd]
    push_cast
    ring

/-- The full-occupation band absorbs the exact plus-phase increment at the
    last height of the window, including the height-zero lower endpoint. -/
theorem plus_zero_series_cutoff {d n : ℕ} (hd : 2 ≤ d) (hn : 1 ≤ n) :
    let f := zeroResidueSeries d
    let δ := 4*((d : ℝ)-1)*(((d : ℝ)-2)*(n : ℝ)-2)
    coeff (n-1) f * (coeff (n+1) f + δ) < (coeff n f)^2 := by
  let f := zeroResidueSeries d
  let δ := 4*((d : ℝ)-1)*(((d : ℝ)-2)*(n : ℝ)-2)
  change coeff (n-1) f * (coeff (n+1) f + δ) < (coeff n f)^2
  by_cases he : n = 1
  · subst n
    have hh := zero_series_first_two d (by omega)
    rw [show 1-1=0 by decide, show 1+1=2 by decide, zero_residue_constant _ (by omega), hh.1, hh.2, one_mul]
    have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
    dsimp only [δ]
    rw [Nat.cast_one]
    nlinarith only [hd', sq_nonneg (d : ℝ)]
  have h2 : 2 ≤ n := by omega
  have hLC := zero_residue_series_strictLC d (by omega) (n-1)
  have hk₁ : n-1+1 = n := by omega
  have hk₂ : n-1+2 = n+1 := by omega
  rw [hk₁, hk₂] at hLC
  have hcpos : 0 < coeff (n-1) f := by
    have h := (zero_series_positiveLC (show 0 < d by omega)).1 (n-1)
    exact (div_pos_iff_of_pos_right (negativeBinomial_pos _ _)).mp h
  by_cases hδ : δ ≤ 0
  · exact (mul_le_mul_of_nonneg_left (add_le_of_nonpos_right hδ) hcpos.le).trans_lt hLC
  let M := 2*d-1
  have hM : 0 < M := by dsimp [M]; omega
  have hsc : δ / (n : ℝ) < 4*((d : ℝ)-1)*((d : ℝ)-2) := by
    apply (div_lt_iff₀ (by positivity : (0 : ℝ) < n)).2
    have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
    dsimp only [δ]
    nlinarith only [hd']
  have hs : 4*((d : ℝ)-1)*((d : ℝ)-2) < zeroCutoffTwoTerms M n := by
    by_cases hd' : 4 ≤ d
    · exact plus_cutoff_zero_large_margin hd' h2
    by_cases hd2 : d = 2
    · subst d
      exact False.elim (hδ (by norm_num [δ]))
    have hd3 : d = 3 := by omega
    subst d
    have h3 : 3 ≤ n := by
      by_contra! hh
      have eq : n = 2 := by omega
      subst n
      exact hδ (by norm_num [δ])
    norm_num [M]
    exact plus_cutoff_zero_three_margin h3
  have hlim := hsc.trans (hs.trans_le (zero_series_curvature_scaled (by omega : 0 < d) (by omega : 0 < n)))
  have hn' : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hlim' : δ < (M : ℝ) / ((n : ℝ)*((n : ℝ)+M+1)) * coeff (n+1) f := by
    have hh := (div_lt_iff₀ hn').mp hlim
    convert hh using 1
    dsimp only [f, M]
    field_simp
  have has := normalized_series_cutoff_margin M hM f (zero_series_positiveLC (by omega)) (n-1)
  have hcast : ((n-1 : ℕ) : ℝ)+1 = (n : ℝ) := by exact_mod_cast hk₁
  rw [hk₁, hk₂, hcast] at has
  have hadd : coeff (n+1) f + δ < (coeff n f)^2 / coeff (n-1) f := by linarith only [hlim', has]
  rw [mul_comm]
  exact (lt_div_iff₀ hcpos).mp hadd

/-- The first-cutoff diagonal at full occupation, on actual coefficients. -/
theorem diagonal_minor_plus_zero_cutoff {a b i j q : ℕ} (hab : a.Coprime b)
    (hd : 2 ≤ b-a) (h₂ : b < a+a) (ha : a = q*(b-a)+1)
    (hc : heightUV a b (i,j) = q*(b-a : ℕ)) :
    let c := cohnUV (christoffelInternal a b)
    c (i-1,j+1) * c (i+1,j-1) < (c (i,j))^2 := by
  let d := b-a
  have hlt : a < b := by omega
  have hdp : 0 < d := by omega
  have had := (Nat.coprime_sub_self_right hlt.le).mpr hab
  have hq : 1 ≤ q := by
    by_contra! h
    have hzero : q = 0 := by omega
    rw [hzero, zero_mul, zero_add] at ha
    omega
  have hpos : 0 < heightUV a b (i,j) := by
    rw [hc]
    exact_mod_cast Nat.mul_pos (by omega : 0 < q) hdp
  have hsmall : heightUV a b (i,j) < a := by
    rw [hc]
    have eq : a = q*d+1 := ha
    have hh : q*d < a := by omega
    exact_mod_cast hh
  obtain ⟨p, h₁, _, h₂', _, _, huniq⟩ := height_fiber_in_strip hab hlt hpos hsmall
  have er := huniq (i,j) rfl
  rw [← er] at h₁ h₂'
  have hi : 0 < i := h₁
  have hj : 0 < j := h₂'
  have ⟨el, eu⟩ := diagonal_heights_actual hlt hi hj
  have hM : (heightUV a b (i,j)).toNat = q*d := by rw [hc]; exact Int.toNat_natCast _
  have hL : (heightUV a b (i-1,j+1)).toNat = (q-1)*d := by
    rw [el, hc]
    have h : (((q-1)*d : ℕ) : ℤ) = (q : ℤ)*(d : ℤ)-d := by
      rw [Nat.cast_mul, Nat.cast_sub hq, Nat.cast_one]
      ring
    change ((q : ℤ)*(d : ℤ)-d).toNat = _
    rw [← h, Int.toNat_natCast]
  have hU : (heightUV a b (i+1,j-1)).toNat = (q+1)*d := by
    rw [eu, hc]
    have h : (((q+1)*d : ℕ) : ℤ) = (q : ℤ)*(d : ℤ)+d := by push_cast; ring
    change ((q : ℤ)*(d : ℤ)+d).toNat = _
    rw [← h, Int.toNat_natCast]
  have hUa : (q+1)*d = a+(d-1) := by rw [ha, Nat.add_mul, Nat.one_mul]; omega
  let B := bandSeries a d d
  let c := cohnUV (christoffelInternal a b)
  have hcast : PowerSeries.map (Int.castRingHom ℝ) B = zeroResidueSeries d := by
    dsimp only [B]
    rw [cast_bandSeries, (zero_and_full_band_numerators a d hdp).2]
    simp [zeroResidueSeries]
  have hco (r : ℕ) : ((coeff r B : ℤ) : ℝ) = coeff r (zeroResidueSeries d) := by
    rw [← hcast, coeff_map]
    rfl
  have hsmallL : heightUV a b (i-1,j+1) < a := by rw [el]; omega
  have hLactual : c (i-1,j+1) = coeff (q-1) B := by
    rcases eq_or_lt_of_le hq with he | hq'
    · have hzero : (q-1)*d = 0 := by rw [← he]; simp
      have hzero' : heightUV a b (i-1,j+1) = 0 := by
        have hnon : 0 ≤ heightUV a b (i-1,j+1) := by
          rw [el, hc]
          exact sub_nonneg.mpr (by exact_mod_cast Nat.le_mul_of_pos_left d (by omega : 0 < q))
        omega
      have e := cohn_eq_diagonalBand_below hab hlt h₂ (i-1,j+1) (by omega) (by omega)
      rw [hzero', Int.toNat_zero, diagonalBandCoeff, if_pos rfl] at e
      rw [← he]
      have h := hco 0
      rw [zero_residue_constant _ hdp] at h
      exact e.trans (by exact_mod_cast h.symm)
    · have hpos' : 0 < heightUV a b (i-1,j+1) := by
        have h := Nat.mul_pos (by omega : 0 < q-1) hdp
        omega
      rw [christoffel_coeff_eq_full_band hab hlt h₂ _ hpos' hsmallL
        (by rw [hL, Nat.mul_comm, Nat.mul_mod_right]), hL, Nat.mul_div_cancel _ hdp]
  have hMactual : c (i,j) = coeff q B := by
    rw [christoffel_coeff_eq_full_band hab hlt h₂ _ hpos hsmall
      (by rw [hM, Nat.mul_comm, Nat.mul_mod_right]), hM, Nat.mul_div_cancel _ hdp]
  have hUa' : (heightUV a b (i+1,j-1)).toNat = a+(d-1) := hU.trans hUa
  let δ := (sandwich (cutoffInsertion a d 0 d)).coeff (d-1)
  have hUactual : c (i+1,j-1) = coeff (q+1) B + δ := by
    have ee := christoffel_coeff_first_cutoff_rational hab hd h₂ (i+1,j-1) (by omega) (by omega)
    dsimp only at ee
    change c (i+1,j-1) = _ at ee
    rw [ee, hUa', christoffel_cutoff_explicit_insertion hd (by omega) (by omega : d-1 < d)]
    rw [← hUa, rationalBandCoeff_eq_full had hdp (Nat.mul_pos (by omega) hdp)
      (by rw [Nat.mul_comm, Nat.mul_mod_right]), Nat.mul_div_cancel _ hdp]
  have hδ : (δ : ℝ) = 4*((d : ℝ)-1)*(((d : ℝ)-2)*(q : ℝ)-2) := by
    have e : δ = 4*((d-1 : ℕ) : ℤ)*((2*((d-1 : ℕ) : ℤ)-d)*(q : ℤ)-2) := by
      dsimp only [δ]
      rw [ha]
      exact cutoff_plus_scalar hq (by omega) (by omega)
    have e' : (δ : ℝ) = 4*((d-1 : ℕ) : ℝ)*((2*((d-1 : ℕ) : ℝ)-d)*(q : ℝ)-2) := by
      exact_mod_cast e
    rw [e', Nat.cast_sub (by omega : 1 ≤ d)]
    push_cast
    ring
  change c (i-1,j+1) * c (i+1,j-1) < (c (i,j))^2
  rw [hLactual, hMactual, hUactual]
  have H := plus_zero_series_cutoff hd hq
  dsimp only at H
  rw [← hco, ← hco, ← hco, ← hδ] at H
  exact_mod_cast H

/-- B1 in the plus phase, with all three directions and the full
    published height range. -/
theorem evw_b1_plus {a b i j q : ℕ} (hab : a.Coprime b)
    (hd : 2 ≤ b-a) (h₂ : b < a+a) (ha : a = q*(b-a)+1)
    (turns : List Bool) (hlab : fareyLabel (0,1) (1,2) turns = (a,a+b))
    (hpos : 0 < heightUV a b (i,j)) (hsmall : heightUV a b (i,j) < a)
    (hsup : evwProjectedCoeffs turns (i,j) ≠ 0) :
    let c := evwProjectedCoeffs turns
    c (i-1,j) * c (i+1,j) < (c (i,j))^2 ∧
    c (i,j-1) * c (i,j+1) < (c (i,j))^2 ∧
    c (i-1,j+1) * c (i+1,j-1) < (c (i,j))^2 := by
  let d := b-a
  have hlt : a < b := by omega
  have hphase : a ≡ 1 [MOD d] := by
    change a%d = 1%d
    have e : a = q*d+1 := ha
    rw [e, Nat.mul_comm, Nat.mul_add_mod]
  have ha' : a ≡ 1 [MOD d] ∨ a ≡ d-1 [MOD d] := Or.inl hphase
  have e := evwProjectedCoeffs_eq (by omega) (by omega) turns hlab
  rw [e] at hsup
  dsimp only
  rw [e]
  obtain ⟨hx, hy⟩ := coordinate_minors_actual hab hlt h₂ hpos hsmall hsup
  refine ⟨hx, hy, ?_⟩
  by_cases h : heightUV a b (i,j) < (d : ℕ)
  · exact diagonal_minor_lower_outside hab hlt h₂ hpos hsmall h hsup
  rcases lt_trichotomy (heightUV a b (i,j)+(d : ℕ)) a with hlo | he | hhi
  · exact diagonal_minor_upper_below_cutoff hab hlt h₂ hpos hlo ha' hsup
  · exact diagonal_minor_upper_at_cutoff hab hd h₂ ha' (by omega) he
  · by_cases hinner : (heightUV a b (i,j)+(d : ℕ)).toNat-a+2 ≤ d
    · exact diagonal_minor_plus_interior_cutoff hab hd h₂ ha (by omega) hsmall hhi hinner
    have hzero : heightUV a b (i,j) = q*(d : ℕ) := by
      have ea : a = q*d+1 := ha
      omega
    exact diagonal_minor_plus_zero_cutoff hab hd h₂ ha hzero

#print axioms plus_zero_series_cutoff
#print axioms diagonal_minor_plus_zero_cutoff
#print axioms evw_b1_plus

end

end AIMath.Markov
