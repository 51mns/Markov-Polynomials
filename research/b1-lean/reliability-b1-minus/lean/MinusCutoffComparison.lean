import MinusCutoffCounting
import PlusZeroCutoff

namespace AIMath.Markov

open PowerSeries
open scoped PowerSeries Polynomial

noncomputable section

open private normalizedProduct_const_le from PlusCutoffComparison
open private plus_zero_series_factors from PlusZeroCutoff
open private polyFactors polyFactors_powerSeries polyFactors_eval_zero factor_poly_of_negative_roots
  reverse_polyFactors from SplitSeries
open private coreTerm coreTerm_degree_bound stripCore_degree monic_one_add_X_real
  degree_one_add_X_real from JacobiBandLC

private theorem stripCore_monic (r s n : ℕ) (hr : r ≤ n) :
    (stripCore r s n).Monic := by
  change (stripCore r s n).leadingCoeff = 1
  rw [← Polynomial.coeff_natDegree, stripCore_degree r s n hr]
  change (∑ j ∈ Finset.range (r+1), coreTerm r s n j).coeff (2*n) = _
  rw [Polynomial.finset_sum_coeff, Finset.sum_eq_single_of_mem 0 (by simp)]
  · have hzero : coreTerm r s n 0 = (1+Polynomial.X)^(2*n) := by simp [coreTerm, jacobiCoeff]
    have hdeg : ((1+Polynomial.X : ℝ[X])^(2*n)).natDegree = 2*n := by
      rw [monic_one_add_X_real.natDegree_pow, degree_one_add_X_real, mul_one]
    have he := (monic_one_add_X_real.pow (2*n)).coeff_natDegree
    rw [hdeg] at he
    rwa [hzero]
  · intro j hj hn
    apply Polynomial.coeff_eq_zero_of_natDegree_lt
    have hjn : j ≤ n := by have := Finset.mem_range.mp hj; omega
    have h := coreTerm_degree_bound r s n j (by have := Finset.mem_range.mp hj; omega)
    omega

private theorem reverse_strip_eval_zero {m v : ℕ} (hv : 0 < v) :
    (stripNumerator m v).reverse.eval 0 = 4*(v : ℝ) := by
  rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_reverse,
    Polynomial.revAt_le (Nat.zero_le _), Nat.sub_zero, Polynomial.coeff_natDegree]
  have hv' : (v : ℝ) ≠ 0 := by exact_mod_cast hv.ne'
  have hlin : (Polynomial.C (m : ℝ) + Polynomial.C (v : ℝ) * Polynomial.X).leadingCoeff = (v : ℝ) := by
    have hl : (Polynomial.C (v : ℝ) * Polynomial.X).natDegree = 1 :=
      Polynomial.natDegree_C_mul_X _ hv'
    have hdeg : (Polynomial.C (m : ℝ) + Polynomial.C (v : ℝ) * Polynomial.X).natDegree = 1 := by
      rw [Polynomial.natDegree_add_eq_right_of_natDegree_lt, hl]
      rw [Polynomial.natDegree_C, hl]
      decide
    rw [← Polynomial.coeff_natDegree, hdeg, Polynomial.coeff_add]
    simp
  rw [stripNumerator, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_mul,
    Polynomial.leadingCoeff_C, hlin, stripCore_monic _ _ _ (min_le_left _ _), mul_one]

private theorem reverse_strip_factors {m v : ℕ} (hm : 0 < m) (hv : 0 < v) :
    ∃ cs : List ℝ, (∀ c ∈ cs, 0 ≤ c) ∧
      ((stripNumerator m v).reverse : PowerSeries ℝ) = factoredSeries (4*(v : ℝ)) cs := by
  obtain ⟨hs, hr⟩ := stripNumerator_splits_negative m v hm
  obtain ⟨cs, hc, he⟩ := factor_poly_of_negative_roots hs hr
  let g := (stripNumerator m v).eval 0
  have he' : (stripNumerator m v).reverse = polyFactors (g * cs.prod) (cs.map (1/·)) := by
    change stripNumerator m v = polyFactors g cs at he
    rw [he, reverse_polyFactors g cs hc]
  have h0 := congrArg (fun p : ℝ[X] => p.eval 0) he'
  change (stripNumerator m v).reverse.eval 0 = (polyFactors (g * cs.prod) (cs.map (1/·))).eval 0 at h0
  rw [reverse_strip_eval_zero hv, polyFactors_eval_zero] at h0
  refine ⟨cs.map (1/·), ?_, ?_⟩
  · intro c h
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp h
    exact (div_pos one_pos (hc a ha)).le
  · rw [he', polyFactors_powerSeries, h0]

private theorem factored_series_cutoff {M k : ℕ} (hM : 0 < M) {g δ : ℝ}
    (hg : 0 < g) (cs : List ℝ) (hc : ∀ c ∈ cs, 0 ≤ c)
    (hδ : δ < g * M *
      (negativeBinomial M (k+1) / (((k : ℝ)+1)*((k : ℝ)+2)))) :
    let f := factoredSeries g cs * (invOneSubPow ℝ (M+1)).val
    coeff k f * (coeff (k+2) f + δ) < (coeff (k+1) f)^2 := by
  dsimp only
  refine cutoff_minor_of_leading_term hM _
    (factored_negative_binomial_positiveLC _ hM _ hg _ hc) ?_ hδ
  have hp : (0 : ℝ) < M := by exact_mod_cast hM
  have e := normalizedProduct_const_le M g hp hg.le cs hc (k+2)
  rw [← normalize_factoredSeries] at e
  exact (le_div_iff₀ (negativeBinomial_pos _ _)).mp e

theorem minus_zero_series_cutoff {d p : ℕ} (hd : 3 ≤ d) (hp : 2 ≤ p) :
    let f := zeroResidueSeries d
    coeff (p-2) f * (coeff p f + 4*(((d : ℝ)-2)*(p : ℝ)-2)) <
      (coeff (p-1) f)^2 := by
  let k := p-2
  let M := 2*d-1
  have hk₁ : k+1 = p-1 := by dsimp [k]; omega
  have hk₂ : k+2 = p := by dsimp [k]; omega
  have hk : ((k : ℝ)+1) = ((p-1 : ℕ) : ℝ) := by exact_mod_cast hk₁
  have hM : (M : ℝ) = 2*(d : ℝ)-1 := by
    dsimp [M]
    rw [Nat.cast_sub (by omega)]
    push_cast
    ring
  have hδ : 4*(((d : ℝ)-2)*(p : ℝ)-2) <
      1*(M : ℝ)*(negativeBinomial M (k+1) / (((k : ℝ)+1)*((k : ℝ)+2))) := by
    rw [one_mul, hM, hk₁, hk, show ((k : ℝ)+2) = ((p-1 : ℕ) : ℝ)+1 by linarith]
    nth_rw 1 [show (p : ℝ) = ((p-1 : ℕ) : ℝ)+1 by rw [Nat.cast_sub (by omega)]; simp]
    exact minus_cutoff_zero_margin hd (by omega : 1 ≤ p-1)
  have h := factored_series_cutoff (M := M) (k := k) (by dsimp [M]; omega)
    one_pos (List.replicate (2*d) 1) (by simp) hδ
  dsimp only at h
  rw [← plus_zero_series_factors, show M+1 = 2*d by dsimp [M]; omega,
    ← zeroResidueSeries, hk₁, hk₂] at h
  exact h

theorem minus_interior_series_cutoff {d p j : ℕ} (hp : 2 ≤ p) (hj : 2 ≤ j) (hjd : j < d) :
    let m := d+1-j
    let f := ((stripNumerator m (j-1)).reverse : PowerSeries ℝ) *
      (invOneSubPow ℝ (2*m)).val
    coeff (p-2) f * (coeff p f + 4*(j : ℝ)*((d-2*(j : ℝ))*(p : ℝ)-2)) <
      (coeff (p-1) f)^2 := by
  let m := d+1-j
  let v := j-1
  let k := p-2
  let M := 2*m-1
  have hm : 0 < m := by dsimp [m]; omega
  have hv : 0 < v := by dsimp [v]; omega
  have hg : 0 < 4*(v : ℝ) := by positivity
  have hpM : 0 < M := by dsimp [M]; omega
  have hk₁ : k+1 = p-1 := by dsimp [k]; omega
  have hk₂ : k+2 = p := by dsimp [k]; omega
  have hk : ((k : ℝ)+1) = ((p-1 : ℕ) : ℝ) := by exact_mod_cast hk₁
  have hv' : (v : ℝ) = (j : ℝ)-1 := by
    change ((j-1 : ℕ) : ℝ) = (j : ℝ)-1
    rw [Nat.cast_sub (by omega : 1 ≤ j), Nat.cast_one]
  have eM : M = 2*d+1-2*j := by dsimp [M, m]; omega
  have hM : (M : ℝ) = 2*(d : ℝ)+1-2*j := by
    rw [eM, Nat.cast_sub (by omega)]
    push_cast
    ring
  let δ := 4*(j : ℝ)*((d-2*(j : ℝ))*(p : ℝ)-2)
  have hδ : δ < 4*(v : ℝ)*(M : ℝ) *
      (negativeBinomial M (k+1) / (((k : ℝ)+1)*((k : ℝ)+2))) := by
    rcases le_or_gt δ 0 with hn | ht
    · exact hn.trans_lt (mul_pos (by positivity) (div_pos (negativeBinomial_pos _ _) (by positivity)))
    · have ep : (p : ℝ) = ((p-1 : ℕ) : ℝ)+1 := by rw [Nat.cast_sub (by omega)]; simp
      dsimp only [δ] at ht ⊢
      rw [ep] at ht
      rw [ep, hv', hM, eM, hk₁, hk, show ((k : ℝ)+2) = ((p-1 : ℕ) : ℝ)+1 by linarith]
      exact minus_cutoff_interior_margin hj hjd (by omega : 1 ≤ p-1) ht
  obtain ⟨cs, hc, he⟩ := reverse_strip_factors hm hv
  have e := factored_series_cutoff hpM hg cs hc hδ
  dsimp only at e ⊢
  change coeff k _ * (coeff p _ + δ) < (coeff (p-1) _)^2
  rw [← he, show M+1 = 2*m by dsimp [M]; omega, hk₁, hk₂] at e
  exact e

private theorem minus_residue {a p d m r : ℕ} (hp : 2 ≤ p) (hd : 2 ≤ d)
    (he : a = p*d-1) (hm : 0 < m) (hr : m+r = d) :
    (a*m)%d = r := by
  have hpm : 1 ≤ p*m := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
  have hl : 1 ≤ p*d := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
  have h : a*m = (p*m-1)*d+r := by
    rw [he, Nat.sub_mul, Nat.sub_mul, Nat.one_mul, Nat.one_mul, Nat.mul_right_comm p d m]
    have hMd : d ≤ p*m*d := Nat.le_mul_of_pos_left _ (by omega)
    omega
  rw [h, Nat.mul_comm (p*m-1) d, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega : r < d)]

/-- The exact interior-window correction is absorbed at every occupation,
    including the full-occupation residue when the lower height is zero. -/
theorem diagonal_minor_minus_interior_cutoff {a b i j p r : ℕ} (hab : a.Coprime b)
    (hd : 2 ≤ b-a) (h₂ : b < a+a) (hp : 2 ≤ p) (ha : a = p*(b-a)-1)
    (hlo : (b-a : ℕ) ≤ heightUV a b (i,j)) (hsmall : heightUV a b (i,j) < a)
    (hr : 1 ≤ r) (hrd : r+1 < b-a)
    (he : heightUV a b (i,j)+(b-a : ℕ) = (a : ℤ)+r) :
    let c := cohnUV (christoffelInternal a b)
    c (i-1,j+1) * c (i+1,j-1) < (c (i,j))^2 := by
  let d := b-a
  let v := r-1
  let m := d-v
  have hlt : a < b := by omega
  have hdp : 0 < d := by omega
  have had := (Nat.coprime_sub_self_right hlt.le).mpr hab
  have hmv : m+v = d := by dsimp [m,v]; omega
  have hm : 0 < m := by dsimp [m,v]; omega
  have hvd : v < d := by dsimp [v]; omega
  have ev : (v : ℕ)+1 = r := by dsimp [v]; omega
  have hup : a+r = p*d+v := by
    have ee : a = p*d-1 := ha
    have hh := Nat.le_mul_of_pos_left d (show 0 < p by omega)
    omega
  have hmod := minus_residue hp hd ha hm hmv
  have getmod (n : ℕ) : (a*m)%d = (n*d+v)%d := by
    rw [hmod, Nat.mul_comm n d, Nat.mul_add_mod, Nat.mod_eq_of_lt hvd]
  have getdiv (n : ℕ) : (n*d+v)/d = n := by
    rw [Nat.mul_comm n d, Nat.mul_add_div hdp, Nat.div_eq_of_lt hvd, add_zero]
  have hpos : 0 < heightUV a b (i,j) := by omega
  obtain ⟨pt, hi, _, hj, _, _, hu⟩ := height_fiber_in_strip hab hlt hpos hsmall
  rw [← hu (i,j) rfl] at hi hj
  obtain ⟨el, eu⟩ := diagonal_heights_actual hlt (i := i) (j := j) hi hj
  have hL : (heightUV a b (i-1,j+1)).toNat = (p-2)*d+v := by
    rw [Nat.sub_mul, two_mul]
    have h := Nat.mul_le_mul_right d hp
    dsimp only [d] at *
    omega
  have hM : (heightUV a b (i,j)).toNat = (p-1)*d+v := by
    rw [Nat.sub_mul, Nat.one_mul]
    have h := Nat.le_mul_of_pos_left d (show 0 < p by omega)
    dsimp only [d] at *
    omega
  let B := bandSeries a d m
  let c := cohnUV (christoffelInternal a b)
  let δ : ℤ := 4*(r : ℤ)*(((d : ℤ)-2*(r : ℤ))*(p : ℤ)-2)
  have hU : c (i+1,j-1) = rationalBandCoeff a d (p*d+v) + δ := by
    have H := christoffel_minus_coeff_at_interior_cutoff hab hd h₂ hp ha hr hrd
      (i+1,j-1) (by omega)
    simpa only [hup] using H
  have hL' : c (i-1,j+1) = diagonalBandCoeff a d ((p-2)*d+v) := by
    rw [cohn_eq_diagonalBand_below hab hlt h₂ _ (by omega) (by omega), hL]
  have hM' : c (i,j) = diagonalBandCoeff a d ((p-1)*d+v) := by
    rw [cohn_eq_diagonalBand_below hab hlt h₂ _ hpos.le hsmall, hM]
  change c (i-1,j+1) * c (i+1,j-1) < (c (i,j))^2
  rw [hL',hM',hU]
  have hδ : (δ : ℝ) = 4*(r : ℝ)*(((d : ℝ)-2*(r : ℝ))*(p : ℝ)-2) := by
    dsimp only [δ]
    push_cast
    rfl
  by_cases hv : v = 0
  · have er : r = 1 := by omega
    have em : m = d := by omega
    have hd3 : 3 ≤ d := by omega
    have hcast : PowerSeries.map (Int.castRingHom ℝ) B = zeroResidueSeries d := by
      dsimp only [B]
      rw [em, cast_bandSeries, (zero_and_full_band_numerators a d hdp).2]
      simp [zeroResidueSeries]
    have hco (n : ℕ) : ((coeff n B : ℤ) : ℝ) = coeff n (zeroResidueSeries d) := by
      rw [← hcast, coeff_map]
      rfl
    have getband (n : ℕ) (hn : 0 < n) :
        rationalBandCoeff a d (n*d+v) = coeff n B := by
      have hnd := Nat.mul_pos hn hdp
      have hz : (n*d+v)%d = 0 := by simp [hv]
      rw [rationalBandCoeff_eq_full had hdp (by omega) hz, getdiv]
      simp only [B, em, d]
    have getdiag (n : ℕ) : diagonalBandCoeff a d (n*d+v) = coeff n B := by
      by_cases hn : n = 0
      · subst n
        simp only [zero_mul, zero_add, hv, diagonalBandCoeff]
        exact_mod_cast ((hco 0).trans (zero_residue_constant d hdp)).symm
      · have hnd := Nat.mul_pos (Nat.pos_of_ne_zero hn) hdp
        rw [diagonalBandCoeff, if_neg (by omega), getband n (by omega)]
    rw [getband p (by omega), getdiag, getdiag]
    have H := minus_zero_series_cutoff hd3 hp
    dsimp only at H
    rw [er, Nat.cast_one, mul_one, mul_one] at hδ
    rw [← hco, ← hco, ← hco, ← hδ] at H
    exact_mod_cast H
  · have hvp : 0 < v := Nat.pos_of_ne_zero hv
    have hmd : m < d := by omega
    have er : 2 ≤ r := by omega
    have eM : m = d+1-r := by omega
    have eV : v = r-1 := rfl
    have ephase : a ≡ d-1 [MOD d] := by
      have H := minus_residue (m := 1) (r := d-1) hp hd ha (by decide) (by omega)
      change a%d = (d-1)%d
      rw [Nat.mod_eq_of_lt (by omega : d-1<d)]
      simpa using H
    have hcast : PowerSeries.map (Int.castRingHom ℝ) B =
        ((stripNumerator m v).reverse : PowerSeries ℝ)*(invOneSubPow ℝ (2*m)).val := by
      dsimp only [B]
      rw [cast_bandSeries, ← hmv, phase_minus_one_band_eq_jacobi_reverse hm hvp (hmv ▸ ephase)]
    have hco (n : ℕ) : ((coeff n B : ℤ) : ℝ) =
        coeff n (((stripNumerator m v).reverse : PowerSeries ℝ)*(invOneSubPow ℝ (2*m)).val) := by
      rw [← hcast, coeff_map]
      rfl
    have getband (n : ℕ) : rationalBandCoeff a d (n*d+v) = coeff n B := by
      rw [rationalBandCoeff_eq_interior had hm hmd (getmod n), getdiv]
    have getdiag (n : ℕ) : diagonalBandCoeff a d (n*d+v) = coeff n B := by
      rw [diagonalBandCoeff, if_neg (by omega), getband]
    rw [getband, getdiag, getdiag]
    have H := minus_interior_series_cutoff hp er (show r < d by omega)
    dsimp only at H
    rw [← eM, ← eV, ← hco, ← hco, ← hco, ← hδ] at H
    exact_mod_cast H

#print axioms minus_zero_series_cutoff
#print axioms minus_interior_series_cutoff
#print axioms diagonal_minor_minus_interior_cutoff

end

end AIMath.Markov
