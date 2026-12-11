import PlusCutoffScalar
import CutoffComparison
import CutoffCurvature

namespace AIMath.Markov

open PowerSeries
open scoped PowerSeries

noncomputable section

private theorem normalizedProduct_const_le (M g : ℝ) (hM : 0 < M) (hg : 0 ≤ g)
    (cs : List ℝ) (hc : ∀ c ∈ cs, 0 ≤ c) (n : ℕ) :
    g ≤ normalizedProduct M g cs n := by
  induction cs generalizing n with
  | nil => rfl
  | cons c cs ih =>
    have h := ih (fun a ha => hc a (List.mem_cons_of_mem _ ha))
    cases n with
    | zero => exact h 0
    | succ n =>
      rw [normalizedProduct, multiplyNormalized]
      exact (h (n+1)).trans (le_add_of_nonneg_right (mul_nonneg
        (mul_nonneg (hc _ (by simp)) (kernelRatio_nonneg M hM (n+1))) (hg.trans (h n))))

private theorem strip_at_zero (m v : ℕ) : (stripNumerator m v).eval 0 = 4*(m : ℝ) := by
  simp only [stripNumerator, stripCore, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_C,
    Polynomial.eval_X, mul_zero, add_zero, Polynomial.eval_finset_sum]
  rw [Finset.sum_eq_single_of_mem 0 (by simp)]
  · simp [jacobiCoeff]
  · intro i hi hn
    simp [zero_pow hn]

private theorem plus_strip_cutoff {m d k : ℕ} (hm : 0 < m)
    {δ : ℝ} (hδ : δ < 4*(m : ℝ)*(2*m-1 : ℕ) *
      (negativeBinomial (2*m-1) (k+1) / (((k : ℝ)+1)*((k : ℝ)+2)))) :
    let f := ((stripNumerator m (d-m) : ℝ⟦X⟧)) * (invOneSubPow ℝ (2*m)).val
    coeff k f * (coeff (k+2) f + δ) < (coeff (k+1) f)^2 := by
  obtain ⟨hs, hr⟩ := stripNumerator_splits_negative m (d-m) hm
  obtain ⟨cs, hc, he⟩ := factor_series_of_negative_roots hs hr
  rw [strip_at_zero] at he
  dsimp only
  rw [he, show 2*m = (2*m-1)+1 by omega]
  have hMp : (0 : ℝ) < ((2*m-1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < 2*m-1 by omega)
  refine cutoff_minor_of_leading_term (g := 4*(m : ℝ)) (by omega) _
    (factored_negative_binomial_positiveLC _ (by omega) _ (by positivity) _ hc) ?_ hδ
  have e := normalizedProduct_const_le _ (4*(m : ℝ)) hMp (by positivity) _ hc (k+2)
  rw [← normalize_factoredSeries] at e
  exact (le_div_iff₀ (negativeBinomial_pos _ _)).mp e

/-- The exact positive plus-phase correction is absorbed for every
    interior occupation in the first cutoff window. -/
theorem plus_interior_band_cutoff {q d j : ℕ} (hq : 2 ≤ q) (hj : 1 ≤ j) (hjd : j+2 ≤ d) :
    let f := bandSeries (q*d+1) d (j+1)
    let δ := (sandwich (cutoffInsertion (q*d+1) d 0 d)).coeff j
    coeff (q-2) f * (coeff q f + δ) < (coeff (q-1) f)^2 := by
  let a := q*d+1
  let m := j+1
  let v := d-m
  have e : m+v = d := by dsimp [m, v]; omega
  have ha : a ≡ 1 [MOD d] := by
    show (q*d+1)%d = 1%d
    rw [Nat.mul_comm, Nat.mul_add_mod]
  have hda : d ≤ a := by dsimp [a]; nlinarith
  have hm : 0 < m := by dsimp [m]; omega
  have hv : 0 < v := by dsimp [v, m]; omega
  let δ := (sandwich (cutoffInsertion a d 0 d)).coeff j
  have hδ : δ = 4*(j : ℤ)*((2*(j : ℤ)-d)*(q : ℤ)-2) :=
    cutoff_plus_scalar (by omega) hj (by omega)
  let k := q-2
  have hk₁ : k+1 = q-1 := by dsimp [k]; omega
  have hk₂ : k+2 = q := by dsimp [k]; omega
  have he := cast_bandSeries a d m
  rw [← e, phase_one_band_eq_jacobi hm hv (e ▸ ha) (e ▸ hda)] at he
  rw [e] at he
  have hqK : ((k : ℝ)+1) = ((q-1 : ℕ) : ℝ) := by exact_mod_cast hk₁
  have hmJ : ((2*m-1 : ℕ) : ℝ) = 2*(j : ℝ)+1 := by
    rw [show 2*m-1 = 2*j+1 by dsimp [m]; omega]
    push_cast
    ring
  have hK₂ : ((k : ℝ)+2) = ((q-1 : ℕ) : ℝ)+1 := by linarith only [hqK]
  have hbound : (δ : ℝ) < 4*(m : ℝ)*(2*m-1 : ℕ) *
      (negativeBinomial (2*m-1) (k+1) / (((k : ℝ)+1)*((k : ℝ)+2))) := by
    rcases le_or_gt δ 0 with hnonpos | hpos
    · have hnonpos' : (δ : ℝ) ≤ 0 := by exact_mod_cast hnonpos
      have hM : (0 : ℝ) < ((2*m-1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < 2*m-1 by omega)
      exact hnonpos'.trans_lt (mul_pos (by positivity)
        (div_pos (negativeBinomial_pos _ _) (by positivity)))
    · have hp : 0 < 4*(j : ℝ)*((2*(j : ℝ)-d)*(q : ℝ)-2) := by exact_mod_cast (hδ ▸ hpos)
      have eq : ((q : ℝ)) = ((q-1 : ℕ) : ℝ)+1 := by rw [Nat.cast_sub (by omega : 1 ≤ q)]; simp
      rw [eq] at hp
      have h := plus_cutoff_interior_margin hj hjd (show 1 ≤ q-1 by omega) hp
      have hcast : (δ : ℝ) = 4*(j : ℝ)*((2*(j : ℝ)-d)*(q : ℝ)-2) := by exact_mod_cast hδ
      have eM : 2*m-1 = 2*j+1 := by dsimp [m]; omega
      rw [hcast, hmJ, eM, hk₁, hK₂, hqK, eq]
      simpa [m, Nat.cast_add, Nat.cast_one] using h
  have h := plus_strip_cutoff (d := d) hm hbound
  dsimp only at h
  rw [← he, hk₁, hk₂] at h
  simp only [coeff_map] at h
  change ((coeff k (bandSeries a d m) : ℤ) : ℝ) *
    (((coeff q (bandSeries a d m) : ℤ) : ℝ) + (δ : ℝ)) <
    (((coeff (q-1) (bandSeries a d m) : ℤ) : ℝ))^2 at h
  exact_mod_cast h

/-- The plus-phase interior-occupation comparison holds for the actual
    Cohn coefficient triple even when its upper point crosses the cutoff. -/
theorem diagonal_minor_plus_interior_cutoff {a b i j q : ℕ} (hab : a.Coprime b)
    (hd : 2 ≤ b-a) (h₂ : b < a+a) (ha : a = q*(b-a)+1)
    (hlo : (b-a : ℕ) ≤ heightUV a b (i,j)) (hsmall : heightUV a b (i,j) < a)
    (hcross : (a : ℤ) < heightUV a b (i,j)+(b-a : ℕ))
    (hinner : (heightUV a b (i,j)+(b-a : ℕ)).toNat-a+2 ≤ b-a) :
    let c := cohnUV (christoffelInternal a b)
    c (i-1,j+1) * c (i+1,j-1) < (c (i,j))^2 := by
  let d := b-a
  let J := (heightUV a b (i,j)+(d : ℕ)).toNat-a
  let m := J+1
  have hJ : 1 ≤ J := by dsimp [J, d]; omega
  have hJd : J+2 ≤ d := hinner
  have hlt : a < b := by omega
  have hdp : 0 < d := by dsimp [d]; omega
  have had := (Nat.coprime_sub_self_right hlt.le).mpr hab
  have hpos : 0 < heightUV a b (i,j) := by omega
  obtain ⟨p, h₁, _, h₂', _, _, huniq⟩ := height_fiber_in_strip hab hlt hpos hsmall
  have e := huniq (i,j) rfl
  rw [← e] at h₁ h₂'
  have hi : 0 < i := h₁
  have hj : 0 < j := h₂'
  have ⟨el, eu⟩ := diagonal_heights_actual hlt hi hj
  have hu : (heightUV a b (i+1,j-1)).toNat = a+J := by dsimp only [J]; omega
  have eq : a = q*d+1 := ha
  have hq : 2 ≤ q := by
    by_contra! he
    have h' : a+J ≥ 2*d := by dsimp only [d] at *; omega
    interval_cases q <;> simp at eq <;> omega
  have hU : a+J = m+q*d := by rw [eq]; dsimp only [m]; omega
  have hM : (heightUV a b (i,j)).toNat = m+(q-1)*d := by
    rw [Nat.sub_mul, Nat.one_mul]
    have h : d ≤ q*d := Nat.le_mul_of_pos_left d (by omega)
    dsimp only [d] at *
    omega
  have hL : (heightUV a b (i-1,j+1)).toNat = m+(q-2)*d := by
    rw [Nat.sub_mul, two_mul]
    have h : 2*d ≤ q*d := Nat.mul_le_mul_right d hq
    dsimp only [d] at *
    omega
  have hmod : (a*m)%d = m := by
    rw [eq, Nat.add_mul, Nat.one_mul, Nat.mul_right_comm q d m, Nat.mul_comm (q*m) d,
      Nat.mul_add_mod, Nat.mod_eq_of_lt (show m < d by dsimp [m]; omega)]
  have getmod (r : ℕ) : (a*m)%d = (m+r*d)%d := by
    rw [hmod, Nat.mul_comm r d, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (show m < d by dsimp [m]; omega)]
  have getdiv (r : ℕ) : (m+r*d)/d = r := by
    rw [Nat.mul_comm r d, Nat.add_mul_div_left _ _ hdp, Nat.div_eq_of_lt (show m < d by dsimp [m]; omega), zero_add]
  let c := cohnUV (christoffelInternal a b)
  have hl : c (i-1,j+1) = coeff (q-2) (bandSeries a d m) := by
    have hp : 0 < heightUV a b (i-1,j+1) := by dsimp only [m] at hL; omega
    rw [christoffel_coeff_eq_single_band (m := m) hab hlt h₂ _ hp (by omega) (by dsimp [m]; omega)
      (by dsimp [m]; omega) (by simpa only [hL] using getmod (q-2)), hL, getdiv]
  have hm : c (i,j) = coeff (q-1) (bandSeries a d m) := by
    rw [christoffel_coeff_eq_single_band (m := m) hab hlt h₂ _ hpos hsmall (by dsimp [m]; omega)
      (by dsimp [m]; omega) (by simpa only [hM] using getmod (q-1)), hM, getdiv]
  have hUactual : c (i+1,j-1) = coeff q (bandSeries a d m) +
      (sandwich (cutoffInsertion a d 0 d)).coeff J := by
    have e := christoffel_coeff_first_cutoff_rational hab hd h₂ (i+1,j-1) (by omega) (by omega)
    dsimp only at e
    change c (i+1,j-1) = _ at e
    rw [e, hu, christoffel_cutoff_explicit_insertion hd (by omega) (by omega : J < d)]
    nth_rw 1 [hU]
    rw [rationalBandCoeff_eq_interior had (by dsimp [m]; omega) (by dsimp [m]; omega) (getmod q), getdiv]
  change c (i-1,j+1) * c (i+1,j-1) < (c (i,j))^2
  rw [hl, hm, hUactual, eq]
  exact plus_interior_band_cutoff hq hJ hJd

/-- All three comparisons of the EVW numerator in the plus-phase crossing
    window with interior occupation, without a restriction on correction sign. -/
theorem evw_b1_plus_interior_cutoff {a b i j q : ℕ} (hab : a.Coprime b)
    (hd : 2 ≤ b-a) (h₂ : b < a+a) (ha : a = q*(b-a)+1)
    (turns : List Bool) (hlab : fareyLabel (0,1) (1,2) turns = (a,a+b))
    (hlo : (b-a : ℕ) ≤ heightUV a b (i,j)) (hsmall : heightUV a b (i,j) < a)
    (hsup : evwProjectedCoeffs turns (i,j) ≠ 0)
    (hcross : (a : ℤ) < heightUV a b (i,j)+(b-a : ℕ))
    (hinner : (heightUV a b (i,j)+(b-a : ℕ)).toNat-a+2 ≤ b-a) :
    let c := evwProjectedCoeffs turns
    c (i-1,j) * c (i+1,j) < (c (i,j))^2 ∧
    c (i,j-1) * c (i,j+1) < (c (i,j))^2 ∧
    c (i-1,j+1) * c (i+1,j-1) < (c (i,j))^2 := by
  have hlt : a < b := by omega
  have e := evwProjectedCoeffs_eq (by omega) (by omega) turns hlab
  rw [e] at hsup
  dsimp only
  rw [e]
  obtain ⟨hx, hy⟩ := coordinate_minors_actual hab hlt h₂ (by omega) hsmall hsup
  exact ⟨hx, hy, diagonal_minor_plus_interior_cutoff hab hd h₂ ha hlo hsmall hcross hinner⟩

#print axioms plus_interior_band_cutoff
#print axioms diagonal_minor_plus_interior_cutoff
#print axioms evw_b1_plus_interior_cutoff

end

end AIMath.Markov
