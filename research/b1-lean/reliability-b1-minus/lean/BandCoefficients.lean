import OccupancyBands
import Mathlib.Algebra.Polynomial.Expand
import Mathlib.RingTheory.PowerSeries.WellKnown

namespace AIMath.Markov

open Polynomial
open scoped PowerSeries

noncomputable section

private def unitKernel (a : ℕ) : Polynomial ℤ := ∑ k ∈ Finset.range a, X^k

def bandSeries (a d m : ℕ) : ℤ⟦X⟧ :=
  (bandNumerator a d m : ℤ⟦X⟧) * (PowerSeries.invOneSubPow ℤ (2*m)).val

private def SameBelow (n : ℕ) (f g : ℤ⟦X⟧) : Prop :=
  ∀ k < n, PowerSeries.coeff k f = PowerSeries.coeff k g

private theorem SameBelow.mul {n : ℕ} {f f' g g' : ℤ⟦X⟧}
    (hf : SameBelow n f f') (hg : SameBelow n g g') : SameBelow n (f*g) (f'*g') := by
  intro k hk
  rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
  apply Finset.sum_congr rfl
  intro ij hij
  have he := Finset.mem_antidiagonal.mp hij
  rw [hf ij.1 (by omega), hg ij.2 (by omega)]

private theorem unitKernel_same (a : ℕ) :
    SameBelow a (unitKernel a : ℤ⟦X⟧) (PowerSeries.invOneSubPow ℤ 1).val := by
  intro k hk
  rw [Polynomial.coeff_coe, show 1 = 0+1 by rfl,
    PowerSeries.invOneSubPow_val_succ_eq_mk_add_choose, PowerSeries.coeff_mk]
  have hmem := Finset.mem_range.mpr hk
  simp [unitKernel, coeff_X_pow, hmem]

private theorem unitKernel_pow_same (a r : ℕ) :
    SameBelow a ((unitKernel a : ℤ⟦X⟧)^r) (PowerSeries.invOneSubPow ℤ r).val := by
  induction r with
  | zero => simp [PowerSeries.invOneSubPow_zero, SameBelow]
  | succ r ih =>
    rw [pow_succ, PowerSeries.invOneSubPow_add ℤ r 1, Units.val_mul]
    exact ih.mul (unitKernel_same a)

private theorem unitKernel_expand (a d : ℕ) :
    expand ℤ d (unitKernel a) = geometricKernel a d := by
  simp only [unitKernel, geometricKernel, map_sum, map_pow, expand_X]

private theorem coeff_shifted_expand (f : Polynomial ℤ) {d s h : ℕ} (hd : 0 < d) (hs : s < d) :
    (X^s * expand ℤ d f).coeff h = if h%d = s then f.coeff (h/d) else 0 := by
  rw [coeff_X_pow_mul']
  by_cases he : h%d = s
  · rw [if_pos he]
    have hh : s+d*(h/d) = h := he ▸ Nat.mod_add_div h d
    rw [if_pos (by omega : s ≤ h), show h-s = d*(h/d) by omega, coeff_expand_mul' hd]
  · rw [if_neg he]
    split_ifs with hle
    · rw [coeff_expand hd, if_neg]
      intro hdiv
      obtain ⟨k, hk⟩ := hdiv
      have hh : h = s+d*k := by omega
      apply he
      rw [hh, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hs]
    · rfl

/-- This is the coefficient-extraction form of the occupancy bands. For the
    geometric kernel at heights below `a`, the actual infinite formal series
    is interchangeable with the finite polynomial used in the shear product. -/
theorem fullBand_coeff_eq_series_at (a d h : ℕ) (hd : 0 < d) (hh : h/d < a) :
    (fullBand a d).coeff h = ∑ m ∈ Finset.range (d+1),
      if (a*m)%d = h%d then PowerSeries.coeff (h/d) (bandSeries a d m) else 0 := by
  unfold fullBand
  rw [finset_sum_coeff]
  apply Finset.sum_congr rfl
  intro m _
  rw [mul_assoc, ← unitKernel_expand, ← expand_eq_comp_X_pow, ← map_pow, ← map_mul,
    coeff_shifted_expand _ hd (Nat.mod_lt _ hd)]
  by_cases hm : (a*m)%d = h%d
  · rw [if_pos hm, if_pos hm.symm]
    have he : SameBelow a (bandNumerator a d m : ℤ⟦X⟧) (bandNumerator a d m : ℤ⟦X⟧) :=
      fun _ _ => rfl
    have hprod := he.mul (unitKernel_pow_same a (2*m)) (h/d) hh
    simpa only [← Polynomial.coe_mul, ← Polynomial.coe_pow, Polynomial.coeff_coe, bandSeries] using hprod
  · rw [if_neg hm, if_neg (Ne.symm hm)]

theorem fullBand_coeff_eq_series (a d h : ℕ) (hd : 0 < d) (hh : h < a) :
    (fullBand a d).coeff h = ∑ m ∈ Finset.range (d+1),
      if (a*m)%d = h%d then PowerSeries.coeff (h/d) (bandSeries a d m) else 0 :=
  fullBand_coeff_eq_series_at a d h hd ((Nat.div_le_self h d).trans_lt hh)

/-- Pure coefficient form for every positive pre-cutoff height in the
    mechanical Cohn transfer, for every reduced slope in this range. -/
theorem christoffel_coeff_eq_band_series {a b : ℕ} (hab : a.Coprime b) (hlt : a < b)
    (h₂ : b < a+a) (p : ℕ × ℕ) (hpos : 0 < heightUV a b p) (hsmall : heightUV a b p < a) :
    let h := (heightUV a b p).toNat
    let d := b-a
    cohnUV (christoffelInternal a b) p = ∑ m ∈ Finset.range (d+1),
      if (a*m)%d = h%d then PowerSeries.coeff (h/d) (bandSeries a d m) else 0 := by
  rw [christoffel_coeff_eq_occupancy_bands hab hlt h₂ p hpos hsmall]
  exact fullBand_coeff_eq_series a (b-a) _ (by omega) (by omega)

/-- Away from residue zero a matching interior occupation determines the
    original coefficient by one ordinary series coefficient. -/
theorem christoffel_coeff_eq_single_band {a b m : ℕ} (hab : a.Coprime b) (hlt : a < b)
    (h₂ : b < a+a) (p : ℕ × ℕ) (hpos : 0 < heightUV a b p) (hsmall : heightUV a b p < a)
    (hm0 : 0 < m) (hmd : m < b-a) (hm : (a*m)%(b-a) = (heightUV a b p).toNat%(b-a)) :
    cohnUV (christoffelInternal a b) p =
      PowerSeries.coeff ((heightUV a b p).toNat/(b-a)) (bandSeries a (b-a) m) := by
  let d := b-a
  have had : a.Coprime d := by
    apply Nat.coprime_add_self_right.mp
    have hb : d+a = b := by dsimp [d]; omega
    simpa only [hb] using hab
  rw [christoffel_coeff_eq_band_series hab hlt h₂ p hpos hsmall,
    Finset.sum_eq_single_of_mem m (Finset.mem_range.mpr (show m < d+1 by omega))]
  · rw [if_pos hm]
  · intro n hn hne
    rw [if_neg]
    intro h
    have hmod : a*n ≡ a*m [MOD d] := h.trans hm.symm
    have hn' : n ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
    rcases occupancy_residue_injective had hn' hmd.le hmod with h₁ | h₁ | h₁ <;> omega

#print axioms fullBand_coeff_eq_series
#print axioms christoffel_coeff_eq_band_series
#print axioms christoffel_coeff_eq_single_band

end

end AIMath.Markov
