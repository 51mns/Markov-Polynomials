import CutoffInsertion

namespace AIMath.Markov

open Polynomial

noncomputable section

theorem cutoff_plus_residue {q d k : ℕ} (hd : 0 < d) (hk : k ≤ d) :
    blockResidue (q*d+1) d k = d-k := by
  rcases eq_or_lt_of_le hk with rfl | hk
  · rw [block_residue_end _ hd, Nat.sub_self]
  by_cases hz : k = 0
  · rw [hz, block_residue_start, Nat.sub_zero]
  have hr := (block_residue_interior (q*d+1) d k hd hz).1
  have harg : -((q*d+1 : ℕ) : ℤ)*(k : ℤ) =
      ((d : ℤ)-k) + (-(q : ℤ)*k-1)*d := by push_cast; ring
  rw [harg, Int.add_mul_emod_self_right, Int.emod_eq_of_lt (by omega) (by omega)] at hr
  omega

theorem cutoff_plus_pairs {q d k : ℕ} (hq : 1 ≤ q) (hd : 0 < d) (hk : k < d) :
    blockPairs (q*d+1) d k = q := by
  have hda : d ≤ q*d+1 := by
    have h := Nat.mul_le_mul_right d hq
    omega
  have h := block_rotation (q*d+1) d k hd hda
  rw [cutoff_plus_residue hd hk.le, cutoff_plus_residue hd (by omega : k+1 ≤ d)] at h
  have he : blockPairs (q*d+1) d k * d = q*d := by omega
  exact Nat.eq_of_mul_eq_mul_right hd he

theorem cutoff_minus_residue {p d k : ℕ} (hp : 1 ≤ p) (hd : 0 < d) (hk : k ≤ d) :
    blockResidue (p*d-1) d k = if k = 0 then d else if k = d then 0 else k := by
  by_cases hz : k = 0
  · simp [hz, block_residue_start]
  by_cases he : k = d
  · subst k
    simp [hz, block_residue_end _ hd]
  have hr := (block_residue_interior (p*d-1) d k hd hz).1
  have hprod : 1 ≤ p*d := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
  have harg : -((p*d-1 : ℕ) : ℤ)*(k : ℤ) =
      (k : ℤ) + (-(p : ℤ)*k)*d := by rw [Nat.cast_sub hprod]; push_cast; ring
  rw [harg, Int.add_mul_emod_self_right, Int.emod_eq_of_lt (by omega) (by omega)] at hr
  simp only [hz, he, if_false]
  omega

theorem cutoff_minus_pairs {p d k : ℕ} (hp : 2 ≤ p) (hd : 2 ≤ d) (hk : k < d) :
    blockPairs (p*d-1) d k = if k = 0 ∨ k+1 = d then p-1 else p := by
  have hmul := Nat.mul_le_mul_right d hp
  have hda : d ≤ p*d-1 := by omega
  have h := block_rotation (p*d-1) d k (by omega) hda
  rw [cutoff_minus_residue (by omega) (by omega) hk.le,
    cutoff_minus_residue (by omega) (by omega) (by omega : k+1 ≤ d)] at h
  have e : (p-1)*d = p*d-d := Nat.sub_mul p 1 d |>.trans (by rw [Nat.one_mul])
  apply Nat.eq_of_mul_eq_mul_right (by omega : 0 < d)
  by_cases hk₀ : k = 0
  · rw [if_pos (Or.inl hk₀), e]
    subst k
    simp [show 1 ≠ d by omega] at h
    omega
  · by_cases hk₁ : k+1 = d
    · rw [if_pos (Or.inr hk₁), e]
      simp [hk₀, hk₁, show d ≠ 0 by omega, show k ≠ d by omega] at h
      omega
    · rw [if_neg (by omega)]
      simp [hk₀, hk₁, show k ≠ d by omega] at h
      omega

/-- In the plus phase any lower factor before an upper factor in the
    reference word has total degree outside the reduced window. -/
theorem cutoff_plus_forward_lower_upper_vanish {q d i j : ℕ}
    (hij : i ≤ j) (hj : j < d) :
    cutoffMap ℤ d (X^(blockResidue (q*d+1) d i)) *
      cutoffMap ℤ d (X^(d-blockResidue (q*d+1) d (j+1))) = 0 := by
  rw [cutoff_plus_residue (by omega) (by omega : i ≤ d), cutoff_plus_residue (by omega) (by omega : j+1 ≤ d)]
  exact cutoff_monomial_mul_zero (by omega)

/-- In the minus phase it is the upper-before-lower reference product
    whose degree lies outside the reduced window. -/
theorem cutoff_minus_forward_upper_lower_vanish {p d i j : ℕ}
    (hp : 1 ≤ p) (hij : i < j) (hj : j < d) :
    cutoffMap ℤ d (X^(d-blockResidue (p*d-1) d (i+1))) *
      cutoffMap ℤ d (X^(blockResidue (p*d-1) d j)) = 0 := by
  rw [cutoff_minus_residue hp (by omega) (by omega : i+1 ≤ d),
    cutoff_minus_residue hp (by omega) hj.le]
  simp only [if_neg (by omega : i+1 ≠ 0), if_neg (by omega : i+1 ≠ d),
    if_neg (by omega : j ≠ 0), if_neg (by omega : j ≠ d)]
  exact cutoff_monomial_mul_zero (by omega)

#print axioms cutoff_plus_residue
#print axioms cutoff_plus_pairs
#print axioms cutoff_minus_residue
#print axioms cutoff_minus_pairs
#print axioms cutoff_plus_forward_lower_upper_vanish
#print axioms cutoff_minus_forward_upper_lower_vanish

end

end AIMath.Markov
