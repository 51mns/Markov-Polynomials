import ResidueTransfer

namespace AIMath.Markov

def occupied (x : Bool) : ℕ := if x then 1 else 0

def occupancy : List Bool → ℕ
  | [] => 0
  | x :: xs => occupied x + occupancy xs

/-- The exponent of the off-diagonal monomial at transition `j`. -/
def switchHeight (a d j : ℕ) (x y : Bool) : ℕ :=
  match x, y with
  | false, true => blockResidue a d j
  | true, false => d-blockResidue a d j
  | _, _ => 0

def pathHeight (a d j : ℕ) (x : Bool) : List Bool → ℕ
  | [] => 0
  | y :: ys => switchHeight a d (j+1) x y + pathHeight a d (j+1) y ys

private theorem residue_le (a d j : ℕ) (hd : 0 < d) : blockResidue a d j ≤ d := by
  by_cases hj : j = 0
  · simp [hj, block_residue_start]
  · exact (block_residue_interior a d j hd hj).2.le

private theorem switch_modEq (a d j : ℕ) (x y : Bool) (hd : 0 < d) (hda : d ≤ a) :
    (switchHeight a d (j+1) x y : ℤ) + (blockResidue a d j : ℤ)*occupied x ≡
      (a : ℤ)*occupied x + (blockResidue a d (j+1) : ℤ)*occupied y [ZMOD (d : ℤ)] := by
  have hrot : (blockResidue a d j : ℤ) + (blockPairs a d j : ℤ)*d =
      (a : ℤ) + blockResidue a d (j+1) := by exact_mod_cast block_rotation a d j hd hda
  cases x <;> cases y
  · simp [switchHeight, occupied]
  · simp [switchHeight, occupied]
  · simp only [switchHeight, occupied, if_true, if_false, Bool.false_eq_true, Nat.cast_one,
      Nat.cast_zero, mul_zero, mul_one, add_zero, Nat.cast_sub (residue_le a d (j+1) hd)]
    refine Int.modEq_iff_dvd.mpr ⟨(blockPairs a d j : ℤ)-1, ?_⟩
    linear_combination -hrot
  · simp only [switchHeight, occupied, if_true, Nat.cast_zero, Nat.cast_one, mul_one, zero_add]
    refine Int.modEq_iff_dvd.mpr ⟨blockPairs a d j, ?_⟩
    linear_combination -hrot

private theorem path_modEq_aux (a d j : ℕ) (x : Bool) (xs : List Bool)
    (hd : 0 < d) (hda : d ≤ a) (hj : j+xs.length+1 = d) :
    (pathHeight a d j x xs : ℤ) + (blockResidue a d j : ℤ)*occupied x ≡
      (a : ℤ)*occupancy (x :: xs) [ZMOD (d : ℤ)] := by
  induction xs generalizing j x with
  | nil =>
    have hj' : j+1 = d := by simpa using hj
    have he := switch_modEq a d j x x hd hda
    have hz : switchHeight a d (j+1) x x = 0 := by cases x <;> rfl
    rw [hz] at he
    simp only [Nat.cast_zero, zero_add, hj', block_residue_end a hd, zero_mul, add_zero] at he
    simpa only [pathHeight, occupancy, add_zero, Nat.cast_zero, zero_add] using he
  | cons y ys ih =>
    have hnext : j+1+ys.length+1 = d := by simp at hj; omega
    have hh := (switch_modEq a d j x y hd hda).add (ih (j+1) y hnext)
    apply Int.ModEq.add_right_cancel' ((blockResidue a d (j+1) : ℤ)*occupied y)
    simp only [pathHeight, occupancy, Nat.cast_add] at hh ⊢
    convert hh using 1 <;> ring

/-- A path with `m` occupied states among the `d` positions contributes only
    to heights congruent to `a*m` modulo `d`. -/
theorem path_height_modEq (a d : ℕ) (x : Bool) (xs : List Bool) (hd : 0 < d) (hda : d ≤ a)
    (hlen : xs.length+1 = d) : pathHeight a d 0 x xs ≡ a*occupancy (x :: xs) [MOD d] := by
  apply Int.natCast_modEq_iff.mp
  push_cast
  have hh := path_modEq_aux a d 0 x xs hd hda (by omega)
  rw [block_residue_start] at hh
  refine (Int.modEq_iff_dvd.mpr ⟨(occupied x : ℤ), ?_⟩).trans hh
  ring

/-- Two interior occupation numbers cannot contribute to the same residue.
    For the closed interval the only extra coincidence is the two endpoints. -/
theorem occupancy_residue_injective {a d m n : ℕ} (had : a.Coprime d) (hm : m ≤ d) (hn : n ≤ d)
    (h : a*m ≡ a*n [MOD d]) : m = n ∨ (m = 0 ∧ n = d) ∨ (m = d ∧ n = 0) := by
  have hdiv : (d : ℤ) ∣ (a : ℤ) * ((n : ℤ)-(m : ℤ)) := by
    rw [mul_sub]
    exact Int.modEq_iff_dvd.mp (by exact_mod_cast h)
  have hcop : (d : ℤ).gcd (a : ℤ) = 1 := by
    simpa using had.symm
  have hh := Int.dvd_of_dvd_mul_right_of_gcd_one hdiv hcop
  by_cases hd : d = 0
  · omega
  obtain ⟨k, hk⟩ := hh
  have hlo : -1 ≤ k := by
    by_contra! hlt
    have hh₁ : (d : ℤ)*k ≤ (d : ℤ)*(-2) := mul_le_mul_of_nonneg_left (by omega) (by positivity)
    omega
  have hhi : k ≤ 1 := by
    by_contra! hgt
    have hh₂ : (d : ℤ)*2 ≤ (d : ℤ)*k := mul_le_mul_of_nonneg_left (by omega) (by positivity)
    omega
  interval_cases k <;> simp at hk <;> omega

#print axioms path_height_modEq
#print axioms occupancy_residue_injective

end AIMath.Markov
