import BlockOrderCorrection
import CutoffVertex

namespace AIMath.Markov

open Polynomial

noncomputable section

private abbrev P := Polynomial ℤ

/-- The explicit matrix inserted at a Christoffel block, with the common
    degree-`a` monomial removed. -/
def cutoffBlockRemainder (a d k : ℕ) : PolynomialTransfer :=
  let r := blockResidue a d k
  let s := blockResidue a d (k+1)
  let n := blockPairs a d k
  let l : P := X^r
  let u : P := X^(d-s)
  !![(n : P), (↑(2*n-1 : ℕ) : P)*u; (↑(2*n-1 : ℕ) : P)*l,
      -(n : P)+(↑(4*(n-1) : ℕ) : P)*l*u] - !![0, X^(d-r); X^s, 0]

private theorem cutoffBlockRemainder_scaled {a d k : ℕ} (hd : 2 ≤ d) (hda : d < a) :
    let F := cutoffMap ℤ (a+d)
    F.mapMatrix (alternatingPolynomialProduct a d (blockResidue a d k) (blockPairs a d k) -
      residueLower a d k * residueUpper a d (k+1)) =
      F.mapMatrix ((X^a : P) • cutoffBlockRemainder a d k) := by
  dsimp only
  rw [christoffel_block_cutoff_closed hd hda, cutoffBlockRemainder, smul_sub]
  congr 2
  ext i j
  have h := strip_residue_le a d k (by omega)
  have h' : a+d-blockResidue a d k = a+(d-blockResidue a d k) := by omega
  fin_cases i <;> fin_cases j <;> simp [Matrix.smul_apply, h', pow_add]

/-- The ordered insertion sum in the first window with its common monomial
    removed. The unmodified factors keep the geometric reference order. -/
def cutoffInsertion (a d k : ℕ) : ℕ → PolynomialTransfer
  | 0 => 0
  | n+1 => cutoffBlockRemainder a d k * residueBlocks a d (k+1) n +
      (residueLower a d k * residueUpper a d (k+1)) * cutoffInsertion a d (k+1) n

private theorem second_product (a d k n : ℕ) :
    ((christoffelBlockPairs a d k n).map Prod.snd).prod = residueBlocks a d k n := by
  induction n generalizing k with
  | zero => rfl
  | succ n ih =>
    have hs := ih (k+1)
    simp only [christoffelBlockPairs, List.range'_succ, List.map_cons, List.prod_cons] at hs ⊢
    rw [residueBlocks, hs]

private theorem cutoffInsertion_eq {a d : ℕ} (hd : 2 ≤ d) (hda : d < a) (k n : ℕ) :
    (cutoffMap ℤ (a+d)).mapMatrix (firstCutoffCorrection (christoffelBlockPairs a d k n)) =
      (cutoffMap ℤ (a+d)).mapMatrix ((X^a : P) • cutoffInsertion a d k n) := by
  induction n generalizing k with
  | zero => simp [christoffelBlockPairs, firstCutoffCorrection, cutoffInsertion]
  | succ n ih =>
    have hm := cutoffBlockRemainder_scaled (k := k) hd hda
    dsimp only at hm
    have hl : christoffelBlockPairs a d k (n+1) =
        (alternatingPolynomialProduct a d (blockResidue a d k) (blockPairs a d k),
          residueLower a d k * residueUpper a d (k+1)) :: christoffelBlockPairs a d (k+1) n := by
      simp only [christoffelBlockPairs, List.range'_succ, List.map_cons]
    rw [hl, firstCutoffCorrection, second_product, cutoffInsertion, smul_add, ← smul_mul_assoc,
      ← mul_smul_comm, map_add, map_add, map_mul, hm, map_mul, ih]
    simp only [map_mul]

theorem sandwich_entry_sum (A : PolynomialTransfer) :
    sandwich A = A 0 0 + A 0 1 + A 1 0 + A 1 1 := by
  simp [sandwich, Matrix.mul_apply, Fin.sum_univ_two, Matrix.vecMul, dotProduct]
  abel

/-- The correction at each height in the first window is a coefficient
    of the explicit insertion sum at the corresponding reduced height. -/
theorem christoffel_cutoff_explicit_insertion {a d j : ℕ} (hd : 2 ≤ d)
    (hda : d < a) (hj : j < d) :
    (christoffelCutoffCorrection a d).coeff (a+j) =
      (sandwich (cutoffInsertion a d 0 d)).coeff j := by
  have e := cutoffInsertion_eq hd hda 0 d
  have h : cutoffMap ℤ (a+d) (christoffelCutoffCorrection a d) =
      cutoffMap ℤ (a+d) (X^a * sandwich (cutoffInsertion a d 0 d)) := by
    simp only [christoffelCutoffCorrection, sandwich_entry_sum, map_add, mul_add, map_mul]
    have hentry (i j : Fin 2) :=
      congrArg (fun (M : Matrix (Fin 2) (Fin 2) _) => M i j) e
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.smul_apply,
      smul_eq_mul, map_mul] at hentry
    rw [hentry 0 0, hentry 0 1, hentry 1 0, hentry 1 1]
  rw [coeff_eq_of_cutoff_eq (by omega : a+j < a+d) h, Nat.add_comm a j, coeff_X_pow_mul]

private def zconst : P →+* ℤ := constantCoeff

private theorem const_monomial (k : ℕ) :
    zconst (X^k) = if k = 0 then 1 else 0 := by
  by_cases h : k = 0
  · simp [zconst, h]
  · simp [zconst, h, Ne.symm h]

private theorem geometric_block_constant {a d k : ℕ} (had : a.Coprime d)
    (hk : k < d) :
    zconst.mapMatrix (residueLower a d k * residueUpper a d (k+1)) = 1 := by
  have hr := block_residue_pos (by omega) had hk
  have hs := (block_residue_interior a d (k+1) (by omega) (by omega)).2
  have he : 0 < d-blockResidue a d (k+1) := by omega
  rw [map_mul, residueLower, residueUpper]
  have hl : zconst.mapMatrix (lowerShear (stripE a d * X^(blockResidue a d k))) = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [lowerShear, const_monomial, hr.ne', -map_pow]
  have hu : zconst.mapMatrix (upperShear (stripE a d * X^(d-blockResidue a d (k+1)))) = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [upperShear, const_monomial, he.ne', -map_pow]
  rw [hl, hu, mul_one]

private theorem geometric_blocks_constant {a d : ℕ} (had : a.Coprime d) (k n : ℕ)
    (hk : k+n ≤ d) : zconst.mapMatrix (residueBlocks a d k n) = 1 := by
  induction n generalizing k with
  | zero => simp [residueBlocks]
  | succ n ih =>
    rw [residueBlocks, map_mul, geometric_block_constant had (by omega), ih _ (by omega), one_mul]

private theorem insertion_constant {a d : ℕ} (had : a.Coprime d) (k n : ℕ)
    (hk : k+n ≤ d) :
    zconst.mapMatrix (cutoffInsertion a d k n) =
      ∑ j ∈ Finset.range n, zconst.mapMatrix (cutoffBlockRemainder a d (k+j)) := by
  induction n generalizing k with
  | zero => simp [cutoffInsertion]
  | succ n ih =>
    rw [cutoffInsertion, map_add, map_mul, map_mul, geometric_blocks_constant had _ _ (by omega),
      geometric_block_constant had (by omega), mul_one, one_mul, ih _ (by omega),
      Finset.sum_range_succ']
    rw [add_comm]
    simp only [Nat.add_zero, Nat.add_right_comm k, Nat.add_assoc]

private def entrySum : Matrix (Fin 2) (Fin 2) ℤ →+ ℤ where
  toFun A := A 0 0 + A 0 1 + A 1 0 + A 1 1
  map_zero' := by simp
  map_add' A B := by simp only [Matrix.add_apply]; abel

private theorem cutoffBlockRemainder_constant_sum {a d k : ℕ} (had : a.Coprime d)
    (hk : k < d) :
    entrySum (zconst.mapMatrix (cutoffBlockRemainder a d k)) =
      -(if k = 0 then 1 else 0) - (if k+1 = d then 1 else 0) := by
  have hr := block_residue_pos (by omega) had hk
  have hs := (block_residue_interior a d (k+1) (by omega) (by omega)).2
  have he : 0 < d-blockResidue a d (k+1) := by omega
  have e₁ : d-blockResidue a d k = 0 ↔ k = 0 := by
    constructor
    · intro h
      by_contra! hn
      have e := (block_residue_interior a d k (by omega) hn).2
      omega
    · rintro rfl
      rw [block_residue_start, Nat.sub_self]
  have e₂ : blockResidue a d (k+1) = 0 ↔ k+1 = d := by
    constructor
    · intro h
      by_contra! hn
      have e := block_residue_pos (by omega) had (show k+1 < d by omega)
      omega
    · intro h
      rw [h, block_residue_end _ (by omega)]
  simp [entrySum, cutoffBlockRemainder, const_monomial, hr.ne', he.ne', e₁, e₂, -map_pow,
    sub_eq_add_neg]
  abel

/-- At height exactly `a`, all ordered contributions have cancelling diagonal
    entries. The two finite tails contribute `-1` each. -/
theorem christoffel_cutoff_constant {a d : ℕ} (hd : 2 ≤ d) (hda : d < a)
    (had : a.Coprime d) : (christoffelCutoffCorrection a d).coeff a = -2 := by
  have he := christoffel_cutoff_explicit_insertion hd hda (j := 0) (by omega)
  rw [Nat.add_zero] at he
  rw [he]
  change constantCoeff (sandwich (cutoffInsertion a d 0 d)) = -2
  have hsum : constantCoeff (sandwich (cutoffInsertion a d 0 d)) =
      entrySum (zconst.mapMatrix (cutoffInsertion a d 0 d)) := by
    simp [zconst, sandwich_entry_sum, entrySum]
  rw [hsum, insertion_constant had _ _ (by omega), map_sum]
  simp only [Nat.zero_add]
  rw [Finset.sum_congr rfl (fun k hk => cutoffBlockRemainder_constant_sum had (Finset.mem_range.mp hk))]
  rw [Finset.sum_sub_distrib, Finset.sum_neg_distrib]
  have h₁ : (∑ k ∈ Finset.range d, if k = 0 then (1 : ℤ) else 0) = 1 := by
    rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr (by omega))]
    · simp
    · intro k _ h
      simp [h]
  have h₂ : (∑ k ∈ Finset.range d, if k + 1 = d then (1 : ℤ) else 0) = 1 := by
    rw [Finset.sum_eq_single_of_mem (d-1) (Finset.mem_range.mpr (by omega))]
    · rw [if_pos (by omega)]
    · intro k _ h
      rw [if_neg (by omega)]
  rw [h₁, h₂]
  norm_num

/-- The exact bivariate upper-neighbor coefficient at the first cutoff, after
    removing the separate axis coefficient at the same height. -/
theorem christoffel_coeff_at_cutoff_closed {a b : ℕ} (hab : a.Coprime b)
    (hd : 2 ≤ b-a) (h₂ : b < a+a) :
    cohnUV (christoffelInternal a b) (a,1) = rationalBandCoeff a (b-a) a - ((a : ℤ)+1) := by
  have had := (Nat.coprime_sub_self_right (show a ≤ b by omega)).mpr hab
  rw [christoffel_coeff_at_cutoff_rational hab hd h₂,
    christoffel_cutoff_constant hd (by omega) had]
  ring

#print axioms christoffel_cutoff_constant
#print axioms christoffel_coeff_at_cutoff_closed

#print axioms christoffel_cutoff_explicit_insertion

end

end AIMath.Markov
