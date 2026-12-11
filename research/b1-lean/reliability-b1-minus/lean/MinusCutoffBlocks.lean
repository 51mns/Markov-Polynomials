import CutoffGapSum
import Mathlib.LinearAlgebra.Matrix.Reindex

namespace AIMath.Markov

open Polynomial

noncomputable section

private abbrev P := WindowPoly

abbrev swapCutoffStates (R : Type*) [CommRing R] :=
  Matrix.reindexAlgEquiv R R (Equiv.swap (0 : Fin 2) 1)

private theorem monomial_eq_zero {w e : ℕ} (h : w ≤ e) :
    cutoffMap ℤ w (X^e) = 0 := by
  simpa using cutoff_monomial_mul_zero (R := ℤ) (f := 0) h

private theorem minus_stripE {p d : ℕ} (hp : 2 ≤ p) (hd : 2 ≤ d) :
    cutoffMap ℤ (d-1) (stripE (p*d-1) d) = 2 := by
  have h := geometricKernel_inverse_at (p*d-1) d (d-1) (by
    have hmul := Nat.mul_le_mul_right d hp
    have hpos : 1 ≤ p*d-1 := by omega
    exact (Nat.sub_le d 1).trans (by simpa using Nat.mul_le_mul_left d hpos))
  simp only [map_mul, map_sub, map_one, monomial_eq_zero (Nat.sub_le d 1), sub_zero, mul_one] at h
  rw [stripE, map_mul, map_ofNat, h, mul_one]

private theorem minus_inner_residues {p d k : ℕ} (hp : 2 ≤ p) (hk : 1 ≤ k) (hkd : k+1 < d) :
    blockResidue (p*d-1) d k = k ∧
      blockResidue (p*d-1) d (k+1) = k+1 ∧ blockPairs (p*d-1) d k = p := by
  rw [cutoff_minus_residue (by omega) (by omega) (by omega : k ≤ d),
    cutoff_minus_residue (by omega) (by omega) (by omega : k+1 ≤ d),
    cutoff_minus_pairs hp (by omega) (by omega)]
  simp [show k ≠ 0 by omega, show k ≠ d by omega, show k+1 ≠ d by omega]

/-- After swapping states and dropping the last degree of the window,
    the reference matrix has exactly one upper and one lower monomial. -/
theorem minus_internal_window_reference {p d k : ℕ} (hp : 2 ≤ p) (hk : 1 ≤ k) (hkd : k+1 < d) :
    let F := cutoffMap ℤ (d-1)
    let A := p*d-1
    swapCutoffStates _ (F.mapMatrix (residueLower A d k * residueUpper A d (k+1))) =
      !![1, 2*F (X^k); 2*F (X^(d-(k+1))), 1] := by
  dsimp only
  obtain ⟨hr, hs, hn⟩ := minus_inner_residues hp hk hkd
  have hz : cutoffMap ℤ (d-1) (X^k) * cutoffMap ℤ (d-1) (X^(d-(k+1))) = 0 :=
    cutoff_monomial_mul_zero (by omega)
  rw [residueLower, residueUpper, hr, hs]
  have hE := minus_stripE hp (show 2 ≤ d by omega)
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.reindex_apply, lowerShear, upperShear, hE, -map_pow]
  linear_combination 4*hz

/-- The truncated correction has the same monomials, multiplied by one
    linear factor. The discarded diagonal term has degree exactly d-1. -/
theorem minus_internal_window_remainder {p d k : ℕ} (hp : 2 ≤ p) (hk : 1 ≤ k) (hkd : k+1 < d) :
    let F := cutoffMap ℤ (d-1)
    let c := (↑(2*p-1 : ℕ) : P)-X
    swapCutoffStates _ (F.mapMatrix (cutoffBlockRemainder (p*d-1) d k)) =
      !![-F (p : P), F (c*X^k); F (c*X^(d-(k+1))), F (p : P)] := by
  dsimp only
  obtain ⟨hr, hs, hn⟩ := minus_inner_residues hp hk hkd
  have hz : cutoffMap ℤ (d-1) (X^k) * cutoffMap ℤ (d-1) (X^(d-(k+1))) = 0 :=
    cutoff_monomial_mul_zero (by omega)
  simp only [cutoffBlockRemainder, hr, hs, hn, map_sub]
  have e : d-k = d-(k+1)+1 := by omega
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.reindex_apply, e, pow_succ, -map_pow, mul_assoc, hz]
  all_goals ring

/-- The minus endpoint reference factors are the identity below degree d-1. -/
theorem minus_endpoint_window_reference {p d k : ℕ} (hp : 2 ≤ p) (hd : 2 ≤ d)
    (hk : k = 0 ∨ k = d-1) :
    let F := cutoffMap ℤ (d-1)
    let A := p*d-1
    swapCutoffStates _ (F.mapMatrix (residueLower A d k * residueUpper A d (k+1))) = 1 := by
  dsimp only
  have hE := minus_stripE hp hd
  have hd' : 0 < d := by omega
  rw [residueLower, residueUpper, cutoff_minus_residue (by omega) hd' (by omega),
    cutoff_minus_residue (by omega) hd' (by omega : k+1 ≤ d)]
  rcases hk with rfl | rfl
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.reindex_apply, lowerShear, upperShear,
      hE, show 1 ≠ d by omega, monomial_eq_zero (Nat.sub_le d 1), monomial_eq_zero (le_refl (d-1)), -map_pow]
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.reindex_apply, lowerShear, upperShear,
      hE, show d ≠ 0 by omega, show d-1 ≠ 0 by omega, show d-1 ≠ d by omega, show d-1+1=d by omega,
      monomial_eq_zero (Nat.sub_le d 1), monomial_eq_zero (le_refl (d-1)), -map_pow]

/-- The off-diagonal terms at the first and last blocks come from the
    finite tails, even though both reference matrices are the identity. -/
theorem minus_endpoint_window_remainder {p d : ℕ} (hp : 2 ≤ p) (hd : 2 ≤ d) :
    let F := cutoffMap ℤ (d-1)
    let A := p*d-1
    let q : P := ↑(p-1 : ℕ)
    swapCutoffStates _ (F.mapMatrix (cutoffBlockRemainder A d 0)) =
      !![-F q, -F X; -1, F q] ∧
    swapCutoffStates _ (F.mapMatrix (cutoffBlockRemainder A d (d-1))) =
      !![-F q, -1; -F X, F q] := by
  dsimp only
  have hd' : 0 < d := by omega
  have hde : d-1+1 = d := by omega
  have hdne : d-1 ≠ d := by omega
  have hd₀ : d ≠ 0 := by omega
  have he₀ : d-1 ≠ 0 := by omega
  have he₁ : 1 ≠ d := by omega
  constructor
  · simp only [cutoffBlockRemainder, cutoff_minus_residue (show 1 ≤ p by omega) hd' (Nat.zero_le d),
      cutoff_minus_residue (show 1 ≤ p by omega) hd' (show 0+1 ≤ d by omega),
      cutoff_minus_pairs hp hd hd', Nat.zero_add, Nat.one_ne_zero, if_false, he₁, true_or]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.reindex_apply, monomial_eq_zero (Nat.sub_le d 1),
        monomial_eq_zero (le_refl (d-1)), -map_pow]
  · simp only [cutoffBlockRemainder, cutoff_minus_residue (show 1 ≤ p by omega) hd' (Nat.sub_le d 1),
      block_residue_end _ hd',
      cutoff_minus_pairs hp hd (show d-1 < d by omega), he₀, hdne, hde, if_false, or_true]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.reindex_apply, show d-(d-1)=1 by omega, monomial_eq_zero (Nat.sub_le d 1),
        monomial_eq_zero (le_refl (d-1)), -map_pow]

private theorem residueBlocks_append_window (a d k n m : ℕ) :
    residueBlocks a d k (n+m) = residueBlocks a d k n * residueBlocks a d (k+n) m := by
  induction n generalizing k with
  | zero => simp [residueBlocks]
  | succ n ih =>
    rw [Nat.succ_add, residueBlocks, residueBlocks, ih, mul_assoc]
    rw [show k+1+n = k+(n+1) by omega]
    simp only [mul_assoc]

private theorem insertion_append_window (a d k n m : ℕ) :
    cutoffInsertion a d k (n+m) =
      cutoffInsertion a d k n * residueBlocks a d (k+n) m +
      residueBlocks a d k n * cutoffInsertion a d (k+n) m := by
  induction n generalizing k with
  | zero => simp [residueBlocks, cutoffInsertion]
  | succ n ih =>
    simp only [Nat.succ_add, cutoffInsertion, residueBlocks]
    rw [residueBlocks_append_window a d (k+1) n m, ih,
      show k+1+n = k+(n+1) by omega]
    noncomm_ring

private theorem minus_reference_middle {p d k n : ℕ} (hp : 2 ≤ p) (hkn : k+n ≤ d-2) :
    let F := cutoffMap ℤ (d-1)
    let A := p*d-1
    swapCutoffStates _ (F.mapMatrix (residueBlocks A d (k+1) n)) =
      windowReference (F ∘ plusUpper 1) (F ∘ plusLower (d-2) 0) k n := by
  dsimp only
  induction n generalizing k with
  | zero => simp [residueBlocks, windowReference]
  | succ n ih =>
    rw [residueBlocks, windowReference, map_mul, map_mul, minus_internal_window_reference hp (by omega)
      (by omega), ih (k := k+1) (by omega)]
    simp only [Function.comp_apply, plusUpper, plusLower, Nat.add_zero]
    rw [show d-(k+1+1) = d-2-k by omega]

private theorem minus_insertion_middle {p d k n : ℕ} (hp : 2 ≤ p) (hkn : k+n ≤ d-2) :
    let F := cutoffMap ℤ (d-1)
    let A := p*d-1
    let u := plusUpper 1
    let l := plusLower (d-2) 0
    let c := (↑(2*p-1 : ℕ) : P)-X
    swapCutoffStates _ (F.mapMatrix (cutoffInsertion A d (k+1) n)) =
      windowInsertion (F ∘ u) (F ∘ l) (fun k => F (c*u k)) (fun k => F (c*l k))
        (-F (p : P)) k n := by
  dsimp only
  induction n generalizing k with
  | zero => simp [cutoffInsertion, windowInsertion]
  | succ n ih =>
    rw [cutoffInsertion, windowInsertion, map_add, map_add, map_mul, map_mul, map_mul, map_mul]
    rw [minus_internal_window_reference hp (by omega) (by omega),
      minus_internal_window_remainder hp (by omega) (by omega),
      minus_reference_middle hp (k := k+1) (n := n) (by omega), ih (k := k+1) (by omega)]
    simp only [Function.comp_apply, plusUpper, plusLower, Nat.add_zero, neg_neg]
    rw [show d-(k+1+1) = d-2-k by omega]

/-- The minus-phase window below its final degree splits into the
    two endpoint corrections and a single interior insertion sum. -/
theorem minus_insertion_below_last {p d : ℕ} (hp : 2 ≤ p) (hd : 2 ≤ d) :
    let F := cutoffMap ℤ (d-1)
    let A := p*d-1
    let u := plusUpper 1
    let l := plusLower (d-2) 0
    let c := (↑(2*p-1 : ℕ) : P)-X
    let q : P := ↑(p-1 : ℕ)
    let M := windowReference (F ∘ u) (F ∘ l) 0 (d-2)
    let I := windowInsertion (F ∘ u) (F ∘ l) (fun k => F (c*u k)) (fun k => F (c*l k))
      (-F (p : P)) 0 (d-2)
    swapCutoffStates _ (F.mapMatrix (cutoffInsertion A d 0 d)) =
      !![-F q, -F X; -1, F q] * M + I + M * !![-F q, -1; -F X, F q] := by
  dsimp only
  have h := minus_endpoint_window_remainder hp hd
  dsimp only at h
  have hL := minus_endpoint_window_reference hp hd (k := 0) (Or.inl rfl)
  have hR := minus_endpoint_window_reference hp hd (k := d-1) (Or.inr rfl)
  dsimp only at hL hR
  simp only [map_mul] at hL hR
  have he : d = 1+((d-2)+1) := by omega
  rw [congrArg (cutoffInsertion (p*d-1) d 0) he]
  rw [insertion_append_window, insertion_append_window (p*d-1) d (0+1) (d-2) 1,
    residueBlocks_append_window (p*d-1) d (0+1) (d-2) 1]
  simp only [map_mul, map_add, Nat.zero_add]
  rw [show 1+(d-2)=d-1 by omega]
  have endpoint (k : ℕ) : residueBlocks (p*d-1) d k 1 =
      residueLower (p*d-1) d k * residueUpper (p*d-1) d (k+1) := by
    simp [residueBlocks]
  have insertion (k : ℕ) : cutoffInsertion (p*d-1) d k 1 = cutoffBlockRemainder (p*d-1) d k := by
    simp [cutoffInsertion, residueBlocks]
  rw [insertion 0, insertion (d-1), endpoint 0, endpoint (d-1)]
  simp only [map_mul]
  rw [hL, hR, h.1, h.2, minus_reference_middle hp (k := 0) (n := d-2) (by omega),
    minus_insertion_middle hp (k := 0) (n := d-2) (by omega)]
  simp only [map_mul, mul_one, one_mul, add_assoc]

#print axioms minus_internal_window_reference
#print axioms minus_internal_window_remainder
#print axioms minus_endpoint_window_reference
#print axioms minus_endpoint_window_remainder
#print axioms minus_insertion_below_last

end

end AIMath.Markov
