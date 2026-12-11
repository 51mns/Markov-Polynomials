import CutoffGapSum

namespace AIMath.Markov

open Polynomial
open scoped BigOperators

noncomputable section

private abbrev P := WindowPoly

private def plusV (q k : ℕ) : P := C (↑(2*q-1 : ℕ) : ℤ)*plusUpper 1 k-plusUpper 0 k

private def plusW (q d k : ℕ) : P := C (↑(2*q-1 : ℕ) : ℤ)*plusLower d 0 k-plusLower d 1 k

private theorem pow_zero_at_cutoff {d e : ℕ} (h : d ≤ e) :
    cutoffMap ℤ d (X^e) = 0 := by
  simpa using cutoff_monomial_mul_zero (R := ℤ) (f := 0) h

private theorem stripE_mod_width {a d : ℕ} (ha : 1 ≤ a) :
    cutoffMap ℤ d (stripE a d) = 2 := by
  have h := geometricKernel_inverse_at a d d (by
    simpa using Nat.mul_le_mul_left d ha)
  simp only [map_mul, map_sub, map_one, pow_zero_at_cutoff (le_refl d), sub_zero, mul_one] at h
  rw [stripE, map_mul, map_ofNat, h, mul_one]

private theorem plus_block_reference {q d k : ℕ} (hk : k < d) :
    let F := cutoffMap ℤ d
    let A := q*d+1
    F.mapMatrix (residueLower A d k * residueUpper A d (k+1)) =
      !![1, 2*F (plusUpper 1 k); 2*F (plusLower d 0 k), 1] := by
  dsimp only
  have hd : 0 < d := by omega
  have hu : d-(d-(k+1)) = k+1 := by omega
  have hz : cutoffMap ℤ d (plusLower d 0 k) * cutoffMap ℤ d (plusUpper 1 k) = 0 := by
    unfold plusLower plusUpper
    exact cutoff_monomial_mul_zero (by omega)
  rw [residueLower, residueUpper, cutoff_plus_residue hd hk.le, cutoff_plus_residue hd (by omega), hu]
  have hE := stripE_mod_width (a := q*d+1) (d := d) (by omega)
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [lowerShear, upperShear, hE, plusLower, plusUpper, -map_pow]
  simp only [plusLower, plusUpper, Nat.add_zero] at hz
  linear_combination 4*hz

private theorem plus_block_correction {q d k : ℕ} (hq : 1 ≤ q) (hk : k < d) :
    let F := cutoffMap ℤ d
    F.mapMatrix (cutoffBlockRemainder (q*d+1) d k) =
      !![F (q : P), F (plusV q k); F (plusW q d k), -F (q : P)] := by
  dsimp only
  have hd : 0 < d := by omega
  have hu : d-(d-(k+1)) = k+1 := by omega
  have hv : d-(d-k) = k := by omega
  have hz : cutoffMap ℤ d (X^(d-k)) * cutoffMap ℤ d (X^(k+1)) = 0 :=
    cutoff_monomial_mul_zero (by omega)
  simp only [cutoffBlockRemainder, cutoff_plus_residue hd hk.le, cutoff_plus_residue hd (by omega : k+1 ≤ d),
    cutoff_plus_pairs hq hd hk, hu, hv, map_sub]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [plusV, plusW, plusUpper, plusLower, map_ofNat, -map_pow, mul_assoc, hz]

private theorem plus_reference_map {q d k n : ℕ} (hk : k+n ≤ d) :
    let F := cutoffMap ℤ d
    F.mapMatrix (residueBlocks (q*d+1) d k n) =
      windowReference (F ∘ plusUpper 1) (F ∘ plusLower d 0) k n := by
  dsimp only
  induction n generalizing k with
  | zero => simp [residueBlocks, windowReference]
  | succ n ih =>
    rw [residueBlocks, windowReference, map_mul, plus_block_reference (by omega), ih (by omega)]
    rfl

private theorem plus_insertion_map {q d k n : ℕ} (hq : 1 ≤ q) (hk : k+n ≤ d) :
    let F := cutoffMap ℤ d
    F.mapMatrix (cutoffInsertion (q*d+1) d k n) =
      windowInsertion (F ∘ plusUpper 1) (F ∘ plusLower d 0)
        (F ∘ plusV q) (F ∘ plusW q d) q k n := by
  dsimp only
  induction n generalizing k with
  | zero => simp [cutoffInsertion, windowInsertion]
  | succ n ih =>
    rw [cutoffInsertion, windowInsertion, map_add, map_mul, map_mul,
      plus_block_correction hq (by omega), plus_block_reference (by omega),
      plus_reference_map (q := q) (d := d) (k := k+1) (n := n) (by omega), ih (by omega)]
    rfl

private theorem plus_annihilate (q d : ℕ) :
    let F := cutoffMap ℤ d
    ∀ i j, i < j → j < d →
      F (plusLower d 0 i)*F (plusUpper 1 j) = 0 ∧
      F (plusW q d i)*F (plusUpper 1 j) = 0 ∧
      F (plusLower d 0 i)*F (plusV q j) = 0 := by
  dsimp only
  intro i j hij hj
  have h₁ : cutoffMap ℤ d (X^(d-i))*cutoffMap ℤ d (X^(j+1)) = 0 :=
    cutoff_monomial_mul_zero (by omega)
  have h₂ : cutoffMap ℤ d (X^(d-(i+1)))*cutoffMap ℤ d (X^(j+1)) = 0 :=
    cutoff_monomial_mul_zero (by omega)
  have h₃ : cutoffMap ℤ d (X^(d-i))*cutoffMap ℤ d (X^j) = 0 :=
    cutoff_monomial_mul_zero (by omega)
  simp only [plusV, plusW, plusUpper, plusLower, Nat.add_zero, map_sub, map_mul,
    sub_mul, mul_sub, mul_assoc, mul_left_comm _ (cutoffMap ℤ d (C _)), h₁, h₂, h₃, mul_zero, sub_self, true_and]

private def plusInsertionPoly (q d : ℕ) : P :=
  4*(q : P)*signedPairs (plusUpper 1) (plusLower d 0) 0 d +
    2*(windowPairs (plusV q) (plusLower d 0) 0 d+
      windowPairs (plusUpper 1) (plusW q d) 0 d) +
    2*(q : P)*(windowSigned (plusLower d 0) 0 d-windowSigned (plusUpper 1) 0 d) +
    windowSum (plusV q) 0 d+windowSum (plusW q d) 0 d

private theorem insertion_entry_algebra {R : Type*} [CommRing R]
    (d q pairs pair₁ pair₂ su sl v w : R) :
    (d*q+4*q*pairs+2*(pair₁+pair₂)) + (2*q*(-su)+v) +
      (2*q*sl+w) + (-d*q) =
      4*q*pairs+2*(pair₁+pair₂)+2*q*(sl-su)+v+w := by ring

private theorem plus_insertion_scalar {q d : ℕ} (hq : 1 ≤ q) :
    cutoffMap ℤ d (sandwich (cutoffInsertion (q*d+1) d 0 d)) =
      cutoffMap ℤ d (plusInsertionPoly q d) := by
  have h := (plus_insertion_map hq (k := 0) (n := d) (by omega)).trans
    (windowInsertion_eq (fun i j _ hij hj => plus_annihilate q d i j hij (by omega)))
  have e (i j : Fin 2) := congrArg (fun M => M i j) h
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply] at e
  rw [sandwich_entry_sum, map_add, map_add, map_add, e 0 0, e 0 1, e 1 0, e 1 1]
  simp only [plusInsertionPoly, map_windowSum, map_windowSigned, map_windowPairs, map_signedPairs,
    map_add, map_sub, map_mul, map_ofNat, map_natCast]
  let F := cutoffMap ℤ d
  simpa only [map_natCast] using insertion_entry_algebra (F (d : P)) (F (q : P))
    (signedPairs (F ∘ plusUpper 1) (F ∘ plusLower d 0) 0 d)
    (windowPairs (F ∘ plusV q) (F ∘ plusLower d 0) 0 d)
    (windowPairs (F ∘ plusUpper 1) (F ∘ plusW q d) 0 d)
    (windowSigned (F ∘ plusUpper 1) 0 d) (windowSigned (F ∘ plusLower d 0) 0 d)
    (windowSum (F ∘ plusV q) 0 d) (windowSum (F ∘ plusW q d) 0 d)

private theorem plus_signed_single_coeff {d j : ℕ} (hj : 0 < j) (hjd : j < d) :
    (windowSigned (plusLower d 0) 0 d).coeff j = 2*(j : ℤ)-d-1 ∧
    (windowSigned (plusUpper 1) 0 d).coeff j = - (2*(j : ℤ)-d-1) := by
  have he (i : ℕ) : (d : P)-1-2*(i : P) = C ((d : ℤ)-1-2*(i : ℤ)) := by simp
  constructor
  · simp only [windowSigned, he, Nat.zero_add, plusLower, Nat.add_zero]
    rw [coeff_window_monomials (e := fun i => d-i) _ (k := d-j) (by omega) (by dsimp; omega)
      (fun i hi hh => by dsimp at hh; omega), Nat.cast_sub hjd.le]
    ring
  · simp only [windowSigned, he, Nat.zero_add, plusUpper]
    rw [coeff_window_monomials (e := fun i => i+1) _ (k := j-1) (by omega) (by dsimp; omega)
      (fun i hi hh => by dsimp at hh; omega), Nat.cast_sub hj]
    ring

private theorem plus_single_coeff {d j s : ℕ} (hj : 0 < j) (hjd : j < d) (hs : s ≤ 1) :
    (windowSum (plusUpper s) 0 d).coeff j = 1 ∧
    (windowSum (plusLower d s) 0 d).coeff j = 1 := by
  constructor
  · simp only [windowSum, Nat.zero_add, plusUpper]
    simpa only [C_1, one_mul] using coeff_window_monomials (e := fun i => i+s)
      (fun _ => 1) (k := j-s) (by omega) (by dsimp; omega) (fun i hi hh => by dsimp at hh; omega)
  · simp only [windowSum, Nat.zero_add, plusLower]
    simpa only [C_1, one_mul] using coeff_window_monomials (e := fun i => d-(i+s))
      (fun _ => 1) (k := d-j-s) (by omega) (by dsimp; omega) (fun i hi hh => by dsimp at hh; omega)

private theorem windowSum_linear (c : P) (u v : ℕ → P) (d : ℕ) :
    windowSum (fun k => c*u k-v k) 0 d = c*windowSum u 0 d-windowSum v 0 d := by
  simp only [windowSum, Finset.mul_sum, Finset.sum_sub_distrib]

private theorem windowPairs_linear_left (c : P) (u v w : ℕ → P) (d : ℕ) :
    windowPairs (fun k => c*u k-v k) w 0 d =
      c*windowPairs u w 0 d-windowPairs v w 0 d := by
  simp only [windowPairs, sub_mul, mul_assoc, Finset.mul_sum, Finset.sum_sub_distrib]

private theorem windowPairs_linear_right (c : P) (u v w : ℕ → P) (d : ℕ) :
    windowPairs u (fun k => c*v k-w k) 0 d =
      c*windowPairs u v 0 d-windowPairs u w 0 d := by
  simp only [windowPairs, windowSum, mul_sub, Finset.mul_sum, Finset.sum_sub_distrib,
    mul_left_comm]

/-- Scalar cutoff correction in the plus phase, at every positive degree
    in the first window. -/
theorem cutoff_plus_scalar {q d j : ℕ} (hq : 1 ≤ q) (hj : 1 ≤ j) (hjd : j < d) :
    (sandwich (cutoffInsertion (q*d+1) d 0 d)).coeff j =
      4*(j : ℤ)*((2*(j : ℤ)-d)*(q : ℤ)-2) := by
  rw [coeff_eq_of_cutoff_eq hjd (plus_insertion_scalar hq)]
  have hsingle s (hs : s ≤ 1) := plus_single_coeff (d := d) (j := j) hj hjd hs
  obtain ⟨hl, hu⟩ := plus_signed_single_coeff hj hjd
  unfold plusInsertionPoly plusV plusW
  rw [windowPairs_linear_left, windowPairs_linear_right, windowSum_linear, windowSum_linear]
  have he₁ := plus_windowPairs_coeff hj hjd (s := 1) (t := 0) (by omega) (by omega)
  have he₂ := plus_windowPairs_coeff hj hjd (s := 0) (t := 0) (by omega) (by omega)
  have he₃ := plus_windowPairs_coeff hj hjd (s := 1) (t := 1) (by omega) (by omega)
  change _ = _
  rw [show (4 : P)*(q : P) = C (4*(q : ℤ)) by simp, show (2 : P)*(q : P) = C (2*(q : ℤ)) by simp,
    show (2 : P) = C (2 : ℤ) by simp]
  simp only [coeff_add, coeff_sub, coeff_C_mul, plus_signedPairs_coeff hj hjd, hl, hu, he₁, he₂, he₃,
    (hsingle 0 (by omega)).1, (hsingle 0 (by omega)).2,
    (hsingle 1 (by omega)).1, (hsingle 1 (by omega)).2, Nat.add_zero, Nat.sub_zero, Nat.add_sub_cancel]
  rw [Nat.cast_sub hj, Nat.cast_sub (by omega : 1 ≤ 2*q)]
  push_cast
  ring

/-- The scalar formula gives the exact correction to the full transfer
    polynomial at the positive heights of its first window. -/
theorem christoffel_plus_cutoff_correction {q d j : ℕ} (hq : 1 ≤ q) (hd : 2 ≤ d)
    (hj : 1 ≤ j) (hjd : j < d) :
    (christoffelCutoffCorrection (q*d+1) d).coeff (q*d+1+j) =
      4*(j : ℤ)*((2*(j : ℤ)-d)*(q : ℤ)-2) := by
  rw [christoffel_cutoff_explicit_insertion hd (by nlinarith) hjd]
  exact cutoff_plus_scalar hq hj hjd

#print axioms cutoff_plus_scalar
#print axioms christoffel_plus_cutoff_correction

end

end AIMath.Markov
