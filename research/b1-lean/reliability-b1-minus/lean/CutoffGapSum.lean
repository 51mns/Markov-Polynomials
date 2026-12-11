import CutoffPathSum

namespace AIMath.Markov

open Polynomial
open scoped BigOperators

noncomputable section

/-- Any triangular sum independent of the first index is a single weighted
    sum over the gap. -/
private theorem sum_by_gap {R : Type*} [AddCommMonoid R] (d : ℕ) (f : ℕ → R) :
    (∑ i ∈ Finset.range d, ∑ s ∈ Finset.range (d-1-i), f s) =
      ∑ s ∈ Finset.range d, (d-1-s) • f s := by
  have h (i : ℕ) : (Finset.range d).filter (fun s => i+s+1 < d) = Finset.range (d-1-i) := by
    ext s
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  calc
    _ = ∑ i ∈ Finset.range d, ∑ s ∈ Finset.range d, if i+s+1 < d then f s else 0 := by
      apply Finset.sum_congr rfl
      intro i _
      rw [← Finset.sum_filter, h i]
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro s _
      simp_rw [Nat.add_comm _ s, ← Finset.sum_filter, h s, Finset.sum_const, Finset.card_range]

abbrev WindowPoly := Polynomial ℤ

def plusUpper (s k : ℕ) : WindowPoly := X^(k+s)

def plusLower (d t k : ℕ) : WindowPoly := X^(d-(k+t))

private theorem plus_monomial_by_gap (d s t i r : ℕ) (ht : t ≤ 1)
    (hr : r < d-1-i) :
    plusUpper s i * plusLower d t (i+1+r) = (X : WindowPoly)^(d-(r+1+t)+s) := by
  rw [plusUpper, plusLower, ← pow_add]
  congr 1
  omega

private theorem weighted_gaps (d s t : ℕ) (ht : t ≤ 1) (w : ℕ → ℤ) :
    (∑ i ∈ Finset.range d,
      ∑ r ∈ Finset.range (d-1-i),
        C (w r)*plusUpper s i*plusLower d t (i+1+r)) =
      ∑ r ∈ Finset.range d, C ((d-1-r : ℕ) * w r)*X^(d-(r+1+t)+s) := by
  calc
    _ = ∑ i ∈ Finset.range d, ∑ r ∈ Finset.range (d-1-i), C (w r)*X^(d-(r+1+t)+s) := by
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro r hr
      rw [mul_assoc, plus_monomial_by_gap _ _ _ _ _ ht (Finset.mem_range.mp hr)]
    _ = _ := by
      rw [sum_by_gap]
      apply Finset.sum_congr rfl
      intro r _
      rw [nsmul_eq_mul, map_mul, map_natCast]
      ring

/-- The ordered-pair generating polynomial indexed by the gap. -/
theorem plus_windowPairs_gaps (d s t : ℕ) (ht : t ≤ 1) :
    windowPairs (plusUpper s) (plusLower d t) 0 d =
      ∑ r ∈ Finset.range d, C (↑(d-1-r : ℕ) : ℤ)*X^(d-(r+1+t)+s) := by
  simp only [windowPairs, windowSum, Nat.zero_add, Finset.mul_sum]
  simpa using weighted_gaps d s t ht (fun _ => 1)

/-- The signed pair sum has the same gap count, with the signed position weight. -/
theorem plus_signedPairs_gaps (d : ℕ) :
    signedPairs (plusUpper 1) (plusLower d 0) 0 d =
      ∑ r ∈ Finset.range d, C ((d-1-r : ℕ)*((d : ℤ)-2*((r : ℤ)+1)))*X^(d-(r+1)+1) := by
  simp only [signedPairs, Nat.zero_add, Finset.mul_sum]
  rw [← weighted_gaps d 1 0 (by omega) (fun r => (d : ℤ)-2*((r : ℤ)+1))]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  simp only [map_sub, map_natCast, map_one, map_mul, map_ofNat, map_add]
  ring

/-- Each exponent in an affine list is attained at a unique slot. -/
theorem coeff_window_monomials {d j k : ℕ} {e : ℕ → ℕ} (w : ℕ → ℤ)
    (hk : k < d) (he : e k = j) (huniq : ∀ i < d, e i = j → i = k) :
    (∑ i ∈ Finset.range d, C (w i) * X^(e i)).coeff j = w k := by
  rw [finset_sum_coeff, Finset.sum_eq_single_of_mem k (Finset.mem_range.mpr hk)]
  · simp [he]
  · intro i hi hn
    simp [show j ≠ e i from fun hh => hn (huniq i (Finset.mem_range.mp hi) hh.symm)]

theorem plus_windowPairs_coeff {d j s t : ℕ} (hj : 1 ≤ j) (hjd : j < d)
    (hs : s ≤ 1) (ht : t ≤ s) :
    (windowPairs (plusUpper s) (plusLower d t) 0 d).coeff j =
      (j+t-s : ℕ) := by
  rw [plus_windowPairs_gaps d s t (by omega)]
  let k := d+s-j-t-1
  have hk : k < d := by dsimp [k]; omega
  have hj' : d-(k+1+t)+s = j := by dsimp [k]; omega
  rw [finset_sum_coeff, Finset.sum_eq_single_of_mem k (Finset.mem_range.mpr hk)]
  · rw [coeff_C_mul_X_pow, if_pos hj'.symm]
    congr 1
    dsimp [k]
    omega
  · intro i hi hn
    rw [coeff_C_mul_X_pow]
    split_ifs with he
    · have h0 : d-1-i = 0 := by
        have hi' := Finset.mem_range.mp hi
        dsimp [k] at hn
        omega
      rw [h0, Nat.cast_zero]
    · rfl

theorem plus_signedPairs_coeff {d j : ℕ} (hj : 1 ≤ j) (hjd : j < d) :
    (signedPairs (plusUpper 1) (plusLower d 0) 0 d).coeff j =
      ((j : ℤ)-1)*(2*(j : ℤ)-d-2) := by
  rw [plus_signedPairs_gaps]
  let k := d-j
  have hk : k < d := by omega
  have hh : d-(k+1)+1 = j := by omega
  rw [coeff_window_monomials _ hk hh (fun i hi he => by omega)]
  have hk' : (k : ℤ) = (d : ℤ)-j := by dsimp [k]; exact Nat.cast_sub hjd.le
  have hcount : d-1-k = j-1 := by omega
  rw [hcount, Nat.cast_sub hj, hk']
  push_cast
  ring

#print axioms plus_windowPairs_coeff
#print axioms plus_signedPairs_coeff

end

end AIMath.Markov
