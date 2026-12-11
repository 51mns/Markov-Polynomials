import MinusCutoffBlocks
import CutoffComparison

namespace AIMath.Markov

open Polynomial

noncomputable section

private abbrev P := WindowPoly

private def sums (n : ℕ) : P :=
  windowSum (plusUpper 1) 0 n + windowSum (plusLower n 0) 0 n

private def jumps (n : ℕ) : P :=
  windowSigned (plusLower n 0) 0 n - windowSigned (plusUpper 1) 0 n

private def pairs (n : ℕ) : P :=
  windowPairs (plusUpper 1) (plusLower n 0) 0 n

private def signed (n : ℕ) : P :=
  signedPairs (plusUpper 1) (plusLower n 0) 0 n

def minusInsertionInteriorPoly (p n : ℕ) : P :=
  C (-4*(p : ℤ))*signed n + C (-2*(p : ℤ))*jumps n -
    C 4*pairs n + C (2*(p : ℤ)-3)*sums n - C 2 -
    X*(C 4*pairs n + C 3*sums n + C 2)

private theorem sums_coeff {n j : ℕ} (hj : 1 ≤ j) (hjn : j ≤ n) : (sums n).coeff j = 2 := by
  simp only [sums, coeff_add, windowSum, Nat.zero_add, plusLower, Nat.add_zero, plusUpper]
  have e₁ := coeff_window_monomials (e := fun i => i+1) (fun _ => 1) (k := j-1)
    (by omega : j-1 < n) (by dsimp; omega : (fun i => i+1) (j-1) = j)
    (fun i hi hh => by dsimp at hh; omega)
  have e₂ := coeff_window_monomials (e := fun i => n-i) (fun _ => 1) (k := n-j)
    (by omega : n-j < n) (by dsimp; omega : (fun i => n-i) (n-j) = j)
    (fun i hi hh => by dsimp at hh; omega)
  simp only [C_1, one_mul] at e₁ e₂
  rw [e₁, e₂]
  norm_num

private theorem sums_const (n : ℕ) : (sums n).coeff 0 = 0 := by
  simp only [sums, coeff_add, windowSum, Nat.zero_add, plusLower, Nat.add_zero, plusUpper,
    finset_sum_coeff, coeff_X_pow]
  have e₁ : (∑ i ∈ Finset.range n, if 0 = i+1 then (1 : ℤ) else 0) = 0 :=
    Finset.sum_eq_zero (fun i _ => if_neg (by omega))
  have e₂ : (∑ i ∈ Finset.range n, if 0 = n-i then (1 : ℤ) else 0) = 0 :=
    Finset.sum_eq_zero (fun i hi => if_neg (by have := Finset.mem_range.mp hi; omega))
  rw [e₁, e₂, add_zero]

private theorem jumps_coeff {n j : ℕ} (hj : 1 ≤ j) (hjn : j ≤ n) :
    (jumps n).coeff j = 2*(2*(j : ℤ)-n-1) := by
  have he (i : ℕ) : (n : P)-1-2*(i : P) = C ((n : ℤ)-1-2*(i : ℤ)) := by simp
  simp only [jumps, coeff_sub, windowSigned, he, Nat.zero_add, plusLower, Nat.add_zero, plusUpper]
  rw [coeff_window_monomials (e := fun i => n-i) _ (k := n-j) (by omega) (by dsimp; omega)
    (fun i hi hh => by dsimp at hh; omega), Nat.cast_sub hjn]
  rw [coeff_window_monomials (e := fun i => i+1) _ (k := j-1) (by omega) (by dsimp; omega)
    (fun i hi hh => by dsimp at hh; omega), Nat.cast_sub hj]
  ring

private theorem pairs_coeff {n j : ℕ} (hj : 1 ≤ j) (hjn : j ≤ n) :
    (pairs n).coeff j = (j : ℤ)-1 := by
  rw [pairs, plus_windowPairs_gaps _ _ _ (by omega)]
  simp only [Nat.add_zero]
  let k := n-j
  have hk : k < n := by omega
  have hh : n-(k+1)+1 = j := by omega
  rw [coeff_window_monomials _ hk hh (fun i hi he => by omega)]
  have hcount : n-1-k = j-1 := by omega
  rw [hcount, Nat.cast_sub hj, Nat.cast_one]

private theorem pairs_const (n : ℕ) : (pairs n).coeff 0 = 0 := by
  rw [pairs, plus_windowPairs_gaps _ _ _ (by omega), finset_sum_coeff]
  apply Finset.sum_eq_zero
  intro i hi
  rw [coeff_C_mul_X_pow]
  exact if_neg (by omega)

private theorem signed_coeff {n j : ℕ} (hj : 1 ≤ j) (hjn : j ≤ n) :
    (signed n).coeff j = ((j : ℤ)-1)*(2*(j : ℤ)-n-2) := by
  rw [signed, plus_signedPairs_gaps]
  let k := n-j
  have hk : k < n := by omega
  have hh : n-(k+1)+1 = j := by omega
  rw [coeff_window_monomials _ hk hh (fun i hi he => by omega)]
  have hk' : (k : ℤ) = (n : ℤ)-j := Nat.cast_sub hjn
  have hcount : n-1-k = j-1 := by omega
  rw [hcount, Nat.cast_sub hj, hk']
  push_cast
  ring

/-- Below the last degree the path-sum polynomial has the claimed
    scalar coefficients, with n equal to the number of internal blocks. -/
theorem minus_insertion_interior_poly_coeff {p n j : ℕ} (hj : 1 ≤ j) (hjn : j ≤ n) :
    (minusInsertionInteriorPoly p n).coeff j =
      4*(j : ℤ)*(((n : ℤ)+2-2*(j : ℤ))*(p : ℤ)-2) := by
  have htail : (X*(C 4*pairs n + C 3*sums n + C 2)).coeff j = 4*(j : ℤ)-2 := by
    cases j with
    | zero => omega
    | succ j =>
      rw [coeff_X_mul]
      cases j with
      | zero => simp [pairs_const, sums_const]
      | succ j =>
        simp [coeff_add, pairs_coeff (by omega : 1 ≤ j+1) (by omega : j+1 ≤ n),
          sums_coeff (by omega : 1 ≤ j+1) (by omega : j+1 ≤ n)]
        ring
  simp only [minusInsertionInteriorPoly, coeff_add, coeff_sub, coeff_C_mul,
    signed_coeff hj hjn, jumps_coeff hj hjn, pairs_coeff hj hjn, sums_coeff hj hjn, htail,
    coeff_C, if_neg (show j ≠ 0 by omega), sub_zero]
  ring

private def addEntries {R : Type*} [Add R] (M : Matrix (Fin 2) (Fin 2) R) : R :=
  M 0 0 + M 0 1 + M 1 0 + M 1 1

private theorem addEntries_swap_map (d : ℕ) (M : PolynomialTransfer) :
    addEntries (swapCutoffStates _ ((cutoffMap ℤ d).mapMatrix M)) =
      cutoffMap ℤ d (sandwich M) := by
  simp [addEntries, sandwich_entry_sum, Matrix.reindex_apply]
  abel

private theorem sum_scale {R : Type*} [CommRing R] (c : R) (u : ℕ → R) (n : ℕ) :
    windowSum (fun k => c*u k) 0 n = c*windowSum u 0 n := by
  simp only [windowSum, Finset.mul_sum]

private theorem pairs_scale_left {R : Type*} [CommRing R] (c : R) (u l : ℕ → R) (n : ℕ) :
    windowPairs (fun k => c*u k) l 0 n = c*windowPairs u l 0 n := by
  simp only [windowPairs, Finset.mul_sum, mul_assoc]

private theorem pairs_scale_right {R : Type*} [CommRing R] (c : R) (u l : ℕ → R) (n : ℕ) :
    windowPairs u (fun k => c*l k) 0 n = c*windowPairs u l 0 n := by
  simp only [windowPairs, windowSum, Finset.mul_sum, mul_left_comm]

private theorem interior_entry_formula {R : Type*} [CommRing R]
    (p x n u l ul sul su sl : R) :
    let q := p-1
    let c := 2*p-1-x
    let M : Matrix (Fin 2) (Fin 2) R := !![1+4*ul, 2*u; 2*l, 1]
    let I : Matrix (Fin 2) (Fin 2) R :=
      !![n*(-p)+4*(-p)*sul+2*(c*ul+c*ul), 2*(-p)*(-su)+c*u;
        2*(-p)*sl+c*l, -n*(-p)]
    addEntries (!![-q, -x; -1, q] * M + I + M * !![-q, -1; -x, q]) =
      (-4*p)*sul + (-2*p)*(sl-su) - 4*ul + (2*p-3)*(u+l)-2 -
          x*(4*ul+3*(u+l)+2) := by
  dsimp only
  simp [addEntries]
  ring

private theorem minus_insertion_poly_eq {p d : ℕ} (hp : 2 ≤ p) (hd : 2 ≤ d) :
    cutoffMap ℤ (d-1) (sandwich (cutoffInsertion (p*d-1) d 0 d)) =
      cutoffMap ℤ (d-1) (minusInsertionInteriorPoly p (d-2)) := by
  let F := cutoffMap ℤ (d-1)
  let n := d-2
  let u := F ∘ plusUpper 1
  let l := F ∘ plusLower n 0
  let c := F ((↑(2*p-1 : ℕ) : P)-X)
  have hann {i j : ℕ} (hij : i < j) (hj : j < n) : l i*u j = 0 := by
    dsimp only [l, u, Function.comp_apply, plusLower, plusUpper, Nat.add_zero]
    exact cutoff_monomial_mul_zero (by omega)
  have hann' (i j : ℕ) (_ : 0 ≤ i) (hij : i < j) (hj : j < 0+n) :
      l i*u j = 0 ∧ (c*l i)*u j = 0 ∧ l i*(c*u j) = 0 := by
    have e := hann hij (by omega)
    simp only [mul_assoc, mul_left_comm (l i), e, mul_zero, true_and]
  have e := congrArg addEntries (minus_insertion_below_last hp hd)
  simp only [map_mul] at e
  change _ = addEntries (!![-F (↑(p-1 : ℕ) : P), -F X; -1, F (↑(p-1 : ℕ) : P)] *
        windowReference u l 0 n +
      windowInsertion u l (fun k => c*u k) (fun k => c*l k) (-F (p : P)) 0 n +
      windowReference u l 0 n * !![-F (↑(p-1 : ℕ) : P), -1; -F X, F (↑(p-1 : ℕ) : P)]) at e
  rw [addEntries_swap_map, windowReference_eq (fun i j _ h₁ h₂ => hann h₁ (by omega)),
    windowInsertion_eq hann'] at e
  simp only [sum_scale, pairs_scale_left, pairs_scale_right] at e
  have hq : F (↑(p-1 : ℕ) : P) = F (p : P)-1 := by
    simp only [map_natCast, Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one, map_sub, map_one]
  have hc : c = 2*F (p : P)-1-F X := by
    dsimp only [c]
    simp only [map_sub, map_natCast, Nat.cast_sub (by omega : 1 ≤ 2*p),
      Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one, map_mul, map_ofNat, map_one]
  rw [e, hq, hc, interior_entry_formula (F (p : P)) (F X) (n : _)
    (windowSum u 0 n) (windowSum l 0 n) (windowPairs u l 0 n) (signedPairs u l 0 n)
    (windowSigned u 0 n) (windowSigned l 0 n)]
  have e₄ : (cutoffMap ℤ (d-1)) (C (-4)) = -4 := by
    rw [map_neg]
    norm_num
    exact map_ofNat _ _
  have e₂ : (cutoffMap ℤ (d-1)) (C (-2)) = -2 := by
    rw [map_neg]
    norm_num
    exact map_ofNat _ _
  rw [minusInsertionInteriorPoly]
  simp only [pairs, signed, sums, jumps, map_mul, map_add, map_sub,
    map_windowSum, map_windowPairs, map_signedPairs, map_windowSigned, e₂, e₄,
    map_ofNat, map_natCast]
  simp [F, n, u, l]

/-- The exact negative-phase scalar correction at all positive degrees
    strictly below the last degree of the first window. -/
theorem cutoff_minus_scalar_below_last {p d j : ℕ} (hp : 2 ≤ p) (hj : 1 ≤ j) (hjd : j+1 < d) :
    (sandwich (cutoffInsertion (p*d-1) d 0 d)).coeff j =
      4*(j : ℤ)*(((d : ℤ)-2*(j : ℤ))*(p : ℤ)-2) := by
  rw [coeff_eq_of_cutoff_eq (by omega) (minus_insertion_poly_eq hp (by omega)),
    minus_insertion_interior_poly_coeff hj (by omega), Nat.cast_sub (by omega : 2 ≤ d)]
  ring

/-- The actual Christoffel coefficient is the formal band coefficient plus
    the computed correction throughout the interior of the minus window. -/
theorem christoffel_minus_coeff_at_interior_cutoff {a b p j : ℕ} (hab : a.Coprime b)
    (hd : 2 ≤ b-a) (h₂ : b < a+a) (hp : 2 ≤ p) (ha : a = p*(b-a)-1)
    (hj : 1 ≤ j) (hjd : j+1 < b-a) (pt : ℕ × ℕ)
    (he : heightUV a b pt = (a : ℤ)+j) :
    cohnUV (christoffelInternal a b) pt =
      rationalBandCoeff a (b-a) (a+j) +
        4*(j : ℤ)*((((b-a : ℕ) : ℤ)-2*(j : ℤ))*(p : ℤ)-2) := by
  have e := christoffel_coeff_first_cutoff_rational hab hd h₂ pt (by omega) (by omega)
  dsimp only at e
  have eh : (heightUV a b pt).toNat = a+j := by omega
  have hδ := christoffel_cutoff_explicit_insertion (a := a) hd (by omega) (j := j) (by omega)
  have hmain :
      (sandwich (cutoffInsertion a (b-a) 0 (b-a))).coeff j =
        4*(j : ℤ)*((((b-a : ℕ) : ℤ)-2*(j : ℤ))*(p : ℤ)-2) := by
    let d := b-a
    have eq : a = p*d-1 := ha
    change (sandwich (cutoffInsertion a d 0 d)).coeff j =
      4*(j : ℤ)*(((d : ℤ)-2*(j : ℤ))*(p : ℤ)-2)
    rw [eq]
    exact cutoff_minus_scalar_below_last hp hj hjd
  rw [e, eh, hδ, hmain]

/-- The explicit sign test in the interior minus window suffices for the
    diagonal comparison of the actual coefficients. -/
theorem diagonal_minor_minus_interior_nonpositive {a b i j p r : ℕ} (hab : a.Coprime b)
    (hd : 2 ≤ b-a) (h₂ : b < a+a) (hp : 2 ≤ p) (ha : a = p*(b-a)-1)
    (hlo : (b-a : ℕ) ≤ heightUV a b (i,j)) (hsmall : heightUV a b (i,j) < a)
    (hr : 1 ≤ r) (hrd : r+1 < b-a) (hnon : ((((b-a : ℕ) : ℤ)-2*(r : ℤ))*(p : ℤ)) ≤ 2)
    (he : heightUV a b (i,j)+(b-a : ℕ) = (a : ℤ)+r) :
    let c := cohnUV (christoffelInternal a b)
    c (i-1,j+1) * c (i+1,j-1) < (c (i,j))^2 := by
  let d := b-a
  have hphase : a ≡ d-1 [MOD d] := by
    have ed : a = (p-1)*d+(d-1) := calc
      a = p*d-1 := ha
      _ = (p*d-d)+(d-1) := by
        have h := Nat.le_mul_of_pos_left d (by omega : 0 < p)
        have hd' : 2 ≤ d := hd
        omega
      _ = _ := by rw [Nat.sub_mul, Nat.one_mul]
    change a%d = (d-1)%d
    rw [ed, Nat.add_comm, Nat.mul_comm (p-1) d, Nat.add_mul_mod_self_left]
  apply diagonal_minor_cutoff_of_nonpositive hab hd h₂ (Or.inr hphase) hlo hsmall (by omega)
  have e : (heightUV a b (i,j)+(b-a : ℕ)).toNat-a = r := by omega
  have ea : a = p*d-1 := ha
  rw [e]
  change (sandwich (cutoffInsertion a d 0 d)).coeff r ≤ 0
  rw [ea, cutoff_minus_scalar_below_last hp hr hrd]
  exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos_of_le hnon)

#print axioms minus_insertion_interior_poly_coeff
#print axioms cutoff_minus_scalar_below_last
#print axioms christoffel_minus_coeff_at_interior_cutoff
#print axioms diagonal_minor_minus_interior_nonpositive

end

end AIMath.Markov
