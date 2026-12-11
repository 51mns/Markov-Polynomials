import MinusCutoffBlocks
import MinusCutoffCounting

namespace AIMath.Markov

open Polynomial

noncomputable section

private abbrev P := WindowPoly
private abbrev Mat (R : Type*) := Matrix (Fin 2) (Fin 2) R

section MatrixWindow

variable {R : Type*} [CommRing R]

private def head (x : R) : Mat R := !![x,0;0,0]
private def signedDiagonal (x : R) : Mat R := !![x,0;0,-x]
private def lowReference (u l : R) : Mat R := !![1,2*u;2*l,1]
private def lowInsertion (q v w : R) : Mat R := !![q,v;w,-q]

private def topReference (x : R) (u l : ℕ → R) (k : ℕ) : ℕ → Mat R
  | 0 => 1
  | n+1 => (lowReference (u k) (l k) + x • head 4)*topReference x u l (k+1) n

private def topInsertion (x q : R) (u l v w : ℕ → R) (k : ℕ) : ℕ → Mat R
  | 0 => 0
  | n+1 =>
    (lowInsertion q (v k) (w k) + x • head (-4*(q+1)))*topReference x u l (k+1) n +
    (lowReference (u k) (l k) + x • head 4)*topInsertion x q u l v w (k+1) n

private theorem scale_low_ref {x u l : R} (hu : x*u = 0) (hl : x*l = 0) :
    x • lowReference u l = x • (1 : Mat R) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [lowReference, mul_left_comm x 2, hu, hl]

private theorem scale_low_ins {x q v w : R} (hv : x*v = 0) (hw : x*w = 0) :
    x • lowInsertion q v w = x • signedDiagonal q := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [lowInsertion, signedDiagonal, hv, hw]

private theorem smul_left_replace {x : R} {A B : Mat R} (h : x • A = x • B) (C : Mat R) :
    (x • C)*A = x • (C*B) := by rw [smul_mul_assoc, ← mul_smul_comm x C A, h, mul_smul_comm]

private theorem smul_right_replace {x : R} {A B : Mat R} (h : x • A = x • B) (C : Mat R) :
    A*(x • C) = x • (B*C) := by rw [mul_smul_comm, ← smul_mul_assoc x A C, h, smul_mul_assoc]

private theorem square_zero_product {x : R} (hx : x*x = 0) (A B : Mat R) :
    (x • A)*(x • B) = 0 := by rw [smul_mul_assoc, mul_smul_comm, smul_smul, hx, zero_smul]

private theorem scale_head_add (x y : R) : head (x+y) = head x + head y := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [head]

private theorem signed_diagonal_add (x y : R) :
    signedDiagonal (x+y) = signedDiagonal x + signedDiagonal y := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [signedDiagonal, add_comm]

private theorem diagonal_head_mul (x y : R) : signedDiagonal x * head y = head (x*y) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [signedDiagonal, head, Matrix.mul_apply, Fin.sum_univ_two]

private theorem head_diagonal_mul (x y : R) : head x * signedDiagonal y = head (x*y) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [signedDiagonal, head, Matrix.mul_apply, Fin.sum_univ_two, mul_comm]

/-- A coefficient at the last degree can enter each interval product
    at most once. In an insertion sum it can interact only with the
    constant diagonal of the inserted interior block. -/
private theorem top_window_expansion {x q : R} {u l v w : ℕ → R} {k n : ℕ}
    (hx : x*x = 0) (hz : ∀ i < n, x*u (k+i)=0 ∧ x*l (k+i)=0 ∧ x*v (k+i)=0 ∧ x*w (k+i)=0) :
    x • windowReference u l k n = x • (1 : Mat R) ∧
    x • windowInsertion u l v w q k n = x • signedDiagonal ((n : R)*q) ∧
    topReference x u l k n = windowReference u l k n + x • head (4*(n : R)) ∧
    topInsertion x q u l v w k n = windowInsertion u l v w q k n +
      x • head (-4*(q+1)*(n : R)+4*q*(n : R)*((n : R)-1)) := by
  induction n generalizing k with
  | zero =>
    have h : (head 0 : Mat R) = 0 := by ext i j; fin_cases i <;> fin_cases j <;> simp [head]
    have h' : (signedDiagonal 0 : Mat R) = 0 := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [signedDiagonal]
    simp [windowReference, windowInsertion, topReference, topInsertion, h, h']
  | succ n ih =>
    have ⟨hu, hl, hv, hw⟩ := hz 0 (show 0 < n+1 by omega)
    simp only [Nat.add_zero] at hu hl hv hw
    have hR := scale_low_ref hu hl
    have hI := scale_low_ins (q := q) hv hw
    obtain ⟨eR, eI, eRT, eIT⟩ := ih (k := k+1) (fun i hi => by
      simpa only [show k+1+i = k+(i+1) by omega] using hz (i+1) (by omega))
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [windowReference]
      change x • (lowReference (u k) (l k) * windowReference u l (k+1) n) = _
      rw [← smul_mul_assoc, hR, smul_mul_assoc, one_mul, eR]
    · rw [windowInsertion]
      change x • (lowInsertion q (v k) (w k) * windowReference u l (k+1) n +
        lowReference (u k) (l k) * windowInsertion u l v w q (k+1) n) = _
      rw [smul_add, ← mul_smul_comm, eR, mul_smul_comm, mul_one, hI,
        ← smul_mul_assoc, hR, smul_mul_assoc, one_mul, eI,
        ← smul_add, ← signed_diagonal_add]
      congr 2
      push_cast
      ring
    · rw [topReference, eRT, add_mul, mul_add, mul_add,
        smul_right_replace hR, smul_left_replace eR, square_zero_product hx,
        one_mul, mul_one, add_zero, add_assoc, ← smul_add, ← scale_head_add, windowReference]
      congr 3
      push_cast
      ring
    · rw [topInsertion, eRT, eIT]
      simp only [add_mul, mul_add, smul_right_replace hI, smul_right_replace hR,
        smul_left_replace eR, smul_left_replace eI, square_zero_product hx, add_zero,
        one_mul, mul_one, diagonal_head_mul, head_diagonal_mul]
      rw [windowInsertion]
      have h (a b c d e f : Mat R) : (a+b+c)+(d+e+f) = (a+d)+(b+c+e+f) := by abel
      rw [h, ← smul_add, ← smul_add, ← smul_add, ← scale_head_add, ← scale_head_add, ← scale_head_add]
      congr 3
      push_cast
      ring

end MatrixWindow


open private monomial_eq_zero minus_inner_residues residueBlocks_append_window insertion_append_window
  from MinusCutoffBlocks

private theorem minus_stripE_full {p d : ℕ} (hp : 2 ≤ p) (hd : 2 ≤ d) :
    cutoffMap ℤ d (stripE (p*d-1) d) = 2 := by
  have h := geometricKernel_inverse_at (p*d-1) d d (by
    have hm := Nat.mul_le_mul_right d hp
    exact (show d*1 ≤ d*(p*d-1) from Nat.mul_le_mul_left d (by omega)).trans_eq' (mul_one d).symm)
  simp only [map_mul, map_sub, map_one, monomial_eq_zero (le_refl d), sub_zero, mul_one] at h
  rw [stripE, map_mul, map_ofNat, h, mul_one]

private theorem full_internal_reference {p d k : ℕ} (hp : 2 ≤ p) (hk : 1 ≤ k) (hkd : k+1 < d) :
    let F := cutoffMap ℤ d
    let A := p*d-1
    swapCutoffStates _ (F.mapMatrix (residueLower A d k * residueUpper A d (k+1))) =
      lowReference (F (X^k)) (F (X^(d-(k+1)))) + F (X^(d-1)) • head 4 := by
  dsimp only
  obtain ⟨hr, hs, _⟩ := minus_inner_residues hp hk hkd
  have hE := minus_stripE_full hp (show 2 ≤ d by omega)
  have ht : cutoffMap ℤ d (X^k) * cutoffMap ℤ d (X^(d-(k+1))) =
      cutoffMap ℤ d (X^(d-1)) := by
    rw [← map_mul, ← pow_add, show k+(d-(k+1)) = d-1 by omega]
  rw [residueLower, residueUpper, hr, hs]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.reindex_apply, lowerShear, upperShear, lowReference, head, hE, ← ht, -map_pow] <;> ring

private theorem full_internal_remainder {p d k : ℕ} (hp : 2 ≤ p) (hk : 1 ≤ k) (hkd : k+1 < d) :
    let F := cutoffMap ℤ d
    let c := (↑(2*p-1 : ℕ) : P)-X
    swapCutoffStates _ (F.mapMatrix (cutoffBlockRemainder (p*d-1) d k)) =
      lowInsertion (-F (p : P)) (F (c*X^k)) (F (c*X^(d-(k+1)))) +
        F (X^(d-1)) • head (-4*(-F (p : P)+1)) := by
  dsimp only
  obtain ⟨hr, hs, hn⟩ := minus_inner_residues hp hk hkd
  have ht : cutoffMap ℤ d (X^k) * cutoffMap ℤ d (X^(d-(k+1))) =
      cutoffMap ℤ d (X^(d-1)) := by
    rw [← map_mul, ← pow_add, show k+(d-(k+1)) = d-1 by omega]
  simp only [cutoffBlockRemainder, hr, hs, hn, map_sub]
  have e : d-k = d-(k+1)+1 := by omega
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.reindex_apply, lowInsertion, head, e, pow_succ, -map_pow, ← ht,
      Nat.cast_sub (by omega : 1 ≤ p), map_ofNat] <;> ring

private def firstRefExtra {R : Type*} [CommRing R] : Mat R := !![0,0;2,0]
private def lastRefExtra {R : Type*} [CommRing R] : Mat R := !![0,2;0,0]
private def firstInsExtra {R : Type*} [CommRing R] (p : R) : Mat R := !![0,0;2*p-3,0]
private def lastInsExtra {R : Type*} [CommRing R] (p : R) : Mat R := !![0,2*p-3;0,0]

private def firstLow {R : Type*} [CommRing R] (p z : R) : Mat R := !![1-p,-z;-1,p-1]
private def lastLow {R : Type*} [CommRing R] (p z : R) : Mat R := !![1-p,-1;-z,p-1]

private theorem full_endpoint_reference {p d : ℕ} (hp : 2 ≤ p) (hd : 2 ≤ d) :
    let F := cutoffMap ℤ d
    let x := F (X^(d-1))
    let A := p*d-1
    swapCutoffStates _ (F.mapMatrix (residueLower A d 0 * residueUpper A d 1)) =
      1+x • firstRefExtra ∧
    swapCutoffStates _ (F.mapMatrix (residueLower A d (d-1) * residueUpper A d d)) =
      1+x • lastRefExtra := by
  dsimp only
  have hE := minus_stripE_full hp hd
  have hd' : 0 < d := by omega
  constructor
  · rw [residueLower, residueUpper, cutoff_minus_residue (by omega) hd' (Nat.zero_le _),
      cutoff_minus_residue (by omega) hd' (by omega : 1 ≤ d)]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.reindex_apply, lowerShear, upperShear, firstRefExtra, hE,
        show 1 ≠ d by omega, monomial_eq_zero (le_refl d), -map_pow] <;> ring
  · rw [residueLower, residueUpper, cutoff_minus_residue (by omega) hd' (Nat.sub_le _ _),
      block_residue_end _ hd']
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.reindex_apply, lowerShear, upperShear, lastRefExtra, hE,
        show d-1 ≠ 0 by omega, show d-1 ≠ d by omega, monomial_eq_zero (le_refl d), -map_pow] <;> ring

private theorem full_endpoint_remainder {p d : ℕ} (hp : 2 ≤ p) (hd : 2 ≤ d) :
    let F := cutoffMap ℤ d
    let x := F (X^(d-1))
    let A := p*d-1
    swapCutoffStates _ (F.mapMatrix (cutoffBlockRemainder A d 0)) =
      firstLow (F (p : P)) (F X)+x • firstInsExtra (F (p : P)) ∧
    swapCutoffStates _ (F.mapMatrix (cutoffBlockRemainder A d (d-1))) =
      lastLow (F (p : P)) (F X)+x • lastInsExtra (F (p : P)) := by
  dsimp only
  have hd' : 0 < d := by omega
  have hde : d-1+1 = d := by omega
  have hdne : d-1 ≠ d := by omega
  have he₀ : d-1 ≠ 0 := by omega
  have he₁ : 1 ≠ d := by omega
  have hp₁ : 1 ≤ p := by omega
  have hpc : 1 ≤ 2*(p-1) := by omega
  constructor
  · simp only [cutoffBlockRemainder, cutoff_minus_residue hp₁ hd' (Nat.zero_le d),
      cutoff_minus_residue hp₁ hd' (show 0+1 ≤ d by omega),
      cutoff_minus_pairs hp hd hd', Nat.zero_add, Nat.one_ne_zero, if_false, he₁, true_or]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.reindex_apply, firstLow, firstInsExtra, monomial_eq_zero (le_refl d),
        Nat.cast_sub hp₁, Nat.cast_sub hpc, map_ofNat, -map_pow] <;> ring
  · simp only [cutoffBlockRemainder, cutoff_minus_residue hp₁ hd' (Nat.sub_le d 1),
      block_residue_end _ hd',
      cutoff_minus_pairs hp hd (show d-1 < d by omega), he₀, hdne, hde, if_false, or_true]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.reindex_apply, lastLow, lastInsExtra, show d-(d-1)=1 by omega,
        monomial_eq_zero (le_refl d), Nat.cast_sub hp₁, Nat.cast_sub hpc, map_ofNat, -map_pow] <;> ring

private theorem full_reference_middle {p d k n : ℕ} (hp : 2 ≤ p) (hkn : k+n ≤ d-2) :
    let F := cutoffMap ℤ d
    let A := p*d-1
    swapCutoffStates _ (F.mapMatrix (residueBlocks A d (k+1) n)) =
      topReference (F (X^(d-1))) (F ∘ plusUpper 1) (F ∘ plusLower (d-2) 0) k n := by
  dsimp only
  induction n generalizing k with
  | zero => simp [residueBlocks, topReference]
  | succ n ih =>
    rw [residueBlocks, topReference, map_mul, map_mul, full_internal_reference hp (by omega)
      (by omega), ih (k := k+1) (by omega)]
    simp only [Function.comp_apply, plusUpper, plusLower, Nat.add_zero]
    rw [show d-(k+1+1) = d-2-k by omega]

private theorem full_insertion_middle {p d k n : ℕ} (hp : 2 ≤ p) (hkn : k+n ≤ d-2) :
    let F := cutoffMap ℤ d
    let A := p*d-1
    let u := plusUpper 1
    let l := plusLower (d-2) 0
    let c := (↑(2*p-1 : ℕ) : P)-X
    swapCutoffStates _ (F.mapMatrix (cutoffInsertion A d (k+1) n)) =
      topInsertion (F (X^(d-1))) (-F (p : P)) (F ∘ u) (F ∘ l)
        (fun k => F (c*u k)) (fun k => F (c*l k)) k n := by
  dsimp only
  induction n generalizing k with
  | zero => simp [cutoffInsertion, topInsertion]
  | succ n ih =>
    rw [cutoffInsertion, topInsertion, map_add, map_add, map_mul, map_mul, map_mul, map_mul,
      full_internal_reference hp (by omega) (by omega),
      full_internal_remainder hp (by omega) (by omega),
      full_reference_middle hp (k := k+1) (n := n) (by omega), ih (k := k+1) (by omega)]
    simp only [Function.comp_apply, plusUpper, plusLower, Nat.add_zero]
    rw [show d-(k+1+1) = d-2-k by omega]


open private addEntries addEntries_swap_map interior_entry_formula sum_scale
  pairs_scale_left pairs_scale_right sums jumps pairs signed sums_coeff sums_const pairs_coeff pairs_const
  from MinusCutoffCounting

private theorem perturb_mul {R : Type*} [CommRing R] {x : R} (hx : x*x = 0)
    {A A₀ B B₀ : Mat R} (hA : x • A = x • A₀) (hB : x • B = x • B₀)
    (a b : Mat R) :
    (A+x • a)*(B+x • b) = A*B+x • (A₀*b+a*B₀) := by
  rw [add_mul, mul_add, mul_add, smul_right_replace hA, smul_left_replace hB,
    square_zero_product hx, add_zero, add_assoc, smul_add]

private theorem perturb_three {R : Type*} [CommRing R] {x : R} (hx : x*x = 0)
    {A A₀ B B₀ C C₀ : Mat R} (hA : x • A = x • A₀) (hB : x • B = x • B₀)
    (hC : x • C = x • C₀) (a b c : Mat R) :
    (A+x • a)*(B+x • b)*(C+x • c) =
      A*B*C+x • (A₀*B₀*c+(A₀*b+a*B₀)*C₀) := by
  have hAB : x • (A*B) = x • (A₀*B₀) := by
    rw [← smul_mul_assoc, hA, smul_mul_assoc, ← mul_smul_comm x A₀ B, hB, mul_smul_comm]
  rw [perturb_mul hx hA hB, perturb_mul hx hAB hC]

private theorem firstLow_scale {R : Type*} [CommRing R] {x z : R} (hz : x*z = 0) (p : R) :
    x • firstLow p z = x • firstLow p 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [firstLow, hz]

private theorem lastLow_scale {R : Type*} [CommRing R] {x z : R} (hz : x*z = 0) (p : R) :
    x • lastLow p z = x • lastLow p 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [lastLow, hz]

private theorem addEntries_add {R : Type*} [CommRing R] (A B : Mat R) :
    addEntries (A+B) = addEntries A+addEntries B := by
  simp only [addEntries, Matrix.add_apply]
  abel

private theorem addEntries_smul {R : Type*} [CommRing R] (x : R) (A : Mat R) :
    addEntries (x • A) = x*addEntries A := by
  simp only [addEntries, Matrix.smul_apply, smul_eq_mul, mul_add]

private theorem endpoint_scalar {R : Type*} [CommRing R] {x z : R} (hx : x*x = 0)
    (hz : x*z = 0) (p n : R) {M I : Mat R} (hM : x • M = x • (1 : Mat R))
    (hI : x • I = x • signedDiagonal (-n*p)) :
    let M' := M+x • head (4*n)
    let I' := I+x • head (4*(p-1)*n-4*p*n*(n-1))
    let L := 1+x • firstRefExtra
    let U := 1+x • lastRefExtra
    addEntries ((firstLow p z+x • firstInsExtra p)*M'*U + L*I'*U +
      L*M'*(lastLow p z+x • lastInsExtra p)) =
      addEntries (firstLow p z*M+I+M*lastLow p z) +
        x*(-4*n*(n+1)*p-4*n-6) := by
  dsimp only
  rw [perturb_three hx (firstLow_scale hz p) hM rfl,
    perturb_three hx rfl hI rfl, perturb_three hx rfl hM (lastLow_scale hz p)]
  simp only [one_mul, mul_one, add_mul, addEntries_add, addEntries_smul]
  have hs : addEntries (firstLow p 0 * lastRefExtra) +
      addEntries (firstLow p 0 * head (4*n)) + addEntries (firstInsExtra p) +
      addEntries (signedDiagonal (-n*p) * lastRefExtra) +
      addEntries (head (4*(p-1)*n-4*p*n*(n-1))) +
      addEntries (firstRefExtra * signedDiagonal (-n*p)) +
      addEntries (lastInsExtra p) + addEntries (head (4*n) * lastLow p 0) +
      addEntries (firstRefExtra * lastLow p 0) = -4*n*(n+1)*p-4*n-6 := by
    simp [addEntries, head, firstLow, lastLow, firstRefExtra, lastRefExtra, firstInsExtra,
      lastInsExtra, signedDiagonal, Matrix.mul_apply, Fin.sum_univ_two]
    ring
  rw [← hs]
  ring

private theorem full_insertion_endpoints {p d : ℕ} (hp : 2 ≤ p) (hd : 2 ≤ d) :
    let F := cutoffMap ℤ d
    let A := p*d-1
    let x := F (X^(d-1))
    let u := F ∘ plusUpper 1
    let l := F ∘ plusLower (d-2) 0
    let c := (↑(2*p-1 : ℕ) : P)-X
    let M := topReference x u l 0 (d-2)
    let I := topInsertion x (-F (p : P)) u l (fun k => F (c*plusUpper 1 k))
      (fun k => F (c*plusLower (d-2) 0 k)) 0 (d-2)
    let L := 1+x • firstRefExtra
    let U := 1+x • lastRefExtra
    swapCutoffStates _ (F.mapMatrix (cutoffInsertion A d 0 d)) =
      (firstLow (F (p : P)) (F X)+x • firstInsExtra (F (p : P)))*M*U + L*I*U +
        L*M*(lastLow (F (p : P)) (F X)+x • lastInsExtra (F (p : P))) := by
  dsimp only
  obtain ⟨hL, hR⟩ := full_endpoint_reference hp hd
  obtain ⟨eL, eR⟩ := full_endpoint_remainder hp hd
  simp only [map_mul] at hL hR
  have he : d = 1+((d-2)+1) := by omega
  rw [congrArg (cutoffInsertion (p*d-1) d 0) he, insertion_append_window,
    insertion_append_window (p*d-1) d (0+1) (d-2) 1,
    residueBlocks_append_window (p*d-1) d (0+1) (d-2) 1]
  simp only [map_mul, map_add, Nat.zero_add]
  rw [show 1+(d-2)=d-1 by omega]
  have E (k : ℕ) : residueBlocks (p*d-1) d k 1 =
      residueLower (p*d-1) d k * residueUpper (p*d-1) d (k+1) := by simp [residueBlocks]
  have J (k : ℕ) : cutoffInsertion (p*d-1) d k 1 = cutoffBlockRemainder (p*d-1) d k := by
    simp [cutoffInsertion, residueBlocks]
  rw [J 0, J (d-1), E 0, E (d-1), show d-1+1 = d by omega]
  simp only [map_mul]
  rw [hL, hR, eL, eR, full_reference_middle hp (k := 0) (n := d-2) (by omega),
    full_insertion_middle hp (k := 0) (n := d-2) (by omega)]
  simp only [mul_add, mul_assoc, add_assoc, map_mul]

private theorem minus_low_window_scalar {p d : ℕ} (hp : 2 ≤ p) :
    let F := cutoffMap ℤ d
    let n := d-2
    let u := F ∘ plusUpper 1
    let l := F ∘ plusLower n 0
    let c := F ((↑(2*p-1 : ℕ) : P)-X)
    let M := windowReference u l 0 n
    let I := windowInsertion u l (fun k => c*u k) (fun k => c*l k) (-F (p : P)) 0 n
    addEntries (firstLow (F (p : P)) (F X)*M+I+M*lastLow (F (p : P)) (F X)) =
      F (minusInsertionInteriorPoly p n) := by
  let F := cutoffMap ℤ d
  let n := d-2
  let u := F ∘ plusUpper 1
  let l := F ∘ plusLower n 0
  let c := F ((↑(2*p-1 : ℕ) : P)-X)
  change addEntries (firstLow (F (p : P)) (F X)*windowReference u l 0 n +
      windowInsertion u l (fun k => c*u k) (fun k => c*l k) (-F (p : P)) 0 n +
      windowReference u l 0 n*lastLow (F (p : P)) (F X)) = _
  have hann {i j : ℕ} (hij : i < j) (hj : j < n) : l i*u j = 0 := by
    dsimp only [l, u, Function.comp_apply, plusLower, plusUpper, Nat.add_zero]
    exact cutoff_monomial_mul_zero (by omega)
  have hann' (i j : ℕ) (_ : 0 ≤ i) (hij : i < j) (hj : j < 0+n) :
      l i*u j = 0 ∧ (c*l i)*u j = 0 ∧ l i*(c*u j) = 0 := by
    have e := hann hij (by omega)
    simp only [mul_assoc, mul_left_comm (l i), e, mul_zero, true_and]
  rw [windowReference_eq (fun i j _ h₁ h₂ => hann h₁ (by omega)),
    windowInsertion_eq hann']
  simp only [sum_scale, pairs_scale_left, pairs_scale_right]
  have he : firstLow (F (p : P)) (F X) = !![-F (↑(p-1 : ℕ) : P), -F X; -1, F (↑(p-1 : ℕ) : P)] ∧
      lastLow (F (p : P)) (F X) = !![-F (↑(p-1 : ℕ) : P), -1; -F X, F (↑(p-1 : ℕ) : P)] := by
    constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [firstLow, lastLow, Nat.cast_sub (by omega : 1 ≤ p)]
  rw [he.1, he.2]
  have hq : F (↑(p-1 : ℕ) : P) = F (p : P)-1 := by
    simp only [map_natCast, Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one, map_sub, map_one]
  have hc : c = 2*F (p : P)-1-F X := by
    dsimp only [c]
    simp only [map_sub, map_natCast, Nat.cast_sub (by omega : 1 ≤ 2*p),
      Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one, map_mul, map_ofNat, map_one]
  rw [hq, hc, interior_entry_formula (F (p : P)) (F X) (n : _)
    (windowSum u 0 n) (windowSum l 0 n) (windowPairs u l 0 n) (signedPairs u l 0 n)
    (windowSigned u 0 n) (windowSigned l 0 n)]
  have e₄ : (cutoffMap ℤ d) (C (-4)) = -4 := by
    rw [map_neg]
    norm_num
    exact map_ofNat _ _
  have e₂ : (cutoffMap ℤ d) (C (-2)) = -2 := by
    rw [map_neg]
    norm_num
    exact map_ofNat _ _
  rw [minusInsertionInteriorPoly]
  simp only [pairs, signed, sums, jumps, map_mul, map_add, map_sub,
    map_windowSum, map_windowPairs, map_signedPairs, map_windowSigned, e₂, e₄,
    map_ofNat, map_natCast]
  simp [F, n, u, l]

private theorem low_polynomial_last_coeff (p n : ℕ) :
    (minusInsertionInteriorPoly p n).coeff (n+1) = -4*(n : ℤ)-2 := by
  have hS : (sums n).coeff (n+1) = 0 := by
    simp only [sums, coeff_add, windowSum, Nat.zero_add, plusLower, Nat.add_zero,
      plusUpper, finset_sum_coeff, coeff_X_pow]
    rw [Finset.sum_eq_zero (fun i hi => if_neg (by have := Finset.mem_range.mp hi; omega)),
      Finset.sum_eq_zero (fun i hi => if_neg (by omega)), add_zero]
  have hJ : (jumps n).coeff (n+1) = 0 := by
    have he (i : ℕ) : (n : P)-1-2*(i : P) = C ((n : ℤ)-1-2*(i : ℤ)) := by simp
    simp only [jumps, coeff_sub, windowSigned, he, Nat.zero_add, plusLower, Nat.add_zero,
      plusUpper, finset_sum_coeff, coeff_C_mul_X_pow]
    rw [Finset.sum_eq_zero (fun i hi => if_neg (by omega)),
      Finset.sum_eq_zero (fun i hi => if_neg (by have := Finset.mem_range.mp hi; omega)), sub_zero]
  have hP : (pairs n).coeff (n+1) = 0 := by
    rw [pairs, plus_windowPairs_gaps _ _ _ (by omega), finset_sum_coeff]
    apply Finset.sum_eq_zero
    intro i hi
    rw [coeff_C_mul_X_pow]
    exact if_neg (by have := Finset.mem_range.mp hi; omega)
  have hT : (signed n).coeff (n+1) = 0 := by
    rw [signed, plus_signedPairs_gaps, finset_sum_coeff]
    apply Finset.sum_eq_zero
    intro i hi
    rw [coeff_C_mul_X_pow]
    exact if_neg (by have := Finset.mem_range.mp hi; omega)
  simp only [minusInsertionInteriorPoly, coeff_add, coeff_sub, coeff_C_mul,
    hS, hJ, hP, hT, mul_zero, zero_add, coeff_C, if_neg (show n+1 ≠ 0 by omega), sub_zero, coeff_X_mul]
  cases n with
  | zero => simp [pairs_const, sums_const]
  | succ k =>
    simp [pairs_coeff (by omega : 1 ≤ k+1) (le_refl _),
      sums_coeff (by omega : 1 ≤ k+1) (le_refl _)]
    ring

set_option maxHeartbeats 800000 in
/-- The final degree of the first minus-phase window includes the intra-block
    pair and the two endpoint terms. Together they give the same scalar law
    as at the lower degrees. -/
theorem cutoff_minus_scalar_last {p d : ℕ} (hp : 2 ≤ p) (hd : 2 ≤ d) :
    (sandwich (cutoffInsertion (p*d-1) d 0 d)).coeff (d-1) =
      -4*((d : ℤ)-1)*(((d : ℤ)-2)*(p : ℤ)+2) := by
  let F := cutoffMap ℤ d
  let n := d-2
  let x := F (X^(d-1))
  let u := F ∘ plusUpper 1
  let l := F ∘ plusLower n 0
  let c := F ((↑(2*p-1 : ℕ) : P)-X)
  let q := -F (p : P)
  have hx : x*x = 0 := cutoff_monomial_mul_zero (by omega)
  have hz : x*F X = 0 := by
    rw [← pow_one (X : P)]
    exact cutoff_monomial_mul_zero (by omega)
  have hkill (k : ℕ) (hk : k < n) :
      x*u (0+k)=0 ∧ x*l (0+k)=0 ∧ x*(c*u (0+k))=0 ∧ x*(c*l (0+k))=0 := by
    have e₁ : x*u (0+k) = 0 := by
      dsimp only [u, Function.comp_apply, plusUpper, Nat.zero_add]
      exact cutoff_monomial_mul_zero (by omega)
    have e₂ : x*l (0+k) = 0 := by
      dsimp only [l, Function.comp_apply, plusLower, Nat.zero_add, Nat.add_zero]
      exact cutoff_monomial_mul_zero (by omega)
    refine ⟨e₁,e₂,?_,?_⟩
    · rw [mul_left_comm x c, e₁, mul_zero]
    · rw [mul_left_comm x c, e₂, mul_zero]
  obtain ⟨hR, hI, hRT, hIT⟩ := top_window_expansion (x := x) (q := q)
    (u := u) (l := l) (v := fun k => c*u k) (w := fun k => c*l k) (k := 0) (n := n) hx hkill
  let M := windowReference u l 0 n
  let I := windowInsertion u l (fun k => c*u k) (fun k => c*l k) q 0 n
  have h := congrArg addEntries (full_insertion_endpoints hp hd)
  simp only [addEntries_swap_map, map_mul] at h
  change F (sandwich (cutoffInsertion (p*d-1) d 0 d)) =
    addEntries ((firstLow (F (p : P)) (F X)+x • firstInsExtra (F (p : P)))*
         topReference x u l 0 n*(1+x • lastRefExtra) +
      (1+x • firstRefExtra)*topInsertion x q u l (fun k => c*u k) (fun k => c*l k) 0 n*
        (1+x • lastRefExtra) +
      (1+x • firstRefExtra)*topReference x u l 0 n*
        (lastLow (F (p : P)) (F X)+x • lastInsExtra (F (p : P)))) at h
  rw [hRT, hIT] at h
  have hI' : x • I = x • signedDiagonal (-(n : _)*F (p : P)) := by
    change x • I = _ at hI
    rw [show (n : _)*q = -(n : _)*F (p : P) by dsimp [q]; ring] at hI
    exact hI
  have hnum : -4*(q+1)*(n : _)+4*q*(n : _)*((n : _)-1) =
      4*(F (p : P)-1)*(n : _)-4*F (p : P)*(n : _)*((n : _)-1) := by dsimp [q]; ring
  rw [hnum, endpoint_scalar hx hz (F (p : P)) (n : _) hR hI',
    minus_low_window_scalar (d := d) hp] at h
  let top : ℤ := -4*(n : ℤ)*((n : ℤ)+1)*(p : ℤ)-4*(n : ℤ)-6
  have ht :
      (-4*(n : _)*((n : _)+1)*F (p : P)-4*(n : _)-6) = F (C top) := by
    have hC : C top = (top : P) := by simpa using (C_eq_intCast (R := ℤ) top)
    rw [hC, map_intCast]
    dsimp only [top]
    push_cast
    simp only [map_natCast]
  rw [ht, ← map_mul, ← map_add] at h
  rw [coeff_eq_of_cutoff_eq (n := d-1) (by omega) h, coeff_add,
    mul_comm (X^(d-1) : P) (C top), coeff_C_mul_X_pow, if_pos rfl,
    show d-1 = n+1 by dsimp [n]; omega, low_polynomial_last_coeff]
  dsimp [top, n]
  rw [Nat.cast_sub hd]
  ring

#print axioms cutoff_minus_scalar_last

end

end AIMath.Markov
