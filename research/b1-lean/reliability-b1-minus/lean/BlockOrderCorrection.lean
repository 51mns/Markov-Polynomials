import FirstCutoff

namespace AIMath.Markov

open Polynomial

noncomputable section

private abbrev P := Polynomial ℤ

/-- The scalar left after removing the least monomial from a lower argument. -/
private def lowerWeight (d : ℕ) : ℕ → P
  | 0 => 1
  | n+1 => 2 + X^d * lowerWeight d n

private theorem lower_factor (a d r n : ℕ) :
    blockLower a d r n = X^r * lowerWeight d n := by
  induction n generalizing r with
  | zero => simp [blockLower, alternatingHeights, lowerSum, monomialFactor, lowerWeight]
  | succ n ih =>
    have h : blockLower a d r (n+1) = X^r + (X^r + blockLower a d (r+d) n) := by
      simp [blockLower, alternatingHeights, lowerSum, monomialFactor]
    rw [h, ih, lowerWeight, pow_add]
    ring

private def blockHead (a d r : ℕ) : PolynomialTransfer :=
  lowerShear (X^r) * upperShear (X^(a+d-r)+X^(a-r)) * lowerShear (X^r)

private def orderSign : PolynomialTransfer := !![1, 0; 0, -1]

/-- The exact error after factoring out the least height of an inverted pair.
    This recurrence retains the sign and the full matrix, at every degree. -/
def blockOrderRemainder (a d r : ℕ) : ℕ → PolynomialTransfer
  | 0 => 0
  | n+1 => blockHead a d r * blockOrderRemainder a d (r+d) n +
    ((1+X^d)*(1+X^d*lowerWeight d n)) •
      (lowerShear (X^r) * orderSign * upperShear (blockUpper a d (r+d) n))

private theorem lower_join (l v : P) :
    lowerShear l * lowerShear v = lowerShear (l+v) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [lowerShear, Matrix.mul_apply, Fin.sum_univ_two]

private theorem upper_join (u v : P) :
    upperShear u * upperShear v = upperShear (u+v) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [upperShear, Matrix.mul_apply, Fin.sum_univ_two, add_comm]

private theorem upper_lower_difference (u l : P) :
    upperShear u * lowerShear l = lowerShear l * upperShear u + (u*l) • orderSign := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [lowerShear, upperShear, orderSign, Matrix.mul_apply, Fin.sum_univ_two, mul_comm]

private theorem ordered_succ (a d r n : ℕ) :
    alternatingPolynomialProduct a d r (n+1) =
      blockHead a d r * alternatingPolynomialProduct a d (r+d) n := by
  simp only [alternatingPolynomialProduct, alternatingHeights, List.map_cons, List.prod_cons,
    monomialFactor, shearFactor, ite_true, Bool.false_eq_true, if_false, blockHead]
  simp only [mul_assoc, ← upper_join]

/-- Exact decomposition into the sorted finite block and its order correction.
    The starting heights need only be valid for the alternating block. -/
theorem alternatingPolynomialProduct_orderCorrection (a d r n : ℕ)
    (hr : r+n*d ≤ a+d) :
    alternatingPolynomialProduct a d r n =
      lowerShear (blockLower a d r n) * upperShear (blockUpper a d r n) +
        (X^a : P) • blockOrderRemainder a d r n := by
  induction n generalizing r with
  | zero =>
    simp [alternatingPolynomialProduct, alternatingHeights, monomialFactor,
      shearFactor, blockLower, blockUpper, lowerSum, upperSum, blockOrderRemainder]
  | succ n ih =>
    have htail : r+d+n*d ≤ a+d := by rw [Nat.succ_mul] at hr; omega
    have hra : r ≤ a := by omega
    have hL : blockLower a d r (n+1) = X^r + (X^r + blockLower a d (r+d) n) := by
      simp [blockLower, alternatingHeights, lowerSum, monomialFactor]
    have hU : blockUpper a d r (n+1) = X^(a+d-r)+X^(a-r)+blockUpper a d (r+d) n := by
      simp [blockUpper, alternatingHeights, upperSum, monomialFactor, add_assoc]
    let u : P := X^(a+d-r)+X^(a-r)
    let l : P := X^r
    let L : P := blockLower a d (r+d) n
    let U : P := blockUpper a d (r+d) n
    have huv : u * (l+L) = (X^a : P)*((1+X^d)*(1+X^d*lowerWeight d n)) := by
      have hp : a+d-r = (a-r)+d := by omega
      unfold u l L
      rw [lower_factor, hp, pow_add X (a-r) d, pow_add X r d]
      conv_rhs => rw [← Nat.sub_add_cancel hra, pow_add X (a-r) r]
      ring
    have hprod : blockHead a d r * (lowerShear L * upperShear U) =
        lowerShear (l+(l+L)) * upperShear (u+U) +
        (u*(l+L)) • (lowerShear l * orderSign * upperShear U) := by
      change (lowerShear l * upperShear u * lowerShear l) *
        (lowerShear L * upperShear U) = _
      calc
        _ = lowerShear l * (upperShear u * lowerShear (l+L)) * upperShear U := by
          rw [← lower_join]
          noncomm_ring
        _ = _ := by
          rw [upper_lower_difference, mul_add, add_mul, mul_smul_comm, smul_mul_assoc]
          congr 1
          rw [← mul_assoc, lower_join, mul_assoc, upper_join]
    rw [ordered_succ, ih _ htail, mul_add, mul_smul_comm, hprod, huv,
      hL, hU, blockOrderRemainder, smul_add, mul_smul]
    abel

private theorem killed_pow {c e : ℕ} (he : c ≤ e) :
    cutoffMap ℤ c (X^e) = 0 := by
  simpa using cutoff_monomial_mul_zero (R := ℤ) (f := 0) he

private theorem map_lower_factor (c : ℕ) (p : P) :
    (cutoffMap ℤ c).mapMatrix (lowerShear p) = lowerShear (cutoffMap ℤ c p) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [lowerShear]

private theorem map_upper_factor (c : ℕ) (p : P) :
    (cutoffMap ℤ c).mapMatrix (upperShear p) = upperShear (cutoffMap ℤ c p) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [upperShear]

private theorem map_matrix_scale (c : ℕ) (p : P) (A : PolynomialTransfer) :
    (cutoffMap ℤ c).mapMatrix (p • A) = cutoffMap ℤ c p • (cutoffMap ℤ c).mapMatrix A := by
  ext i j
  simp

private theorem map_order_sign (c : ℕ) :
    (cutoffMap ℤ c).mapMatrix orderSign = !![1, 0; 0, -1] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [orderSign]

private theorem upper_low_degree (a d r n : ℕ) (hr : r+(n+1)*d ≤ a+d) :
    cutoffMap ℤ d (blockUpper a d r (n+1)) =
      2*cutoffMap ℤ d (X^(a+d-(r+(n+1)*d))) := by
  induction n generalizing r with
  | zero =>
    have h : a+d-r ≥ d := by omega
    have e : a+d-(r+d) = a-r := by omega
    simp only [blockUpper, alternatingHeights, upperSum, List.map_cons, monomialFactor,
      List.map_nil, List.sum_cons, List.sum_nil, if_true, Bool.false_eq_true, if_false,
      add_zero, zero_add, map_add, killed_pow h, Nat.one_mul, e]
    rw [two_mul]
  | succ n ih =>
    have h₁ : d ≤ a-r := by
      rw [Nat.succ_mul, Nat.succ_mul] at hr
      omega
    have h₂ : d ≤ a+d-r := by omega
    have htail : r+d+(n+1)*d ≤ a+d := by rw [Nat.succ_mul (n+1)] at hr; omega
    have e : r+d+(n+1)*d = r+(n+2)*d := by rw [show n+2 = (n+1).succ by omega, Nat.succ_mul (n+1)]; omega
    have hU : blockUpper a d r (n+2) = X^(a+d-r)+X^(a-r)+blockUpper a d (r+d) (n+1) := by
      simp [blockUpper, alternatingHeights, upperSum, monomialFactor, add_assoc]
    rw [hU, map_add, map_add, killed_pow h₁, killed_pow h₂, add_zero, zero_add, ih _ htail, e]

set_option maxHeartbeats 900000 in
/-- The order error divided by `X^a`, reduced modulo the width of the first
    window. The lower-right term can survive in the minus phase. -/
theorem alternating_orderRemainder_low_degree (a d r n : ℕ)
    (hda : d ≤ a) (hr : r+(n+1)*d ≤ a+d) :
    let l := cutoffMap ℤ d (X^r)
    let u := cutoffMap ℤ d (X^(a+d-(r+(n+1)*d)))
    (cutoffMap ℤ d).mapMatrix (blockOrderRemainder a d r (n+1)) =
      !![↑(n+1 : ℕ), ↑(2*n+1 : ℕ)*u; ↑(2*n+1 : ℕ)*l, -↑(n+1 : ℕ)+↑(4*n : ℕ)*l*u] := by
  dsimp only
  induction n generalizing r with
  | zero =>
    have e : a+d-(r+d) = a-r := by omega
    have hzero : cutoffMap ℤ d (X^r) * cutoffMap ℤ d (X^(a-r)) = 0 :=
      cutoff_monomial_mul_zero (by omega)
    simp only [blockOrderRemainder, mul_zero, zero_add, map_matrix_scale, map_mul, map_add,
      map_one, killed_pow (le_refl d), zero_mul, add_zero, one_mul, one_smul,
      map_lower_factor, map_upper_factor, Nat.cast_one, Nat.cast_zero, e]
    have hu : blockUpper a d (r+d) 0 = X^(a-r) := by
      simp [blockUpper, alternatingHeights, upperSum, monomialFactor, e]
    rw [hu, map_order_sign]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [lowerShear, upperShear, Matrix.mul_apply, Fin.sum_univ_two, hzero, -map_pow]
  | succ n ih =>
    have hr' : r+d+(n+1)*d ≤ a+d := by rw [Nat.succ_mul (n+1)] at hr; omega
    have e : r+d+(n+1)*d = r+(n+2)*d := by rw [show n+2 = (n+1).succ by omega, Nat.succ_mul (n+1)]; omega
    have hd₁ : d ≤ a-r := by rw [Nat.succ_mul, Nat.succ_mul] at hr; omega
    have hd₂ : d ≤ a+d-r := by omega
    have hd₃ : d ≤ r+d := by omega
    rw [blockOrderRemainder, map_add, map_mul, map_matrix_scale]
    simp only [map_mul (cutoffMap ℤ d).mapMatrix, map_lower_factor, map_upper_factor, map_order_sign]
    rw [upper_low_degree _ _ _ _ hr', e]
    have htail := ih _ hr'
    rw [e, killed_pow hd₃] at htail
    rw [htail]
    simp only [blockHead, map_mul, map_lower_factor, map_upper_factor, map_add, map_one,
      killed_pow (le_refl d), killed_pow hd₁, killed_pow hd₂, add_zero, zero_mul, mul_zero,
      one_mul, one_smul]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [lowerShear, upperShear, Nat.cast_add,
        Nat.cast_mul] <;> ring

private theorem map_cutoff_shift {a d : ℕ} {p q : P}
    (h : cutoffMap ℤ d p = cutoffMap ℤ d q) :
    cutoffMap ℤ (a+d) ((X^a : P)*p) = cutoffMap ℤ (a+d) ((X^a : P)*q) := by
  obtain ⟨r, hr⟩ := cutoff_dvd_of_zero (show cutoffMap ℤ d (p-q) = 0 by rw [map_sub, h, sub_self])
  apply sub_eq_zero.mp
  rw [← map_sub, ← mul_sub, hr, ← mul_assoc, ← pow_add, map_mul, killed_pow le_rfl, zero_mul]

private theorem map_matrix_cutoff_shift {a d : ℕ} {M N : PolynomialTransfer}
    (h : (cutoffMap ℤ d).mapMatrix M = (cutoffMap ℤ d).mapMatrix N) :
    (cutoffMap ℤ (a+d)).mapMatrix ((X^a : P) • M) =
    (cutoffMap ℤ (a+d)).mapMatrix ((X^a : P) • N) := by
  ext i j
  exact map_cutoff_shift (congrArg (fun A => A i j) h)

private theorem geometric_argument_with_tail {a d r t : ℕ} (hkernel : a+d ≤ d*a)
    (ht : a ≤ t) {f : P} (hf : (1-X^d)*f = 2*X^r-X^t-X^(t+d)) :
    cutoffMap ℤ (a+d) f = cutoffMap ℤ (a+d) (stripE a d * X^r-X^t) := by
  let F := cutoffMap ℤ (a+d)
  have he : F (1-X^d) * F (geometricKernel a d) = 1 := by
    rw [mul_comm, ← map_mul]
    exact geometricKernel_inverse_at _ _ _ hkernel
  have ht' : F (X^t) * F (X^d) = 0 := cutoff_monomial_mul_zero (by omega)
  have hf' : F (1-X^d) * F f = 2*F (X^r)-F (X^t) := by
    rw [← map_mul, hf, map_sub, map_sub, map_mul, map_ofNat, killed_pow (by omega : a+d ≤ t+d), sub_zero]
  have he' : F (1-X^d) * F (stripE a d * X^r-X^t) = 2*F (X^r)-F (X^t) := by
    rw [map_sub F (stripE a d * X^r) (X^t), map_mul F (stripE a d) (X^r), stripE,
      map_mul F 2 (geometricKernel a d), map_ofNat, mul_sub]
    have h₁ : F (1-X^d) * (2 * F (geometricKernel a d) * F (X^r)) = 2*F (X^r) := by
      calc
        _ = 2*(F (1-X^d) * F (geometricKernel a d))*F (X^r) := by ring
        _ = _ := by rw [he, mul_one]
    have h₂ : F (1-X^d) * F (X^t) = F (X^t) := by
      rw [map_sub, map_one, sub_mul, one_mul, mul_comm (F (X^d)), ht', sub_zero]
    rw [h₁, h₂]
  calc
    F f = F (geometricKernel a d) * (F (1-X^d) * F f) := by
      rw [← mul_assoc, mul_comm (F (geometricKernel a d)), he, one_mul]
    _ = F (stripE a d * X^r-X^t) := by
      rw [hf', ← he', ← mul_assoc, mul_comm (F (geometricKernel a d)), he, one_mul]

private theorem sorted_tail_identity {R : Type*} [CommRing R] (e l u p q : R)
    (h₁ : l*q = 0) (h₂ : p*u = 0) (h₃ : p*q = 0) :
    lowerShear (e*l-p) * upperShear (e*u-q) =
      lowerShear (e*l) * upperShear (e*u) - !![0,q;p,0] := by
  have h₄ : e*l*q = 0 := by rw [mul_assoc, h₁, mul_zero]
  have h₅ : p*(e*u) = 0 := by rw [mul_left_comm, h₂, mul_zero]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [lowerShear, upperShear, Matrix.mul_apply, Fin.sum_univ_two,
      mul_sub, sub_mul, h₄, h₅, h₃]

private theorem finite_block_tail {a d r s n : ℕ} (hr : r ≤ d) (hs : s ≤ d)
    (hrot : r+n*d = a+s) (hkernel : a+d ≤ d*a) :
    let F := cutoffMap ℤ (a+d)
    let e := d-s
    F.mapMatrix (lowerShear (blockLower a d r n) * upperShear (blockUpper a d r n)) =
      F.mapMatrix (lowerShear (stripE a d * X^r) * upperShear (stripE a d * X^e) -
        (!![0, X^(a+d-r); X^(a+s), 0] : PolynomialTransfer)) := by
  dsimp only
  have hl := geometric_argument_with_tail (r := r) (f := blockLower a d r n) hkernel (show a ≤ a+s by omega)
    (by rw [blockLower_telescopes, hrot])
  have hu := geometric_argument_with_tail (r := d-s) (f := blockUpper a d r n) hkernel (show a ≤ a+d-r by omega)
    (by rw [blockUpper_telescopes a d r n (by omega), hrot, show a+d-(a+s) = d-s by omega])
  have hz₁ := cutoff_monomial_mul_zero (R := ℤ) (a := a+d) (e := r) (f := a+d-r) (by omega)
  have hz₂ := cutoff_monomial_mul_zero (R := ℤ) (a := a+d) (e := a+s) (f := d-s) (by omega)
  have hz₃ := cutoff_monomial_mul_zero (R := ℤ) (a := a+d) (e := a+s) (f := a+d-r) (by omega)
  have hmat : (cutoffMap ℤ (a+d)).mapMatrix (!![0, X^(a+d-r); X^(a+s), 0] : PolynomialTransfer) =
      !![0, cutoffMap ℤ (a+d) (X^(a+d-r)); cutoffMap ℤ (a+d) (X^(a+s)), 0] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [-map_pow]
  rw [map_mul, map_sub, map_mul, map_lower_factor, map_upper_factor, map_lower_factor,
    map_upper_factor, hl, hu, map_sub, map_sub, map_mul, map_mul, hmat]
  exact sorted_tail_identity _ _ _ _ _ hz₁ hz₂ hz₃

/-- Explicit full first-window correction of a Christoffel block. All
    exponents in the tail use the actual start and end residues. -/
theorem christoffel_block_cutoff_closed {a d k : ℕ} (hd : 2 ≤ d) (hda : d < a) :
    let r := blockResidue a d k
    let s := blockResidue a d (k+1)
    let n := blockPairs a d k
    let F := cutoffMap ℤ (a+d)
    let l : P := X^r
    let u : P := X^(d-s)
    F.mapMatrix (alternatingPolynomialProduct a d r n - residueLower a d k * residueUpper a d (k+1)) =
      F.mapMatrix ((X^a : P) •
        (!![↑n, ↑(2*n-1)*u; ↑(2*n-1)*l, -↑n+↑(4*(n-1))*l*u] : PolynomialTransfer) -
        !![0, X^(a+d-r); X^(a+s), 0]) := by
  dsimp only
  let r := blockResidue a d k
  let s := blockResidue a d (k+1)
  let n := blockPairs a d k
  have hr := strip_residue_le a d k (by omega)
  have hs := strip_residue_le a d (k+1) (by omega)
  have hrot := block_rotation a d k (by omega) hda.le
  change r+n*d = a+s at hrot
  have hker : a+d ≤ d*a := by
    have h := Nat.mul_le_mul_right a hd
    omega
  have hp : 0 < n := by
    by_contra! hz
    have h : n = 0 := by omega
    rw [h, Nat.zero_mul, add_zero] at hrot
    exact (show r ≤ d from hr).not_gt (by omega)
  have hfinite := finite_block_tail hr hs hrot hker
  have hvalid : r+n*d ≤ a+d := by omega
  have horder := alternatingPolynomialProduct_orderCorrection a d r n hvalid
  have hlow : (cutoffMap ℤ d).mapMatrix (blockOrderRemainder a d r n) =
      (cutoffMap ℤ d).mapMatrix
        (!![(↑n : P), (↑(2*n-1 : ℕ) : P)*X^(d-s); (↑(2*n-1 : ℕ) : P)*X^r,
          -(↑n : P)+(↑(4*(n-1) : ℕ) : P)*X^r*X^(d-s)] : PolynomialTransfer) := by
    obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
    have jn : n = j+1 := hj
    have e : a+d-(r+(j+1)*d) = d-s := by rw [← jn, hrot]; omega
    rw [hj] at hvalid ⊢
    rw [alternating_orderRemainder_low_degree a d r j hda.le hvalid, e]
    ext i j'
    fin_cases i <;> fin_cases j' <;>
      simp [show 2*(j+1)-1 = 2*j+1 by omega, map_ofNat, -map_pow]
  have hshift := map_matrix_cutoff_shift (a := a) hlow
  change (cutoffMap ℤ (a+d)).mapMatrix (alternatingPolynomialProduct a d r n - _) = _
  rw [horder, map_sub, map_add, hfinite, hshift, map_sub]
  change (cutoffMap ℤ (a+d)).mapMatrix (lowerShear (stripE a d * X^r) *
    upperShear (stripE a d * X^(d-s)) - _) + _ -
    (cutoffMap ℤ (a+d)).mapMatrix (lowerShear (stripE a d * X^r) *
    upperShear (stripE a d * X^(d-s))) = _
  simp only [map_sub]
  change _ = _ - (cutoffMap ℤ (a+d)).mapMatrix (!![0, X^(a+d-r); X^(a+s), 0] : PolynomialTransfer)
  abel

#print axioms christoffel_block_cutoff_closed

#print axioms alternating_orderRemainder_low_degree

#print axioms alternatingPolynomialProduct_orderCorrection

end

end AIMath.Markov
