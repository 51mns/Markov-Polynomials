import ChristoffelBlocks
import Mathlib.Algebra.Ring.GeomSum

namespace AIMath.Markov

open Polynomial
open scoped BigOperators

noncomputable section

def blockLower (a d r n : ℕ) : Polynomial ℤ :=
  lowerSum ((alternatingHeights a d r n).map (monomialFactor ℤ))

def blockUpper (a d r n : ℕ) : Polynomial ℤ :=
  upperSum ((alternatingHeights a d r n).map (monomialFactor ℤ))

private theorem blockLower_zero (a d r : ℕ) : blockLower a d r 0 = X^r := by
  simp [blockLower, alternatingHeights, lowerSum, monomialFactor]

private theorem blockUpper_zero (a d r : ℕ) : blockUpper a d r 0 = X^(a+d-r) := by
  simp [blockUpper, alternatingHeights, upperSum, monomialFactor]

private theorem blockLower_succ (a d r n : ℕ) :
    blockLower a d r (n+1) = 2*X^r + blockLower a d (r+d) n := by
  simp [blockLower, alternatingHeights, lowerSum, monomialFactor, two_mul, add_assoc]

private theorem blockUpper_succ (a d r n : ℕ) :
    blockUpper a d r (n+1) = X^(a+d-r) + X^(a-r) + blockUpper a d (r+d) n := by
  simp [blockUpper, alternatingHeights, upperSum, monomialFactor, add_assoc]

/-- The complete numerator of the lower block argument, including both terms
    that contribute at or above the first cutoff. -/
theorem blockLower_telescopes (a d r n : ℕ) :
    (1-X^d) * blockLower a d r n =
      2*X^r - X^(r+n*d) - X^(r+n*d+d) := by
  induction n generalizing r with
  | zero =>
    rw [blockLower_zero, Nat.zero_mul, Nat.add_zero, pow_add]
    ring
  | succ n ih =>
    rw [blockLower_succ, mul_add, ih, Nat.succ_mul,
      show r+(n*d+d) = r+d+n*d by omega, pow_add X r d]
    ring

/-- The complete numerator of the upper block argument. The low endpoint
    is read in the reverse order along the block. -/
theorem blockUpper_telescopes (a d r n : ℕ) (hhi : r+n*d ≤ a+d) :
    (1-X^d) * blockUpper a d r n =
      2*X^(a+d-(r+n*d)) - X^(a+d-r) - X^(a+d-r+d) := by
  induction n generalizing r with
  | zero =>
    rw [blockUpper_zero, Nat.zero_mul, Nat.add_zero, pow_add]
    ring
  | succ n ih =>
    rw [Nat.succ_mul] at hhi ⊢
    have htail : r+d+n*d ≤ a+d := by omega
    have he : a+d-(r+d) = a-r := by omega
    have hx : a+d-r = a-r+d := by omega
    have hy : a+d-(r+(n*d+d)) = a+d-(r+d+n*d) := by omega
    have hp : (X : Polynomial ℤ)^(a+d-r) = X^(a-r)*X^d := by
      rw [← pow_add, hx]
    have hp' : (X : Polynomial ℤ)^(a+d-r+d) = (X^(a-r)*X^d)*X^d := by
      rw [pow_add X (a+d-r) d, hp]
    rw [blockUpper_succ, mul_add, ih _ htail, hy, he, hp', hp]
    ring

private theorem cutoff_pow_zero (a e : ℕ) (he : a ≤ e) :
    cutoffMap ℤ a (X^e) = 0 := by
  change Ideal.Quotient.mk (Ideal.span ({(X : Polynomial ℤ)^a} : Set (Polynomial ℤ))) (X^e) = 0
  apply Ideal.Quotient.eq_zero_iff_mem.mpr
  refine Ideal.mem_span_singleton.mpr ⟨X^(e-a), ?_⟩
  rw [← pow_add, Nat.add_sub_of_le he]

def geometricKernel (a d : ℕ) : Polynomial ℤ := ∑ k ∈ Finset.range a, (X^d)^k

/-- The finite representative of `1/(1-X^d)` is valid at every cutoff
    at most the degree of the first omitted power. -/
theorem geometricKernel_inverse_at (a d c : ℕ) (hc : c ≤ d*a) :
    cutoffMap ℤ c (geometricKernel a d * (1-X^d)) = 1 := by
  rw [geometricKernel, geom_sum_mul_neg, ← pow_mul, map_sub, map_one,
    cutoff_pow_zero c (d*a) hc, sub_zero]

theorem geometricKernel_inverse (a d : ℕ) (hd : 0 < d) :
    cutoffMap ℤ a (geometricKernel a d * (1-X^d)) = 1 :=
  geometricKernel_inverse_at a d a (by
    simpa using Nat.mul_le_mul_right a (show 1 ≤ d by omega))

private theorem map_eq_mul_kernel (a d : ℕ) (hd : 0 < d) (p q : Polynomial ℤ)
    (h : cutoffMap ℤ a ((1-X^d)*p) = cutoffMap ℤ a q) :
    cutoffMap ℤ a p = cutoffMap ℤ a (q*geometricKernel a d) := by
  calc
    cutoffMap ℤ a p = cutoffMap ℤ a ((geometricKernel a d * (1-X^d)) * p) := by
      rw [map_mul, geometricKernel_inverse a d hd, one_mul]
    _ = cutoffMap ℤ a (q * geometricKernel a d) := by
      rw [mul_assoc, map_mul, h, map_mul, mul_comm]

/-- If the block starts at `r` and ends at `s`, its two compressed arguments
    are `2 X^r / (1-X^d)` and `2 X^(d-s) / (1-X^d)` below the first cutoff. -/
theorem block_arguments_below_cutoff (a d r n s : ℕ) (hd : 0 < d) (hr : r ≤ d)
    (hs : s ≤ d) (hrot : r+n*d = a+s) :
    cutoffMap ℤ a (blockLower a d r n) = cutoffMap ℤ a (2*X^r*geometricKernel a d) ∧
    cutoffMap ℤ a (blockUpper a d r n) = cutoffMap ℤ a (2*X^(d-s)*geometricKernel a d) := by
  constructor
  · apply map_eq_mul_kernel a d hd
    rw [blockLower_telescopes, map_sub, map_sub, cutoff_pow_zero a _ (by omega),
      cutoff_pow_zero a _ (by omega), sub_zero, sub_zero]
  · apply map_eq_mul_kernel a d hd
    have he : a+d-(r+n*d) = d-s := by omega
    rw [blockUpper_telescopes a d r n (by omega), he, map_sub, map_sub,
      cutoff_pow_zero a _ (by omega), cutoff_pow_zero a _ (by omega), sub_zero, sub_zero]

#print axioms blockLower_telescopes
#print axioms blockUpper_telescopes
#print axioms geometricKernel_inverse
#print axioms block_arguments_below_cutoff

end

end AIMath.Markov
