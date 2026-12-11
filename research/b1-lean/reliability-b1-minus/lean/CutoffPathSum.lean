import CutoffPhases

namespace AIMath.Markov

open scoped BigOperators

noncomputable section

variable {R : Type*} [CommRing R]

private abbrev Mat (R : Type*) := Matrix (Fin 2) (Fin 2) R

/-- An upper or lower argument summed over a consecutive interval. -/
def windowSum (f : ℕ → R) (k n : ℕ) : R :=
  ∑ i ∈ Finset.range n, f (k+i)

/-- The signed number of diagonal insertions on either side of one shear. -/
def windowSigned (f : ℕ → R) (k n : ℕ) : R :=
  ∑ i ∈ Finset.range n, ((n : R)-1-2*(i : R))*f (k+i)

/-- An ordered product of two shears, after all longer products vanish. -/
def windowPairs (u l : ℕ → R) (k n : ℕ) : R :=
  ∑ i ∈ Finset.range n, u (k+i)*windowSum l (k+i+1) (n-1-i)

private theorem windowSum_succ (f : ℕ → R) (k n : ℕ) :
    windowSum f k (n+1) = f k + windowSum f (k+1) n := by
  unfold windowSum
  rw [Finset.sum_range_succ']
  simp only [Nat.add_zero, Nat.add_right_comm k]
  ac_rfl

private theorem windowSigned_succ (f : ℕ → R) (k n : ℕ) :
    windowSigned f k (n+1) =
      (n : R)*f k + windowSigned f (k+1) n - windowSum f (k+1) n := by
  unfold windowSigned windowSum
  rw [Finset.sum_range_succ', add_sub_assoc, ← Finset.sum_sub_distrib]
  simp only [Nat.cast_add, Nat.cast_one, Nat.cast_zero, Nat.add_zero, Nat.add_right_comm k]
  rw [show ((n : R)+1-1-2*0)*f k = (n : R)*f k by ring]
  rw [add_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  ring

private theorem windowPairs_succ (u l : ℕ → R) (k n : ℕ) :
    windowPairs u l k (n+1) = u k*windowSum l (k+1) n + windowPairs u l (k+1) n := by
  unfold windowPairs
  rw [Finset.sum_range_succ']
  simp only [Nat.add_zero, Nat.add_sub_cancel, Nat.sub_zero, Nat.add_right_comm k]
  rw [add_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [show n-(i+1) = n-1-i by omega]
  congr 2; omega

/-- The factor for a pair separated by a gap (g) is (n-2g). -/
def signedPairs (u l : ℕ → R) (k n : ℕ) : R :=
  ∑ i ∈ Finset.range n, u (k+i)*
    (∑ j ∈ Finset.range (n-1-i), ((n : R)-2*((j : R)+1))*l (k+i+1+j))

private theorem signedPairs_succ (u l : ℕ → R) (k n : ℕ) :
    signedPairs u l k (n+1) =
      u k*windowSigned l (k+1) n + signedPairs u l (k+1) n + windowPairs u l (k+1) n := by
  unfold signedPairs windowSigned windowPairs windowSum
  rw [Finset.sum_range_succ']
  simp only [Nat.add_zero, Nat.add_sub_cancel, Nat.sub_zero, Nat.add_right_comm k,
    Nat.cast_add, Nat.cast_one]
  have e : (∑ j ∈ Finset.range n, ((n : R)+1-2*((j : R)+1))*l (k+j+1)) =
      ∑ j ∈ Finset.range n, ((n : R)-1-2*(j : R))*l (k+j+1) := by
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [e, add_comm, add_assoc, ← Finset.sum_add_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [show n-(i+1) = n-1-i by omega, ← mul_add, ← Finset.sum_add_distrib]
  rw [show k+(i+1) = k+i+1 by omega, show k+1+(i+1) = k+i+1+1 by omega]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  ring

def windowReference (u l : ℕ → R) (k : ℕ) : ℕ → Mat R
  | 0 => 1
  | n+1 => !![1, 2*u k; 2*l k, 1] * windowReference u l (k+1) n

def windowInsertion (u l v w : ℕ → R) (q : R) (k : ℕ) : ℕ → Mat R
  | 0 => 0
  | n+1 => !![q, v k; w k, -q] * windowReference u l (k+1) n +
        !![1, 2*u k; 2*l k, 1] * windowInsertion u l v w q (k+1) n

private theorem mul_windowSum_zero {f : ℕ → R} {x : R} {k n : ℕ}
    (h : ∀ i < n, x*f (k+i) = 0) : x*windowSum f k n = 0 := by
  rw [windowSum, Finset.mul_sum]
  exact Finset.sum_eq_zero (fun i hi => h i (Finset.mem_range.mp hi))

private theorem mul_windowSigned_zero {f : ℕ → R} {x : R} {k n : ℕ}
    (h : ∀ i < n, x*f (k+i) = 0) : x*windowSigned f k n = 0 := by
  rw [windowSigned, Finset.mul_sum]
  apply Finset.sum_eq_zero
  intro i hi
  rw [mul_left_comm, h i (Finset.mem_range.mp hi), mul_zero]

private theorem mul_windowPairs_zero {u l : ℕ → R} {x : R} {k n : ℕ}
    (h : ∀ i < n, x*u (k+i) = 0) : x*windowPairs u l k n = 0 := by
  rw [windowPairs, Finset.mul_sum]
  apply Finset.sum_eq_zero
  intro i hi
  rw [← mul_assoc, h i (Finset.mem_range.mp hi), zero_mul]

private theorem mul_signedPairs_zero {u l : ℕ → R} {x : R} {k n : ℕ}
    (h : ∀ i < n, x*u (k+i) = 0) : x*signedPairs u l k n = 0 := by
  rw [signedPairs, Finset.mul_sum]
  apply Finset.sum_eq_zero
  intro i hi
  rw [← mul_assoc, h i (Finset.mem_range.mp hi), zero_mul]

/-- Only single shears and upper-then-lower pairs survive under the
    one-sided annihilation imposed by the plus phase. -/
theorem windowReference_eq {u l : ℕ → R} {k n : ℕ}
    (h : ∀ i j, k ≤ i → i < j → j < k+n → l i*u j = 0) :
    windowReference u l k n =
      !![1+4*windowPairs u l k n, 2*windowSum u k n; 2*windowSum l k n, 1] := by
  induction n generalizing k with
  | zero =>
    ext i j
    fin_cases i <;> fin_cases j <;> simp [windowReference, windowSum, windowPairs]
  | succ n ih =>
    have ht (i : ℕ) (hi : i < n) : l k*u (k+1+i) = 0 := h _ _ (by omega) (by omega) (by omega)
    have hz₁ := mul_windowSum_zero ht
    have hz₂ := mul_windowPairs_zero (l := l) ht
    rw [windowReference, ih (fun i j h₁ h₂ h₃ => h i j (by omega) h₂ (by omega)),
      windowPairs_succ, windowSum_succ, windowSum_succ]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;>
      simp only [Nat.add_comm k 1] at * <;> first | (ring; done) | linear_combination 8*hz₂ | linear_combination 4*hz₁

/-- The upper position of the surviving two-shear product supplies
    the first factor in each mixed pair sum. -/
theorem windowInsertion_eq {u l v w : ℕ → R} {q : R} {k n : ℕ}
    (h : ∀ i j, k ≤ i → i < j → j < k+n → l i*u j = 0 ∧ w i*u j = 0 ∧ l i*v j = 0) :
    windowInsertion u l v w q k n =
      !![(n : R)*q+4*q*signedPairs u l k n+2*(windowPairs v l k n+windowPairs u w k n),
        2*q*(-windowSigned u k n)+windowSum v k n;
        2*q*windowSigned l k n+windowSum w k n, -(n : R)*q] := by
  induction n generalizing k with
  | zero =>
    ext i j
    fin_cases i <;> fin_cases j <;> simp [windowInsertion, windowSum, windowSigned, windowPairs, signedPairs]
  | succ n ih =>
    have ht (i : ℕ) (hi : i < n) := h k (k+1+i) (by omega) (by omega) (by omega)
    have hlu (i : ℕ) (hi : i < n) := (ht i hi).1
    have hwu (i : ℕ) (hi : i < n) := (ht i hi).2.1
    have hlv (i : ℕ) (hi : i < n) := (ht i hi).2.2
    have hz₁ := mul_windowSum_zero hwu
    have hz₂ := mul_windowSigned_zero hlu
    have hz₃ := mul_windowSum_zero hlv
    have hz₄ := mul_windowPairs_zero (l := l) hwu
    have hz₅ := mul_signedPairs_zero (l := l) hlu
    have hz₆ := mul_windowPairs_zero (l := l) hlv
    have hz₇ := mul_windowPairs_zero (l := w) hlu
    rw [windowInsertion, windowReference_eq (fun i j h₁ h₂ h₃ => (h i j (by omega) h₂ (by omega)).1),
      ih (fun i j h₁ h₂ h₃ => h i j (by omega) h₂ (by omega)),
      signedPairs_succ, windowPairs_succ, windowPairs_succ, windowSigned_succ, windowSigned_succ,
      windowSum_succ, windowSum_succ]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Nat.cast_add] <;>
      simp only [Nat.add_comm k 1] at * <;> first | (ring; done) | linear_combination 4*hz₄+8*q*hz₅+4*hz₆+4*hz₇ |
        linear_combination 2*hz₁-4*q*hz₂+2*hz₃

theorem map_windowSum {R S : Type*} [CommRing R] [CommRing S]
    (F : R →+* S) (u : ℕ → R) (k n : ℕ) :
    F (windowSum u k n) = windowSum (F ∘ u) k n := by
  simp only [windowSum, map_sum, Function.comp_apply]

theorem map_windowSigned {R S : Type*} [CommRing R] [CommRing S]
    (F : R →+* S) (u : ℕ → R) (k n : ℕ) :
    F (windowSigned u k n) = windowSigned (F ∘ u) k n := by
  simp only [windowSigned, map_sum, map_mul, map_sub, map_natCast, map_one, map_ofNat,
    Function.comp_apply]

theorem map_windowPairs {R S : Type*} [CommRing R] [CommRing S]
    (F : R →+* S) (u l : ℕ → R) (k n : ℕ) :
    F (windowPairs u l k n) = windowPairs (F ∘ u) (F ∘ l) k n := by
  simp only [windowPairs, map_sum, map_mul, map_windowSum, Function.comp_apply]

theorem map_signedPairs {R S : Type*} [CommRing R] [CommRing S]
    (F : R →+* S) (u l : ℕ → R) (k n : ℕ) :
    F (signedPairs u l k n) = signedPairs (F ∘ u) (F ∘ l) k n := by
  simp only [signedPairs, map_sum, map_mul, map_sub, map_add, map_natCast, map_one, map_ofNat,
    Function.comp_apply]

#print axioms windowReference_eq
#print axioms windowInsertion_eq

end

end AIMath.Markov
