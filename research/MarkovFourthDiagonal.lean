import MarkovDiagonals

namespace MarkovDiagonals

open Polynomial

/-- A cubic with the outside pairs also ordered inward. -/
def CubicBounds (A B C D : ℚ) : Prop :=
  0 ≤ A ∧ 0 ≤ B ∧ 0 ≤ C ∧ 0 ≤ D ∧
    A * C ≤ B * B ∧ B * D ≤ C * C ∧ A * D ≤ B * C

noncomputable def cubic (A B C D : ℚ) : ℚ[X] :=
  monomial 0 A + monomial 1 B + monomial 2 C + monomial 3 D

theorem coeffAt_cubic (A B C D : ℚ) (i : ℤ) :
    coeffAt (cubic A B C D) i =
      if i = 0 then A else if i = 1 then B else if i = 2 then C else if i = 3 then D else 0 := by
  by_cases h : 0 ≤ i
  · simp only [coeffAt, if_pos h, cubic, coeff_add, coeff_monomial]
    have h₀ : i.toNat = 0 ↔ i = 0 := by omega
    have h₁ : i.toNat = 1 ↔ i = 1 := by omega
    have h₂ : i.toNat = 2 ↔ i = 2 := by omega
    have h₃ : i.toNat = 3 ↔ i = 3 := by omega
    simp only [eq_comm (a := 0) (b := i.toNat), eq_comm (a := 1) (b := i.toNat),
      eq_comm (a := 2) (b := i.toNat), eq_comm (a := 3) (b := i.toNat), h₀, h₁, h₂, h₃]
    split_ifs <;> first | omega | ring
  · simp [coeffAt, h, show i ≠ 0 by omega, show i ≠ 1 by omega, show i ≠ 2 by omega,
      show i ≠ 3 by omega]

theorem inward_cubic {A B C D : ℚ} (h : CubicBounds A B C D) :
    Inward (coeffAt (cubic A B C D)) := by
  obtain ⟨hA, hB, hC, hD, hleft, hright, hcross⟩ := h
  have nonneg (i : ℤ) : 0 ≤ coeffAt (cubic A B C D) i := by
    rw [coeffAt_cubic]
    split_ifs <;> positivity
  intro i j d hij hd
  by_cases hz : d = 0
  · simp [hz]
  have hrhs := mul_nonneg (nonneg i) (nonneg j)
  by_cases hl : 0 ≤ i - d
  · by_cases hr : j + d ≤ 3
    · have hd' : d = 1 := by omega
      have hcases : (i = 1 ∧ j = 1) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 2) := by omega
      rcases hcases with ⟨hi, hj⟩ | ⟨hi, hj⟩ | ⟨hi, hj⟩
      · simpa [hi, hj, hd', coeffAt_cubic] using hleft
      · simpa [hi, hj, hd', coeffAt_cubic] using hcross
      · simpa [hi, hj, hd', coeffAt_cubic] using hright
    · rw [coeffAt_cubic A B C D (j + d)]
      simp only [show j + d ≠ 0 by omega, show j + d ≠ 1 by omega,
        show j + d ≠ 2 by omega, show j + d ≠ 3 by omega, if_false, mul_zero]
      exact hrhs
  · rw [coeffAt_cubic A B C D (i - d)]
    simp only [show i - d ≠ 0 by omega, show i - d ≠ 1 by omega,
      show i - d ≠ 2 by omega, show i - d ≠ 3 by omega, if_false, zero_mul]
    exact hrhs

/-- The cubic coefficients are scaled by 6. Here m and n count the two
    letters in the interior, t counts adjacent AA, and r is the signed triple count. -/
def fourth0 (m : ℚ) : ℚ := m * (m - 1) * (m - 2)

def fourth1 (m n t r : ℚ) : ℚ :=
  3 * n * m * (m - 1) + 6 * (t * m - 2 * m * (m - 1) + r)

def fourth2 (m n t : ℚ) : ℚ :=
  3 * n * (n - 1) * m + 6 * (t * (n - 2) - 2 * m * (n - 1) + m)

def fourth3 (n : ℚ) : ℚ := n * (n - 1) * (n - 2)

/-- Signed count for the two possible ranges of run lengths. -/
def fourthR (m t : ℕ) : ℚ :=
  if t < m then (m : ℚ) - 3 * t - 1 else (t : ℚ) - 3 * m - 1

def MiddleBounds (m n t r : ℚ) : Prop :=
  let A := fourth0 m
  let B := fourth1 m n t r
  let C := fourth2 m n t
  let D := fourth3 n
  0 ≤ B ∧ 0 ≤ C ∧ A * C ≤ B * B ∧ B * D ≤ C * C ∧ A * D ≤ B * C

private theorem low_zero (x : ℚ)
    (hx : 0 ≤ x) :
    let m : ℚ := 0
    let t : ℚ := x + 1
    MiddleBounds m (m + t + 1) t (t - 3 * m - 1) := by
  dsimp [MiddleBounds]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · calc
      0 ≤ 6 * x := by positivity
      _ = _ := by unfold fourth1; ring
  · calc
      0 ≤ 6 * x ^ 2 + 6 * x := by positivity
      _ = _ := by unfold fourth2; ring
  · apply sub_nonneg.mp
    calc
      0 ≤ 36 * x ^ 2 := by positivity
      _ = _ := by simp only [fourth0, fourth1, fourth2]; ring
  · apply sub_nonneg.mp
    calc
      0 ≤ 30 * x ^ 4 + 54 * x ^ 3 + 24 * x ^ 2 := by positivity
      _ = _ := by simp only [fourth1, fourth2, fourth3]; ring
  · apply sub_nonneg.mp
    calc
      0 ≤ 36 * x ^ 3 + 36 * x ^ 2 := by positivity
      _ = _ := by simp only [fourth0, fourth1, fourth2, fourth3]; ring

private theorem low_positive (x y : ℚ)
    (hx : 0 ≤ x) (hy : 0 ≤ y) :
    let m : ℚ := x + 1
    let t : ℚ := x + y + 2
    MiddleBounds m (m + t + 1) t (t - 3 * m - 1) := by
  dsimp [MiddleBounds]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · calc
      0 ≤ 6 * x ^ 3 + 3 * x ^ 2 * y + 12 * x ^ 2 + 9 * x * y + 6 * x + 12 * y := by positivity
      _ = _ := by unfold fourth1; ring
  · calc
      0 ≤ 12 * x ^ 3 + 12 * x ^ 2 * y + 42 * x ^ 2 + 3 * x * y ^ 2 + 39 * x * y + 60 * x + 9 * y ^ 2 +
        33 * y + 30 := by positivity
      _ = _ := by unfold fourth2; ring
  · apply sub_nonneg.mp
    calc
      0 ≤ 24 * x ^ 6 + 24 * x ^ 5 * y + 102 * x ^ 5 + 6 * x ^ 4 * y ^ 2 + 141 * x ^ 4 * y +
        168 * x ^ 4 + 45 * x ^ 3 * y ^ 2 + 375 * x ^ 3 * y + 156 * x ^ 3 + 156 * x ^ 2 * y ^ 2 +
        435 * x ^ 2 * y + 96 * x ^ 2 + 225 * x * y ^ 2 + 177 * x * y + 30 * x + 144 * y ^ 2 := by positivity
      _ = _ := by simp only [fourth0, fourth1, fourth2]; ring
  · apply sub_nonneg.mp
    calc
      0 ≤ 96 * x ^ 6 + 192 * x ^ 5 * y + 696 * x ^ 5 + 144 * x ^ 4 * y ^ 2 + 1404 * x ^ 4 * y +
        2412 * x ^ 4 + 48 * x ^ 3 * y ^ 3 + 1062 * x ^ 3 * y ^ 2 + 4272 * x ^ 3 * y + 4776 * x ^ 3 +
        6 * x ^ 2 * y ^ 4 + 357 * x ^ 2 * y ^ 3 + 2739 * x ^ 2 * y ^ 2 + 6672 * x ^ 2 * y +
        5520 * x ^ 2 + 45 * x * y ^ 4 + 741 * x * y ^ 3 + 3114 * x * y ^ 2 + 5304 * x * y +
        3456 * x + 69 * y ^ 4 + 486 * y ^ 3 + 1317 * y ^ 2 + 1692 * y + 900 := by positivity
      _ = _ := by simp only [fourth1, fourth2, fourth3]; ring
  · apply sub_nonneg.mp
    calc
      0 ≤ 64 * x ^ 6 + 96 * x ^ 5 * y + 360 * x ^ 5 + 48 * x ^ 4 * y ^ 2 + 576 * x ^ 4 * y +
        892 * x ^ 4 + 8 * x ^ 3 * y ^ 3 + 306 * x ^ 3 * y ^ 2 + 1426 * x ^ 3 * y + 1164 * x ^ 3 +
        54 * x ^ 2 * y ^ 3 + 726 * x ^ 2 * y ^ 2 + 1800 * x ^ 2 * y + 772 * x ^ 2 +
        118 * x * y ^ 3 + 828 * x * y ^ 2 + 1214 * x * y + 204 * x + 108 * y ^ 3 + 396 * y ^ 2 +
        360 * y := by positivity
      _ = _ := by simp only [fourth0, fourth1, fourth2, fourth3]; ring

private theorem high_large_t (x y : ℚ)
    (hx : 0 ≤ x) (hy : 0 ≤ y) :
    let m : ℚ := x + y + 3
    let t : ℚ := x + 2
    MiddleBounds m (m + t + 1) t (m - 3 * t - 1) := by
  dsimp [MiddleBounds]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · calc
      0 ≤ 6 * x ^ 3 + 15 * x ^ 2 * y + 42 * x ^ 2 + 12 * x * y ^ 2 + 63 * x * y + 84 * x + 3 * y ^ 3 +
        21 * y ^ 2 + 66 * y + 48 := by positivity
      _ = _ := by unfold fourth1; ring
  · calc
      0 ≤ 12 * x ^ 3 + 24 * x ^ 2 * y + 90 * x ^ 2 + 15 * x * y ^ 2 + 105 * x * y + 210 * x +
        3 * y ^ 3 + 30 * y ^ 2 + 111 * y + 156 := by positivity
      _ = _ := by unfold fourth2; ring
  · apply sub_nonneg.mp
    calc
      0 ≤ 24 * x ^ 6 + 120 * x ^ 5 * y + 342 * x ^ 5 + 246 * x ^ 4 * y ^ 2 + 1353 * x ^ 4 * y +
        1890 * x ^ 4 + 264 * x ^ 3 * y ^ 3 + 2085 * x ^ 3 * y ^ 2 + 5757 * x ^ 3 * y +
        5154 * x ^ 3 + 156 * x ^ 2 * y ^ 4 + 1557 * x ^ 2 * y ^ 3 + 6357 * x ^ 2 * y ^ 2 +
        11625 * x ^ 2 * y + 7302 * x ^ 2 + 48 * x * y ^ 5 + 561 * x * y ^ 4 + 3003 * x * y ^ 3 +
        8361 * x * y ^ 2 + 11103 * x * y + 5088 * x + 6 * y ^ 6 + 78 * y ^ 5 + 513 * y ^ 4 +
        1890 * y ^ 3 + 4035 * y ^ 2 + 3954 * y + 1368 := by positivity
      _ = _ := by simp only [fourth0, fourth1, fourth2]; ring
  · apply sub_nonneg.mp
    calc
      0 ≤ 96 * x ^ 6 + 384 * x ^ 5 * y + 1464 * x ^ 5 + 624 * x ^ 4 * y ^ 2 + 4572 * x ^ 4 * y +
        9060 * x ^ 4 + 528 * x ^ 3 * y ^ 3 + 5574 * x ^ 3 * y ^ 2 + 21144 * x ^ 3 * y +
        29184 * x ^ 3 + 246 * x ^ 2 * y ^ 4 + 3333 * x ^ 2 * y ^ 3 + 18201 * x ^ 2 * y ^ 2 +
        47760 * x ^ 2 * y + 51828 * x ^ 2 + 60 * x * y ^ 5 + 981 * x * y ^ 4 + 6873 * x * y ^ 3 +
        25872 * x * y ^ 2 + 52956 * x * y + 48336 * x + 6 * y ^ 6 + 114 * y ^ 5 + 963 * y ^ 4 +
        4644 * y ^ 3 + 13557 * y ^ 2 + 23160 * y + 18576 := by positivity
      _ = _ := by simp only [fourth1, fourth2, fourth3]; ring
  · apply sub_nonneg.mp
    calc
      0 ≤ 64 * x ^ 6 + 288 * x ^ 5 * y + 936 * x ^ 5 + 528 * x ^ 4 * y ^ 2 + 3336 * x ^ 4 * y +
        5452 * x ^ 4 + 504 * x ^ 3 * y ^ 3 + 4626 * x ^ 3 * y ^ 2 + 14886 * x ^ 3 * y +
        16176 * x ^ 3 + 264 * x ^ 2 * y ^ 4 + 3120 * x ^ 2 * y ^ 3 + 14760 * x ^ 2 * y ^ 2 +
        32172 * x ^ 2 * y + 25804 * x ^ 2 + 72 * x * y ^ 5 + 1026 * x * y ^ 4 + 6312 * x * y ^ 3 +
        20448 * x * y ^ 2 + 33810 * x * y + 20976 * x + 8 * y ^ 6 + 132 * y ^ 5 + 986 * y ^ 4 +
        4188 * y ^ 3 + 10418 * y ^ 2 + 13860 * y + 6768 := by positivity
      _ = _ := by simp only [fourth0, fourth1, fourth2, fourth3]; ring

private theorem high_t_zero (x : ℚ)
    (hx : 0 ≤ x) :
    let m : ℚ := x + 3
    let t : ℚ := 0
    MiddleBounds m (m + t + 1) t (m - 3 * t - 1) := by
  dsimp [MiddleBounds]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · calc
      0 ≤ 3 * x ^ 3 + 15 * x ^ 2 + 24 * x + 12 := by positivity
      _ = _ := by unfold fourth1; ring
  · calc
      0 ≤ 3 * x ^ 3 + 18 * x ^ 2 + 33 * x + 18 := by positivity
      _ = _ := by unfold fourth2; ring
  · apply sub_nonneg.mp
    calc
      0 ≤ 6 * x ^ 6 + 54 * x ^ 5 + 195 * x ^ 4 + 360 * x ^ 3 + 357 * x ^ 2 + 180 * x + 36 := by positivity
      _ = _ := by simp only [fourth0, fourth1, fourth2]; ring
  · apply sub_nonneg.mp
    calc
      0 ≤ 6 * x ^ 6 + 66 * x ^ 5 + 285 * x ^ 4 + 606 * x ^ 3 + 645 * x ^ 2 + 300 * x + 36 := by positivity
      _ = _ := by simp only [fourth1, fourth2, fourth3]; ring
  · apply sub_nonneg.mp
    calc
      0 ≤ 8 * x ^ 6 + 84 * x ^ 5 + 350 * x ^ 4 + 732 * x ^ 3 + 794 * x ^ 2 + 408 * x + 72 := by positivity
      _ = _ := by simp only [fourth0, fourth1, fourth2, fourth3]; ring

private theorem high_t_one (x : ℚ)
    (hx : 0 ≤ x) :
    let m : ℚ := x + 3
    let t : ℚ := 1
    MiddleBounds m (m + t + 1) t (m - 3 * t - 1) := by
  dsimp [MiddleBounds]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · calc
      0 ≤ 3 * x ^ 3 + 18 * x ^ 2 + 45 * x + 30 := by positivity
      _ = _ := by unfold fourth1; ring
  · calc
      0 ≤ 3 * x ^ 3 + 24 * x ^ 2 + 69 * x + 72 := by positivity
      _ = _ := by unfold fourth2; ring
  · apply sub_nonneg.mp
    calc
      0 ≤ 6 * x ^ 6 + 66 * x ^ 5 + 348 * x ^ 4 + 1032 * x ^ 3 + 1770 * x ^ 2 + 1494 * x + 468 := by positivity
      _ = _ := by simp only [fourth0, fourth1, fourth2]; ring
  · apply sub_nonneg.mp
    calc
      0 ≤ 6 * x ^ 6 + 90 * x ^ 5 + 588 * x ^ 4 + 2148 * x ^ 3 + 4662 * x ^ 2 + 5826 * x + 3384 := by positivity
      _ = _ := by simp only [fourth1, fourth2, fourth3]; ring
  · apply sub_nonneg.mp
    calc
      0 ≤ 8 * x ^ 6 + 108 * x ^ 5 + 644 * x ^ 4 + 2148 * x ^ 3 + 4172 * x ^ 2 + 4368 * x + 1800 := by positivity
      _ = _ := by simp only [fourth0, fourth1, fourth2, fourth3]; ring

private theorem fourth0_nonneg (m : ℕ) : 0 ≤ fourth0 m := by
  unfold fourth0
  rcases (show m = 0 ∨ m = 1 ∨ 2 ≤ m by omega) with h | h | h
  · simp [h]
  · simp [h]
  · have hm : (2 : ℚ) ≤ m := by exact_mod_cast h
    exact mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)

/-- The two cones and their thin edges cover all slopes in the cubic range. -/
theorem fourth_bounds (m t : ℕ) (hsize : 4 ≤ 2 * m + t) (hneq : t ≠ m) :
    CubicBounds (fourth0 m)
      (fourth1 m (m + t + 1) t (fourthR m t))
      (fourth2 m (m + t + 1) t) (fourth3 (m + t + 1)) := by
  have hm : (0 : ℚ) ≤ m := by positivity
  have ht : (0 : ℚ) ≤ t := by positivity
  have hn : 0 ≤ fourth3 ((m : ℚ) + t + 1) := by
    have h := fourth0_nonneg (m + t + 1)
    simpa [fourth0, fourth3] using h
  have hmid : MiddleBounds m ((m : ℚ) + t + 1) t (fourthR m t) := by
    by_cases hhigh : t < m
    · simp only [fourthR, if_pos hhigh]
      rcases (show t = 0 ∨ t = 1 ∨ 2 ≤ t by omega) with h0 | h1 | hlarge
      · subst t
        by_cases hsmall : m = 2
        · subst m
          norm_num [MiddleBounds, fourth0, fourth1, fourth2, fourth3]
        · obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (show 3 ≤ m by omega)
          subst m
          simpa [add_comm] using high_t_zero (k : ℚ) (by positivity)
      · subst t
        by_cases hsmall : m = 2
        · subst m
          norm_num [MiddleBounds, fourth0, fourth1, fourth2, fourth3]
        · obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (show 3 ≤ m by omega)
          subst m
          simpa [add_comm] using high_t_one (k : ℚ) (by positivity)
      · obtain ⟨x, rfl⟩ := Nat.exists_eq_add_of_le hlarge
        obtain ⟨y, hy⟩ := Nat.exists_eq_add_of_le (show 3 + x ≤ m by omega)
        subst m
        push_cast
        convert high_large_t (x : ℚ) (y : ℚ) (by positivity) (by positivity) using 1 <;>
          ring_nf
    · simp only [fourthR, if_neg hhigh]
      by_cases hz : m = 0
      · subst m
        obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (show 1 ≤ t by omega)
        subst t
        simpa [add_comm] using low_zero (k : ℚ) (by positivity)
      · obtain ⟨x, hx⟩ := Nat.exists_eq_add_of_le (show 1 ≤ m by omega)
        subst m
        obtain ⟨y, hy⟩ := Nat.exists_eq_add_of_le (show 2 + x ≤ t by omega)
        subst t
        push_cast
        convert low_positive (x : ℚ) (y : ℚ) (by positivity) (by positivity) using 1 <;>
          ring_nf
  exact ⟨fourth0_nonneg m, hmid.1, hmid.2.1, hn, hmid.2.2⟩

noncomputable def fourthDiagonalFactor (m t : ℕ) : ℚ[X] :=
  let n : ℚ := (m : ℚ) + t + 1
  cubic (fourth0 m) (fourth1 m n t (fourthR m t)) (fourth2 m n t) (fourth3 n)

theorem fourthDiagonal_logConcave (m t : ℕ) (hsize : 4 ≤ 2 * m + t)
    (hneq : t ≠ m) (i : ℤ) :
    let p := fourthDiagonalFactor m t * (1 + X) ^ (2 * m + t - 4)
    coeffAt p (i - 1) * coeffAt p (i + 1) ≤ coeffAt p i ^ 2 := by
  have hf : Inward (coeffAt (fourthDiagonalFactor m t)) :=
    inward_cubic (fourth_bounds m t hsize hneq)
  simpa [pow_two] using inward_mul_one_add_X_pow hf (2 * m + t - 4) i i 1 (le_refl _) (by decide)

#print axioms fourthDiagonal_logConcave

end MarkovDiagonals
