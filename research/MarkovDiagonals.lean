import Mathlib.Tactic
import Mathlib.Algebra.Polynomial.Coeff

namespace MarkovDiagonals

/-- The two inside coefficients dominate the two outside coefficients
    whenever the two pairs have a common sum. -/
def Inward (f : ℤ → ℚ) : Prop :=
  ∀ i j d : ℤ, i ≤ j → 0 ≤ d →
    f (i - d) * f (j + d) ≤ f i * f j

def smooth (f : ℤ → ℚ) (i : ℤ) : ℚ := f i + f (i - 1)

theorem inward_smooth {f : ℤ → ℚ} (hf : Inward f) : Inward (smooth f) := by
  intro i j d hij hd
  have h₁ := hf i j d hij hd
  have h₂ := hf (i - 1) (j - 1) d (by omega) hd
  have h₃ := hf (i - 1) j d (by omega) hd
  have h₄ : f (i - d) * f (j + d - 1) ≤ f i * f (j - 1) := by
    by_cases he : i = j
    · subst j
      by_cases hz : d = 0
      · simp [hz]
      · have h := hf (i - 1) i (d - 1) (by omega) (by omega)
        rw [show i - 1 - (d - 1) = i - d by omega,
            show i + (d - 1) = i + d - 1 by omega, mul_comm (f (i - 1))] at h
        exact h
    · have h := hf i (j - 1) d (by omega) hd
      rwa [show j - 1 + d = j + d - 1 by omega] at h
  rw [show i - 1 - d = i - d - 1 by omega] at h₂ h₃
  rw [show j - 1 + d = j + d - 1 by omega] at h₂
  unfold smooth
  linarith only [h₁, h₂, h₃, h₄]

open Polynomial

/-- Coefficient indexed by an integer, with zeros below degree zero. -/
def coeffAt (p : ℚ[X]) (i : ℤ) : ℚ := if 0 ≤ i then p.coeff i.toNat else 0

theorem coeffAt_mul_one_add_X (p : ℚ[X]) :
    coeffAt (p * (1 + X)) = smooth (coeffAt p) := by
  funext i
  simp only [smooth, coeffAt, mul_add, mul_one, coeff_add]
  rcases lt_trichotomy i 0 with h | rfl | h
  · simp [show ¬ 0 ≤ i by omega, show ¬ 1 ≤ i by omega]
  · norm_num [Polynomial.coeff_mul_X_zero]
  · have hi : 0 ≤ i := by omega
    have hi' : 0 ≤ i - 1 := by omega
    rw [if_pos hi, if_pos hi', if_pos hi]
    have hs : i.toNat = (i - 1).toNat + 1 := by omega
    conv_lhs => rw [hs, Polynomial.coeff_mul_X]
    rw [← hs]

theorem inward_mul_one_add_X_pow {p : ℚ[X]} (hp : Inward (coeffAt p)) (n : ℕ) :
    Inward (coeffAt (p * (1 + X) ^ n)) := by
  induction n with
  | zero => simpa using hp
  | succ n ih =>
    rw [pow_succ, ← mul_assoc, coeffAt_mul_one_add_X]
    exact inward_smooth ih

noncomputable def quadratic (A B C : ℚ) : ℚ[X] :=
  monomial 0 A + monomial 1 B + monomial 2 C

theorem coeffAt_quadratic (A B C : ℚ) (i : ℤ) :
    coeffAt (quadratic A B C) i =
      if i = 0 then A else if i = 1 then B else if i = 2 then C else 0 := by
  by_cases h : 0 ≤ i
  · simp only [coeffAt, if_pos h, quadratic, coeff_add, coeff_monomial]
    have h₀ : i.toNat = 0 ↔ i = 0 := by omega
    have h₁ : i.toNat = 1 ↔ i = 1 := by omega
    have h₂ : i.toNat = 2 ↔ i = 2 := by omega
    simp only [eq_comm (a := 0) (b := i.toNat), eq_comm (a := 1) (b := i.toNat),
      eq_comm (a := 2) (b := i.toNat), h₀, h₁, h₂]
    split_ifs <;> first | omega | ring
  · simp [coeffAt, h, show i ≠ 0 by omega, show i ≠ 1 by omega, show i ≠ 2 by omega]

theorem inward_quadratic {A B C : ℚ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (h : A * C ≤ B * B) : Inward (coeffAt (quadratic A B C)) := by
  intro i j d hij hd
  have nonneg (k : ℤ) : 0 ≤ coeffAt (quadratic A B C) k := by
    rw [coeffAt_quadratic]
    split_ifs <;> positivity
  by_cases hz : d = 0
  · simp [hz]
  by_cases hl : 0 ≤ i - d
  · by_cases hr : j + d ≤ 2
    · have hi : i = 1 := by omega
      have hj : j = 1 := by omega
      have hd' : d = 1 := by omega
      simpa [hi, hj, hd', coeffAt_quadratic] using h
    · rw [coeffAt_quadratic A B C (j + d)]
      simp only [show j + d ≠ 0 by omega, show j + d ≠ 1 by omega,
        show j + d ≠ 2 by omega, if_false, mul_zero]
      exact mul_nonneg (nonneg i) (nonneg j)
  · rw [coeffAt_quadratic A B C (i - d)]
    simp only [show i - d ≠ 0 by omega, show i - d ≠ 1 by omega,
      show i - d ≠ 2 by omega, if_false, zero_mul]
    exact mul_nonneg (nonneg i) (nonneg j)

/-- Coefficients of the quadratic factor of the third Markov diagonal. -/
noncomputable def thirdDiagonalFactor (a b : ℕ) : ℚ[X] :=
  let x : ℚ := a
  let y : ℚ := b
  quadratic ((x - 1) * (x - 2) / 2) (x * y - 4 * x + 2)
    ((y - 1) * (y - 2) / 2)

theorem thirdDiagonalFactor_inward (a b : ℕ) (ha : 0 < a) (hab : a < b) :
    Inward (coeffAt (thirdDiagonalFactor a b)) := by
  unfold thirdDiagonalFactor
  let x : ℚ := a
  let y : ℚ := b
  change Inward (coeffAt (quadratic ((x - 1) * (x - 2) / 2) (x * y - 4 * x + 2)
    ((y - 1) * (y - 2) / 2)))
  have hy₂ : 2 ≤ y := by
    dsimp [y]
    exact_mod_cast (show 2 ≤ b by omega)
  have hxy : x + 1 ≤ y := by
    have h' : ((a + 1 : ℕ) : ℚ) ≤ b := by exact_mod_cast (show a + 1 ≤ b by omega)
    simpa [x, y] using h'
  have hx₁ : x = 1 ∨ 2 ≤ x := by
    rcases (show a = 1 ∨ 2 ≤ a by omega) with h | h
    · left
      simp [x, h]
    · right
      dsimp [x]
      exact_mod_cast h
  have hyNonneg : 0 ≤ (y - 1) * (y - 2) / 2 :=
    div_nonneg (mul_nonneg (by linarith) (by linarith)) (by norm_num)
  apply inward_quadratic
  · rcases hx₁ with h | h
    · simp [h]
    · exact div_nonneg (mul_nonneg (by linarith) (by linarith)) (by norm_num)
  · rcases hx₁ with h | h
    · rw [h]
      linarith
    · nlinarith only [hxy, mul_nonneg (show 0 ≤ x - 2 by linarith) (show 0 ≤ y - 2 by linarith)]
  · exact hyNonneg
  · rcases (show a = 1 ∨ a = 2 ∨ 3 ≤ a by omega) with h | h | h
    · have hx : x = 1 := by simp [x, h]
      simpa [hx] using mul_self_nonneg (1 * y - 4 * 1 + 2)
    · have hx : x = 2 := by simp [x, h]
      simpa [hx] using mul_self_nonneg (2 * y - 4 * 2 + 2)
    · have hx : 3 ≤ x := by
        dsimp [x]
        exact_mod_cast h
      have hy : 3 ≤ y := by linarith
      have hx' : (x - 1) * (x - 2) / 2 ≤ (x - 2)^2 := by
        nlinarith only [mul_nonneg (show 0 ≤ x - 2 by linarith) (show 0 ≤ x - 3 by linarith)]
      have hy' : (y - 1) * (y - 2) / 2 ≤ (y - 2)^2 := by
        nlinarith only [mul_nonneg (show 0 ≤ y - 2 by linarith) (show 0 ≤ y - 3 by linarith)]
      have hprod := mul_le_mul hx' hy' hyNonneg (sq_nonneg (x - 2))
      have hsmall : 0 ≤ (x - 2) * (y - 2) := mul_nonneg (by linarith) (by linarith)
      have hlarge : (x - 2) * (y - 2) ≤ x * y - 4 * x + 2 := by
        nlinarith only [hxy]
      have hsquare := mul_le_mul hlarge hlarge hsmall (hsmall.trans hlarge)
      calc
        _ ≤ (x - 2) ^ 2 * (y - 2) ^ 2 := hprod
        _ = ((x - 2) * (y - 2)) ^ 2 := by ring
        _ ≤ _ := by simpa [pow_two] using hsquare

theorem thirdDiagonal_inward (a b : ℕ) (ha : 0 < a) (hab : a < b) :
    Inward (coeffAt (thirdDiagonalFactor a b * (1 + X) ^ (a + b - 5))) :=
  inward_mul_one_add_X_pow (thirdDiagonalFactor_inward a b ha hab) _

theorem thirdDiagonal_logConcave (a b : ℕ) (ha : 0 < a) (hab : a < b) (k : ℤ) :
    let p := thirdDiagonalFactor a b * (1 + X) ^ (a + b - 5)
    coeffAt p (k - 1) * coeffAt p (k + 1) ≤ coeffAt p k ^ 2 := by
  simpa [pow_two] using thirdDiagonal_inward a b ha hab k k 1 (le_refl _) (by decide)

#print axioms thirdDiagonal_logConcave

end MarkovDiagonals
