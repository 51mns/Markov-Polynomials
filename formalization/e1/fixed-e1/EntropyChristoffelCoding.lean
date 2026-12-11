import ChristoffelBlocks
import Mathlib.Data.Rat.Floor
import Mathlib.Tactic

namespace AIMath.Markov

private theorem e1_floor_nat_div (n d : ℕ) :
    ⌊(n : ℝ) / (d : ℝ)⌋ = (n / d : ℕ) := by
  simpa only [Rat.cast_div, Rat.cast_natCast] using
    (Rat.floor_cast (α := ℝ) ((n : ℚ) / (d : ℚ))).trans
      (Rat.floor_natCast_div_natCast n d)

/-- The audited B1 internal-word digit at position i equals the actual floor difference
from full-word positions i+1 and i+2. No extra mechanical-word definition is used. -/
theorem christoffelLetter_eq_floor_increment {a b i : ℕ} (hb : 0 < b) :
    ((if christoffelLetter a b i then (1 : ℤ) else 0)) =
      ⌊((i : ℝ)+2) * ((a : ℝ) / ((a : ℝ)+(b : ℝ)))⌋ -
      ⌊((i : ℝ)+1) * ((a : ℝ) / ((a : ℝ)+(b : ℝ)))⌋ := by
  let p : ℝ := (a : ℝ) / ((a : ℝ)+(b : ℝ))
  have hp₁ : 0 ≤ p := by dsimp [p]; positivity
  have hd : 0 < (a : ℝ) + (b : ℝ) := by positivity
  have hp₂ : p ≤ 1 := (div_le_one hd).mpr (le_add_of_nonneg_right (Nat.cast_nonneg _))
  have hmono₁ : ((i : ℝ)+1) * p ≤ ((i : ℝ)+2) * p := by linarith [hp₁]
  have hmono₂ : ((i : ℝ)+2) * p ≤ ((i : ℝ)+1) * p + (1 : ℤ) := by
    push_cast
    linarith [hp₂]
  have h₁ := Int.floor_mono hmono₁
  have h₂ := Int.floor_mono hmono₂
  rw [Int.floor_add_intCast] at h₂
  have hF (j : ℕ) : ⌊(j : ℝ) * p⌋ = (a * j / (a+b) : ℕ) := by
    dsimp [p]
    convert e1_floor_nat_div (a*j) (a+b) using 2; push_cast; ring
  have ha₁ : ⌊((i : ℝ)+1) * p⌋ = ((a*(i+1)/(a+b) : ℕ) : ℤ) := by exact_mod_cast hF (i+1)
  have ha₂ : ⌊((i : ℝ)+2) * p⌋ = ((a*(i+2)/(a+b) : ℕ) : ℤ) := by exact_mod_cast hF (i+2)
  change (if christoffelLetter a b i then (1 : ℤ) else 0) =
    ⌊((i : ℝ)+2) * p⌋ - ⌊((i : ℝ)+1) * p⌋
  unfold christoffelLetter
  rw [ha₁, ha₂] at h₁ h₂ ⊢
  have hh (P : Prop) [Decidable P] :
      (if decide P then (1 : ℤ) else 0) = (if P then 1 else 0) := by simp
  rw [hh]
  split_ifs with h
  · omega
  · omega

theorem christoffelInternal_get_eq_floor_increment {a b i : ℕ}
    (hb : 0 < b) (hi : i < a+b-2) :
    (if (christoffelInternal a b)[i]'(by simpa [christoffelInternal] using hi)
      then (1 : ℤ) else 0) =
      ⌊((i : ℝ)+2) * ((a : ℝ) / ((a : ℝ)+(b : ℝ)))⌋ -
      ⌊((i : ℝ)+1) * ((a : ℝ) / ((a : ℝ)+(b : ℝ)))⌋ := by
  have he : (christoffelInternal a b)[i]'(by simpa [christoffelInternal] using hi) =
      christoffelLetter a b i := by simp [christoffelInternal]
  rw [he]
  exact christoffelLetter_eq_floor_increment hb

#print axioms christoffelLetter_eq_floor_increment
#print axioms christoffelInternal_get_eq_floor_increment
end AIMath.Markov
