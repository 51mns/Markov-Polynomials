import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic

namespace AIMath.Markov

open LaurentPolynomial

noncomputable section

local notation "Transfer" => Matrix (Fin 2) (Fin 2) (LaurentPolynomial ℤ)

def lower (s : LaurentPolynomial ℤ) : Transfer := !![1, 0; s, 1]

def upper (s : LaurentPolynomial ℤ) : Transfer := !![1, s; 0, 1]

/-- `true` denotes the letter D and `false` the letter A. -/
def heightLetter (a b : ℤ) : Bool → Transfer
  | false => !![1, T (b-a); 1, T (b-a) + T (-a)]
  | true => !![1 + T (-a), T (b-a); 1, T (b-a)]

def shearLetter (a b r : ℤ) : Bool → Transfer
  | false => lower (T r) * upper (T (b-r))
  | true => upper (T (-r)) * lower (T (a+r))

def nextBalance (a b r : ℤ) : Bool → ℤ
  | false => r-a
  | true => r+b

def nextCount (d : ℤ) : Bool → ℤ
  | false => d
  | true => d+1

def gauge (a d r : ℤ) : Transfer := !![T (-a*d), 0; 0, T (-a*d+r)]

/-- Each letter intertwines the original matrix and its two ordered shears. -/
theorem gauge_letter (a b d r : ℤ) (letter : Bool) :
    gauge a d r * heightLetter a b letter =
      shearLetter a b r letter * gauge a (nextCount d letter) (nextBalance a b r letter) := by
  cases letter <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [gauge, heightLetter, shearLetter, upper, lower, nextCount, nextBalance,
      Matrix.mul_apply, Fin.sum_univ_two, mul_add, add_mul, -LaurentPolynomial.T_mul,
      ← LaurentPolynomial.T_add] <;>
    first | exact add_comm _ _ | ring_nf

def countD : List Bool → ℤ
  | [] => 0
  | l :: ls => nextCount (countD ls) l

def balanceAfter (a b r : ℤ) (letters : List Bool) : ℤ :=
  r - a * letters.length + (a+b) * countD letters

def shearProduct (a b r : ℤ) : List Bool → Transfer
  | [] => 1
  | l :: ls => shearLetter a b r l * shearProduct a b (nextBalance a b r l) ls

private theorem final_count (d : ℤ) (l : Bool) (ls : List Bool) :
    nextCount d l + countD ls = d + countD (l :: ls) := by
  cases l
  · rfl
  · simp [countD, nextCount]
    ring

private theorem final_balance (a b r : ℤ) (l : Bool) (ls : List Bool) :
    balanceAfter a b (nextBalance a b r l) ls = balanceAfter a b r (l :: ls) := by
  cases l <;> simp [balanceAfter, nextBalance, countD, nextCount] <;> ring

theorem shearProduct_append (a b r : ℤ) (xs ys : List Bool) :
    shearProduct a b r (xs ++ ys) =
      shearProduct a b r xs * shearProduct a b (balanceAfter a b r xs) ys := by
  induction xs generalizing r with
  | nil => simp [shearProduct, balanceAfter, countD]
  | cons l ls ih =>
    rw [List.cons_append, shearProduct, ih, final_balance, shearProduct, mul_assoc]

/-- The intertwining equality telescopes for an arbitrary finite word. -/
theorem gauge_word (a b r d : ℤ) (letters : List Bool) :
    gauge a d r * (letters.map (heightLetter a b)).prod =
      shearProduct a b r letters * gauge a (d + countD letters) (balanceAfter a b r letters) := by
  induction letters generalizing d r with
  | nil => simp [shearProduct, countD, balanceAfter]
  | cons l ls ih =>
    rw [List.map_cons, List.prod_cons, ← mul_assoc, gauge_letter, mul_assoc, ih,
      final_count, final_balance, shearProduct, mul_assoc]

def firstRow (u : LaurentPolynomial ℤ) : Transfer := !![1, u; 0, 0]

def firstColumn : Transfer := !![1, 0; 1, 0]

/-- When the word has the internal Christoffel length and letter counts, its
    shifted Laurent numerator is exactly the ordered shear product. -/
theorem height_transfer_to_shears (a b : ℤ) (letters : List Bool)
    (hcount : countD letters = a-1) (hlength : (letters.length : ℤ) = a+b-2) :
    T (a*(a-1)) * ((firstRow (T (b-a)) *
      (letters.map (heightLetter a b)).prod * firstColumn) 0 0) =
    (firstRow 1 * shearProduct a b (b-a) letters * firstColumn) 0 0 := by
  have hb : balanceAfter a b (b-a) letters = 0 := by
    rw [balanceAfter, hcount, hlength]
    ring
  have h := gauge_word a b (b-a) 0 letters
  rw [zero_add, hcount, hb] at h
  have hrow : firstRow 1 * gauge a 0 (b-a) = firstRow (T (b-a)) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [firstRow, gauge, Matrix.mul_apply, Fin.sum_univ_two]
  have hcol : gauge a (a-1) 0 * firstColumn =
      (T (-a*(a-1)) : LaurentPolynomial ℤ) • firstColumn := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [firstColumn, gauge, Matrix.mul_apply, Fin.sum_univ_two]
  have hmain := congrArg (fun M : Transfer => (firstRow 1 * M * firstColumn) 0 0) h
  change (firstRow 1 * (gauge a 0 (b-a) * (letters.map (heightLetter a b)).prod) *
      firstColumn) 0 0 =
    (firstRow 1 * (shearProduct a b (b-a) letters * gauge a (a-1) 0) * firstColumn) 0 0 at hmain
  rw [← mul_assoc (firstRow 1), hrow, ← mul_assoc (firstRow 1), mul_assoc _ (gauge a (a-1) 0),
    hcol, Matrix.mul_smul, Matrix.smul_apply, smul_eq_mul] at hmain
  rw [hmain, ← mul_assoc, ← LaurentPolynomial.T_add]
  simp

#print axioms gauge_letter
#print axioms gauge_word
#print axioms shearProduct_append
#print axioms height_transfer_to_shears

end

end AIMath.Markov
