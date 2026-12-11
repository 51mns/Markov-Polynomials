import Mathlib.Tactic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

open scoped Matrix

namespace MarkovFarey

abbrev Mat (R : Type*) := Matrix (Fin 2) (Fin 2) R

variable {R : Type*} [CommRing R]

def A (u v w : R) : Mat R := !![v, u; v, u + w]
def D (u v w : R) : Mat R := !![v + w, u; v, u]

def S (M : Mat R) : R := M 0 0 + M 0 1
def T (M : Mat R) : R := M 1 0 + M 1 1
def P (u v : R) (M : Mat R) : R := v * S M + u * T M

def pairDet (L R' : Mat R) : R := S L * T R' - T L * S R'

/-- The marked transition of a Christoffel concatenation is between D and A. -/
def join (u v w : R) (L R' : Mat R) : Mat R := L * D u v w * A u v w * R'

/-- The upper-right entry, using both endpoint letters, is divisible by u. -/
theorem endpoint_entry (u v w : R) (M : Mat R) :
    (A u v w * M * D u v w) 0 1 = u * P u v M := by
  simp [A, D, S, T, P, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
  ring

/-- A formula for the child numerator using the two parent pairs. -/
theorem join_numerator (u v w : R) (L R' : Mat R) (h : v * L 0 1 = u * L 1 0) :
    P u v (join u v w L R') =
      (u + v) * P u v L * P u v R' +
      w * (v * S L * P u v R' + u * P u v L * T R') := by
  simp [join, A, D, S, T, P, Matrix.mul_apply, Fin.sum_univ_two]
  linear_combination -w * (v * (R' 0 0 + R' 0 1) + u * (R' 1 0 + R' 1 1)) * h

/-- The pair determinant between parent and child is exactly a parent
    determinant times the other parent's numerator and a single w. -/
theorem join_left_pairDet (u v w : R) (L R' : Mat R) :
    pairDet (join u v w L R') L = w * P u v R' * L.det := by
  simp [pairDet, join, A, D, S, T, P, Matrix.mul_apply, Fin.sum_univ_two, Matrix.det_fin_two]
  ring

/-- Reversing the central word gives a second expression for the same child
    when the child and parent interiors are palindromic. -/
theorem join_right_pairDet (u v w : R) (L R' : Mat R)
    (h : join u v w L R' = R' * A u v w * D u v w * L) :
    pairDet R' (join u v w L R') = w * P u v L * R'.det := by
  rw [h]
  simp [pairDet, A, D, S, T, P, Matrix.mul_apply, Fin.sum_univ_two, Matrix.det_fin_two]
  ring

inductive Letter
  | a
  | d
  deriving DecidableEq

def letterMatrix (u v w : R) : Letter → Mat R
  | .a => A u v w
  | .d => D u v w

def wordMatrix (u v w : R) (W : List Letter) : Mat R :=
  (W.map (letterMatrix u v w)).prod

theorem wordMatrix_append (u v w : R) (V W : List Letter) :
    wordMatrix u v w (V ++ W) = wordMatrix u v w V * wordMatrix u v w W := by
  simp [wordMatrix]

/-- Weighted reversal is valid even at u = 0 or v = 0. -/
theorem wordMatrix_reversal (u v w : R) (W : List Letter) :
    (wordMatrix u v w W.reverse)ᵀ * Matrix.diagonal ![v, u] =
      Matrix.diagonal ![v, u] * wordMatrix u v w W := by
  induction W with
  | nil => simp [wordMatrix]
  | cons l W ih =>
    rw [List.reverse_cons, wordMatrix_append, Matrix.transpose_mul]
    have hLetter :
        (wordMatrix u v w [l])ᵀ * Matrix.diagonal ![v, u] =
          Matrix.diagonal ![v, u] * wordMatrix u v w [l] := by
      cases l <;>
        (ext i j; fin_cases i <;> fin_cases j <;>
         simp [wordMatrix, letterMatrix, A, D, Matrix.mul_apply,
           Matrix.diagonal_apply]; ring)
    have hCons : wordMatrix u v w (l :: W) = wordMatrix u v w [l] * wordMatrix u v w W := by
      exact wordMatrix_append u v w [l] W
    rw [hCons, mul_assoc, ih, ← mul_assoc, hLetter, mul_assoc]

theorem palindrome_compat (u v w : R) (W : List Letter) (h : W.reverse = W) :
    v * wordMatrix u v w W 0 1 = u * wordMatrix u v w W 1 0 := by
  have hr := wordMatrix_reversal u v w W
  rw [h] at hr
  have he := congrArg (fun M : Mat R => M 0 1) hr
  simpa [Matrix.mul_apply, Fin.sum_univ_two, Matrix.diagonal_apply, mul_comm] using he.symm

theorem word_det (u v w : R) (W : List Letter) :
    (wordMatrix u v w W).det =
      (v * w) ^ W.count .a * (u * w) ^ W.count .d := by
  induction W with
  | nil => simp [wordMatrix]
  | cons l W ih =>
    change ((letterMatrix u v w l) * wordMatrix u v w W).det = _
    rw [Matrix.det_mul, ih]
    cases l <;> simp [letterMatrix, A, D, Matrix.det_fin_two, pow_succ] <;> ring

theorem central_word_join (u v w : R) (U V : List Letter) :
    wordMatrix u v w (U ++ [Letter.d, Letter.a] ++ V) =
      join u v w (wordMatrix u v w U) (wordMatrix u v w V) := by
  simp [join, wordMatrix, letterMatrix, List.map_append, List.prod_append, mul_assoc]

theorem central_word_numerator (u v w : R) (U V : List Letter)
    (hU : U.reverse = U) :
    let L := wordMatrix u v w U
    let R' := wordMatrix u v w V
    P u v (wordMatrix u v w (U ++ [Letter.d, Letter.a] ++ V)) =
      (u + v) * P u v L * P u v R' +
      w * (v * S L * P u v R' + u * P u v L * T R') := by
  dsimp
  rw [central_word_join]
  exact join_numerator u v w _ _ (palindrome_compat u v w U hU)

theorem central_word_left_pairDet (u v w : R) (U V : List Letter) :
    pairDet (wordMatrix u v w (U ++ [Letter.d, Letter.a] ++ V)) (wordMatrix u v w U) =
      w * P u v (wordMatrix u v w V) *
        ((v * w) ^ U.count .a * (u * w) ^ U.count .d) := by
  rw [central_word_join, ← word_det]
  exact join_left_pairDet u v w _ _

theorem central_word_right_pairDet (u v w : R) (U V : List Letter)
    (hU : U.reverse = U) (hV : V.reverse = V)
    (hChild : (U ++ [Letter.d, Letter.a] ++ V).reverse = U ++ [Letter.d, Letter.a] ++ V) :
    pairDet (wordMatrix u v w V) (wordMatrix u v w (U ++ [Letter.d, Letter.a] ++ V)) =
      w * P u v (wordMatrix u v w U) *
        ((v * w) ^ V.count .a * (u * w) ^ V.count .d) := by
  rw [central_word_join, ← word_det]
  apply join_right_pairDet
  rw [← central_word_join]
  have hn : (U ++ [Letter.d, Letter.a] ++ V).reverse = V ++ [Letter.a, Letter.d] ++ U := by
    simp [hU, hV, List.reverse_append, List.append_assoc]
  rw [← hChild, hn]
  simp [wordMatrix, letterMatrix, List.map_append, List.prod_append, mul_assoc]

/-- At the 0/1 edge, the new interior is obtained by appending A to its
    all-A parent, so the opposite numerator is the constant 1. -/
theorem append_A_pairDet (u v w : R) (M : Mat R) :
    pairDet M (M * A u v w) = w * M.det := by
  simp [pairDet, A, S, T, Matrix.mul_apply, Fin.sum_univ_two, Matrix.det_fin_two]
  ring

theorem prepend_A_numerator (u v w : R) (M : Mat R) :
    P u v (A u v w * M) = (u + v) * P u v M + w * u * T M := by
  simp [P, A, S, T, Matrix.mul_apply, Fin.sum_univ_two]
  ring

#print axioms palindrome_compat
#print axioms central_word_numerator
#print axioms central_word_left_pairDet
#print axioms central_word_right_pairDet
#print axioms append_A_pairDet

end MarkovFarey
