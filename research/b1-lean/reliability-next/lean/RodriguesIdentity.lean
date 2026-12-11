import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Tactic

namespace AIMath.Markov

open Polynomial
open scoped BigOperators

noncomputable def jacobiCoeff (r s j : ℕ) : ℝ :=
  (r.choose j : ℝ) * (s.choose j : ℝ) / (j+1 : ℝ)

noncomputable def jacobiHomogeneous (r s : ℕ) : ℝ[X] :=
  ∑ j ∈ Finset.range (r+1), C (jacobiCoeff r s j) * X^j * (X-C 1)^(r-j)

theorem rodrigues_coefficient (r s j : ℕ) (hj : j ≤ r) :
    (r.choose j : ℝ) * ((r+1).descFactorial (r-j) : ℝ) * (s.descFactorial j : ℝ) =
      ((r+1).factorial : ℝ) * jacobiCoeff r s j := by
  have hn : r+1 - (r-j) = j+1 := by omega
  have hnat := Nat.factorial_mul_descFactorial (show r-j ≤ r+1 by omega)
  rw [hn, Nat.factorial_succ] at hnat
  have cast_id :
      ((j : ℝ)+1) * (j.factorial : ℝ) * ((r+1).descFactorial (r-j) : ℝ) =
        ((r+1).factorial : ℝ) := by exact_mod_cast hnat
  rw [Nat.descFactorial_eq_factorial_mul_choose s j, Nat.cast_mul]
  unfold jacobiCoeff
  have hprod := congrArg (fun z : ℝ => z * (r.choose j : ℝ) * (s.choose j : ℝ)) cast_id
  rw [← mul_div_assoc]
  apply (eq_div_iff (show (j+1 : ℝ) ≠ 0 by positivity)).2
  nlinarith only [hprod]

/-- Leibniz expansion of the differentiated endpoint product in the Jacobi strip formula. -/
theorem rodrigues_identity (r s : ℕ) (hrs : r ≤ s) :
    (Polynomial.derivative^[r]) ((X : ℝ[X])^(r+1) * (X-C 1)^s) =
      C ((r+1).factorial : ℝ) * X * (X-C 1)^(s-r) * jacobiHomogeneous r s := by
  apply Polynomial.funext
  intro y
  rw [Polynomial.iterate_derivative_mul, jacobiHomogeneous, Finset.mul_sum]
  simp only [Polynomial.eval_finset_sum]
  apply Finset.sum_congr rfl
  intro j hj
  have hj' : j ≤ r := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  have h₁ : r+1-(r-j) = j+1 := by omega
  have h₂ : s-j = (s-r)+(r-j) := by omega
  rw [Polynomial.iterate_derivative_X_pow_eq_C_mul, Polynomial.iterate_derivative_X_sub_pow, h₁, h₂]
  simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X,
    Polynomial.eval_sub, nsmul_eq_mul, Polynomial.eval_natCast, pow_add, pow_one]
  have heq := congrArg (fun z : ℝ => z * y^j * y * (y-1)^(s-r) * (y-1)^(r-j))
    (rodrigues_coefficient r s j hj')
  convert heq using 1 <;> ring

#print axioms rodrigues_identity

end AIMath.Markov
