import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

namespace AIMath.Markov

open scoped BigOperators

variable {ι : Type*}

/-- The unnormalised directional moments of a finite exponential tilt. -/
noncomputable def moment (paths : Finset ι) (weight score : ι → ℝ)
    (k : ℕ) (t : ℝ) : ℝ :=
  ∑ i ∈ paths, (score i) ^ k * (weight i * Real.exp (t * score i))

theorem hasDerivAt_moment (paths : Finset ι) (weight score : ι → ℝ) (k : ℕ) (t : ℝ) :
    HasDerivAt (moment paths weight score k) (moment paths weight score (k + 1) t) t := by
  let term (i : ι) (u : ℝ) := score i ^ k * (weight i * Real.exp (u * score i))
  have hterm (i : ι) :
      HasDerivAt (term i) (score i ^ (k + 1) * (weight i * Real.exp (t * score i))) t := by
    have h := (Real.hasDerivAt_exp (t * score i)).comp t ((hasDerivAt_id t).mul_const (score i))
    convert (h.const_mul (weight i)).const_mul (score i ^ k) using 1
    simp only [pow_succ]
    ring
  have heq : (∑ i ∈ paths, term i) = moment paths weight score k := by
    funext u
    simp only [Finset.sum_apply, term, moment]
  rw [← heq]
  exact HasDerivAt.sum (fun i _ => hterm i)

theorem partition_pos (paths : Finset ι) (weight score : ι → ℝ) (t : ℝ)
    (h : ∀ i ∈ paths, 0 ≤ weight i) (hpos : ∃ i ∈ paths, 0 < weight i) :
    0 < moment paths weight score 0 t := by
  simp only [moment, pow_zero, one_mul]
  obtain ⟨i, hi, hwi⟩ := hpos
  exact Finset.sum_pos' (fun j hj => mul_nonneg (h j hj) (Real.exp_pos _).le)
    ⟨i, hi, mul_pos hwi (Real.exp_pos _)⟩

theorem hasDerivAt_log_partition (paths : Finset ι) (weight score : ι → ℝ) (t : ℝ)
    (h : moment paths weight score 0 t ≠ 0) :
    HasDerivAt (fun u => Real.log (moment paths weight score 0 u))
      (moment paths weight score 1 t / moment paths weight score 0 t) t := by
  simpa [div_eq_mul_inv, mul_comm] using (hasDerivAt_moment paths weight score 0 t).log h

/-- The second directional derivative is the second moment minus the squared mean. -/
theorem hasDerivAt_deriv_log_partition (paths : Finset ι) (weight score : ι → ℝ) (t : ℝ)
    (h : ∀ i ∈ paths, 0 ≤ weight i) (hpos : ∃ i ∈ paths, 0 < weight i) :
    HasDerivAt (deriv (fun u => Real.log (moment paths weight score 0 u)))
      (moment paths weight score 2 t / moment paths weight score 0 t -
        (moment paths weight score 1 t / moment paths weight score 0 t) ^ 2) t := by
  have hnz : ∀ u, moment paths weight score 0 u ≠ 0 :=
    fun u => ne_of_gt (partition_pos paths weight score u h hpos)
  have heq : deriv (fun u => Real.log (moment paths weight score 0 u)) =
      fun u => moment paths weight score 1 u / moment paths weight score 0 u :=
    funext (fun u => (hasDerivAt_log_partition paths weight score u (hnz u)).deriv)
  rw [heq]
  convert (hasDerivAt_moment paths weight score 1 t).div
    (hasDerivAt_moment paths weight score 0 t) (hnz t) using 1
  simp only [Nat.reduceAdd]
  field_simp [hnz t]

#print axioms hasDerivAt_moment
#print axioms partition_pos
#print axioms hasDerivAt_log_partition
#print axioms hasDerivAt_deriv_log_partition

end AIMath.Markov
