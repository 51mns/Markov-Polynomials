import PhaseOneCount
import StripNumerator

namespace AIMath.Markov

open Polynomial

noncomputable section

private def switchEval (m v p : ℕ) (z : ℝ) : ℝ :=
  (switchCountFormula (m-1) v p : ℝ) * 2^p * z^(startExponent true p) * (1+z)^(2*m-p) +
  (switchCountFormula (v-1) m p : ℝ) * 2^p * z^(startExponent false p) * (1+z)^(2*m-p)

private theorem eval_switch (m v p : ℕ) (z : ℝ) :
    ((↑(switchCountFormula (m-1) v p) * switchWeight m p (startExponent true p) +
      ↑(switchCountFormula (v-1) m p) * switchWeight m p (startExponent false p) : ℤ[X]).map
        (Int.castRingHom ℝ)).eval z = switchEval m v p z := by
  simp [switchEval, switchWeight]
  ring

private theorem consecutive_switch_pairs {R : Type*} [AddCommMonoid R] (f : ℕ → R) (n : ℕ) :
    ∑ p ∈ Finset.range (2*n+1), f p =
      f 0 + ∑ j ∈ Finset.range n, (f (2*j+1) + f (2*j+2)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2*(n+1)+1 = ((2*n+1)+1)+1 by omega, Finset.sum_range_succ,
      Finset.sum_range_succ, ih, Finset.sum_range_succ]
    simp only [add_assoc]

private theorem choose_step_real (m j : ℕ) (hj : j ≤ m) :
    ((j : ℝ)+1)*(m.choose (j+1) : ℝ) = ((m : ℝ)-j)*(m.choose j : ℝ) := by
  have h := congrArg (fun n : ℕ => (n : ℝ)) (Nat.choose_succ_right_eq m j)
  push_cast at h
  rw [Nat.cast_sub hj] at h
  simpa only [mul_comm] using h

private theorem jacobi_run_bracket (M V j : ℕ) (hj : j ≤ M) (z : ℝ) :
    (M.choose (j+1) : ℝ) * (V.choose j : ℝ) +
      (M.choose j : ℝ) * (V.choose j : ℝ) * (1+z) +
      (M.choose j : ℝ) * (V.choose (j+1) : ℝ) * z =
    ((M+1 : ℝ)+(V+1 : ℝ)*z) * jacobiCoeff M V j := by
  by_cases hjv : j ≤ V
  · have hM := choose_step_real M j hj
    have hV := choose_step_real V j hjv
    have hn : (j : ℝ)+1 ≠ 0 := by positivity
    unfold jacobiCoeff
    field_simp
    linear_combination (V.choose j : ℝ) * hM + (M.choose j : ℝ) * z * hV
  · have h₁ := Nat.choose_eq_zero_of_lt (show V < j by omega)
    have h₂ := Nat.choose_eq_zero_of_lt (show V < j+1 by omega)
    simp [jacobiCoeff, h₁, h₂]

private theorem eval_switch_pair (M V j : ℕ) (hj : j ≤ M) (z : ℝ) :
    switchEval (M+1) (V+1) (2*j+1) z + switchEval (M+1) (V+1) (2*j+2) z =
      4 * ((M+1 : ℝ)+(V+1 : ℝ)*z) *
        (jacobiCoeff M V j * 4^j * z^j * (1+z)^(2*(M-j))) := by
  have hodd : (2*j+1)/2 = j := by omega
  have heven : (2*j+2)/2 = j+1 := by omega
  have hnext : (2*j+2+1)/2 = j+1 := by omega
  have h₁ : 2*(M+1)-(2*j+1) = 2*(M-j)+1 := by omega
  have h₂ : 2*(M+1)-(2*j+2) = 2*(M-j) := by omega
  have h₃ : 2*j+1-(1+j) = j := by omega
  have h₄ : 2*j+2-(1+(j+1)) = j := by omega
  have h₅ : 2*j+2-(j+1) = j+1 := by omega
  have hp₁ : (2 : ℝ)^(2*j+1) = 4^j*2 := by rw [pow_succ, pow_mul]; norm_num
  have hp₂ : (2 : ℝ)^(2*j+2) = 4^j*4 := by rw [pow_add, pow_mul]; norm_num
  simp only [switchEval, switchCountFormula, Nat.add_sub_cancel, startExponent, if_true,
    Bool.false_eq_true, if_false, hodd, heven, hnext, h₁, h₂, h₃, h₄, h₅, positiveParts, Nat.cast_mul,
    hp₁, hp₂, pow_succ (1+z), pow_succ z]
  rw [show 2*j+1-(j+1) = j by omega]
  linear_combination (4 * 4^j * z^j * (1+z)^(2*(M-j))) * jacobi_run_bracket M V j hj z

private theorem jacobiCoeff_min_max (M V j : ℕ) :
    jacobiCoeff (min M V) (max M V) j = jacobiCoeff M V j := by
  rcases le_total M V with h | h
  · simp [min_eq_left h, max_eq_right h]
  · simp [jacobiCoeff, min_eq_right h, max_eq_left h, mul_comm]

private theorem eval_stripNumerator_expanded (M V : ℕ) (z : ℝ) :
    (stripNumerator (M+1) (V+1)).eval z = 4 * ((M+1 : ℝ)+(V+1 : ℝ)*z) *
      ∑ j ∈ Finset.range (M+1), jacobiCoeff M V j * 4^j * z^j * (1+z)^(2*(M-j)) := by
  simp only [stripNumerator, stripCore, eval_mul, eval_C, eval_add, eval_X, Nat.cast_add,
    Nat.cast_one, Nat.add_sub_cancel, eval_finset_sum, eval_pow, eval_one, jacobiCoeff_min_max]
  congr 1
  apply Finset.sum_subset (Finset.range_mono (by omega : min M V+1 ≤ M+1))
  intro j hj hj'
  have hM : j ≤ M := by simpa using Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hV : V < j := by
    rw [Finset.mem_range] at hj'
    omega
  simp [jacobiCoeff, Nat.choose_eq_zero_of_lt hV]

/-- The strip numerator obtained from the Christoffel transfer is the exact
    Jacobi expression whose negative roots were verified separately. -/
theorem phase_one_band_eq_jacobi {a m v : ℕ} (hm : 0 < m) (hv : 0 < v)
    (ha : a ≡ 1 [MOD (m+v)]) (hda : m+v ≤ a) :
    (bandNumerator a (m+v) m).map (Int.castRingHom ℝ) = stripNumerator m v := by
  obtain ⟨M, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  obtain ⟨V, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hv.ne'
  apply Polynomial.funext
  intro z
  rw [phase_one_band_switch_sum hm hv ha hda, Polynomial.map_sum, Polynomial.eval_finset_sum]
  simp_rw [eval_switch]
  rw [consecutive_switch_pairs, eval_stripNumerator_expanded]
  have hzero : switchEval (M+1) (V+1) 0 z = 0 := by
    simp [switchEval, switchCountFormula, positiveParts]
  rw [hzero, zero_add, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j h => eval_switch_pair M V j (Nat.lt_succ_iff.mp (Finset.mem_range.mp h)) z

#print axioms phase_one_band_eq_jacobi

end

end AIMath.Markov
