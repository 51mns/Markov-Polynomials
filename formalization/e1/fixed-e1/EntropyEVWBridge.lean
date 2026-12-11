import EntropyPressureBox
import EVWRecurrence

namespace AIMath.Markov

open scoped Matrix
open scoped BigOperators

private theorem transfer_bool_not_eq_cohn (x w : ℝ) (a : Bool) (i j : Fin 2) :
    blockTransfer x w (!a) (finTwoEquiv i) (finTwoEquiv j) =
      cohnLetterW x 1 w a i j := by
  cases a <;> fin_cases i <;> fin_cases j <;> simp [blockTransfer, cohnLetterW, finTwoEquiv]

/-- E1's suffix transfer uses the opposite letter polarity from B1's EVW bridge.
The states themselves remain in the same order. -/
theorem e1_suffix_eq_cohn_rowsum (x w : ℝ) (H : List Bool) (i : Fin 2) :
    suffixTransfer x w (H.map Bool.not) (finTwoEquiv i) =
      ∑ j : Fin 2, cohnWordW x 1 w H i j := by
  induction H generalizing i with
  | nil => fin_cases i <;> simp [suffixTransfer, cohnWordW, Fin.sum_univ_two]
  | cons a H ih =>
    have hF : finTwoEquiv (0 : Fin 2) = false := rfl
    have hT : finTwoEquiv (1 : Fin 2) = true := rfl
    change (∑ dst : Bool, blockTransfer x w (!a) (finTwoEquiv i) dst *
        suffixTransfer x w (H.map Bool.not) dst) =
      ∑ j : Fin 2, (cohnLetterW x 1 w a * cohnWordW x 1 w H) i j
    rw [Fintype.sum_bool, ← hF, ← hT, ih (0 : Fin 2), ih (1 : Fin 2),
      transfer_bool_not_eq_cohn, transfer_bool_not_eq_cohn]
    simp only [Matrix.mul_apply, Fin.sum_univ_two]
    ring

/-- The finite tilted path partition is the specialized Cohn numerator.
Together with the EVW recurrence identity, this bridges the two fixed formalizations. -/
theorem entropyPartition_eq_cohnInterior (H : List Bool) (sx sy : ℝ) :
    entropyPartition Finset.univ (fullPathWeight (H.map Bool.not))
      (fullPathI (H.map Bool.not)) (fullPathK (H.map Bool.not)) sx sy =
      cohnInteriorW (Real.exp sx) 1 (Real.exp sy) H := by
  rw [entropyPartition_word_transfer, ← suffixTransfer_matrix, Fintype.sum_bool]
  simp only [ite_true, Bool.false_eq_true, if_false, one_mul]
  have hF : finTwoEquiv (0 : Fin 2) = false := rfl
  have hT : finTwoEquiv (1 : Fin 2) = true := rfl
  rw [← hF, ← hT, e1_suffix_eq_cohn_rowsum, e1_suffix_eq_cohn_rowsum]
  simp [cohnInteriorW, Matrix.mul_apply, Matrix.vecMul, Matrix.vecHead, Matrix.vecTail, Fin.sum_univ_two]
  ring

theorem entropyPartition_christoffel_eq_evw {a b : ℕ}
    (ha : 0 < a) (hb : 0 < b) (turns : List Bool)
    (hlab : fareyLabel (0,1) (1,2) turns = (a,a+b)) (sx sy : ℝ) :
    let H := (christoffelInternal a b).map Bool.not
    entropyPartition Finset.univ (fullPathWeight H) (fullPathI H) (fullPathK H) sx sy =
      evwNumerator (Real.exp sx) 1 (Real.exp sy) turns := by
  dsimp
  rw [entropyPartition_eq_cohnInterior,
    evw_exchange_eq_internal _ _ _ (Real.exp_pos _).ne' ha hb turns hlab]

/-- Uniform finite-window pressure error for the actual EVW specialized numerator,
not only for an abstract matrix product. -/
theorem evwLogPartition_uniform_box (M : ℝ) (hM : 0 ≤ M) :
    ∃ q C : ℝ, 0 < q ∧ q < 1 ∧ 0 ≤ C ∧
      ∀ sx sy : ℝ, |sx| ≤ M → |sy| ≤ M → ∀ (R : ℕ) {a b : ℕ},
      0 < a → 0 < b → ∀ turns : List Bool,
      fareyLabel (0,1) (1,2) turns = (a,a+b) →
      |Real.log (evwNumerator (Real.exp sx) 1 (Real.exp sy) turns) -
        markovWindowLogSum (Real.exp sx) (Real.exp sy) sx R []
          ((christoffelInternal a b).map Bool.not)| ≤
        ((a+b-2 : ℕ) : ℝ) * (q ^ R * C) := by
  obtain ⟨q, C, hq₁, hq₂, hC, h⟩ := entropyWordLogPartition_uniform_box M hM
  refine ⟨q, C, hq₁, hq₂, hC, ?_⟩
  intro sx sy hx hy R a b ha hb turns hlab
  have HH := h sx sy hx hy R ((christoffelInternal a b).map Bool.not)
  have hL : ((christoffelInternal a b).map Bool.not).length = a+b-2 := by simp [christoffelInternal]
  rw [hL, entropyPartition_christoffel_eq_evw ha hb turns hlab sx sy] at HH
  exact HH

#print axioms e1_suffix_eq_cohn_rowsum
#print axioms entropyPartition_eq_cohnInterior
#print axioms entropyPartition_christoffel_eq_evw
#print axioms evwLogPartition_uniform_box
end AIMath.Markov
