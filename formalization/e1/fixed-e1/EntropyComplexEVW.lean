import EntropyComplexCauchy
import EVWRecurrence

namespace AIMath.Markov

open scoped Matrix BigOperators

private theorem complexTransfer_bool_not_eq_cohn (p : ℂ × ℂ) (a : Bool) (i j : Fin 2) :
    complexBlockEntry (0,p) (!a) (finTwoEquiv i) (finTwoEquiv j) =
      cohnLetterW (Complex.exp p.1) 1 (Complex.exp p.2) a i j := by
  cases a <;> fin_cases i <;> fin_cases j <;>
    simp [complexBlockEntry, cohnLetterW, finTwoEquiv]

theorem complex_suffix_eq_cohn_rowsum (p : ℂ × ℂ) (H : List Bool) (i : Fin 2) :
    complexSuffixTransfer p (H.map Bool.not) (finTwoEquiv i) =
      ∑ j : Fin 2, cohnWordW (Complex.exp p.1) 1 (Complex.exp p.2) H i j := by
  induction H generalizing i with
  | nil => fin_cases i <;> simp [complexSuffixTransfer, cohnWordW, Fin.sum_univ_two]
  | cons a H ih =>
    have hF : finTwoEquiv (0 : Fin 2) = false := rfl
    have hT : finTwoEquiv (1 : Fin 2) = true := rfl
    change (∑ dst : Bool, complexBlockEntry (0,p) (!a) (finTwoEquiv i) dst *
        complexSuffixTransfer p (H.map Bool.not) dst) =
      ∑ j : Fin 2, (cohnLetterW (Complex.exp p.1) 1 (Complex.exp p.2) a *
        cohnWordW (Complex.exp p.1) 1 (Complex.exp p.2) H) i j
    rw [Fintype.sum_bool, ← hF, ← hT, ih (0 : Fin 2), ih (1 : Fin 2),
      complexTransfer_bool_not_eq_cohn, complexTransfer_bool_not_eq_cohn]
    simp only [Matrix.mul_apply, Fin.sum_univ_two]
    ring

theorem complexStartPartition_eq_cohnInterior (p : ℂ × ℂ) (H : List Bool) :
    complexStartPartition p (H.map Bool.not) p.1 =
      cohnInteriorW (Complex.exp p.1) 1 (Complex.exp p.2) H := by
  have hF : finTwoEquiv (0 : Fin 2) = false := rfl
  have hT : finTwoEquiv (1 : Fin 2) = true := rfl
  rw [complexStartPartition, ← hF, ← hT, complex_suffix_eq_cohn_rowsum, complex_suffix_eq_cohn_rowsum]
  simp [cohnInteriorW, Matrix.mul_apply, Matrix.vecMul, Matrix.vecHead, Matrix.vecTail, Fin.sum_univ_two]
  ring

/-- The uniform holomorphic branch is a logarithm of the complex EVW recurrence,
not just of an abstract transfer series. -/
theorem evwComplexLog_uniform (M : ℝ) (hM : 0 ≤ M) :
    ∃ s : ℝ, 0 < s ∧
      ∀ x w : ℝ, |x| ≤ M → |w| ≤ M → ∀ p : ℂ × ℂ, dist p ((x : ℂ),(w : ℂ)) ≤ s →
      ∀ {a b : ℕ}, 0 < a → 0 < b → ∀ turns : List Bool,
      fareyLabel (0,1) (1,2) turns = (a,a+b) →
      let H := (christoffelInternal a b).map Bool.not
      DifferentiableAt ℂ (fun u => complexLogIncrements u H u.1) p ∧
        Complex.exp (complexLogIncrements p H p.1) =
          evwNumerator (Complex.exp p.1) 1 (Complex.exp p.2) turns := by
  obtain ⟨s,hs,h⟩ := complexLogIncrements_common_analytic_domain M hM
  refine ⟨s,hs,?_⟩
  intro x w hx hw p hp a b ha hb turns hlab
  have hh := h x w hx hw p hp ((christoffelInternal a b).map Bool.not)
  dsimp
  refine ⟨hh.1,?_⟩
  rw [hh.2, complexStartPartition_eq_cohnInterior,
    evw_exchange_eq_internal _ _ _ (Complex.exp_ne_zero _) ha hb turns hlab]

/-- At real tilts the branch equals the ordinary real log of the positive
transfer partition. -/
theorem complexLogIncrements_embed (x w z : ℝ) (H : List Bool) :
    complexLogIncrements ((x : ℂ),(w : ℂ)) H z =
      (markovLogIncrements (Real.exp x) (Real.exp w) H z : ℂ) := by
  induction H generalizing z with
  | nil =>
    simp only [complexLogIncrements,markovLogIncrements,← Complex.ofReal_exp]
    rw [Complex.ofReal_log (by positivity : 0 ≤ 1 + Real.exp z), Complex.ofReal_add, Complex.ofReal_one]
  | cons a H ih =>
    have hpos (s t : Bool) : 0 < blockTransfer (Real.exp x) (Real.exp w) a s t := by
      cases a <;> cases s <;> cases t <;> simp [blockTransfer] <;> positivity
    have hh : 0 ≤ blockTransfer (Real.exp x) (Real.exp w) a false false +
      blockTransfer (Real.exp x) (Real.exp w) a true false * Real.exp z :=
      (add_pos (hpos _ _) (mul_pos (hpos _ _) (Real.exp_pos z))).le
    have hAffine := complexAffine_embed z x w a false
    have hRatio := complexRatioUpdate_embed z x w a
    change complexAffine ((z : ℂ),(x : ℂ),(w : ℂ)) a false = _ at hAffine
    change complexRatioUpdate ((z : ℂ),(x : ℂ),(w : ℂ)) a = _ at hRatio
    rw [complexLogIncrements, hAffine, hRatio, ih, ← Complex.ofReal_log hh,
      markovLogIncrements, Complex.ofReal_add]
    rfl

#print axioms complex_suffix_eq_cohn_rowsum
#print axioms evwComplexLog_uniform
#print axioms complexLogIncrements_embed
end AIMath.Markov
