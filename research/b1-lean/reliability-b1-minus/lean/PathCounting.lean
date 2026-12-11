import PhaseOneRuns

namespace AIMath.Markov

/-- The number of positive parts of size `n` with exactly `r` parts.
    The empty composition contributes only at `(0,0)`. -/
def positiveParts : ℕ → ℕ → ℕ
  | 0, 0 => 1
  | 0, _+1 => 0
  | _+1, 0 => 0
  | n+1, r+1 => n.choose r

private theorem choose_step_parts (i q : ℕ) :
    (i+1).choose q = i.choose q + positiveParts (i+1) q := by
  cases q with
  | zero => simp [positiveParts]
  | succ q => rw [Nat.choose_succ_succ, positiveParts, add_comm]

def sameCount (x : Bool) : List Bool → ℕ
  | [] => 0
  | y :: ys => (if y = x then 1 else 0) + sameCount x ys

def tailClass (n : ℕ) (x : Bool) (i j p : ℕ) : List (List Bool) :=
  (allTails n).filter fun ys =>
    sameCount x ys = i ∧ sameCount (!x) ys = j ∧ switchCount x ys = p

theorem same_count_length (x : Bool) (ys : List Bool) :
    sameCount x ys + sameCount (!x) ys = ys.length := by
  induction ys with
  | nil => rfl
  | cons y ys ih =>
    cases x <;> cases y <;> simp [sameCount] at ih ⊢ <;> omega

theorem all_tails_exact {n : ℕ} {ys : List Bool} (h : ys ∈ allTails n) : ys.length = n := by
  induction n generalizing ys with
  | zero => simpa [allTails] using h
  | succ n ih =>
    rw [allTails, List.mem_append] at h
    rcases h with h | h <;> obtain ⟨zs, hz, rfl⟩ := List.mem_map.mp h <;> simp [ih hz]

private theorem tailClass_empty (n : ℕ) (x : Bool) (i j p : ℕ) (hn : i+j ≠ n) :
    tailClass n x i j p = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro ys hy
  obtain ⟨hys, h⟩ := List.mem_filter.mp hy
  change decide (_ ∧ _ ∧ _) = true at h
  obtain ⟨hi, hj, _⟩ := of_decide_eq_true h
  exact hn (by rw [← hi, ← hj, same_count_length, all_tails_exact hys])

private theorem one_add_eq_add_one (m n : ℕ) : 1+m = n+1 ↔ m = n := by omega

private theorem tailClass_step (n : ℕ) (x : Bool) (i j p : ℕ) :
    (tailClass (n+1) x i j p).length =
      (if i = 0 then 0 else (tailClass n x (i-1) j p).length) +
      (if j = 0 ∨ p = 0 then 0 else (tailClass n (!x) (j-1) i (p-1)).length) := by
  cases x <;> cases i <;> cases j <;> cases p <;>
    simp [tailClass, allTails, List.filter_append, List.filter_map, Function.comp_def,
      sameCount, switchCount, one_add_eq_add_one, Nat.add_comm, Bool.and_comm,
      and_left_comm, and_comm]

def switchCountFormula (i j p : ℕ) : ℕ :=
  i.choose (p/2) * positiveParts j ((p+1)/2)

private theorem formula_stay_switch (i j p : ℕ) (h : 0 < i+j) :
    switchCountFormula i j p =
      (if i = 0 then 0 else switchCountFormula (i-1) j p) +
      (if j = 0 ∨ p = 0 then 0 else switchCountFormula (j-1) i (p-1)) := by
  cases p with
  | zero => cases i <;> cases j <;> simp [switchCountFormula, positiveParts] at h ⊢
  | succ p =>
    have ho : (p+1+1)/2 = p/2+1 := by omega
    cases j with
    | zero => cases i <;> simp [switchCountFormula, ho, positiveParts] at h ⊢
    | succ j =>
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, or_self,
        if_false, Nat.add_sub_cancel, switchCountFormula, ho, positiveParts]
      cases i with
      | zero =>
        generalize (p+1)/2 = q
        cases q <;> simp
      | succ i =>
        simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, if_false, Nat.add_sub_cancel]
        rw [mul_comm (j.choose (p/2)), ← add_mul]
        rw [choose_step_parts]
        rfl

/-- Binary continuations with a fixed number of equal-state letters,
    opposite-state letters and transitions are counted by a product of two
    binomial factors. This applies uniformly to both starting states. -/
theorem tail_class_count (n : ℕ) (x : Bool) (i j p : ℕ) (hn : i+j = n) :
    (tailClass n x i j p).length = switchCountFormula i j p := by
  induction n generalizing x i j p with
  | zero =>
    have hi : i = 0 := by omega
    have hj : j = 0 := by omega
    subst i j
    cases p with
    | zero => simp [tailClass, allTails, sameCount, switchCount, switchCountFormula, positiveParts]
    | succ p =>
      simp [tailClass, allTails, sameCount, switchCount, switchCountFormula]
      by_cases ht : (p+1)/2 = 0
      · have hp : p = 0 := by omega
        simp [hp, positiveParts]
      · simp [Nat.choose_eq_zero_of_lt (Nat.pos_of_ne_zero ht)]
  | succ n ih =>
    rw [tailClass_step, formula_stay_switch _ _ _ (by omega)]
    congr 1
    · split
      · rfl
      · exact ih _ _ _ _ (by omega)
    · split
      · rfl
      · exact ih _ _ _ _ (by omega)

#print axioms tail_class_count

end AIMath.Markov
