import FareyMechanical

namespace AIMath.Markov

abbrev FractionLabel := ℕ × ℕ

def mediant (l r : FractionLabel) : FractionLabel := (l.1+r.1, l.2+r.2)

def fareyLabel (l r : FractionLabel) : List Bool → FractionLabel
  | [] => mediant l r
  | false :: rest => fareyLabel l (mediant l r) rest
  | true :: rest => fareyLabel (mediant l r) r rest

def fareyWord (l r : List Bool) : List Bool → List Bool
  | [] => l ++ r
  | false :: rest => fareyWord l (l ++ r) rest
  | true :: rest => fareyWord (l ++ r) r rest

def fareyAdjacent (l r : FractionLabel) : Prop := l.2*r.1 = l.1*r.2+1

theorem fareyAdjacent_left {l r : FractionLabel} (h : fareyAdjacent l r) :
    fareyAdjacent l (mediant l r) := by
  dsimp [fareyAdjacent, mediant] at *
  linear_combination h

theorem fareyAdjacent_right {l r : FractionLabel} (h : fareyAdjacent l r) :
    fareyAdjacent (mediant l r) r := by
  dsimp [fareyAdjacent, mediant] at *
  linear_combination h

/-- The Christoffel word assigned by the finite Farey traversal agrees with
    the lower mechanical word of its label. -/
theorem fareyWord_eq_lower (l r : FractionLabel) (turns : List Bool)
    (hl : 0 < l.2) (hr : 0 < r.2) (hadj : fareyAdjacent l r) :
    fareyWord (lowerWord l.1 l.2) (lowerWord r.1 r.2) turns =
      lowerWord (fareyLabel l r turns).1 (fareyLabel l r turns).2 := by
  induction turns generalizing l r with
  | nil => exact (lowerWord_mediant hl hr hadj).symm
  | cons x xs ih =>
    have hpos : 0 < (mediant l r).2 := by unfold mediant; omega
    have he : lowerWord (mediant l r).1 (mediant l r).2 =
        lowerWord l.1 l.2 ++ lowerWord r.1 r.2 := lowerWord_mediant hl hr hadj
    cases x
    · rw [fareyWord, fareyLabel, ← he]
      exact ih l (mediant l r) hl hpos (fareyAdjacent_left hadj)
    · rw [fareyWord, fareyLabel, ← he]
      exact ih (mediant l r) r hpos hr (fareyAdjacent_right hadj)

def fractionCombination (i j : ℕ) (l r : FractionLabel) : FractionLabel :=
  (i*l.1+j*r.1, i*l.2+j*r.2)

private theorem left_combination {i j : ℕ} (h : j ≤ i) (l r : FractionLabel) :
    fractionCombination (i-j) j l (mediant l r) = fractionCombination i j l r := by
  apply Prod.ext <;> simp only [fractionCombination, mediant, Nat.mul_add, ← add_assoc, ← Nat.add_mul, Nat.sub_add_cancel h]

private theorem right_combination {i j : ℕ} (h : i ≤ j) (l r : FractionLabel) :
    fractionCombination i (j-i) (mediant l r) r = fractionCombination i j l r := by
  apply Prod.ext <;> simp only [fractionCombination, mediant, Nat.mul_add, add_assoc, ← Nat.add_mul,
    show i+(j-i) = j by omega]

/-- Every primitive positive pair of interval coordinates is reached by
    repeated subtraction, so no reduced interior label is omitted. -/
theorem fareyLabel_covers_combinations (i j : ℕ) (l r : FractionLabel)
    (hi : 0 < i) (hj : 0 < j) (hc : i.Coprime j) :
    ∃ turns, fareyLabel l r turns = fractionCombination i j l r := by
  rcases lt_trichotomy i j with h | h | h
  · have hcop : i.Coprime (j-i) := by
      apply Nat.coprime_add_self_right.mp
      rwa [Nat.sub_add_cancel h.le]
    obtain ⟨w, hw⟩ := fareyLabel_covers_combinations i (j-i) (mediant l r) r hi (by omega) hcop
    exact ⟨true :: w, hw.trans (right_combination h.le l r)⟩
  · subst j
    have he : i = 1 := by simpa [Nat.Coprime] using hc
    subst i
    exact ⟨[], by simp [fareyLabel, mediant, fractionCombination]⟩
  · have hcop : (i-j).Coprime j := by
      apply Nat.coprime_add_self_left.mp
      rwa [Nat.sub_add_cancel h.le]
    obtain ⟨w, hw⟩ := fareyLabel_covers_combinations (i-j) j l (mediant l r) (by omega) hj hcop
    exact ⟨false :: w, hw.trans (left_combination h.le l r)⟩
termination_by i+j
decreasing_by all_goals omega

/-- The original fraction `a/b` is labelled `a/(a+b)` for its two-letter
    word, with EVW's initial matrices at `0/1` and `1/1`. -/
theorem farey_path_of_reduced {a b : ℕ} (ha : 0 < a) (hab : a < b) (hcop : a.Coprime b) :
    ∃ turns, fareyLabel (0,1) (1,2) turns = (a,a+b) ∧
      fareyWord [false] [false,true] turns = [false] ++ christoffelInternal a b ++ [true] := by
  have hb : 0 < b := by omega
  have hco : (b-a).Coprime a := by
    apply Nat.coprime_add_self_left.mp
    rw [Nat.sub_add_cancel hab.le]
    exact hcop.symm
  obtain ⟨w, hw⟩ := fareyLabel_covers_combinations (b-a) a (0,1) (1,2) (by omega) ha hco
  have hl : fareyLabel (0,1) (1,2) w = (a,a+b) := by
    rw [hw]
    apply Prod.ext
    · simp [fractionCombination]
    · simp [fractionCombination]
      omega
  have h := fareyWord_eq_lower (0,1) (1,2) w (by decide) (by decide) (by rfl)
  rw [hl] at h
  change fareyWord [false] [false,true] w = lowerWord a (a+b) at h
  exact ⟨w, hl, h.trans (lowerWord_eq_endpoints ha hb)⟩

#print axioms fareyWord_eq_lower
#print axioms fareyLabel_covers_combinations
#print axioms farey_path_of_reduced

end AIMath.Markov
