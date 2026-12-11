import Mathlib.Analysis.Calculus.LocalExtr.Polynomial
import Mathlib.Algebra.Polynomial.Splits
import Mathlib.Tactic

namespace AIMath.Markov

open Polynomial

/-- Real splitting is preserved by differentiation, including constant polynomials. -/
theorem derivative_real_splits {p : ℝ[X]} (hp : p.Splits (RingHom.id ℝ)) :
    p.derivative.Splits (RingHom.id ℝ) := by
  apply Polynomial.splits_iff_card_roots.2
  have h₁ := Polynomial.card_roots_le_derivative p
  have h₂ := p.natDegree_derivative_le
  rw [Polynomial.splits_iff_card_roots.1 hp] at h₁
  exact le_antisymm (Polynomial.card_roots' _) (by omega)

private theorem positive_multiset_sum {s : Multiset ℝ} (hn : s ≠ 0)
    (h : ∀ a ∈ s, 0 < a) : 0 < s.sum := by
  induction s using Multiset.induction_on with
  | empty => exact (hn rfl).elim
  | cons a s _ =>
      rw [Multiset.sum_cons]
      exact add_pos_of_pos_of_nonneg (h a (by simp))
        (Multiset.sum_nonneg (fun b hb => (h b (by simp [hb])).le))

/-- For a split real polynomial the derivative cannot acquire a root outside
    the interval containing the original roots. -/
theorem derivative_roots_interval {p : ℝ[X]} (hp : p.Splits (RingHom.id ℝ)) (a b : ℝ)
    (hint : ∀ x ∈ p.roots, x ∈ Set.Icc a b) :
    ∀ x ∈ p.derivative.roots, x ∈ Set.Icc a b := by
  intro x hx
  have hdp : p.derivative ≠ 0 := Polynomial.ne_zero_of_mem_roots hx
  have hp₀ : p ≠ 0 := by rintro rfl; exact hdp (by simp)
  have hdeg : p.natDegree ≠ 0 := by
    intro h
    apply hdp
    rw [Polynomial.eq_C_of_natDegree_eq_zero h, Polynomial.derivative_C]
  have hn : p.roots ≠ 0 := by
    simpa only [Polynomial.map_id] using Polynomial.roots_ne_zero_of_splits (RingHom.id ℝ) hp hdeg
  have hz : p.derivative.eval x = 0 := Polynomial.isRoot_of_mem_roots hx
  by_contra hxout
  have hpx : p.eval x ≠ 0 :=
    fun h => hxout (hint x ((Polynomial.mem_roots hp₀).2 h))
  have hs := Polynomial.eval_derivative_eq_eval_mul_sum_of_splits hp hpx
  have hsum : (p.roots.map (fun z => 1 / (x-z))).sum = 0 :=
    (mul_eq_zero.mp (hs.symm.trans hz)).resolve_left hpx
  change ¬ (a ≤ x ∧ x ≤ b) at hxout
  rcases not_and_or.mp hxout with hl | hr
  · have hpos : 0 < (p.roots.map (fun z => -(1 / (x-z)))).sum := by
      apply positive_multiset_sum (by simpa using hn)
      intro z hz'
      obtain ⟨u, hu, rfl⟩ := Multiset.mem_map.1 hz'
      exact neg_pos.mpr (div_neg_of_pos_of_neg one_pos (sub_neg.mpr ((not_le.mp hl).trans_le (hint u hu).1)))
    have hpos' : 0 < ((p.roots.map fun z => 1 / (x-z)).map Neg.neg).sum := by
      simpa only [Multiset.map_map, Function.comp_apply] using hpos
    rw [Multiset.sum_map_neg', hsum, neg_zero] at hpos'
    exact (lt_irrefl _ hpos')
  · have hpos : 0 < (p.roots.map (fun z => 1 / (x-z))).sum := by
      apply positive_multiset_sum (by simpa using hn)
      intro z hz'
      obtain ⟨u, hu, rfl⟩ := Multiset.mem_map.1 hz'
      exact div_pos one_pos (sub_pos.mpr ((hint u hu).2.trans_lt (not_le.mp hr)))
    exact (ne_of_gt hpos) hsum

theorem iterate_derivative_splits_interval {p : ℝ[X]} (hp : p.Splits (RingHom.id ℝ))
    (a b : ℝ) (hint : ∀ x ∈ p.roots, x ∈ Set.Icc a b) (n : ℕ) :
    let f := (Polynomial.derivative^[n]) p
    f.Splits (RingHom.id ℝ) ∧ ∀ x ∈ f.roots, x ∈ Set.Icc a b := by
  induction n with
  | zero => exact ⟨hp, hint⟩
  | succ n ih =>
      simp only at ih
      rw [Function.iterate_succ_apply']
      exact ⟨derivative_real_splits ih.1, derivative_roots_interval ih.1 a b ih.2⟩

/-- The polynomials in the elementary Rodrigues construction stay real-rooted
    under every derivative and all their roots stay in the unit interval. -/
theorem rodrigues_seed_roots (r s n : ℕ) :
    let f := (Polynomial.derivative^[n]) ((X : ℝ[X])^(r+1) * (X - C 1)^s)
    f.Splits (RingHom.id ℝ) ∧ ∀ x ∈ f.roots, x ∈ Set.Icc (0 : ℝ) 1 := by
  apply iterate_derivative_splits_interval
  · exact Polynomial.splits_mul _ (Polynomial.splits_X_pow _ _)
      (Polynomial.splits_pow _ (Polynomial.splits_X_sub_C _) _)
  · intro x hx
    rw [Polynomial.roots_mul (by
      exact mul_ne_zero (pow_ne_zero _ Polynomial.X_ne_zero)
        (pow_ne_zero _ (Polynomial.X_sub_C_ne_zero _))),
      Polynomial.roots_pow, Polynomial.roots_pow, Polynomial.roots_X,
      Polynomial.roots_X_sub_C, Multiset.mem_add] at hx
    rcases hx with hl | hr
    · have e : x = 0 := by simpa using (Multiset.mem_of_mem_nsmul hl)
      simp [e]
    · have e : x = 1 := by simpa using (Multiset.mem_of_mem_nsmul hr)
      simp [e]

#print axioms derivative_real_splits
#print axioms rodrigues_seed_roots

end AIMath.Markov
