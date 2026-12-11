import EntropyRotation

namespace AIMath.Markov

open Filter
open scoped Topology

/-- Dropping the first and last letters from the full word and excluding wrapped
windows leaves starts r ∈ [1,T−R).  At most R+1 cyclic starts were excluded. -/
theorem rotationInterior_window_count_error (T R : ℤ) (hT : 0 ≤ T) (hR : 0 ≤ R)
    (P : ℤ → Prop) [DecidablePred P] :
    ((Finset.Ico 1 (T - R)).filter P).card ≤ ((Finset.Ico 0 T).filter P).card ∧
    (((Finset.Ico 0 T).filter P).card : ℤ) -
      (((Finset.Ico 1 (T - R)).filter P).card : ℤ) ≤ R + 1 := by
  have hsub : Finset.Ico 1 (T - R) ⊆ Finset.Ico 0 T := by
    intro r hr
    have h := Finset.mem_Ico.mp hr
    exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
  have hfiltered := Finset.filter_subset_filter P hsub
  have hdiff :
      ((Finset.Ico 0 T).filter P) \ ((Finset.Ico 1 (T - R)).filter P) ⊆
        (Finset.Ico 0 T) \ (Finset.Ico 1 (T - R)) := by
    intro r hr
    obtain ⟨hr₁,hr₂⟩ := Finset.mem_sdiff.mp hr
    obtain ⟨hr₁,hP⟩ := Finset.mem_filter.mp hr₁
    exact Finset.mem_sdiff.mpr ⟨hr₁, fun h => hr₂ (Finset.mem_filter.mpr ⟨h,hP⟩)⟩
  have h := Finset.card_mono hdiff
  rw [Finset.card_sdiff_of_subset hfiltered, Finset.card_sdiff_of_subset hsub] at h
  rw [Int.card_Ico,Int.card_Ico] at h
  simp only [sub_zero] at h
  constructor
  · exact Finset.card_mono hfiltered
  · omega

/-- Under the denominator normalization for E1 (T=a+b and b→∞),
the endpoint correction is at most (R+1)/b. -/
theorem rotationInterior_normalization_error (T R b : ℤ)
    (hT : 0 ≤ T) (hR : 0 ≤ R) (hb : 0 < b)
    (P : ℤ → Prop) [DecidablePred P] :
    |(((Finset.Ico 0 T).filter P).card : ℝ) / (b : ℝ) -
      (((Finset.Ico 1 (T - R)).filter P).card : ℝ) / (b : ℝ)| ≤
        ((R : ℝ) + 1) / (b : ℝ) := by
  obtain ⟨hmono, hdiff⟩ := rotationInterior_window_count_error T R hT hR P
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  have hmono' : (((Finset.Ico 1 (T - R)).filter P).card : ℝ) ≤
      (((Finset.Ico 0 T).filter P).card : ℝ) := by exact_mod_cast hmono
  rw [← sub_div, abs_of_nonneg (div_nonneg (sub_nonneg.mpr hmono') hb'.le)]
  apply (div_le_div_iff_of_pos_right hb').mpr
  exact_mod_cast hdiff

#print axioms rotationInterior_window_count_error
#print axioms rotationInterior_normalization_error
end AIMath.Markov
