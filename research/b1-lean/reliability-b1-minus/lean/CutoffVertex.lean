import FirstCutoff

namespace AIMath.Markov

noncomputable section

/-- At height exactly equal to the first cutoff, the bivariate coefficient
    required by the diagonal comparison has one other point on its fiber. -/
theorem height_cutoff_fiber {a b : ℕ} (ha : 0 < a) (hb : 1 < b) (hab : a.Coprime b)
    (p : ℕ × ℕ) : heightUV a b p = a ↔ p = (a,1) ∨ p = (0,b+1) := by
  have h₀ : heightUV a b (a,1) = a := by
    simp [heightUV, mul_comm]
  constructor
  · intro h
    obtain ⟨k, hi, hj⟩ := height_difference ha hab (h.trans h₀.symm)
    change (p.1 : ℤ)-a = a*k at hi
    change (p.2 : ℤ)-1 = -(b*k) at hj
    have ha' : (0 : ℤ) < a := by exact_mod_cast ha
    have hb' : (1 : ℤ) < b := by exact_mod_cast hb
    have hk₁ : -1 ≤ k := by
      by_contra! hn
      have hneg := mul_pos ha' (show 0 < -1-k by omega)
      nlinarith only [hneg, hi, Int.natCast_nonneg p.1]
    have hk₂ : k ≤ 0 := by
      by_contra! hn
      have hpos := mul_nonneg (show (0 : ℤ) ≤ b by omega) (show 0 ≤ k-1 by omega)
      nlinarith only [hpos, hj, hb', Int.natCast_nonneg p.2]
    rcases (show k = -1 ∨ k = 0 by omega) with rfl | rfl
    · right
      apply Prod.ext <;> dsimp <;> omega
    · left
      apply Prod.ext <;> dsimp <;> omega
  · rintro (rfl | rfl)
    · exact h₀
    · simp only [heightUV, Nat.cast_zero, mul_zero, zero_add, Nat.cast_add, Nat.cast_one]
      ring

private theorem heightProjection_at_cutoff {R : Type*} [AddCommMonoid R]
    {a b : ℕ} (ha : 0 < a) (hb : 1 < b) (hab : a.Coprime b)
    (c : (ℕ × ℕ) →₀ R) : heightProjection a b c a = c (a,1) + c (0,b+1) := by
  unfold heightProjection
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => rw [Finsupp.mapDomain_add, Finsupp.add_apply, hf, hg,
      Finsupp.add_apply, Finsupp.add_apply, add_add_add_comm]
  | single p k =>
    rw [Finsupp.mapDomain_single, Finsupp.single_apply, Finsupp.single_apply, Finsupp.single_apply]
    have e := height_cutoff_fiber ha hb hab p
    by_cases h : p = (a,1)
    · subst p
      rw [if_pos (e.mpr (Or.inl rfl)), if_pos rfl, if_neg]
      · exact add_zero k |>.symm
      · intro hh
        have hn := congrArg Prod.fst hh
        simp at hn
        omega
    · by_cases h' : p = (0,b+1)
      · subst p
        simp [h, e.mpr (Or.inr rfl)]
      · have hn : heightUV a b p ≠ a := fun hf => (e.mp hf).elim h h'
        simp [h, h', hn]

/-- The tangent-coordinate correction at height `a` subtracts the
    independent axis contribution from the uncompressed height coefficient. -/
theorem christoffel_coeff_at_cutoff_split {a b : ℕ} (hab : a.Coprime b)
    (hlt : a < b) (h₂ : b < a+a) :
    cohnUV (christoffelInternal a b) (a,1) =
      (sandwich (uncompressedBlocks a (b-a) (b-a) (christoffelBlocks a (b-a)))).coeff a -
        ((a : ℤ)-1) := by
  have h := heightProjection_at_cutoff (by omega : 0 < a) (by omega : 1 < b) hab
    (cohnUV (christoffelInternal a b))
  rw [christoffel_height_projection_polynomial hab hlt h₂, toLaurent_coefficient,
    christoffel_axis_next_coeff hab hlt h₂] at h
  omega

theorem christoffel_coeff_at_cutoff_correction {a b : ℕ} (hab : a.Coprime b)
    (hlt : a < b) (h₂ : b < a+a) :
    let d := b-a
    cohnUV (christoffelInternal a b) (a,1) =
      (residueStrip a d).coeff a + (christoffelCutoffCorrection a d).coeff a - ((a : ℤ)-1) := by
  dsimp only
  rw [christoffel_coeff_at_cutoff_split hab hlt h₂]
  rw [christoffel_projection_coeff_correction (by omega : 0 < b-a) (by omega) (by omega)]

theorem christoffel_coeff_at_cutoff_rational {a b : ℕ} (hab : a.Coprime b)
    (hd : 2 ≤ b-a) (h₂ : b < a+a) :
    let d := b-a
    cohnUV (christoffelInternal a b) (a,1) =
      rationalBandCoeff a d a + (christoffelCutoffCorrection a d).coeff a - ((a : ℤ)-1) := by
  dsimp only
  rw [christoffel_coeff_at_cutoff_correction hab (by omega) h₂,
    residueStrip_coeff_eq_rationalBand hd (by omega) (by omega)]

#print axioms height_cutoff_fiber
#print axioms christoffel_coeff_at_cutoff_split
#print axioms christoffel_coeff_at_cutoff_correction
#print axioms christoffel_coeff_at_cutoff_rational

end

end AIMath.Markov
