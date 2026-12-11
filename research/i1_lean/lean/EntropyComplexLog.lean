import EntropyComplexTube

namespace AIMath.Markov

noncomputable def complexLogIncrements (p : ℂ × ℂ) : List Bool → ℂ → ℂ
  | [], z => Complex.log (1 + Complex.exp z)
  | a :: H, z => Complex.log (complexAffine (z,p) a false) +
      complexLogIncrements p H (complexRatioUpdate (z,p) a)

def complexSafeWord (p : ℂ × ℂ) : List Bool → ℂ → Prop
  | [], z => (z,p) ∈ complexTerminalGood
  | a :: H, z => (z,p) ∈ complexLetterPositive a ∧
      complexSafeWord p H (complexRatioUpdate (z,p) a)

theorem complexSafeWord_of_fold_good (p : ℂ × ℂ) (z : ℂ) (q : ℝ) (H : List Bool)
    (h : ∀ U : List Bool, (complexRatioFold p U z,p) ∈ complexRatioGood q) :
    complexSafeWord p H z := by
  induction H generalizing z with
  | nil => exact (h []).1
  | cons a H ih =>
    refine ⟨(complexRatioGood_letter (h []) a).1,ih _ ?_⟩
    intro U
    exact h (a :: U)

/-- There is one complex tilt neighborhood for which every word has safe
logarithm branches, both at every intermediate ratio and at the terminal log. -/
theorem complexSafeWord_uniform (M : ℝ) (hM : 0 ≤ M) :
    ∃ s : ℝ, 0 < s ∧ ∀ (x w : ℝ), |x| ≤ M → |w| ≤ M →
      ∀ p : ℂ × ℂ, dist p ((x : ℂ),(w : ℂ)) ≤ s → ∀ H : List Bool,
        complexSafeWord p H p.1 := by
  obtain ⟨C,q,r,s,hC,hMC,hLC,hq₀,hq₁,hr,hs,hsr,hGood,hFold⟩ := complexRatioFold_common_tube M hM
  refine ⟨s,hs,?_⟩
  intro x w hx hw p hp H
  apply complexSafeWord_of_fold_good p p.1 q H
  intro U
  let z := U.foldl (fun u a => markovRowLogRatio (Real.exp x) (Real.exp w) a u) x
  have hinit : ‖p.1 - (x : ℂ)‖ ≤ r :=
    (le_max_left (dist p.1 (x : ℂ)) (dist p.2 (w : ℂ))).trans (hp.trans hsr)
  have hxC := hx.trans hMC
  have htube := hFold x x w hxC hx hw p.1 p hinit hp U
  have hz : |z| ≤ C := by
    have h : |(z : ℝ)| ≤ max M (Real.log ((1 + 2 * Real.exp M)/Real.exp (-M))) := by
      apply markovWord_ratio_bounded (lo := Real.exp (-M)) (hi := 1 + 2 * Real.exp M)
        (Real.exp_pos _) (Real.exp_le_exp.mpr (abs_le.mp hx).1)
        (Real.exp_le_one_iff.mpr (by linarith)) (Real.exp_pos _).le
      · linarith [Real.exp_le_exp.mpr (abs_le.mp hx).2, Real.exp_le_exp.mpr (abs_le.mp hw).2,
          Real.exp_pos M]
      · linarith [Real.exp_le_exp.mpr (abs_le.mp hw).2, Real.exp_pos M]
      · exact le_max_right _ _
      · exact hx.trans (le_max_left _ _)
    exact h.trans (max_le hMC hLC)
  exact hGood (complexNear_mem_thickening z x w hz hx hw _
    (max_le_iff.mpr ⟨htube,hp.trans hsr⟩))

noncomputable def complexSuffixTransfer (p : ℂ × ℂ) : List Bool → Bool → ℂ
  | [], _ => 1
  | a :: H, src => ∑ dst : Bool, complexBlockEntry (0,p) a src dst *
        complexSuffixTransfer p H dst

noncomputable def complexStartPartition (p : ℂ × ℂ) (H : List Bool) (z : ℂ) : ℂ :=
  complexSuffixTransfer p H false + Complex.exp z * complexSuffixTransfer p H true

/-- Accumulating logarithms inside the safe tube yields a genuine logarithm of
the complex partition, not the possibly discontinuous principal log of the total. -/
theorem complex_exp_logIncrements (p : ℂ × ℂ) (H : List Bool) (z : ℂ)
    (hSafe : complexSafeWord p H z) :
    Complex.exp (complexLogIncrements p H z) = complexStartPartition p H z := by
  induction H generalizing z with
  | nil =>
    rw [complexLogIncrements, Complex.exp_log]
    · simp [complexStartPartition, complexSuffixTransfer]
    · intro he
      have h := hSafe
      change 0 < (1 + Complex.exp z).re at h
      rw [he, Complex.zero_re] at h
      exact lt_irrefl _ h
  | cons a H ih =>
    have hp := hSafe.1
    have hm := hSafe.2
    let A := complexAffine (z,p) a false
    let B := complexAffine (z,p) a true
    have hA : A ≠ 0 := Complex.slitPlane_ne_zero (complexLetterPositive_slit hp false)
    have hB : B ≠ 0 := Complex.slitPlane_ne_zero (complexLetterPositive_slit hp true)
    have hR : Complex.exp (complexRatioUpdate (z,p) a) = B / A := by
      change Complex.exp (Complex.log B - Complex.log A) = _
      rw [Complex.exp_sub, Complex.exp_log hA, Complex.exp_log hB]
    rw [complexLogIncrements, Complex.exp_add, Complex.exp_log hA, ih _ hm]
    simp only [complexStartPartition, complexSuffixTransfer, Fintype.sum_bool, hR]
    have hcancel : A * (B / A) = B := by field_simp
    change A * (_ + B/A * _) = _
    rw [mul_add, ← mul_assoc A, hcancel]
    dsimp [A,B,complexAffine,complexBlockEntry]
    ring

private theorem complexAffine_differentiableAt (f : ℂ × ℂ → ℂ) (p : ℂ × ℂ)
    (hf : DifferentiableAt ℂ f p) (a t : Bool) :
    DifferentiableAt ℂ (fun u => complexAffine (f u,u) a t) p := by
  cases a <;> cases t <;> simp [complexAffine, complexBlockEntry] <;> fun_prop

theorem complexRatioUpdate_differentiableAt (f : ℂ × ℂ → ℂ) (p : ℂ × ℂ)
    (hf : DifferentiableAt ℂ f p) (a : Bool)
    (ht : (f p,p) ∈ complexLetterPositive a) :
    DifferentiableAt ℂ (fun u => complexRatioUpdate (f u,u) a) p :=
  ((complexAffine_differentiableAt f p hf a true).clog (complexLetterPositive_slit ht true)).sub
    ((complexAffine_differentiableAt f p hf a false).clog (complexLetterPositive_slit ht false))

theorem complexLogIncrements_differentiableAt (H : List Bool) (f : ℂ × ℂ → ℂ) (p : ℂ × ℂ)
    (hf : DifferentiableAt ℂ f p) (ht : complexSafeWord p H (f p)) :
    DifferentiableAt ℂ (fun u => complexLogIncrements u H (f u)) p := by
  induction H generalizing f with
  | nil =>
    have he : DifferentiableAt ℂ (fun u => 1 + Complex.exp (f u)) p := by fun_prop
    exact he.clog (Complex.mem_slitPlane_iff.mpr (Or.inl ht))
  | cons a H ih =>
    have hstep := complexRatioUpdate_differentiableAt f p hf a ht.1
    have hinc := (complexAffine_differentiableAt f p hf a false).clog
      (complexLetterPositive_slit ht.1 false)
    exact hinc.add (ih _ hstep ht.2)

theorem complexLogIncrements_common_analytic_domain (M : ℝ) (hM : 0 ≤ M) :
    ∃ s : ℝ, 0 < s ∧ ∀ x w : ℝ, |x| ≤ M → |w| ≤ M →
      ∀ p : ℂ × ℂ, dist p ((x : ℂ),(w : ℂ)) ≤ s → ∀ H : List Bool,
        DifferentiableAt ℂ (fun u => complexLogIncrements u H u.1) p ∧
          Complex.exp (complexLogIncrements p H p.1) = complexStartPartition p H p.1 := by
  obtain ⟨s,hs,h⟩ := complexSafeWord_uniform M hM
  refine ⟨s,hs,?_⟩
  intro x w hx hw p hp H
  have hSafe := h x w hx hw p hp H
  exact ⟨complexLogIncrements_differentiableAt H Prod.fst p
    (differentiableAt_fst) hSafe, complex_exp_logIncrements p H p.1 hSafe⟩

open Set

private theorem complexLogIncrement_terminal_continuousOn :
    ContinuousOn (fun p : ComplexRatioInput => Complex.log (1 + Complex.exp p.1))
      complexTerminalGood := by
  apply ContinuousOn.clog
  · exact (continuous_const.add (Complex.continuous_exp.comp continuous_fst)).continuousOn
  · exact fun _ hp => Complex.mem_slitPlane_iff.mpr (Or.inl hp)

private theorem complexLogIncrement_continuousOn (a : Bool) :
    ContinuousOn (fun p => Complex.log (complexAffine p a false)) (complexLetterPositive a) :=
  (complexAffine_continuous _ _).continuousOn.clog
    (fun _ hp => complexLetterPositive_slit hp false)

theorem complexLogIncrements_norm_bound_on_word (S : Set ComplexRatioInput)
    (p : ℂ × ℂ) (z : ℂ) (H : List Bool) (D : ℝ)
    (hTerm : ∀ x ∈ S, ‖Complex.log (1 + Complex.exp x.1)‖ ≤ D)
    (hStep : ∀ x ∈ S, ∀ a, ‖Complex.log (complexAffine x a false)‖ ≤ D)
    (hFold : ∀ V : List Bool, (complexRatioFold p V z,p) ∈ S) :
    ‖complexLogIncrements p H z‖ ≤ ((H.length : ℝ)+1)*D := by
  induction H generalizing z with
  | nil => simpa [complexLogIncrements] using hTerm (z,p) (hFold [])
  | cons a H ih =>
    have hTail := ih (complexRatioUpdate (z,p) a) (fun V => hFold (a::V))
    rw [complexLogIncrements]
    calc
      _ ≤ _ := norm_add_le _ _
      _ ≤ D + ((H.length : ℝ)+1)*D := add_le_add (hStep (z,p) (hFold []) a) hTail
      _ = _ := by simp [List.length_cons]; ring

/-- Uniform log modulus bound on the common complex neighborhood. Linear in
the word length, including one terminal increment. -/
theorem complexLogIncrements_norm_bound (M : ℝ) (hM : 0 ≤ M) :
    ∃ s D : ℝ, 0 < s ∧ 0 ≤ D ∧ ∀ (x w : ℝ), |x| ≤ M → |w| ≤ M →
      ∀ p : ℂ × ℂ, dist p ((x : ℂ),(w : ℂ)) ≤ s → ∀ H : List Bool,
        ‖complexLogIncrements p H p.1‖ ≤ ((H.length : ℝ)+1)*D := by
  obtain ⟨C,q,r,s,hC,hMC,hLC,hq₀,hq₁,hr,hs,hsr,hGood,hFold⟩ :=
    complexRatioFold_common_tube M hM
  let K := Metric.cthickening r (complexEmbed '' realRatioBox C M)
  have hK : IsCompact K := (complexRealRatioBox_compact C M).cthickening
  obtain ⟨D₀,hD₀⟩ := hK.exists_bound_of_continuousOn
    (complexLogIncrement_terminal_continuousOn.mono (fun _ hp => (hGood hp).1))
  obtain ⟨D₁,hD₁⟩ := hK.exists_bound_of_continuousOn
    ((complexLogIncrement_continuousOn true).mono (fun _ hp => (complexRatioGood_letter (hGood hp) true).1))
  obtain ⟨D₂,hD₂⟩ := hK.exists_bound_of_continuousOn
    ((complexLogIncrement_continuousOn false).mono (fun _ hp => (complexRatioGood_letter (hGood hp) false).1))
  let D := max (max 0 D₀) (max D₁ D₂)
  refine ⟨s,D,hs,(le_max_left _ _).trans (le_max_left _ _),?_⟩
  intro x w hx hw p hp H
  apply complexLogIncrements_norm_bound_on_word K p p.1 H D
  · intro u hu
    exact (hD₀ u hu).trans ((le_max_right _ _).trans (le_max_left _ _))
  · intro u hu a
    cases a
    · exact (hD₂ u hu).trans ((le_max_right _ _).trans (le_max_right _ _))
    · exact (hD₁ u hu).trans ((le_max_left _ _).trans (le_max_right _ _))
  · intro U
    let z := U.foldl (fun u a => markovRowLogRatio (Real.exp x) (Real.exp w) a u) x
    have hinit : ‖p.1 - (x : ℂ)‖ ≤ r :=
      (le_max_left (dist p.1 (x : ℂ)) (dist p.2 (w : ℂ))).trans (hp.trans hsr)
    have hxC := hx.trans hMC
    have htube := hFold x x w hxC hx hw p.1 p hinit hp U
    have hz : |z| ≤ C := by
      apply markovWord_ratio_bounded (lo := Real.exp (-M)) (hi := 1 + 2 * Real.exp M)
        (Real.exp_pos _) (Real.exp_le_exp.mpr (abs_le.mp hx).1)
        (Real.exp_le_one_iff.mpr (by linarith)) (Real.exp_pos _).le
      · linarith [Real.exp_le_exp.mpr (abs_le.mp hx).2, Real.exp_le_exp.mpr (abs_le.mp hw).2,
          Real.exp_pos M]
      · linarith [Real.exp_le_exp.mpr (abs_le.mp hw).2, Real.exp_pos M]
      · exact hLC
      · exact hxC
    exact complexNear_mem_thickening z x w hz hx hw _
      (max_le_iff.mpr ⟨htube,hp.trans hsr⟩)

#print axioms complexSafeWord_of_fold_good
#print axioms complexSafeWord_uniform
#print axioms complex_exp_logIncrements
#print axioms complexRatioUpdate_differentiableAt
#print axioms complexLogIncrements_differentiableAt
#print axioms complexLogIncrements_common_analytic_domain
#print axioms complexLogIncrements_norm_bound_on_word
#print axioms complexLogIncrements_norm_bound
end AIMath.Markov
