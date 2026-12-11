import EntropyRegroup
import EntropyComplexReset

namespace AIMath.Markov
open scoped BigOperators

noncomputable def complexWindowKeyWeight (p : ℂ × ℂ) {R : ℕ}
    (k : MarkovWindowKey R) : ℂ :=
  complexLogIncrement (complexRatioFold p (List.ofFn k.1) 0,p) k.2

noncomputable def complexWindowRemainder (p : ℂ × ℂ) (R : ℕ) :
    List Bool → List Bool → ℂ
  | P, [] => Complex.log (1 + Complex.exp (complexRatioFold p P p.1))
  | P, a :: H =>
    (if P.length < R then complexLogIncrement (complexRatioFold p P p.1,p) a else 0) +
    complexWindowRemainder p R (P ++ [a]) H

private theorem complexDecodeEncode (R : ℕ) (V : List Bool) (a : Bool) (hV : V.length = R) :
    List.ofFn (markovEncodeWindow R V a).1 = V := by
  apply List.ext_getElem
  · simp [hV]
  · intro i _ h₂
    simp [markovEncodeWindow, List.getElem?_eq_getElem h₂]

theorem complexWindowLogSum_eq_keys_add_remainder (p : ℂ × ℂ) (R : ℕ) (P H : List Bool) :
    complexWindowLogSum p R P H =
      ((markovLateWindowKeys R P H).map (complexWindowKeyWeight p)).sum +
      complexWindowRemainder p R P H := by
  induction H generalizing P with
  | nil => simp [complexWindowLogSum, markovLateWindowKeys, complexWindowRemainder]
  | cons a H ih =>
    simp only [complexWindowLogSum, markovLateWindowKeys, complexWindowRemainder, ih, complexWindowRatio]
    by_cases h : R ≤ P.length
    · have hV : (P.drop (P.length - R)).length = R := by rw [List.length_drop]; omega
      simp only [h, if_true, not_lt_of_ge h, if_false, List.map_cons, List.sum_cons, zero_add]
      unfold complexWindowKeyWeight
      rw [complexDecodeEncode _ _ _ hV, ← add_assoc]
      rfl
    · simp only [h, if_false, lt_of_not_ge h, if_true]
      ring

theorem window_key_nsmul_grouped {ι E : Type*} [Fintype ι] [BEq ι] [LawfulBEq ι]
    [AddCommMonoid E] (keys : List ι) (weight : ι → E) :
    (keys.map weight).sum = ∑ i, keys.count i • weight i := by
  classical
  induction keys with
  | nil => simp
  | cons k keys ih =>
    simp only [List.map_cons, List.sum_cons, ih, List.count_cons]
    have hsplit (i : ι) :
        (keys.count i + (if k == i then 1 else 0)) • weight i =
          keys.count i • weight i + (if k = i then weight i else 0) := by
      by_cases h : k = i <;> simp [h, add_nsmul]
    simp_rw [hsplit, Finset.sum_add_distrib]
    rw [add_comm]
    congr 1
    simp

theorem complexWindowLogSum_eq_histogram (p : ℂ × ℂ) (R : ℕ) (P H : List Bool) :
    complexWindowLogSum p R P H =
      (∑ i : MarkovWindowKey R, ((markovLateWindowKeys R P H).count i : ℝ) •
        complexWindowKeyWeight p i) + complexWindowRemainder p R P H := by
  rw [complexWindowLogSum_eq_keys_add_remainder, window_key_nsmul_grouped]
  simp only [Nat.cast_smul_eq_nsmul]

open Set

private theorem complexWindowRemainder_bound (p : ℂ × ℂ) (D : ℝ) (hD : 0 ≤ D)
    (R : ℕ) (P H : List Bool)
    (hTerm : ∀ U, ‖Complex.log (1 + Complex.exp (complexRatioFold p U p.1))‖ ≤ D)
    (hStep : ∀ U a, ‖complexLogIncrement (complexRatioFold p U p.1,p) a‖ ≤ D) :
    ‖complexWindowRemainder p R P H‖ ≤ (((R-P.length : ℕ) : ℝ)+1)*D := by
  induction H generalizing P with
  | nil =>
    rw [complexWindowRemainder]
    exact (hTerm P).trans (by nlinarith [mul_nonneg (Nat.cast_nonneg (R-P.length)) hD])
  | cons a H ih =>
    have hT := ih (P++[a])
    rw [show (P++[a]).length = P.length+1 by simp] at hT
    by_cases ht : P.length < R
    · simp only [complexWindowRemainder, if_pos ht]
      calc
        _ ≤ _ := norm_add_le _ _
        _ ≤ D+(((R-(P.length+1) : ℕ) : ℝ)+1)*D := add_le_add (hStep P a) hT
        _ = _ := by
          rw [show R-P.length = (R-(P.length+1))+1 by omega, Nat.cast_add, Nat.cast_one]
          ring
    · simp only [complexWindowRemainder, if_neg ht, zero_add]
      rwa [Nat.sub_eq_zero_of_le (by omega : R ≤ P.length+1),
        ← Nat.sub_eq_zero_of_le (by omega : R ≤ P.length)] at hT

/-- A closed neighborhood specified by proximity to the fixed real tilt box. -/
def complexTiltBox (M s : ℝ) : Set (ℂ × ℂ) :=
  {p | ∃ x w : ℝ, |x| ≤ M ∧ |w| ≤ M ∧ dist p ((x : ℂ),(w : ℂ)) ≤ s}

theorem complexTiltBox_mono {M s t : ℝ} (hst : s ≤ t) :
    complexTiltBox M s ⊆ complexTiltBox M t :=
  fun _ ⟨x,w,hx,hw,h⟩ => ⟨x,w,hx,hw,h.trans hst⟩

/-- Common complex-tilt bounds for the finite dictionary weights and the short
and terminal remainder; these do not depend on the interior word length. -/
theorem complexWindow_uniform_bounds (M : ℝ) (hM : 0 ≤ M) :
    ∃ s D : ℝ, 0 < s ∧ 0 ≤ D ∧ ∀ p ∈ complexTiltBox M s, ∀ (R : ℕ),
      (∀ k : MarkovWindowKey R, ‖complexWindowKeyWeight p k‖ ≤ D) ∧
      (∀ H : List Bool, ‖complexWindowRemainder p R [] H‖ ≤ ((R : ℝ)+1)*D) := by
  obtain ⟨C,q,r,s,hC,hMC,hLC,hq₀,hq₁,hr,hs,hsr,hGood,hFold⟩ :=
    complexRatioFold_common_tube M hM
  let K := Metric.cthickening r (complexEmbed '' realRatioBox C M)
  have hK : IsCompact K := (complexRealRatioBox_compact C M).cthickening
  have hTerm : ContinuousOn (fun p : ComplexRatioInput => Complex.log (1+Complex.exp p.1)) K := by
    apply ContinuousOn.clog
    · exact (continuous_const.add (Complex.continuous_exp.comp continuous_fst)).continuousOn
    · exact fun _ hp => Complex.mem_slitPlane_iff.mpr (Or.inl (hGood hp).1)
  have hStep (a : Bool) : ContinuousOn (fun p => complexLogIncrement p a) K := by
    apply ContinuousOn.clog (complexAffine_continuous a false).continuousOn
    exact fun _ hp => complexLetterPositive_slit (complexRatioGood_letter (hGood hp) a).1 false
  obtain ⟨D₀,hD₀⟩ := hK.exists_bound_of_continuousOn hTerm
  obtain ⟨D₁,hD₁⟩ := hK.exists_bound_of_continuousOn (hStep true)
  obtain ⟨D₂,hD₂⟩ := hK.exists_bound_of_continuousOn (hStep false)
  let D := max (max 0 D₀) (max D₁ D₂)
  have hD : 0 ≤ D := (le_max_left _ _).trans (le_max_left _ _)
  refine ⟨s,D,hs,hD,?_⟩
  rintro p ⟨x,w,hx,hw,hp⟩ R
  have hthick (z : ℝ) (u : ℂ) (hz : |z| ≤ C) (hu : ‖u-(z : ℂ)‖ ≤ r)
      (H : List Bool) : (complexRatioFold p H u,p) ∈ K := by
    let y := H.foldl (fun v a => markovRowLogRatio (Real.exp x) (Real.exp w) a v) z
    have hy := realRatioFold_in_configured_box hM hLC hx hw hz H
    have ht := hFold z x w hz hx hw u p hu hp H
    apply complexNear_mem_thickening y x w hy hx hw
    exact max_le_iff.mpr ⟨ht,hp.trans hsr⟩
  have hstep (u : ComplexRatioInput) (hu : u ∈ K) (a : Bool) :
      ‖complexLogIncrement u a‖ ≤ D := by
    cases a
    · exact (hD₂ u hu).trans ((le_max_right _ _).trans (le_max_right _ _))
    · exact (hD₁ u hu).trans ((le_max_left _ _).trans (le_max_right _ _))
  refine ⟨fun k => hstep _ (hthick 0 0 (by simpa using hC) (by simpa using hr.le) (List.ofFn k.1)) k.2,?_⟩
  intro H
  have hinit : ‖p.1 - (x : ℂ)‖ ≤ r :=
    (le_max_left (dist p.1 (x : ℂ)) (dist p.2 (w : ℂ))).trans (hp.trans hsr)
  have hh U := hthick x p.1 (hx.trans hMC) hinit U
  apply complexWindowRemainder_bound p D hD R [] H
  · intro U
    exact (hD₀ _ (hh U)).trans ((le_max_right _ _).trans (le_max_left _ _))
  · intro U a
    exact hstep _ (hh U) a

#print axioms complexWindowLogSum_eq_keys_add_remainder
#print axioms window_key_nsmul_grouped
#print axioms complexWindowLogSum_eq_histogram
#print axioms complexWindow_uniform_bounds
end AIMath.Markov
