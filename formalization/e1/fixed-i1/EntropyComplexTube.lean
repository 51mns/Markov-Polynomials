import EntropyPressureBox
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Topology.UniformSpace.HeineCantor

namespace AIMath.Markov
open Set
open scoped Topology

abbrev ComplexRatioInput := ℂ × (ℂ × ℂ)

def complexEmbed (p : ℝ × (ℝ × ℝ)) : ComplexRatioInput :=
  (p.1, p.2.1, p.2.2)

noncomputable def complexBlockEntry (p : ComplexRatioInput) (a s t : Bool) : ℂ :=
  (if t then Complex.exp p.2.1 else 1) +
    if s = a ∧ t = a then Complex.exp p.2.2 else 0

noncomputable def complexAffine (p : ComplexRatioInput) (a t : Bool) : ℂ :=
  complexBlockEntry p a false t + complexBlockEntry p a true t * Complex.exp p.1

noncomputable def complexRatioUpdate (p : ComplexRatioInput) (a : Bool) : ℂ :=
  Complex.log (complexAffine p a true) - Complex.log (complexAffine p a false)

noncomputable def complexRatioPartial (p : ComplexRatioInput) (a : Bool) : ℂ :=
  complexBlockEntry p a true true * Complex.exp p.1 / complexAffine p a true -
    complexBlockEntry p a true false * Complex.exp p.1 / complexAffine p a false

def realRatioBox (C M : ℝ) : Set (ℝ × (ℝ × ℝ)) :=
  Icc (-C) C ×ˢ (Icc (-M) M ×ˢ Icc (-M) M)

theorem complexEmbed_continuous : Continuous complexEmbed := by
  unfold complexEmbed
  fun_prop

theorem complexRealRatioBox_compact (C M : ℝ) :
    IsCompact (complexEmbed '' realRatioBox C M) := by
  apply IsCompact.image _ complexEmbed_continuous
  exact isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)

theorem complexBlockEntry_continuous (a s t : Bool) :
    Continuous (fun p => complexBlockEntry p a s t) := by
  cases a <;> cases s <;> cases t <;>
    simp [complexBlockEntry] <;> fun_prop

theorem complexAffine_continuous (a t : Bool) :
    Continuous (fun p => complexAffine p a t) := by
  unfold complexAffine
  exact (complexBlockEntry_continuous _ _ _).add
    ((complexBlockEntry_continuous _ _ _).mul (Complex.continuous_exp.comp continuous_fst))

theorem complexAffine_embed (z x w : ℝ) (a t : Bool) :
    complexAffine (complexEmbed (z,x,w)) a t =
      (↑(blockTransfer (Real.exp x) (Real.exp w) a false t +
        blockTransfer (Real.exp x) (Real.exp w) a true t * Real.exp z) : ℂ) := by
  cases a <;> cases t <;> simp [complexAffine, complexBlockEntry, blockTransfer, complexEmbed]

theorem complexRatioPartial_embed (z x w : ℝ) (a : Bool) :
    complexRatioPartial (complexEmbed (z,x,w)) a =
      ((blockTransfer (Real.exp x) (Real.exp w) a true true * Real.exp z /
          (blockTransfer (Real.exp x) (Real.exp w) a false true +
            blockTransfer (Real.exp x) (Real.exp w) a true true * Real.exp z) -
       blockTransfer (Real.exp x) (Real.exp w) a true false * Real.exp z /
          (blockTransfer (Real.exp x) (Real.exp w) a false false +
            blockTransfer (Real.exp x) (Real.exp w) a true false * Real.exp z) : ℝ) : ℂ) := by
  cases a <;> simp [complexRatioPartial, complexAffine, complexBlockEntry, blockTransfer, complexEmbed]

def complexLetterPositive (a : Bool) : Set ComplexRatioInput :=
  {p | 0 < (complexAffine p a true).re ∧ 0 < (complexAffine p a false).re}

theorem complexLetterPositive_open (a : Bool) : IsOpen (complexLetterPositive a) := by
  apply IsOpen.inter
  · exact isOpen_lt continuous_const (Complex.continuous_re.comp (complexAffine_continuous _ _))
  · exact isOpen_lt continuous_const (Complex.continuous_re.comp (complexAffine_continuous _ _))

theorem complexRatioPartial_continuousOn (a : Bool) :
    ContinuousOn (fun p => complexRatioPartial p a) (complexLetterPositive a) := by
  unfold complexRatioPartial
  refine (((complexBlockEntry_continuous _ _ _).mul (Complex.continuous_exp.comp continuous_fst)).continuousOn.div
      (complexAffine_continuous _ _).continuousOn ?_).sub
    (((complexBlockEntry_continuous _ _ _).mul (Complex.continuous_exp.comp continuous_fst)).continuousOn.div
      (complexAffine_continuous _ _).continuousOn ?_)
  · intro p hp h
    have h' := hp.1
    rw [h, Complex.zero_re] at h'
    exact lt_irrefl _ h'
  · intro p hp h
    have h' := hp.2
    rw [h, Complex.zero_re] at h'
    exact lt_irrefl _ h'

def complexLetterGood (a : Bool) (q : ℝ) : Set ComplexRatioInput :=
  complexLetterPositive a ∩ {p | ‖complexRatioPartial p a‖ < q}

theorem complexLetterGood_open (a : Bool) (q : ℝ) : IsOpen (complexLetterGood a q) := by
  exact (complexRatioPartial_continuousOn a).norm.isOpen_inter_preimage
    (complexLetterPositive_open a) isOpen_Iio

def complexTerminalGood : Set ComplexRatioInput :=
  {p | 0 < (1 + Complex.exp p.1).re}

theorem complexTerminalGood_open : IsOpen complexTerminalGood := by
  exact isOpen_lt continuous_const
    (Complex.continuous_re.comp (continuous_const.add (Complex.continuous_exp.comp continuous_fst)))

def complexRatioGood (q : ℝ) : Set ComplexRatioInput :=
  complexTerminalGood ∩ (complexLetterGood true q ∩ complexLetterGood false q)

theorem complexRatioGood_open (q : ℝ) : IsOpen (complexRatioGood q) :=
  complexTerminalGood_open.inter ((complexLetterGood_open _ _).inter (complexLetterGood_open _ _))

/-- A single complex neighborhood of the real state/tilt box lies in the common
right-half-plane branch domain with ratio derivative strictly smaller than one. -/
theorem complexRatio_common_branch_domain (M C : ℝ) (hM : 0 ≤ M) :
    ∃ q r : ℝ, 0 < q ∧ q < 1 ∧ 0 < r ∧
      Metric.cthickening r (complexEmbed '' realRatioBox C M) ⊆ complexRatioGood q := by
  let lo := Real.exp (-M)
  let hi := 1 + 2 * Real.exp M
  let q₀ := hi / (lo+hi)
  let q := (q₀+1)/2
  have hlo : 0 < lo := Real.exp_pos _
  have hhi : 0 < hi := by dsimp [hi]; positivity
  have hq₀ : 0 < q₀ := by dsimp [q₀]; positivity
  have hq₁ : q₀ < 1 := markovContractionFactor_lt_one hlo hhi
  have hsub : complexEmbed '' realRatioBox C M ⊆ complexRatioGood q := by
    rintro _ ⟨⟨z,x,w⟩, ⟨hz,hx,hw⟩, rfl⟩
    have h1 : lo ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have hxl : lo ≤ Real.exp x := Real.exp_le_exp.mpr hx.1
    have hrx := Real.exp_le_exp.mpr hx.2
    have hrw := Real.exp_le_exp.mpr hw.2
    have hx' : Real.exp x + Real.exp w ≤ hi := by dsimp [hi]; linarith [Real.exp_pos M]
    have h1' : 1 + Real.exp w ≤ hi := by dsimp [hi]; linarith [Real.exp_pos M]
    have hW := (Real.exp_pos w).le
    have hall (a : Bool) : complexEmbed (z,x,w) ∈ complexLetterGood a q := by
      have he := blockTransfer_interval hxl h1 hW hx' h1' a
      refine ⟨⟨?_,?_⟩,?_⟩
      · rw [complexAffine_embed, Complex.ofReal_re]
        exact add_pos (hlo.trans_le (he false true).1)
          (mul_pos (hlo.trans_le (he true true).1) (Real.exp_pos z))
      · rw [complexAffine_embed, Complex.ofReal_re]
        exact add_pos (hlo.trans_le (he false false).1)
          (mul_pos (hlo.trans_le (he true false).1) (Real.exp_pos z))
      · change ‖complexRatioPartial (complexEmbed (z,x,w)) a‖ < q
        rw [complexRatioPartial_embed, Complex.norm_real, Real.norm_eq_abs]
        exact (rowLogRatio_derivative_bound hlo (he false false) (he false true)
          (he true false) (he true true) z).trans_lt (by dsimp [q]; linarith)
    refine ⟨?_,hall true,hall false⟩
    change 0 < (1 + Complex.exp (z : ℂ)).re
    simp [← Complex.ofReal_exp]; positivity
  obtain ⟨r,hr,h⟩ := (complexRealRatioBox_compact C M).exists_cthickening_subset_open
    (complexRatioGood_open q) hsub
  exact ⟨q,r,by dsimp [q]; positivity, by dsimp [q]; linarith,hr,h⟩

theorem complexLetterPositive_slit {p : ComplexRatioInput} {a : Bool}
    (hp : p ∈ complexLetterPositive a) (t : Bool) : complexAffine p a t ∈ Complex.slitPlane :=
  Complex.mem_slitPlane_iff.mpr (Or.inl (by cases t; exact hp.2; exact hp.1))

theorem complexRatioUpdate_continuousOn (a : Bool) :
    ContinuousOn (fun p => complexRatioUpdate p a) (complexLetterPositive a) := by
  intro p hp
  have hT : ContinuousAt (fun p => complexAffine p a true) p :=
    (complexAffine_continuous a true).continuousAt
  have hF : ContinuousAt (fun p => complexAffine p a false) p :=
    (complexAffine_continuous a false).continuousAt
  have hT' : ContinuousAt (fun p => Complex.log (complexAffine p a true)) p :=
    hT.clog (complexLetterPositive_slit hp true)
  have hF' : ContinuousAt (fun p => Complex.log (complexAffine p a false)) p :=
    hF.clog (complexLetterPositive_slit hp false)
  exact (hT'.sub hF').continuousWithinAt

theorem complexAffine_z_derivative (z x w : ℂ) (a t : Bool) :
    HasDerivAt (fun u : ℂ => complexAffine (u,x,w) a t)
      (complexBlockEntry (z,x,w) a true t * Complex.exp z) z := by
  have h := ((Complex.hasDerivAt_exp z).const_mul
      (complexBlockEntry (z,x,w) a true t)).const_add
      (complexBlockEntry (z,x,w) a false t)
  exact h

theorem complexRatioUpdate_z_derivative {z x w : ℂ} (a : Bool)
    (hp : (z,x,w) ∈ complexLetterPositive a) :
    HasDerivAt (fun u : ℂ => complexRatioUpdate (u,x,w) a)
      (complexRatioPartial (z,x,w) a) z :=
  ((complexAffine_z_derivative z x w a true).clog (complexLetterPositive_slit hp true)).sub
    ((complexAffine_z_derivative z x w a false).clog (complexLetterPositive_slit hp false))

theorem complexRatioUpdate_contract_on_ball (x w z u v : ℂ) (r q : ℝ) (a : Bool)
    (hgood : ∀ s ∈ Metric.closedBall z r, (s,x,w) ∈ complexLetterGood a q)
    (hu : u ∈ Metric.closedBall z r) (hv : v ∈ Metric.closedBall z r) :
    ‖complexRatioUpdate (v,x,w) a - complexRatioUpdate (u,x,w) a‖ ≤ q * ‖v-u‖ := by
  apply Convex.norm_image_sub_le_of_norm_deriv_le
    (s := Metric.closedBall z r) (f := fun t : ℂ => complexRatioUpdate (t,x,w) a) _ _
    (convex_closedBall z r) hu hv
  · intro s hs
    exact (complexRatioUpdate_z_derivative a (hgood s hs).1).differentiableAt
  · intro s hs
    rw [(complexRatioUpdate_z_derivative a (hgood s hs).1).deriv]
    exact (hgood s hs).2.le

theorem complexRatioGood_letter {p : ComplexRatioInput} {q : ℝ}
    (h : p ∈ complexRatioGood q) (a : Bool) : p ∈ complexLetterGood a q := by
  cases a
  · exact h.2.2
  · exact h.2.1

theorem complexBase_mem_thickening {C M r : ℝ} (hr : 0 ≤ r) (z x w : ℝ)
    (hz : |z| ≤ C) (hx : |x| ≤ M) (hw : |w| ≤ M) :
    complexEmbed (z,x,w) ∈ Metric.cthickening r (complexEmbed '' realRatioBox C M) :=
  Metric.mem_cthickening_of_dist_le _ _ _ _
    ⟨(z,x,w),⟨abs_le.mp hz, abs_le.mp hx, abs_le.mp hw⟩,rfl⟩ (by simpa using hr)

theorem complexNear_mem_thickening {C M r : ℝ} (z x w : ℝ)
    (hz : |z| ≤ C) (hx : |x| ≤ M) (hw : |w| ≤ M) (p : ComplexRatioInput)
    (hp : dist p (complexEmbed (z,x,w)) ≤ r) :
    p ∈ Metric.cthickening r (complexEmbed '' realRatioBox C M) :=
  Metric.mem_cthickening_of_dist_le _ _ _ _
    ⟨(z,x,w),⟨abs_le.mp hz, abs_le.mp hx, abs_le.mp hw⟩,rfl⟩ hp

/-- A prescribed perturbation budget is respected on the entire common real box,
uniformly over all words, since there are just two local letter maps. -/
theorem complexRatioUpdate_uniformTilt (M C r q η : ℝ) (hr : 0 < r) (hη : 0 < η)
    (h : Metric.cthickening r (complexEmbed '' realRatioBox C M) ⊆ complexRatioGood q) :
    ∃ s : ℝ, 0 < s ∧ s ≤ r ∧
      ∀ (z x w : ℝ), |z| ≤ C → |x| ≤ M → |w| ≤ M → ∀ (p : ℂ × ℂ),
        dist p ((x : ℂ),(w : ℂ)) ≤ s → ∀ a,
        ‖complexRatioUpdate ((z : ℂ),p) a - complexRatioUpdate (complexEmbed (z,x,w)) a‖ ≤ η := by
  let K := Metric.cthickening r (complexEmbed '' realRatioBox C M)
  have hK : IsCompact K := (complexRealRatioBox_compact C M).cthickening
  let U : ComplexRatioInput → ℂ × ℂ := fun p => (complexRatioUpdate p true,complexRatioUpdate p false)
  have hU : ContinuousOn U K :=
    ((complexRatioUpdate_continuousOn true).mono (fun p hp => (complexRatioGood_letter (h hp) true).1)).prodMk
      ((complexRatioUpdate_continuousOn false).mono (fun p hp => (complexRatioGood_letter (h hp) false).1))
  obtain ⟨d, hd, hdist⟩ := Metric.uniformContinuousOn_iff_le.mp
    (hK.uniformContinuousOn_of_continuous hU) η hη
  let s := min d r
  refine ⟨s,lt_min hd hr,min_le_right _ _,?_⟩
  intro z x w hz hx hw p hp a
  have he : dist ((z : ℂ),p) (complexEmbed (z,x,w)) ≤ s := by
    simpa only [complexEmbed, dist_prod_same_left] using hp
  have h₁ := complexNear_mem_thickening z x w hz hx hw _ (he.trans (min_le_right _ _))
  have h₂ := complexBase_mem_thickening hr.le z x w hz hx hw
  have hv := hdist _ h₁ _ h₂ (he.trans (min_le_left _ _))
  change max (dist (complexRatioUpdate ((z : ℂ),p) true)
    (complexRatioUpdate (complexEmbed (z,x,w)) true))
    (dist (complexRatioUpdate ((z : ℂ),p) false)
    (complexRatioUpdate (complexEmbed (z,x,w)) false)) ≤ η at hv
  cases a
  · exact (max_le_iff.mp hv).2
  · exact (max_le_iff.mp hv).1

theorem complexRatioUpdate_embed (z x w : ℝ) (a : Bool) :
    complexRatioUpdate (complexEmbed (z,x,w)) a =
      (markovRowLogRatio (Real.exp x) (Real.exp w) a z : ℂ) := by
  have he (s t : Bool) : 0 <
      blockTransfer (Real.exp x) (Real.exp w) a s t := by
    cases a <;> cases s <;> cases t <;> simp [blockTransfer] <;> positivity
  unfold complexRatioUpdate markovRowLogRatio rowLogRatio
  rw [complexAffine_embed, complexAffine_embed, Complex.ofReal_sub]
  have hh (t : Bool) :
      0 ≤ blockTransfer (Real.exp x) (Real.exp w) a false t +
        blockTransfer (Real.exp x) (Real.exp w) a true t * Real.exp z :=
    (add_pos (he _ _) (mul_pos (he _ _) (Real.exp_pos z))).le
  rw [Complex.ofReal_log (hh true), Complex.ofReal_log (hh false)]

noncomputable def complexRatioFold (p : ℂ × ℂ) (H : List Bool) (z : ℂ) : ℂ :=
  H.foldl (fun u a => complexRatioUpdate (u,p) a) z

/-- Uniform tube for all words and prefixes. A small perturbation of the two tilt
coordinates does not accumulate beyond r over a word of any length. The constants
depend on M, not on the number, order, or distribution of letters. -/
theorem complexRatioFold_common_tube (M : ℝ) (hM : 0 ≤ M) :
    ∃ C q r s : ℝ, 0 ≤ C ∧ M ≤ C ∧ Real.log ((1 + 2 * Real.exp M) / Real.exp (-M)) ≤ C ∧ 0 < q ∧ q < 1 ∧ 0 < r ∧ 0 < s ∧ s ≤ r ∧
      (Metric.cthickening r (complexEmbed '' realRatioBox C M) ⊆ complexRatioGood q) ∧
      ∀ (z x w : ℝ), |z| ≤ C → |x| ≤ M → |w| ≤ M → ∀ (u : ℂ) (p : ℂ × ℂ),
        ‖u-(z : ℂ)‖ ≤ r → dist p ((x : ℂ),(w : ℂ)) ≤ s → ∀ H : List Bool,
        ‖complexRatioFold p H u -
          (↑(H.foldl (fun v a => markovRowLogRatio (Real.exp x) (Real.exp w) a v) z) : ℂ)‖ ≤ r := by
  let lo := Real.exp (-M)
  let hi := 1 + 2 * Real.exp M
  let C := max M (Real.log (hi / lo))
  have hlo : 0 < lo := Real.exp_pos _
  have hC : M ≤ C := le_max_left _ _
  obtain ⟨q,r,hq₀,hq₁,hr,h⟩ := complexRatio_common_branch_domain M C hM
  let η := (1-q)*r/2
  have hη : 0 < η := div_pos (mul_pos (sub_pos.mpr hq₁) hr) zero_lt_two
  obtain ⟨s,hs,hsr,hpert⟩ := complexRatioUpdate_uniformTilt M C r q η hr hη h
  refine ⟨C,q,r,s,hM.trans hC,hC,le_max_right _ _,hq₀,hq₁,hr,hs,hsr,h,?_⟩
  intro z x w hz hx hw u p hu hp H
  have h1 : lo ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hxl : lo ≤ Real.exp x := Real.exp_le_exp.mpr (abs_le.mp hx).1
  have hrx := Real.exp_le_exp.mpr (abs_le.mp hx).2
  have hrw := Real.exp_le_exp.mpr (abs_le.mp hw).2
  have hx' : Real.exp x + Real.exp w ≤ hi := by dsimp [hi]; linarith [Real.exp_pos M]
  have h1' : 1 + Real.exp w ≤ hi := by dsimp [hi]; linarith [Real.exp_pos M]
  induction H generalizing z u with
  | nil => exact hu
  | cons a H ih =>
    change ‖complexRatioFold p H (complexRatioUpdate (u,p) a) -
      (↑(H.foldl (fun v a => markovRowLogRatio (Real.exp x) (Real.exp w) a v)
        (markovRowLogRatio (Real.exp x) (Real.exp w) a z)) : ℂ)‖ ≤ r
    have hz' := markovWord_ratio_bounded hlo hxl h1 (Real.exp_pos w).le hx' h1'
      (le_max_right M _) hz [a]
    apply ih (markovRowLogRatio (Real.exp x) (Real.exp w) a z) hz'
    have hgood : ∀ v ∈ Metric.closedBall (z : ℂ) r, (v,p) ∈ complexLetterGood a q := by
      intro v hv
      apply complexRatioGood_letter _ a
      apply h
      apply complexNear_mem_thickening z x w hz hx hw
      change max (dist v (z : ℂ)) (dist p ((x : ℂ),(w : ℂ))) ≤ r
      exact max_le_iff.mpr ⟨hv,hp.trans hsr⟩
    have hu' : u ∈ Metric.closedBall (z : ℂ) r := by exact hu
    have hz₀ : (z : ℂ) ∈ Metric.closedBall (z : ℂ) r := Metric.mem_closedBall_self hr.le
    have hcont := complexRatioUpdate_contract_on_ball p.1 p.2 z z u r q a hgood hz₀ hu'
    have htilt := hpert z x w hz hx hw p hp a
    rw [← complexRatioUpdate_embed]
    calc
      _ = ‖(complexRatioUpdate (u,p) a - complexRatioUpdate ((z : ℂ),p) a) +
          (complexRatioUpdate ((z : ℂ),p) a - complexRatioUpdate (complexEmbed (z,x,w)) a)‖ := by
        congr 1; ring
      _ ≤ _ := norm_add_le _ _
      _ ≤ q * ‖u-(z : ℂ)‖ + η := add_le_add hcont htilt
      _ ≤ q*r+η := add_le_add_right (mul_le_mul_of_nonneg_left hu hq₀.le) _
      _ ≤ r := by dsimp [η]; nlinarith [mul_pos (sub_pos.mpr hq₁) hr]

#print axioms complexAffine_embed
#print axioms complexRatioPartial_embed
#print axioms complexRatio_common_branch_domain
#print axioms complexRatioUpdate_z_derivative
#print axioms complexRatioUpdate_contract_on_ball
#print axioms complexRatioUpdate_uniformTilt
#print axioms complexRatioUpdate_embed
#print axioms complexRatioFold_common_tube
end AIMath.Markov
