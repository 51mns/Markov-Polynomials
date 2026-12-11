import EntropyComplexTube
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

namespace AIMath.Markov.I1

/-- Each real-positive exponential summand is perturbed by a complex
multiplier whose deviation is at most twice the exponent displacement.
The same relative bound survives summation with nonnegative real weights. -/
theorem expSum_relative_perturbation {ι : Type*} (s : Finset ι) (a : ι → ℝ)
    (ν : ι → ℂ) (R : ℝ) (hR : R ≤ 1)
    (ha : ∀ i ∈ s, 0 ≤ a i) (hν : ∀ i ∈ s, ‖ν i‖ ≤ R) :
    ‖(∑ i ∈ s, (a i : ℂ) * Complex.exp (ν i)) - (∑ i ∈ s, (a i : ℂ))‖ ≤
      (2*R)*(∑ i ∈ s, a i) := by
  rw [← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  rw [show (a i : ℂ) * Complex.exp (ν i) - (a i : ℂ) = (a i : ℂ)*(Complex.exp (ν i)-1) by ring, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (ha i hi)]
  have h := (Complex.norm_exp_sub_one_le ((hν i hi).trans hR)).trans
    (mul_le_mul_of_nonneg_left (hν i hi) (by norm_num))
  simpa [mul_comm] using mul_le_mul_of_nonneg_left h (ha i hi)

theorem relative_perturbation_re_pos (Z : ℂ) (A ε : ℝ) (hA : 0 < A) (hε : ε < 1)
    (h : ‖Z - (A:ℂ)‖ ≤ ε*A) : 0 < Z.re := by
  have hh : -(Z-(A:ℂ)).re ≤ ‖Z-(A:ℂ)‖ :=
    (le_abs_self _).trans (by rw [abs_neg]; exact Complex.abs_re_le_norm _)
  simp only [Complex.sub_re, Complex.ofReal_re] at hh
  have hs : ε*A < A := by simpa using mul_lt_mul_of_pos_right hε hA
  linarith

/-- For a subtotal and total with the same relative-error cap, a real
baseline fraction in [0,1] moves by at most 2 ε/(1−ε). -/
theorem relative_fraction_perturbation (Z S : ℂ) (A B ε : ℝ)
    (hA : 0 < A) (hB : 0 ≤ B) (hBA : B ≤ A) (hε₀ : 0 ≤ ε) (hε : ε < 1)
    (hZ : ‖Z-(A:ℂ)‖ ≤ ε*A) (hS : ‖S-(B:ℂ)‖ ≤ ε*B) :
    ‖S/Z-((B/A:ℝ):ℂ)‖ ≤ 2*ε/(1-ε) := by
  have hp : 0 < (1-ε)*A := mul_pos (sub_pos.mpr hε) hA
  have hn : (1-ε)*A ≤ ‖Z‖ := by
    have htri := norm_sub_norm_le (A:ℂ) Z
    rw [norm_sub_rev, Complex.norm_real, Real.norm_eq_abs,abs_of_pos hA] at htri
    nlinarith only [htri,hZ]
  have hzN : 0 < ‖Z‖ := hp.trans_le hn
  have hz : Z ≠ 0 := norm_pos_iff.mp hzN
  have hAc : (A:ℂ) ≠ 0 := by exact_mod_cast hA.ne'
  have hEq : S/Z-((B/A:ℝ):ℂ) =
      ((S-(B:ℂ)) - ((B/A:ℝ):ℂ)*(Z-(A:ℂ)))/Z := by
    push_cast
    field_simp
    ring
  rw [hEq,norm_div]
  have hrat : ‖((B/A:ℝ):ℂ)‖ = B/A := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have hM : ‖S-(B:ℂ)-((B/A:ℝ):ℂ)*(Z-(A:ℂ))‖ ≤ 2*ε*A := by
    apply (norm_sub_le _ _).trans
    rw [norm_mul,hrat]
    calc
      _ ≤ ε*B + (B/A)*(ε*A) := add_le_add hS (mul_le_mul_of_nonneg_left hZ (by positivity))
      _ = 2*ε*B := by field_simp; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hBA (by positivity)
  calc
    _ ≤ (2*ε*A)/‖Z‖ := div_le_div_of_nonneg_right hM hzN.le
    _ ≤ (2*ε*A)/((1-ε)*A) := div_le_div_of_nonneg_left (by positivity) hp hn
    _ = _ := by field_simp


theorem exp_at_real_relative_perturbation (u : ℂ) (x R : ℝ)
    (hR : R ≤ 1) (h : ‖u-(x:ℂ)‖ ≤ R) :
    ‖Complex.exp u - (Real.exp x : ℂ)‖ ≤ (2*R)*Real.exp x := by
  have he : Complex.exp u = (Real.exp x:ℂ) * Complex.exp (u-(x:ℂ)) := by
    rw [Complex.ofReal_exp, ← Complex.exp_add]
    congr 1
    ring
  rw [he, show (Real.exp x:ℂ) * Complex.exp (u-(x:ℂ)) - (Real.exp x:ℂ) =
      (Real.exp x:ℂ)*(Complex.exp (u-(x:ℂ))-1) by ring,
    norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  have hh := (Complex.norm_exp_sub_one_le (h.trans hR)).trans
    (mul_le_mul_of_nonneg_left h (by norm_num))
  simpa [mul_comm] using mul_le_mul_of_nonneg_left hh (Real.exp_pos x).le

private theorem relative_add (u v a b : ℂ) (A B ε : ℝ)
    (h₁ : ‖u-a‖ ≤ ε*A) (h₂ : ‖v-b‖ ≤ ε*B) :
    ‖(u+v)-(a+b)‖ ≤ ε*(A+B) := by
  rw [show u+v-(a+b)=(u-a)+(v-b) by ring, mul_add]
  exact (norm_add_le _ _).trans (add_le_add h₁ h₂)

private theorem relative_constant (c : ℝ) (ε : ℝ) (hε : 0 ≤ ε) (hc : 0 ≤ c) :
    ‖(c:ℂ)-(c:ℂ)‖ ≤ ε*c := by simpa using mul_nonneg hε hc

noncomputable def complexPartialNumerator (p : ComplexRatioInput) (a t : Bool) :=
  complexBlockEntry p a true t * Complex.exp p.1

theorem complex_affine_and_numerator_relative (p : ComplexRatioInput) (z x w R : ℝ)
    (hR : R ≤ 1)
    (hx : ‖p.2.1-(x:ℂ)‖ + ‖p.1-(z:ℂ)‖ ≤ R)
    (hw : ‖p.2.2-(w:ℂ)‖ + ‖p.1-(z:ℂ)‖ ≤ R)
    (a t : Bool) :
    let D := blockTransfer (Real.exp x) (Real.exp w) a false t +
      blockTransfer (Real.exp x) (Real.exp w) a true t * Real.exp z
    let N := blockTransfer (Real.exp x) (Real.exp w) a true t * Real.exp z
    ‖complexAffine p a t - (D:ℂ)‖ ≤ (2*R)*D ∧
    ‖complexPartialNumerator p a t - (N:ℂ)‖ ≤ (2*R)*N := by
  have hx₀ : ‖p.2.1-(x:ℂ)‖ ≤ R := (le_add_of_nonneg_right (norm_nonneg _)).trans hx
  have hw₀ : ‖p.2.2-(w:ℂ)‖ ≤ R := (le_add_of_nonneg_right (norm_nonneg _)).trans hw
  have hz₀ : ‖p.1-(z:ℂ)‖ ≤ R := (le_add_of_nonneg_left (norm_nonneg _)).trans hx
  have hX := exp_at_real_relative_perturbation p.2.1 x R hR hx₀
  have hW := exp_at_real_relative_perturbation p.2.2 w R hR hw₀
  have hZ := exp_at_real_relative_perturbation p.1 z R hR hz₀
  have hXZ := exp_at_real_relative_perturbation (p.2.1+p.1) (x+z) R hR (by
    push_cast
    rw [show p.2.1+p.1-((x:ℂ)+z) = (p.2.1-x)+(p.1-z) by ring]
    exact (norm_add_le _ _).trans hx)
  have hWZ := exp_at_real_relative_perturbation (p.2.2+p.1) (w+z) R hR (by
    push_cast
    rw [show p.2.2+p.1-((w:ℂ)+z) = (p.2.2-w)+(p.1-z) by ring]
    exact (norm_add_le _ _).trans hw)
  rw [Complex.exp_add, Real.exp_add] at hXZ hWZ
  have hR₀ := (norm_nonneg _).trans hz₀
  have hC := relative_constant 1 (2*R) (by positivity) (by norm_num)
  push_cast at hXZ hWZ hC
  simp only [Complex.ofReal_exp] at hX hW hZ
  cases a <;> cases t <;> dsimp [complexAffine,complexPartialNumerator,complexBlockEntry,blockTransfer] <;>
    push_cast <;> simp only [add_zero,one_mul,add_mul] <;> constructor
  · exact relative_add _ _ _ _ _ _ _ (relative_add _ _ _ _ _ _ _ hC hW) hZ
  · exact hZ
  · exact relative_add _ _ _ _ _ _ _ hX hXZ
  · exact hXZ
  · exact relative_add _ _ _ _ _ _ _ hC hZ
  · exact hZ
  · exact relative_add _ _ _ _ _ _ _ hX (relative_add _ _ _ _ _ _ _ hXZ hWZ)
  · exact relative_add _ _ _ _ _ _ _ hXZ hWZ


theorem explicitLetterGood (T z x w : ℝ) (hT : 2 ≤ T)
    (hx : T⁻¹ ≤ Real.exp x) (hx' : Real.exp x ≤ T) (hw' : Real.exp w ≤ T)
    (p : ComplexRatioInput) (r : ℝ) (hr : r = 1/(256*T^4))
    (hz : ‖p.1-(z:ℂ)‖ ≤ r) (hxp : ‖p.2.1-(x:ℂ)‖ ≤ r) (hwp : ‖p.2.2-(w:ℂ)‖ ≤ r)
    (a : Bool) :
    p ∈ complexLetterGood a (1-1/(4*T^4)) := by
  have hTp : 0 < T := by linarith
  have hr₁ : 0 < r := by rw [hr]; positivity
  have hf4 : 1 ≤ T^4 := one_le_pow₀ (by linarith) 
  have hε : 4*r ≤ 1/2 := by
    rw [hr, mul_one_div]
    apply (div_le_iff₀ (by positivity : 0 < 256*T^4)).2
    linarith
  have htiny : 2*r ≤ 1 := by linarith
  have hB := blockTransfer_interval hx (inv_le_one_of_one_le₀ (by linarith))
    (Real.exp_pos w).le (by linarith : Real.exp x+Real.exp w ≤ 2*T)
    (by linarith : 1+Real.exp w ≤ 2*T) a
  let A (t : Bool) := blockTransfer (Real.exp x) (Real.exp w) a false t +
      blockTransfer (Real.exp x) (Real.exp w) a true t * Real.exp z
  let B (t : Bool) := blockTransfer (Real.exp x) (Real.exp w) a true t * Real.exp z
  have hBp (t : Bool) : 0 ≤ B t :=
    mul_nonneg ((by positivity : 0 ≤ T⁻¹).trans (hB true t).1) (Real.exp_pos z).le
  have hAp (t : Bool) : 0 < A t :=
    add_pos_of_pos_of_nonneg ((by positivity : 0 < T⁻¹).trans_le (hB false t).1) (hBp t)
  have hrel (t : Bool) := complex_affine_and_numerator_relative p z x w (2*r)
    htiny (by linarith) (by linarith) a t
  have hrelA (t : Bool) : ‖complexAffine p a t-(A t:ℂ)‖ ≤ (4*r)*A t := by
    convert (hrel t).1 using 1 <;> dsimp [A] <;> ring
  have hrelB (t : Bool) : ‖complexPartialNumerator p a t-(B t:ℂ)‖ ≤ (4*r)*B t := by
    convert (hrel t).2 using 1 <;> dsimp [B] <;> ring
  have hpos (t : Bool) : 0 < (complexAffine p a t).re :=
    relative_perturbation_re_pos _ _ _ (hAp t) (by linarith) (hrelA t)
  have hpert (t : Bool) : ‖complexPartialNumerator p a t/complexAffine p a t -
       ((B t/A t:ℝ):ℂ)‖ ≤ 16*r := by
    have ht := relative_fraction_perturbation _ _ _ _ _ (hAp t) (hBp t)
      (le_add_of_nonneg_left ((by positivity : 0 ≤ T⁻¹).trans (hB false t).1))
      (by positivity) (by linarith) (hrelA t) (hrelB t)
    apply ht.trans
    apply (div_le_iff₀ (by linarith : 0 < 1-4*r)).2
    nlinarith only [mul_nonneg hr₁.le (sub_nonneg.mpr hε)]
  refine ⟨⟨hpos true,hpos false⟩,?_⟩
  have hre := rowLogRatio_derivative_bound (by positivity : 0 < T⁻¹)
    (hB false false) (hB false true) (hB true false) (hB true true) z
  have hpRe : ‖complexRatioPartial (complexEmbed (z,x,w)) a‖ ≤ 1-2/(5*T^4) := by
    rw [complexRatioPartial_embed, Complex.norm_real, Real.norm_eq_abs]
    apply hre.trans
    have hh : 2/(5*T^4) ≤ T⁻¹/(T⁻¹+2*T) := by
      have hT2 : 4 ≤ T^2 := by nlinarith
      have hT4 : 4*T^2 ≤ T^4 := by nlinarith only [mul_nonneg (sq_nonneg T) (sub_nonneg.mpr hT2)]
      calc
        _ ≤ 1/(1+2*T^2) := by
          apply (div_le_div_iff₀ (by positivity) (by positivity)).2
          nlinarith
        _ = _ := by field_simp
    have hhadd : (2*T)/(T⁻¹+2*T) + T⁻¹/(T⁻¹+2*T) = 1 := by
      rw [← add_div, add_comm, div_self (by positivity)]
    linarith
  have hdiff : ‖complexRatioPartial p a - complexRatioPartial (complexEmbed (z,x,w)) a‖ ≤ 32*r := by
    rw [complexRatioPartial_embed]
    change ‖(complexPartialNumerator p a true/complexAffine p a true -
      complexPartialNumerator p a false/complexAffine p a false) -
      ((B true/A true - B false/A false:ℝ):ℂ)‖ ≤ _
    rw [Complex.ofReal_sub, show 32*r = 16*r+16*r by ring]
    convert norm_sub_le_of_le (hpert true) (hpert false) using 2
    ring
  have hs : (1-2/(5*T^4))+32*r < 1-1/(4*T^4) := by
    rw [hr]
    field_simp
    nlinarith only [show 0 < T^4 by positivity]
  calc
    ‖complexRatioPartial p a‖ ≤ ‖complexRatioPartial (complexEmbed (z,x,w)) a‖ +
        ‖complexRatioPartial p a-complexRatioPartial (complexEmbed (z,x,w)) a‖ := by
      convert norm_add_le (complexRatioPartial (complexEmbed (z,x,w)) a)
        (complexRatioPartial p a-complexRatioPartial (complexEmbed (z,x,w)) a) using 2
      ring
    _ ≤ _ := add_le_add hpRe hdiff
    _ < _ := hs


/-- Positive real rescaling is branch-safe, so an affine relative error at
most ε≤1/2 changes the exact principal logarithm by at most 2ε. -/
theorem explicit_log_relative (Z : ℂ) (A ε : ℝ)
    (hA : 0 < A) (hε : ε ≤ 1/2)
    (h : ‖Z-(A:ℂ)‖ ≤ ε*A) :
    ‖Complex.log Z - (Real.log A : ℂ)‖ ≤ 2*ε := by
  have hA' : (A:ℂ) ≠ 0 := by exact_mod_cast hA.ne'
  have hZ : Z ≠ 0 := by
    have hPos := relative_perturbation_re_pos Z A ε hA (by linarith) h
    intro he
    simpa [he] using hPos
  let u := (Z-(A:ℂ))/(A:ℂ)
  have hu : ‖u‖ ≤ ε := by
    dsimp [u]
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hA]
    exact (div_le_iff₀ hA).2 h
  have he : Z/(A:ℂ) = 1+u := by
    dsimp [u]
    field_simp
    ring
  have heq : Z = (Z/(A:ℂ))*(A:ℂ) := by field_simp
  have hdiff : Complex.log Z - (Real.log A:ℂ) = Complex.log (1+u) := by
    calc
      _ = Complex.log ((Z/(A:ℂ))*(A:ℂ)) - (Real.log A:ℂ) := by rw [← heq]
      _ = Complex.log (Z/(A:ℂ)) := by
        rw [Complex.log_mul_ofReal A hA _ (div_ne_zero hZ hA')]
        ring
      _ = _ := by rw [he]
  rw [hdiff]
  calc
    _ ≤ (3/2)*‖u‖ := Complex.norm_log_one_add_half_le_self (hu.trans hε)
    _ ≤ 2*ε := by nlinarith [norm_nonneg u]


theorem explicitRatio_tilt_shift (z x w s : ℝ) (hs : 0 ≤ s) (hs₁ : s ≤ 1/4)
    (p : ℂ × ℂ) (hx : ‖p.1-(x:ℂ)‖ ≤ s) (hw : ‖p.2-(w:ℂ)‖ ≤ s)
    (a : Bool) :
    ‖complexRatioUpdate ((z:ℂ),p) a - complexRatioUpdate (complexEmbed (z,x,w)) a‖ ≤ 8*s := by
  let D (t : Bool) := blockTransfer (Real.exp x) (Real.exp w) a false t +
      blockTransfer (Real.exp x) (Real.exp w) a true t * Real.exp z
  have hp (i j : Bool) : 0 < blockTransfer (Real.exp x) (Real.exp w) a i j := by
    cases i <;> cases j <;> cases a <;> simp [blockTransfer] <;> positivity
  have hh (t : Bool) : ‖Complex.log (complexAffine ((z:ℂ),p) a t) -
      Complex.log (complexAffine (complexEmbed (z,x,w)) a t)‖ ≤ 4*s := by
    rw [complexAffine_embed]
    change ‖Complex.log (complexAffine ((z:ℂ),p) a t)-Complex.log (D t:ℂ)‖ ≤ _
    have hD : 0 < D t := add_pos (hp _ _) (mul_pos (hp _ _) (Real.exp_pos _))
    rw [← Complex.ofReal_log hD.le]
    have hrel := (complex_affine_and_numerator_relative ((z:ℂ),p) z x w s (by linarith)
      (by simpa using hx) (by simpa using hw) a t).1
    have hB := explicit_log_relative (complexAffine ((z:ℂ),p) a t)
      (D t) (2*s) hD (by linarith) hrel
    convert hB using 1
    ring
  unfold complexRatioUpdate
  rw [show 8*s = 4*s+4*s by ring]
  convert norm_sub_le_of_le (hh true) (hh false) using 2
  ring

theorem explicitTerminalGood (u : ℂ) (z r : ℝ) (hr : r < 1/2)
    (h : ‖u-(z:ℂ)‖ ≤ r) : 0 < (1+Complex.exp u).re := by
  have hp := exp_at_real_relative_perturbation u z r (by linarith) h
  have hA := Real.exp_pos z
  have hE := relative_perturbation_re_pos (Complex.exp u) (Real.exp z) (2*r) hA (by linarith) hp
  simp
  linarith

/-- The manuscript r,s tube is uniform over word length. This compares each
complex prefix with the corresponding *actual* real Markov orbit. -/
theorem explicitRatioFold_tube (T : ℝ) (hT : 2 ≤ T) (x w : ℝ)
    (hx : T⁻¹ ≤ Real.exp x) (hx' : Real.exp x ≤ T) (hw' : Real.exp w ≤ T)
    (p : ℂ × ℂ) (r s : ℝ) (hr : r = 1/(256*T^4)) (hs : s = r/(64*T^4))
    (hxp : ‖p.1-(x:ℂ)‖ ≤ s) (hwp : ‖p.2-(w:ℂ)‖ ≤ s) :
    ∀ (H : List Bool) (z : ℝ) (u : ℂ), ‖u-(z:ℂ)‖ ≤ r →
      ‖complexRatioFold p H u -
          (↑(H.foldl (fun v a => markovRowLogRatio (Real.exp x) (Real.exp w) a v) z) : ℂ)‖ ≤ r := by
  have hTp : 0 < T := by linarith
  have hr₀ : 0 < r := by rw [hr]; positivity
  have hs₀ : 0 < s := by rw [hs]; positivity
  have hT₄ : 1 ≤ T^4 := one_le_pow₀ (by linarith)
  have hsr : s ≤ r := by
    rw [hs]
    apply (div_le_iff₀ (by positivity : 0 < 64*T^4)).2
    exact le_mul_of_one_le_right hr₀.le (by linarith)
  have hr₄ : r ≤ 1/4 := by
    rw [hr]
    apply (div_le_iff₀ (by positivity : 0 < 256*T^4)).2
    linarith
  let q := 1-1/(4*T^4)
  have hq : 0 ≤ q := by
    dsimp [q]
    apply sub_nonneg.mpr
    exact (div_le_one (by positivity)).2 (by linarith)
  intro H
  induction H with
  | nil =>
    intro z u hu
    exact hu
  | cons a H ih =>
    intro z u hu
    change ‖complexRatioFold p H (complexRatioUpdate (u,p) a) -
      (↑(H.foldl (fun v a => markovRowLogRatio (Real.exp x) (Real.exp w) a v)
        (markovRowLogRatio (Real.exp x) (Real.exp w) a z)) : ℂ)‖ ≤ r
    apply ih
    have hgood (v : ℂ) (hv : v ∈ Metric.closedBall (z:ℂ) r) :
        (v,p) ∈ complexLetterGood a q :=
      explicitLetterGood T z x w hT hx hx' hw' (v,p) r hr hv (hxp.trans hsr) (hwp.trans hsr) a
    have hcont := complexRatioUpdate_contract_on_ball p.1 p.2 (z:ℂ) (z:ℂ) u r q a hgood
      (Metric.mem_closedBall_self hr₀.le) hu
    have Hpert := explicitRatio_tilt_shift z x w s hs₀.le (hsr.trans hr₄) p hxp hwp a
    rw [← complexRatioUpdate_embed]
    calc
      _ = ‖(complexRatioUpdate (u,p) a-complexRatioUpdate ((z:ℂ),p) a) +
          (complexRatioUpdate ((z:ℂ),p) a-complexRatioUpdate (complexEmbed (z,x,w)) a)‖ := by
        congr 1; ring
      _ ≤ _ := norm_add_le _ _
      _ ≤ q * ‖u-(z:ℂ)‖+8*s := add_le_add hcont Hpert
      _ ≤ q*r+8*s := add_le_add_right (mul_le_mul_of_nonneg_left hu hq) _
      _ ≤ r := by
        rw [hs]
        dsimp [q]
        field_simp
        nlinarith only [hr₀.le]

#print axioms explicitRatio_tilt_shift
#print axioms explicitTerminalGood
#print axioms explicitRatioFold_tube
#print axioms explicit_log_relative
#print axioms explicitLetterGood
#print axioms exp_at_real_relative_perturbation
#print axioms complex_affine_and_numerator_relative
#print axioms expSum_relative_perturbation
#print axioms relative_perturbation_re_pos
#print axioms relative_fraction_perturbation
end AIMath.Markov.I1
