import ExplicitTubePrimitive
import EntropyComplexLog

namespace AIMath.Markov.I1

theorem explicit_log_size (T D : ℝ) (hT : 2 ≤ T) (hL : T⁻¹ ≤ D) (hU : D ≤ 6*T^3) :
    |Real.log D| ≤ 6*Real.log T := by
  have hTp : 0 < T := by linarith
  have hDp : 0 < D := (inv_pos.mpr hTp).trans_le hL
  have hlog : 0 ≤ Real.log T := Real.log_nonneg (by linarith)
  refine abs_le.mpr ⟨?_,?_⟩
  · have h := Real.log_le_log (inv_pos.mpr hTp) hL
    rw [Real.log_inv] at h
    linarith
  · have hT3 : 8 ≤ T^3 := by
      have h := pow_le_pow_left₀ (by norm_num : 0 ≤ (2:ℝ)) hT 3
      norm_num at h
      exact h
    have hDS : D ≤ T^6 := hU.trans (by
      rw [show T^6=(T^3)^2 by ring]
      nlinarith only [mul_nonneg (show 0 ≤ T^3 by positivity) (show 0 ≤ T^3-6 by linarith)])
    have h := Real.log_le_log hDp hDS
    simpa [Real.log_pow] using h

theorem explicit_logBound_of_relative (T Zr ε : ℝ) (Z : ℂ) (hT : 2 ≤ T)
    (hL : T⁻¹ ≤ Zr) (hU : Zr ≤ 6*T^3) (he : ε ≤ 1/2)
    (h : ‖Z-(Zr:ℂ)‖ ≤ ε*Zr) :
    ‖Complex.log Z‖ ≤ 8*Real.log T := by
  have hTp : 0 < T := by linarith
  have hA : 0 < Zr := (inv_pos.mpr hTp).trans_le hL
  have hh := explicit_log_relative Z Zr ε hA he h
  have hl := explicit_log_size T Zr hT hL hU
  have hlogT : 1/2 ≤ Real.log T := by
    have hl := Real.one_sub_inv_le_log_of_pos (by norm_num : 0 < (2:ℝ))
    norm_num at hl
    exact hl.trans (Real.log_le_log (by norm_num) hT)
  calc
    _ = ‖(Complex.log Z - (Real.log Zr:ℂ))+(Real.log Zr:ℂ)‖ := by congr 1; ring
    _ ≤ ‖Complex.log Z - (Real.log Zr:ℂ)‖ + ‖(Real.log Zr:ℂ)‖ := norm_add_le _ _
    _ ≤ _ := by rw [Complex.norm_real, Real.norm_eq_abs]; linarith

theorem explicit_complex_safe_log_bound (T x w : ℝ) (hT : 2 ≤ T)
    (hX : |x| ≤ Real.log T) (hW : |w| ≤ Real.log T)
    (p : ℂ × ℂ) (r s : ℝ) (hr : r = 1/(256*T^4)) (hs : s = r/(64*T^4))
    (hxp : ‖p.1-(x:ℂ)‖ ≤ s) (hwp : ‖p.2-(w:ℂ)‖ ≤ s) (H : List Bool) :
    complexSafeWord p H p.1 ∧
      ‖complexLogIncrements p H p.1‖ ≤ ((H.length:ℝ)+1)*(8*Real.log T) := by
  have hTp : 0 < T := by linarith
  have hTl : T⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  have hx : T⁻¹ ≤ Real.exp x := by
    rw [← Real.exp_log hTp, ← Real.exp_neg]
    exact Real.exp_le_exp.mpr (abs_le.mp hX).1
  have hx' : Real.exp x ≤ T := by
    rw [← Real.exp_log hTp]
    exact Real.exp_le_exp.mpr (abs_le.mp hX).2
  have hw' : Real.exp w ≤ T := by
    rw [← Real.exp_log hTp]
    exact Real.exp_le_exp.mpr (abs_le.mp hW).2
  have hr₀ : 0 < r := by rw [hr]; positivity
  have hT₄ : 1 ≤ T^4 := one_le_pow₀ (by linarith)
  have hsr : s ≤ r := by
    rw [hs]
    apply (div_le_iff₀ (by positivity : 0 < 64*T^4)).2
    exact le_mul_of_one_le_right hr₀.le (by linarith)
  have hε : 4*r ≤ 1/2 := by
    rw [hr, mul_one_div]
    apply (div_le_iff₀ (by positivity : 0 < 256*T^4)).2
    linarith
  let C := Real.log (2*T^2)
  have hlog : Real.log T ≤ C := by
    apply Real.log_le_log hTp
    nlinarith
  have hC : Real.log ((2*T)/T⁻¹) ≤ C := by
    apply le_of_eq
    congr 1
    field_simp
  have hbnd (W : List Bool) :
      |W.foldl (fun u a => markovRowLogRatio (Real.exp x) (Real.exp w) a u) x| ≤ C :=
    markovWord_ratio_bounded (lo := T⁻¹) (hi := 2*T)
      (by positivity) hx hTl (Real.exp_pos w).le (by linarith) (by linarith) hC (hX.trans hlog) W
  let S : Set ComplexRatioInput := {v | ∃ z : ℝ, |z| ≤ C ∧
    ‖v.1-(z:ℂ)‖ ≤ r ∧ ‖v.2.1-(x:ℂ)‖ ≤ r ∧ ‖v.2.2-(w:ℂ)‖ ≤ r}
  have hFold (W : List Bool) : (complexRatioFold p W p.1,p) ∈ S := by
    use W.foldl (fun u a => markovRowLogRatio (Real.exp x) (Real.exp w) a u) x
    refine ⟨hbnd W,?_,hxp.trans hsr,hwp.trans hsr⟩
    exact explicitRatioFold_tube T hT x w hx hx' hw' p r s hr hs hxp hwp W x p.1 (hxp.trans hsr)
  constructor
  · apply complexSafeWord_of_fold_good p p.1 (1-1/(4*T^4)) H
    intro U
    obtain ⟨z,hz,hu,hxP,hwP⟩ := hFold U
    refine ⟨explicitTerminalGood _ z r (by linarith) hu,?_,?_⟩
    · exact explicitLetterGood T z x w hT hx hx' hw' _ r hr hu hxP hwP true
    · exact explicitLetterGood T z x w hT hx hx' hw' _ r hr hu hxP hwP false
  · apply complexLogIncrements_norm_bound_on_word S p p.1 H (8*Real.log T) ?_ ?_ hFold
    · intro v hv
      obtain ⟨z,hz,hu,hxP,hwP⟩ := hv
      have hzExp : Real.exp z ≤ 2*T^2 := by
        rw [← Real.exp_log (by positivity : 0 < 2*T^2)]
        exact Real.exp_le_exp.mpr (abs_le.mp hz).2
      have hrSmall : r ≤ 1 := by linarith
      have hRel := exp_at_real_relative_perturbation v.1 z r hrSmall hu
      apply explicit_logBound_of_relative T (1+Real.exp z) (2*r) _ hT
      · linarith [Real.exp_pos z]
      · have hT2 : 4 ≤ T^2 := by nlinarith
        have hT3 : 2*T^2 ≤ T^3 := by nlinarith only [mul_nonneg (sq_nonneg T) (sub_nonneg.mpr hT)]
        linarith
      · linarith
      · push_cast
        rw [add_sub_add_left_eq_sub, ← Complex.ofReal_exp]
        exact hRel.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by norm_num : 0 ≤ (1:ℝ))) (by positivity))
    · intro v hv a
      obtain ⟨z,hz,hu,hxP,hwP⟩ := hv
      have hzExp : Real.exp z ≤ 2*T^2 := by
        rw [← Real.exp_log (by positivity : 0 < 2*T^2)]
        exact Real.exp_le_exp.mpr (abs_le.mp hz).2
      let D := blockTransfer (Real.exp x) (Real.exp w) a false false +
        blockTransfer (Real.exp x) (Real.exp w) a true false * Real.exp z
      have hB := blockTransfer_interval hx hTl
        (Real.exp_pos w).le (by linarith : Real.exp x+Real.exp w ≤ 2*T)
        (by linarith : 1+Real.exp w ≤ 2*T) a
      have hDL : T⁻¹ ≤ D := (hB false false).1.trans
        (le_add_of_nonneg_right (mul_nonneg ((by positivity : 0 ≤ T⁻¹).trans (hB true false).1) (Real.exp_pos _).le))
      have hDU : D ≤ 6*T^3 := by
        have hh := mul_le_mul (hB true false).2 hzExp (Real.exp_pos _).le (by positivity : 0 ≤ 2*T)
        have hT3 : T ≤ T^3 := by
          nlinarith only [mul_nonneg hTp.le (show 0 ≤ T^2-1 by nlinarith)]
        dsimp [D]
        nlinarith only [(hB false false).2,hh,hT3]
      have hRel := (complex_affine_and_numerator_relative v z x w (2*r)
        (by linarith) (by linarith) (by linarith) a false).1
      apply explicit_logBound_of_relative T D (4*r) _ hT hDL hDU hε
      convert hRel using 1
      ring

#print axioms explicit_log_size
#print axioms explicit_logBound_of_relative
#print axioms explicit_complex_safe_log_bound
end AIMath.Markov.I1
