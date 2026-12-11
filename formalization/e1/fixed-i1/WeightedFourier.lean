import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic

open scoped BigOperators
namespace AIMath.Markov.I1

noncomputable section

def mode (n : ℤ) (t : ℝ) : ℂ := Complex.exp ((n : ℂ) * Complex.I * (t : ℂ))

theorem mode_add (m n : ℤ) (t : ℝ) : mode (m + n) t = mode m t * mode n t := by
  unfold mode
  push_cast
  rw [add_mul, add_mul, Complex.exp_add]

theorem mode_zero (t : ℝ) : mode 0 t = 1 := by simp [mode]

theorem continuous_mode (n : ℤ) : Continuous (mode n) := by
  unfold mode
  fun_prop

theorem integral_mode (n : ℤ) :
    (∫ t in -Real.pi..Real.pi, mode n t) = if n = 0 then (2 * Real.pi : ℂ) else 0 := by
  by_cases h : n = 0
  · subst n
    simp [mode_zero]
    ring
  · simp only [if_neg h, mode]
    have h' : (n : ℂ) * Complex.I ≠ 0 := mul_ne_zero (by exact_mod_cast h) Complex.I_ne_zero
    rw [integral_exp_mul_complex h']
    have he : (n : ℂ) * Complex.I * (Real.pi : ℂ) =
        (n : ℂ) * Complex.I * ((-Real.pi : ℝ) : ℂ) + (n : ℂ) * ((2 * Real.pi) * Complex.I) := by
      push_cast
      ring
    rw [he, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one, sub_self, zero_div]

abbrev Point := ℤ × ℤ

def phase (p : Point) (s t : ℝ) : ℂ := mode p.1 s * mode p.2 t

def phi (S : Finset Point) (p : Point → ℝ) (s t : ℝ) : ℂ :=
  ∑ z ∈ S, (p z : ℂ) * phase z s t

def boxIntegral (f : ℝ → ℝ → ℂ) : ℂ :=
  ∫ s in -Real.pi..Real.pi, ∫ t in -Real.pi..Real.pi, f s t

def C : ℂ := 2 * Real.pi

theorem singleMode_inversion (z d : Point) (c : ℂ) :
    boxIntegral (fun s t => c * phase z s t * phase (-d) s t) =
      if z = d then C^2 * c else 0 := by
  have hmul (s t : ℝ) : c * phase z s t * phase (-d) s t =
      (c * mode (z.1 - d.1) s) * mode (z.2 - d.2) t := by
    simp only [phase, Prod.fst_neg, Prod.snd_neg, sub_eq_add_neg, mode_add]
    ring
  simp_rw [boxIntegral, hmul, intervalIntegral.integral_const_mul, integral_mode]
  simp_rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_const_mul, integral_mode]
  by_cases h1 : z.1 = d.1 <;> by_cases h2 : z.2 = d.2
  · have hz : z = d := Prod.ext h1 h2
    simp [hz, C]
    ring
  · have hz : z ≠ d := fun h => h2 (congrArg Prod.snd h)
    simp [sub_eq_zero, h1, h2, hz]
  · have hz : z ≠ d := fun h => h1 (congrArg Prod.fst h)
    simp [sub_eq_zero, h1, h2, hz]
  · have hz : z ≠ d := fun h => h1 (congrArg Prod.fst h)
    simp [sub_eq_zero, h1, h2, hz]

/-- The unnormalised Fourier coefficient; it equals C² times the selected mass. -/
theorem inversion (S : Finset Point) (p : Point → ℝ) (d : Point) :
    boxIntegral (fun s t => phi S p s t * phase (-d) s t) =
      if d ∈ S then C^2 * (p d : ℂ) else 0 := by
  have hterm (z : Point) (s t : ℝ) :
      (p z : ℂ) * phase z s t * phase (-d) s t =
        ((p z : ℂ) * mode (z.1 - d.1) s) * mode (z.2 - d.2) t := by
    simp only [phase, Prod.fst_neg, Prod.snd_neg, sub_eq_add_neg, mode_add]
    ring
  have inner (s : ℝ) :
      (∫ t in -Real.pi..Real.pi, phi S p s t * phase (-d) s t) =
        ∑ z ∈ S, ((p z : ℂ) * mode (z.1 - d.1) s) *
          (if z.2 - d.2 = 0 then (2 * Real.pi : ℂ) else 0) := by
    simp_rw [phi, Finset.sum_mul, hterm]
    rw [intervalIntegral.integral_finset_sum]
    · simp_rw [intervalIntegral.integral_const_mul, integral_mode]
    · intro z _
      exact ((continuous_const.mul (continuous_mode _)).intervalIntegrable _ _)
  simp_rw [boxIntegral, inner]
  rw [intervalIntegral.integral_finset_sum]
  · have hn (z : Point) :
        (∫ s in -Real.pi..Real.pi,
          ↑(p z) * mode (z.1 - d.1) s *
            (if z.2 - d.2 = 0 then (2 * Real.pi : ℂ) else 0)) =
          if z = d then C^2 * (p d : ℂ) else 0 := by
      have hah := singleMode_inversion z d (p z : ℂ)
      simp_rw [boxIntegral, hterm, intervalIntegral.integral_const_mul, integral_mode] at hah
      rw [hah]
      split_ifs with hz
      · subst z
        rfl
      · rfl
    simp_rw [hn]
    rw [Finset.sum_ite_eq']
  · intro z _
    exact (((continuous_const.mul (continuous_mode _)).mul continuous_const).intervalIntegrable _ _)

theorem phase_zero (s t : ℝ) : phase 0 s t = 1 := by simp [phase, mode_zero]

theorem phase_pos_neg (d : Point) (s t : ℝ) :
    phase d s t + phase (-d) s t =
      2 * Real.cos ((d.1 : ℝ) * s + (d.2 : ℝ) * t) := by
  have hp (z : Point) : phase z s t =
      Complex.exp ((((z.1 : ℝ) * s + (z.2 : ℝ) * t : ℝ) : ℂ) * Complex.I) := by
    unfold phase mode
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [hp d, hp (-d)]
  simp only [Prod.fst_neg, Prod.snd_neg, Int.cast_neg, neg_mul, ← neg_add, Complex.ofReal_neg]
  rw [← neg_mul, Complex.exp_mul_I, Complex.exp_mul_I]
  simp only [Complex.cos_neg, Complex.sin_neg, Complex.ofReal_cos]
  ring

theorem continuous_phase (z : Point) : Continuous (Function.uncurry (phase z)) := by
  exact ((continuous_mode _).comp continuous_fst).mul ((continuous_mode _).comp continuous_snd)

theorem continuous_phi (S : Finset Point) (p : Point → ℝ) :
    Continuous (Function.uncurry (phi S p)) := by
  unfold Function.uncurry phi
  exact continuous_finset_sum _ (fun z _ => continuous_const.mul (continuous_phase z))

theorem boxIntegral_sub (f g : ℝ → ℝ → ℂ)
    (hf : Continuous f.uncurry) (hg : Continuous g.uncurry) :
    boxIntegral (fun s t => f s t - g s t) = boxIntegral f - boxIntegral g := by
  have hin (s : ℝ) : Continuous (f s) :=
    hf.comp (continuous_const.prodMk continuous_id)
  have hin' (s : ℝ) : Continuous (g s) :=
    hg.comp (continuous_const.prodMk continuous_id)
  unfold boxIntegral
  simp_rw [intervalIntegral.integral_sub ((hin _).intervalIntegrable _ _)
    ((hin' _).intervalIntegrable _ _)]
  exact intervalIntegral.integral_sub
    ((intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hf _ _).intervalIntegrable _ _)
    ((intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hg _ _).intervalIntegrable _ _)

theorem boxIntegral_const_mul (c : ℂ) (f : ℝ → ℝ → ℂ) :
    boxIntegral (fun s t => c * f s t) = c * boxIntegral f := by
  simp_rw [boxIntegral, intervalIntegral.integral_const_mul]

def mass (S : Finset Point) (p : Point → ℝ) (d : Point) : ℝ :=
  if d ∈ S then p d else 0

theorem weighted_inversion (S : Finset Point) (p : Point → ℝ) (d : Point) :
    boxIntegral (fun s t => (2 * (1 - (Real.cos ((d.1 : ℝ) * s + (d.2 : ℝ) * t) : ℂ))) *
       phi S p s t) =
      C^2 * ((2 * mass S p 0 : ℝ) - mass S p d - mass S p (-d) : ℝ) := by
  have hform (s t : ℝ) :
      (2 * (1 - (Real.cos ((d.1 : ℝ) * s + (d.2 : ℝ) * t) : ℂ))) * phi S p s t =
      (2 * (phi S p s t * phase (-0) s t) - phi S p s t * phase (-d) s t) -
        phi S p s t * phase (-(-d)) s t := by
    have hc := phase_pos_neg d s t
    calc
      _ = (2 - 2 * (Real.cos ((d.1 : ℝ) * s + (d.2 : ℝ) * t) : ℂ)) * phi S p s t := by ring
      _ = _ := by
        rw [← hc]
        simp only [neg_zero, neg_neg, phase_zero, mul_one]
        ring
  have hc (z : Point) : Continuous (Function.uncurry (fun s t => phi S p s t * phase (-z) s t)) :=
    (continuous_phi S p).mul (continuous_phase (-z))
  have hinv (z : Point) :
      boxIntegral (fun s t => phi S p s t * phase (-z) s t) = C^2 * (mass S p z : ℂ) := by
    rw [inversion]
    split_ifs <;> simp [mass, *]
  simp_rw [hform]
  rw [boxIntegral_sub _ _ ((continuous_const.mul (hc 0)).sub (hc d)) (hc (-d)),
    boxIntegral_sub _ _ (continuous_const.mul (hc 0)) (hc d),
    boxIntegral_const_mul, hinv, hinv, hinv]
  push_cast
  ring

theorem normalized_weighted_inversion (S : Finset Point) (p : Point → ℝ) (d : Point) :
    (boxIntegral (fun s t => (2 * (1 - (Real.cos ((d.1 : ℝ) * s + (d.2 : ℝ) * t) : ℂ))) *
       phi S p s t)).re / (2 * Real.pi)^2 =
      2 * mass S p 0 - mass S p d - mass S p (-d) := by
  rw [weighted_inversion]
  have hC : C^2 = (((2 * Real.pi)^2 : ℝ) : ℂ) := by unfold C; push_cast; rfl
  rw [hC, ← Complex.ofReal_mul, Complex.ofReal_re, mul_div_cancel_left₀]
  exact pow_ne_zero _ (ne_of_gt (by positivity))

def weight (x : ℝ) : ℝ := 2 * (1 - Real.cos x)

theorem weight_bounds (x : ℝ) : 0 ≤ weight x ∧ weight x ≤ x^2 := by
  unfold weight
  constructor
  · linarith [Real.cos_le_one x]
  · linarith [Real.one_sub_sq_div_two_le_cos (x := x)]

theorem boxIntegral_norm_bound (f : ℝ → ℝ → ℂ) (g : ℝ → ℝ → ℝ)
    (hf : Continuous f.uncurry) (hg : Continuous g.uncurry)
    (hb : ∀ s t, ‖f s t‖ ≤ g s t) :
    ‖boxIntegral f‖ ≤ ∫ s in -Real.pi..Real.pi, ∫ t in -Real.pi..Real.pi, g s t := by
  have hle : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  have hcont (s : ℝ) : Continuous (f s) := hf.comp (continuous_const.prodMk continuous_id)
  have hcont' (s : ℝ) : Continuous (g s) := hg.comp (continuous_const.prodMk continuous_id)
  have hinner (s : ℝ) :
      ‖∫ t in -Real.pi..Real.pi, f s t‖ ≤ ∫ t in -Real.pi..Real.pi, g s t := by
    apply (intervalIntegral.norm_integral_le_integral_norm hle).trans
    exact intervalIntegral.integral_mono hle ((hcont s).norm.intervalIntegrable _ _)
      ((hcont' s).intervalIntegrable _ _) (hb s)
  unfold boxIntegral
  apply (intervalIntegral.norm_integral_le_integral_norm hle).trans
  exact intervalIntegral.integral_mono hle
    ((intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hf _ _).norm.intervalIntegrable _ _)
    ((intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hg _ _).intervalIntegrable _ _)
    hinner

/-- Replacing a complex integrand by a comparison kernel under a pointwise
envelope. The weighted estimate gains the dot-product's quadratic factor. -/
theorem weighted_box_error (d : Point) (f g : ℝ → ℝ → ℂ) (err : ℝ → ℝ → ℝ)
    (hf : Continuous f.uncurry) (hg : Continuous g.uncurry)
    (he : Continuous err.uncurry) (hb : ∀ s t, ‖f s t - g s t‖ ≤ err s t) :
    ‖boxIntegral (fun s t => (weight ((d.1 : ℝ) * s + (d.2 : ℝ) * t) : ℂ) * f s t) -
      boxIntegral (fun s t => (weight ((d.1 : ℝ) * s + (d.2 : ℝ) * t) : ℂ) * g s t)‖ ≤
      ∫ s in -Real.pi..Real.pi, ∫ t in -Real.pi..Real.pi,
        (((d.1 : ℝ) * s + (d.2 : ℝ) * t)^2) * err s t := by
  have hx : Continuous (fun st : ℝ × ℝ => (d.1 : ℝ) * st.1 + (d.2 : ℝ) * st.2) := by fun_prop
  have hw : Continuous (fun st : ℝ × ℝ => (weight ((d.1 : ℝ) * st.1 + (d.2 : ℝ) * st.2) : ℂ)) := by
    unfold weight
    fun_prop
  let ff : ℝ → ℝ → ℂ := fun s t => (weight ((d.1 : ℝ) * s + (d.2 : ℝ) * t) : ℂ) * f s t
  let gg : ℝ → ℝ → ℂ := fun s t => (weight ((d.1 : ℝ) * s + (d.2 : ℝ) * t) : ℂ) * g s t
  let hh : ℝ → ℝ → ℝ := fun s t => ((d.1 : ℝ) * s + (d.2 : ℝ) * t)^2 * err s t
  change ‖boxIntegral ff - boxIntegral gg‖ ≤ _
  have hff : Continuous ff.uncurry := hw.mul hf
  have hgg : Continuous gg.uncurry := hw.mul hg
  rw [← boxIntegral_sub ff gg hff hgg]
  apply boxIntegral_norm_bound _ hh (show Continuous (Function.uncurry (fun s t => ff s t - gg s t)) from hff.sub hgg)
    ((hx.pow 2).mul he)
  intro s t
  dsimp only [ff, gg, hh]
  rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (weight_bounds _).1]
  have h := hb s t
  have hn := norm_nonneg (f s t - g s t)
  exact mul_le_mul (weight_bounds _).2 h hn (sq_nonneg _)

#print axioms integral_mode
#print axioms singleMode_inversion
#print axioms inversion
#print axioms phase_pos_neg
#print axioms weighted_inversion
#print axioms normalized_weighted_inversion
#print axioms weighted_box_error
end
end AIMath.Markov.I1
