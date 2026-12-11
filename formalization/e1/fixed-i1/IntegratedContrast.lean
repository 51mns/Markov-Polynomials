import GaussianLeading

namespace AIMath.Markov.I1

open MeasureTheory MeasureTheory.Measure Set
noncomputable section

def planeSquare : Set ℂ :=
  {z | |z.re| ≤ Real.pi ∧ |z.im| ≤ Real.pi}

theorem planeSquare_measurable : MeasurableSet planeSquare := by
  exact (isClosed_le Complex.continuous_re.abs continuous_const).measurableSet.inter
    (isClosed_le Complex.continuous_im.abs continuous_const).measurableSet

def radialKernel (b : ℝ) (j : ℕ) (z : ℂ) : ℝ :=
  ‖z‖^j * Real.exp (-b*‖z‖^2)

def weightOnSquare (F : ℂ → ℂ) (u v : ℝ) : ℂ → ℝ :=
  planeSquare.indicator (fun z => weight (planarDot u v z) * (F z).re)

theorem radial_kernel_bound (b : ℝ) (j : ℕ) (hb : 0 < b)
    (hj : j = 3 ∨ j = 4 ∨ j = 5) :
    (∫ z : ℂ, radialKernel b j z) / (2*Real.pi)^2 ≤ b ^ (-((j:ℝ)+2)/2) := by
  simpa [radialKernel, Real.rpow_natCast] using
    radial_gaussian_moment_bound b j hb
      (by rcases hj with h | h | h <;> simp [h])

/-- Integrate the exact three radial error terms from the supplied
pointwise comparison, recording the normalization and all constants. -/
theorem integrated_weighted_comparison (F : ℂ → ℝ) (mF : Measurable F)
    (Q : ℂ → ℝ) (hQ : Continuous Q) (b B u v U3 U4 U5 : ℝ)
    (hb : 0 < b) (hB : 0 < B) (h3 : 0 ≤ U3) (h4 : 0 ≤ U4) (h5 : 0 ≤ U5)
    (hl : ∀ z, b*‖z‖^2 ≤ Q z) (hu : ∀ z, Q z ≤ B*‖z‖^2)
    (hErr : ∀ z, |F z - planarDot u v z^2 * Real.exp (-Q z)| ≤
      U3*radialKernel b 3 z + U4*radialKernel b 4 z + U5*radialKernel b 5 z) :
    (u^2+v^2)/(8*Real.pi*B^2) -
      (U3*b^(-(5:ℝ)/2) + U4*b^(-(6:ℝ)/2) + U5*b^(-(7:ℝ)/2)) ≤
      (∫ z : ℂ, F z)/(2*Real.pi)^2 := by
  let G z := planarDot u v z^2*Real.exp (-Q z)
  let M j := ∫ z : ℂ, radialKernel b j z
  have hM (j : ℕ) : Integrable (radialKernel b j) := radial_nat_gaussian_integrable b hb j
  have hG : Integrable G := anisotropic_directional_integrable Q hQ b u v hb hl
  have hEnv : Integrable (fun z => U3*radialKernel b 3 z + U4*radialKernel b 4 z +
      U5*radialKernel b 5 z) := (((hM 3).const_mul U3).add ((hM 4).const_mul U4)).add ((hM 5).const_mul U5)
  have hD : Integrable (fun z => F z-G z) := by
    apply hEnv.mono'
    · exact mF.aestronglyMeasurable.sub hG.aestronglyMeasurable
    · exact ae_of_all _ (fun z => by simpa [G, Real.norm_eq_abs] using hErr z)
  have hF : Integrable F := by
    have hEq : (fun z => F z - G z + G z) = F := by funext z; ring
    rw [← hEq]
    exact hD.add hG
  have hdiff : (∫ z, G z)-(∫ z, F z) ≤ U3*M 3 + U4*M 4 + U5*M 5 := by
    rw [← integral_sub hG hF]
    let Env z := U3*radialKernel b 3 z+U4*radialKernel b 4 z+U5*radialKernel b 5 z
    have hle : (∫ z, G z-F z) ≤ ∫ z, Env z := by
      apply integral_mono (hG.sub hF) hEnv
      intro z
      exact (show G z - F z ≤ |F z-G z| by simpa [neg_sub] using neg_le_abs (F z-G z)).trans (hErr z)
    refine hle.trans_eq ?_
    unfold Env M
    have hsum₁ : (∫ z, U3*radialKernel b 3 z + U4*radialKernel b 4 z) =
        (∫ z, U3*radialKernel b 3 z) + (∫ z, U4*radialKernel b 4 z) :=
      integral_add ((hM 3).const_mul U3) ((hM 4).const_mul U4)
    have hsum₂ : (∫ z, U3*radialKernel b 3 z + U4*radialKernel b 4 z + U5*radialKernel b 5 z) =
        (∫ z, U3*radialKernel b 3 z + U4*radialKernel b 4 z) + (∫ z, U5*radialKernel b 5 z) :=
      integral_add (((hM 3).const_mul U3).add ((hM 4).const_mul U4)) ((hM 5).const_mul U5)
    rw [hsum₂, hsum₁]; simp only [integral_const_mul]
  have hN : 0 < (2*Real.pi)^2 := by positivity
  have hscaled := div_le_div_of_nonneg_right hdiff hN.le
  rw [sub_div, add_div, add_div, mul_div_assoc, mul_div_assoc, mul_div_assoc] at hscaled
  have hmain := anisotropic_directional_lower Q hQ b B u v hb hB hl hu
  have h3' := mul_le_mul_of_nonneg_left (radial_kernel_bound b 3 hb (by simp)) h3
  have h4' := mul_le_mul_of_nonneg_left (radial_kernel_bound b 4 hb (by simp)) h4
  have h5' := mul_le_mul_of_nonneg_left (radial_kernel_bound b 5 hb (by simp)) h5
  dsimp [M] at hscaled
  norm_num at h3' h4' h5' ⊢
  change _ ≤ (∫ z, G z)/(2*Real.pi)^2 at hmain
  linarith only [hscaled, hmain, h3', h4', h5']

/-- Weighted comparison on and off the torus square. The outside-square
tail is handled by the same cubic envelope, because r₀ ≤ π. -/
theorem weightOnSquare_pointwise (F : ℂ → ℂ) (Q : ℂ → ℝ)
    (b A r₀ u v : ℝ) (hb : 0 ≤ b) (hA : 0 ≤ A) (hr₀ : 0 < r₀) (hrπ : r₀ ≤ Real.pi)
    (hCut : A*r₀ ≤ b)
    (hl : ∀ z, 2*b*‖z‖^2 ≤ Q z)
    (hf : ∀ z ∈ planeSquare, ‖F z‖ ≤ Real.exp (-b*‖z‖^2))
    (hlocal : ∀ z ∈ planeSquare, ‖z‖ ≤ r₀ → ∃ R : ℂ,
      ‖R‖ ≤ A*‖z‖^3 ∧ F z = Complex.exp (-(Q z : ℂ)+R)) :
    let E := u^2+v^2
    ∀ z, |weightOnSquare F u v z - planarDot u v z^2*Real.exp (-Q z)| ≤
      (2*E/r₀)*radialKernel b 3 z + (E^2/12)*radialKernel b 4 z +
        (E*A)*radialKernel b 5 z := by
  intro E z
  let G := Complex.exp (-(Q z : ℂ))
  let r := ‖z‖
  let D := planarDot u v z
  let W := Real.exp (-b*r^2)
  have hG : ‖G‖ ≤ W := by
    unfold G W
    rw [Complex.norm_exp, Complex.neg_re, Complex.ofReal_re]
    apply Real.exp_le_exp.mpr
    have h := hl z
    have hn : 0 ≤ b*‖z‖^2 := by positivity
    dsimp [r]
    linarith
  have hGre : G.re = Real.exp (-Q z) := by
    unfold G
    rw [← Complex.ofReal_neg, ← Complex.ofReal_exp, Complex.ofReal_re]
  by_cases hz : z ∈ planeSquare
  · have herr := saddle_global_error (F z) (Q z) b 1 A r r₀ hb (by norm_num) hA
      (norm_nonneg _) hr₀ hCut (by simpa [r] using hl z) (by simpa [r] using hf z hz)
      (by simpa [r] using hlocal z hz)
    have hcomp := weighted_saddle_envelope (F z) G A 1 r r₀ D E W
      (planarDot_bound _ _ _) (by simpa only [W, G, mul_one, neg_mul] using herr) hG
    rw [weightOnSquare, indicator_of_mem hz]
    calc
      _ = |(((weight D : ℂ)*F z - ((D^2:ℝ):ℂ)*G)).re| := by
        rw [Complex.sub_re, Complex.mul_re, Complex.mul_re, Complex.ofReal_im,
          Complex.ofReal_im, Complex.ofReal_re, Complex.ofReal_re, zero_mul, zero_mul,
          sub_zero, sub_zero, hGre]
      _ ≤ _ := Complex.abs_re_le_norm _
      _ ≤ _ := hcomp
      _ = _ := by unfold radialKernel W r; ring
  · have hr : r₀ ≤ r := by
      by_contra! h
      apply hz
      refine ⟨(Complex.abs_re_le_norm z).trans (h.le.trans hrπ),
        (Complex.abs_im_le_norm z).trans (h.le.trans hrπ)⟩
    have h1 : 1 ≤ r/r₀ := (le_div_iff₀ hr₀).mpr (by simpa using hr)
    have hGreal : Real.exp (-Q z) ≤ W := by
      simpa only [G, Complex.norm_exp, Complex.neg_re, Complex.ofReal_re] using hG
    have hnorm : D^2 ≤ E*r^2 := planarDot_bound _ _ _
    rw [weightOnSquare, indicator_of_notMem hz, _root_.zero_sub, abs_neg, abs_of_nonneg (by positivity)]
    change D^2 * Real.exp (-Q z) ≤ _
    calc
      _ ≤ (E*r^2)*W := mul_le_mul hnorm hGreal (by positivity) (by positivity)
      _ ≤ (2*(r/r₀))*(E*r^2)*W := by
        apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
        conv_lhs => rw [← one_mul (E*r^2)]
        exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = (2*E/r₀)*radialKernel b 3 z := by unfold radialKernel W r; ring
      _ ≤ _ := by
        unfold radialKernel E
        exact (le_add_of_nonneg_right (by positivity)).trans (le_add_of_nonneg_right (by positivity))

/-- Move the weighted continuous torus integral to a square indicator on
the full Fourier plane. This is an identity; there is no discarded edge. -/
theorem weightOnSquare_integral_eq_box (F : ℂ → ℂ) (hF : Continuous F) (u v : ℝ) :
    (∫ z : ℂ, weightOnSquare F u v z) =
      (boxIntegral (fun s t => (weight (u*s+v*t) : ℂ)*F (s+t*Complex.I))).re := by
  let W (p : ℝ × ℝ) := (weight (u*p.1+v*p.2) : ℂ)*F (p.1+p.2*Complex.I)
  have hc : Continuous W := by
    unfold W weight; fun_prop
  let I := Icc (-Real.pi) Real.pi
  have hi : IntegrableOn W (I ×ˢ I) ((volume : Measure ℝ).prod volume) := by
    rw [← volume_eq_prod]
    exact hc.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  have hmap := Complex.volume_preserving_equiv_real_prod.symm.integral_comp
    Complex.measurableEquivRealProd.symm.measurableEmbedding (weightOnSquare F u v)
  rw [← hmap]
  have hEq : (fun p : ℝ × ℝ => weightOnSquare F u v (Complex.measurableEquivRealProd.symm p)) =
      (I ×ˢ I).indicator (fun p => (W p).re) := by
    funext p
    have hz : (Complex.measurableEquivRealProd.symm p : ℂ) = (p.1 : ℂ) + p.2*Complex.I := by
      apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im]
    have hmem : (Complex.measurableEquivRealProd.symm p : ℂ) ∈ planeSquare ↔ p ∈ I ×ˢ I := by
      change _ ↔ p.1 ∈ I ∧ p.2 ∈ I
      rw [hz]
      simp [planeSquare, I, abs_le, Complex.mul_re, Complex.mul_im]
    by_cases h : p ∈ I ×ˢ I
    · rw [indicator_of_mem h, weightOnSquare, indicator_of_mem (hmem.mpr h), hz]
      simp [W, planarDot, Complex.mul_re, Complex.mul_im]
    · rw [indicator_of_notMem h, weightOnSquare, indicator_of_notMem (fun hh => h (hmem.mp hh))]
  change (∫ p : ℝ × ℝ, weightOnSquare F u v (Complex.measurableEquivRealProd.symm p)) = _
  rw [hEq, integral_indicator (measurableSet_Icc.prod measurableSet_Icc), volume_eq_prod]
  have hre : (∫ p in I ×ˢ I, (W p).re ∂(volume.prod volume)) =
      (∫ p in I ×ˢ I, W p ∂(volume.prod volume)).re := integral_re hi
  rw [hre, setIntegral_prod W hi]
  unfold boxIntegral
  have hpi : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  simp only [intervalIntegral.integral_of_le hpi]
  simp only [I, integral_Icc_eq_integral_Ioc, W]

#print axioms weightOnSquare_integral_eq_box
#print axioms weightOnSquare_pointwise
#print axioms radial_kernel_bound
#print axioms integrated_weighted_comparison
end
end AIMath.Markov.I1
