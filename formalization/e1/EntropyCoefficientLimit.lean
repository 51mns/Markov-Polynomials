import EntropySaddleLimit
import EntropyPolynomialMass
import SaddleMoment
import WordEVW

namespace AIMath.Markov
open Filter Set I1 MvPolynomial
open scoped Topology

private theorem markovProbability_le_one (H : List Bool) (c : Point) (s t : ℝ) :
    siteProbability H c s t 0 ≤ 1 := by
  classical
  have hn (j : Point) : 0 ≤ siteProbability H c s t j := by
    unfold siteProbability
    exact div_nonneg (mul_nonneg (siteCoeff_nonneg _ _) (Real.exp_pos _).le)
      (entropyWordPartition_pos _ _ _).le
  have hsum : ∑ j ∈ wordSites H c, siteProbability H c s t j = 1 := by
    have h := congrArg Complex.re (word_phi_zero H c s t)
    simpa [phi,phase,mode] using h
  by_cases h : 0 ∈ wordSites H c
  · rw [← hsum]
    exact Finset.single_le_sum (fun j _ => hn j) h
  · have hh := wordMass_eq_probability H c s t 0
    simp [mass,h] at hh
    linarith

private theorem polynomialMass_log_negligible (B P : ℕ → ℝ) (c : ℝ)
    (hc : 0 < c) (hB : Tendsto B atTop atTop)
    (hP : ∀ᶠ n in atTop, c/(B n)^2 ≤ P n ∧ P n ≤ 1) :
    Tendsto (fun n => Real.log (P n)/B n) atTop (𝓝 0) := by
  have hBpos : ∀ᶠ n in atTop, 0 < B n := hB.eventually_gt_atTop 0
  have hlog : Tendsto (fun n => Real.log (B n)/B n) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hB
  have hC : Tendsto (fun n => Real.log c/B n) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv,Function.comp_def] using
      (tendsto_inv_atTop_zero.comp hB).const_mul (Real.log c)
  have hLo : Tendsto (fun n => Real.log (c/(B n)^2)/B n) atTop (𝓝 0) := by
    have h := hC.sub (hlog.const_mul (2:ℝ))
    simp at h
    apply h.congr'
    filter_upwards [hBpos] with n hn
    rw [Real.log_div hc.ne' (pow_ne_zero _ hn.ne'),Real.log_pow]
    norm_num
    ring
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hLo tendsto_const_nhds
  · filter_upwards [hP,hBpos] with n hp hn
    exact div_le_div_of_nonneg_right (Real.log_le_log (div_pos hc (pow_pos hn _)) hp.1) hn.le
  · filter_upwards [hP,hBpos] with n hp hn
    have hpp : 0 ≤ P n := (div_pos hc (pow_pos hn _)).le.trans hp.1
    exact div_nonpos_of_nonpos_of_nonneg (Real.log_nonpos hpp hp.2) hn.le

private theorem wordCoeff_tilt_log (H : List Bool) (c : Point) (sx sy : ℝ)
    (hp : 0 < siteProbability H c sx sy 0) :
    0 < siteCoeff H c ∧
    Real.log (siteCoeff H c) = Real.log (wordZ H sx sy) -
      saddlePairing (sx,sy) ((c.1:ℝ),(c.2:ℝ)) + Real.log (siteProbability H c sx sy 0) := by
  let X := sx*(c.1:ℝ)+sy*(c.2:ℝ)
  have hZ : 0 < wordZ H sx sy := entropyWordPartition_pos H sx sy
  have hp' : 0 < siteCoeff H c * Real.exp X / wordZ H sx sy := by
    simpa [siteProbability,X] using hp
  have hA : 0 < siteCoeff H c := by
    have hh : 0 < siteCoeff H c * Real.exp X := by simpa using (lt_div_iff₀ hZ).mp hp'
    exact pos_of_mul_pos_left hh (Real.exp_pos _).le
  refine ⟨hA,?_⟩
  have hh : siteProbability H c sx sy 0 = siteCoeff H c * Real.exp X/wordZ H sx sy := by
    simp [siteProbability,X]
  rw [hh, Real.log_div (mul_ne_zero hA.ne' (Real.exp_pos _).ne') hZ.ne',
    Real.log_mul hA.ne' (Real.exp_pos _).ne',Real.log_exp]
  change _ = _ - X + (_ + X - _)
  ring

/-- E1 coefficient exponent for the original three-variable EVW numerator,
with an explicit unique canonical saddle. A polynomial lower bound on its
central tilted mass suffices; this does not assert a sharp local limit or
the analytic entropy-Hessian refinement. -/
theorem actualEVW_coefficient_entropy_limit
    (a b : ℕ → ℕ) (turns : ℕ → List Bool) (α : ℝ)
    (i j k : ℕ → ℕ) (z : MarkovTiltSpace)
    (ha : ∀ n, 0 < a n) (hab : ∀ n, a n < b n)
    (hcop : ∀ n, (a n).Coprime (b n))
    (hlab : ∀ n, fareyLabel (0,1) (1,2) (turns n) = (a n, a n+b n))
    (hdeg : ∀ n, i n+j n+k n = a n+b n-1)
    (hbInf : Tendsto (fun n => (b n : ℝ)) atTop atTop) (hα : 0 ≤ α)
    (hslope : Tendsto (fun n => (a n : ℝ)/(b n : ℝ)) atTop (𝓝 α))
    (hc : Tendsto (fun n => (b n : ℝ)⁻¹ • centerVec ((i n:ℤ),(k n:ℤ))) atTop (𝓝 z))
    (h0 : 0 < z 0) (h1 : 0 < z 1) (h2 : z 0 + z 1 < 1+α)
    (h3 : -(α^2) < (1-α)*z 0 - α*z 1) :
    let coeff n : ℝ := ((evwNumerator (X 0 : CoeffUVW) (X 1) (X 2) (turns n)).coeff
      (triple (i n) (j n) (k n)) : ℤ)
    let f := limitingSaddleObjective α (tiltCoordinates z)
    ∃ x : ℝ × ℝ, (∀ y, f x ≤ f y) ∧ (∀ y, (∀ q, f y ≤ f q) → y = x) ∧
      (∀ᶠ n in atTop, 0 < coeff n) ∧
      Tendsto (fun n => Real.log (coeff n)/(b n : ℝ)) atTop (𝓝 (f x)) := by
  intro coeff f
  let W n := (christoffelInternal (a n) (b n)).map Bool.not
  let c (n : ℕ) : Point := ((i n:ℤ),(k n:ℤ))
  let μ n := centerVec (c n)
  let w n := tiltCoordinates ((b n:ℝ)⁻¹ • μ n)
  have hb (n : ℕ) : 0 < b n := (ha n).trans (hab n)
  have hB (n : ℕ) : 0 < (b n : ℝ) := by exact_mod_cast hb n
  have hCC (n : ℕ) : coeff n = siteCoeff (W n) (c n) :=
    wordCoeff_EVW (ha n) (hb n) (turns n) (hlab n) _ _ _ (hdeg n)
  obtain ⟨M,hM,τ,hτ⟩ := actualChristoffel_minimizers_eventually a b α μ z ha hab hbInf
    hslope hc h0 h1 h2 h3
  let p n := tiltCoordinates (τ n)
  have hw : Tendsto w atTop (𝓝 (tiltCoordinates z)) := by
    have hCont : Continuous tiltCoordinates :=
      (PiLp.continuous_apply 2 ((fun _ : Fin 2 => ℝ)) 0).prodMk
        (PiLp.continuous_apply 2 ((fun _ : Fin 2 => ℝ)) 1)
    exact hCont.continuousAt.tendsto.comp hc
  obtain ⟨x,hxmin,hxT,hxUnique⟩ := markovSaddles_converge_of_bounded_minimizers
    a b turns ha hab hcop hlab hbInf hα hslope w p (tiltCoordinates z) hw M hM.le
    (hτ.mono fun _ h => ⟨h.1,h.2.1⟩)
  obtain ⟨C,K,hC,hMass⟩ := word_stationary_center_polynomial_mass M hM.le
  have hLarge : ∀ᶠ n in atTop, K+2 ≤ (b n : ℝ) := hbInf.eventually_ge_atTop _
  let P n := siteProbability (W n) (c n) (τ n 0) (τ n 1) 0
  have hP : ∀ᶠ n in atTop, (C/4)/(b n:ℝ)^2 ≤ P n ∧ P n ≤ 1 := by
    filter_upwards [hτ,hLarge] with n hn hLn
    have hwL : (W n).length = a n+b n-2 := by simp [W,christoffelInternal]
    have hbL : (b n:ℝ) ≤ ((W n).length:ℝ)+2 := by
      have ht : b n ≤ (W n).length+2 := by rw [hwL]; omega
      exact_mod_cast ht
    have hL : ((W n).length:ℝ) ≤ 2*(b n:ℝ) := by
      have ht : (W n).length ≤ 2*b n := by rw [hwL]; have := hab n; omega
      exact_mod_cast ht
    have hWp : 0 < (W n).length := by have := ha n; have := hab n; omega
    have hh := hMass (W n) (c n) (τ n 0) (τ n 1) (by linarith) hn.1.1 hn.1.2
      (stationary_fderiv_to_word_moment _ _ _ 1 0 hn.2.2)
      (stationary_fderiv_to_word_moment _ _ _ 0 1 hn.2.2)
    refine ⟨?_,markovProbability_le_one _ _ _ _⟩
    have hComp : C/(2*(b n:ℝ))^2 ≤ C/((W n).length:ℝ)^2 :=
      div_le_div_of_nonneg_left hC.le (by positivity) (pow_le_pow_left₀ (by positivity) hL 2)
    exact (le_of_eq (by ring : (C/4)/(b n:ℝ)^2 = C/(2*(b n:ℝ))^2)).trans (hComp.trans hh)
  have hReg := polynomialMass_log_negligible (fun n => (b n:ℝ)) P (C/4) (by positivity) hbInf hP
  have hPos : ∀ᶠ n in atTop, 0 < P n := hP.mono fun n hn => (div_pos (by positivity) (pow_pos (hB n) _)).trans_le hn.1
  let R := max M (max |x.1| |x.2|)
  have hR : 0 ≤ R := hM.le.trans (le_max_left _ _)
  have hxR : x ∈ pressureBox R :=
    ⟨(le_max_left _ _).trans (le_max_right _ _),(le_max_right _ _).trans (le_max_right _ _)⟩
  have hUR := normalizedFinitePressure_uniformly a b turns ha hab hcop hlab hbInf hα hslope R hR
  have hpR : ∀ᶠ n in atTop, p n ∈ pressureBox R :=
    hτ.mono fun n hn => ⟨hn.1.1.trans (le_max_left _ _),hn.1.2.trans (le_max_left _ _)⟩
  have hlimP : Tendsto (fun n => normalizedFinitePressure a b n (p n)) atTop
      (𝓝 (realMarkovPressure α x)) := hUR.tendsto_comp
      (hUR.continuousOn (Eventually.of_forall fun n => (normalizedFinitePressure_continuous a b n).continuousOn) x hxR)
      (by simpa only [inf_idem] using hxT.inf (tendsto_principal.mpr hpR))
  have hlimTilt : Tendsto (fun n => saddlePairing (p n) (w n)) atTop
      (𝓝 (saddlePairing x (tiltCoordinates z))) := by
    unfold saddlePairing
    exact ((continuous_fst.continuousAt.tendsto.comp hxT).mul
      (continuous_fst.continuousAt.tendsto.comp hw)).add
      ((continuous_snd.continuousAt.tendsto.comp hxT).mul
      (continuous_snd.continuousAt.tendsto.comp hw))
  refine ⟨x,hxmin,hxUnique,?_,?_⟩
  · filter_upwards [hPos] with n hn
    rw [hCC]
    exact (wordCoeff_tilt_log _ _ _ _ hn).1
  · have h := (hlimP.sub hlimTilt).add hReg
    rw [add_zero] at h
    apply h.congr'
    filter_upwards [hPos] with n hn
    rw [hCC,(wordCoeff_tilt_log _ _ _ _ hn).2]
    unfold normalizedFinitePressure saddlePairing
    dsimp [p,w,tiltCoordinates,μ,c,centerVec,P,W]
    ring

#print axioms actualEVW_coefficient_entropy_limit
#print axioms polynomialMass_log_negligible
#print axioms wordCoeff_tilt_log
end AIMath.Markov
