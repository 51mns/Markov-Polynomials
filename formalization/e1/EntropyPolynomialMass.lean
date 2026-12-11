import QualThreshold

namespace AIMath.Markov.I1
open MeasureTheory
open scoped BigOperators
noncomputable section

private theorem rpow_inv_sq_sqrt (x : ℝ) (hx : 0 < x) :
    x^(-(5:ℝ)/2) = (x^2*Real.sqrt x)⁻¹ := by
  rw [show (-(5:ℝ)/2) = -(2+1/2) by norm_num, Real.rpow_neg hx.le,
    Real.rpow_add hx, ← Real.sqrt_eq_rpow]
  norm_num

private theorem rpow_inv_cube (x : ℝ) (hx : 0 < x) :
    x^(-(6:ℝ)/2) = (x^3)⁻¹ := by
  rw [show (-(6:ℝ)/2) = -(3:ℝ) by norm_num, Real.rpow_neg hx.le]
  norm_num

private theorem rpow_inv_cube_sqrt (x : ℝ) (hx : 0 < x) :
    x^(-(7:ℝ)/2) = (x^3*Real.sqrt x)⁻¹ := by
  rw [show (-(7:ℝ)/2) = -(3+1/2) by norm_num, Real.rpow_neg hx.le,
    Real.rpow_add hx, ← Real.sqrt_eq_rpow]
  norm_num

theorem manuscript_scalar_half_gap (β A₀ V L E : ℝ)
    (hb : 0 < β) (hA : 0 < A₀) (hV : 0 < V) (hL : 1 ≤ L)
    (hE : 0 < E) (hE2 : E ≤ 2) (hAmbient : Real.sqrt β ≤ A₀)
    (hLength : 16*Real.pi*A₀*V^2 ≤ β^3*Real.sqrt β*Real.sqrt L) :
    (2*E/(β/A₀))*(β*L)^(-(5:ℝ)/2) + (E^2/12)*(β*L)^(-(6:ℝ)/2) +
      (E*(A₀*L))*(β*L)^(-(7:ℝ)/2) ≤ E/(16*Real.pi*(V*L/2)^2) := by
  have hLp : 0 < L := by linarith
  have hβr : 0 < Real.sqrt β := Real.sqrt_pos.mpr hb
  have hLr : 0 < Real.sqrt L := Real.sqrt_pos.mpr hLp
  have hLr1 : 1 ≤ Real.sqrt L := by simpa using Real.sqrt_le_sqrt hL
  have hLsq := Real.sq_sqrt hLp.le
  let D := β^3 * L^2 * Real.sqrt β * Real.sqrt L
  have hD : 0 < D := by unfold D; positivity
  have hp : 0 < β*L := mul_pos hb hLp
  rw [rpow_inv_sq_sqrt _ hp, rpow_inv_cube _ hp, rpow_inv_cube_sqrt _ hp,
    Real.sqrt_mul hb.le L]
  have h1 : (2*E/(β/A₀))*((β*L)^2*(Real.sqrt β*Real.sqrt L))⁻¹ = (2*E*A₀)/D := by
    unfold D; field_simp
  have h2 : (E^2/12)*((β*L)^3)⁻¹ = ((E^2/12)*(Real.sqrt β/Real.sqrt L))/D := by
    unfold D; field_simp; rw [hLsq]
  have h3 : (E*(A₀*L))*((β*L)^3*(Real.sqrt β*Real.sqrt L))⁻¹ = E*A₀/D := by
    unfold D; field_simp
  rw [h1,h2,h3, ← add_div, ← add_div]
  have hh : (E^2/12)*(Real.sqrt β/Real.sqrt L) ≤ E*A₀ := by
    have hbase : Real.sqrt β/Real.sqrt L ≤ A₀ := by
      apply (div_le_iff₀ hLr).2
      exact hAmbient.trans (by nlinarith only [mul_nonneg hA.le (sub_nonneg.mpr hLr1)])
    apply (mul_le_mul_of_nonneg_left hbase (by positivity)).trans
    apply mul_le_mul_of_nonneg_right _ hA.le
    nlinarith only [mul_nonneg hE.le (sub_nonneg.mpr hE2)]
  have hs : (2*E*A₀+(E^2/12)*(Real.sqrt β/Real.sqrt L)+E*A₀)/D ≤ (4*E*A₀)/D :=
    div_le_div_of_nonneg_right (by linarith) hD.le
  apply hs.trans
  have hMain : (16*Real.pi*(V*L/2)^2) = 4*Real.pi*V^2*L^2 := by ring
  rw [hMain, div_le_div_iff₀ hD (by positivity)]
  unfold D
  have hscaled := mul_le_mul_of_nonneg_left hLength
    (show 0 ≤ E*L^2 by positivity)
  nlinarith only [hscaled]

theorem word_contrast_lower_of_local (H : List Bool) (c d : Point) (sx sy η Λ : ℝ)
    (hη : 0 < η) (h1 : η ≤ 1) (hx : η ≤ Real.exp sx) (hw : η ≤ Real.exp sy)
    (h1' : 1 ≤ Λ) (hx' : Real.exp sx ≤ Λ) (hw' : Real.exp sy ≤ Λ)
    (hL : 3 ≤ H.length)
    (Q : ℂ → ℝ) (hQ : Continuous Q) (b A B r₀ : ℝ)
    (hb : 0 < b) (hA : 0 ≤ A) (hB : 0 < B) (hr₀ : 0 < r₀) (hrπ : r₀ ≤ Real.pi)
    (hBdecay : b ≤ ((η^3/(32*Λ^3))^2/(9*Real.pi^2))*(H.length:ℝ))
    (hCut : A*r₀ ≤ b)
    (hLower : ∀ z, 2*b*‖z‖^2 ≤ Q z)
    (hActualUpper : ∀ z, Q z ≤ B*‖z‖^2)
    (hLocal : ∀ z ∈ planeSquare, ‖z‖ ≤ r₀ → ∃ R : ℂ,
      ‖R‖ ≤ A*‖z‖^3 ∧ planarPhi H c sx sy z = Complex.exp (-(Q z : ℂ)+R))
    (hGap :
      let E := ((d.1 : ℝ)^2+(d.2 : ℝ)^2)
      (2*E/r₀)*b^(-(5:ℝ)/2)+(E^2/12)*b^(-(6:ℝ)/2)+(E*A)*b^(-(7:ℝ)/2) ≤
        E/(16*Real.pi*B^2)) :
    ((d.1:ℝ)^2+(d.2:ℝ)^2)/(16*Real.pi*B^2) ≤ (boxIntegral (fun s t => (2 * (1 - (Real.cos
          ((d.1 : ℝ)*s+(d.2 : ℝ)*t) : ℂ))) * phi (wordSites H c) (siteProbability H c sx sy) s t)).re
      / (2*Real.pi)^2 := by
  let E := ((d.1 : ℝ)^2+(d.2 : ℝ)^2)
  let F := planarPhi H c sx sy
  have hF : Continuous F := planarPhi_continuous _ _ _ _
  have htorus : ∀ z ∈ planeSquare, ‖F z‖ ≤ Real.exp (-b*‖z‖^2) := by
    intro z hz
    have h := word_phi_gaussian_torus H c sx sy η Λ z.re z.im
      hη h1 hx hw h1' hx' hw' hz.1 hz.2 hL
    change ‖F z‖ ≤ _
    refine h.trans ?_
    apply Real.exp_le_exp.mpr
    have hn : 0 ≤ z.re^2+z.im^2 := by positivity
    have hdom := mul_le_mul_of_nonneg_right hBdecay hn
    rw [Complex.sq_norm, Complex.normSq_apply]
    simpa [neg_mul, pow_two] using neg_le_neg hdom
  have hl : ∀ z, b*‖z‖^2 ≤ Q z := fun z => by
    have hh := hLower z
    change 2*b*‖z‖^2 ≤ Q z at hh
    have hn : 0 ≤ b*‖z‖^2 := by positivity
    linarith
  have hErr := weightOnSquare_pointwise F Q b A r₀ (d.1:ℝ) (d.2:ℝ)
    hb.le hA hr₀ hrπ hCut hLower htorus hLocal
  have hm : Measurable (weightOnSquare F (d.1:ℝ) (d.2:ℝ)) := by
    apply Measurable.indicator _ planeSquare_measurable
    apply Continuous.measurable
    unfold planarDot weight
    fun_prop
  have hbc := integrated_weighted_comparison _ hm Q hQ b B (d.1:ℝ) (d.2:ℝ)
    (2*E/r₀) (E^2/12) (E*A) hb hB
    (by unfold E; positivity) (by positivity) (by unfold E; positivity) hl hActualUpper hErr
  have hHalf : E/(16*Real.pi*B^2) ≤ E/(8*Real.pi*B^2) -
      ((2*E/r₀)*b^(-(5:ℝ)/2)+(E^2/12)*b^(-(6:ℝ)/2)+(E*A)*b^(-(7:ℝ)/2)) := by
    have hEq : E/(8*Real.pi*B^2) = 2*(E/(16*Real.pi*B^2)) := by ring
    rw [hEq]
    linarith only [hGap]
  have hPos : E/(16*Real.pi*B^2) ≤
      (∫ z, weightOnSquare F (d.1:ℝ) (d.2:ℝ) z)/(2*Real.pi)^2 :=
    hHalf.trans hbc
  rw [weightOnSquare_integral_eq_box _ hF] at hPos
  refine hPos.trans ?_
  apply le_of_eq
  congr 3
  funext s t
  simp [F, planarPhi, weight, Complex.ofReal_mul, Complex.ofReal_sub, Complex.mul_re, Complex.mul_im]

theorem word_stationary_center_polynomial_mass (M : ℝ) (hM : 0 ≤ M) :
    ∃ C K : ℝ, 0 < C ∧ ∀ (H : List Bool) (c : Point) (sx sy : ℝ), K ≤ (H.length:ℝ) →
      |sx| ≤ M → |sy| ≤ M →
      (moment Finset.univ (baseTiltWeight H sx sy) (centeredDirectionalScore H c 1 0) 1 0 = 0) →
      (moment Finset.univ (baseTiltWeight H sx sy) (centeredDirectionalScore H c 0 1) 1 0 = 0) →
      C/(H.length:ℝ)^2 ≤ siteProbability H c sx sy 0 := by
  let η := Real.exp (-M)
  let Λ := Real.exp M
  let q := η^3/(32*Λ^3)
  let β := q^2/(18*Real.pi^2)
  have hb : 0 < β := by dsimp [β,q,η,Λ]; positivity
  obtain ⟨r,A,hr,hA,hLoc⟩ := wordLocal_planar M hM
  obtain ⟨V,hV,hCov⟩ := wordQuadratic_box_bounds M hM
  let ρ := min r Real.pi
  have hρ : 0 < ρ := lt_min hr Real.pi_pos
  let A₀ := max (1+2*A) (max (Real.sqrt β) (β/ρ))
  have hA₀ : 0 < A₀ := by
    have h := le_max_left (1+2*A) (max (Real.sqrt β) (β/ρ))
    dsimp [A₀]; linarith
  let V₀ := 4*(1+V)
  have hV₀ : 0 < V₀ := by dsimp [V₀]; positivity
  let L₀ := (16*Real.pi*A₀*V₀^2)/(β^3*Real.sqrt β)
  have hL₀ : 0 ≤ L₀ := by dsimp [L₀]; positivity
  let C := (8*Real.pi*V₀^2)⁻¹
  refine ⟨C,max 3 (L₀^2),by positivity,?_⟩
  intro H c sx sy hL hsx hsy hX hY
  let d : Point := (1,0)
  have hE : 0 < ((d.1:ℝ)^2+(d.2:ℝ)^2) := by norm_num [d]
  have hE₂ : ((d.1:ℝ)^2+(d.2:ℝ)^2) ≤ 2 := by norm_num [d]
  let L : ℝ := H.length
  let E := (d.1:ℝ)^2+(d.2:ℝ)^2
  have h3 : (3:ℝ) ≤ L := (le_max_left _ _).trans hL
  have h3n : 3 ≤ H.length := by dsimp [L] at h3; exact_mod_cast h3
  have hL1 : 1 ≤ L := by linarith
  have hLp : 0 < L := by linarith
  have hrad : β/A₀ ≤ ρ := by
    have hAA : β/ρ ≤ A₀ := (le_max_right _ _).trans (le_max_right _ _)
    exact (div_le_iff₀ hA₀).2 (by
      have := (div_le_iff₀ hρ).mp hAA
      linarith only [show ρ * A₀ = A₀*ρ by ring,this])
  have hAs : 2*A ≤ A₀ := (by linarith : 2*A ≤ 1+2*A).trans (le_max_left _ _)
  have hVS : 2*V ≤ V₀/2 := by dsimp [V₀]; linarith
  have smallA : A*(L+1) ≤ A₀*L := by nlinarith
  have smallV : V*(L+1) ≤ V₀*L/2 := by nlinarith
  have hLength : 16*Real.pi*A₀*V₀^2 ≤ β^3*Real.sqrt β*Real.sqrt L := by
    have hbase : L₀^2 ≤ L := (le_max_right _ _).trans hL
    have hroot := Real.sqrt_le_sqrt hbase
    rw [Real.sqrt_sq hL₀] at hroot
    exact (div_le_iff₀ (by positivity : 0 < β^3*Real.sqrt β)).mp hroot |>.trans_eq (by ring)
  have hGap := manuscript_scalar_half_gap β A₀ V₀ L E hb hA₀ hV₀ hL1 hE hE₂
    ((le_max_left _ _).trans (le_max_right _ _)) hLength
  have hdecay : β*L ≤ (q^2/(9*Real.pi^2))*L := by
    apply mul_le_mul_of_nonneg_right _ hLp.le
    dsimp [β]
    have hpi : 0 < Real.pi^2 := by positivity
    have hp : 0 ≤ q^2/(18*Real.pi^2) := by positivity
    nlinarith only [hp, show q^2/(9*Real.pi^2) = 2*(q^2/(18*Real.pi^2)) by (field_simp; ring)]
  have hfloor : L ≤ 6*((H.length/3:ℕ):ℝ) := by
    have hn : H.length ≤ 6*(H.length/3) := by omega
    dsimp [L]; exact_mod_cast hn
  have hLq : 2*(β*L) ≤ (2*q^2/(3*Real.pi^2))*((H.length/3:ℕ):ℝ) := by
    have h := mul_le_mul_of_nonneg_left hfloor (show 0 ≤ β by positivity)
    calc
      _ ≤ 2*(β*(6*((H.length/3:ℕ):ℝ))) := by linarith only [h]
      _ = _ := by dsimp [β]; ring
  have hLower : ((d.1:ℝ)^2+(d.2:ℝ)^2)/(16*Real.pi*(V₀*L/2)^2) ≤
      (boxIntegral (fun s t => (2 * (1 - (Real.cos
        ((d.1:ℝ)*s+(d.2:ℝ)*t):ℂ))) *
          phi (wordSites H c) (siteProbability H c sx sy) s t)).re / (2*Real.pi)^2 := by
    apply word_contrast_lower_of_local H c d sx sy η Λ (Real.exp_pos _)
        (by simpa [η] using hM)
        (Real.exp_le_exp.mpr ((abs_le.mp hsx).1))
        (Real.exp_le_exp.mpr ((abs_le.mp hsy).1))
        (by simpa [Λ] using hM)
        (Real.exp_le_exp.mpr ((abs_le.mp hsx).2))
        (Real.exp_le_exp.mpr ((abs_le.mp hsy).2)) h3n (wordQuadratic H c sx sy) (wordQuadratic_continuous H c sx sy)
        (β*L) (A₀*L) (V₀*L/2) (β/A₀) (by positivity) (by positivity) (by positivity)
            (by positivity) (hrad.trans (min_le_right _ _)) hdecay ?_ ?_ ?_ ?_ hGap
    · field_simp; norm_num
    · intro z
      exact (mul_le_mul_of_nonneg_right hLq (sq_nonneg _)).trans (hCov H c sx sy hsx hsy hX hY z).1
    · intro z
      exact (hCov H c sx sy hsx hsy hX hY z).2.trans (mul_le_mul_of_nonneg_right smallV (sq_nonneg _))
    · intro z hz hrz
      obtain ⟨R,hR,hF⟩ := hLoc H c sx sy hsx hsy hX hY z (hrz.trans (hrad.trans (min_le_left _ _)))
      exact ⟨R,hR.trans (mul_le_mul_of_nonneg_right smallA (by positivity)),hF⟩

  rw [word_normalized_contrast] at hLower
  have hn (j : Point) : 0 ≤ siteProbability H c sx sy j := by
    unfold siteProbability
    exact div_nonneg (mul_nonneg (siteCoeff_nonneg _ _) (Real.exp_pos _).le)
      (entropyWordPartition_pos _ _ _).le
  have hEc : ((d.1:ℝ)^2+(d.2:ℝ)^2)/(16*Real.pi*(V₀*L/2)^2) = 2*(C/L^2) := by
    have hE₁ : ((d.1:ℝ)^2+(d.2:ℝ)^2) = 1 := by norm_num [d]
    rw [hE₁]
    dsimp [C]
    ring
  rw [hEc] at hLower
  change C/L^2 ≤ siteProbability H c sx sy 0
  linarith only [hLower,hn d,hn (-d)]

#print axioms manuscript_scalar_half_gap
#print axioms word_contrast_lower_of_local
#print axioms word_stationary_center_polynomial_mass
end
end AIMath.Markov.I1
