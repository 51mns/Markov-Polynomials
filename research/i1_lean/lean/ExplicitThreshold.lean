import ExplicitStationary
import QualThreshold

namespace AIMath.Markov.I1

theorem manuscript_beta_transfer (T : ℝ) (hT : 0 < T) :
    let q := (T⁻¹)^3/(32*T^3)
    (102400*T^12)⁻¹ = q^2/100 := by
  dsimp
  field_simp
  ring

theorem manuscript_radius_constants (T : ℝ) (hT : 2 ≤ T) :
    let A := (2:ℝ)^47*Real.log T*T^24
    let V := (2:ℝ)^33*Real.log T*T^16
    let β := (102400*T^12)⁻¹
    let s := 1/(2^14*T^8)
    32*Real.log T*s⁻¹^3 = A ∧ 32*Real.log T*s⁻¹^2 = V ∧ β/A ≤ s/2 := by
  intro A V β s
  have hp : 0 < T := by linarith
  have hs : 0 < s := by dsimp [s]; positivity
  have hLog : 1/2 ≤ Real.log T := by
    have h := Real.one_sub_inv_le_log_of_pos (by norm_num : 0 < (2:ℝ))
    norm_num at h
    exact h.trans (Real.log_le_log (by norm_num) hT)
  have hA : 0 < A := by
    have : 0 < Real.log T := by linarith
    dsimp [A]; positivity
  have hEqA : 32*Real.log T*s⁻¹^3 = A := by
    dsimp [s,A]
    rw [inv_eq_one_div, one_div_div, div_one]
    ring
  have hEqV : 32*Real.log T*s⁻¹^2 = V := by
    dsimp [s,V]
    rw [inv_eq_one_div, one_div_div, div_one]
    ring
  have hs1 : s ≤ 1 := by
    dsimp [s]
    apply (div_le_one (by positivity)).2
    have h8 : 1 ≤ T^8 := one_le_pow₀ (by linarith)
    norm_num
    linarith
  have hb1 : β ≤ 1 := by
    dsimp [β]
    apply inv_le_one_of_one_le₀
    have h12 : 1 ≤ T^12 := one_le_pow₀ (by linarith)
    linarith
  refine ⟨hEqA,hEqV,(div_le_iff₀ hA).2 (hb1.trans ?_)⟩
  rw [← hEqA]
  have hi : 1 ≤ s⁻¹ := (one_le_inv₀ hs).2 hs1
  have h8 : 1 ≤ s⁻¹^2 := one_le_pow₀ hi
  have he : s/2*(32*Real.log T*s⁻¹^3) = 16*Real.log T*s⁻¹^2 := by field_simp; ring
  rw [he]
  nlinarith only [mul_nonneg (sub_nonneg.mpr hLog) (sub_nonneg.mpr h8),hLog,h8]

theorem manuscript_exact_decay_floor (L : ℕ) (hL : 30 ≤ L) (q : ℝ) :
    2*((q^2/100)*(L:ℝ)) ≤ (2*q^2/(3*Real.pi^2))*((L/3:ℕ):ℝ) := by
  have hp : 0 < Real.pi^2 := by positivity
  have hp10 : Real.pi^2 ≤ 10 := by nlinarith [Real.pi_lt_d2,Real.pi_pos]
  have hf : (3:ℝ)*(L:ℝ) ≤ 10*((L/3:ℕ):ℝ) := by
    have hn : 3*L ≤ 10*(L/3) := by omega
    exact_mod_cast hn
  have he : (3*Real.pi^2)⁻¹ ≥ (30:ℝ)⁻¹ :=
    inv_anti₀ (by positivity) (by linarith)
  calc
    _ ≤ (2*q^2/30) * ((L/3:ℕ):ℝ) := by
      nlinarith only [mul_le_mul_of_nonneg_left hf (sq_nonneg q)]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      simpa [div_eq_mul_inv] using mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ 2*q^2)


theorem explicitWordContrast (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (H : List Bool) (c d : Point) (sx sy : ℝ) (hLong : Real.exp (800/δ) ≤ (H.length:ℝ))
    (hx : |sx| ≤ 2/δ) (hy : |sy| ≤ 2/δ)
    (hX : moment Finset.univ (baseTiltWeight H sx sy) (centeredDirectionalScore H c 1 0) 1 0 = 0)
    (hY : moment Finset.univ (baseTiltWeight H sx sy) (centeredDirectionalScore H c 0 1) 1 0 = 0)
    (hE : 0 < ((d.1:ℝ)^2+(d.2:ℝ)^2)) (hE₂ : ((d.1:ℝ)^2+(d.2:ℝ)^2) ≤ 2) :
    0 < (boxIntegral (fun s t => (2 * (1 - (Real.cos
        ((d.1:ℝ)*s+(d.2:ℝ)*t):ℂ))) *
          phi (wordSites H c) (siteProbability H c sx sy) s t)).re / (2*Real.pi)^2 := by
  let L : ℝ := H.length
  let E : ℝ := (d.1:ℝ)^2+(d.2:ℝ)^2
  let T := Real.exp (2/δ)
  let A := (2:ℝ)^47*Real.log T*T^24
  let V := (2:ℝ)^33*Real.log T*T^16
  let β := (102400*T^12)⁻¹
  let s := 1/(2^14*T^8)
  let q := (T⁻¹)^3/(32*T^3)
  have hT0 : 0 < T := Real.exp_pos _
  have hT : 2 ≤ T := by
    have h := Real.add_one_le_exp (2/δ)
    have hh : 2 ≤ 2/δ := (le_div_iff₀ hδ).2 (by linarith)
    dsimp [T]; linarith
  have hLog : 0 < Real.log T := Real.log_pos (by linarith)
  have hA : 0 < A := by dsimp [A]; positivity
  have hV : 0 < V := by dsimp [V]; positivity
  have hβ : 0 < β := by dsimp [β]; positivity
  have hf : 30 ≤ L := by
    have h := Real.add_one_le_exp (800/δ)
    have hh : 800 ≤ 800/δ := (le_div_iff₀ hδ).2 (by linarith)
    linarith
  have hfN : 30 ≤ H.length := by dsimp [L] at hf; exact_mod_cast hf
  have hL1 : 1 ≤ L := by linarith
  have hL0 : 0 < L := by linarith
  have hL3 : 3 ≤ H.length := by omega
  have hη : 0 < T⁻¹ := by positivity
  have htOne : 1 ≤ T := by linarith
  have hηOne : T⁻¹ ≤ 1 := inv_le_one_of_one_le₀ htOne
  have hLogT : Real.log T = 2/δ := Real.log_exp _
  have hxn : |sx| ≤ Real.log T := by simpa [hLogT] using hx
  have hyn : |sy| ≤ Real.log T := by simpa [hLogT] using hy
  have heT : Real.exp (-Real.log T) = T⁻¹ := by rw [Real.exp_neg,Real.exp_log hT0]
  have hxp : T⁻¹ ≤ Real.exp sx := heT ▸ Real.exp_le_exp.mpr (abs_le.mp hxn).1
  have hyp : T⁻¹ ≤ Real.exp sy := heT ▸ Real.exp_le_exp.mpr (abs_le.mp hyn).1
  have hxT : Real.exp sx ≤ T := Real.exp_log hT0 ▸ Real.exp_le_exp.mpr (abs_le.mp hxn).2
  have hyT : Real.exp sy ≤ T := Real.exp_log hT0 ▸ Real.exp_le_exp.mpr (abs_le.mp hyn).2
  obtain ⟨hAG,hVG,hRadius⟩ := manuscript_radius_constants T hT
  change 32*Real.log T*s⁻¹^3 = A at hAG
  change 32*Real.log T*s⁻¹^2 = V at hVG
  change β/A ≤ s/2 at hRadius
  have hsSmall : s ≤ 1 := by
    dsimp [s]
    apply (div_le_one (by positivity)).2
    have hT8 : 1 ≤ T^8 := one_le_pow₀ htOne
    norm_num
    linarith
  have hRadπ : β/A ≤ Real.pi := hRadius.trans (by linarith [Real.pi_gt_three])
  have hBdA : 16*Real.log T*s⁻¹^3*(L+1) ≤ A*L := by
    rw [← hAG]
    nlinarith only [mul_nonneg (show 0 ≤ 16*Real.log T*s⁻¹^3 by positivity) (sub_nonneg.mpr hL1)]
  have hBdV : 16*Real.log T*s⁻¹^2*(L+1)/2 ≤ V*L/2 := by
    rw [← hVG]
    nlinarith only [mul_nonneg (show 0 ≤ 16*Real.log T*s⁻¹^2 by positivity) (sub_nonneg.mpr hL1)]
  have hβEq : β = q^2/100 := manuscript_beta_transfer T hT0
  have hp : 0 < Real.pi^2 := by positivity
  have hp10 : Real.pi^2 ≤ 10 := by nlinarith [Real.pi_lt_d2,Real.pi_pos]
  have hdec : β*L ≤ q^2/(9*Real.pi^2)*L := by
    rw [hβEq]
    apply mul_le_mul_of_nonneg_right _ hL0.le
    apply (div_le_div_iff₀ (by norm_num) (by positivity)).2
    nlinarith only [mul_nonneg (sq_nonneg q) (sub_nonneg.mpr hp10),sq_nonneg q]
  have hlow := manuscript_exact_decay_floor H.length hfN q
  rw [← hβEq] at hlow
  obtain ⟨V',hV',hNorm⟩ := wordQuadratic_box_bounds (Real.log T) hLog.le
  have hGap := manuscript_scalar_gap_from_length δ L E hδ hδ1 hLong hE hE₂
  apply word_positive_contrast_of_local H c d sx sy T⁻¹ T hη hηOne hxp hyp htOne hxT hyT hL3
    (wordQuadratic H c sx sy) (wordQuadratic_continuous _ _ _ _)
    (β*L) (A*L) (V*L/2) (β/A) (by positivity) (by positivity) (by positivity)
    (by positivity) hRadπ hdec ?_ ?_ ?_ ?_ hGap
  · field_simp; norm_num
  · intro z
    have h := (hNorm H c sx sy hxn hyn hX hY z).1
    rw [heT,Real.exp_log hT0] at h
    exact (mul_le_mul_of_nonneg_right hlow (sq_nonneg _)).trans h
  · intro z
    exact (explicitPlanarStationary T sx sy hT hxn hyn s rfl H c hX hY z).1.trans
      (mul_le_mul_of_nonneg_right hBdV (sq_nonneg _))
  · intro z hz hzr
    obtain ⟨R,hR,hφ⟩ := (explicitPlanarStationary T sx sy hT hxn hyn s rfl H c hX hY z).2
      (hzr.trans hRadius)
    exact ⟨R,hR.trans (mul_le_mul_of_nonneg_right hBdA (by positivity)),hφ⟩

#print axioms explicitWordContrast
#print axioms manuscript_beta_transfer
#print axioms manuscript_radius_constants
#print axioms manuscript_exact_decay_floor
end AIMath.Markov.I1
