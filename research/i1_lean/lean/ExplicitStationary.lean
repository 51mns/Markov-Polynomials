import ExplicitCauchy
import QualPlanar

namespace AIMath.Markov.I1
open Complex

theorem explicitPhi_on_imaginary_line (T sx sy : ℝ) (hT : 2 ≤ T)
    (hx : |sx| ≤ Real.log T) (hy : |sy| ≤ Real.log T)
    (s : ℝ) (hs : s = 1/(2^14*T^8)) (H : List Bool) (c : Point)
    (d e t : ℝ) (hd : |d| ≤ 1) (he : |e| ≤ 1) (ht : |t| ≤ s) :
    phi (wordSites H c) (siteProbability H c sx sy) (t*d) (t*e) =
      Complex.exp (centeredComplexLogLine H c sx sy d e ((t:ℂ)*Complex.I)) := by
  have hT0 : 0 < T := by linarith
  have hs₀ : 0 < s := by rw [hs]; positivity
  have hb : dist ((sx:ℂ),(sy:ℂ)) ((sx:ℂ),(sy:ℂ)) ≤ s := by simpa using hs₀.le
  have hp (x d : ℝ) (hd : |d| ≤ 1) :
      dist ((x:ℂ)+(t*d:ℝ)*Complex.I) (x:ℂ) ≤ s := by
    rw [dist_eq_norm, add_sub_cancel_left]
    simp only [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
    exact (mul_le_of_le_one_right (abs_nonneg _) hd).trans ht
  have hpShift : dist (shiftedTilt sx sy (t*d) (t*e)) ((sx:ℂ),(sy:ℂ)) ≤ s :=
    max_le (hp _ _ hd) (hp _ _ he)
  have hBase := (explicitSafeLogDisc T sx sy hT hx hy s hs H _ hb).1
  have hShift := (explicitSafeLogDisc T sx sy hT hx hy s hs H _ hpShift).1
  rw [word_phi_eq_exp_centered_complexLog _ _ _ _ _ _ hBase hShift]
  have heq : shiftedTilt sx sy (t*d) (t*e) =
      logLineParam sx sy d e ((t:ℂ)*Complex.I) := by
    unfold shiftedTilt logLineParam
    push_cast
    ext <;> simp [mul_right_comm]
  rw [heq]
  unfold centeredComplexLogLine
  congr 2
  push_cast
  ring

theorem explicitDirectionalStationary (T sx sy : ℝ) (hT : 2 ≤ T)
    (hx : |sx| ≤ Real.log T) (hy : |sy| ≤ Real.log T)
    (s : ℝ) (hs : s = 1/(2^14*T^8)) (H : List Bool) (c : Point)
    (d e t : ℝ) (hd : |d| ≤ 1) (he : |e| ≤ 1) (ht : |t| ≤ s/2) :
    let m := moment Finset.univ (baseTiltWeight H sx sy) (centeredDirectionalScore H c d e)
    m 1 0 = 0 →
      (m 2 0 / m 0 0 ≤ 2*(8*Real.log T)*s⁻¹^2*((H.length:ℝ)+1)) ∧
      ∃ R : ℂ, ‖R‖ ≤ 2*(8*Real.log T)*s⁻¹^3*((H.length:ℝ)+1)*|t|^3 ∧
        phi (wordSites H c) (siteProbability H c sx sy) (t*d) (t*e) =
          Complex.exp (-(((m 2 0 / m 0 0)*t^2/2 : ℝ):ℂ) + R) := by
  intro m hzero
  let u : ℂ := (t:ℂ)*Complex.I
  have hu : ‖u‖ = |t| := by simp [u, Complex.norm_real, Real.norm_eq_abs]
  have hT0 : 0 < T := by linarith
  have hs₀ : 0 < s := by rw [hs]; positivity
  obtain ⟨hC,hCov⟩ := explicitCenteredCubic T sx sy hT hx hy s hs H c d e hd he u (hu.trans_le ht)
  change |m 2 0 / m 0 0 - (m 1 0 / m 0 0)^2| ≤ _ at hCov
  rw [hzero] at hCov
  have hc := (le_abs_self (m 2 0 / m 0 0)).trans (by simpa only [zero_div,zero_pow (by decide : 2 ≠ 0),sub_zero] using hCov)
  refine ⟨hc,?_⟩
  change ‖centeredComplexLogLine H c sx sy d e u -
    (((m 1 0 / m 0 0 : ℝ):ℂ)*u +
    ((m 2 0 / m 0 0 - (m 1 0 / m 0 0)^2 : ℝ):ℂ)*u^2/2)‖ ≤ _ at hC
  let Q : ℝ := m 2 0 / m 0 0 * t^2 / 2
  have hp : u^2 = -((t^2:ℝ):ℂ) := by
    change ((t:ℂ)*Complex.I)^2 = _
    rw [mul_pow, Complex.I_sq]
    push_cast
    ring
  have hnorm : ‖centeredComplexLogLine H c sx sy d e u + (Q:ℂ)‖ ≤
      2*(8*Real.log T)*s⁻¹^3*((H.length:ℝ)+1)*|t|^3 := by
    rw [hzero, hp, hu] at hC
    simpa only [zero_div, Complex.ofReal_zero, zero_mul, zero_add, zero_pow (by decide : 2 ≠ 0),
      sub_zero, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_pow,
      Complex.ofReal_ofNat, mul_neg, neg_div, sub_neg_eq_add, Q] using hC
  use centeredComplexLogLine H c sx sy d e u + (Q:ℂ), hnorm
  rw [explicitPhi_on_imaginary_line T sx sy hT hx hy s hs H c d e t hd he (ht.trans (by linarith))]
  congr 1
  change centeredComplexLogLine H c sx sy d e u = -(Q:ℂ) + (_ + (Q:ℂ))
  ring


theorem explicitPlanarStationary (T sx sy : ℝ) (hT : 2 ≤ T)
    (hx : |sx| ≤ Real.log T) (hy : |sy| ≤ Real.log T)
    (s : ℝ) (hs : s = 1/(2^14*T^8)) (H : List Bool) (c : Point)
    (h1 : moment Finset.univ (baseTiltWeight H sx sy) (centeredDirectionalScore H c 1 0) 1 0 = 0)
    (h2 : moment Finset.univ (baseTiltWeight H sx sy) (centeredDirectionalScore H c 0 1) 1 0 = 0)
    (z : ℂ) :
    wordQuadratic H c sx sy z ≤ (16*Real.log T*s⁻¹^2*((H.length:ℝ)+1)/2)*‖z‖^2 ∧
    (‖z‖ ≤ s/2 → ∃ R : ℂ, ‖R‖ ≤ 16*Real.log T*s⁻¹^3*((H.length:ℝ)+1)*‖z‖^3 ∧
      phi (wordSites H c) (siteProbability H c sx sy) z.re z.im =
        Complex.exp (-(wordQuadratic H c sx sy z : ℂ)+R)) := by
  have hT0 : 0 < T := by linarith
  have hs₀ : 0 < s := by rw [hs]; positivity
  by_cases hz0 : z = 0
  · subst z
    have hq : wordQuadratic H c sx sy 0 = 0 := by simp [wordQuadratic,moment,centeredDirectionalScore]
    rw [hq]
    refine ⟨by simp,?_⟩
    intro _
    obtain ⟨R,hR,hEq⟩ := (explicitDirectionalStationary T sx sy hT hx hy s hs H c 0 0 0
      (by simp) (by simp) (by simpa using div_nonneg hs₀.le (by norm_num : 0 ≤ (2:ℝ))) (wordStationary_scale H c sx sy 0 0 h1 h2)).2
    exact ⟨R,by simpa using hR,by simpa using hEq⟩
  let t := ‖z‖
  let w : ℂ := ((t:ℂ)⁻¹)*z
  have ht : 0 < t := norm_pos_iff.mpr hz0
  have htw : (t:ℂ)*w = z := by
    have ht' : (t:ℂ) ≠ 0 := by exact_mod_cast ht.ne'
    simp [w, ht']
  have hw : ‖w‖ = 1 := by
    simpa only [w, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht]
      using inv_mul_cancel₀ ht.ne'
  have hd : |w.re| ≤ 1 := (Complex.abs_re_le_norm _).trans hw.le
  have he : |w.im| ≤ 1 := (Complex.abs_im_le_norm _).trans hw.le
  have h0 := wordStationary_scale H c sx sy w.re w.im h1 h2
  have hu := (explicitDirectionalStationary T sx sy hT hx hy s hs H c w.re w.im 0 hd he
    (by simpa using div_nonneg hs₀.le (by norm_num : 0 ≤ (2:ℝ))) h0).1
  have hUP : wordQuadratic H c sx sy w ≤ (16*Real.log T*s⁻¹^2*((H.length:ℝ)+1)/2) := by
    unfold wordQuadratic
    convert div_le_div_of_nonneg_right hu (by norm_num : 0 ≤ (2:ℝ)) using 1
    ring
  have hscale : wordQuadratic H c sx sy z = t^2*wordQuadratic H c sx sy w := by
    rw [← htw, wordQuadratic_scale]
  constructor
  · rw [hscale]
    convert mul_le_mul_of_nonneg_left hUP (sq_nonneg t) using 1
    dsimp [t]; ring
  · intro hz
    obtain ⟨R,hR,hF⟩ := (explicitDirectionalStationary T sx sy hT hx hy s hs H c w.re w.im t hd he
      (by simpa only [abs_of_pos ht] using hz) h0).2
    refine ⟨R,?_ ,?_⟩
    · rw [abs_of_pos ht] at hR
      convert hR using 2 <;> dsimp [t] <;> ring
    · rw [hscale,← htw]
      simp only [Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,add_zero]
      rw [hF]
      congr 3
      simp only [wordQuadratic]
      dsimp [t]; ring_nf

#print axioms explicitPlanarStationary
#print axioms explicitPhi_on_imaginary_line
#print axioms explicitDirectionalStationary
end AIMath.Markov.I1
