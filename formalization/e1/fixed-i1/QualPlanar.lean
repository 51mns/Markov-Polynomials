import CubicCovariance

namespace AIMath.Markov.I1

noncomputable def wordQuadratic (H : List Bool) (c : Point)
    (sx sy : ℝ) (z : ℂ) : ℝ :=
  let m := moment Finset.univ (baseTiltWeight H sx sy)
    (centeredDirectionalScore H c z.re z.im)
  (m 2 0 / m 0 0)/2

theorem wordQuadratic_continuous (H : List Bool) (c : Point) (sx sy : ℝ) :
    Continuous (wordQuadratic H c sx sy) := by
  unfold wordQuadratic moment centeredDirectionalScore
  simp only [zero_mul, Real.exp_zero, mul_one, pow_zero, one_mul]
  fun_prop

theorem wordQuadratic_scale (H : List Bool) (c : Point) (sx sy t : ℝ) (z : ℂ) :
    wordQuadratic H c sx sy ((t:ℂ)*z) = t^2 * wordQuadratic H c sx sy z := by
  unfold wordQuadratic moment
  simp only [zero_mul, Real.exp_zero, mul_one, pow_zero, one_mul]
  have hk (p : FullPath H) :
      centeredDirectionalScore H c (((t:ℂ)*z).re) (((t:ℂ)*z).im) p =
        t * centeredDirectionalScore H c z.re z.im p := by
    unfold centeredDirectionalScore
    simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      add_zero, sub_zero]
    ring
  simp_rw [hk, mul_pow, mul_assoc, ← Finset.mul_sum]
  ring_nf


theorem wordStationary_scale (H : List Bool) (c : Point) (sx sy d e : ℝ)
    (hx : moment Finset.univ (baseTiltWeight H sx sy) (centeredDirectionalScore H c 1 0) 1 0 = 0)
    (hy : moment Finset.univ (baseTiltWeight H sx sy) (centeredDirectionalScore H c 0 1) 1 0 = 0) :
    moment Finset.univ (baseTiltWeight H sx sy) (centeredDirectionalScore H c d e) 1 0 = 0 := by
  simp only [moment, pow_one, zero_mul, Real.exp_zero, mul_one, centeredDirectionalScore,
    one_mul, zero_mul, add_zero, zero_add] at hx hy ⊢
  simp_rw [add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum, hx, hy, mul_zero, add_zero]

theorem wordLocal_planar (M : ℝ) (hM : 0 ≤ M) : ∃ r A : ℝ, 0 < r ∧ 0 ≤ A ∧
    ∀ (H : List Bool) (c : Point) (sx sy : ℝ), |sx| ≤ M → |sy| ≤ M →
    (moment Finset.univ (baseTiltWeight H sx sy) (centeredDirectionalScore H c 1 0) 1 0 = 0) →
    (moment Finset.univ (baseTiltWeight H sx sy) (centeredDirectionalScore H c 0 1) 1 0 = 0) →
    ∀ z : ℂ, ‖z‖ ≤ r →
      ∃ R : ℂ, ‖R‖ ≤ A*((H.length:ℝ)+1)*‖z‖^3 ∧
          phi (wordSites H c) (siteProbability H c sx sy) z.re z.im =
            Complex.exp (-(wordQuadratic H c sx sy z : ℂ) + R) := by
  obtain ⟨r,A,hr,hA,hC⟩ := word_phi_local_cubic_at_stationary M hM
  refine ⟨r,A,hr,hA,?_⟩
  intro H c sx sy hx hy h1 h2 z hz
  by_cases hz0 : z = 0
  · obtain ⟨R,hR,he⟩ := hC H c sx sy 0 0 0 hx hy (by simp) (by simp)
      (by simpa using hr.le) (wordStationary_scale H c sx sy 0 0 h1 h2)
    use R
    subst z
    constructor
    · simpa using hR
    · simpa [wordQuadratic, moment, centeredDirectionalScore] using he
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
  obtain ⟨R,hR,hF⟩ := hC H c sx sy w.re w.im t hx hy hd he
    (by simpa only [abs_of_pos ht] using hz) (wordStationary_scale H c sx sy w.re w.im h1 h2)
  refine ⟨R,by simpa only [abs_of_pos ht] using hR,?_⟩
  rw [← htw, wordQuadratic_scale]
  simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, add_zero, sub_zero] at ⊢
  rw [hF]
  congr 3
  simp only [wordQuadratic]
  ring_nf


theorem wordQuadratic_box_bounds (M : ℝ) (hM : 0 ≤ M) :
    ∃ V : ℝ, 0 ≤ V ∧ ∀ (H : List Bool) (c : Point) (sx sy : ℝ),
      |sx| ≤ M → |sy| ≤ M →
      (moment Finset.univ (baseTiltWeight H sx sy) (centeredDirectionalScore H c 1 0) 1 0 = 0) →
      (moment Finset.univ (baseTiltWeight H sx sy) (centeredDirectionalScore H c 0 1) 1 0 = 0) →
      ∀ z : ℂ,
      let q := (Real.exp (-M))^3/(32*(Real.exp M)^3)
      (2*q^2/(3*Real.pi^2)) * ((H.length/3:ℕ):ℝ) * ‖z‖^2 ≤ wordQuadratic H c sx sy z ∧
      wordQuadratic H c sx sy z ≤ V*((H.length:ℝ)+1)*‖z‖^2 := by
  obtain ⟨r,A,B,hr,hA,hB,hC⟩ := centeredComplexLogLine_uniform_cubic M hM
  refine ⟨B/2,by positivity,?_⟩
  intro H c sx sy hx hy h1 h2 z q
  by_cases hz0 : z = 0
  · subst z
    simp [wordQuadratic,moment,centeredDirectionalScore]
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
  have hl := word_covariance_lower_from_torus H c sx sy (Real.exp (-M)) (Real.exp M)
    w.re w.im (Real.exp_pos _) (by simpa using hM)
    (Real.exp_le_exp.mpr ((abs_le.mp hx).1))
    (Real.exp_le_exp.mpr ((abs_le.mp hy).1))
    (by simpa using hM)
    (Real.exp_le_exp.mpr ((abs_le.mp hx).2))
    (Real.exp_le_exp.mpr ((abs_le.mp hy).2)) hd he h0
  change (2*q^2/(3*Real.pi^2))*((H.length/3:ℕ):ℝ)*(w.re^2+w.im^2)
      ≤ wordQuadratic H c sx sy w at hl
  have hnorm2 : w.re^2+w.im^2 = 1 := by rw [pow_two w.re, pow_two w.im, ← Complex.normSq_apply, ← Complex.sq_norm,hw]; norm_num
  rw [hnorm2,mul_one] at hl
  have hu := (hC H c sx sy w.re w.im hx hy hd he 0 (by simpa using hr.le)).2
  rw [h0] at hu
  simp only [zero_div, zero_pow (by decide : 2 ≠ 0), sub_zero] at hu
  have hUP : wordQuadratic H c sx sy w ≤ B*((H.length:ℝ)+1)/2 := by
    unfold wordQuadratic
    exact div_le_div_of_nonneg_right ((le_abs_self _).trans hu) (by norm_num)
  have hscale : wordQuadratic H c sx sy z = t^2*wordQuadratic H c sx sy w := by
    rw [← htw, wordQuadratic_scale]
  rw [hscale]
  constructor
  · convert mul_le_mul_of_nonneg_left hl (sq_nonneg t) using 1
    dsimp [t]; ring_nf
  · convert mul_le_mul_of_nonneg_left hUP (sq_nonneg t) using 1
    dsimp [t]; ring_nf

#print axioms wordLocal_planar
#print axioms wordQuadratic_box_bounds
#print axioms wordQuadratic_scale
#print axioms wordStationary_scale
#print axioms wordQuadratic_continuous
end AIMath.Markov.I1
