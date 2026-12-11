import EntropyJointDifferentiability
import Mathlib.Analysis.Analytic.ChangeOrigin
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Normed.Group.Tannery

namespace AIMath.Markov
open Set Filter Metric
open scoped Topology NNReal ENNReal

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]

private theorem analytic_nested_balls {X : Type*} [PseudoMetricSpace X] (x : X) {ρ r : ℝ} (z : X) (hz : z ∈ ball x ρ) :
    ball z (2*r) ⊆ ball x (ρ+2*r) := by
  intro y hy
  exact (dist_triangle y z x).trans_lt (by
    calc
      dist y z+dist z x < 2*r+ρ := add_lt_add hy hz
      _ = ρ+2*r := add_comm _ _)

private theorem iteratedFDeriv_bound_on_smaller_ball
    (f : E → F) (x : E) (k : ℕ) (ρ r B : ℝ) (hr : 0 < r) (hB : 0 ≤ B)
    (hf : AnalyticOnNhd ℂ f (ball x (ρ+2*r*k)))
    (hbound : ∀ y ∈ ball x (ρ+2*r*k), ‖f y‖ ≤ B) :
    ∀ z ∈ ball x ρ, ‖iteratedFDeriv ℂ k f z‖ ≤ B*r⁻¹^k := by
  induction k generalizing ρ with
  | zero =>
    intro z hz
    simpa using hbound z (by simpa using hz)
  | succ k ih =>
    have he : ρ+2*r*((k+1:ℕ):ℝ) = (ρ+2*r)+2*r*k := by push_cast; ring
    rw [he] at hf hbound
    have hprev := ih (ρ+2*r) hf hbound
    intro z hz
    have hsub := analytic_nested_balls x (r := r) z hz
    have hD := (hf.iteratedFDeriv k).differentiableOn.mono
      (hsub.trans (ball_subset_ball (le_add_of_nonneg_right (by positivity))))
    have hnorm := complex_opNorm_fderiv_le (iteratedFDeriv ℂ k f) z r (B*r⁻¹^k) hr
      (by positivity) hD
      (fun y hy => hprev y (hsub ((closedBall_subset_ball (by linarith)) hy)))
    rw [norm_fderiv_iteratedFDeriv] at hnorm
    exact hnorm.trans_eq (by rw [div_eq_mul_inv,pow_succ,mul_assoc])

private theorem iteratedFDeriv_uniform_on_smaller_ball
    (f : ℕ → E → F) (g : E → F) (x : E) (k : ℕ) (ρ r : ℝ) (hr : 0 < r)
    (hf : ∀ n, AnalyticOnNhd ℂ (f n) (ball x (ρ+2*r*k)))
    (hu : TendstoUniformlyOn f g atTop (ball x (ρ+2*r*k))) :
    TendstoUniformlyOn (fun n => iteratedFDeriv ℂ k (f n))
      (iteratedFDeriv ℂ k g) atTop (ball x ρ) := by
  induction k generalizing ρ with
  | zero =>
    simp only [Nat.cast_zero,mul_zero,add_zero] at hu
    exact (continuousMultilinearCurryFin0 ℂ E F).symm.isometry.uniformContinuous.comp_tendstoUniformlyOn hu
  | succ k ih =>
    have he : ρ+2*r*((k+1:ℕ):ℝ) = (ρ+2*r)+2*r*k := by push_cast; ring
    rw [he] at hf hu
    have h := ih (ρ+2*r) hf hu
    obtain ⟨_,hD⟩ := uniform_fderiv_of_complex_uniform (fun n => iteratedFDeriv ℂ k (f n))
      (iteratedFDeriv ℂ k g) (ball x (ρ+2*r)) (ball x ρ) r hr isOpen_ball
      (analytic_nested_balls x) (fun n => ((hf n).iteratedFDeriv k).differentiableOn.mono
        (ball_subset_ball (le_add_of_nonneg_right (by positivity)))) h
    simpa only [iteratedFDeriv_succ_eq_comp_left] using
      (continuousMultilinearCurryLeftEquiv ℂ (fun _ : Fin (k+1) => E) F).symm.isometry.uniformContinuous.comp_tendstoUniformlyOn hD

noncomputable def frechetTaylor (f : E → F) (x : E) :
    FormalMultilinearSeries ℂ E F :=
  fun k => ((k.factorial : ℂ)⁻¹) • iteratedFDeriv ℂ k f x

private theorem frechetTaylor_coeff_bound (f : E → F) (x : E) (R B : ℝ)
    (hR : 0 < R) (hB : 0 ≤ B)
    (hf : AnalyticOnNhd ℂ f (ball x R)) (hbound : ∀ y ∈ ball x R, ‖f y‖ ≤ B) :
    ∀ k : ℕ, ‖frechetTaylor f x k‖*(R/(4*Real.exp 1))^k ≤ B*Real.exp 1 := by
  intro k
  let δ := R/(4*((k:ℝ)+1))
  let ρ := R/(4*Real.exp 1)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hρ : 0 < ρ := by dsimp [ρ]; positivity
  have hk : 0 ≤ (k:ℝ) := by positivity
  have hsub : ball x (R/2+2*δ*k) ⊆ ball x R := by
    apply ball_subset_ball
    dsimp [δ]
    have hD : 0 < 4*((k:ℝ)+1) := by positivity
    have he : (R/(4*((k:ℝ)+1)))*(k:ℝ) ≤ R/4 := by
      rw [div_mul_eq_mul_div]
      apply (div_le_iff₀ hD).mpr
      nlinarith [hR]
    linarith
  have hIter := iteratedFDeriv_bound_on_smaller_ball f x k (R/2) δ B hδ hB
    (hf.mono hsub) (fun y hy => hbound y (hsub hy)) x (mem_ball_self (by positivity))
  have hfac : 0 < (k.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos k
  have hDelta : δ⁻¹*ρ = ((k:ℝ)+1)*(Real.exp 1)⁻¹ := by
    dsimp [δ,ρ]
    field_simp
  have hExp : Real.exp ((k:ℝ)+1)*((Real.exp 1)⁻¹)^k = Real.exp 1 := by
    rw [Real.exp_add,show (k:ℝ)=(k:ℝ)*1 by ring,Real.exp_nat_mul]
    rw [mul_right_comm,← mul_pow,mul_inv_cancel₀ (Real.exp_ne_zero 1),one_pow,one_mul]
  have hInv : 0 ≤ ((Real.exp 1)⁻¹)^k := by positivity
  change ‖frechetTaylor f x k‖*ρ^k ≤ _
  rw [frechetTaylor,norm_smul,norm_inv,Complex.norm_natCast]
  calc
    (k.factorial:ℝ)⁻¹ * ‖iteratedFDeriv ℂ k f x‖ * ρ^k
      ≤ (k.factorial:ℝ)⁻¹ * (B*δ⁻¹^k) * ρ^k :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hIter (by positivity)) (by positivity)
    _ = B * (((k:ℝ)+1)^k/(k.factorial:ℝ)*((Real.exp 1)⁻¹)^k) := by
      rw [show (k.factorial:ℝ)⁻¹*(B*δ⁻¹^k)*ρ^k =
        B*((δ⁻¹*ρ)^k/(k.factorial:ℝ)) by rw [mul_pow]; ring]
      rw [hDelta,mul_pow]
      ring
    _ ≤ B * (Real.exp ((k:ℝ)+1)*((Real.exp 1)⁻¹)^k) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
          (Real.pow_div_factorial_le_exp ((k:ℝ)+1) (by positivity) k) hInv) hB
    _ = B * Real.exp 1 := by rw [hExp]

/-- Analytic continuation of the joint Taylor series on the common ball
given by an operator Cauchy bound. Identity is checked on a neighborhood
before extending on the connected ball. -/
private theorem frechetTaylor_eq_on_ball (f : E → F) (x : E) (R : ℝ) (ρ : ℝ≥0)
    (hρ : 0 < ρ) (hρR : (ρ:ℝ) ≤ R) (hf : AnalyticOnNhd ℂ f (ball x R))
    (hrad : (ρ:ℝ≥0∞) ≤ (frechetTaylor f x).radius) :
    EqOn f (fun y => (frechetTaylor f x).sum (y-x)) (ball x ρ) := by
  let p := frechetTaylor f x
  have hρr : 0 < (ρ:ℝ) := hρ
  have hRp : 0 < R := hρr.trans_le hρR
  have hp : 0 < p.radius := lt_of_lt_of_le (by exact_mod_cast hρ) hrad
  have hA : AnalyticOnNhd ℂ (fun y => p.sum (y-x)) (ball x ρ) := by
    intro y hy
    have hh : y-x ∈ EMetric.ball (0:E) p.radius := by
      apply EMetric.mem_ball.mpr
      apply lt_of_lt_of_le _ hrad
      rw [edist_dist]
      exact (ENNReal.ofReal_lt_coe_iff dist_nonneg).mpr (by
        simpa [Metric.mem_ball,dist_eq_norm] using hy)
    have hSub : AnalyticAt ℂ (fun t : E => t-x) y := analyticAt_id.sub analyticAt_const
    exact (AnalyticAt.comp (x := y) (f := fun t : E => t-x)
      ((p.hasFPowerSeriesOnBall hp).analyticAt_of_mem hh) hSub)
  have hLocal : f =ᶠ[𝓝 x] (fun y => p.sum (y-x)) := by
    obtain ⟨a,ha⟩ := hf x (mem_ball_self hRp)
    obtain ⟨s,hs⟩ := ha
    filter_upwards [EMetric.ball_mem_nhds x hs.r_pos] with y hy
    have h : y-x ∈ EMetric.ball (0:E) s := by
      simpa [EMetric.mem_ball,edist_eq_enorm_sub] using hy
    have he := hs.hasSum_iteratedFDeriv h
    rw [add_sub_cancel] at he
    exact he.tsum_eq.symm
  exact (hf.mono (ball_subset_ball hρR)).eqOn_of_preconnected_of_eventuallyEq
    hA ((convex_ball x _).isPreconnected) (mem_ball_self hρr) hLocal

/-- Locally uniform limit of jointly analytic maps is jointly analytic
on the inner neighborhood. Cauchy's operator estimate controls every
multilinear coefficient; analytic continuation and dominated summation
identify the limit power series. -/
theorem analyticAt_of_uniform_complex_analytic
    (f : ℕ → E → F) (g : E → F) (x : E) (R B : ℝ)
    (hR : 0 < R) (hB : 0 ≤ B)
    (hf : ∀ n, AnalyticOnNhd ℂ (f n) (ball x R))
    (hBound : ∀ᶠ n in atTop, ∀ y ∈ ball x R, ‖f n y‖ ≤ B)
    (hu : TendstoUniformlyOn f g atTop (ball x R)) :
    AnalyticAt ℂ g x := by
  let ρ : ℝ≥0 := ⟨R/(4*Real.exp 1),by positivity⟩
  have hρ : 0 < (ρ:ℝ) := by dsimp [ρ]; positivity
  have hρR : (ρ:ℝ) ≤ R := by
    dsimp [ρ]
    have hE : 1 ≤ Real.exp 1 := Real.one_le_exp_iff.mpr (by norm_num)
    exact (div_le_iff₀ (by positivity)).mpr (by nlinarith [mul_le_mul_of_nonneg_right hE hR.le])
  let p := fun n => frechetTaylor (f n) x
  let q := frechetTaylor g x
  have ht (k : ℕ) : Tendsto (fun n => p n k) atTop (𝓝 (q k)) := by
    let δ := R/(4*((k:ℝ)+1))
    have hδ : 0 < δ := by dsimp [δ]; positivity
    have hsub : ball x (R/2+2*δ*k) ⊆ ball x R := by
      apply ball_subset_ball
      dsimp [δ]
      have hD : 0 < 4*((k:ℝ)+1) := by positivity
      have he : (R/(4*((k:ℝ)+1)))*(k:ℝ) ≤ R/4 := by
        rw [div_mul_eq_mul_div]
        apply (div_le_iff₀ hD).mpr
        nlinarith [hR]
      linarith
    have h := (iteratedFDeriv_uniform_on_smaller_ball f g x k (R/2) δ hδ
      (fun n => (hf n).mono hsub) (hu.mono hsub)).tendsto_at
        (mem_ball_self (by positivity : (0:ℝ)<R/2))
    exact h.const_smul ((k.factorial:ℂ)⁻¹)
  have hbp : ∀ᶠ n in atTop, ∀ k, ‖p n k‖*(ρ:ℝ)^k ≤ B*Real.exp 1 :=
    hBound.mono fun n hn => frechetTaylor_coeff_bound (f n) x R B hR hB (hf n) hn
  have hpRad : ∀ᶠ n in atTop, (ρ:ℝ≥0∞) ≤ (p n).radius :=
    hbp.mono fun n hn => (p n).le_radius_of_bound (B*Real.exp 1) hn
  have hqBound (k : ℕ) : ‖q k‖*(ρ:ℝ)^k ≤ B*Real.exp 1 :=
    le_of_tendsto ((ht k).norm.mul_const ((ρ:ℝ)^k)) (hbp.mono fun n hn => hn k)
  have hqRad : (ρ:ℝ≥0∞) ≤ q.radius := q.le_radius_of_bound (B*Real.exp 1) hqBound
  refine ⟨q,⟨ρ,hqRad,by exact_mod_cast hρ,?_⟩⟩
  intro y hy
  have hyρ : ‖y‖ < (ρ:ℝ) := by
    have hy' := EMetric.mem_ball.mp hy
    rw [edist_dist,ENNReal.ofReal_lt_coe_iff dist_nonneg] at hy'
    simpa using hy'
  have hBall : x+y ∈ ball x ρ := by rw [mem_ball,dist_eq_norm]; simpa [add_comm] using hyρ
  have hSum : HasSum (fun k : ℕ => q k fun _ : Fin k => y) (q.sum y) :=
    q.hasSum (lt_of_lt_of_le hy hqRad)
  have hF : Tendsto (fun n => f n (x+y)) atTop (𝓝 (g (x+y))) :=
    hu.tendsto_at ((ball_subset_ball hρR) hBall)
  have hEq : ∀ᶠ n in atTop, f n (x+y) = (p n).sum y := by
    filter_upwards [hpRad] with n hn
    have he := frechetTaylor_eq_on_ball (f n) x R ρ hρ hρR (hf n) hn hBall
    change f n (x+y) = (p n).sum (x+y-x) at he
    rw [add_comm x y,add_sub_cancel_right] at he
    simpa only [add_comm x y] using he
  have hLimit : Tendsto (fun n => (p n).sum y) atTop (𝓝 (q.sum y)) := by
    let c := ‖y‖/(ρ:ℝ)
    have hc : ‖c‖ < 1 := by
      rw [Real.norm_eq_abs,abs_of_nonneg (by dsimp [c]; positivity)]
      exact (div_lt_one hρ).mpr hyρ
    have hsum : Summable (fun k : ℕ => (B*Real.exp 1)*c^k) :=
      (summable_geometric_of_norm_lt_one hc).mul_left _
    apply tendsto_tsum_of_dominated_convergence hsum
    · intro k
      exact (continuous_eval_const (fun _ : Fin k => y)).continuousAt.tendsto.comp (ht k)
    · filter_upwards [hbp] with n hn k
      apply ((p n k).le_opNorm (fun _ : Fin k => y)).trans
      rw [Finset.prod_const,Finset.card_univ,Fintype.card_fin]
      calc
        ‖p n k‖*‖y‖^k = (‖p n k‖*(ρ:ℝ)^k)*c^k := by
          dsimp [c]
          rw [mul_assoc, ← mul_pow, mul_comm (ρ:ℝ), div_mul_cancel₀ _ hρ.ne']
        _ ≤ (B*Real.exp 1)*c^k := mul_le_mul_of_nonneg_right (hn k) (by dsimp [c]; positivity)
  have he : g (x+y) = q.sum y :=
    tendsto_nhds_unique (hLimit.congr' (hEq.mono fun n hn => hn.symm)) hF |>.symm
  rwa [← he] at hSum

#print axioms analyticAt_of_uniform_complex_analytic
#print axioms frechetTaylor_coeff_bound
#print axioms frechetTaylor_eq_on_ball
#print axioms iteratedFDeriv_bound_on_smaller_ball
#print axioms iteratedFDeriv_uniform_on_smaller_ball
end AIMath.Markov
