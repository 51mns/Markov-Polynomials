import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic

namespace AIMath.Markov.I1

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

/-- The quantitative moment inequality of the manuscript, after replacing
the torus cap by r₀=β/A₀ and writing A=A₀L and B=VL/2. The root form of the
length threshold avoids any implicit rounding or asymptotic bound. -/
theorem manuscript_scalar_gap (β A₀ V L E : ℝ)
    (hb : 0 < β) (hA : 0 < A₀) (hV : 0 < V) (hL : 1 ≤ L)
    (hE : 0 < E) (hE2 : E ≤ 2) (hAmbient : Real.sqrt β ≤ A₀)
    (hLength : 16*Real.pi*A₀*V^2 ≤ β^3*Real.sqrt β*Real.sqrt L) :
    (2*E/(β/A₀))*(β*L)^(-(5:ℝ)/2) + (E^2/12)*(β*L)^(-(6:ℝ)/2) +
      (E*(A₀*L))*(β*L)^(-(7:ℝ)/2) < E/(8*Real.pi*(V*L/2)^2) := by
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
  apply hs.trans_lt
  have hMain : (8*Real.pi*(V*L/2)^2) = 2*Real.pi*V^2*L^2 := by ring
  rw [hMain, div_lt_div_iff₀ hD (by positivity)]
  unfold D
  have hscaled := mul_le_mul_of_nonneg_left hLength
    (show 0 ≤ E*L^2 by positivity)
  have hStrict : 0 < 8*Real.pi*A₀*V^2*E*L^2 := by positivity
  nlinarith only [hscaled,hStrict]

set_option exponentiation.threshold 500 in
/-- Close the numeric exponent in the published sufficient length bound.
The intermediate bound is exp(761/δ), leaving margin below 800. -/
theorem manuscript_threshold_constants (δ L : ℝ) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hLong : Real.exp (800/δ) ≤ L) :
    let T := Real.exp (2/δ)
    let A := (2:ℝ)^47*Real.log T*T^24
    let V := (2:ℝ)^33*Real.log T*T^16
    let β := (102400*T^12)⁻¹
    16*Real.pi*A*V^2 ≤ β^3*Real.sqrt β*Real.sqrt L := by
  let T := Real.exp (2/δ)
  let A := (2:ℝ)^47*Real.log T*T^24
  let V := (2:ℝ)^33*Real.log T*T^16
  let β := (102400*T^12)⁻¹
  change 16*Real.pi*A*V^2 ≤ β^3*Real.sqrt β*Real.sqrt L
  have hT0 : 0 < T := Real.exp_pos _
  have hlog : Real.log T = 2/δ := Real.log_exp _
  have hlog0 : 0 ≤ Real.log T := by rw [hlog]; positivity
  have hA : 0 ≤ A := by unfold A; positivity
  have hL : 0 < L := (Real.exp_pos _).trans_le hLong
  have hb : 0 < β := by unfold β; positivity
  apply le_of_pow_le_pow_left₀ two_ne_zero (by positivity)
  have hS : (β^3*Real.sqrt β*Real.sqrt L)^2 = β^7*L := by
    simp only [mul_pow, Real.sq_sqrt hb.le, Real.sq_sqrt hL.le]; ring
  rw [hS, ← div_le_iff₀' (show 0 < β^7 by positivity)]
  have hRewrite : (16*Real.pi*A*V^2)^2/β^7 =
      ((16*Real.pi)^2*((2:ℝ)^47)^2*((2:ℝ)^33)^4*(102400:ℝ)^7)
        * ((Real.log T)^6*T^196) := by
    unfold A V β
    simp only [div_eq_mul_inv, mul_pow, inv_pow, inv_inv]
    ring
  rw [hRewrite]
  have hc : (16*Real.pi)^2*((2:ℝ)^47)^2*((2:ℝ)^33)^4*(102400:ℝ)^7 ≤ (2:ℝ)^357 := by
    have hpi : (16*Real.pi)^2 ≤ (64:ℝ)^2 :=
      pow_le_pow_left₀ (by positivity) (by linarith [Real.pi_lt_four]) _
    apply le_trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hpi (by positivity))
        (by positivity)) (by positivity))
    have hcNat : (64:ℕ)^2*((2:ℕ)^47)^2*((2:ℕ)^33)^4*(102400:ℕ)^7 ≤ (2:ℕ)^357 := by decide
    exact_mod_cast hcNat
  have ht : (Real.log T)^6*T^196 ≤ T^202 := by
    have hlt := pow_le_pow_left₀ hlog0 (Real.log_le_self hT0.le) 6
    simpa only [← pow_add] using mul_le_mul_of_nonneg_right hlt (show 0 ≤ T^196 by positivity)
  have hfirst := mul_le_mul hc ht (show 0 ≤ (Real.log T)^6*T^196 by positivity)
    (show 0 ≤ (2:ℝ)^357 by positivity)
  apply hfirst.trans
  have hpow2 : (2:ℝ)^357 ≤ Real.exp (357:ℝ) := by
    have h2 : (2:ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1:ℝ)]
    have hp := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) h2 357
    rw [← Real.exp_nat_mul] at hp
    simpa using hp
  have htp : T^202 = Real.exp (404/δ) := by
    unfold T; rw [← Real.exp_nat_mul]; congr 1; norm_num; ring
  rw [htp]
  apply (mul_le_mul_of_nonneg_right hpow2 (Real.exp_pos _).le).trans
  rw [← Real.exp_add]
  apply (Real.exp_le_exp.mpr ?_).trans hLong
  apply (le_div_iff₀ hδ).mpr
  have haux : δ ≠ 0 := hδ.ne'
  calc
    _ = (357:ℝ)*δ + 404 := by field_simp
    _ ≤ 800 := by linarith

/-- The promised closed-form sufficient length supplies the exact scalar
hypothesis of the conditional weighted Fourier theorem. -/
theorem manuscript_scalar_gap_from_length (δ L E : ℝ) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hLong : Real.exp (800/δ) ≤ L) (hE : 0 < E) (hE2 : E ≤ 2) :
    let T := Real.exp (2/δ)
    let A := (2:ℝ)^47*Real.log T*T^24
    let V := (2:ℝ)^33*Real.log T*T^16
    let β := (102400*T^12)⁻¹
    (2*E/(β/A))*(β*L)^(-(5:ℝ)/2) + (E^2/12)*(β*L)^(-(6:ℝ)/2) +
      (E*(A*L))*(β*L)^(-(7:ℝ)/2) < E/(8*Real.pi*(V*L/2)^2) := by
  let T := Real.exp (2/δ)
  let A := (2:ℝ)^47*Real.log T*T^24
  let V := (2:ℝ)^33*Real.log T*T^16
  let β := (102400*T^12)⁻¹
  have hT : 1 ≤ T := Real.one_le_exp_iff.mpr (by positivity : 0 ≤ 2/δ)
  have hlog : 1 ≤ Real.log T := by
    change 1 ≤ Real.log (Real.exp (2/δ))
    rw [Real.log_exp, le_div_iff₀ hδ]; linarith
  have hV : 0 < V := by unfold V; positivity
  have hb : 0 < β := by unfold β; positivity
  have hA1 : 1 ≤ A := by
    unfold A
    exact one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (by norm_num) hlog) (one_le_pow₀ hT)
  have hβ1 : β ≤ 1 := by
    unfold β
    apply inv_le_one_of_one_le₀
    have ht := one_le_pow₀ hT (n:=12)
    linarith only [ht]
  have hβA : Real.sqrt β ≤ A := (by simpa using Real.sqrt_le_sqrt hβ1 : Real.sqrt β ≤ 1).trans hA1
  have hL : 1 ≤ L := (Real.one_le_exp_iff.mpr (by positivity : 0 ≤ 800/δ)).trans hLong
  exact manuscript_scalar_gap β A V L E hb (zero_lt_one.trans_le hA1) hV hL hE hE2 hβA
    (manuscript_threshold_constants δ L hδ hδ1 hLong)

#print axioms manuscript_scalar_gap_from_length
#print axioms manuscript_threshold_constants
#print axioms manuscript_scalar_gap

end AIMath.Markov.I1
