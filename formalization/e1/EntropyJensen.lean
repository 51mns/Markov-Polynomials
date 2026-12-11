import EntropyLineCurvature
import EntropyRealLimit
import Mathlib.Analysis.Convex.Deriv

namespace AIMath.Markov
open Set I1

theorem finiteLine_jensen (H : List Bool) (x y d e T M : ℝ)
    (hT : 0 < T) (hM : 0 ≤ M) (hd : |d| ≤ 1) (he : |e| ≤ 1)
    (hBox : ∀ t ∈ Icc 0 T, |x+t*d| ≤ M ∧ |y+t*e| ≤ M)
    (u v : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v) (huv : u+v = 1) :
    let q := Real.exp (-M)^3/(32*Real.exp M^3)
    let K := (4*q^2/(3*Real.pi^2)) * ((H.length/3 : ℕ) : ℝ) * (d^2+e^2)
    let F := finitePressureLine H x y d e
    F (v*T) ≤ u*F 0+v*F T-K/2*u*v*T^2 := by
  intro q K F
  let G := fun t : ℝ => F t - K/2*t^2
  have hD₁ (t : ℝ) : DifferentiableAt ℝ F t := finitePressureLine_deriv_at _ _ _ _ _ _
  have hD₂ (t : ℝ) : HasDerivAt (fun s : ℝ => K/2*s^2) (K*t) t := by
    convert ((hasDerivAt_id t).pow 2).const_mul (K/2) using 1
    simp; ring
  have hDeriv : deriv G = fun t => deriv F t - K*t := by
    funext t
    exact ((hD₁ t).hasDerivAt.sub (hD₂ t)).deriv
  have hGG (t : ℝ) (ht : t ∈ Icc 0 T) :
      ∃ V, HasDerivAt (deriv G) V t ∧ 0 ≤ V := by
    obtain ⟨hx,hy⟩ := hBox t ht
    have hz : Real.exp (-M) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have hzz : 1 ≤ Real.exp M := Real.one_le_exp_iff.mpr hM
    obtain ⟨V,hV,hK⟩ := finitePressureLine_curvature H x y d e t (Real.exp (-M)) (Real.exp M)
      (Real.exp_pos _) hz hzz (Real.exp_le_exp.mpr (abs_le.mp hx).1)
      (Real.exp_le_exp.mpr (abs_le.mp hy).1) (Real.exp_le_exp.mpr (abs_le.mp hx).2)
      (Real.exp_le_exp.mpr (abs_le.mp hy).2) hd he
    refine ⟨V-K,?_ ,sub_nonneg.mpr hK⟩
    rw [hDeriv]
    simpa using hV.sub ((hasDerivAt_id t).const_mul K)
  have hConv : ConvexOn ℝ (Icc 0 T) G := by
    apply convexOn_of_deriv2_nonneg' (convex_Icc _ _)
    · intro t _
      exact ((hD₁ t).sub (hD₂ t).differentiableAt).differentiableWithinAt
    · intro t ht
      exact ((hGG t ht).choose_spec.1.differentiableAt).differentiableWithinAt
    · intro t ht
      obtain ⟨V,hV,hV₀⟩ := hGG t ht
      change 0 ≤ deriv (deriv G) t
      rwa [hV.deriv]
  have hJ := hConv.2 (left_mem_Icc.mpr hT.le) (right_mem_Icc.mpr hT.le) hu hv huv
  simp only [smul_eq_mul, mul_zero, zero_add] at hJ
  change F (v*T)-K/2*(v*T)^2 ≤
    u*(F 0-K/2*0^2)+v*(F T-K/2*T^2) at hJ
  have hE : v*(K/2*T^2)-K/2*(v*T)^2 = K/2*u*v*T^2 := by
    rw [show u = 1-v by linarith]
    ring
  linarith [hJ,hE]

noncomputable def boxCurvature (M : ℝ) : ℝ :=
  4*(Real.exp (-M)^3/(32*Real.exp M^3))^2/(3*Real.pi^2)

theorem boxCurvature_pos (M : ℝ) : 0 < boxCurvature M := by
  unfold boxCurvature
  positivity

theorem finitePressureBox_jensen (H : List Bool) (M : ℝ) (hM : 0 ≤ M)
    (x y : ℝ × ℝ) (hx : x ∈ pressureBox M) (hy : y ∈ pressureBox M)
    (u v : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v) (huv : u+v=1) :
    let F := fun p : ℝ × ℝ => Real.log (wordZ H p.1 p.2)
    F (u • x + v • y) ≤ u*F x+v*F y-
      (boxCurvature M*((H.length/3:ℕ):ℝ))/2*u*v*((y.1-x.1)^2+(y.2-x.2)^2) := by
  intro F
  let T := 2*M+1
  let d := (y.1-x.1)/T
  let e := (y.2-x.2)/T
  have hT : 0 < T := by dsimp [T]; linarith
  rcases (show |x.1| ≤ M ∧ |x.2| ≤ M from hx) with ⟨hx₁,hx₂⟩
  rcases (show |y.1| ≤ M ∧ |y.2| ≤ M from hy) with ⟨hy₁,hy₂⟩
  have hunit (a b : ℝ) (ha : |a| ≤ M) (hb : |b| ≤ M) : |(b-a)/T| ≤ 1 := by
    rw [abs_div,abs_of_pos hT]
    apply (div_le_one hT).mpr
    exact (abs_sub _ _).trans (by dsimp [T]; linarith)
  have hParam (a b t : ℝ) : a+t*((b-a)/T) = (1-t/T)*a+(t/T)*b := by
    ring
  have hcoord (a b t : ℝ) (ht : t ∈ Icc 0 T) (ha : |a| ≤ M) (hb : |b| ≤ M) :
      |a+t*((b-a)/T)| ≤ M := by
    rw [hParam]
    have h0 := div_nonneg ht.1 hT.le
    have h1 := (div_le_one hT).mpr ht.2
    exact (abs_add_le _ _).trans (by
      rw [abs_mul,abs_mul,abs_of_nonneg (sub_nonneg.mpr h1),abs_of_nonneg h0]
      nlinarith [mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr h1),
        mul_le_mul_of_nonneg_left hb h0])
  have hJ := finiteLine_jensen H x.1 x.2 d e T M hT hM (hunit _ _ hx₁ hy₁)
    (hunit _ _ hx₂ hy₂) (fun t ht => ⟨hcoord _ _ t ht hx₁ hy₁,hcoord _ _ t ht hx₂ hy₂⟩) u v hu hv huv
  have hDT : T*d = y.1-x.1 := by dsimp [d]; field_simp [hT.ne']
  have hET : T*e = y.2-x.2 := by dsimp [e]; field_simp [hT.ne']
  have hEnd : finitePressureLine H x.1 x.2 d e T = F y := by
    unfold finitePressureLine F
    rw [hDT,hET]
    congr 2 <;> ring
  have hMid : finitePressureLine H x.1 x.2 d e (v*T) = F (u • x+v • y) := by
    unfold finitePressureLine F
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    rw [mul_assoc,mul_assoc,hDT,hET,show u=1-v by linarith]
    congr 2 <;> ring
  have hStart : finitePressureLine H x.1 x.2 d e 0 = F x := by simp [finitePressureLine,F]
  dsimp only at hJ
  rw [hEnd,hStart,hMid] at hJ
  convert hJ using 1
  rw [← hDT, ← hET]
  unfold boxCurvature
  ring

#print axioms finitePressureBox_jensen
#print axioms finiteLine_jensen
end AIMath.Markov
