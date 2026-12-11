import EntropySaddleLimit
import EntropyComplexDerivativeLimit
import Mathlib.Analysis.Complex.RealDeriv

namespace AIMath.Markov
open Filter Set
open scoped Topology

def entropyInterior (α : ℝ) : Set (ℝ × ℝ) :=
  {z | 0 < z.1 ∧ 0 < z.2 ∧ z.1+z.2 < 1+α ∧ -(α^2) < (1-α)*z.1-α*z.2}

noncomputable def canonicalEntropy (α : ℝ) (z : ℝ × ℝ) : ℝ :=
  sInf (Set.range (limitingSaddleObjective α z))

private theorem entropyInterior_convex (α : ℝ) : Convex ℝ (entropyInterior α) := by
  intro x hx y hy u v hu hv huv
  rcases (show 0 < x.1 ∧ 0 < x.2 ∧ x.1+x.2 < 1+α ∧ -(α^2) < (1-α)*x.1-α*x.2 from hx)
    with ⟨hx1,hx2,hxs,hxl⟩
  rcases (show 0 < y.1 ∧ 0 < y.2 ∧ y.1+y.2 < 1+α ∧ -(α^2) < (1-α)*y.1-α*y.2 from hy)
    with ⟨hy1,hy2,hys,hyl⟩
  have hpos (a b : ℝ) (ha : 0 < a) (hb : 0 < b) : 0 < u*a+v*b := by
    by_cases h : 0 < u
    · exact add_pos_of_pos_of_nonneg (mul_pos h ha) (mul_nonneg hv hb.le)
    · have h₀ : u = 0 := le_antisymm (le_of_not_gt h) hu
      have h₁ : v = 1 := by linarith
      simpa [h₀,h₁] using hb
  refine ⟨hpos _ _ hx1 hy1,hpos _ _ hx2 hy2,?_,?_⟩
  · have h := hpos _ _ (sub_pos.mpr hxs) (sub_pos.mpr hys)
    change u*x.1+v*y.1+(u*x.2+v*y.2) < 1+α
    nlinarith [show (u+v)*(1+α) = (1+α) by rw [huv,one_mul]]
  · have h := hpos _ _ (sub_pos.mpr hxl) (sub_pos.mpr hyl)
    change -(α^2) < (1-α)*(u*x.1+v*y.1)-α*(u*x.2+v*y.2)
    nlinarith [show (u+v)*α^2 = α^2 by rw [huv,one_mul]]

theorem realMarkovPressure_directional_differentiable
    (a b : ℕ → ℕ) (turns : ℕ → List Bool) (α : ℝ)
    (ha : ∀ n, 0 < a n) (hab : ∀ n, a n < b n)
    (hcop : ∀ n, (a n).Coprime (b n))
    (hlab : ∀ n, fareyLabel (0,1) (1,2) (turns n) = (a n, a n+b n))
    (hbInf : Tendsto (fun n => (b n : ℝ)) atTop atTop) (hα : 0 ≤ α)
    (hslope : Tendsto (fun n => (a n : ℝ)/(b n : ℝ)) atTop (𝓝 α))
    (x d : ℝ × ℝ) (hd : ‖d‖ ≤ 1) :
    DifferentiableAt ℝ (fun t : ℝ => realMarkovPressure α (x+t • d)) 0 := by
  let M := max |x.1| |x.2|
  have hM : 0 ≤ M := (abs_nonneg x.1).trans (le_max_left _ _)
  let dC : ℂ × ℂ := ((d.1:ℂ),(d.2:ℂ))
  have hdC : ‖dC‖ ≤ 1 := by
    simpa [dC, Prod.norm_def] using hd
  obtain ⟨r,hr,hL⟩ := christoffelComplexPressure_line_derivatives M hM
  let g := complexMarkovPressure α ∘ complexPressureLine x.1 x.2 dC
  have hDiff : DifferentiableOn ℂ g (Metric.ball 0 r) :=
    (hL a b ha hab hcop hbInf α hα hslope x.1 x.2
      (le_max_left _ _) (le_max_right _ _) dC hdC).1
  have hD : DifferentiableAt ℂ g 0 :=
    (hDiff 0 (Metric.mem_ball_self hr)).differentiableAt (Metric.ball_mem_nhds _ hr)
  have he : (fun t : ℝ => (g (t:ℂ)).re) = (fun t : ℝ => realMarkovPressure α (x+t • d)) := by
    funext t
    have hh := complexMarkovPressure_restrict_real a b turns ha hab hcop hlab hbInf hα hslope
      (x.1+t*d.1) (x.2+t*d.2)
    have hp : complexPressureLine x.1 x.2 dC (t:ℂ) =
        (((x.1+t*d.1:ℝ):ℂ),((x.2+t*d.2:ℝ):ℂ)) := by
      simp [complexPressureLine,dC,smul_eq_mul]
    change (complexMarkovPressure α (complexPressureLine x.1 x.2 dC (t:ℂ))).re = _
    rw [hp,hh]
    rfl
  rw [← he]
  exact (hD.hasDerivAt.real_of_complex).differentiableAt

private theorem optimalTarget_unique (P : (ℝ × ℝ) → ℝ) (z w x : ℝ × ℝ)
    (hD : ∀ d : ℝ × ℝ, ‖d‖ ≤ 1 →
      DifferentiableAt ℝ (fun t : ℝ => P (x+t • d)) 0)
    (hz : ∀ p, P x-saddlePairing x z ≤ P p-saddlePairing p z)
    (hw : ∀ p, P x-saddlePairing x w ≤ P p-saddlePairing p w) : z = w := by
  have hinf (d : ℝ × ℝ) (hd : ‖d‖ ≤ 1) (v : ℝ × ℝ)
      (hv : ∀ p, P x-saddlePairing x v ≤ P p-saddlePairing p v) :
      deriv (fun t : ℝ => P (x+t • d)) 0 = saddlePairing d v := by
    have hm : IsLocalMin (fun t : ℝ => P (x+t • d)-
          (saddlePairing x v+t*saddlePairing d v)) 0 := by
      apply Eventually.of_forall
      intro t
      have h := hv (x+t • d)
      have hpair : saddlePairing (x+t • d) v =
          saddlePairing x v+t*saddlePairing d v := by
        simp [saddlePairing,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
        ring
      rw [hpair] at h
      simpa using h
    have hh := (hD d hd).hasDerivAt.sub
      (((hasDerivAt_id (0:ℝ)).mul_const (saddlePairing d v)).const_add (saddlePairing x v))
    have hzero := hm.hasDerivAt_eq_zero hh
    linarith
  have h1 := (hinf (1,0) (by simp [Prod.norm_def]) z hz).symm.trans
    (hinf (1,0) (by simp [Prod.norm_def]) w hw)
  have h2 := (hinf (0,1) (by simp [Prod.norm_def]) z hz).symm.trans
    (hinf (0,1) (by simp [Prod.norm_def]) w hw)
  exact Prod.ext (by simpa [saddlePairing] using h1) (by simpa [saddlePairing] using h2)

/-- Strict concavity of the canonical E1 exponent on the limiting interior.
Differentiability along coordinate lines rules out a single minimizing tilt
for distinct targets. No joint analytics or Hessian is used or claimed. -/
theorem canonicalEntropy_strictConcave
    (a b : ℕ → ℕ) (turns : ℕ → List Bool) (α : ℝ)
    (ha : ∀ n, 0 < a n) (hab : ∀ n, a n < b n)
    (hcop : ∀ n, (a n).Coprime (b n))
    (hlab : ∀ n, fareyLabel (0,1) (1,2) (turns n) = (a n, a n+b n))
    (hbInf : Tendsto (fun n => (b n : ℝ)) atTop atTop) (hα : 0 ≤ α)
    (hslope : Tendsto (fun n => (a n : ℝ)/(b n : ℝ)) atTop (𝓝 α)) :
    StrictConcaveOn ℝ (entropyInterior α) (canonicalEntropy α) := by
  have hconv := entropyInterior_convex α
  have hMin (z : ℝ × ℝ) (hz : z ∈ entropyInterior α) :
      ∃ x : ℝ × ℝ, ∀ y, limitingSaddleObjective α z x ≤ limitingSaddleObjective α z y := by
    let z' := saddlePoint z.1 z.2
    let μ (n : ℕ) := (b n:ℝ) • z'
    have hc : Tendsto (fun n => (b n : ℝ)⁻¹ • μ n) atTop (𝓝 z') := by
      have he (n : ℕ) : (b n:ℝ)⁻¹ • μ n = z' := by
        have hb : (0:ℝ) < b n := by exact_mod_cast (ha n).trans (hab n)
        simp [μ,smul_smul,hb.ne']
      simpa only [he] using (tendsto_const_nhds : Tendsto (fun _ : ℕ => z') atTop (𝓝 z'))
    obtain ⟨x,hx,_⟩ := actualChristoffel_saddle_limit a b turns α μ z' ha hab hcop hlab hbInf hα
      hslope hc hz.1 hz.2.1 hz.2.2.1 hz.2.2.2
    exact ⟨x,hx⟩
  have hVal (z x : ℝ × ℝ) (h : ∀ y, limitingSaddleObjective α z x ≤ limitingSaddleObjective α z y) :
      canonicalEntropy α z = limitingSaddleObjective α z x := by
    apply IsLeast.csInf_eq
    refine ⟨⟨x,rfl⟩,?_⟩
    rintro _ ⟨y,rfl⟩
    exact h y
  refine ⟨hconv,?_⟩
  intro z hz w hw hzw u v hu hv huv
  let s := u • z+v • w
  have hs : s ∈ entropyInterior α := hconv hz hw hu.le hv.le huv
  obtain ⟨x,hx⟩ := hMin s hs
  obtain ⟨xz,hxz⟩ := hMin z hz
  obtain ⟨xw,hxw⟩ := hMin w hw
  have hzL := hxz x
  have hwL := hxw x
  have hSplit : limitingSaddleObjective α s x =
      u*limitingSaddleObjective α z x+v*limitingSaddleObjective α w x := by
    unfold limitingSaddleObjective saddlePairing
    dsimp [s]
    have hh : (u+v)*realMarkovPressure α x = realMarkovPressure α x := by rw [huv,one_mul]
    linarith only [hh]
  change u*canonicalEntropy α z+v*canonicalEntropy α w < canonicalEntropy α s
  rw [hVal z xz hxz,hVal w xw hxw,hVal s x hx,hSplit]
  by_cases hz' : limitingSaddleObjective α z xz < limitingSaddleObjective α z x
  · exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hz' hu) (mul_le_mul_of_nonneg_left hwL hv.le)
  by_cases hw' : limitingSaddleObjective α w xw < limitingSaddleObjective α w x
  · exact add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left hzL hu.le) (mul_lt_mul_of_pos_left hw' hv)
  have hzEq := le_antisymm hzL (le_of_not_gt hz')
  have hwEq := le_antisymm hwL (le_of_not_gt hw')
  have hmz (p : ℝ × ℝ) : limitingSaddleObjective α z x ≤ limitingSaddleObjective α z p := by
    rw [← hzEq]
    exact hxz p
  have hmw (p : ℝ × ℝ) : limitingSaddleObjective α w x ≤ limitingSaddleObjective α w p := by
    rw [← hwEq]
    exact hxw p
  exact (hzw (optimalTarget_unique (realMarkovPressure α) z w x
    (realMarkovPressure_directional_differentiable a b turns α ha hab hcop hlab hbInf hα hslope x)
    hmz hmw)).elim

#print axioms canonicalEntropy_strictConcave
#print axioms realMarkovPressure_directional_differentiable
#print axioms optimalTarget_unique
end AIMath.Markov
