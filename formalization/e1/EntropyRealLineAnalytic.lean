import EntropyStrictConcavity

namespace AIMath.Markov
open Filter Set
open scoped Topology ContDiff

theorem realMarkovPressure_directional_analytic
    (a b : ℕ → ℕ) (turns : ℕ → List Bool) (α : ℝ)
    (ha : ∀ n, 0 < a n) (hab : ∀ n, a n < b n)
    (hcop : ∀ n, (a n).Coprime (b n))
    (hlab : ∀ n, fareyLabel (0,1) (1,2) (turns n) = (a n, a n+b n))
    (hbInf : Tendsto (fun n => (b n : ℝ)) atTop atTop) (hα : 0 ≤ α)
    (hslope : Tendsto (fun n => (a n : ℝ)/(b n : ℝ)) atTop (𝓝 α))
    (x d : ℝ × ℝ) (hd : ‖d‖ ≤ 1) :
    AnalyticAt ℝ (fun t : ℝ => realMarkovPressure α (x+t • d)) 0 := by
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
  have hA : AnalyticAt ℂ g 0 := (hDiff.analyticOnNhd Metric.isOpen_ball) 0 (Metric.mem_ball_self hr)
  have hCD := (hA.contDiffAt (n := ω)).real_of_complex (z := 0)
  exact hCD.analyticAt


/-- Curvature of the real pressure restricted to a single line, with
actual differentiability justified by the fixed complex line limit.
This is not a joint Fréchet-analytic assertion. -/
theorem realMarkovPressure_directional_curvature
    (a b : ℕ → ℕ) (turns : ℕ → List Bool) (α : ℝ)
    (ha : ∀ n, 0 < a n) (hab : ∀ n, a n < b n)
    (hcop : ∀ n, (a n).Coprime (b n))
    (hlab : ∀ n, fareyLabel (0,1) (1,2) (turns n) = (a n, a n+b n))
    (hbInf : Tendsto (fun n => (b n : ℝ)) atTop atTop) (hα : 0 ≤ α)
    (hslope : Tendsto (fun n => (a n : ℝ)/(b n : ℝ)) atTop (𝓝 α))
    (x d : ℝ × ℝ) (hd : ‖d‖ ≤ 1) :
    let M := max |x.1| |x.2|+1
    let G := fun t : ℝ => realMarkovPressure α (x+t • d)
    boxCurvature M/4*(d.1^2+d.2^2) ≤ deriv (deriv G) 0 := by
  intro M G
  let K := boxCurvature M/8*(d.1^2+d.2^2)
  let F := fun t : ℝ => G t-K*t^2
  let S := Ioo (-1:ℝ) 1
  have hM : 0 ≤ M := by dsimp [M]; linarith [(abs_nonneg x.1).trans (le_max_left |x.1| |x.2|)]
  have hF (t : ℝ) : DifferentiableAt ℝ G t := by
    have ht := realMarkovPressure_directional_differentiable a b turns α ha hab hcop hlab hbInf
      hα hslope (x+t • d) d hd
    have hE : G = (fun p : ℝ => realMarkovPressure α ((x+t • d)+(p-t) • d)) := by
      funext p
      unfold G
      rw [add_assoc, ← add_smul]
      simp
    rw [hE]
    have hh := ht.hasDerivAt.comp_of_eq t ((hasDerivAt_id t).sub_const t) (by simp)
    exact hh.differentiableAt
  have hQ (t : ℝ) : HasDerivAt (fun s : ℝ => K*s^2) (2*K*t) t := by
    convert ((hasDerivAt_id t).pow 2).const_mul K using 1
    simp
    ring
  have hDeriv : deriv F = fun t => deriv G t-2*K*t := by
    funext t
    exact ((hF t).hasDerivAt.sub (hQ t)).deriv
  have hx (t : ℝ) (ht : t ∈ S) : x+t • d ∈ pressureBox M := by
    have ht' : |t| ≤ 1 := abs_le.mpr ⟨ht.1.le,ht.2.le⟩
    have h₁ : |d.1| ≤ 1 := (by simpa [Real.norm_eq_abs] using norm_fst_le d : |d.1| ≤ ‖d‖).trans hd
    have h₂ : |d.2| ≤ 1 := (by simpa [Real.norm_eq_abs] using norm_snd_le d : |d.2| ≤ ‖d‖).trans hd
    have hmul (r : ℝ) (hr : |r| ≤ 1) : |t*r| ≤ 1 := by
      rw [abs_mul]
      exact (mul_le_mul_of_nonneg_right ht' (abs_nonneg r)).trans (by simpa using hr)
    exact ⟨(abs_add_le _ _).trans (add_le_add (le_max_left _ _) (hmul _ h₁)),
      (abs_add_le _ _).trans (add_le_add (le_max_right _ _) (hmul _ h₂))⟩
  have hConv : ConvexOn ℝ S F := by
    refine ⟨convex_Ioo _ _,?_⟩
    intro t ht v hv c₁ c₂ hc₁ hc₂ hc
    have h := realMarkovPressure_strong_jensen a b turns ha hab hcop hlab hbInf hα hslope M hM
      (x+t • d) (x+v • d) (hx _ ht) (hx _ hv) c₁ c₂ hc₁ hc₂ hc
    dsimp only at h
    have hmid : c₁ • (x+t • d)+c₂ • (x+v • d) = x+(c₁*t+c₂*v) • d := by
      rw [smul_add,smul_add,smul_smul,smul_smul]
      calc
        _ = (c₁ • x+c₂ • x)+((c₁*t) • d+(c₂*v) • d) := by abel
        _ = _ := by rw [← add_smul, ← add_smul, hc, one_smul]
    rw [hmid] at h
    change G (c₁*t+c₂*v)-K*(c₁*t+c₂*v)^2 ≤
      c₁*(G t-K*t^2)+c₂*(G v-K*v^2)
    have hE : boxCurvature M/8*c₁*c₂*
        ((((x+v • d).1-(x+t • d).1)^2)+(((x+v • d).2-(x+t • d).2)^2)) =
        K*c₁*c₂*(v-t)^2 := by
      change boxCurvature M/8*c₁*c₂*
        (((x.1+v*d.1-(x.1+t*d.1))^2)+((x.2+v*d.2-(x.2+t*d.2))^2)) =
        K*c₁*c₂*(v-t)^2
      dsimp [K]
      ring
    rw [hE] at h
    change G (c₁*t+c₂*v) ≤ c₁*G t+c₂*G v-K*c₁*c₂*(v-t)^2 at h
    have hQe : K*c₁*c₂*(v-t)^2+K*(c₁*t+c₂*v)^2 =
        c₁*K*t^2+c₂*K*v^2 := by rw [show c₁ = 1-c₂ by linarith]; ring
    linarith only [h,hQe]
  have hMon := hConv.monotoneOn_deriv (fun t _ => (hF t).sub (hQ t).differentiableAt)
  have hε : S ∈ 𝓝 (0:ℝ) := Ioo_mem_nhds (by norm_num) (by norm_num)
  have hN : 0 ≤ deriv (deriv F) 0 := by
    have hN := hMon.derivWithin_nonneg (x := (0:ℝ))
    rwa [derivWithin_of_mem_nhds hε] at hN
  have hA : AnalyticAt ℝ G 0 := realMarkovPressure_directional_analytic a b turns α ha hab hcop
    hlab hbInf hα hslope x d hd
  have hFF := (hA.deriv.differentiableAt.hasDerivAt).sub
    ((hasDerivAt_id (0:ℝ)).const_mul (2*K))
  rw [hDeriv] at hN
  have hRight : deriv (fun t => deriv G t - 2*K*t) 0 = deriv (deriv G) 0 - 2*K := by
    simpa using hFF.deriv
  rw [hRight] at hN
  have he : boxCurvature M/4*(d.1^2+d.2^2) = 2*K := by dsimp [K]; ring
  rw [he]
  linarith

#print axioms realMarkovPressure_directional_curvature
#print axioms realMarkovPressure_directional_analytic

end AIMath.Markov
