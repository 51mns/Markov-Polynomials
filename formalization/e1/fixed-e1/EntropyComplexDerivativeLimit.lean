import EntropyComplexLimit
import EntropyPressureCanonical
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

namespace AIMath.Markov
open Filter Set
open scoped Topology NNReal

private theorem locallyUniform_iteratedDeriv {F : ℕ → ℂ → ℂ} {f : ℂ → ℂ} {U : Set ℂ}
    (hU : IsOpen U) (hF : ∀ n, DifferentiableOn ℂ (F n) U)
    (h : TendstoLocallyUniformlyOn F f atTop U) (k : ℕ) :
    TendstoLocallyUniformlyOn (fun n => iteratedDeriv k (F n)) (iteratedDeriv k f) atTop U := by
  have hDiff (k : ℕ) : ∀ n, DifferentiableOn ℂ (iteratedDeriv k (F n)) U := by
    induction k with
    | zero => simpa only [iteratedDeriv_zero] using hF
    | succ k ih =>
      intro n
      rw [iteratedDeriv_succ]
      exact (ih n).deriv hU
  induction k with
  | zero => simpa only [iteratedDeriv_zero] using h
  | succ k ih =>
    simpa only [Function.comp_def, iteratedDeriv_succ] using
      ih.deriv (Eventually.of_forall (hDiff k)) hU

def complexPressureLine (x w : ℝ) (d : ℂ × ℂ) (t : ℂ) : ℂ × ℂ :=
  ((x : ℂ),(w : ℂ)) + t • d

private theorem complexPressureLine_dist (x w : ℝ) (d : ℂ × ℂ) (hd : ‖d‖ ≤ 1) (t : ℂ) :
    dist (complexPressureLine x w d t) ((x : ℂ),(w : ℂ)) ≤ ‖t‖ := by
  rw [dist_eq_norm]
  have he : complexPressureLine x w d t - ((x : ℂ),(w : ℂ)) = t • d := by simp [complexPressureLine]
  rw [he, norm_smul]
  exact mul_le_of_le_one_right (norm_nonneg _) hd

/-- Along every unit complex line centered on a fixed real tilt box, all fixed
directional derivatives of the denominator-normalized EVW logarithms converge
locally uniformly to the corresponding derivatives of the common pressure. -/
theorem christoffelComplexPressure_line_derivatives (M : ℝ) (hM : 0 ≤ M) :
    ∃ r : ℝ, 0 < r ∧ ∀ (a b : ℕ → ℕ), (∀ n, 0 < a n) → (∀ n, a n < b n) →
      (∀ n, (a n).Coprime (b n)) → Tendsto (fun n => (b n : ℝ)) atTop atTop →
      ∀ α : ℝ, 0 ≤ α → Tendsto (fun n => (a n : ℝ)/(b n : ℝ)) atTop (𝓝 α) →
      ∀ (x w : ℝ), |x| ≤ M → |w| ≤ M → ∀ d : ℂ × ℂ, ‖d‖ ≤ 1 →
      let H := fun n => (christoffelInternal (a n) (b n)).map Bool.not
      let L := complexPressureLine x w d
      DifferentiableOn ℂ ((complexMarkovPressure α) ∘ L) (Metric.ball 0 r) ∧
        ∀ k : ℕ, TendstoLocallyUniformlyOn
          (fun n => iteratedDeriv k ((complexNormalizedWordLog H (fun n => (b n : ℝ)) n) ∘ L))
          (iteratedDeriv k ((complexMarkovPressure α) ∘ L)) atTop (Metric.ball 0 r) := by
  obtain ⟨s,hs,hConv⟩ := christoffelComplexPressure_uniformly_canonical M hM
  obtain ⟨t,ht,hAnalytic⟩ := complexLogIncrements_common_analytic_domain M hM
  let r := min s t
  refine ⟨r,lt_min hs ht,?_⟩
  intro a b ha hab hcop hbInf α hα haLim x w hx hw d hd
  let H n := (christoffelInternal (a n) (b n)).map Bool.not
  let B (n : ℕ) : ℝ := b n
  let L := complexPressureLine x w d
  have hT (u : ℂ) (hu : u ∈ Metric.ball 0 r) :
      dist (L u) ((x : ℂ),(w : ℂ)) ≤ r := by
    apply (complexPressureLine_dist x w d hd u).trans
    exact (show ‖u‖ < r by simpa [Metric.mem_ball] using hu).le
  have hDiff (n : ℕ) :
      DifferentiableOn ℂ (complexNormalizedWordLog H B n ∘ L) (Metric.ball 0 r) := by
    intro u hu
    have hLog := (hAnalytic x w hx hw (L u) ((hT u hu).trans (min_le_right _ _)) (H n)).1
    have hL : DifferentiableAt ℂ L u := by unfold L complexPressureLine; fun_prop
    have hm : DifferentiableAt ℂ (fun v => complexLogIncrements (L v) (H n) (L v).1) u :=
      hLog.comp u hL
    have hh : DifferentiableAt ℂ (fun v => (B n)⁻¹ •
        complexLogIncrements (L v) (H n) (L v).1) u := by
      simpa only [Complex.real_smul] using hm.const_mul ((B n)⁻¹ : ℝ)
    exact hh.differentiableWithinAt
  have hU : TendstoUniformlyOn (fun n => complexNormalizedWordLog H B n ∘ L)
      (complexMarkovPressure α ∘ L) atTop (Metric.ball 0 r) := by
    refine ((hConv a b ha hab hcop hbInf α hα haLim).comp L).mono ?_
    exact fun u hu => ⟨x,w,hx,hw,(hT u hu).trans (min_le_left _ _)⟩
  have hL := hU.tendstoLocallyUniformlyOn
  exact ⟨hL.differentiableOn (Eventually.of_forall hDiff) Metric.isOpen_ball,
    locallyUniform_iteratedDeriv Metric.isOpen_ball hDiff hL⟩

/-- The unique real pressure is precisely the restriction of the direct complex
pressure to the real tilt plane. -/
theorem complexMarkovPressure_restrict_real (a b : ℕ → ℕ) (turns : ℕ → List Bool)
    (ha : ∀ n, 0 < a n) (hab : ∀ n, a n < b n)
    (hcop : ∀ n, (a n).Coprime (b n))
    (hlab : ∀ n, fareyLabel (0,1) (1,2) (turns n) = (a n, a n+b n))
    (hbInf : Tendsto (fun n => (b n : ℝ)) atTop atTop)
    {α : ℝ} (hα : 0 ≤ α) (h : Tendsto (fun n => (a n : ℝ)/(b n : ℝ)) atTop (𝓝 α))
    (x w : ℝ) :
    complexMarkovPressure α ((x : ℂ),(w : ℂ)) = (realMarkovPressure α (x,w) : ℂ) := by
  let M := max |x| |w|
  have hM : 0 ≤ M := (abs_nonneg x).trans (le_max_left _ _)
  obtain ⟨s,hs,hC⟩ := christoffelComplexPressure_uniformly_canonical M hM
  have hR := evwRealPressure_uniformly_canonical a b turns ha hab hcop hlab hbInf hα h M hM
  have hR' := hR.tendsto_at (x := (x,w)) (show (x,w) ∈ pressureBox M from ⟨le_max_left _ _,le_max_right _ _⟩)
  have hh : ((x : ℂ),(w : ℂ)) ∈ complexTiltBox M s :=
    ⟨x,w,le_max_left _ _,le_max_right _ _,by simpa using hs.le⟩
  have hC' := (hC a b ha hab hcop hbInf α hα h).tendsto_at hh
  have hEq (n : ℕ) :
      complexNormalizedWordLog (fun n => (christoffelInternal (a n) (b n)).map Bool.not)
        (fun n => (b n : ℝ)) n ((x : ℂ),(w : ℂ)) =
        ((Real.log (evwNumerator (Real.exp x) 1 (Real.exp w) (turns n)) / (b n : ℝ)) : ℂ) := by
    let H := (christoffelInternal (a n) (b n)).map Bool.not
    change ((b n : ℝ)⁻¹ • complexLogIncrements ((x : ℂ),(w : ℂ)) H x) = _
    rw [complexLogIncrements_embed, ← entropyWordLogPartition_eq_increments,
      entropyPartition_christoffel_eq_evw (ha n) ((ha n).trans (hab n)) (turns n) (hlab n)]
    simp [div_eq_mul_inv, Complex.real_smul, mul_comm]
  exact tendsto_nhds_unique hC' (by simpa only [hEq, Function.comp_def, Complex.ofReal_div] using Complex.continuous_ofReal.continuousAt.tendsto.comp hR')

def pressureUnitLines (M : ℝ) : Set ((ℝ × ℝ) × (ℂ × ℂ)) :=
  {z | z.1 ∈ pressureBox M ∧ ‖z.2‖ ≤ 1}

/-- At the base point of each unit line, derivative convergence is uniform
jointly over the real tilt center and the direction. The divisor b is already
included in the normalized finite-word log. -/
theorem christoffelComplexPressure_uniform_directional_derivative
    (M : ℝ) (hM : 0 ≤ M) (a b : ℕ → ℕ) (ha : ∀ n, 0 < a n) (hab : ∀ n, a n < b n)
    (hcop : ∀ n, (a n).Coprime (b n))
    (hbInf : Tendsto (fun n => (b n : ℝ)) atTop atTop)
    {α : ℝ} (hα : 0 ≤ α) (h : Tendsto (fun n => (a n : ℝ)/(b n : ℝ)) atTop (𝓝 α))
    (k : ℕ) :
    let H := fun n => (christoffelInternal (a n) (b n)).map Bool.not
    TendstoUniformlyOn
      (fun n z => iteratedDeriv k (complexNormalizedWordLog H (fun n => (b n : ℝ)) n ∘
        complexPressureLine z.1.1 z.1.2 z.2) 0)
      (fun z => iteratedDeriv k (complexMarkovPressure α ∘
        complexPressureLine z.1.1 z.1.2 z.2) 0) atTop (pressureUnitLines M) := by
  obtain ⟨s,hs,hC⟩ := christoffelComplexPressure_uniformly_canonical M hM
  obtain ⟨t,ht,hA⟩ := complexLogIncrements_common_analytic_domain M hM
  obtain ⟨r,hr,hL⟩ := christoffelComplexPressure_line_derivatives M hM
  let ρ : ℝ≥0 := ⟨min (min s t) r / 2, by positivity⟩
  have hρ : 0 < ρ := div_pos (lt_min (lt_min hs ht) hr) zero_lt_two
  have hρs : (ρ : ℝ) ≤ s := by
    dsimp [ρ]
    have := min_le_left (min s t) r
    have := min_le_left s t
    linarith
  have hρt : (ρ : ℝ) ≤ t := by
    dsimp [ρ]
    have := min_le_left (min s t) r
    have := min_le_right s t
    linarith
  have hρr : (ρ : ℝ) < r := by dsimp [ρ]; linarith [min_le_right (min s t) r]
  let K := (k.factorial : ℝ) * (ρ : ℝ)⁻¹ ^ k
  have hK : 0 ≤ K := by dsimp [K]; positivity
  let H n := (christoffelInternal (a n) (b n)).map Bool.not
  let B (n : ℕ) : ℝ := b n
  let F := complexNormalizedWordLog H B
  let f := complexMarkovPressure α
  have hU : TendstoUniformlyOn F f atTop (complexTiltBox M s) :=
    hC a b ha hab hcop hbInf α hα h
  rw [Metric.tendstoUniformlyOn_iff] at hU ⊢
  intro ε hε
  let δ := ε/(K+1)
  have hδ : 0 < δ := div_pos hε (by positivity)
  filter_upwards [hU δ hδ] with n hn p hp
  let x := p.1.1
  let w := p.1.2
  let d := p.2
  let L := complexPressureLine x w d
  have hx : |x| ≤ M := hp.1.1
  have hw : |w| ≤ M := hp.1.2
  have hd : ‖d‖ ≤ 1 := hp.2
  have hT (u : ℂ) (hu : u ∈ Metric.closedBall 0 ρ) :
      dist (L u) ((x : ℂ),(w : ℂ)) ≤ (ρ : ℝ) :=
    (complexPressureLine_dist x w d hd u).trans (by simpa [Metric.mem_closedBall] using hu)
  have hFn : DifferentiableOn ℂ (F n ∘ L) (Metric.closedBall 0 ρ) := by
    intro u hu
    have hLog := (hA x w hx hw (L u) ((hT u hu).trans hρt) (H n)).1
    have hLine : DifferentiableAt ℂ L u := by unfold L complexPressureLine; fun_prop
    have he : DifferentiableAt ℂ (fun v => complexLogIncrements (L v) (H n) (L v).1) u :=
      hLog.comp u hLine
    have hm : DifferentiableAt ℂ (fun v => (B n)⁻¹ •
        complexLogIncrements (L v) (H n) (L v).1) u := by
      simpa only [Complex.real_smul] using he.const_mul ((B n)⁻¹ : ℝ)
    exact hm.differentiableWithinAt
  have hf := (hL a b ha hab hcop hbInf α hα h x w hx hw d hd).1
  change DifferentiableOn ℂ (f ∘ L) (Metric.ball 0 r) at hf
  have hsub : Metric.closedBall (0 : ℂ) ρ ⊆ Metric.ball 0 r := fun u hu =>
    hu.trans_lt hρr
  have hf' := hf.mono hsub
  have hbound (u : ℂ) (hu : u ∈ Metric.closedBall 0 ρ) :
      ‖(f ∘ L) u - (F n ∘ L) u‖ ≤ δ := by
    have hj : L u ∈ complexTiltBox M s := ⟨x,w,hx,hw,(hT u hu).trans hρs⟩
    exact (hn _ hj).le
  have hEst := complexIteratedDeriv_norm_le_of_closedBall
    ((f ∘ L) - (F n ∘ L)) 0 ρ hρ δ (hf'.sub hFn) hbound k
  have hfi : ContDiffAt ℂ k (f ∘ L) 0 :=
    (hf.contDiffOn Metric.isOpen_ball).contDiffAt (Metric.ball_mem_nhds 0 hr)
  have hFn' : DifferentiableOn ℂ (F n ∘ L) (Metric.ball 0 ρ) :=
    hFn.mono Metric.ball_subset_closedBall
  have hFni : ContDiffAt ℂ k (F n ∘ L) 0 :=
    (hFn'.contDiffOn Metric.isOpen_ball).contDiffAt (Metric.ball_mem_nhds 0 hρ)
  rw [iteratedDeriv_sub hfi hFni] at hEst
  change dist (iteratedDeriv k (f ∘ L) 0) (iteratedDeriv k (F n ∘ L) 0) < ε
  rw [dist_eq_norm]
  refine hEst.trans_lt ?_
  have heq : (k.factorial : ℝ) * (δ * (ρ : ℝ)⁻¹ ^ k) = δ*K := by dsimp [K]; ring
  rw [heq]
  have hprod : δ*(K+1) = ε := div_mul_cancel₀ _ (by positivity)
  nlinarith

#print axioms christoffelComplexPressure_line_derivatives
#print axioms complexMarkovPressure_restrict_real
#print axioms christoffelComplexPressure_uniform_directional_derivative
end AIMath.Markov
