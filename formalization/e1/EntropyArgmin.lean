import EntropyLimitConvex
import Mathlib.Topology.Order.Compact

namespace AIMath.Markov
open Filter Set I1
open scoped Topology

def saddleJensenGap (f : (ℝ × ℝ) → ℝ) (M K : ℝ) : Prop :=
  ∀ x ∈ pressureBox M, ∀ y ∈ pressureBox M,
    f ((1/2:ℝ) • x+(1/2:ℝ) • y) ≤ (f x+f y)/2-
      K*((y.1-x.1)^2+(y.2-x.2)^2)

private theorem pressureBox_compact (M : ℝ) : IsCompact (pressureBox M) := by
  have h : pressureBox M = Icc (-M) M ×ˢ Icc (-M) M := by
    ext p
    change (|p.1| ≤ M ∧ |p.2| ≤ M) ↔ _
    simp only [abs_le, Set.mem_prod, Set.mem_Icc]
  rw [h]
  exact isCompact_Icc.prod isCompact_Icc

private theorem pressureBox_midpoint {x y : ℝ × ℝ} {M : ℝ}
    (hx : x ∈ pressureBox M) (hy : y ∈ pressureBox M) :
    (1/2:ℝ) • x+(1/2:ℝ) • y ∈ pressureBox M := by
  have h (a b : ℝ) (ha : |a| ≤ M) (hb : |b| ≤ M) : |a/2+b/2| ≤ M := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_div,abs_div,abs_of_nonneg (by norm_num : (0:ℝ)≤2)]
    linarith
  exact ⟨by simpa [div_eq_mul_inv,mul_comm] using h _ _ hx.1 hy.1,
    by simpa [div_eq_mul_inv,mul_comm] using h _ _ hx.2 hy.2⟩

/-- Compact-uniform objective approximation plus a positive Jensen gap gives
convergence of every eventually minimizing bounded sequence. -/
theorem boundedMinimizers_tendsto_of_gap (F : ℕ → (ℝ × ℝ) → ℝ) (f : (ℝ × ℝ) → ℝ)
    (p : ℕ → ℝ × ℝ) (M K : ℝ) (hM : 0 ≤ M) (hK : 0 < K)
    (hC : ContinuousOn f (pressureBox M))
    (hU : TendstoUniformlyOn F f atTop (pressureBox M))
    (hgap : saddleJensenGap f M K)
    (hp : ∀ᶠ n in atTop, p n ∈ pressureBox M ∧ ∀ x ∈ pressureBox M, F n (p n) ≤ F n x) :
    ∃ x ∈ pressureBox M, (∀ y ∈ pressureBox M, f x ≤ f y) ∧ Tendsto p atTop (𝓝 x) := by
  have hne : (pressureBox M).Nonempty := ⟨(0,0),by constructor <;> simpa using hM⟩
  obtain ⟨x,hx,hxmin⟩ := (pressureBox_compact M).exists_isMinOn hne hC
  refine ⟨x,hx,hxmin,?_⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  rw [← Filter.eventually_atTop]
  rw [Metric.tendstoUniformlyOn_iff] at hU
  let r := K * ε^2/4
  have hr : 0 < r := by positivity
  filter_upwards [hp,hU r hr] with n hpn hUn
  obtain ⟨hpm,hmin⟩ := hpn
  have hnx := hUn x hx
  have hnp := hUn (p n) hpm
  rw [Real.dist_eq] at hnx hnp
  have hl : f (p n) < f x+2*r := by
    linarith [(abs_lt.mp hnx).1,(abs_lt.mp hnp).2,hmin x hx]
  have hm := hxmin (pressureBox_midpoint hx hpm)
  change f x ≤ f ((1/2:ℝ) • x+(1/2:ℝ) • p n) at hm
  have hg := hgap x hx (p n) hpm
  have hb : K*((((p n).1-x.1)^2)+(((p n).2-x.2)^2)) < r := by linarith
  have hlt : (((p n).1-x.1)^2)+(((p n).2-x.2)^2) < ε^2/4 := by
    apply (mul_lt_mul_iff_right₀ hK).mp
    exact hb.trans_le (by dsimp [r]; ring_nf; rfl)
  rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq]
  constructor
  · apply abs_lt.mpr
    constructor <;> nlinarith [sq_nonneg ((p n).2-x.2), sq_nonneg (((p n).1-x.1)+ε),
      sq_nonneg (((p n).1-x.1)-ε)]
  · apply abs_lt.mpr
    constructor <;> nlinarith [sq_nonneg ((p n).1-x.1), sq_nonneg (((p n).2-x.2)+ε),
      sq_nonneg (((p n).2-x.2)-ε)]

theorem uniqueGlobalMinimizer_of_box_gaps (f : (ℝ × ℝ) → ℝ)
    (hg : ∀ M ≥ 0, ∃ K > 0, saddleJensenGap f M K) {x y : ℝ × ℝ}
    (hx : ∀ p, f x ≤ f p) (hy : ∀ p, f y ≤ f p) : x = y := by
  let M := max (max |x.1| |x.2|) (max |y.1| |y.2|)
  have hM : 0 ≤ M := (abs_nonneg x.1).trans ((le_max_left _ _).trans (le_max_left _ _))
  obtain ⟨K,hK,hGap⟩ := hg M hM
  have hxm : x ∈ pressureBox M :=
    ⟨(le_max_left _ _).trans (le_max_left _ _),(le_max_right _ _).trans (le_max_left _ _)⟩
  have hym : y ∈ pressureBox M :=
    ⟨(le_max_left _ _).trans (le_max_right _ _),(le_max_right _ _).trans (le_max_right _ _)⟩
  have h0 := hGap x hxm y hym
  have h1 := hx ((1/2:ℝ) • x+(1/2:ℝ) • y)
  have h2 := le_antisymm (hx y) (hy x)
  have h3 : K*((y.1-x.1)^2+(y.2-x.2)^2) ≤ 0 := by linarith
  have h4 : (y.1-x.1)^2+(y.2-x.2)^2 ≤ 0 := nonpos_of_mul_nonpos_right
    (by simpa [mul_comm] using h3) hK
  ext <;> nlinarith [sq_nonneg (y.1-x.1),sq_nonneg (y.2-x.2)]

/-- Positive finite curvature makes the tilted finite pressure minimizer
unique as soon as there is at least one complete three-letter block. -/
theorem finiteTilt_minimizer_unique (H : List Bool) (hL : 3 ≤ H.length)
    (z : ℝ × ℝ) (B : ℝ) (hB : 0 < B) {x y : ℝ × ℝ}
    (hx : ∀ p : ℝ × ℝ, Real.log (wordZ H x.1 x.2)/B - (x.1*z.1+x.2*z.2) ≤
      Real.log (wordZ H p.1 p.2)/B - (p.1*z.1+p.2*z.2))
    (hy : ∀ p : ℝ × ℝ, Real.log (wordZ H y.1 y.2)/B - (y.1*z.1+y.2*z.2) ≤
      Real.log (wordZ H p.1 p.2)/B - (p.1*z.1+p.2*z.2)) :
    x = y := by
  let f := fun p : ℝ × ℝ => Real.log (wordZ H p.1 p.2)/B - (p.1*z.1+p.2*z.2)
  apply uniqueGlobalMinimizer_of_box_gaps f _ hx hy
  intro M hM
  let K := boxCurvature M*((H.length/3:ℕ):ℝ)/(8*B)
  have hL' : 0 < H.length/3 := by omega
  have hL'' : 0 < ((H.length/3:ℕ):ℝ) := by exact_mod_cast hL'
  have hK : 0 < K := by dsimp [K]; have := boxCurvature_pos M; positivity
  refine ⟨K,hK,?_⟩
  intro u hu v hv
  have hh := finitePressureBox_jensen H M hM u v hu hv (1/2) (1/2)
    (by norm_num) (by norm_num) (by norm_num)
  dsimp only at hh
  have hp := div_le_div_of_nonneg_right hh hB.le
  dsimp [f,K]
  convert sub_le_sub_right hp (((1/2)*u.1+(1/2)*v.1)*z.1+((1/2)*u.2+(1/2)*v.2)*z.2) using 1
  ring

#print axioms finiteTilt_minimizer_unique
#print axioms boundedMinimizers_tendsto_of_gap
#print axioms uniqueGlobalMinimizer_of_box_gaps
end AIMath.Markov
