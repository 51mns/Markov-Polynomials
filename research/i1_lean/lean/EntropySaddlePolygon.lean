import EntropyFiniteSaddle

namespace AIMath.Markov
open Set Filter
open scoped Topology RealInnerProductSpace

def normalizedSaddlePolygon (α ε : ℝ) : Set MarkovTiltSpace :=
  {z | 0 ≤ z 0 ∧ 0 ≤ z 1 ∧ z 0 + z 1 ≤ 1 + α - ε ∧
    -(α^2) + α*ε ≤ (1-α)*z 0 - α*z 1}

private theorem coord_le_norm (x : MarkovTiltSpace) (i : Fin 2) : |x i| ≤ ‖x‖ := by
  simpa [EuclideanSpace.inner_single_left] using
    (abs_real_inner_le_norm (EuclideanSpace.single i (1 : ℝ)) x)

/-- A strictly interior point for the limiting halfspaces contains an entire
uniform closed ball in the normalized finite polygons, even when the centers vary. -/
theorem normalizedSaddlePolygon_eventually_ball
    (α : ℝ) (a e : ℕ → ℝ) (z : MarkovTiltSpace) (c : ℕ → MarkovTiltSpace)
    (ha : Tendsto a atTop (𝓝 α)) (he : Tendsto e atTop (𝓝 0))
    (hc : Tendsto c atTop (𝓝 z))
    (haRange : ∀ n, 0 ≤ a n ∧ a n ≤ 1)
    (h0 : 0 < z 0) (h1 : 0 < z 1) (h2 : z 0 + z 1 < 1+α)
    (h3 : -(α^2) < (1-α)*z 0 - α*z 1) :
    ∃ r > 0, ∀ᶠ n in atTop,
      Metric.closedBall (c n) r ⊆ normalizedSaddlePolygon (a n) (e n) := by
  let m := min (min (z 0) (z 1)) (min (1+α-z 0-z 1) ((1-α)*z 0-α*z 1+α^2))
  have hm : 0 < m := by dsimp [m]; exact lt_min (lt_min h0 h1) (lt_min (by linarith) (by linarith))
  let r := m/4
  have hr : 0 < r := div_pos hm (by norm_num)
  have hm0 : m ≤ z 0 := (min_le_left ..).trans (min_le_left ..)
  have hm1 : m ≤ z 1 := (min_le_left ..).trans (min_le_right ..)
  have hm2 : m ≤ 1+α-z 0-z 1 := (min_le_right ..).trans (min_le_left ..)
  have hm3 : m ≤ (1-α)*z 0-α*z 1+α^2 := (min_le_right ..).trans (min_le_right ..)
  have hc0 : Tendsto (fun n => c n 0) atTop (𝓝 (z 0)) :=
    (PiLp.continuous_apply 2 ((fun _ : Fin 2 => ℝ)) 0).continuousAt.tendsto.comp hc
  have hc1 : Tendsto (fun n => c n 1) atTop (𝓝 (z 1)) :=
    (PiLp.continuous_apply 2 ((fun _ : Fin 2 => ℝ)) 1).continuousAt.tendsto.comp hc
  have ht2 : Tendsto (fun n => 1+a n-e n-c n 0-c n 1) atTop (𝓝 (1+α-z 0-z 1)) := by
    simpa using (((tendsto_const_nhds.add ha).sub he).sub hc0).sub hc1
  have ht3 : Tendsto (fun n => (1-a n)*c n 0-a n*c n 1+(a n)^2-a n*e n)
      atTop (𝓝 ((1-α)*z 0-α*z 1+α^2)) := by
    simpa using ((((tendsto_const_nhds.sub ha).mul hc0).sub (ha.mul hc1)).add (ha.pow 2)).sub (ha.mul he)
  refine ⟨r,hr,?_⟩
  filter_upwards [hc0.eventually_const_lt (show 2*r < z 0 by dsimp [r]; linarith),
    hc1.eventually_const_lt (show 2*r < z 1 by dsimp [r]; linarith),
    ht2.eventually_const_lt (show 2*r < 1+α-z 0-z 1 by dsimp [r]; linarith),
    ht3.eventually_const_lt (show 2*r < (1-α)*z 0-α*z 1+α^2 by dsimp [r]; linarith)]
    with n hn0 hn1 hn2 hn3
  intro y hy
  have hd : ‖y-c n‖ ≤ r := by simpa [Metric.mem_closedBall, dist_eq_norm] using hy
  have d0 : |y 0 - c n 0| ≤ r := (coord_le_norm (y-c n) 0).trans hd
  have d1 : |y 1 - c n 1| ≤ r := (coord_le_norm (y-c n) 1).trans hd
  obtain ⟨a0,a1⟩ := haRange n
  obtain ⟨d0l,d0u⟩ := abs_le.mp d0
  obtain ⟨d1l,d1u⟩ := abs_le.mp d1
  change 0 ≤ y 0 ∧ 0 ≤ y 1 ∧ y 0 + y 1 ≤ 1 + a n - e n ∧
    -(a n)^2 + a n*e n ≤ (1-a n)*y 0-a n*y 1
  have h4 : 0 ≤ (1-a n)*(y 0-c n 0+r) := mul_nonneg (by linarith) (by linarith)
  have h5 : 0 ≤ a n*(r-(y 1-c n 1)) := mul_nonneg a0 (by linarith)
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- Transport the uniform normalized polygon ball to actual path support
using the lower inclusion of the Newton polygon theorem. -/
theorem markovActual_support_eventually_ball
    (H : ℕ → List Bool) (b a e : ℕ → ℝ) (α : ℝ)
    (μ : ℕ → MarkovTiltSpace) (z : MarkovTiltSpace)
    (ha : Tendsto a atTop (𝓝 α)) (he : Tendsto e atTop (𝓝 0))
    (hc : Tendsto (fun n => (b n)⁻¹ • μ n) atTop (𝓝 z))
    (haRange : ∀ n, 0 ≤ a n ∧ a n ≤ 1)
    (hb : ∀ᶠ n in atTop, 0 < b n ∧ ((H n).length : ℝ) ≤ 2*b n)
    (hPoly : ∀ᶠ n in atTop, ∀ x : MarkovTiltSpace,
      (b n)⁻¹ • x ∈ normalizedSaddlePolygon (a n) (e n) →
      x ∈ convexHull ℝ (markovPathExponents (H n) ''
        (admissibleMarkovPaths (H n) : Set (Bool × SuffixChoice (H n)))))
    (h0 : 0 < z 0) (h1 : 0 < z 1) (h2 : z 0 + z 1 < 1+α)
    (h3 : -(α^2) < (1-α)*z 0 - α*z 1) :
    ∃ δ > 0, ∀ᶠ n in atTop,
      Metric.closedBall (μ n) (δ*((H n).length : ℝ)) ⊆
        convexHull ℝ (markovPathExponents (H n) ''
          (admissibleMarkovPaths (H n) : Set (Bool × SuffixChoice (H n)))) := by
  obtain ⟨r,hr,hR⟩ := normalizedSaddlePolygon_eventually_ball α a e z
    (fun n => (b n)⁻¹ • μ n) ha he hc haRange h0 h1 h2 h3
  refine ⟨r/2,by positivity,?_⟩
  filter_upwards [hR,hb,hPoly] with n hR' hB hP
  intro x hx
  apply hP
  apply hR'
  rw [Metric.mem_closedBall, dist_eq_norm, ← smul_sub, norm_smul, Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr hB.1)]
  rw [Metric.mem_closedBall, dist_eq_norm] at hx
  have hxr : ‖x-μ n‖ ≤ r*b n := hx.trans (by nlinarith [mul_le_mul_of_nonneg_left hB.2 (show 0 ≤ r/2 by positivity)])
  calc
    (b n)⁻¹ * ‖x-μ n‖ ≤ (b n)⁻¹ * (r*b n) :=
      mul_le_mul_of_nonneg_left hxr (inv_nonneg.mpr hB.1.le)
    _ = r := by field_simp [hB.1.ne']

#print axioms normalizedSaddlePolygon_eventually_ball
#print axioms markovActual_support_eventually_ball
end AIMath.Markov
