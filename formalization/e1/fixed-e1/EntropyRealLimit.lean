import EntropyPressureBox
import Mathlib.Topology.MetricSpace.Cauchy

namespace AIMath.Markov
open Filter Set
open scoped Topology

/-- Quantitative fixed-window transfer of uniformly Cauchy behavior. The window and
the sequence index are deliberately independent: only after choosing a fixed window
does one invoke convergence of its normalized block counts. -/
theorem uniformCauchy_of_window_approximants {X : Type*} (S : Set X)
    (F : ℕ → X → ℝ) (A : ℕ → ℕ → X → ℝ)
    (hA : ∀ R, UniformCauchySeqOn (A R) atTop S)
    (hErr : ∀ ε > 0, ∃ R, ∀ n x, x ∈ S → dist (F n x) (A R n x) < ε) :
    UniformCauchySeqOn F atTop S := by
  rw [Metric.uniformCauchySeqOn_iff]
  intro ε hε
  obtain ⟨R,hR⟩ := hErr (ε/3) (by positivity)
  obtain ⟨N,hN⟩ := Metric.uniformCauchySeqOn_iff.mp (hA R) (ε/3) (by positivity)
  refine ⟨N,?_⟩
  intro m hm n hn x hx
  have h₁ := hR m x hx
  have h₂ := hN m hm n hn x hx
  have h₃ := hR n x hx
  have h₄ := dist_triangle (F m x) (A R m x) (F n x)
  have h₅ := dist_triangle (A R m x) (A R n x) (F n x)
  rw [dist_comm (A R n x) (F n x)] at h₅
  linarith

theorem uniformLimit_of_uniformCauchy_real {X : Type*} (S : Set X)
    (F : ℕ → X → ℝ) (hF : UniformCauchySeqOn F atTop S) :
    ∃ f : X → ℝ, TendstoUniformlyOn F f atTop S := by
  classical
  have hx (x : X) : x ∈ S → ∃ y, Tendsto (fun n => F n x) atTop (𝓝 y) := by
    intro hx
    apply cauchySeq_tendsto_of_complete
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N,hN⟩ := Metric.uniformCauchySeqOn_iff.mp hF ε hε
    exact ⟨N,fun m hm n hn => hN m hm n hn x hx⟩
  let f (x : X) := if h : x ∈ S then Classical.choose (hx x h) else 0
  refine ⟨f,hF.tendstoUniformlyOn_of_tendsto ?_⟩
  intro x hxS
  simpa only [f,dif_pos hxS] using Classical.choose_spec (hx x hxS)

def pressureBox (M : ℝ) : Set (ℝ × ℝ) := {p | |p.1| ≤ M ∧ |p.2| ≤ M}

noncomputable def normalizedEntropyPressure (H : ℕ → List Bool) (b : ℕ → ℝ)
    (n : ℕ) (p : ℝ × ℝ) : ℝ :=
  let W := H n
  Real.log (entropyPartition Finset.univ (fullPathWeight W) (fullPathI W) (fullPathK W)
    p.1 p.2) / b n

noncomputable def normalizedEntropyWindow (H : ℕ → List Bool) (b : ℕ → ℝ)
    (R n : ℕ) (p : ℝ × ℝ) : ℝ :=
  markovWindowLogSum (Real.exp p.1) (Real.exp p.2) p.1 R [] (H n) / b n

/-- For denominator-normalized words with bounded length/denominator, the uniform
real pressure limit follows once each fixed-window approximant is uniformly
Cauchy on the box. This conclusion uses the proved finite-word bound. -/
theorem normalizedEntropyPressure_uniformLimit (H : ℕ → List Bool) (b : ℕ → ℝ)
    (M K : ℝ) (hM : 0 ≤ M)
    (hb : ∀ n, 0 < b n) (hHK : ∀ n, ((H n).length : ℝ) / b n ≤ K)
    (hwindow : ∀ R, UniformCauchySeqOn (normalizedEntropyWindow H b R) atTop (pressureBox M)) :
    ∃ f, TendstoUniformlyOn (normalizedEntropyPressure H b) f atTop (pressureBox M) := by
  apply uniformLimit_of_uniformCauchy_real
  apply uniformCauchy_of_window_approximants _ _ _ hwindow
  intro ε hε
  obtain ⟨q,C,hq₀,hq₁,hC,hErr⟩ := entropyWordLogPartition_uniform_box M hM
  have hzero : Tendsto (fun R : ℕ => K * (q^R * C)) atTop (𝓝 0) := by
    have hq := (tendsto_pow_atTop_nhds_zero_of_lt_one hq₀.le hq₁).mul_const C
    have h := hq.const_mul K
    simpa using h
  have hEventually := (tendsto_order.1 hzero).2 ε hε
  obtain ⟨R,hR⟩ := hEventually.exists
  refine ⟨R,?_⟩
  intro n p hp
  change |p.1| ≤ M ∧ |p.2| ≤ M at hp
  rw [Real.dist_eq, normalizedEntropyPressure, normalizedEntropyWindow, ← sub_div,
    abs_div, abs_of_pos (hb n)]
  have h := div_le_div_of_nonneg_right (hErr p.1 p.2 hp.1 hp.2 R (H n)) (hb n).le
  calc
    _ ≤ ((H n).length : ℝ) * (q^R*C) / b n := h
    _ = ((H n).length : ℝ) / b n * (q^R*C) := by ring
    _ ≤ K * (q^R*C) := mul_le_mul_of_nonneg_right (hHK n) (by positivity)
    _ < ε := hR

open scoped BigOperators

/-- Scalar convergence of finitely many normalized block counts is enough for
uniform convergence of their weighted sum, for bounded weights on the tilt box. -/
theorem finiteBlockWeighted_tendstoUniformly {X ι : Type*} [Fintype ι]
    (S : Set X) (counts : ℕ → ι → ℝ) (limits : ι → ℝ) (weight : ι → X → ℝ)
    (K : ℝ) (hK : 0 ≤ K) (hb : ∀ i x, x ∈ S → |weight i x| ≤ K)
    (hc : ∀ i, Tendsto (fun n => counts n i) atTop (𝓝 (limits i))) :
    TendstoUniformlyOn (fun n x => ∑ i, counts n i * weight i x)
      (fun x => ∑ i, limits i * weight i x) atTop S := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  let L : ℝ := (Fintype.card ι : ℝ) + 1
  let d := ε / (L * (K + 1))
  have hL : 0 < L := by dsimp [L]; positivity
  have hK' : 0 < K + 1 := by positivity
  have hd : 0 < d := div_pos hε (mul_pos hL hK')
  have hAll : ∀ᶠ n in atTop, ∀ i : ι, |counts n i - limits i| < d := by
    classical
    apply Filter.eventually_all.2
    intro i
    exact (Metric.tendsto_nhds.1 (hc i)) d hd |>.mono
      (fun n h => (Real.dist_eq _ _) ▸ h)
  filter_upwards [hAll] with n hn x hx
  rw [Real.dist_eq, abs_sub_comm, ← Finset.sum_sub_distrib]
  simp_rw [← sub_mul]
  calc
    _ ≤ ∑ i, |(counts n i - limits i) * weight i x| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : ι, d * K := by
      apply Finset.sum_le_sum
      intro i _
      rw [abs_mul]
      exact mul_le_mul (hn i).le (hb i x hx) (abs_nonneg _) hd.le
    _ = (Fintype.card ι : ℝ) * (d * K) := by simp [nsmul_eq_mul]
    _ ≤ L * (d * K) := mul_le_mul_of_nonneg_right (by dsimp [L]; linarith)
      (mul_nonneg hd.le hK)
    _ < ε := by
      have hprod : d * (L * (K+1)) = ε := (div_mul_cancel₀ _ (mul_pos hL hK').ne')
      nlinarith [mul_pos hL hd]

/-- A uniformly vanishing end correction does not change the fixed-window limit. -/
theorem fixedWindow_tendstoUniformly_of_error {X : Type*} (S : Set X)
    (A B : ℕ → X → ℝ) (g : X → ℝ) (err : ℕ → ℝ)
    (hB : TendstoUniformlyOn B g atTop S) (hErr : Tendsto err atTop (𝓝 0))
    (hAB : ∀ n x, x ∈ S → |A n x - B n x| ≤ err n) :
    TendstoUniformlyOn A g atTop S := by
  rw [Metric.tendstoUniformlyOn_iff] at hB ⊢
  intro ε hε
  have h := (tendsto_order.1 hErr).2 (ε/2) (by positivity)
  filter_upwards [h, hB (ε/2) (by positivity)] with n hn hB' x hx
  have hD := hAB n x hx
  have hD' := hB' x hx
  rw [← Real.dist_eq, dist_comm (A n x) (B n x)] at hD
  linarith [dist_triangle (g x) (B n x) (A n x)]

/-- Remaining combinatorial input is explicit: the normalized reset approximant
must be represented, up to a uniformly vanishing boundary error, by a finite
weighted sum of counts converging for each window. -/
theorem normalizedPressure_uniformLimit_of_block_frequencies
    (H : ℕ → List Bool) (b : ℕ → ℝ)
    (M K : ℝ) (hM : 0 ≤ M) (hb : ∀ n, 0 < b n)
    (hHK : ∀ n, ((H n).length : ℝ) / b n ≤ K)
    (ι : ℕ → Type*) [∀ R, Fintype (ι R)]
    (counts : ∀ R, ℕ → ι R → ℝ) (limits : ∀ R, ι R → ℝ)
    (weight : ∀ R, ι R → (ℝ × ℝ) → ℝ) (bound : ℕ → ℝ)
    (err : ℕ → ℕ → ℝ) (hbound : ∀ R, 0 ≤ bound R)
    (hw : ∀ R i p, p ∈ pressureBox M → |weight R i p| ≤ bound R)
    (hc : ∀ R i, Tendsto (fun n => counts R n i) atTop (𝓝 (limits R i)))
    (herr : ∀ R, Tendsto (err R) atTop (𝓝 0))
    (hregroup : ∀ R n p, p ∈ pressureBox M →
      |normalizedEntropyWindow H b R n p -
        ∑ i, counts R n i * weight R i p| ≤ err R n) :
    ∃ f, TendstoUniformlyOn (normalizedEntropyPressure H b) f atTop (pressureBox M) := by
  apply normalizedEntropyPressure_uniformLimit H b M K hM hb hHK
  intro R
  have h := finiteBlockWeighted_tendstoUniformly (pressureBox M) (counts R) (limits R)
    (weight R) (bound R) (hbound R) (hw R) (hc R)
  exact (fixedWindow_tendstoUniformly_of_error _ _ _ _ _ h (herr R) (hregroup R)).uniformCauchySeqOn

#print axioms uniformCauchy_of_window_approximants
#print axioms uniformLimit_of_uniformCauchy_real
#print axioms normalizedEntropyPressure_uniformLimit
#print axioms finiteBlockWeighted_tendstoUniformly
#print axioms fixedWindow_tendstoUniformly_of_error
#print axioms normalizedPressure_uniformLimit_of_block_frequencies
end AIMath.Markov
