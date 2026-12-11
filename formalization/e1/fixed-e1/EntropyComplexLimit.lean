import EntropyComplexRegroup
import EntropyPressureCounts
import EntropyComplexEVW

namespace AIMath.Markov
open Filter Set
open scoped Topology BigOperators

private theorem uniformLimit_of_uniformCauchy_complete {X Y : Type*} [MetricSpace Y] [CompleteSpace Y]
    (S : Set X) (F : ℕ → X → Y) (hF : UniformCauchySeqOn F atTop S) (fallback : Y) :
    ∃ f : X → Y, TendstoUniformlyOn F f atTop S := by
  classical
  have hx (x : X) : x ∈ S → ∃ y, Tendsto (fun n => F n x) atTop (𝓝 y) := by
    intro hx
    apply cauchySeq_tendsto_of_complete
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N,hN⟩ := Metric.uniformCauchySeqOn_iff.mp hF ε hε
    exact ⟨N,fun m hm n hn => hN m hm n hn x hx⟩
  let f (x : X) := if h : x ∈ S then Classical.choose (hx x h) else fallback
  refine ⟨f,hF.tendstoUniformlyOn_of_tendsto ?_⟩
  intro x hxS
  simpa only [f,dif_pos hxS] using Classical.choose_spec (hx x hxS)

private theorem uniformCauchy_of_window_approximants_metric {X Y : Type*} [MetricSpace Y]
    (S : Set X) (F : ℕ → X → Y) (A : ℕ → ℕ → X → Y)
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

private theorem complexBlockWeighted_tendstoUniformly {X ι : Type*} [Fintype ι]
    (S : Set X) (counts : ℕ → ι → ℝ) (limits : ι → ℝ) (weight : ι → X → ℂ)
    (K : ℝ) (hK : 0 ≤ K) (hb : ∀ i x, x ∈ S → ‖weight i x‖ ≤ K)
    (hc : ∀ i, Tendsto (fun n => counts n i) atTop (𝓝 (limits i))) :
    TendstoUniformlyOn (fun n x => ∑ i, counts n i • weight i x)
      (fun x => ∑ i, limits i • weight i x) atTop S := by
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
  rw [dist_comm, dist_eq_norm, ← Finset.sum_sub_distrib]
  simp_rw [← sub_smul]
  calc
    _ ≤ ∑ i, ‖(counts n i - limits i) • weight i x‖ :=
      norm_sum_le _ _
    _ ≤ ∑ _i : ι, d * K := by
      apply Finset.sum_le_sum
      intro i _
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul (hn i).le (hb i x hx) (norm_nonneg _) hd.le
    _ = (Fintype.card ι : ℝ) * (d * K) := by simp [nsmul_eq_mul]
    _ ≤ L * (d * K) := mul_le_mul_of_nonneg_right (by dsimp [L]; linarith)
      (mul_nonneg hd.le hK)
    _ < ε := by
      have hprod : d * (L * (K+1)) = ε := (div_mul_cancel₀ _ (mul_pos hL hK').ne')
      nlinarith [mul_pos hL hd]

private theorem complexFixedWindow_tendstoUniformly_of_error {X : Type*} (S : Set X)
    (A B : ℕ → X → ℂ) (g : X → ℂ) (err : ℕ → ℝ)
    (hB : TendstoUniformlyOn B g atTop S) (hErr : Tendsto err atTop (𝓝 0))
    (hAB : ∀ n x, x ∈ S → ‖A n x - B n x‖ ≤ err n) :
    TendstoUniformlyOn A g atTop S := by
  rw [Metric.tendstoUniformlyOn_iff] at hB ⊢
  intro ε hε
  have h := (tendsto_order.1 hErr).2 (ε/2) (by positivity)
  filter_upwards [h, hB (ε/2) (by positivity)] with n hn hB' x hx
  have hD := hAB n x hx
  have hD' := hB' x hx
  rw [← dist_eq_norm, dist_comm (A n x) (B n x)] at hD
  linarith [dist_triangle (g x) (B n x) (A n x)]

noncomputable def complexPressureWindowLimit (α : ℝ) (R : ℕ) (p : ℂ × ℂ) : ℂ :=
  ∑ k : MarkovWindowKey R,
    (rotationCylinderLength (markovKeyPrefix k) (α/(α+1)) * (α+1)) • complexWindowKeyWeight p k

noncomputable def complexMarkovPressure (α : ℝ) (p : ℂ × ℂ) : ℂ :=
  limUnder atTop (fun R => complexPressureWindowLimit α R p)

noncomputable def complexNormalizedWordLog (H : ℕ → List Bool) (b : ℕ → ℝ)
    (n : ℕ) (p : ℂ × ℂ) : ℂ :=
  (b n)⁻¹ • complexLogIncrements p (H n) p.1

noncomputable def complexNormalizedWindow (H : ℕ → List Bool) (b : ℕ → ℝ)
    (R n : ℕ) (p : ℂ × ℂ) : ℂ :=
  (b n)⁻¹ • complexWindowLogSum p R [] (H n)

theorem complexFixedWindow_uniformly (a b : ℕ → ℕ)
    (hb : ∀ n, 0 < b n) (hcop : ∀ n, (a n).Coprime (b n))
    (hbInf : Tendsto (fun n => (b n : ℝ)) atTop atTop)
    {α : ℝ} (hα : 0 ≤ α) (h : Tendsto (fun n => (a n : ℝ)/(b n : ℝ)) atTop (𝓝 α))
    (M s D : ℝ) (hD : 0 ≤ D)
    (hBounds : ∀ p ∈ complexTiltBox M s, ∀ R,
      (∀ k : MarkovWindowKey R, ‖complexWindowKeyWeight p k‖ ≤ D) ∧
      (∀ H : List Bool, ‖complexWindowRemainder p R [] H‖ ≤ ((R : ℝ)+1)*D))
    (R : ℕ) :
    TendstoUniformlyOn (complexNormalizedWindow
        (fun n => (christoffelInternal (a n) (b n)).map Bool.not) (fun n => (b n : ℝ)) R)
      (complexPressureWindowLimit α R) atTop (complexTiltBox M s) := by
  let H n := (christoffelInternal (a n) (b n)).map Bool.not
  let B (n : ℕ) : ℝ := b n
  have hb₀ (n : ℕ) : 0 < B n := by dsimp [B]; exact_mod_cast hb n
  have hA := complexBlockWeighted_tendstoUniformly (complexTiltBox M s)
    (normalizedLateWindowCount H B R)
    (fun k => rotationCylinderLength (markovKeyPrefix k) (α/(α+1)) * (α+1))
    (fun k p => complexWindowKeyWeight p k) D hD (fun k p hp => (hBounds p hp R).1 k)
    (normalizedChristoffelWindowCount_tendsto a b hb hcop hbInf hα h R)
  change TendstoUniformlyOn (complexNormalizedWindow H B R)
    (complexPressureWindowLimit α R) atTop _
  apply complexFixedWindow_tendstoUniformly_of_error _ _ _ _ (fun n => ((R:ℝ)+1)*D/B n)
    hA (tendsto_const_nhds.div_atTop hbInf)
  intro n p hp
  unfold complexNormalizedWindow
  rw [complexWindowLogSum_eq_histogram, smul_add, Finset.smul_sum]
  simp only [normalizedLateWindowCount, div_eq_mul_inv, smul_smul, mul_comm (B n)⁻¹,
    add_sub_cancel_left]
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (hb₀ n).le), mul_comm _ (B n)⁻¹]
  exact mul_le_mul_of_nonneg_left ((hBounds p hp R).2 (H n)) (inv_nonneg.mpr (hb₀ n).le)

/-- Direct complex pressure convergence on a common closed neighborhood of
any fixed compact real tilt box. The limit is independent of the reduced
approximating sequence since the fixed-window cylinder limits are shared. -/
theorem christoffelComplexPressure_uniformly_canonical (M : ℝ) (hM : 0 ≤ M) :
    ∃ s : ℝ, 0 < s ∧ ∀ (a b : ℕ → ℕ), (∀ n, 0 < a n) → (∀ n, a n < b n) →
      (∀ n, (a n).Coprime (b n)) → Tendsto (fun n => (b n : ℝ)) atTop atTop →
      ∀ α : ℝ, 0 ≤ α → Tendsto (fun n => (a n : ℝ)/(b n : ℝ)) atTop (𝓝 α) →
      TendstoUniformlyOn (complexNormalizedWordLog
          (fun n => (christoffelInternal (a n) (b n)).map Bool.not) (fun n => (b n : ℝ)))
        (complexMarkovPressure α) atTop (complexTiltBox M s) := by
  obtain ⟨s₀,q,D₀,hs₀,hq₀,hq₁,hD₀,hReset⟩ := complexWindowLogSum_uniform_error M hM
  obtain ⟨s₁,D₁,hs₁,hD₁,hBound⟩ := complexWindow_uniform_bounds M hM
  let s := min s₀ s₁
  refine ⟨s,lt_min hs₀ hs₁,?_⟩
  intro a b ha hab hcop hbInf α hα h
  let H n := (christoffelInternal (a n) (b n)).map Bool.not
  let B (n : ℕ) : ℝ := b n
  have hb (n : ℕ) : 0 < b n := (ha n).trans (hab n)
  have hb' (n : ℕ) : 0 < B n := by dsimp [B]; exact_mod_cast hb n
  have hlen (n : ℕ) : ((H n).length : ℝ) ≤ 2 * B n := by
    have hm : (H n).length = a n + b n - 2 := by simp [H,christoffelInternal]
    have hin : (H n).length ≤ 2*b n := by rw [hm]; have := hab n; omega
    dsimp [B]
    exact_mod_cast hin
  let S := complexTiltBox M s
  have hFixed (R : ℕ) : TendstoUniformlyOn (complexNormalizedWindow H B R)
      (complexPressureWindowLimit α R) atTop S :=
    complexFixedWindow_uniformly a b hb hcop hbInf hα h M s D₁ hD₁
      (fun p hp => hBound p (complexTiltBox_mono (min_le_right _ _) hp)) R
  have hErr (R n : ℕ) (p : ℂ × ℂ) (hp : p ∈ S) :
      ‖complexNormalizedWordLog H B n p - complexNormalizedWindow H B R n p‖ ≤ 2*(q^R*D₀) := by
    obtain ⟨x,w,hx,hw,hp'⟩ := complexTiltBox_mono (min_le_left _ _) hp
    have he : ‖complexLogIncrements p (H n) p.1 - complexWindowLogSum p R [] (H n)‖ ≤
        ((H n).length : ℝ)*(q^R*D₀) :=
      hReset x w hx hw p hp' R [] (H n)
    unfold complexNormalizedWordLog complexNormalizedWindow
    rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (hb' n).le)]
    have hnn : 0 ≤ q^R*D₀ := by positivity
    calc
      _ ≤ (B n)⁻¹ * (((H n).length : ℝ)*(q^R*D₀)) :=
        mul_le_mul_of_nonneg_left he (inv_nonneg.mpr (hb' n).le)
      _ ≤ (B n)⁻¹ * ((2*B n)*(q^R*D₀)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hlen n) hnn)
          (inv_nonneg.mpr (hb' n).le)
      _ = _ := by field_simp [(hb' n).ne']
  have hz : Tendsto (fun R : ℕ => 2*(q^R*D₀)) atTop (𝓝 0) := by
    simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one hq₀.le hq₁).mul_const D₀).const_mul (2:ℝ)
  have hC : UniformCauchySeqOn (complexNormalizedWordLog H B) atTop S := by
    apply uniformCauchy_of_window_approximants_metric _ _ (complexNormalizedWindow H B)
      (fun R => (hFixed R).uniformCauchySeqOn)
    intro ε hε
    obtain ⟨R,hR⟩ := ((tendsto_order.1 hz).2 ε hε).exists
    refine ⟨R,?_⟩
    intro n p hp
    rw [dist_eq_norm]
    exact (hErr R n p hp).trans_lt hR
  obtain ⟨f,hf⟩ := uniformLimit_of_uniformCauchy_complete S _ hC 0
  apply hf.congr_right
  intro p hp
  have hfa := hf.tendsto_at hp
  have hclose (R : ℕ) : ‖f p - complexPressureWindowLimit α R p‖ ≤ 2*(q^R*D₀) :=
    le_of_tendsto ((hfa.sub ((hFixed R).tendsto_at hp)).norm)
      (Eventually.of_forall (fun n => hErr R n p hp))
  have hsub : Tendsto (fun R => complexPressureWindowLimit α R p - f p) atTop (𝓝 0) :=
    squeeze_zero_norm (fun R => by rw [norm_sub_rev]; exact hclose R) hz
  have hcanon : Tendsto (fun R => complexPressureWindowLimit α R p) atTop (𝓝 (f p)) := by
    simpa using hsub.add_const (f p)
  exact hcanon.limUnder_eq.symm

#print axioms complexFixedWindow_uniformly
#print axioms christoffelComplexPressure_uniformly_canonical
end AIMath.Markov
