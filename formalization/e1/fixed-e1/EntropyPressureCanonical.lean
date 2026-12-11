import EntropyPressureCounts

namespace AIMath.Markov
open Filter Set
open scoped BigOperators Topology

noncomputable def realPressureWindowLimit (α : ℝ) (R : ℕ) (p : ℝ × ℝ) : ℝ :=
  ∑ k : MarkovWindowKey R,
    (rotationCylinderLength (markovKeyPrefix k) (α/(α+1)) * (α+1)) *
      markovWindowKeyWeight (Real.exp p.1) (Real.exp p.2) k

/-- The shared real-pressure function is chosen from the sequence of finite-window
limits; it is independent of which rational approximants are used. -/
noncomputable def realMarkovPressure (α : ℝ) (p : ℝ × ℝ) : ℝ :=
  limUnder atTop (fun R => realPressureWindowLimit α R p)

private theorem normalizedChristoffelWindow_uniformly (a b : ℕ → ℕ)
    (hb : ∀ n, 0 < b n) (hcop : ∀ n, (a n).Coprime (b n))
    (hbInf : Tendsto (fun n => (b n : ℝ)) atTop atTop)
    {α : ℝ} (hα : 0 ≤ α) (h : Tendsto (fun n => (a n : ℝ)/(b n : ℝ)) atTop (𝓝 α))
    (M : ℝ) (hM : 0 ≤ M) (R : ℕ) :
    TendstoUniformlyOn (normalizedEntropyWindow
      (fun n => (christoffelInternal (a n) (b n)).map Bool.not) (fun n => (b n : ℝ)) R)
      (realPressureWindowLimit α R) atTop (pressureBox M) := by
  let H n := (christoffelInternal (a n) (b n)).map Bool.not
  let b' (n : ℕ) := (b n : ℝ)
  have hb' (n : ℕ) : 0 < b' n := by dsimp [b']; exact_mod_cast hb n
  obtain ⟨D,E,hD,_,hBox⟩ := markovBox_window_bounds M hM
  have hw (k : MarkovWindowKey R) (p : ℝ × ℝ) (hp : p ∈ pressureBox M) :=
    (hBox p hp R).1 k
  have hB := finiteBlockWeighted_tendstoUniformly (pressureBox M)
    (normalizedLateWindowCount H b' R)
    (fun k => rotationCylinderLength (markovKeyPrefix k) (α/(α+1)) * (α+1))
    (fun k p => markovWindowKeyWeight (Real.exp p.1) (Real.exp p.2) k) D hD hw
    (normalizedChristoffelWindowCount_tendsto a b hb hcop hbInf hα h R)
  apply fixedWindow_tendstoUniformly_of_error _ _ _ _ (fun n => ((R : ℝ)*D+E)/b' n)
    hB (tendsto_const_nhds.div_atTop hbInf)
  intro n p hp
  change |normalizedEntropyWindow H b' R n p -
    ∑ k, normalizedLateWindowCount H b' R n k *
      markovWindowKeyWeight (Real.exp p.1) (Real.exp p.2) k| ≤ _
  rw [normalizedEntropyWindow, markovWindowLogSum_eq_histogram, add_div]
  simp only [normalizedLateWindowCount, div_eq_mul_inv, Finset.sum_mul,
    mul_right_comm _ (b' n)⁻¹, add_sub_cancel_left]
  rw [← div_eq_mul_inv, abs_div, abs_of_pos (hb' n)]
  exact div_le_div_of_nonneg_right ((hBox p hp R).2 (H n)) (hb' n).le

/-- The real part of the pressure convergence claim in Proposition 4:
one and the same real function, depending on α alone, works for every reduced
approximating sequence and every compact real box. No analytic claim yet. -/
theorem evwRealPressure_uniformly_canonical (a b : ℕ → ℕ) (turns : ℕ → List Bool)
    (ha : ∀ n, 0 < a n) (hab : ∀ n, a n < b n)
    (hcop : ∀ n, (a n).Coprime (b n))
    (hlab : ∀ n, fareyLabel (0,1) (1,2) (turns n) = (a n, a n + b n))
    (hbInf : Tendsto (fun n => (b n : ℝ)) atTop atTop)
    {α : ℝ} (hα : 0 ≤ α) (h : Tendsto (fun n => (a n : ℝ)/(b n : ℝ)) atTop (𝓝 α))
    (M : ℝ) (hM : 0 ≤ M) :
    TendstoUniformlyOn
      (fun n p => Real.log (evwNumerator (Real.exp p.1) 1 (Real.exp p.2) (turns n)) /
        (b n : ℝ)) (realMarkovPressure α) atTop (pressureBox M) := by
  let F (n : ℕ) (p : ℝ × ℝ) := Real.log (evwNumerator (Real.exp p.1) 1
    (Real.exp p.2) (turns n)) / (b n : ℝ)
  let H (n : ℕ) := (christoffelInternal (a n) (b n)).map Bool.not
  let B (n : ℕ) : ℝ := b n
  obtain ⟨f, hf⟩ := evwRealPressure_uniformLimit a b turns ha hab hcop hlab hbInf hα h M hM
  change TendstoUniformlyOn F f atTop _ at hf
  change TendstoUniformlyOn F (realMarkovPressure α) atTop _
  have hsame : ∀ p ∈ pressureBox M, f p = realMarkovPressure α p := by
    intro p hp
    have hb (n : ℕ) : 0 < b n := (ha n).trans (hab n)
    have hb' (n : ℕ) : 0 < B n := by dsimp [B]; exact_mod_cast hb n
    have hfa := hf.tendsto_at hp
    obtain ⟨q,C,hq₀,hq₁,hC,hErr⟩ := evwLogPartition_uniform_box M hM
    have hpc : |p.1| ≤ M ∧ |p.2| ≤ M := hp
    have hbound (R : ℕ) :
        |f p - realPressureWindowLimit α R p| ≤ 2 * (q^R*C) := by
      have hA := (normalizedChristoffelWindow_uniformly a b hb hcop hbInf hα h M hM R).tendsto_at hp
      have hT := ((hfa.sub hA).abs)
      refine le_of_tendsto hT (Eventually.of_forall ?_)
      intro n
      have he := hErr p.1 p.2 hpc.1 hpc.2 R (ha n) (hb n) (turns n) (hlab n)
      have hL : (↑(a n + b n - 2 : ℕ) : ℝ) ≤ 2 * B n := by
        have hh : a n + b n - 2 ≤ 2 * b n := by have := hab n; omega
        dsimp [B]
        exact_mod_cast hh
      change |F n p - normalizedEntropyWindow H B R n p| ≤ _
      unfold F
      rw [normalizedEntropyWindow, ← sub_div, abs_div, abs_of_pos (hb' n)]
      apply (div_le_iff₀ (hb' n)).mpr
      exact he.trans ((mul_le_mul_of_nonneg_right hL (by positivity)).trans_eq (by ring))
    have hzero : Tendsto (fun R : ℕ => 2 * (q^R*C)) atTop (𝓝 0) := by
      simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one hq₀.le hq₁).mul_const C).const_mul (2 : ℝ)
    have hsub : Tendsto (fun R => realPressureWindowLimit α R p - f p) atTop (𝓝 0) :=
      squeeze_zero_norm (fun R => by rw [Real.norm_eq_abs, abs_sub_comm]; exact hbound R) hzero
    have hreal : Tendsto (fun R => realPressureWindowLimit α R p) atTop (𝓝 (f p)) := by
      simpa using hsub.add_const (f p)
    exact hreal.limUnder_eq.symm
  apply hf.congr_right
  exact hsame

/-- Every compact real parameter set is contained in one of the same boxes. -/
theorem evwRealPressure_uniformly_on_compact (a b : ℕ → ℕ) (turns : ℕ → List Bool)
    (ha : ∀ n, 0 < a n) (hab : ∀ n, a n < b n)
    (hcop : ∀ n, (a n).Coprime (b n))
    (hlab : ∀ n, fareyLabel (0,1) (1,2) (turns n) = (a n, a n + b n))
    (hbInf : Tendsto (fun n => (b n : ℝ)) atTop atTop)
    {α : ℝ} (hα : 0 ≤ α) (h : Tendsto (fun n => (a n : ℝ)/(b n : ℝ)) atTop (𝓝 α))
    (S : Set (ℝ × ℝ)) (hS : IsCompact S) :
    TendstoUniformlyOn
      (fun n p => Real.log (evwNumerator (Real.exp p.1) 1 (Real.exp p.2) (turns n)) /
        (b n : ℝ)) (realMarkovPressure α) atTop S := by
  obtain ⟨r,hr⟩ := hS.isBounded.subset_closedBall 0
  let M := max 0 r
  have hM : 0 ≤ M := le_max_left _ _
  have hsub : S ⊆ pressureBox M := by
    intro p hp
    have hh : ‖p‖ ≤ r := by simpa using hr hp
    exact ⟨(Real.norm_eq_abs p.1) ▸ ((norm_fst_le p).trans (hh.trans (le_max_right _ _))),
      (Real.norm_eq_abs p.2) ▸ ((norm_snd_le p).trans (hh.trans (le_max_right _ _)))⟩
  exact (evwRealPressure_uniformly_canonical a b turns ha hab hcop hlab hbInf hα h M hM).mono hsub

#print axioms evwRealPressure_uniformly_canonical
#print axioms evwRealPressure_uniformly_on_compact
end AIMath.Markov
