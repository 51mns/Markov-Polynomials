import EntropyPressure

namespace AIMath.Markov

/-- The finite-window approximation is uniform in the word and the entire compact
real tilt box, with one geometric factor independent of the tilt and word length. -/
theorem entropyWordLogPartition_uniform_box (M : ℝ) (hM : 0 ≤ M) :
    ∃ q C : ℝ, 0 < q ∧ q < 1 ∧ 0 ≤ C ∧
      ∀ sx sy : ℝ, |sx| ≤ M → |sy| ≤ M → ∀ (R : ℕ) (H : List Bool),
      |Real.log (entropyPartition Finset.univ (fullPathWeight H) (fullPathI H) (fullPathK H)
        sx sy) - markovWindowLogSum (Real.exp sx) (Real.exp sy) sx R [] H| ≤
        (H.length : ℝ) * (q ^ R * C) := by
  let lo := Real.exp (-M)
  let hi := 1 + 2 * Real.exp M
  let q := hi / (lo + hi)
  let C := Real.log (hi / lo)
  have hlo : 0 < lo := Real.exp_pos _
  have hhi : 0 < hi := by dsimp [hi]; linarith [Real.exp_pos M]
  have hC : M ≤ C := by
    have hhi1 : 1 ≤ hi := by dsimp [hi]; linarith [Real.exp_pos M]
    have hlog := Real.log_nonneg hhi1
    dsimp [C, lo]
    rw [Real.log_div hhi.ne' (Real.exp_pos _).ne', Real.log_exp]
    linarith
  refine ⟨q, C, by dsimp [q]; positivity, markovContractionFactor_lt_one hlo hhi,
    hM.trans hC, ?_⟩
  intro sx sy hsx hsy R H
  have h1 : lo ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hx : lo ≤ Real.exp sx := Real.exp_le_exp.mpr (abs_le.mp hsx).1
  have hx' : Real.exp sx ≤ Real.exp M := Real.exp_le_exp.mpr (abs_le.mp hsx).2
  have hy' : Real.exp sy ≤ Real.exp M := Real.exp_le_exp.mpr (abs_le.mp hsy).2
  have he := Real.exp_pos M
  exact entropyWordLogPartition_window_error hlo hx h1 (by dsimp [hi]; linarith)
    (by dsimp [hi]; linarith) (le_refl C) (hsx.trans hC) R H

#print axioms entropyWordLogPartition_uniform_box
end AIMath.Markov
