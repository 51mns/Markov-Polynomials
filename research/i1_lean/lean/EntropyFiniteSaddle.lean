import EntropyPressure
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Convex.Hull
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Topology.Order.Compact

namespace AIMath.Markov

open Set Filter
open scoped RealInnerProductSpace Topology BigOperators

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

noncomputable def finiteSaddlePartition (paths : Finset ι) (Y : ι → E) (τ : E) : ℝ :=
  ∑ i ∈ paths, Real.exp ⟪τ,Y i⟫

noncomputable def finiteSaddleObjective (paths : Finset ι) (Y : ι → E) (μ τ : E) : ℝ :=
  Real.log (finiteSaddlePartition paths Y τ) - ⟪τ,μ⟫

theorem finiteSaddlePartition_pos (paths : Finset ι) (hpaths : paths.Nonempty) (Y : ι → E)
    (τ : E) : 0 < finiteSaddlePartition paths Y τ :=
  Finset.sum_pos (fun _ _ => Real.exp_pos _) hpaths

theorem finiteSaddleObjective_continuous (paths : Finset ι) (hpaths : paths.Nonempty)
    (Y : ι → E) (μ : E) : Continuous (finiteSaddleObjective paths Y μ) := by
  have h : Continuous (finiteSaddlePartition paths Y) := by
    unfold finiteSaddlePartition
    exact continuous_finset_sum _ (fun i _ => Real.continuous_exp.comp (continuous_id.inner continuous_const))
  exact (h.log (fun τ => (finiteSaddlePartition_pos paths hpaths Y τ).ne')).sub
    (continuous_id.inner continuous_const)

/-- Every support point contributes a term of weight at least one, by using one
summand for each admissible path. Multiplicities appear as repeated exponents. -/
theorem finiteSaddleObjective_ge_term (paths : Finset ι) (Y : ι → E) (μ τ : E)
    (i : ι) (hi : i ∈ paths) : ⟪τ,Y i⟫ - ⟪τ,μ⟫ ≤ finiteSaddleObjective paths Y μ τ := by
  unfold finiteSaddleObjective
  apply sub_le_sub_right _ _
  rw [← Real.log_exp ⟪τ,Y i⟫]
  apply Real.log_le_log (Real.exp_pos _)
  exact Finset.single_le_sum (f := fun j => Real.exp ⟪τ,Y j⟫) (fun _ _ => (Real.exp_pos _).le) hi

/-- Interior ball in the convex exponent support gives quantitative coercivity
of the tilted log partition, with no support-saturation assumption. -/
theorem finiteSaddleObjective_coercive (paths : Finset ι) (Y : ι → E) (μ : E) (δ : ℝ)
    (hδ : 0 ≤ δ) (hBall : Metric.closedBall μ δ ⊆ convexHull ℝ (Y '' (paths : Set ι)))
    (τ : E) : δ * ‖τ‖ ≤ finiteSaddleObjective paths Y μ τ := by
  let W := {y : E | ⟪τ,y⟫ - ⟪τ,μ⟫ ≤ finiteSaddleObjective paths Y μ τ}
  have hW : Convex ℝ W := by
    have he : W = {y : E | (innerₗ E τ) y ≤ finiteSaddleObjective paths Y μ τ + ⟪τ,μ⟫} := by
      ext y
      change (⟪τ,y⟫ - ⟪τ,μ⟫ ≤ finiteSaddleObjective paths Y μ τ) ↔
        (⟪τ,y⟫ ≤ finiteSaddleObjective paths Y μ τ + ⟪τ,μ⟫)
      exact sub_le_iff_le_add
    rw [he]
    exact convex_halfSpace_le (innerₗ E τ).isLinear _
  have hs : Y '' (paths : Set ι) ⊆ W := by
    rintro y ⟨i,hi,rfl⟩
    exact finiteSaddleObjective_ge_term paths Y μ τ i hi
  have hsub := hBall.trans (convexHull_min hs hW)
  by_cases hτ : τ = 0
  · subst τ
    have hm : μ ∈ W := hsub (Metric.mem_closedBall_self hδ)
    simpa [W] using hm
  · let u := μ + (δ/‖τ‖) • τ
    have hnorm : 0 < ‖τ‖ := norm_pos_iff.mpr hτ
    have hu : u ∈ Metric.closedBall μ δ := by
      rw [Metric.mem_closedBall, dist_eq_norm]
      have he : u-μ = (δ/‖τ‖) • τ := by simp [u]
      rw [he, norm_smul, Real.norm_eq_abs, abs_of_nonneg (div_nonneg hδ hnorm.le),
        div_mul_cancel₀ _ hnorm.ne']
    have hm := hsub hu
    change ⟪τ,u⟫ - ⟪τ,μ⟫ ≤ _ at hm
    have he : ⟪τ,u⟫ - ⟪τ,μ⟫ = δ*‖τ‖ := by
      dsimp [u]
      rw [inner_add_right, real_inner_smul_right, add_sub_cancel_left, real_inner_self_eq_norm_sq]
      field_simp [hnorm.ne']
    rwa [he] at hm

/-- A finite saddle exists and stays in a quantitatively bounded real tilt
ball before invoking any asymptotic or local-limit theorem. -/
theorem finiteSaddle_exists_bounded [ProperSpace E]
    (paths : Finset ι) (hpaths : paths.Nonempty) (Y : ι → E) (μ : E)
    (δ B : ℝ) (hδ : 0 < δ)
    (hBall : Metric.closedBall μ δ ⊆ convexHull ℝ (Y '' (paths : Set ι)))
    (hB : finiteSaddleObjective paths Y μ 0 ≤ B) :
    ∃ τ : E, ‖τ‖ ≤ B/δ ∧ (∀ v, finiteSaddleObjective paths Y μ τ ≤
      finiteSaddleObjective paths Y μ v) ∧ fderiv ℝ (finiteSaddleObjective paths Y μ) τ = 0 := by
  let F := finiteSaddleObjective paths Y μ
  have hcont : Continuous F := finiteSaddleObjective_continuous paths hpaths Y μ
  have hCo (v : E) : δ*‖v‖ ≤ F v := finiteSaddleObjective_coercive paths Y μ δ hδ.le hBall v
  have hB₀ : 0 ≤ B := by
    have hz := hCo 0
    simp at hz
    exact hz.trans hB
  let r := B/δ+1
  have hr : 0 ≤ r := by dsimp [r]; positivity
  obtain ⟨τ,hτ,hMin⟩ := (isCompact_closedBall (0 : E) r).exists_isMinOn
    ⟨0, Metric.mem_closedBall_self hr⟩ hcont.continuousOn
  have hGlob (v : E) : F τ ≤ F v := by
    by_cases hv : v ∈ Metric.closedBall (0 : E) r
    · exact hMin hv
    · have hn : r < ‖v‖ := by simpa [Metric.mem_closedBall,not_le] using hv
      have hmul := mul_lt_mul_of_pos_left hn hδ
      have he : δ*r = B+δ := by dsimp [r]; field_simp
      rw [he] at hmul
      exact (hMin (Metric.mem_closedBall_self hr)).trans
        (hB.trans (by linarith [hCo v]))
  refine ⟨τ, (le_div_iff₀ hδ).mpr ?_,hGlob,?_⟩
  · linarith [hCo τ, (hGlob 0).trans hB]
  · exact (show IsLocalMin F τ from Eventually.of_forall hGlob).fderiv_eq_zero

abbrev MarkovTiltSpace := EuclideanSpace ℝ (Fin 2)

noncomputable def admissibleMarkovPaths (H : List Bool) : Finset (Bool × SuffixChoice H) :=
  Finset.univ.filter (fun p => suffixAllowed H p.1 p.2)

noncomputable def markovPathExponents (H : List Bool) (p : Bool × SuffixChoice H) :
    MarkovTiltSpace :=
  WithLp.toLp 2 ![(fullPathI H p : ℝ),(fullPathK H p : ℝ)]

theorem markovSaddlePartition_eq_word (H : List Bool) (τ : MarkovTiltSpace) :
    finiteSaddlePartition (admissibleMarkovPaths H) (markovPathExponents H) τ =
      entropyPartition Finset.univ (fullPathWeight H) (fullPathI H) (fullPathK H) (τ 0) (τ 1) := by
  classical
  rw [finiteSaddlePartition, admissibleMarkovPaths, Finset.sum_filter, entropyPartition]
  apply Finset.sum_congr rfl
  intro p _
  rw [show ⟪τ,markovPathExponents H p⟫ = τ 0 * (fullPathI H p : ℝ) +
      τ 1 * (fullPathK H p : ℝ) by
    simp [EuclideanSpace.inner_eq_star_dotProduct, markovPathExponents, dotProduct,
      Fin.sum_univ_two, mul_comm]]
  by_cases hp : suffixAllowed H p.1 p.2 <;> simp [fullPathWeight, hp]

theorem markovAdmissiblePaths_nonempty (H : List Bool) : (admissibleMarkovPaths H).Nonempty := by
  by_contra h
  rw [Finset.not_nonempty_iff_eq_empty] at h
  have hp := entropyWordPartition_pos H 0 0
  have hh := markovSaddlePartition_eq_word H 0
  simp only [PiLp.zero_apply] at hh
  rw [← hh] at hp
  rw [h, finiteSaddlePartition, Finset.sum_empty] at hp
  exact lt_irrefl _ hp

theorem suffixTransfer_at_one_bound (H : List Bool) (src : Bool) :
    suffixTransfer 1 1 H src ≤ (3 : ℝ)^H.length := by
  induction H generalizing src with
  | nil => simp [suffixTransfer]
  | cons a H ih =>
    simp only [suffixTransfer, Fintype.sum_bool, List.length_cons, pow_succ]
    cases a <;> cases src <;> simp [blockTransfer] <;> linarith [ih true, ih false, pow_nonneg (by norm_num : (0 : ℝ) ≤ 3) H.length]

theorem wordLogPartition_at_zero_bound (H : List Bool) :
    Real.log (entropyPartition Finset.univ (fullPathWeight H) (fullPathI H) (fullPathK H) 0 0) ≤
      Real.log 2 + (H.length : ℝ)*Real.log 3 := by
  have h := entropyPartition_word_transfer H 0 0
  rw [← suffixTransfer_matrix, Fintype.sum_bool] at h
  simp at h
  rw [h, ← Real.log_pow, ← Real.log_mul (by positivity : (2 : ℝ) ≠ 0)
    (by positivity : (3 : ℝ)^H.length ≠ 0)]
  exact Real.log_le_log (by
    apply add_pos <;> exact suffixTransfer_pos 1 1 (by positivity) (by positivity) H _)
    (by linarith [suffixTransfer_at_one_bound H true, suffixTransfer_at_one_bound H false])

/-- Actual finite Markov saddle existence and bound under the manuscript's
interior-ball hypothesis. This is the existence/boundedness part of Lemma 5.
No uniqueness or finite Newton polygon identity is assumed to be proved here. -/
theorem markovFiniteSaddle_bounded (H : List Bool) (μ : MarkovTiltSpace)
    (δ : ℝ) (hδ : 0 < δ)
    (hBall : Metric.closedBall μ (δ*(H.length : ℝ)) ⊆
      convexHull ℝ (markovPathExponents H '' (admissibleMarkovPaths H : Set (Bool × SuffixChoice H))))
    (hLength : 0 < H.length) :
    ∃ τ : MarkovTiltSpace, ‖τ‖ ≤
      (Real.log 2 + (H.length : ℝ)*Real.log 3) / (δ*(H.length : ℝ)) ∧
      fderiv ℝ (fun t => Real.log (entropyPartition Finset.univ (fullPathWeight H)
        (fullPathI H) (fullPathK H) (t 0) (t 1)) - ⟪t,μ⟫) τ = 0 := by
  obtain ⟨τ,hτ,_,hgrad⟩ := finiteSaddle_exists_bounded
    (admissibleMarkovPaths H) (markovAdmissiblePaths_nonempty H)
    (markovPathExponents H) μ (δ*(H.length : ℝ))
    (Real.log 2 + (H.length : ℝ)*Real.log 3) (by positivity) hBall (by
      rw [finiteSaddleObjective, markovSaddlePartition_eq_word]
      simpa using wordLogPartition_at_zero_bound H)
  refine ⟨τ,hτ,?_⟩
  have he : finiteSaddleObjective (admissibleMarkovPaths H) (markovPathExponents H) μ =
      fun t => Real.log (entropyPartition Finset.univ (fullPathWeight H)
        (fullPathI H) (fullPathK H) (t 0) (t 1)) - ⟪t,μ⟫ := by
    funext t
    rw [finiteSaddleObjective, markovSaddlePartition_eq_word]
  rwa [he] at hgrad

#print axioms finiteSaddleObjective_coercive
#print axioms finiteSaddle_exists_bounded
#print axioms markovSaddlePartition_eq_word
#print axioms wordLogPartition_at_zero_bound
#print axioms markovFiniteSaddle_bounded
end AIMath.Markov
