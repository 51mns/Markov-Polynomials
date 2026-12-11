import EntropyComplexDerivativeLimit
import Mathlib.Analysis.Calculus.UniformLimitsDeriv

namespace AIMath.Markov
open Filter Set Metric
open scoped Topology

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]

/-- The scalar Cauchy estimate controls the operator norm of an existing
Fréchet derivative, by restricting to an arbitrary complex line. -/
theorem complex_opNorm_fderiv_le (f : E → F) (x : E) (r B : ℝ)
    (hr : 0 < r) (hB : 0 ≤ B)
    (hf : DifferentiableOn ℂ f (ball x (2*r)))
    (hbound : ∀ z ∈ closedBall x r, ‖f z‖ ≤ B) :
    ‖fderiv ℂ f x‖ ≤ B/r := by
  have hdx := (hf x (mem_ball_self (by positivity))).differentiableAt
    (ball_mem_nhds _ (by positivity))
  apply (fderiv ℂ f x).opNorm_le_bound' (div_nonneg hB hr.le)
  intro v hv
  have hvp : 0 < ‖v‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hv)
  let R := r/‖v‖
  have hR : 0 < R := div_pos hr hvp
  let L := fun z : ℂ => x+z • v
  let g := f ∘ L
  have hL (t : ℂ) : HasDerivAt L v t := by
    simpa [L] using (((hasDerivAt_id t).smul_const v).const_add x)
  have hdist (z : ℂ) : dist (L z) x = ‖z‖*‖v‖ := by
    rw [dist_eq_norm]
    simp [L,norm_smul]
  have hd : DifferentiableOn ℂ g (ball 0 (2*R)) := by
    intro t ht
    have hm : L t ∈ ball x (2*r) := by
      rw [mem_ball,hdist]
      have hh : ‖t‖ < 2*R := by simpa [mem_ball,dist_zero_right] using ht
      exact (mul_lt_mul_of_pos_right hh hvp).trans_eq (by dsimp [R]; field_simp)
    exact (((hf _ hm).differentiableAt (isOpen_ball.mem_nhds hm)).comp t
      (hL t).differentiableAt).differentiableWithinAt
  have hb : ∀ t ∈ sphere (0:ℂ) R, ‖g t‖ ≤ B := by
    intro t ht
    apply hbound
    rw [mem_closedBall,hdist]
    have hh : ‖t‖ = R := by simpa [mem_sphere,dist_zero_right] using ht
    rw [hh]
    exact le_of_eq (by dsimp [R]; field_simp)
  have hsub : closedBall (0:ℂ) R ⊆ ball 0 (2*R) :=
    closedBall_subset_ball (by linarith)
  have h := Complex.norm_cderiv_le hR hb
  rw [Complex.cderiv_eq_deriv isOpen_ball hd hR hsub] at h
  have hder := hdx.hasFDerivAt.comp_hasDerivAt_of_eq 0 (hL 0) (by simp [L])
  rw [hder.deriv] at h
  exact h.trans_eq (by dsimp [R]; field_simp)

private theorem completeUniformLimit {X Y : Type*} [MetricSpace Y] [CompleteSpace Y]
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

/-- Joint Fréchet derivatives converge on any inner set with a common
positive margin, not only when evaluated on each fixed direction. -/
theorem uniform_fderiv_of_complex_uniform
    (f : ℕ → E → F) (g : E → F) (S T : Set E) (r : ℝ)
    (hr : 0 < r) (hT : IsOpen T) (hgap : ∀ x ∈ T, ball x (2*r) ⊆ S)
    (hf : ∀ n, DifferentiableOn ℂ (f n) S)
    (hu : TendstoUniformlyOn f g atTop S) :
    DifferentiableOn ℂ g T ∧
    TendstoUniformlyOn (fun n x => fderiv ℂ (f n) x) (fderiv ℂ g) atTop T := by
  let df := fun n x => fderiv ℂ (f n) x
  have hsub : T ⊆ S := fun x hx => hgap x hx (mem_ball_self (by positivity))
  have hc : UniformCauchySeqOn df atTop T := by
    rw [Metric.uniformCauchySeqOn_iff]
    intro ε hε
    obtain ⟨N,hN⟩ := Metric.uniformCauchySeqOn_iff.mp hu.uniformCauchySeqOn
      (ε*r/2) (by positivity)
    refine ⟨N,?_⟩
    intro m hm n hn x hx
    have hD (k : ℕ) : DifferentiableAt ℂ (f k) x :=
      ((hf k).mono (hgap x hx) x (mem_ball_self (by positivity))).differentiableAt
        (ball_mem_nhds _ (by positivity))
    have h := complex_opNorm_fderiv_le (fun z => f m z-f n z) x r (ε*r/2) hr (by positivity)
      (((hf m).sub (hf n)).mono (hgap x hx)) (fun z hz => by
        have hz' : z ∈ S := hgap x hx ((closedBall_subset_ball (by linarith)) hz)
        exact (by simpa [dist_eq_norm] using hN m hm n hn z hz' : ‖f m z-f n z‖ < ε*r/2).le)
    change ‖fderiv ℂ (f m-f n) x‖ ≤ _ at h
    rw [fderiv_sub (hD m) (hD n)] at h
    exact (show dist (df m x) (df n x) ≤ ε*r/2/r from by simpa [df,dist_eq_norm] using h).trans_lt
      (by field_simp; nlinarith)
  obtain ⟨D,hD⟩ := completeUniformLimit T df hc 0
  have hG (x : E) (hx : x ∈ T) : HasFDerivAt g (D x) x :=
    hasFDerivAt_of_tendstoUniformlyOn hT hD (fun n y hy =>
      ((hf n y (hsub hy)).differentiableAt (Filter.mem_of_superset (hT.mem_nhds hy) hsub)).hasFDerivAt)
      (fun y hy => hu.tendsto_at (hsub hy)) hx
  exact ⟨fun x hx => (hG x hx).differentiableAt.differentiableWithinAt,
    hD.congr_right (fun x hx => (hG x hx).fderiv.symm)⟩

#print axioms complex_opNorm_fderiv_le
#print axioms uniform_fderiv_of_complex_uniform
end AIMath.Markov
