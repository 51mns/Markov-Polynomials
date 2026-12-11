import WordDecay
import EntropyComplexCauchy
import Mathlib.Analysis.Complex.RealDeriv

namespace AIMath.Markov.I1
open scoped BigOperators
noncomputable section

def shiftedTilt (sx sy d e : ℝ) : ℂ × ℂ :=
  ((sx : ℂ)+(d : ℂ)*Complex.I, (sy : ℂ)+(e : ℂ)*Complex.I)

theorem phasedTransfer_eq_complexEntry (sx sy d e : ℝ) (a l r : Bool) :
    phasedTransfer (Real.exp sx) (Real.exp sy) d e a l r =
      complexBlockEntry (0, shiftedTilt sx sy d e) a l r := by
  unfold phasedTransfer
  rw [Fintype.sum_bool]
  cases a <;> cases l <;> cases r <;>
    simp [phasedTransition, complexBlockEntry, shiftedTilt, Complex.exp_add,
      phasor, markAllowed, transitionWeight, transitionScore, Complex.ofReal_exp, add_comm]

theorem phasedSuffix_eq_complexSuffix (sx sy d e : ℝ) (H : List Bool) (l : Bool) :
    phasedSuffix (Real.exp sx) (Real.exp sy) d e H l =
      complexSuffixTransfer (shiftedTilt sx sy d e) H l := by
  induction H generalizing l with
  | nil => rfl
  | cons a t ih =>
    simp only [phasedSuffix, complexSuffixTransfer, phasedTransfer_eq_complexEntry, ih]

theorem word_phi_eq_complex_partition (H : List Bool) (c : Point) (sx sy d e : ℝ) :
    phi (wordSites H c) (siteProbability H c sx sy) d e =
      (phasor (-(d*(c.1 : ℝ)+e*(c.2 : ℝ))) / (wordZ H sx sy : ℂ)) *
        complexStartPartition (shiftedTilt sx sy d e) H (shiftedTilt sx sy d e).1 := by
  rw [word_phi_as_phasedSuffix]
  congr 1
  rw [Fintype.sum_bool, phasedSuffix_eq_complexSuffix, phasedSuffix_eq_complexSuffix]
  simp [complexStartPartition, startPhased, shiftedTilt, phasor, Complex.exp_add, Complex.ofReal_exp, add_comm]

theorem complex_partition_real_base (H : List Bool) (sx sy : ℝ) :
    complexStartPartition ((sx : ℂ),(sy : ℂ)) H (sx : ℂ) = (wordZ H sx sy : ℂ) := by
  have h := word_phi_eq_complex_partition H 0 sx sy 0 0
  rw [word_phi_zero] at h
  simp [shiftedTilt, phasor] at h
  have hZ : (wordZ H sx sy : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (entropyWordPartition_pos H sx sy).ne'
  rw [mul_comm, ← div_eq_mul_inv, eq_div_iff hZ, one_mul] at h
  exact h.symm

/-- Exact local bridge from the *same* analytic logarithm in the shared
E1/I1 tube to the normalized characteristic function of the marked word. -/
theorem word_phi_eq_exp_centered_complexLog (H : List Bool) (c : Point) (sx sy d e : ℝ)
    (hBase : complexSafeWord ((sx : ℂ),(sy : ℂ)) H (sx : ℂ))
    (hShift : complexSafeWord (shiftedTilt sx sy d e) H (shiftedTilt sx sy d e).1) :
    phi (wordSites H c) (siteProbability H c sx sy) d e =
      Complex.exp (complexLogIncrements (shiftedTilt sx sy d e) H (shiftedTilt sx sy d e).1 -
        complexLogIncrements ((sx : ℂ),(sy : ℂ)) H (sx : ℂ) -
        ((d*(c.1 : ℝ)+e*(c.2 : ℝ) : ℝ) : ℂ)*Complex.I) := by
  rw [word_phi_eq_complex_partition, Complex.exp_sub, Complex.exp_sub,
    complex_exp_logIncrements _ _ _ hBase, complex_exp_logIncrements _ _ _ hShift,
    complex_partition_real_base, phasor, Complex.ofReal_neg, neg_mul, Complex.exp_neg]
  ring

/-- Uniform local exact representation for all words at every real tilt in
the shared compact box. No separate no-zero or branch premise is needed. -/
theorem word_phi_uniform_complexLog (M : ℝ) (hM : 0 ≤ M) :
    ∃ r : ℝ, 0 < r ∧ ∀ (H : List Bool) (c : Point) (sx sy d e : ℝ),
      |sx| ≤ M → |sy| ≤ M → |d| ≤ r → |e| ≤ r →
      phi (wordSites H c) (siteProbability H c sx sy) d e =
        Complex.exp (complexLogIncrements (shiftedTilt sx sy d e) H (shiftedTilt sx sy d e).1 -
          complexLogIncrements ((sx : ℂ),(sy : ℂ)) H (sx : ℂ) -
          ((d*(c.1 : ℝ)+e*(c.2 : ℝ) : ℝ) : ℂ)*Complex.I) := by
  obtain ⟨r,hr,hSafe⟩ := complexSafeWord_uniform M hM
  refine ⟨r,hr,?_⟩
  intro H c sx sy d e hx hy hd he
  apply word_phi_eq_exp_centered_complexLog
  · exact hSafe sx sy hx hy _ (by simpa using hr.le) _
  · apply hSafe sx sy hx hy _ _ H
    change max (dist ((sx : ℂ)+(d : ℂ)*Complex.I) (sx:ℂ))
      (dist ((sy : ℂ)+(e : ℂ)*Complex.I) (sy:ℂ)) ≤ r
    rw [max_le_iff]
    constructor
    · simpa [dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
        Real.norm_eq_abs, Complex.norm_I] using hd
    · simpa [dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
        Real.norm_eq_abs, Complex.norm_I] using he

/-- The shared holomorphic logarithm restricts to the genuine real log
partition, not just to a branch that agrees after exponentiation. -/
theorem complexLog_eq_realIncrements (H : List Bool) (sx sy z : ℝ) :
    complexLogIncrements ((sx : ℂ),(sy : ℂ)) H (z : ℂ) =
      (markovLogIncrements (Real.exp sx) (Real.exp sy) H z : ℂ) := by
  induction H generalizing z with
  | nil =>
    simp only [complexLogIncrements, markovLogIncrements, ← Complex.ofReal_exp, ← Complex.ofReal_one,
      ← Complex.ofReal_add]
    rw [Complex.ofReal_log (by positivity)]
  | cons a t ih =>
    simp only [complexLogIncrements, markovLogIncrements]
    change Complex.log (complexAffine (complexEmbed (z,sx,sy)) a false) +
        complexLogIncrements ((sx : ℂ),(sy : ℂ)) t (complexRatioUpdate (complexEmbed (z,sx,sy)) a) = _
    rw [complexAffine_embed, complexRatioUpdate_embed, ih]
    unfold markovLogIncrement
    have hE (l r : Bool) : 0 < blockTransfer (Real.exp sx) (Real.exp sy) a l r := by
      cases a <;> cases l <;> cases r <;> simp [blockTransfer] <;> positivity
    rw [← Complex.ofReal_log (add_pos (hE _ _) (mul_pos (hE _ _) (Real.exp_pos z))).le, ← Complex.ofReal_add]

theorem complexWordLog_eq_realPartition (H : List Bool) (sx sy : ℝ) :
    complexLogIncrements ((sx : ℂ),(sy : ℂ)) H (sx : ℂ) =
      (Real.log (wordZ H sx sy) : ℂ) := by
  rw [complexLog_eq_realIncrements]
  congr 1
  exact (entropyWordLogPartition_eq_increments H sx sy).symm

def centeredDirectionalScore (H : List Bool) (c : Point) (d e : ℝ) (p : FullPath H) : ℝ :=
  d*((fullPathI H p : ℝ)-(c.1:ℝ))+e*((fullPathK H p : ℝ)-(c.2:ℝ))

def baseTiltWeight (H : List Bool) (sx sy : ℝ) (p : FullPath H) : ℝ :=
  fullPathWeight H p * Real.exp (sx*(fullPathI H p : ℝ)+sy*(fullPathK H p : ℝ))

def centeredRealLogLine (H : List Bool) (c : Point) (sx sy d e : ℝ) (t : ℝ) : ℝ :=
  Real.log (wordZ H (sx+t*d) (sy+t*e)) - Real.log (wordZ H sx sy) -
    t*(d*(c.1:ℝ)+e*(c.2:ℝ))

theorem centered_moment_partition (H : List Bool) (c : Point) (sx sy d e t : ℝ) :
    moment Finset.univ (baseTiltWeight H sx sy) (centeredDirectionalScore H c d e) 0 t =
      wordZ H (sx+t*d) (sy+t*e) * Real.exp (-(t*(d*(c.1:ℝ)+e*(c.2:ℝ)))) := by
  unfold moment wordZ entropyPartition
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro p _
  simp only [pow_zero, one_mul, baseTiltWeight, mul_assoc, ← Real.exp_add]
  congr 2
  unfold centeredDirectionalScore
  ring

theorem centeredRealLogLine_eq_moment (H : List Bool) (c : Point) (sx sy d e t : ℝ) :
    centeredRealLogLine H c sx sy d e t =
      Real.log (moment Finset.univ (baseTiltWeight H sx sy) (centeredDirectionalScore H c d e) 0 t) -
      Real.log (wordZ H sx sy) := by
  unfold centeredRealLogLine
  have hZ : 0 < wordZ H (sx+t*d) (sy+t*e) := entropyWordPartition_pos _ _ _
  rw [centered_moment_partition, Real.log_mul hZ.ne'
    (Real.exp_pos _).ne', Real.log_exp]
  ring

/-- The first two real directional Taylor derivatives are exactly the
first tilted centered moment and variance. In particular there is no
numerical derivative or arbitrary Hessian in the Taylor interface. -/
theorem centeredRealLogLine_derivatives (H : List Bool) (c : Point) (sx sy d e : ℝ) :
    let m := moment Finset.univ (baseTiltWeight H sx sy) (centeredDirectionalScore H c d e)
    let f := centeredRealLogLine H c sx sy d e
    HasDerivAt f (m 1 0 / m 0 0) 0 ∧
    HasDerivAt (deriv f) (m 2 0 / m 0 0 - (m 1 0 / m 0 0)^2) 0 := by
  intro m f
  have hpos : 0 < m 0 0 := by
    change 0 < moment Finset.univ (baseTiltWeight H sx sy) (centeredDirectionalScore H c d e) 0 0
    rw [centered_moment_partition]; exact mul_pos (entropyWordPartition_pos _ _ _) (Real.exp_pos _)
  have hp (p : FullPath H) (_ : p ∈ (Finset.univ : Finset (FullPath H))) :
      0 ≤ baseTiltWeight H sx sy p := by
    unfold baseTiltWeight fullPathWeight; split <;> positivity
  have hn : ∃ p ∈ (Finset.univ : Finset (FullPath H)), 0 < baseTiltWeight H sx sy p := by
    refine ⟨(false,allOrdinaryChoice H), Finset.mem_univ _,?_⟩
    simp [baseTiltWeight, fullPathWeight, allOrdinaryChoice_allowed, Real.exp_pos]
  have he : f = fun t => Real.log (m 0 t) - Real.log (wordZ H sx sy) := by
    funext t
    exact centeredRealLogLine_eq_moment _ _ _ _ _ _ _
  constructor
  · rw [he]
    exact (hasDerivAt_log_partition _ _ _ 0 hpos.ne').sub_const _
  · have hde : deriv f = deriv (fun t => Real.log (m 0 t)) := by
      funext t
      have hm : 0 < m 0 t := partition_pos _ _ _ _ hp hn
      have hh := hasDerivAt_log_partition _ _ _ t hm.ne'
      rw [he, (hh.sub_const _).deriv, hh.deriv]
    rw [hde]
    exact hasDerivAt_deriv_log_partition _ _ _ _ hp hn

def logLineParam (sx sy d e : ℝ) (t : ℂ) : ℂ × ℂ :=
  ((sx:ℂ)+t*d, (sy:ℂ)+t*e)

def centeredComplexLogLine (H : List Bool) (c : Point) (sx sy d e : ℝ) (t : ℂ) : ℂ :=
  complexLogIncrements (logLineParam sx sy d e t) H (logLineParam sx sy d e t).1 -
    complexLogIncrements ((sx : ℂ),(sy : ℂ)) H (sx : ℂ) -
    t*((d*(c.1:ℝ)+e*(c.2:ℝ) : ℝ):ℂ)

theorem centeredComplexLogLine_real (H : List Bool) (c : Point) (sx sy d e t : ℝ) :
    centeredComplexLogLine H c sx sy d e (t : ℂ) =
      (centeredRealLogLine H c sx sy d e t : ℂ) := by
  unfold centeredComplexLogLine logLineParam centeredRealLogLine
  push_cast
  rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_add, ← Complex.ofReal_add,
    complexWordLog_eq_realPartition, complexWordLog_eq_realPartition]

/-- Holomorphic on a neighborhood of every point on the real line,
by specializing (not changing) the shared compact-tilt tube. -/
theorem centeredComplexLogLine_analyticAt_real (H : List Bool) (c : Point)
    (sx sy d e t : ℝ) : AnalyticAt ℂ (centeredComplexLogLine H c sx sy d e) (t : ℂ) := by
  let M := max |sx+t*d| |sy+t*e|
  have hM : 0 ≤ M := (abs_nonneg _).trans (le_max_left _ _)
  obtain ⟨r,hr,h⟩ := complexLogIncrements_common_analytic_domain M hM
  let D := max |d| |e| + 1
  have hD : 0 < D := by dsimp [D]; linarith [(abs_nonneg d).trans (le_max_left _ |e|)]
  let B := Metric.ball (t : ℂ) (r/D)
  apply DifferentiableOn.analyticAt (s := B) _ (Metric.ball_mem_nhds _ (div_pos hr hD))
  intro u hu
  have hdist : dist u (t : ℂ) ≤ r/D := (Metric.mem_ball.mp hu).le
  have hdist' : dist u (t : ℂ)*D ≤ r := (le_div_iff₀ hD).mp hdist
  have hcoord (x v : ℝ) (hv : |v| ≤ D) :
      dist ((x:ℂ)+u*v) ((x+t*v : ℝ):ℂ) ≤ r := by
    rw [dist_eq_norm]
    have heq : ((x:ℂ)+u*v) - ((x+t*v : ℝ):ℂ) = (u-(t:ℂ))*v := by push_cast; ring
    rw [heq, norm_mul, Complex.norm_real, Real.norm_eq_abs, ← dist_eq_norm]
    exact (mul_le_mul_of_nonneg_left hv dist_nonneg).trans hdist'
  have hp : dist (logLineParam sx sy d e u) (((sx+t*d:ℝ):ℂ), ((sy+t*e:ℝ):ℂ)) ≤ r := by
    change max (dist ((sx:ℂ)+u*d) ((sx+t*d:ℝ):ℂ))
      (dist ((sy:ℂ)+u*e) ((sy+t*e:ℝ):ℂ)) ≤ r
    have hd : |d| ≤ D := (le_max_left _ _).trans (by dsimp [D]; linarith)
    have he : |e| ≤ D := (le_max_right _ _).trans (by dsimp [D]; linarith)
    exact max_le (hcoord sx d hd) (hcoord sy e he)
  have hmain := (h (sx+t*d) (sy+t*e) (le_max_left _ _) (le_max_right _ _) _ hp H).1
  have hline : DifferentiableAt ℂ (logLineParam sx sy d e) u := by unfold logLineParam; fun_prop
  unfold centeredComplexLogLine
  exact (((hmain.comp u hline).sub_const _).sub
    ((differentiableAt_id (𝕜 := ℂ) (x := u)).mul_const _)).differentiableWithinAt

theorem centeredComplexLogLine_deriv_real (H : List Bool) (c : Point)
    (sx sy d e t : ℝ) :
    deriv (centeredComplexLogLine H c sx sy d e) (t : ℂ) =
      (((deriv (centeredRealLogLine H c sx sy d e) t : ℝ) : ℂ)) := by
  let f := centeredComplexLogLine H c sx sy d e
  let g := centeredRealLogLine H c sx sy d e
  have hf := (centeredComplexLogLine_analyticAt_real H c sx sy d e t).differentiableAt.hasDerivAt
  have hpos : 0 < moment Finset.univ (baseTiltWeight H sx sy) (centeredDirectionalScore H c d e) 0 t := by
    rw [centered_moment_partition]
    exact mul_pos (entropyWordPartition_pos _ _ _) (Real.exp_pos _)
  have hg : DifferentiableAt ℝ g t := by
    have heq : g = fun t => Real.log (moment Finset.univ (baseTiltWeight H sx sy)
        (centeredDirectionalScore H c d e) 0 t) - Real.log (wordZ H sx sy) := by
      funext t; exact centeredRealLogLine_eq_moment _ _ _ _ _ _ _
    rw [heq]
    exact ((hasDerivAt_log_partition _ _ _ t hpos.ne').sub_const _).differentiableAt
  have heq : (fun y : ℝ => f (y : ℂ)) = fun y : ℝ => (g y : ℂ) := by
    funext y; exact centeredComplexLogLine_real _ _ _ _ _ _ _
  have hh := hf.comp_ofReal
  change HasDerivAt (fun y : ℝ => f (y : ℂ)) _ t at hh
  rw [heq] at hh
  exact hh.unique hg.hasDerivAt.ofReal_comp

/-- Complex Taylor coefficients through order two agree with the actual
exponential-tilt moments. The imaginary directional slice changes the
sign of the quadratic term by i², not by a hypothesis. -/
theorem centeredComplexLogLine_coefficients (H : List Bool) (c : Point)
    (sx sy d e : ℝ) :
    let m := moment Finset.univ (baseTiltWeight H sx sy) (centeredDirectionalScore H c d e)
    let f := centeredComplexLogLine H c sx sy d e
    deriv f 0 = ((m 1 0 / m 0 0 : ℝ):ℂ) ∧
      deriv (deriv f) 0 = ((m 2 0 / m 0 0 - (m 1 0 / m 0 0)^2 : ℝ):ℂ) := by
  intro m f
  obtain ⟨h1,h2⟩ := centeredRealLogLine_derivatives H c sx sy d e
  constructor
  · simpa only [Complex.ofReal_zero, h1.deriv] using centeredComplexLogLine_deriv_real H c sx sy d e 0
  · have hh := ((centeredComplexLogLine_analyticAt_real H c sx sy d e 0).deriv.differentiableAt.hasDerivAt).comp_ofReal
    have he : (fun y : ℝ => deriv f (y:ℂ)) =
        fun y : ℝ => (((deriv (centeredRealLogLine H c sx sy d e) y : ℝ) : ℂ)) := by
      funext y; exact centeredComplexLogLine_deriv_real _ _ _ _ _ _ _
    change HasDerivAt (fun y : ℝ => deriv f (y:ℂ)) _ 0 at hh
    rw [he] at hh
    simpa only [Complex.ofReal_zero] using hh.unique h2.ofReal_comp

/-- Identify the exact imaginary directional slice on the shared local
domain. This is the line whose Taylor expansion enters `ConditionalI1`. -/
theorem word_phi_on_imaginary_log_line (M : ℝ) (hM : 0 ≤ M) :
    ∃ r : ℝ, 0 < r ∧ ∀ (H : List Bool) (c : Point) (sx sy d e t : ℝ),
      |sx| ≤ M → |sy| ≤ M → |t*d| ≤ r → |t*e| ≤ r →
      phi (wordSites H c) (siteProbability H c sx sy) (t*d) (t*e) =
        Complex.exp (centeredComplexLogLine H c sx sy d e ((t:ℂ)*Complex.I)) := by
  obtain ⟨r,hr,hh⟩ := word_phi_uniform_complexLog M hM
  refine ⟨r,hr,?_⟩
  intro H c sx sy d e t hx hy hd he
  rw [hh H c sx sy (t*d) (t*e) hx hy hd he]
  have hp : shiftedTilt sx sy (t*d) (t*e) =
      logLineParam sx sy d e ((t:ℂ)*Complex.I) := by
    unfold shiftedTilt logLineParam
    push_cast
    ext <;> simp [mul_right_comm]
  rw [hp]
  unfold centeredComplexLogLine
  congr 2
  push_cast
  ring

#print axioms word_phi_on_imaginary_log_line
#print axioms centeredComplexLogLine_real
#print axioms centeredComplexLogLine_analyticAt_real
#print axioms centeredComplexLogLine_deriv_real
#print axioms centeredComplexLogLine_coefficients
#print axioms centered_moment_partition
#print axioms centeredRealLogLine_eq_moment
#print axioms centeredRealLogLine_derivatives
#print axioms complexLog_eq_realIncrements
#print axioms complexWordLog_eq_realPartition
#print axioms word_phi_uniform_complexLog
#print axioms phasedTransfer_eq_complexEntry
#print axioms phasedSuffix_eq_complexSuffix
#print axioms word_phi_eq_complex_partition
#print axioms complex_partition_real_base
#print axioms word_phi_eq_exp_centered_complexLog

end
end AIMath.Markov.I1
