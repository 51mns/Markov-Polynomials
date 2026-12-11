import WeightedFourier
import MarkovMiddleBounds
import BlockCovariance

namespace AIMath.Markov.I1
noncomputable section

def phasor (x : ℝ) : ℂ := Complex.exp ((x : ℂ)*Complex.I)
def chord (x : ℝ) : ℝ := ‖phasor x - 1‖

theorem phasor_add (x y : ℝ) : phasor (x+y) = phasor x * phasor y := by
  unfold phasor
  rw [Complex.ofReal_add, add_mul, Complex.exp_add]

theorem phasor_unit (x : ℝ) : ‖phasor x‖ = 1 := by
  simp [phasor, Complex.norm_exp, Complex.mul_re]

theorem chord_sq (x : ℝ) : chord x ^ 2 = weight x := by
  have hn : Complex.normSq (phasor x) = 1 := by simp [Complex.normSq_eq_norm_sq, phasor_unit]
  have he : (phasor x).re = Real.cos x := Complex.exp_ofReal_mul_I_re x
  rw [chord, Complex.sq_norm, Complex.normSq_apply]
  rw [Complex.normSq_apply] at hn
  simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im, sub_zero]
  unfold weight
  nlinarith only [hn,he]

theorem chord_add_le (x y : ℝ) : chord (x+y) ≤ chord x + chord y := by
  unfold chord
  rw [phasor_add]
  have h : phasor x * phasor y - 1 =
      (phasor x - 1) + phasor x * (phasor y - 1) := by ring
  rw [h]
  exact (norm_add_le _ _).trans_eq (by rw [norm_mul, phasor_unit, one_mul])

theorem chord_torus_lower (x : ℝ) (hx : |x| ≤ Real.pi) :
    4/Real.pi^2*x^2 ≤ chord x ^ 2 := by
  rw [chord_sq]
  unfold weight
  calc
    _ = 2*((2/Real.pi^2)*x^2) := by ring
    _ ≤ _ := by linarith [Real.cos_le_one_sub_mul_cos_sq hx]

/-- Uniform two-phase separation on the entire torus, including wraparound
where e-d need not belong to [-π,π]. The two frequencies come from the
ordinary flip and the marked flip in the fixed three-letter path block. -/
theorem two_chords_torus_separation (d e : ℝ) (h : Bool)
    (hd : |d| ≤ Real.pi) (he : |e| ≤ Real.pi) :
    (4/(3*Real.pi^2))*(d^2+e^2) ≤
      chord d^2 + chord (if h then e-d else e)^2 := by
  have hD := chord_torus_lower d hd
  have hE := chord_torus_lower e he
  have hn (x : ℝ) : 0 ≤ chord x := norm_nonneg _
  cases h
  · simp only [Bool.false_eq_true, if_false]
    have h0 : 0 ≤ ((4:ℝ)/Real.pi^2)*(d^2+e^2) := by positivity
    have heq : (4/(3*Real.pi^2))*(d^2+e^2) = (4/Real.pi^2)*(d^2+e^2)/3 := by ring
    rw [heq]
    linarith
  · simp only [if_true]
    have hTriangle : chord e ≤ chord d + chord (e-d) := by
      convert chord_add_le d (e-d) using 2; ring
    have ht := MarkovMiddleBounds.phase_distance_bound (chord d) (chord e) (chord (e-d))
      (hn _) hTriangle
    have heq : (4/(3*Real.pi^2))*(d^2+e^2) = (4/Real.pi^2)*(d^2+e^2)/3 := by ring
    rw [heq]
    linarith

theorem chord_sq_neg (x : ℝ) : chord (-x)^2 = chord x^2 := by
  simp only [chord_sq, weight, Real.cos_neg]

/-- The two actual fixed three-letter transfer witness pairs have this
uniform quantitative separation for every pair of torus frequencies. -/
theorem marked_block_torus_separation (h r : Bool) (d e : ℝ)
    (hd : |d| ≤ Real.pi) (he : |e| ≤ Real.pi) :
    let F := blockScore d e r
    let i : BlockPath := (h,h,false,false,false)
    let j : BlockPath := (!h,h,false,false,false)
    let k : BlockPath := (h,h,false,true,false)
    (4/(3*Real.pi^2))*(d^2+e^2) ≤ chord (F j-F i)^2 + chord (F k-F i)^2 := by
  dsimp only
  have hgeom := two_chords_torus_separation d e h hd he
  cases h <;> cases r <;>
    simp only [Bool.not_true, Bool.not_false, blockScore, transitionScore,
      Bool.false_eq_true, ite_false, ite_true] at *
  all_goals
    ring_nf at *
    try simp only [chord_sq_neg] at *
    first | exact hgeom | linarith only [hgeom]

#print axioms marked_block_torus_separation
#print axioms chord_sq
#print axioms chord_add_le
#print axioms chord_torus_lower
#print axioms two_chords_torus_separation
end
end AIMath.Markov.I1
