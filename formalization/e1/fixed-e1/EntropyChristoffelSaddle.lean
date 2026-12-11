import EntropyPathPolygon
import EntropyChristoffelCoding

namespace AIMath.Markov
open Set Filter
open scoped Topology RealInnerProductSpace

theorem christoffelInternal_letter_counts {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    ((christoffelInternal a b).map Bool.not).count false+1 = a ∧
    ((christoffelInternal a b).map Bool.not).count true+1 = b := by
  let p : ℝ := (a : ℝ)/((a : ℝ)+(b : ℝ))
  let F (j : ℕ) : ℤ := ⌊(j : ℝ)*p⌋
  have hstep (j : ℕ) :
      (if !(christoffelLetter a b j) == false then (1 : ℤ) else 0) = F (j+2)-F (j+1) := by
    have hh := christoffelLetter_eq_floor_increment (a := a) (i := j) hb
    simpa [F,p, Bool.not_eq_false] using hh
  have htel (s n : ℕ) :
      (((List.range' s n).map (fun j => !(christoffelLetter a b j))).count false : ℤ) =
        F (s+n+1)-F (s+1) := by
    induction n generalizing s with
    | zero => simp
    | succ n ih =>
      rw [List.range'_succ, List.map_cons, List.count_cons]
      push_cast
      rw [ih]
      have hh := hstep s
      cases h : christoffelLetter a b s <;> simp [h, Nat.add_comm, Nat.add_left_comm] at hh ⊢ <;> omega
  have hp0 : 0 < p := by dsimp [p]; positivity
  have hp1 : p < 1 := by
    have hb' : 0 < (b : ℝ) := by positivity
    apply (div_lt_one (by positivity)).mpr
    linarith
  have hfirst : F 1 = 0 := by
    apply Int.floor_eq_iff.mpr
    simpa [F] using And.intro hp0.le hp1
  have hn : a+b-2+1 = a+b-1 := by omega
  have ht : F (a+b-1) = (a : ℤ)-1 := by
    have hab : (a : ℝ)+(b : ℝ) ≠ 0 := by positivity
    have hh : ((a+b-1 : ℕ) : ℝ)*p = a-p := by
      have hN : 1 ≤ a+b := by omega
      rw [Nat.cast_sub hN]
      push_cast
      dsimp [p]
      field_simp [hab]
    dsimp [F]
    rw [hh]
    apply Int.floor_eq_iff.mpr
    push_cast
    constructor <;> linarith
  let H := (christoffelInternal a b).map Bool.not
  have hfalse : (H.count false : ℤ) = (a : ℤ)-1 := by
    simpa [H, christoffelInternal, List.map_map, hn, ht, hfirst] using (htel 0 (a+b-2))
  have hl : H.length = a+b-2 := by simp [H, christoffelInternal]
  have hsum := bool_count_total H
  have hh : H.count false+1 = a := by omega
  change H.count false+1 = a ∧ H.count true+1 = b
  exact ⟨hh,by omega⟩

/-- Uniform closed interior balls for the exact Christoffel path supports.
The polygon's lower inclusion is proved from paths, not assumed. -/
theorem actualChristoffel_support_eventually_ball
    (a b : ℕ → ℕ) (α : ℝ) (μ : ℕ → MarkovTiltSpace) (z : MarkovTiltSpace)
    (ha0 : ∀ n, 0 < a n) (hb0 : ∀ n, 0 < b n)
    (hSlope : ∀ n, a n ≤ b n) (hb : ∀ᶠ n in atTop, 1 < b n)
    (ha : Tendsto (fun n => (a n : ℝ)/(b n : ℝ)) atTop (𝓝 α))
    (he : Tendsto (fun n => (b n : ℝ)⁻¹) atTop (𝓝 0))
    (hc : Tendsto (fun n => (b n : ℝ)⁻¹ • μ n) atTop (𝓝 z))
    (h0 : 0 < z 0) (h1 : 0 < z 1) (h2 : z 0 + z 1 < 1+α)
    (h3 : -(α^2) < (1-α)*z 0 - α*z 1) :
    let H := fun n => (christoffelInternal (a n) (b n)).map Bool.not
    ∃ δ > 0, ∀ᶠ n in atTop,
      Metric.closedBall (μ n) (δ*((H n).length : ℝ)) ⊆ actualSaddleSupport (H n) := by
  dsimp
  apply actualSaddleSupport_eventually_from_counts _ (fun n => (a n : ℝ))
    (fun n => (b n : ℝ)) α μ z _ _ _ ha he hc h0 h1 h2 h3
  · intro n
    obtain ⟨hf,ht⟩ := christoffelInternal_letter_counts (ha0 n) (hb0 n)
    dsimp
    exact ⟨by exact_mod_cast hf.symm,by exact_mod_cast ht.symm⟩
  · intro n
    dsimp
    exact_mod_cast hSlope n
  · filter_upwards [hb] with n hn
    exact_mod_cast hn

/-- All sufficiently late interior Christoffel targets admit stationary finite
tilts in one common real ball. No Newton polygon or support premise is left. -/
theorem actualChristoffel_saddles_eventually_bounded
    (a b : ℕ → ℕ) (α : ℝ) (μ : ℕ → MarkovTiltSpace) (z : MarkovTiltSpace)
    (ha0 : ∀ n, 0 < a n) (hb0 : ∀ n, 0 < b n)
    (hSlope : ∀ n, a n ≤ b n) (hb : ∀ᶠ n in atTop, 1 < b n)
    (ha : Tendsto (fun n => (a n : ℝ)/(b n : ℝ)) atTop (𝓝 α))
    (he : Tendsto (fun n => (b n : ℝ)⁻¹) atTop (𝓝 0))
    (hc : Tendsto (fun n => (b n : ℝ)⁻¹ • μ n) atTop (𝓝 z))
    (h0 : 0 < z 0) (h1 : 0 < z 1) (h2 : z 0 + z 1 < 1+α)
    (h3 : -(α^2) < (1-α)*z 0 - α*z 1) :
    let H := fun n => (christoffelInternal (a n) (b n)).map Bool.not
    ∃ C > 0, ∀ᶠ n in atTop, ∃ τ : MarkovTiltSpace, ‖τ‖ ≤ C ∧
      fderiv ℝ (fun t => Real.log (entropyPartition Finset.univ (fullPathWeight (H n))
        (fullPathI (H n)) (fullPathK (H n)) (t 0) (t 1)) - ⟪t,μ n⟫) τ = 0 := by
  dsimp
  obtain ⟨δ,hδ,hBall⟩ := actualChristoffel_support_eventually_ball a b α μ z
    ha0 hb0 hSlope hb ha he hc h0 h1 h2 h3
  have hL2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hL3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  refine ⟨(Real.log 2 + Real.log 3)/δ,by positivity,?_⟩
  filter_upwards [hb,hBall] with n hb' hball
  let H := (christoffelInternal (a n) (b n)).map Bool.not
  have hL : 0 < H.length := by
    dsimp [H, christoffelInternal]
    simp
    have han := ha0 n
    omega
  obtain ⟨τ,hτ,hStat⟩ := markovFiniteSaddle_bounded H (μ n) δ hδ hball hL
  refine ⟨τ,hτ.trans ?_,hStat⟩
  have hn : (1 : ℝ) ≤ H.length := by exact_mod_cast hL
  have hL' : 0 < (H.length : ℝ) := by positivity
  apply (div_le_iff₀ (mul_pos hδ hL')).mpr
  have heq : (Real.log 2+Real.log 3)/δ*(δ*(H.length : ℝ)) =
      (Real.log 2+Real.log 3)*(H.length : ℝ) := by field_simp [hδ.ne']
  rw [heq]
  nlinarith [mul_nonneg (sub_nonneg.mpr hn) hL2.le]

#print axioms actualChristoffel_support_eventually_ball
#print axioms actualChristoffel_saddles_eventually_bounded
#print axioms christoffelInternal_letter_counts
end AIMath.Markov
