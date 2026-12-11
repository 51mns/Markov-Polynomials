import EntropyTransfer
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

namespace AIMath.Markov

open Set

noncomputable def rowLogRatio (a b c d z : ℝ) : ℝ :=
  Real.log (b + d * Real.exp z) - Real.log (a + c * Real.exp z)

private theorem logAffine_deriv {a c : ℝ} (ha : 0 < a) (hc : 0 < c) (z : ℝ) :
    HasDerivAt (fun t => Real.log (a + c * Real.exp t))
      (c * Real.exp z / (a + c * Real.exp z)) z := by
  have h₁ := ((Real.hasDerivAt_exp z).const_mul c).const_add a
  exact h₁.log (ne_of_gt (by positivity))

theorem rowLogRatio_deriv {a b c d : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) (z : ℝ) :
    HasDerivAt (rowLogRatio a b c d)
      (d * Real.exp z / (b + d * Real.exp z) -
       c * Real.exp z / (a + c * Real.exp z)) z :=
  (logAffine_deriv hb hd z).sub (logAffine_deriv ha hc z)

/-- Entry bounds give a contraction on the whole real axis. For exp(z) ≤ 1 both fractions
are bounded uniformly away from 1; on the other half both are bounded away from 0. -/
theorem rowLogRatio_derivative_bound {a b c d lo hi : ℝ}
    (hlo : 0 < lo) (ha : lo ≤ a ∧ a ≤ hi) (hb : lo ≤ b ∧ b ≤ hi)
    (hc : lo ≤ c ∧ c ≤ hi) (hd : lo ≤ d ∧ d ≤ hi) (z : ℝ) :
    |d * Real.exp z / (b + d * Real.exp z) -
       c * Real.exp z / (a + c * Real.exp z)| ≤ hi / (lo + hi) := by
  have hhi : 0 < hi := lt_of_lt_of_le hlo (ha.1.trans ha.2)
  have H (u v : ℝ) (hu : lo ≤ u ∧ u ≤ hi) (hv : lo ≤ v ∧ v ≤ hi) :
      if Real.exp z ≤ 1 then
        0 ≤ v * Real.exp z / (u + v * Real.exp z) ∧
        v * Real.exp z / (u + v * Real.exp z) ≤ hi / (lo + hi)
      else
        lo / (lo + hi) ≤ v * Real.exp z / (u + v * Real.exp z) ∧
        v * Real.exp z / (u + v * Real.exp z) ≤ 1 := by
    have hu' := lt_of_lt_of_le hlo hu.1
    have hv' := lt_of_lt_of_le hlo hv.1
    have hd₁ : 0 < u + v * Real.exp z := by positivity
    have hd₂ : 0 < lo + hi := by positivity
    split_ifs with h
    · have hx : v * Real.exp z ≤ hi := (mul_le_of_le_one_right hv'.le h).trans hv.2
      refine ⟨by positivity, (div_le_div_iff₀ hd₁ hd₂).mpr ?_⟩
      nlinarith [mul_le_mul_of_nonneg_right hx hlo.le,
        mul_le_mul_of_nonneg_right hu.1 hhi.le]
    · have hx : lo ≤ v * Real.exp z :=
        hv.1.trans (le_mul_of_one_le_right hv'.le (le_of_not_ge h))
      refine ⟨(div_le_div_iff₀ hd₂ hd₁).mpr ?_, (div_le_one hd₁).mpr (by linarith)⟩
      nlinarith [mul_le_mul_of_nonneg_right hu.2 hlo.le,
        mul_le_mul_of_nonneg_right hx hhi.le]
  have h₁ := H b d hb hd
  have h₂ := H a c ha hc
  have hsum : lo / (lo + hi) + hi / (lo + hi) = 1 := by
    rw [← add_div, div_self (by positivity)]
  split_ifs at h₁ h₂ <;> exact abs_le.mpr ⟨by linarith [h₁.1,h₁.2,h₂.1,h₂.2],
    by linarith [h₁.1,h₁.2,h₂.1,h₂.2]⟩

theorem rowLogRatio_contraction {a b c d lo hi : ℝ}
    (hlo : 0 < lo) (ha : lo ≤ a ∧ a ≤ hi) (hb : lo ≤ b ∧ b ≤ hi)
    (hc : lo ≤ c ∧ c ≤ hi) (hd : lo ≤ d ∧ d ≤ hi) (x y : ℝ) :
    |rowLogRatio a b c d y - rowLogRatio a b c d x| ≤ hi / (lo + hi) * |y - x| := by
  have hd' := rowLogRatio_deriv (hlo.trans_le ha.1) (hlo.trans_le hb.1)
    (hlo.trans_le hc.1) (hlo.trans_le hd.1)
  have hdiff : ∀ t ∈ (univ : Set ℝ), DifferentiableAt ℝ (rowLogRatio a b c d) t :=
    fun t _ => (hd' t).differentiableAt
  have hbound : ∀ t ∈ (univ : Set ℝ), ‖deriv (rowLogRatio a b c d) t‖ ≤
      hi / (lo + hi) := by
    intro t _
    rw [(hd' t).deriv, Real.norm_eq_abs]
    exact rowLogRatio_derivative_bound hlo ha hb hc hd t
  simpa only [Real.norm_eq_abs] using
    (Convex.norm_image_sub_le_of_norm_deriv_le hdiff hbound (convex_univ : Convex ℝ (univ : Set ℝ))
      (mem_univ x) (mem_univ y))

/-- Transfer matrices are strictly positive and uniformly bounded on compact positive
weight boxes.  The lower endpoint does not require a positive marked weight. -/
theorem blockTransfer_interval {x w lo hi : ℝ}
    (hx : lo ≤ x) (h1 : lo ≤ 1) (hw : 0 ≤ w)
    (hx' : x + w ≤ hi) (h1' : 1 + w ≤ hi) (a s t : Bool) :
    lo ≤ blockTransfer x w a s t ∧ blockTransfer x w a s t ≤ hi := by
  cases a <;> cases s <;> cases t <;> simp [blockTransfer] <;> constructor <;> linarith

noncomputable def markovRowLogRatio (x w : ℝ) (letter : Bool) : ℝ → ℝ :=
  rowLogRatio (blockTransfer x w letter false false)
    (blockTransfer x w letter false true) (blockTransfer x w letter true false)
    (blockTransfer x w letter true true)

theorem markovWord_forgets_initial_ratio {x w lo hi : ℝ}
    (hlo : 0 < lo) (hx : lo ≤ x) (h1 : lo ≤ 1) (hw : 0 ≤ w)
    (hx' : x + w ≤ hi) (h1' : 1 + w ≤ hi) (H : List Bool) (s t : ℝ) :
    |H.foldl (fun u a => markovRowLogRatio x w a u) t -
     H.foldl (fun u a => markovRowLogRatio x w a u) s| ≤
      (hi / (lo + hi)) ^ H.length * |t - s| := by
  have hhi : 0 < hi := by linarith
  have hq : 0 ≤ hi / (lo + hi) := by positivity
  induction H generalizing s t with
  | nil => simp
  | cons a H ih =>
    simp only [List.foldl_cons, List.length_cons]
    have ha := blockTransfer_interval hx h1 hw hx' h1' a
    have h := rowLogRatio_contraction hlo (ha false false) (ha false true)
      (ha true false) (ha true true) s t
    calc
      _ ≤ (hi / (lo + hi)) ^ H.length *
          |markovRowLogRatio x w a t - markovRowLogRatio x w a s| := ih _ _
      _ ≤ (hi / (lo + hi)) ^ H.length * ((hi / (lo + hi)) * |t - s|) :=
        mul_le_mul_of_nonneg_left h (pow_nonneg hq _)
      _ = _ := by rw [pow_succ, mul_assoc]

theorem markovContractionFactor_lt_one {lo hi : ℝ} (hlo : 0 < lo) (hhi : 0 < hi) :
    hi / (lo + hi) < 1 := (div_lt_one (by positivity)).2 (by linarith)

/-- The increment of the first log-coordinate is 1-Lipschitz in the log-ratio. -/
theorem logAffine_lipschitz {a c : ℝ} (ha : 0 < a) (hc : 0 < c) (x y : ℝ) :
    |Real.log (a + c * Real.exp y) - Real.log (a + c * Real.exp x)| ≤ |y - x| := by
  have hdiff : ∀ t ∈ (univ : Set ℝ), DifferentiableAt ℝ
      (fun z => Real.log (a + c * Real.exp z)) t := fun t _ =>
    (logAffine_deriv ha hc t).differentiableAt
  have hbound : ∀ t ∈ (univ : Set ℝ), ‖deriv (fun z => Real.log (a + c * Real.exp z)) t‖ ≤ 1 := by
    intro t _
    rw [(logAffine_deriv ha hc t).deriv, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact (div_le_one (by positivity)).mpr (by linarith)
  simpa only [Real.norm_eq_abs, one_mul] using
    (Convex.norm_image_sub_le_of_norm_deriv_le hdiff hbound (convex_univ : Convex ℝ (univ : Set ℝ))
      (mem_univ x) (mem_univ y))

/-- The normalized row returns to the same bounded interval after any letter. -/
theorem abs_rowLogRatio_le {a b c d lo hi : ℝ} (hlo : 0 < lo)
    (ha : lo ≤ a ∧ a ≤ hi) (hb : lo ≤ b ∧ b ≤ hi)
    (hc : lo ≤ c ∧ c ≤ hi) (hd : lo ≤ d ∧ d ≤ hi) (z : ℝ) :
    |rowLogRatio a b c d z| ≤ Real.log (hi / lo) := by
  have hhi := hlo.trans_le (ha.1.trans ha.2)
  have hden : 0 < a + c * Real.exp z := add_pos (hlo.trans_le ha.1)
    (mul_pos (hlo.trans_le hc.1) (Real.exp_pos _))
  have hnum : 0 < b + d * Real.exp z := add_pos (hlo.trans_le hb.1)
    (mul_pos (hlo.trans_le hd.1) (Real.exp_pos _))
  have Hb : lo * (b + d * Real.exp z) ≤ hi * (a + c * Real.exp z) := by
    have hB : lo * b ≤ hi * a :=
      (mul_le_mul_of_nonneg_left hb.2 hlo.le).trans
        ((mul_comm lo hi).le.trans (mul_le_mul_of_nonneg_left ha.1 hhi.le))
    have hD : lo * d ≤ hi * c :=
      (mul_le_mul_of_nonneg_left hd.2 hlo.le).trans
        ((mul_comm lo hi).le.trans (mul_le_mul_of_nonneg_left hc.1 hhi.le))
    nlinarith [mul_le_mul_of_nonneg_right hD (Real.exp_pos z).le]
  have Ha : lo * (a + c * Real.exp z) ≤ hi * (b + d * Real.exp z) := by
    have hA : lo * a ≤ hi * b :=
      (mul_le_mul_of_nonneg_left ha.2 hlo.le).trans
        ((mul_comm lo hi).le.trans (mul_le_mul_of_nonneg_left hb.1 hhi.le))
    have hC : lo * c ≤ hi * d :=
      (mul_le_mul_of_nonneg_left hc.2 hlo.le).trans
        ((mul_comm lo hi).le.trans (mul_le_mul_of_nonneg_left hd.1 hhi.le))
    nlinarith [mul_le_mul_of_nonneg_right hC (Real.exp_pos z).le]
  apply abs_le.mpr
  constructor
  · have hh : Real.log ((a + c * Real.exp z) / (b + d * Real.exp z)) ≤ Real.log (hi / lo) := Real.log_le_log (div_pos hden hnum)
      ((div_le_div_iff₀ hnum hlo).mpr (by linarith only [Ha]))
    rw [Real.log_div hden.ne' hnum.ne'] at hh
    unfold rowLogRatio
    linarith
  · rw [rowLogRatio, ← Real.log_div hnum.ne' hden.ne']
    exact Real.log_le_log (div_pos hnum hden)
      ((div_le_div_iff₀ hden hlo).mpr (by linarith only [Hb]))

theorem markovWord_ratio_bounded {x w lo hi C z : ℝ}
    (hlo : 0 < lo) (hx : lo ≤ x) (h1 : lo ≤ 1) (hw : 0 ≤ w)
    (hx' : x + w ≤ hi) (h1' : 1 + w ≤ hi)
    (hC : Real.log (hi / lo) ≤ C) (hz : |z| ≤ C) (H : List Bool) :
    |H.foldl (fun u a => markovRowLogRatio x w a u) z| ≤ C := by
  induction H generalizing z with
  | nil => simpa using hz
  | cons a H ih =>
    rw [List.foldl_cons]
    apply ih
    have ha := blockTransfer_interval hx h1 hw hx' h1' a
    exact (abs_rowLogRatio_le hlo (ha false false) (ha false true)
      (ha true false) (ha true true) z).trans hC

noncomputable def markovLogIncrement (x w : ℝ) (a : Bool) (z : ℝ) : ℝ :=
  Real.log (blockTransfer x w a false false +
    blockTransfer x w a true false * Real.exp z)

/-- Each increment may be evaluated using only the retained suffix V, reset at zero.
This is the per-window error in the real compact-uniform pressure approximation. -/
theorem markovLogIncrement_reset_error {x w lo hi C z : ℝ}
    (hlo : 0 < lo) (hx : lo ≤ x) (h1 : lo ≤ 1) (hw : 0 ≤ w)
    (hx' : x + w ≤ hi) (h1' : 1 + w ≤ hi)
    (hC : Real.log (hi / lo) ≤ C) (hz : |z| ≤ C) (U V : List Bool) (a : Bool) :
    |markovLogIncrement x w a ((U ++ V).foldl (fun u a => markovRowLogRatio x w a u) z) -
      markovLogIncrement x w a (V.foldl (fun u a => markovRowLogRatio x w a u) 0)| ≤
      (hi / (lo + hi)) ^ V.length * C := by
  let z' := U.foldl (fun u a => markovRowLogRatio x w a u) z
  rw [List.foldl_append]
  have h := blockTransfer_interval hx h1 hw hx' h1' a
  have hhi : 0 < hi := by linarith
  calc
    _ ≤ |V.foldl (fun u a => markovRowLogRatio x w a u) z' -
        V.foldl (fun u a => markovRowLogRatio x w a u) 0| :=
      logAffine_lipschitz (hlo.trans_le (h false false).1) (hlo.trans_le (h true false).1) _ _
    _ ≤ (hi / (lo + hi)) ^ V.length * |z' - 0| :=
      markovWord_forgets_initial_ratio hlo hx h1 hw hx' h1' V 0 z'
    _ ≤ (hi / (lo + hi)) ^ V.length * C := by
      rw [sub_zero]
      exact mul_le_mul_of_nonneg_left (markovWord_ratio_bounded hlo hx h1 hw hx' h1' hC hz U)
        (pow_nonneg (by positivity) _)

noncomputable def markovStartPartition (x w : ℝ) (H : List Bool) (z : ℝ) : ℝ :=
  suffixTransfer x w H false + Real.exp z * suffixTransfer x w H true

noncomputable def markovLogIncrements (x w : ℝ) : List Bool → ℝ → ℝ
  | [], z => Real.log (1 + Real.exp z)
  | a :: H, z => markovLogIncrement x w a z +
    markovLogIncrements x w H (markovRowLogRatio x w a z)

theorem markovStartPartition_pos {x w : ℝ} (hx : 0 < x) (hw : 0 ≤ w)
    (H : List Bool) (z : ℝ) : 0 < markovStartPartition x w H z :=
  add_pos (suffixTransfer_pos x w hx hw H false)
    (mul_pos (Real.exp_pos z) (suffixTransfer_pos x w hx hw H true))

/-- Exact log-partition accumulation for the actual Markov transfer, including the terminal
log(1+exp z) term and arbitrary initial log-ratio. -/
theorem markovLogPartition_eq_increments {x w : ℝ} (hx : 0 < x) (hw : 0 ≤ w)
    (H : List Bool) (z : ℝ) :
    Real.log (markovStartPartition x w H z) = markovLogIncrements x w H z := by
  induction H generalizing z with
  | nil => simp [markovStartPartition, markovLogIncrements, suffixTransfer]
  | cons a H ih =>
    let m := blockTransfer x w a
    let A := m false false + m true false * Real.exp z
    let B := m false true + m true true * Real.exp z
    have hm (s t : Bool) : 0 < m s t := by
      dsimp [m]
      unfold blockTransfer
      cases t <;> simp <;> split_ifs <;> linarith
    have hA : 0 < A := add_pos (hm _ _) (mul_pos (hm _ _) (Real.exp_pos z))
    have hB : 0 < B := add_pos (hm _ _) (mul_pos (hm _ _) (Real.exp_pos z))
    have heq : markovStartPartition x w (a :: H) z =
        A * markovStartPartition x w H (markovRowLogRatio x w a z) := by
      have hExp : Real.exp (markovRowLogRatio x w a z) = B / A := by
        change Real.exp (Real.log B - Real.log A) = _
        rw [Real.exp_sub, Real.exp_log hA, Real.exp_log hB]
      simp only [markovStartPartition, suffixTransfer, Fintype.sum_bool, hExp]
      have hcancel : A * (B / A) = B := by
        field_simp [hA.ne']
      calc
        _ = A * suffixTransfer x w H false + B * suffixTransfer x w H true := by
          dsimp [A, B, m]
          ring
        _ = _ := by rw [mul_add, ← mul_assoc A, hcancel]
    rw [heq, Real.log_mul hA.ne' (markovStartPartition_pos hx hw H _).ne', ih]
    rfl

theorem entropyWordLogPartition_eq_increments (H : List Bool) (sx sy : ℝ) :
    Real.log (entropyPartition Finset.univ (fullPathWeight H) (fullPathI H) (fullPathK H)
      sx sy) = markovLogIncrements (Real.exp sx) (Real.exp sy) H sx := by
  rw [entropyPartition_word_transfer, ← suffixTransfer_matrix, Fintype.sum_bool]
  simp only [ite_true, Bool.false_eq_true, if_false, one_mul]
  rw [add_comm]
  exact markovLogPartition_eq_increments (Real.exp_pos _) (Real.exp_pos _).le H sx

/-- Use the initial state on short prefixes, and otherwise reset R letters back. -/
noncomputable def markovWindowRatio (x w z : ℝ) (R : ℕ) (P : List Bool) : ℝ :=
  if R ≤ P.length then
    (P.drop (P.length - R)).foldl (fun u a => markovRowLogRatio x w a u) 0
  else P.foldl (fun u a => markovRowLogRatio x w a u) z

/-- The sum of local approximants, keeping the terminal term exact. -/
noncomputable def markovWindowLogSum (x w z : ℝ) (R : ℕ) :
    List Bool → List Bool → ℝ
  | P, [] => Real.log (1 + Real.exp (P.foldl (fun u a => markovRowLogRatio x w a u) z))
  | P, a :: H => markovLogIncrement x w a (markovWindowRatio x w z R P) +
      markovWindowLogSum x w z R (P ++ [a]) H

theorem markovWindowLogSum_error {x w lo hi C z : ℝ}
    (hlo : 0 < lo) (hx : lo ≤ x) (h1 : lo ≤ 1) (hw : 0 ≤ w)
    (hx' : x + w ≤ hi) (h1' : 1 + w ≤ hi)
    (hC : Real.log (hi / lo) ≤ C) (hz : |z| ≤ C) (R : ℕ) (P H : List Bool) :
    |markovLogIncrements x w H (P.foldl (fun u a => markovRowLogRatio x w a u) z) -
     markovWindowLogSum x w z R P H| ≤
      (H.length : ℝ) * ((hi / (lo + hi)) ^ R * C) := by
  have hhi : 0 < hi := by linarith
  have hn : 0 ≤ (hi / (lo + hi)) ^ R * C :=
    mul_nonneg (pow_nonneg (by positivity) _) ((abs_nonneg z).trans hz)
  induction H generalizing P with
  | nil => simp [markovWindowLogSum, markovLogIncrements]
  | cons a H ih =>
    have h₁ : |markovLogIncrement x w a
        (P.foldl (fun u a => markovRowLogRatio x w a u) z) -
        markovLogIncrement x w a (markovWindowRatio x w z R P)| ≤
          (hi / (lo + hi)) ^ R * C := by
      unfold markovWindowRatio
      split_ifs with hR
      · let U := P.take (P.length - R)
        let V := P.drop (P.length - R)
        have hUV : U ++ V = P := List.take_append_drop _ _
        have hV : V.length = R := by dsimp [V]; rw [List.length_drop]; omega
        have herr := markovLogIncrement_reset_error hlo hx h1 hw hx' h1' hC hz U V a
        rw [hUV, hV] at herr
        exact herr
      · simpa only [sub_self, abs_zero] using hn
    have h₂ := ih (P ++ [a])
    simp only [List.foldl_append, List.foldl_cons, List.foldl_nil] at h₂
    simp only [markovLogIncrements, markovWindowLogSum, List.length_cons, Nat.cast_add,
      Nat.cast_one]
    have hsplit (a b c d : ℝ) : (a+b)-(c+d) = (a-c)+(b-d) := by ring
    rw [hsplit]
    calc
      _ ≤ _ := abs_add_le _ _
      _ ≤ (hi / (lo + hi)) ^ R * C + (H.length : ℝ) * ((hi / (lo + hi)) ^ R * C) :=
        add_le_add h₁ h₂
      _ = _ := by ring

/-- Equation (19) admits a single uniform length-R window error bound for the tilted
partition itself; all shorter prefixes and the terminal contribution are kept exact. -/
theorem entropyWordLogPartition_window_error {sx sy lo hi C : ℝ}
    (hlo : 0 < lo) (hx : lo ≤ Real.exp sx) (h1 : lo ≤ 1)
    (hx' : Real.exp sx + Real.exp sy ≤ hi) (h1' : 1 + Real.exp sy ≤ hi)
    (hC : Real.log (hi / lo) ≤ C) (hz : |sx| ≤ C) (R : ℕ) (H : List Bool) :
    |Real.log (entropyPartition Finset.univ (fullPathWeight H) (fullPathI H) (fullPathK H)
       sx sy) - markovWindowLogSum (Real.exp sx) (Real.exp sy) sx R [] H| ≤
      (H.length : ℝ) * ((hi / (lo + hi)) ^ R * C) := by
  rw [entropyWordLogPartition_eq_increments]
  exact markovWindowLogSum_error hlo hx h1 (Real.exp_pos _).le hx' h1' hC hz R [] H

#print axioms rowLogRatio_deriv
#print axioms rowLogRatio_derivative_bound
#print axioms rowLogRatio_contraction
#print axioms blockTransfer_interval
#print axioms markovWord_forgets_initial_ratio
#print axioms markovContractionFactor_lt_one
#print axioms logAffine_lipschitz
#print axioms abs_rowLogRatio_le
#print axioms markovWord_ratio_bounded
#print axioms markovLogIncrement_reset_error
#print axioms markovStartPartition_pos
#print axioms markovLogPartition_eq_increments
#print axioms entropyWordLogPartition_eq_increments
#print axioms markovWindowLogSum_error
#print axioms entropyWordLogPartition_window_error
end AIMath.Markov
