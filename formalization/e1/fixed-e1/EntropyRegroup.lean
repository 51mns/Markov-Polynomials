import EntropyRealLimit

namespace AIMath.Markov

open Filter
open scoped BigOperators Topology

abbrev MarkovWindowKey (R : ℕ) := (Fin R → Bool) × Bool

def markovEncodeWindow (R : ℕ) (V : List Bool) (a : Bool) : MarkovWindowKey R :=
  (fun i => V[i.val]?.getD false, a)

private theorem markovDecodeEncode (R : ℕ) (V : List Bool) (a : Bool) (hV : V.length = R) :
    List.ofFn (markovEncodeWindow R V a).1 = V := by
  apply List.ext_getElem
  · simp [hV]
  · intro i h₁ h₂
    simp [markovEncodeWindow, List.getElem?_eq_getElem h₂]

noncomputable def markovWindowKeyWeight (x w : ℝ) {R : ℕ}
    (k : MarkovWindowKey R) : ℝ :=
  markovLogIncrement x w k.2
    ((List.ofFn k.1).foldl (fun u a => markovRowLogRatio x w a u) 0)

def markovLateWindowKeys (R : ℕ) : List Bool → List Bool → List (MarkovWindowKey R)
  | _, [] => []
  | P, a :: H =>
      if R ≤ P.length then
        markovEncodeWindow R (P.drop (P.length - R)) a :: markovLateWindowKeys R (P ++ [a]) H
      else markovLateWindowKeys R (P ++ [a]) H

noncomputable def markovWindowRemainder (x w z : ℝ) (R : ℕ) :
    List Bool → List Bool → ℝ
  | P, [] => Real.log (1 + Real.exp (P.foldl (fun u a => markovRowLogRatio x w a u) z))
  | P, a :: H =>
    (if P.length < R then
      markovLogIncrement x w a (P.foldl (fun u a => markovRowLogRatio x w a u) z) else 0) +
    markovWindowRemainder x w z R (P ++ [a]) H

theorem markovWindowLogSum_eq_keys_add_remainder (x w z : ℝ) (R : ℕ) (P H : List Bool) :
    markovWindowLogSum x w z R P H =
      ((markovLateWindowKeys R P H).map (markovWindowKeyWeight x w)).sum +
      markovWindowRemainder x w z R P H := by
  induction H generalizing P with
  | nil => simp [markovWindowLogSum, markovLateWindowKeys, markovWindowRemainder]
  | cons a H ih =>
    simp only [markovWindowLogSum, markovLateWindowKeys, markovWindowRemainder, ih, markovWindowRatio]
    by_cases h : R ≤ P.length
    · have hV : (P.drop (P.length - R)).length = R := by rw [List.length_drop]; omega
      simp only [h, if_true, not_lt_of_ge h, if_false, List.map_cons, List.sum_cons, zero_add]
      unfold markovWindowKeyWeight
      rw [markovDecodeEncode _ _ _ hV]
      rw [← add_assoc]
      rfl
    · simp only [h, if_false, lt_of_not_ge h, if_true]
      ring

theorem window_key_sum_grouped {ι : Type*} [Fintype ι] [BEq ι] [LawfulBEq ι]
    (keys : List ι) (weight : ι → ℝ) :
    (keys.map weight).sum = ∑ i, (keys.count i : ℝ) * weight i := by
  classical
  induction keys with
  | nil => simp
  | cons k keys ih =>
    simp only [List.map_cons, List.sum_cons, ih, List.count_cons]
    have hsplit (i : ι) :
        ((keys.count i + (if k == i then 1 else 0) : ℕ) : ℝ) * weight i =
          (keys.count i : ℝ) * weight i + (if k = i then weight i else 0) := by
      by_cases h : k = i <;> simp [h, add_mul]
    simp_rw [hsplit, Finset.sum_add_distrib]
    rw [add_comm]
    congr 1
    simp

/-- Exact regrouping of fixed-window increments by the finite dictionary of
R preceding bits and one current bit. The start and end terms are isolated. -/
theorem markovWindowLogSum_eq_histogram (x w z : ℝ) (R : ℕ) (P H : List Bool) :
    markovWindowLogSum x w z R P H =
      (∑ i : MarkovWindowKey R, ((markovLateWindowKeys R P H).count i : ℝ) *
        markovWindowKeyWeight x w i) + markovWindowRemainder x w z R P H := by
  rw [markovWindowLogSum_eq_keys_add_remainder, window_key_sum_grouped]

/-- The remainder contains at most R−P.length short-prefix terms and one
terminal term, uniformly for arbitrary remaining word length. -/
theorem markovWindowRemainder_bound (x w z D E : ℝ) (R : ℕ) (P H : List Bool)
    (hD : 0 ≤ D)
    (hsmall : ∀ (U : List Bool) (a : Bool),
      |markovLogIncrement x w a (U.foldl (fun u a => markovRowLogRatio x w a u) z)| ≤ D)
    (hterminal : ∀ U : List Bool,
      |Real.log (1 + Real.exp (U.foldl (fun u a => markovRowLogRatio x w a u) z))| ≤ E) :
    |markovWindowRemainder x w z R P H| ≤ ((R - P.length : ℕ) : ℝ) * D + E := by
  induction H generalizing P with
  | nil =>
    have hnn : 0 ≤ ((R - P.length : ℕ) : ℝ) * D := by positivity
    simpa only [markovWindowRemainder] using (hterminal P).trans
      (le_add_of_nonneg_left hnn)
  | cons a H ih =>
    have hl : (P ++ [a]).length = P.length + 1 := by simp
    have ht := ih (P ++ [a])
    rw [hl] at ht
    by_cases hP : P.length < R
    · simp only [markovWindowRemainder, if_pos hP]
      have hlen : R - P.length = (R - (P.length+1)) + 1 := by omega
      calc
        _ ≤ _ := abs_add_le _ _
        _ ≤ D + (((R - (P.length+1) : ℕ) : ℝ) * D + E) := add_le_add (hsmall P a) ht
        _ = _ := by rw [hlen, Nat.cast_add, Nat.cast_one]; ring
    · simp only [markovWindowRemainder, if_neg hP, zero_add]
      rwa [Nat.sub_eq_zero_of_le (by omega : R ≤ P.length+1),
        ← Nat.sub_eq_zero_of_le (by omega : R ≤ P.length)] at ht

theorem markovLogIncrement_abs_bound {x w lo hi C z : ℝ}
    (hlo : 0 < lo) (hx : lo ≤ x) (h1 : lo ≤ 1) (hw : 0 ≤ w)
    (hx' : x + w ≤ hi) (h1' : 1 + w ≤ hi) (hz : |z| ≤ C) (a : Bool) :
    |markovLogIncrement x w a z| ≤ |Real.log lo| + |Real.log (hi * (1 + Real.exp C))| := by
  have h₁ := blockTransfer_interval hx h1 hw hx' h1' a false false
  have h₂ := blockTransfer_interval hx h1 hw hx' h1' a true false
  have hhi := hlo.trans_le (h₁.1.trans h₁.2)
  have he := Real.exp_pos z
  have he' := Real.exp_le_exp.mpr (le_trans (le_abs_self _) hz)
  have hp : 0 ≤ blockTransfer x w a true false * Real.exp z :=
    mul_nonneg (hlo.le.trans h₂.1) he.le
  have hl : Real.log lo ≤ markovLogIncrement x w a z :=
    Real.log_le_log hlo (h₁.1.trans (le_add_of_nonneg_right hp))
  have hu : markovLogIncrement x w a z ≤ Real.log (hi * (1 + Real.exp C)) := by
    apply Real.log_le_log (add_pos_of_pos_of_nonneg (hlo.trans_le h₁.1) hp)
    calc
      _ ≤ hi + hi * Real.exp C := add_le_add h₁.2
        (mul_le_mul h₂.2 he' he.le hhi.le)
      _ = _ := by ring
  exact abs_le.mpr ⟨by linarith [neg_abs_le (Real.log lo), abs_nonneg (Real.log (hi * (1+Real.exp C)))],
    by linarith [le_abs_self (Real.log (hi * (1+Real.exp C))), abs_nonneg (Real.log lo)]⟩

theorem markovBox_window_bounds (M : ℝ) (hM : 0 ≤ M) :
    ∃ D E : ℝ, 0 ≤ D ∧ 0 ≤ E ∧ ∀ (p : ℝ × ℝ), p ∈ pressureBox M →
      ∀ (R : ℕ), (∀ k : MarkovWindowKey R,
        |markovWindowKeyWeight (Real.exp p.1) (Real.exp p.2) k| ≤ D) ∧
        (∀ H : List Bool, |markovWindowRemainder (Real.exp p.1) (Real.exp p.2) p.1 R [] H|
          ≤ (R : ℝ) * D + E) := by
  let lo := Real.exp (-M)
  let hi := 1 + 2 * Real.exp M
  let C := Real.log (hi / lo)
  let D := |Real.log lo| + |Real.log (hi * (1 + Real.exp C))|
  let E := Real.log (1 + Real.exp C)
  have hlo : 0 < lo := Real.exp_pos _
  have hhi : 0 < hi := by dsimp [hi]; positivity
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hE : 0 ≤ E := Real.log_nonneg (by linarith [Real.exp_pos C])
  have hC : M ≤ C := by
    have hhi1 : 1 ≤ hi := by dsimp [hi]; linarith [Real.exp_pos M]
    have hlog := Real.log_nonneg hhi1
    dsimp [C, lo]
    rw [Real.log_div hhi.ne' (Real.exp_pos _).ne', Real.log_exp]
    linarith
  refine ⟨D,E,hD,hE,?_⟩
  rintro ⟨sx,sy⟩ hp R
  change |sx| ≤ M ∧ |sy| ≤ M at hp
  have h1 : lo ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hx : lo ≤ Real.exp sx := Real.exp_le_exp.mpr (abs_le.mp hp.1).1
  have hxbase : Real.exp sx ≤ Real.exp M := Real.exp_le_exp.mpr (abs_le.mp hp.1).2
  have hybase : Real.exp sy ≤ Real.exp M := Real.exp_le_exp.mpr (abs_le.mp hp.2).2
  have hw := (Real.exp_pos sy).le
  have hx' : Real.exp sx + Real.exp sy ≤ hi := by dsimp [hi]; linarith
  have h1' : 1 + Real.exp sy ≤ hi := by dsimp [hi]; linarith [Real.exp_pos M]
  have Hratio (z : ℝ) (hz : |z| ≤ C) (U : List Bool) :=
    markovWord_ratio_bounded hlo hx h1 hw hx' h1' (le_refl C) hz U
  have hsmall (z : ℝ) (hz : |z| ≤ C) (U : List Bool) (a : Bool) :=
    markovLogIncrement_abs_bound hlo hx h1 hw hx' h1' (Hratio z hz U) a
  refine ⟨fun k => hsmall 0 (by simpa using hM.trans hC) (List.ofFn k.1) k.2,?_⟩
  intro H
  have hsx := hp.1.trans hC
  have hterminal (U : List Bool) :
      |Real.log (1 + Real.exp (U.foldl (fun u a => markovRowLogRatio
        (Real.exp sx) (Real.exp sy) a u) sx))| ≤ E := by
    let s := U.foldl (fun u a => markovRowLogRatio (Real.exp sx) (Real.exp sy) a u) sx
    have hsc : s ≤ C := (le_abs_self s).trans (Hratio sx hsx U)
    have hs₀ : 0 ≤ Real.log (1 + Real.exp s) := Real.log_nonneg (by linarith [Real.exp_pos s])
    rw [show U.foldl _ sx = s from rfl, abs_of_nonneg hs₀]
    exact Real.log_le_log (by positivity) (add_le_add_left (Real.exp_le_exp.mpr hsc) 1)
  simpa using markovWindowRemainder_bound (Real.exp sx) (Real.exp sy) sx D E R [] H hD
    (hsmall sx hsx) hterminal

noncomputable def normalizedLateWindowCount (H : ℕ → List Bool) (b : ℕ → ℝ)
    (R n : ℕ) (k : MarkovWindowKey R) : ℝ :=
  ((markovLateWindowKeys R [] (H n)).count k : ℝ) / b n

/-- Real compact-uniform pressure convergence now reduces solely to the convergence
of ordinary fixed-window counts in the specified words. All regrouping, tilt bounds,
denominator normalization, and short/terminal remainder estimates are discharged. -/
theorem normalizedPressure_uniformLimit_of_lateWindowCounts
    (H : ℕ → List Bool) (b : ℕ → ℝ)
    (M K : ℝ) (hM : 0 ≤ M) (hb : ∀ n, 0 < b n)
    (hbInf : Tendsto b atTop atTop) (hHK : ∀ n, ((H n).length : ℝ) / b n ≤ K)
    (limits : ∀ R, MarkovWindowKey R → ℝ)
    (hcount : ∀ R k, Tendsto (fun n => normalizedLateWindowCount H b R n k)
      atTop (𝓝 (limits R k))) :
    ∃ f, TendstoUniformlyOn (normalizedEntropyPressure H b) f atTop (pressureBox M) := by
  obtain ⟨D,E,hD,_,hBox⟩ := markovBox_window_bounds M hM
  refine normalizedPressure_uniformLimit_of_block_frequencies H b M K hM hb hHK
    MarkovWindowKey (normalizedLateWindowCount H b) limits
    (fun _ k p => markovWindowKeyWeight (Real.exp p.1) (Real.exp p.2) k) (fun _ => D)
    (fun R n => ((R : ℝ)*D + E) / b n) (fun _ => hD)
    (fun R k p hp => (hBox p hp R).1 k) hcount
    (fun _ => tendsto_const_nhds.div_atTop hbInf) ?_
  intro R n p hp
  rw [normalizedEntropyWindow, markovWindowLogSum_eq_histogram, add_div]
  simp only [normalizedLateWindowCount, div_eq_mul_inv, Finset.sum_mul,
    mul_right_comm _ (b n)⁻¹, add_sub_cancel_left]
  rw [← div_eq_mul_inv, abs_div, abs_of_pos (hb n)]
  exact div_le_div_of_nonneg_right ((hBox p hp R).2 (H n)) (hb n).le

#print axioms markovWindowLogSum_eq_keys_add_remainder
#print axioms window_key_sum_grouped
#print axioms markovWindowLogSum_eq_histogram
#print axioms markovWindowRemainder_bound
#print axioms markovLogIncrement_abs_bound
#print axioms markovBox_window_bounds
#print axioms normalizedPressure_uniformLimit_of_lateWindowCounts
end AIMath.Markov
