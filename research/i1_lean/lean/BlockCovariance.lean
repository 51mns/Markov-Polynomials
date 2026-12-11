import FiniteTilt

namespace AIMath.Markov

open scoped BigOperators

/-- Two internal states and the three mark bits. The endpoint states are parameters. -/
abbrev BlockPath := Bool × Bool × Bool × Bool × Bool

def markAllowed (letter src dst mark : Bool) : Bool :=
  !mark || (src == letter && dst == letter)

def blockAllowed (a h b left right : Bool) : BlockPath → Bool
  | (s, t, i, j, k) =>
      markAllowed a left s i && markAllowed h s t j && markAllowed b t right k

def blockPaths (a h b left right : Bool) : Finset BlockPath :=
  Finset.univ.filter (fun path => blockAllowed a h b left right path = true)

def transitionScore (d e : ℝ) (dst mark : Bool) : ℝ :=
  if mark then e else if dst then d else 0

def blockScore (d e : ℝ) (right : Bool) : BlockPath → ℝ
  | (s, t, i, j, k) =>
      transitionScore d e s i + transitionScore d e t j + transitionScore d e right k

def transitionWeight (x w : ℝ) (dst mark : Bool) : ℝ :=
  if mark then w else if dst then x else 1

def blockWeight (x w : ℝ) (right : Bool) : BlockPath → ℝ
  | (s, t, i, j, k) =>
      transitionWeight x w s i * transitionWeight x w t j * transitionWeight x w right k

theorem blockPath_card_le (a h b l r : Bool) : (blockPaths a h b l r).card ≤ 32 := by
  calc
    _ ≤ (Finset.univ : Finset BlockPath).card := Finset.card_filter_le _ _
    _ = 32 := by decide

theorem blockPath_witnesses (a h b l r : Bool) :
    (h, h, false, false, false) ∈ blockPaths a h b l r ∧
    (!h, h, false, false, false) ∈ blockPaths a h b l r ∧
    (h, h, false, true, false) ∈ blockPaths a h b l r := by
  cases h <;> simp [blockPaths, blockAllowed, markAllowed]

theorem blockWeight_bounds (x w η Λ : ℝ) (r : Bool) (z : BlockPath)
    (hη : 0 ≤ η) (h1 : η ≤ 1) (hx : η ≤ x) (hw : η ≤ w)
    (h1' : 1 ≤ Λ) (hx' : x ≤ Λ) (hw' : w ≤ Λ) :
    η ^ 3 ≤ blockWeight x w r z ∧ blockWeight x w r z ≤ Λ ^ 3 := by
  have hval (v mark : Bool) : η ≤ transitionWeight x w v mark ∧
      transitionWeight x w v mark ≤ Λ := by
    cases v <;> cases mark <;> simp_all [transitionWeight]
  obtain ⟨s, t, i, j, k⟩ := z
  obtain ⟨hs, hs'⟩ := hval s i
  obtain ⟨ht, ht'⟩ := hval t j
  obtain ⟨hr, hr'⟩ := hval r k
  simp only [blockWeight, pow_succ, pow_zero, one_mul]
  exact ⟨mul_le_mul (mul_le_mul hs ht hη (hη.trans hs)) hr hη
      (mul_nonneg (hη.trans hs) (hη.trans ht)),
    mul_le_mul (mul_le_mul hs' ht' (hη.trans ht) (by linarith)) hr'
      (hη.trans hr) (by positivity)⟩

section Variance

variable {ι : Type*} [DecidableEq ι]

/-- A lower bound from three distinct atoms, in terms of their two score differences. -/
theorem three_atom_variance (S : Finset ι) (p f : ι → ℝ) (i j k : ι)
    (hi : i ∈ S) (hj : j ∈ S) (hk : k ∈ S) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hp : ∀ a ∈ S, 0 ≤ p a) (hsum : ∑ a ∈ S, p a = 1)
    (q : ℝ) (hq : 0 ≤ q) (hq' : q ≤ 1 / 4)
    (pi : q ≤ p i) (pj : q ≤ p j) (pk : q ≤ p k) :
    q ^ 2 * ((f j - f i) ^ 2 + (f k - f i) ^ 2) ≤
      (∑ a ∈ S, p a * (f a) ^ 2) - (∑ a ∈ S, p a * f a) ^ 2 := by
  let μ := ∑ a ∈ S, p a * f a
  have hcenter :
      (∑ a ∈ S, p a * (f a - μ) ^ 2) = (∑ a ∈ S, p a * (f a) ^ 2) - μ ^ 2 := by
    calc
      _ = ∑ a ∈ S, (p a * (f a) ^ 2 - (p a * f a) * (2 * μ) + p a * μ ^ 2) := by
        apply Finset.sum_congr rfl
        intro a _
        ring
      _ = _ := by
        rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.sum_mul, hsum]
        change (∑ a ∈ S, p a * (f a) ^ 2) - μ * (2 * μ) + 1 * μ ^ 2 = _
        ring
  have hsub : ({i,j,k} : Finset ι) ⊆ S := by
    intro a ha
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl | rfl <;> assumption
  have hsel := Finset.sum_le_sum_of_subset_of_nonneg hsub
    (fun a ha _ => mul_nonneg (hp a ha) (sq_nonneg (f a - μ)))
  have hpicks :
      p i * (f i - μ) ^ 2 + p j * (f j - μ) ^ 2 + p k * (f k - μ) ^ 2 ≤
        ∑ a ∈ S, p a * (f a - μ) ^ 2 := by
    simpa [hij, hik, hjk, add_assoc] using hsel
  have hdiag1 := mul_le_mul_of_nonneg_right pi (sq_nonneg (f i - μ))
  have hdiag2 := mul_le_mul_of_nonneg_right pj (sq_nonneg (f j - μ))
  have hdiag3 := mul_le_mul_of_nonneg_right pk (sq_nonneg (f k - μ))
  let D := (f j - f i) ^ 2 + (f k - f i) ^ 2
  have hD : 0 ≤ D := by unfold D; positivity
  have hgeom : D ≤ 4 * ((f i - μ) ^ 2 + (f j - μ) ^ 2 + (f k - μ) ^ 2) := by
    unfold D
    nlinarith [sq_nonneg (f j + f i - 2 * μ), sq_nonneg (f k + f i - 2 * μ)]
  have hgeom' := mul_le_mul_of_nonneg_left hgeom hq
  have hsmall := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hq' hq) hD
  rw [← hcenter]
  change q ^ 2 * D ≤ _
  nlinarith only [hdiag1, hdiag2, hdiag3, hgeom', hsmall, hpicks]

end Variance

theorem block_directional_variance (a h b l r : Bool) (x w η Λ d e : ℝ)
    (hη : 0 < η) (h1 : η ≤ 1) (hx : η ≤ x) (hw : η ≤ w)
    (h1' : 1 ≤ Λ) (hx' : x ≤ Λ) (hw' : w ≤ Λ) :
    let S := blockPaths a h b l r
    let W := blockWeight x w r
    let F := blockScore d e r
    let q := η ^ 3 / (32 * Λ ^ 3)
    q ^ 2 * (d ^ 2 + e ^ 2) / 3 ≤
      deriv (deriv (fun t => Real.log (moment S W F 0 t))) 0 := by
  let S := blockPaths a h b l r
  let W := blockWeight x w r
  let F := blockScore d e r
  let Z := ∑ i ∈ S, W i
  let p := fun i => W i / Z
  let q := η ^ 3 / (32 * Λ ^ 3)
  let i : BlockPath := (h,h,false,false,false)
  let j : BlockPath := (!h,h,false,false,false)
  let k : BlockPath := (h,h,false,true,false)
  obtain ⟨hi,hj,hk⟩ : i ∈ S ∧ j ∈ S ∧ k ∈ S := blockPath_witnesses a h b l r
  have hij : i ≠ j := by cases h <;> decide
  have hik : i ≠ k := by cases h <;> decide
  have hjk : j ≠ k := by cases h <;> decide
  have hbound (z : BlockPath) : η ^ 3 ≤ W z ∧ W z ≤ Λ ^ 3 :=
    blockWeight_bounds x w η Λ r z hη.le h1 hx hw h1' hx' hw'
  have hn (z : BlockPath) : 0 ≤ W z := le_trans (by positivity) (hbound z).1
  have hpos (z : BlockPath) : 0 < W z := lt_of_lt_of_le (by positivity) (hbound z).1
  have hZ : 0 < Z := Finset.sum_pos' (fun u _ => hn u) ⟨i, hi, hpos i⟩
  have hZmax : Z ≤ 32 * Λ ^ 3 := by
    calc
      Z ≤ ∑ u ∈ S, Λ ^ 3 := Finset.sum_le_sum (fun u _ => (hbound u).2)
      _ = (S.card : ℝ) * Λ ^ 3 := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (by
        exact_mod_cast blockPath_card_le a h b l r) (by positivity)
  have hp (z : BlockPath) : q ≤ p z :=
    (div_le_div_of_nonneg_left (by positivity) hZ hZmax).trans
      (div_le_div_of_nonneg_right (hbound z).1 hZ.le)
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have hq' : q ≤ 1/4 := by
    dsimp [q]
    have hΛ : 0 < Λ := by linarith
    have hΛ3 : 1 ≤ Λ ^ 3 := one_le_pow₀ h1'
    have hη3 : η ^ 3 ≤ 1 := pow_le_one₀ hη.le h1
    apply (div_le_iff₀ (by positivity : 0 < 32 * Λ ^ 3)).2
    linarith
  have hnorm : ∑ z ∈ S, p z = 1 := by
    change ∑ z ∈ S, W z / Z = 1
    rw [← Finset.sum_div]
    exact div_self (ne_of_gt hZ)
  have hvar := three_atom_variance S p F i j k hi hj hk hij hik hjk
    (fun u _ => div_nonneg (hn u) hZ.le) hnorm q hq hq' (hp i) (hp j) (hp k)
  have hgeom : (d ^ 2 + e ^ 2) / 3 ≤ (F j - F i) ^ 2 + (F k - F i) ^ 2 := by
    dsimp [F, i, j, k]
    cases h <;> cases r <;> simp only [Bool.not_true, Bool.not_false, blockScore, transitionScore,
      Bool.false_eq_true, ite_false, ite_true] <;>
      nlinarith [sq_nonneg (2*d-e)]
  have hv := (mul_le_mul_of_nonneg_left hgeom (sq_nonneg q)).trans hvar
  have hdr := (hasDerivAt_deriv_log_partition S W F 0 (fun u _ => hn u) ⟨i,hi,hpos i⟩).deriv
  have hmoment (m : ℕ) : moment S W F m 0 / Z = ∑ u ∈ S, p u * F u ^ m := by
    unfold moment
    simp only [zero_mul, Real.exp_zero, mul_one]
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro u _
    dsimp [p]
    ring
  have hzero : moment S W F 0 0 = Z := by simp [moment, Z]
  rw [hzero, hmoment 2, hmoment 1] at hdr
  simp only [pow_one] at hdr
  change q ^ 2 * (d ^ 2 + e ^ 2) / 3 ≤ _
  rw [hdr]
  nlinarith only [hv]

/-- Transfer entry after summing the ordinary and allowed marked choices. -/
noncomputable def blockTransfer (x w : ℝ) (letter l r : Bool) : ℝ :=
  (if r then x else 1) + if l = letter ∧ r = letter then w else 0

set_option maxHeartbeats 4500000 in
/-- Exhausting the three marks and two internal states recovers the product
    of the three transfer entries with fixed endpoints. -/
theorem block_partition_transfer (a h b l r : Bool) (x w : ℝ) :
    (∑ z ∈ blockPaths a h b l r, blockWeight x w r z) =
    ∑ s : Bool, ∑ t : Bool,
      blockTransfer x w a l s * blockTransfer x w h s t * blockTransfer x w b t r := by
  cases a <;> cases h <;> cases b <;> cases l <;> cases r <;>
    simp [blockPaths, Finset.sum_filter, Fintype.sum_prod_type, blockAllowed,
      markAllowed, blockWeight, transitionWeight, blockTransfer] <;> ring

/-- A lower bound on the within-condition directional variance survives
    averaging over any finite distribution of endpoint conditions. -/
theorem variance_after_conditioning {ι : Type*} (S : Finset ι) (p mean variance : ι → ℝ)
    (L : ℝ) (hp : ∀ i ∈ S, 0 ≤ p i) (hp1 : ∑ i ∈ S, p i = 1)
    (hL : ∀ i ∈ S, L ≤ variance i) :
    L ≤ (∑ i ∈ S, p i * (variance i + mean i ^ 2)) - (∑ i ∈ S, p i * mean i) ^ 2 := by
  let μ := ∑ i ∈ S, p i * mean i
  have hv : L ≤ ∑ i ∈ S, p i * variance i := by
    calc
      L = (∑ i ∈ S, p i) * L := by rw [hp1, one_mul]
      _ = ∑ i ∈ S, p i * L := Finset.sum_mul _ _ _
      _ ≤ _ := Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hL i hi) (hp i hi)
  have hs : 0 ≤ ∑ i ∈ S, p i * (mean i - μ)^2 :=
    Finset.sum_nonneg fun i hi => mul_nonneg (hp i hi) (sq_nonneg _)
  have heq : (∑ i ∈ S, p i * (mean i - μ)^2) = (∑ i ∈ S, p i * mean i^2) - μ^2 := by
    calc
      _ = ∑ i ∈ S, (p i * mean i^2 - (p i * mean i) * (2 * μ) + p i * μ ^ 2) := by
        apply Finset.sum_congr rfl
        intro i _
        ring
      _ = _ := by
        rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.sum_mul, hp1]
        change (∑ i ∈ S, p i * mean i ^ 2) - μ * (2*μ) + 1 * μ^2 = _
        ring
  rw [heq] at hs
  simp only [mul_add, Finset.sum_add_distrib]
  change L ≤ _ - μ^2
  linarith

#print axioms block_directional_variance
#print axioms three_atom_variance
#print axioms block_partition_transfer
#print axioms variance_after_conditioning

end AIMath.Markov
