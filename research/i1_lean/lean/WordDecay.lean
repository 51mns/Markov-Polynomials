import BlockDecay
import WordFourier

namespace AIMath.Markov.I1
open scoped BigOperators
noncomputable section

def phasedTransition (x w d e : ℝ) (dst mark : Bool) : ℂ :=
  (transitionWeight x w dst mark : ℂ)*phasor (transitionScore d e dst mark)

def phasedTransfer (x w d e : ℝ) (a l r : Bool) : ℂ :=
  ∑ m : Bool, if markAllowed a l r m then phasedTransition x w d e r m else 0

def phasedBlock (x w d e : ℝ) (a h b l r : Bool) : ℂ :=
  ∑ z ∈ blockPaths a h b l r, (blockWeight x w r z : ℂ)*phasor (blockScore d e r z)

set_option maxHeartbeats 4500000 in
/-- Expanding the complex block kernel over endpoints is exactly the same
three-step transfer product as over the reals, with each mark phased. -/
theorem phasedBlock_eq_transfer (x w d e : ℝ) (a h b l r : Bool) :
    phasedBlock x w d e a h b l r =
      ∑ s : Bool, ∑ t : Bool,
        phasedTransfer x w d e a l s * phasedTransfer x w d e h s t *
          phasedTransfer x w d e b t r := by
  cases a <;> cases h <;> cases b <;> cases l <;> cases r <;>
    simp [phasedBlock, phasedTransfer, phasedTransition, blockPaths, Finset.sum_filter,
      Fintype.sum_prod_type, blockAllowed, markAllowed, blockWeight, blockScore,
      transitionWeight, phasor_add] <;> ring

theorem phasedTransfer_norm (x w d e : ℝ) (hx : 0 ≤ x) (hw : 0 ≤ w)
    (a l r : Bool) : ‖phasedTransfer x w d e a l r‖ ≤ blockTransfer x w a l r := by
  unfold phasedTransfer
  calc
    _ ≤ ∑ m : Bool, ‖if markAllowed a l r m then phasedTransition x w d e r m else 0‖ :=
      norm_sum_le _ _
    _ = _ := by
      rw [← choice_sum_eq_transfer]
      apply Finset.sum_congr rfl
      intro m _
      split
      · simp [phasedTransition, phasor_unit, Complex.norm_real, abs_of_nonneg,
          (show 0 ≤ transitionWeight x w r m by cases r <;> cases m <;> simp [transitionWeight, hx, hw])]
      · simp

theorem phasedBlock_norm (a h b l r : Bool) (x w η Λ d e : ℝ)
    (hη : 0 < η) (h1 : η ≤ 1) (hx : η ≤ x) (hw : η ≤ w)
    (h1' : 1 ≤ Λ) (hx' : x ≤ Λ) (hw' : w ≤ Λ)
    (hd : |d| ≤ Real.pi) (he : |e| ≤ Real.pi) :
    let q := η^3/(32*Λ^3)
    ‖phasedBlock x w d e a h b l r‖ ≤
      (∑ z ∈ blockPaths a h b l r, blockWeight x w r z) *
      Real.exp (-(2*q^2/(3*Real.pi^2))*(d^2+e^2)) := by
  let S := blockPaths a h b l r
  let Z := ∑ z ∈ S, blockWeight x w r z
  have hZ : 0 < Z := by
    obtain ⟨hi,_,_⟩ := blockPath_witnesses a h b l r
    apply Finset.sum_pos'
    · intro i _
      exact (show 0 ≤ η^3 by positivity).trans
        (blockWeight_bounds x w η Λ r i hη.le h1 hx hw h1' hx' hw').1
    · exact ⟨_, hi, (show 0 < η^3 by positivity).trans_le
        (blockWeight_bounds x w η Λ r _ hη.le h1 hx hw h1' hx' hw').1⟩
  have hm := conditional_block_modulus a h b l r x w η Λ d e hη h1 hx hw h1' hx' hw' hd he
  dsimp only at hm ⊢
  have hs : (∑ z ∈ S, ((blockWeight x w r z / Z : ℝ) : ℂ)*phasor (blockScore d e r z)) =
      phasedBlock x w d e a h b l r / (Z : ℂ) := by
    unfold phasedBlock
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro z _
    push_cast
    ring
  rw [hs, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hZ, div_le_iff₀ hZ] at hm
  simpa [mul_comm, Z, S] using hm

def phasedSuffix (x w d e : ℝ) : List Bool → Bool → ℂ
  | [], _ => 1
  | a::t, src => ∑ dst : Bool, phasedTransfer x w d e a src dst * phasedSuffix x w d e t dst

theorem phasedSuffix_three (x w d e : ℝ) (a h b : Bool) (t : List Bool) (l : Bool) :
    phasedSuffix x w d e (a::h::b::t) l =
      ∑ r : Bool, phasedBlock x w d e a h b l r * phasedSuffix x w d e t r := by
  simp only [phasedSuffix, phasedBlock_eq_transfer, Finset.mul_sum, Finset.sum_mul]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro s _
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro z _
  apply Finset.sum_congr rfl
  intro r _
  ring

theorem suffixTransfer_three (x w : ℝ) (a h b : Bool) (t : List Bool) (l : Bool) :
    suffixTransfer x w (a::h::b::t) l =
      ∑ r : Bool, (∑ z ∈ blockPaths a h b l r, blockWeight x w r z) * suffixTransfer x w t r := by
  simp only [suffixTransfer, block_partition_transfer, Finset.mul_sum, Finset.sum_mul]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro s _
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro z _
  apply Finset.sum_congr rfl
  intro r _
  ring

theorem phasedSuffix_plain_norm (x w d e : ℝ) (hx : 0 < x) (hw : 0 ≤ w)
    (H : List Bool) (l : Bool) :
    ‖phasedSuffix x w d e H l‖ ≤ suffixTransfer x w H l := by
  induction H generalizing l with
  | nil => simp [phasedSuffix, suffixTransfer]
  | cons a t ih =>
    unfold phasedSuffix suffixTransfer
    apply (norm_sum_le _ _).trans
    apply Finset.sum_le_sum
    intro z _
    rw [norm_mul]
    exact mul_le_mul (phasedTransfer_norm x w d e hx.le hw _ _ _) (ih z)
      (norm_nonneg _) ((norm_nonneg _).trans (phasedTransfer_norm x w d e hx.le hw _ _ _))

/-- Iterate the actual three-letter conditioned kernels. The suffix of
length <3 is handled by the single-letter triangle inequality. -/
theorem phasedSuffix_word_norm (x w η Λ d e : ℝ)
    (hη : 0 < η) (h1 : η ≤ 1) (hx : η ≤ x) (hw : η ≤ w)
    (h1' : 1 ≤ Λ) (hx' : x ≤ Λ) (hw' : w ≤ Λ)
    (hd : |d| ≤ Real.pi) (he : |e| ≤ Real.pi)
    (H : List Bool) (l : Bool) :
    let q := η^3/(32*Λ^3)
    let D := Real.exp (-(2*q^2/(3*Real.pi^2))*(d^2+e^2))
    ‖phasedSuffix x w d e H l‖ ≤ D^(H.length/3) * suffixTransfer x w H l := by
  let q := η^3/(32*Λ^3)
  let D := Real.exp (-(2*q^2/(3*Real.pi^2))*(d^2+e^2))
  change ‖phasedSuffix x w d e H l‖ ≤ D^(H.length/3) * suffixTransfer x w H l
  have hx0 : 0 < x := hη.trans_le hx
  have hw0 : 0 ≤ w := hη.le.trans hw
  match H with
  | [] => simpa using phasedSuffix_plain_norm x w d e hx0 hw0 [] l
  | [a] => simpa using phasedSuffix_plain_norm x w d e hx0 hw0 [a] l
  | [a,h] => simpa using phasedSuffix_plain_norm x w d e hx0 hw0 [a,h] l
  | a::h::b::t =>
    rw [phasedSuffix_three, suffixTransfer_three]
    have hn : (a::h::b::t).length/3 = t.length/3+1 := by simp; omega
    rw [hn, pow_succ, Finset.mul_sum]
    apply (norm_sum_le _ _).trans
    apply Finset.sum_le_sum
    intro r _
    rw [norm_mul]
    have hB := phasedBlock_norm a h b l r x w η Λ d e hη h1 hx hw h1' hx' hw' hd he
    have hT := phasedSuffix_word_norm x w η Λ d e hη h1 hx hw h1' hx' hw' hd he t r
    change ‖phasedSuffix x w d e t r‖ ≤ D^(t.length/3) * suffixTransfer x w t r at hT
    let z := ∑ z ∈ blockPaths a h b l r, blockWeight x w r z
    change ‖phasedBlock x w d e a h b l r‖ ≤ z*D at hB
    change ‖phasedBlock x w d e a h b l r‖ * ‖phasedSuffix x w d e t r‖ ≤
      D^(t.length/3) * D * (z*suffixTransfer x w t r)
    calc
      _ ≤ (z*D) * (D^(t.length/3) * suffixTransfer x w t r) :=
        mul_le_mul hB hT (norm_nonneg _) ((norm_nonneg _).trans hB)
      _ = _ := by ring
termination_by H.length

def suffixPhasedWeight (x w d e : ℝ) (H : List Bool) (l : Bool)
    (p : SuffixChoice H) : ℂ :=
  (pathMonomial x w H l p : ℂ) * phasor (d*(suffixI H p : ℝ) + e*(suffixK H p : ℝ))

theorem suffixPhasedWeight_cons (x w d e : ℝ) (a : Bool) (t : List Bool)
    (src dst mark : Bool) (p : SuffixChoice t) :
    suffixPhasedWeight x w d e (a::t) src ((dst,mark),p) =
      (if markAllowed a src dst mark then phasedTransition x w d e dst mark else 0) *
        suffixPhasedWeight x w d e t dst p := by
  have hs :
      d*(suffixI (a::t) ((dst,mark),p) : ℝ) + e*(suffixK (a::t) ((dst,mark),p) : ℝ) =
        transitionScore d e dst mark + (d*(suffixI t p : ℝ)+e*(suffixK t p : ℝ)) := by
    cases dst <;> cases mark <;> simp [transitionScore, suffixI, suffixK] <;> ring
  unfold suffixPhasedWeight phasedTransition
  rw [pathMonomial_cons, hs, phasor_add]
  split <;> push_cast <;> ring

/-- The exact complex transfer recursion equals the original fixed marked
path sum, not merely a surrogate dominated by the same real matrix. -/
theorem phasedSuffix_path_sum (x w d e : ℝ) (H : List Bool) (l : Bool) :
    (∑ p : SuffixChoice H, suffixPhasedWeight x w d e H l p) =
      phasedSuffix x w d e H l := by
  induction H generalizing l with
  | nil =>
    simp [suffixPhasedWeight, pathMonomial, suffixAllowed, suffixI, suffixK, phasor, phasedSuffix]
    change Fintype.card Unit = 1
    simp
  | cons a t ih =>
    change (∑ p : (Bool × Bool) × SuffixChoice t, suffixPhasedWeight x w d e (a::t) l p) = _
    simp only [Fintype.sum_prod_type, suffixPhasedWeight_cons, ← Finset.mul_sum, ih, phasedSuffix]
    apply Finset.sum_congr rfl
    intro dst _
    rw [← Finset.sum_mul]
    rfl

theorem phase_as_phasor (p : Point) (d e : ℝ) :
    phase p d e = phasor (d*(p.1 : ℝ)+e*(p.2 : ℝ)) := by
  rw [phasor_add]
  unfold phase mode phasor
  push_cast
  congr 2 <;> ring

def startPhased (x d : ℝ) (b : Bool) : ℂ :=
  if b then (x : ℂ) * phasor d else 1

theorem word_phi_as_phasedSuffix (H : List Bool) (c : Point) (sx sy d e : ℝ) :
    phi (wordSites H c) (siteProbability H c sx sy) d e =
      ((phasor (-(d*(c.1 : ℝ)+e*(c.2 : ℝ)))) / (wordZ H sx sy : ℂ)) *
        ∑ l : Bool, startPhased (Real.exp sx) d l *
          phasedSuffix (Real.exp sx) (Real.exp sy) d e H l := by
  rw [word_phi_eq_path_sum]
  simp only [FullPath, Fintype.sum_prod_type, ← phasedSuffix_path_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro l _
  apply Finset.sum_congr rfl
  intro p _
  unfold wordPathTerm suffixPhasedWeight
  rw [phase_as_phasor]
  have hscore : d*((centeredSite H c (l,p)).1 : ℝ)+e*((centeredSite H c (l,p)).2 : ℝ) =
     -(d*(c.1 : ℝ)+e*(c.2 : ℝ)) +
       ((if l then d else 0) + (d*(suffixI H p : ℝ)+e*(suffixK H p : ℝ))) := by
    simp only [centeredSite, Int.cast_sub, fullPathI, fullPathK, Int.cast_add, Int.cast_natCast]
    cases l <;> simp <;> ring
  have hmass : fullPathWeight H (l,p) * Real.exp
      (sx * (fullPathI H (l,p) : ℝ) + sy * (fullPathK H (l,p) : ℝ)) =
      (if l then Real.exp sx else 1) * pathMonomial (Real.exp sx) (Real.exp sy) H l p := by
    have ep (s : ℝ) (n : ℕ) : Real.exp (s * (n : ℝ)) = Real.exp s ^ n := by
      rw [mul_comm, Real.exp_nat_mul]
    cases h : suffixAllowed H l p
    · simp [fullPathWeight, pathMonomial, h]
    · cases l <;> simp [fullPathWeight, pathMonomial, h, fullPathI, fullPathK,
        mul_add, Real.exp_add, ep, mul_assoc]
  rw [hmass, hscore, phasor_add, phasor_add]
  have hz : phasor 0 = 1 := by simp [phasor]
  cases l <;> simp [startPhased, hz] <;> ring

/-- Exact word-level uniform torus modulus bound for the tilted Markov
characteristic function. No asymptotic analytic estimate is assumed. -/
theorem word_phi_norm_torus (H : List Bool) (c : Point) (sx sy η Λ d e : ℝ)
    (hη : 0 < η) (h1 : η ≤ 1) (hx : η ≤ Real.exp sx) (hw : η ≤ Real.exp sy)
    (h1' : 1 ≤ Λ) (hx' : Real.exp sx ≤ Λ) (hw' : Real.exp sy ≤ Λ)
    (hd : |d| ≤ Real.pi) (he : |e| ≤ Real.pi) :
    let q := η^3/(32*Λ^3)
    let D := Real.exp (-(2*q^2/(3*Real.pi^2))*(d^2+e^2))
    ‖phi (wordSites H c) (siteProbability H c sx sy) d e‖ ≤ D^(H.length/3) := by
  let q := η^3/(32*Λ^3)
  let D := Real.exp (-(2*q^2/(3*Real.pi^2))*(d^2+e^2))
  let x := Real.exp sx
  let w := Real.exp sy
  have hZ : 0 < wordZ H sx sy := entropyWordPartition_pos _ _ _
  change ‖phi (wordSites H c) (siteProbability H c sx sy) d e‖ ≤ D^(H.length/3)
  rw [word_phi_as_phasedSuffix, norm_mul, norm_div, phasor_unit, Complex.norm_real,
     Real.norm_eq_abs, abs_of_pos hZ, one_div_mul_eq_div, div_le_iff₀ hZ]
  have hW : wordZ H sx sy = ∑ l : Bool, (if l then x else 1)*suffixTransfer x w H l := by
    unfold wordZ
    rw [entropyPartition_word_transfer]
    simp only [x,w,suffixTransfer_matrix]
  rw [hW, Finset.mul_sum]
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro l _
  rw [norm_mul]
  have hnorm : ‖startPhased x d l‖ = if l then x else 1 := by
    cases l <;> simp [startPhased, phasor_unit, x]
  rw [hnorm]
  have ht := phasedSuffix_word_norm x w η Λ d e hη h1 hx hw h1' hx' hw' hd he H l
  change ‖phasedSuffix x w d e H l‖ ≤ D^(H.length/3) * suffixTransfer x w H l at ht
  have hn : 0 ≤ (if l then x else 1) := by split <;> positivity
  exact (mul_le_mul_of_nonneg_left ht hn).trans_eq (by ring)

/-- The manuscript's simpler Gaussian-form torus estimate; every word
of length at least three has enough complete blocks. -/
theorem word_phi_gaussian_torus (H : List Bool) (c : Point) (sx sy η Λ d e : ℝ)
    (hη : 0 < η) (h1 : η ≤ 1) (hx : η ≤ Real.exp sx) (hw : η ≤ Real.exp sy)
    (h1' : 1 ≤ Λ) (hx' : Real.exp sx ≤ Λ) (hw' : Real.exp sy ≤ Λ)
    (hd : |d| ≤ Real.pi) (he : |e| ≤ Real.pi) (hL : 3 ≤ H.length) :
    let q := η^3/(32*Λ^3)
    ‖phi (wordSites H c) (siteProbability H c sx sy) d e‖ ≤
      Real.exp (-(q^2/(9*Real.pi^2)) * (H.length : ℝ) * (d^2+e^2)) := by
  dsimp only
  apply (word_phi_norm_torus H c sx sy η Λ d e hη h1 hx hw h1' hx' hw' hd he).trans
  dsimp only
  rw [← Real.exp_nat_mul]
  apply Real.exp_le_exp.mpr
  have hn : H.length ≤ 6*(H.length/3) := by omega
  have hn' : (H.length:ℝ) ≤ 6*((H.length/3:ℕ):ℝ) := by exact_mod_cast hn
  have hh := mul_le_mul_of_nonneg_left hn'
    (show 0 ≤ ((η^3/(32*Λ^3))^2/(9*Real.pi^2)) * (d^2+e^2) by positivity)
  linarith only [show ((H.length/3:ℕ):ℝ) * (-(2*(η^3/(32*Λ^3))^2/(3*Real.pi^2)) * (d^2+e^2)) =
    - ((η^3/(32*Λ^3))^2/(9*Real.pi^2) * (d^2+e^2)) * (6*((H.length/3:ℕ):ℝ)) by ring,
    show -( (η^3/(32*Λ^3))^2/(9*Real.pi^2)) * (H.length:ℝ) * (d^2+e^2) =
      - (((η^3/(32*Λ^3))^2/(9*Real.pi^2)) * (d^2+e^2)) * (H.length:ℝ) by ring, hh]

#print axioms word_phi_gaussian_torus
#print axioms word_phi_norm_torus
#print axioms phasedSuffix_path_sum
#print axioms word_phi_as_phasedSuffix
#print axioms phasedSuffix_plain_norm
#print axioms phasedSuffix_word_norm
#print axioms phasedBlock_eq_transfer
#print axioms phasedTransfer_norm
#print axioms phasedBlock_norm
#print axioms phasedSuffix_three
#print axioms suffixTransfer_three
end
end AIMath.Markov.I1
