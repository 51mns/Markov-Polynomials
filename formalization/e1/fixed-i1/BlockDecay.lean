import BlockTorus

namespace AIMath.Markov.I1
open scoped BigOperators
noncomputable section

theorem phasor_difference_norm (x y : ℝ) :
    ‖phasor x - phasor y‖ = chord (x-y) := by
  have h : phasor x = phasor y * phasor (x-y) := by rw [← phasor_add]; congr 1; ring
  unfold chord
  conv_lhs => rw [h]
  rw [← mul_sub_one, norm_mul, phasor_unit, one_mul]

/-- Three atoms give a frequency-dependent deficit of the squared norm.
Use exactly the previously certified variance inequality on each of the
two real coordinate projections of the unit circle. -/
theorem three_atom_deficit {ι : Type*} [DecidableEq ι] (S : Finset ι) (p F : ι → ℝ)
    (i j k : ι) (hi : i ∈ S) (hj : j ∈ S) (hk : k ∈ S)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hp : ∀ a ∈ S, 0 ≤ p a) (hsum : ∑ a ∈ S, p a = 1)
    (q : ℝ) (hq : 0 ≤ q) (hq' : q ≤ 1/4)
    (hpi : q ≤ p i) (hpj : q ≤ p j) (hpk : q ≤ p k) :
    q^2*(chord (F j-F i)^2 + chord (F k-F i)^2) ≤
      1 - ‖∑ a ∈ S, (p a : ℂ)*phasor (F a)‖^2 := by
  let Z := fun a => phasor (F a)
  let m := ∑ a ∈ S, (p a : ℂ)*Z a
  have hRe := three_atom_variance S p (fun a => (Z a).re) i j k hi hj hk
    hij hik hjk hp hsum q hq hq' hpi hpj hpk
  have hIm := three_atom_variance S p (fun a => (Z a).im) i j k hi hj hk
    hij hik hjk hp hsum q hq hq' hpi hpj hpk
  have hmr : m.re = ∑ a ∈ S, p a * (Z a).re := by
    simp [m, Complex.re_sum, Complex.mul_re]
  have hmi : m.im = ∑ a ∈ S, p a * (Z a).im := by
    simp [m, Complex.im_sum, Complex.mul_im]
  have hsecond : (∑ a ∈ S, p a * (Z a).re^2) + (∑ a ∈ S, p a * (Z a).im^2) = 1 := by
    rw [← Finset.sum_add_distrib, ← hsum]
    apply Finset.sum_congr rfl
    intro a _
    rw [← mul_add]
    have h : (Z a).re^2 + (Z a).im^2 = 1 := by
      simpa [Complex.normSq_apply, pow_two] using
        (show Complex.normSq (Z a) = 1 by simp [Z, Complex.normSq_eq_norm_sq, phasor_unit])
    rw [h, mul_one]
  have hd (a : ι) :
      chord (F a-F i)^2 = ((Z a).re-(Z i).re)^2 + ((Z a).im-(Z i).im)^2 := by
    rw [← phasor_difference_norm, Complex.sq_norm, Complex.normSq_apply]
    simp [Z, Complex.sub_re, Complex.sub_im, pow_two]
  change _ ≤ 1 - ‖m‖^2
  rw [hd j, hd k, Complex.sq_norm, Complex.normSq_apply, ← pow_two, ← pow_two, hmr, hmi]
  nlinarith only [hRe, hIm, hsecond]

theorem norm_le_exp_of_deficit (z : ℂ) (u : ℝ) (h : u ≤ 1 - ‖z‖^2) :
    ‖z‖ ≤ Real.exp (-u/2) := by
  apply le_of_pow_le_pow_left₀ two_ne_zero (by positivity)
  simp only [pow_two]
  rw [← Real.exp_add, show -u/2 + -u/2 = -u by ring, ← pow_two]
  linarith [Real.add_one_le_exp (-u)]

/-- Uniform modulus bound for an actual conditioned three-letter block,
with the existing finite block probabilities and exact witness atoms. -/
theorem conditional_block_modulus (a h b l r : Bool) (x w η Λ d e : ℝ)
    (hη : 0 < η) (h1 : η ≤ 1) (hx : η ≤ x) (hw : η ≤ w)
    (h1' : 1 ≤ Λ) (hx' : x ≤ Λ) (hw' : w ≤ Λ)
    (hd : |d| ≤ Real.pi) (he : |e| ≤ Real.pi) :
    let S := blockPaths a h b l r
    let W := blockWeight x w r
    let Z := ∑ j ∈ S, W j
    let q := η^3/(32*Λ^3)
    ‖∑ j ∈ S, ((W j / Z : ℝ) : ℂ)*phasor (blockScore d e r j)‖ ≤
      Real.exp (- (2*q^2/(3*Real.pi^2)) * (d^2+e^2)) := by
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
    have hΛ3 : 1 ≤ Λ^3 := one_le_pow₀ h1'
    have hη3 : η^3 ≤ 1 := pow_le_one₀ hη.le h1
    apply (div_le_iff₀ (by positivity : 0 < 32 * Λ ^ 3)).2
    linarith
  have hnorm : ∑ z ∈ S, p z = 1 := by
    change ∑ z ∈ S, W z / Z = 1
    rw [← Finset.sum_div]
    exact div_self hZ.ne'
  have hdef := three_atom_deficit S p F i j k hi hj hk hij hik hjk
    (fun u _ => div_nonneg (hn u) hZ.le) hnorm q hq hq' (hp i) (hp j) (hp k)
  have hgeom := marked_block_torus_separation h r d e hd he
  change (4/(3*Real.pi^2))*(d^2+e^2) ≤
    chord (F j-F i)^2 + chord (F k-F i)^2 at hgeom
  have hfin := norm_le_exp_of_deficit _ _
    ((mul_le_mul_of_nonneg_left hgeom (sq_nonneg q)).trans hdef)
  convert hfin using 2; ring

#print axioms phasor_difference_norm
#print axioms three_atom_deficit
#print axioms norm_le_exp_of_deficit
#print axioms conditional_block_modulus
end
end AIMath.Markov.I1
