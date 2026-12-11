import JacobiRoots
import NormalizedConvolution

namespace AIMath.Markov

open Polynomial
open scoped BigOperators

noncomputable def stripCore (r s n : ℕ) : ℝ[X] :=
  ∑ j ∈ Finset.range (r+1), C (jacobiCoeff r s j * 4^j) * X^j * (1+X)^(2*(n-j))

private theorem eval_stripCore (r s n : ℕ) (hn : r ≤ n) (z : ℝ) (hz : 1 + z ≠ 0) :
    (stripCore r s n).eval z =
      (1+z)^(2*n) * (jacobiStrip r s).eval (4*z/(1+z)^2) := by
  simp only [stripCore, jacobiStrip, Polynomial.eval_finset_sum, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_add,
    Polynomial.eval_one, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  have hj' := (Nat.le_of_lt_succ (Finset.mem_range.mp hj)).trans hn
  have hpower : (1+z)^(2*n) = (1+z)^(2*(n-j)) * ((1+z)^2)^j := by
    rw [← pow_mul, ← pow_add]
    congr 1
    omega
  rw [hpower, div_pow, mul_pow]
  field_simp

private noncomputable def stripQuadratic (u : ℝ) : ℝ[X] := C 4 * X - C u * (1+X)^2

private theorem split_stripQuadratic (u : ℝ) (hu : u < 0) :
    (stripQuadratic u).Splits (RingHom.id ℝ) := by
  let c : ℝ := 4 / (-u)
  let b : ℝ := 2+c
  have hb : 2 < b := by
    have h : 0 < c := div_pos (by norm_num) (neg_pos.mpr hu)
    dsimp [b]
    linarith
  have hb' : 0 ≤ b^2-4 := by nlinarith
  let d := Real.sqrt (b^2-4)
  let x := (-b+d)/2
  let y := (-b-d)/2
  have hd : d^2 = b^2-4 := Real.sq_sqrt hb'
  have hbmul : (-u)*b = (-u)*2+4 := by dsimp [b, c]; field_simp [hu.ne]; ring
  have hid : stripQuadratic u = C (-u) * (X-C x) * (X-C y) := by
    apply Polynomial.funext
    intro z
    simp only [stripQuadratic, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_sub,
      Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_one, Polynomial.eval_X]
    dsimp [x,y]
    have hq := congrArg (fun t : ℝ => u*t) hd
    have hl := congrArg (fun t : ℝ => z*t) hbmul
    nlinarith only [hq, hl]
  rw [hid]
  exact Polynomial.splits_mul _ (Polynomial.splits_mul _ (Polynomial.splits_C _ _)
    (Polynomial.splits_X_sub_C _)) (Polynomial.splits_X_sub_C _)

private theorem split_stripQuads (roots : Multiset ℝ) (h : ∀ x ∈ roots, x < 0) :
    ((roots.map stripQuadratic).prod).Splits (RingHom.id ℝ) := by
  induction roots using Multiset.induction_on with
  | empty => simpa using Polynomial.splits_one (RingHom.id ℝ)
  | cons a roots ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons]
    exact Polynomial.splits_mul _ (split_stripQuadratic a (h a (by simp)))
      (ih (fun x hx => h x (by simp [hx])))

private theorem stripCore_product (r s n : ℕ) (hrs : r ≤ s) (hn : r ≤ n) :
    let H := jacobiStrip r s
    stripCore r s n = C H.leadingCoeff * (1+X)^(2*(n-H.roots.card)) *
      (H.roots.map stripQuadratic).prod := by
  let H := jacobiStrip r s
  obtain ⟨hsplit, _⟩ := jacobiStrip_splits_negative r s hrs
  have hd : H.natDegree ≤ r := by
    unfold H jacobiStrip
    apply Polynomial.natDegree_sum_le_of_forall_le
    intro j hj
    exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans
      (Nat.le_of_lt_succ (Finset.mem_range.mp hj))
  let q := H.roots.card
  have hq : q ≤ n := (Polynomial.card_roots' H).trans (hd.trans hn)
  change stripCore r s n = C H.leadingCoeff * (1+X)^(2*(n-q)) *
    (H.roots.map stripQuadratic).prod
  apply Polynomial.eq_of_infinite_eval_eq
  refine (Set.infinite_univ.diff (Set.finite_singleton (-1 : ℝ))).mono ?_
  intro z hz
  have hz0 : 1+z ≠ 0 := by
    intro h
    apply hz.2
    exact Set.mem_singleton_iff.2 (by linarith)
  change (stripCore r s n).eval z =
    (C H.leadingCoeff * (1+X)^(2*(n-q)) * (H.roots.map stripQuadratic).prod).eval z
  rw [eval_stripCore r s n hn z hz0]
  have hid : H = C H.leadingCoeff * (H.roots.map (fun u => X-C u)).prod :=
    Polynomial.eq_prod_roots_of_splits_id hsplit
  change (1+z)^(2*n) * H.eval (4*z/(1+z)^2) = _
  conv_lhs => rw [hid]
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_multiset_prod,
    Multiset.map_map, Function.comp_apply, Polynomial.eval_sub, Polynomial.eval_X,
    Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_one]
  have hpow : (1+z)^(2*n) = (1+z)^(2*(n-q)) * ((1+z)^2)^q := by
    rw [← pow_mul, ← pow_add]
    congr 1
    omega
  rw [hpow]
  have step (u : ℝ) : (1+z)^2 * (4*z/(1+z)^2-u) = (stripQuadratic u).eval z := by
    simp only [stripQuadratic, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_X]
    field_simp
  suffices ((1+z)^2)^q * (H.roots.map (fun u => 4*z/(1+z)^2-u)).prod =
      (H.roots.map (fun u => (stripQuadratic u).eval z)).prod by
    rw [← this]
    ring
  dsimp [q]
  generalize H.roots = roots
  induction roots using Multiset.induction_on with
  | empty => simp
  | cons u roots ih =>
      simp only [Multiset.card_cons, Multiset.map_cons, Multiset.prod_cons, pow_succ]
      rw [← step u, ← ih]
      ring

noncomputable def stripNumerator (m v : ℕ) : ℝ[X] :=
  C 4 * (C (m : ℝ) + C (v : ℝ) * X) *
    stripCore (min (m-1) (v-1)) (max (m-1) (v-1)) (m-1)

theorem stripNumerator_splits (m v : ℕ) :
    (stripNumerator m v).Splits (RingHom.id ℝ) := by
  let r := min (m-1) (v-1)
  let s := max (m-1) (v-1)
  have hrs : r ≤ s := by dsimp [r,s]; omega
  have hmn : r ≤ m-1 := min_le_left _ _
  change (C 4 * (C (m : ℝ) + C (v : ℝ) * X) * stripCore r s (m-1)).Splits _
  rw [stripCore_product r s (m-1) hrs hmn]
  have hlin : (C (m : ℝ) + C (v : ℝ) * X).Splits (RingHom.id ℝ) := by
    apply Polynomial.splits_of_natDegree_le_one _
    exact (Polynomial.natDegree_add_le _ _).trans
      (max_le (by simp) (Polynomial.natDegree_mul_le.trans (by simp)))
  have hx : ((1 : ℝ[X]) + X).Splits (RingHom.id ℝ) := by
    exact Polynomial.splits_of_natDegree_le_one _ ((Polynomial.natDegree_add_le _ _).trans (by simp))
  exact Polynomial.splits_mul _ (Polynomial.splits_mul _ (Polynomial.splits_C _ _) hlin)
    (Polynomial.splits_mul _
      (Polynomial.splits_mul _ (Polynomial.splits_C _ _) (Polynomial.splits_pow _ hx _))
      (split_stripQuads _ (jacobiStrip_splits_negative r s hrs).2))

private theorem stripCore_eval_pos (r s n : ℕ) {z : ℝ} (hz : 0 ≤ z) :
    0 < (stripCore r s n).eval z := by
  simp only [stripCore, Polynomial.eval_finset_sum, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_add,
    Polynomial.eval_one]
  apply Finset.sum_pos'
  · intro j _
    unfold jacobiCoeff
    positivity
  · exact ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ _), by
      simp only [jacobiCoeff, Nat.choose_zero_right, Nat.cast_one, Nat.cast_zero, zero_add,
        mul_one, div_one, pow_zero, one_mul, Nat.sub_zero]
      positivity⟩

theorem stripNumerator_eval_pos (m v : ℕ) (hm : 0 < m) {z : ℝ} (hz : 0 ≤ z) :
    0 < (stripNumerator m v).eval z := by
  simp only [stripNumerator, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_C,
    Polynomial.eval_X]
  have hcore := stripCore_eval_pos (min (m-1) (v-1)) (max (m-1) (v-1)) (m-1) hz
  have hmR : 0 < (m : ℝ) := by exact_mod_cast hm
  positivity

theorem stripNumerator_splits_negative (m v : ℕ) (hm : 0 < m) :
    (stripNumerator m v).Splits (RingHom.id ℝ) ∧
    ∀ x ∈ (stripNumerator m v).roots, x < 0 := by
  refine ⟨stripNumerator_splits m v, ?_⟩
  intro x hx
  by_contra hh
  exact (stripNumerator_eval_pos m v hm (not_lt.mp hh)).ne'
    (Polynomial.isRoot_of_mem_roots hx)

#print axioms stripNumerator_splits_negative

end AIMath.Markov
