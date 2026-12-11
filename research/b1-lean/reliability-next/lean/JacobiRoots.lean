import RolleInterval
import RodriguesIdentity

namespace AIMath.Markov

open Polynomial
open scoped BigOperators

noncomputable def jacobiStrip (r s : ℕ) : ℝ[X] :=
  ∑ j ∈ Finset.range (r+1), C (jacobiCoeff r s j) * X^j

private theorem deriv_degree_real (p : ℝ[X]) (hp : 0 < p.natDegree) :
    p.derivative.natDegree = p.natDegree - 1 := by
  have hd := Polynomial.degree_derivative_eq p hp
  exact Polynomial.natDegree_eq_of_degree_eq_some hd

private theorem iterate_deriv_degree_real (p : ℝ[X]) (n : ℕ) (hn : n ≤ p.natDegree) :
    ((Polynomial.derivative^[n]) p).natDegree = p.natDegree - n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', deriv_degree_real, ih (by omega)]
    · omega
    · rw [ih (by omega)]
      omega

private theorem rodrigues_residual (r s : ℕ) (hrs : r ≤ s) :
    (jacobiHomogeneous r s).natDegree = r ∧
    (jacobiHomogeneous r s).Splits (RingHom.id ℝ) ∧
    ∀ x ∈ (jacobiHomogeneous r s).roots, x ∈ Set.Icc (0 : ℝ) 1 := by
  let p : ℝ[X] := X^(r+1) * (X-C 1)^s
  let f : ℝ[X] := (Polynomial.derivative^[r]) p
  let H := jacobiHomogeneous r s
  let A : ℝ[X] := C ((r+1).factorial : ℝ) * X * (X-C 1)^(s-r)
  have hd1 : ((X : ℝ[X]) - 1).natDegree = 1 := by
    simpa using Polynomial.natDegree_X_sub_C (1 : ℝ)
  have hd : p.natDegree = r+1+s := by
    dsimp [p]
    rw [Polynomial.natDegree_mul (pow_ne_zero _ Polynomial.X_ne_zero)
      (pow_ne_zero _ (Polynomial.X_sub_C_ne_zero _))]
    simp [hd1]
  have hfd : f.natDegree = s + 1 := by
    dsimp [f]
    rw [iterate_deriv_degree_real _ _ (by omega)]
    omega
  have hfn : f ≠ 0 := by intro h; rw [h, Polynomial.natDegree_zero] at hfd; omega
  have hidentity : f = A * H := rodrigues_identity r s hrs
  have hprod : A*H ≠ 0 := hidentity ▸ hfn
  have hdprod : f.natDegree = A.natDegree + H.natDegree := by
    rw [hidentity, Polynomial.natDegree_mul (left_ne_zero_of_mul hprod) (right_ne_zero_of_mul hprod)]
  have hAd : A.natDegree = 1 + (s-r) := by
    dsimp [A]
    rw [Polynomial.natDegree_mul
      (mul_ne_zero (Polynomial.C_ne_zero.mpr (by exact_mod_cast (Nat.factorial_ne_zero (r+1))))
        Polynomial.X_ne_zero)
      (pow_ne_zero _ (Polynomial.X_sub_C_ne_zero _)),
      Polynomial.natDegree_C_mul (by exact_mod_cast (Nat.factorial_ne_zero (r+1)))]
    simp [hd1]
  obtain ⟨hsplit, hint⟩ : f.Splits (RingHom.id ℝ) ∧
      ∀ x ∈ f.roots, x ∈ Set.Icc (0 : ℝ) 1 := rodrigues_seed_roots r s r
  rw [hidentity] at hsplit hint
  have hH := (Polynomial.splits_of_splits_mul _ hprod hsplit).2
  refine ⟨?_, hH, ?_⟩
  · change H.natDegree = r
    omega
  · intro x hx
    apply hint
    rw [Polynomial.roots_mul hprod]
    exact Multiset.mem_add.2 (Or.inr hx)

private theorem jacobi_transform (r s : ℕ) (z : ℝ) (hz : z ≠ 1) :
    (z-1)^r * (jacobiHomogeneous r s).eval (z/(z-1)) = (jacobiStrip r s).eval z := by
  have hden : z - 1 ≠ 0 := sub_ne_zero.mpr hz
  have hy : z/(z-1)-1 = 1/(z-1) := by field_simp; ring
  simp only [jacobiHomogeneous, jacobiStrip, Polynomial.eval_finset_sum,
    Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_sub,
    Polynomial.eval_X, Finset.mul_sum, hy]
  apply Finset.sum_congr rfl
  intro j hj
  have hj' : j ≤ r := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  have hpow : (z-1)^r = (z-1)^j * (z-1)^(r-j) := by
    rw [← pow_add, Nat.add_sub_of_le hj']
  rw [hpow, div_pow, div_pow, one_pow]
  field_simp

private theorem jacobiStrip_pos (r s : ℕ) {z : ℝ} (hz : 0 ≤ z) :
    0 < (jacobiStrip r s).eval z := by
  simp only [jacobiStrip, Polynomial.eval_finset_sum, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
  apply Finset.sum_pos'
  · intro j _
    exact mul_nonneg (by unfold jacobiCoeff; positivity) (pow_nonneg hz _)
  · exact ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ _), by simp [jacobiCoeff]⟩

private noncomputable def mobiusFactor (u : ℝ) : ℝ[X] := C (1-u) * X + C u

private theorem mobius_product_eval (r s : ℕ) (hrs : r ≤ s) :
    jacobiStrip r s = C (jacobiHomogeneous r s).leadingCoeff *
      ((jacobiHomogeneous r s).roots.map mobiusFactor).prod := by
  obtain ⟨hdeg, hsplit, _⟩ := rodrigues_residual r s hrs
  let K := jacobiHomogeneous r s
  have hc : K.roots.card = r := (Polynomial.splits_iff_card_roots.1 hsplit).trans hdeg
  apply Polynomial.eq_of_infinite_eval_eq
  refine (Set.infinite_univ.diff (Set.finite_singleton (1 : ℝ))).mono ?_
  intro z hz
  have hz₁ : z ≠ 1 := fun h => hz.2 (Set.mem_singleton_iff.2 h)
  have hn : z - 1 ≠ 0 := sub_ne_zero.mpr hz₁
  change (jacobiStrip r s).eval z = (C K.leadingCoeff * (K.roots.map mobiusFactor).prod).eval z
  rw [← jacobi_transform r s z hz₁]
  have hprod : K = C K.leadingCoeff * (K.roots.map (fun u => X - C u)).prod :=
    Polynomial.eq_prod_roots_of_splits_id hsplit
  change (z-1)^r * K.eval (z/(z-1)) = _
  conv_lhs => rw [hprod]
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_multiset_prod,
    Multiset.map_map, Function.comp_apply, Polynomial.eval_sub, Polynomial.eval_X]
  rw [← hc]
  have step (u : ℝ) : (z-1) * (z/(z-1) - u) = (mobiusFactor u).eval z := by
    simp only [mobiusFactor, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X]
    field_simp
    ring
  suffices (z-1)^K.roots.card * (K.roots.map (fun u => z/(z-1) - u)).prod =
      (K.roots.map (fun u => (mobiusFactor u).eval z)).prod by
    rw [mul_left_comm, this]
  generalize K.roots = roots
  induction roots using Multiset.induction_on with
  | empty => simp
  | cons u roots ih =>
      simp only [Multiset.card_cons, Multiset.map_cons, Multiset.prod_cons, pow_succ]
      rw [← step u, ← ih]
      ring

private theorem mobius_product_splits (roots : Multiset ℝ) :
    ((roots.map mobiusFactor).prod).Splits (RingHom.id ℝ) := by
  induction roots using Multiset.induction_on with
  | empty => simpa using Polynomial.splits_one (RingHom.id ℝ)
  | cons u roots ih =>
      simp only [Multiset.map_cons, Multiset.prod_cons]
      apply Polynomial.splits_mul _ _ ih
      apply Polynomial.splits_of_natDegree_le_one _
      unfold mobiusFactor
      refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ (by simp))
      exact Polynomial.natDegree_mul_le.trans (by simp)

/-- The Jacobi hypergeometric numerator splits over ℝ, with strictly negative
    roots, including the constant case. No orthogonality axiom is used. -/
theorem jacobiStrip_splits_negative (r s : ℕ) (hrs : r ≤ s) :
    (jacobiStrip r s).Splits (RingHom.id ℝ) ∧
    ∀ z ∈ (jacobiStrip r s).roots, z < 0 := by
  constructor
  · rw [mobius_product_eval r s hrs]
    exact Polynomial.splits_mul _ (Polynomial.splits_C _ _) (mobius_product_splits _)
  · intro z hz
    by_contra hn
    exact (ne_of_gt (jacobiStrip_pos r s (not_lt.mp hn)))
      (Polynomial.isRoot_of_mem_roots hz)

#print axioms jacobiStrip_splits_negative

end AIMath.Markov
