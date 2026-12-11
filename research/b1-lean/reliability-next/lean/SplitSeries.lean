import StripNumerator
import Mathlib.Algebra.Polynomial.Reverse

namespace AIMath.Markov

open Polynomial
open scoped BigOperators

private noncomputable def polyFactors (g : ℝ) : List ℝ → ℝ[X]
  | [] => C g
  | c::cs => (1 + C c * X) * polyFactors g cs

private theorem polyFactors_powerSeries (g : ℝ) (cs : List ℝ) :
    ((polyFactors g cs : ℝ[X]) : PowerSeries ℝ) = factoredSeries g cs := by
  induction cs with
  | nil => simp [polyFactors, factoredSeries]
  | cons c cs ih => simp [polyFactors, factoredSeries, linearFactor, ih]

private theorem normalized_factor (u : ℝ) (hu : u < 0) :
    (X-C u : ℝ[X]) = C (-u) * (1+C (1/(-u))*X) := by
  have h : (-u) * (1/(-u)) = 1 := by field_simp [hu.ne]
  rw [mul_add, mul_one, ← mul_assoc, ← map_mul, h, map_one, one_mul, C_neg]
  ring

private noncomputable def rootParameters (roots : List ℝ) : List ℝ :=
  roots.map (fun u => 1/(-u))

private theorem normalize_poly_roots (roots : List ℝ) (h : ∀ u ∈ roots, u < 0) (g : ℝ) :
    C g * (roots.map (fun u => X-C u)).prod =
      polyFactors (g * (roots.map Neg.neg).prod) (rootParameters roots) := by
  induction roots generalizing g with
  | nil => simp [polyFactors, rootParameters]
  | cons u rest ih =>
    simp only [List.map_cons, List.prod_cons, rootParameters, polyFactors]
    have hu := h u (by simp)
    have hrest : ∀ v ∈ rest, v < 0 := fun v hv => h v (by simp [hv])
    have hre := ih hrest (g*(-u))
    unfold rootParameters at hre
    rw [← mul_assoc g (-u) _, ← hre, normalized_factor u hu, map_mul]
    ring

private theorem polyFactors_eval_zero (g : ℝ) (cs : List ℝ) : (polyFactors g cs).eval 0 = g := by
  induction cs with
  | nil => simp [polyFactors]
  | cons c cs ih => simp [polyFactors, ih]

private theorem factor_poly_of_negative_roots {p : ℝ[X]} (hs : p.Splits (RingHom.id ℝ))
    (hroots : ∀ u ∈ p.roots, u < 0) :
    ∃ cs : List ℝ, (∀ c ∈ cs, 0 < c) ∧ p = polyFactors (p.eval 0) cs := by
  let rs := p.roots.toList
  have h : ∀ u ∈ rs, u < 0 := fun u hu => hroots u (by simpa [rs] using hu)
  have hp := Polynomial.eq_prod_roots_of_splits_id hs
  have he : C p.leadingCoeff * (rs.map (fun u => X-C u)).prod = p := by
    rw [← Multiset.prod_coe, ← Multiset.map_coe]
    simpa only [rs, Multiset.coe_toList] using hp.symm
  let g := p.leadingCoeff * (rs.map Neg.neg).prod
  have hp' : p = polyFactors g (rootParameters rs) := by
    rw [← normalize_poly_roots rs h]
    exact he.symm
  have h0 : p.eval 0 = g := by
    rw [hp', polyFactors_eval_zero]
  refine ⟨rootParameters rs, ?_, ?_⟩
  · intro c hc
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hc
    exact div_pos one_pos (neg_pos.mpr (h u hu))
  · rw [h0]
    exact hp'

theorem factor_series_of_negative_roots {p : ℝ[X]} (hs : p.Splits (RingHom.id ℝ))
    (hroots : ∀ u ∈ p.roots, u < 0) :
    ∃ cs : List ℝ, (∀ c ∈ cs, 0 ≤ c) ∧
      (p : PowerSeries ℝ) = factoredSeries (p.eval 0) cs := by
  obtain ⟨cs, hcs, he⟩ := factor_poly_of_negative_roots hs hroots
  exact ⟨cs, fun c hc => (hcs c hc).le,
    (congrArg (fun p : ℝ[X] => (p : PowerSeries ℝ)) he).trans
      (polyFactors_powerSeries _ _)⟩

private theorem reverse_positive_linear (c : ℝ) (hc : 0 < c) :
    (1 + C c * X : ℝ[X]).reverse = C c * (1 + C (1/c) * X) := by
  have hn : (1 + C c * X : ℝ[X]).natDegree = 1 := by
    rw [Polynomial.natDegree_add_eq_right_of_natDegree_lt]
    · exact Polynomial.natDegree_C_mul_X _ hc.ne'
    · rw [Polynomial.natDegree_C_mul_X _ hc.ne', Polynomial.natDegree_one]
      decide
  have hc1 : c * (1/c) = 1 := by field_simp [hc.ne']
  rw [mul_add, mul_one, ← mul_assoc, ← map_mul, hc1, map_one, one_mul]
  ext n
  rw [Polynomial.coeff_reverse, hn]
  cases n with
  | zero => simp [Polynomial.coeff_one]
  | succ n =>
      cases n with
      | zero => simp [Polynomial.revAt_le (Nat.le_refl 1)]
      | succ n =>
        rw [Polynomial.revAt_eq_self_of_lt (by omega : 1 < n + 1 + 1)]
        simp [Polynomial.coeff_one, Polynomial.coeff_X]

private theorem polyFactors_scale (d g : ℝ) (cs : List ℝ) :
    C d * polyFactors g cs = polyFactors (d*g) cs := by
  induction cs with
  | nil => simp [polyFactors, map_mul]
  | cons c cs ih =>
    simp only [polyFactors]
    rw [← ih]
    ring

private theorem reverse_polyFactors (g : ℝ) (cs : List ℝ) (hc : ∀ c ∈ cs, 0 < c) :
    (polyFactors g cs).reverse = polyFactors (g * cs.prod) (cs.map (1/·)) := by
  induction cs with
  | nil => simp [polyFactors]
  | cons c cs ih =>
    simp only [polyFactors, List.prod_cons, List.map_cons, Polynomial.reverse_mul_of_domain]
    rw [reverse_positive_linear c (hc c (by simp)), ih (fun a ha => hc a (by simp [ha]))]
    rw [mul_left_comm g c _, ← polyFactors_scale c (g * cs.prod)]
    ring

private theorem positive_product (cs : List ℝ) (hc : ∀ c ∈ cs, 0 < c) : 0 < cs.prod := by
  induction cs with
  | nil => simp
  | cons c cs ih =>
    exact mul_pos (hc c (by simp)) (ih (fun a ha => hc a (by simp [ha])))

open PowerSeries in
theorem reversed_strip_coefficients_strictLC (m v : ℕ) (hm : 0 < m) (n : ℕ) :
    let f := ((stripNumerator m v).reverse : PowerSeries ℝ) * (invOneSubPow ℝ (2*m)).val
    coeff n f * coeff (n+2) f < (coeff (n+1) f)^2 := by
  have ⟨hs, hroots⟩ := stripNumerator_splits_negative m v hm
  obtain ⟨cs, hc, he⟩ := factor_poly_of_negative_roots hs hroots
  let g := (stripNumerator m v).eval 0
  have hgp : 0 < g * cs.prod :=
    mul_pos (stripNumerator_eval_pos m v hm le_rfl) (positive_product cs hc)
  dsimp only
  have heq :
      ((stripNumerator m v).reverse : PowerSeries ℝ) =
        factoredSeries (g * cs.prod) (cs.map (1/·)) := by
    change stripNumerator m v = polyFactors g cs at he
    rw [he, reverse_polyFactors g cs hc, polyFactors_powerSeries]
  rw [heq, show 2*m = (2*m-1)+1 by omega]
  apply factored_negative_binomial_strictLC _ (by omega) _ hgp
  intro c h
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp h
  exact (div_pos one_pos (hc a ha)).le

open PowerSeries in
/-- The explicit residue-one strip numerator, combined with the negative-binomial
    denominator, gives strictly log-concave coefficients at every depth.
    The source-to-strip identification is a separate theorem. -/
theorem explicit_strip_coefficients_strictLC (m v : ℕ) (hm : 0 < m) (n : ℕ) :
    let p := (stripNumerator m v : PowerSeries ℝ)
    let f := p * (invOneSubPow ℝ (2*m)).val
    coeff n f * coeff (n+2) f < (coeff (n+1) f)^2 := by
  have ⟨hs, hroots⟩ := stripNumerator_splits_negative m v hm
  obtain ⟨cs, hcs, he⟩ := factor_series_of_negative_roots hs hroots
  simp only
  rw [he, show 2*m = (2*m-1)+1 by omega]
  exact factored_negative_binomial_strictLC _ (by omega) _
    (stripNumerator_eval_pos m v hm le_rfl) cs hcs n

#print axioms factor_series_of_negative_roots
#print axioms explicit_strip_coefficients_strictLC
#print axioms reversed_strip_coefficients_strictLC

end AIMath.Markov
