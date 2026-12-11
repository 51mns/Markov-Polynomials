import BoundaryBands

namespace AIMath.Markov

open Polynomial

noncomputable section

theorem cohn_coefficient_nonneg (ls : List Bool) (p : ℕ × ℕ) : 0 ≤ cohnUV ls p := by
  let raw : AddMonoidAlgebra ℕ (ℕ × ℕ) :=
    cohnNumerator (AddMonoidAlgebra.single (1,0) 1) (AddMonoidAlgebra.single (0,1) 1) ls
  let f : AddMonoidAlgebra ℕ (ℕ × ℕ) →+* CoeffUV :=
    AddMonoidAlgebra.mapRangeRingHom (ℕ × ℕ) (Nat.castRingHom ℤ)
  have he : f raw = cohnUV ls := by
    simp [raw, cohnUV, map_cohn_numerator, f]
  rw [← he]
  rw [AddMonoidAlgebra.mapRangeRingHom_apply]
  exact Int.natCast_nonneg (raw p)

theorem christoffel_height_projection_polynomial {a b : ℕ} (hab : a.Coprime b)
    (hlt : a < b) (h₂ : b < a+a) :
    heightProjection a b (cohnUV (christoffelInternal a b)) =
      (sandwich (uncompressedBlocks a (b-a) (b-a) (christoffelBlocks a (b-a)))).toLaurent := by
  obtain ⟨hbal, hw, hcount, hlength⟩ := christoffel_balanced_blocks hab hlt h₂
  rw [cohn_uv_height_projection _ _ _ hcount hlength, map_sandwich, blocks_laurent _ _ _ _ hbal]
  simp [Nat.cast_sub hlt.le, hw]

theorem christoffel_coeff_eq_zero_at_negative_height {a b : ℕ} (hab : a.Coprime b)
    (hlt : a < b) (h₂ : b < a+a) (p : ℕ × ℕ) (hneg : heightUV a b p < 0) :
    cohnUV (christoffelInternal a b) p = 0 := by
  let c := cohnUV (christoffelInternal a b)
  let h := heightUV a b p
  have he := christoffel_height_projection_polynomial hab hlt h₂
  have hh : heightProjection a b c h = 0 := by
    change (heightProjection a b (cohnUV (christoffelInternal a b))) h = 0
    rw [he]
    apply Finsupp.notMem_support_iff.mp
    rw [LaurentPolynomial.toLaurent_support]
    intro hm
    obtain ⟨n, _, hn⟩ := Finset.mem_map.mp hm
    have hn' : (n : ℤ) = h := hn
    omega
  by_contra hn
  have hp : p ∈ c.support := Finsupp.mem_support_iff.mpr hn
  have hh' : ∑ q ∈ c.support, Finsupp.single (heightUV a b q) (c q) h = 0 := by
    rw [heightProjection, Finsupp.mapDomain, Finsupp.sum_apply] at hh
    exact hh
  have hle := Finset.single_le_sum
    (f := fun q => Finsupp.single (heightUV a b q) (c q) h)
    (fun q _ => by
      change 0 ≤ Finsupp.single (heightUV a b q) (c q) h
      rw [Finsupp.single_apply]
      split_ifs <;> first | exact cohn_coefficient_nonneg _ _ | simp)
    hp
  rw [hh'] at hle
  change Finsupp.single h (c p) h ≤ 0 at hle
  rw [Finsupp.single_eq_same] at hle
  exact hn (le_antisymm hle (cohn_coefficient_nonneg _ _))

private def axisMonomial (keepU : Bool) : Multiplicative (ℕ × ℕ) →* ℤ[X] where
  toFun p := if keepU then X^p.toAdd.1 * 0^p.toAdd.2 else 0^p.toAdd.1 * X^p.toAdd.2
  map_one' := by cases keepU <;> simp
  map_mul' p q := by
    cases keepU <;> dsimp <;> rw [pow_add, pow_add] <;> ring

private def axisMap (keepU : Bool) : CoeffUV →+* ℤ[X] :=
  (AddMonoidAlgebra.lift ℤ (ℕ × ℕ) ℤ[X] (axisMonomial keepU)).toRingHom

private theorem axisMap_coeff (u : Bool) (c : CoeffUV) (n : ℕ) :
    ((axisMap u) c).coeff n = c (if u then (n,0) else (0,n)) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add, coeff_add, ha, hb]; rfl
  | single p k =>
    rcases p with ⟨i,j⟩
    change ((AddMonoidAlgebra.lift ℤ (ℕ × ℕ) ℤ[X] (axisMonomial u))
      (AddMonoidAlgebra.single (i,j) k)).coeff n = _
    rw [AddMonoidAlgebra.lift_single, Finsupp.single_apply]
    cases u <;> cases i <;> cases j <;>
      simp [axisMonomial, coeff_X_pow, Prod.mk.injEq, eq_comm]
    all_goals rw [← C_eq_intCast, coeff_C, Int.cast_id]

private theorem axisMap_u :
    (axisMap true) (AddMonoidAlgebra.single (1,0) 1) = X := by
  change (AddMonoidAlgebra.lift ℤ (ℕ × ℕ) ℤ[X] (axisMonomial true))
    (AddMonoidAlgebra.single (1,0) 1) = X
  simp [axisMonomial]

private theorem axisMap_v :
    (axisMap false) (AddMonoidAlgebra.single (0,1) 1) = X := by
  change (AddMonoidAlgebra.lift ℤ (ℕ × ℕ) ℤ[X] (axisMonomial false))
    (AddMonoidAlgebra.single (0,1) 1) = X
  simp [axisMonomial]

private theorem axisMap_kills_v :
    (axisMap true) (AddMonoidAlgebra.single (0,1) 1) = 0 := by
  change (AddMonoidAlgebra.lift ℤ (ℕ × ℕ) ℤ[X] (axisMonomial true))
    (AddMonoidAlgebra.single (0,1) 1) = 0
  simp [axisMonomial]

private theorem axisMap_kills_u :
    (axisMap false) (AddMonoidAlgebra.single (1,0) 1) = 0 := by
  change (AddMonoidAlgebra.lift ℤ (ℕ × ℕ) ℤ[X] (axisMonomial false))
    (AddMonoidAlgebra.single (1,0) 1) = 0
  simp [axisMonomial]

private theorem cohn_axes (ls : List Bool) :
    cohnNumerator (X : ℤ[X]) 0 ls =
        X^(ls.count true+1) * (1+X)^(ls.count false) ∧
    cohnNumerator 0 (X : ℤ[X]) ls =
        X^(ls.count false+1) * (1+X)^(ls.count true) := by
  induction ls with
  | nil => simp [cohnNumerator, Matrix.mul_apply, Fin.sum_univ_two]
  | cons l ls ih =>
    have hstep (u v : ℤ[X]) (z : Bool) (k : ℤ[X])
        (h : (!![v,u;0,0] : Matrix (Fin 2) (Fin 2) ℤ[X]) * cohnLetter u v z =
          k • (!![v,u;0,0] : Matrix (Fin 2) (Fin 2) ℤ[X])) :
        cohnNumerator u v (z::ls) = k * cohnNumerator u v ls := by
      unfold cohnNumerator
      rw [List.map_cons, List.prod_cons, ← mul_assoc, h, Matrix.smul_mul, Matrix.smul_mul]
      rfl
    cases l
    · have hu := hstep X 0 false (1+X) (by
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [cohnLetter, Matrix.mul_apply, Fin.sum_univ_two, add_comm, mul_comm])
      have hv := hstep 0 X false X (by
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [cohnLetter, Matrix.mul_apply, Fin.sum_univ_two])
      rw [hu, hv, ih.1, ih.2]
      simp [pow_succ, mul_assoc, mul_left_comm, mul_comm]
    · have hu := hstep X 0 true X (by
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [cohnLetter, Matrix.mul_apply, Fin.sum_univ_two])
      have hv := hstep 0 X true (1+X) (by
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [cohnLetter, Matrix.mul_apply, Fin.sum_univ_two, add_comm, mul_comm])
      rw [hu, hv, ih.1, ih.2]
      simp [pow_succ, mul_assoc, mul_left_comm, mul_comm]

private theorem countD_eq_count (ls : List Bool) : countD ls = ls.count true := by
  induction ls with
  | nil => rfl
  | cons l ls ih => cases l <;> simp [countD, nextCount, ih]

private theorem christoffel_axis_counts {a b : ℕ} (hab : a.Coprime b)
    (hlt : a < b) (h₂ : b < a+a) :
    (christoffelInternal a b).count true+1 = a ∧
      (christoffelInternal a b).count false+1 = b := by
  let ls := christoffelInternal a b
  obtain ⟨_, _, hc, hl⟩ := christoffel_balanced_blocks hab hlt h₂
  have ht : ls.count true+1 = a := by
    rw [countD_eq_count] at hc
    change (ls.count true : ℤ) = _ at hc
    omega
  have hsum : ls.count true+ls.count false = ls.length := by
    induction ls with
    | nil => decide
    | cons l ls ih => cases l <;> simp <;> omega
  have hf : ls.count false+1 = b := by
    change (ls.length : ℤ) = _ at hl
    omega
  exact ⟨ht,hf⟩

/-- At height zero the two exposed vertices have separate coefficient one. -/
theorem christoffel_endpoints_coeff_one {a b : ℕ} (hab : a.Coprime b)
    (hlt : a < b) (h₂ : b < a+a) :
    cohnUV (christoffelInternal a b) (a,0) = 1 ∧
      cohnUV (christoffelInternal a b) (0,b) = 1 := by
  let ls := christoffelInternal a b
  obtain ⟨ht,hf⟩ := christoffel_axis_counts hab hlt h₂
  change ls.count true+1 = a at ht
  change ls.count false+1 = b at hf
  have hc₀ (k n : ℕ) : (X^n * (1+X : ℤ[X])^k).coeff n = 1 := by
    rw [coeff_X_pow_mul', if_pos le_rfl, Nat.sub_self, coeff_zero_eq_eval_zero]
    simp
  change cohnUV ls (a,0) = 1 ∧ cohnUV ls (0,b) = 1
  refine ⟨?_, ?_⟩
  · have e : ((axisMap true) (cohnUV ls)).coeff a = cohnUV ls (a,0) :=
      axisMap_coeff true (cohnUV ls) a
    rw [← e, cohnUV, map_cohn_numerator,
      axisMap_u, axisMap_kills_v, (cohn_axes ls).1, ht, hc₀]
  · have e : ((axisMap false) (cohnUV ls)).coeff b = cohnUV ls (0,b) :=
      axisMap_coeff false (cohnUV ls) b
    rw [← e, cohnUV, map_cohn_numerator,
      axisMap_kills_u, axisMap_v, (cohn_axes ls).2, hf, hc₀]

/-- The second point on the height-`a` fiber follows from the exact
    polynomial on the vertical axis. -/
theorem christoffel_axis_next_coeff {a b : ℕ} (hab : a.Coprime b)
    (hlt : a < b) (h₂ : b < a+a) :
    cohnUV (christoffelInternal a b) (0,b+1) = (a : ℤ)-1 := by
  let ls := christoffelInternal a b
  obtain ⟨ht,hf⟩ := christoffel_axis_counts hab hlt h₂
  change ls.count true+1 = a at ht
  change ls.count false+1 = b at hf
  have e : ((axisMap false) (cohnUV ls)).coeff (b+1) = cohnUV ls (0,b+1) :=
    axisMap_coeff false (cohnUV ls) (b+1)
  change cohnUV ls (0,b+1) = _
  rw [← e, cohnUV, map_cohn_numerator, axisMap_kills_u, axisMap_v, (cohn_axes ls).2, hf,
    coeff_X_pow_mul', if_pos (by omega), show b+1-b = 1 by omega, coeff_one_add_X_pow, Nat.choose_one_right]
  omega

#print axioms cohn_coefficient_nonneg
#print axioms christoffel_height_projection_polynomial
#print axioms christoffel_coeff_eq_zero_at_negative_height
#print axioms christoffel_endpoints_coeff_one
#print axioms christoffel_axis_next_coeff

end

end AIMath.Markov
