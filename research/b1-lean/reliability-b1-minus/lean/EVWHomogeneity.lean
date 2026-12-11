import EVWRecurrence
import BoundaryComparison
import Mathlib.RingTheory.MvPolynomial.Homogeneous

namespace AIMath.Markov

open MvPolynomial

noncomputable section

abbrev CoeffUVW := MvPolynomial (Fin 3) ℤ

/-- The three-variable numerator represented by the internal word. -/
def cohnUVW (ls : List Bool) : CoeffUVW :=
  cohnInteriorW (X 0) (X 1) (X 2) ls

private theorem homogeneous_mul_matrix (M N : CohnMatrix CoeffUVW) (m n : ℕ)
    (hm : ∀ i j, IsHomogeneous (M i j) m) (hn : ∀ i j, IsHomogeneous (N i j) n) (i j : Fin 2) :
    IsHomogeneous ((M*N) i j) (m+n) := by
  rw [Matrix.mul_apply, Fin.sum_univ_two]
  exact ((hm i 0).mul (hn 0 j)).add ((hm i 1).mul (hn 1 j))

private theorem homogeneous_word (ls : List Bool) (i j : Fin 2) :
    IsHomogeneous (cohnWordW (X 0) (X 1) (X 2) ls i j : CoeffUVW) ls.length := by
  induction ls generalizing i j with
  | nil =>
    change IsHomogeneous ((1 : CohnMatrix CoeffUVW) i j) 0
    rcases eq_or_ne i j with rfl | h
    · rw [Matrix.one_apply_eq]
      exact isHomogeneous_one (Fin 3) ℤ
    · rw [Matrix.one_apply_ne h]
      exact isHomogeneous_zero (Fin 3) ℤ 0
  | cons x xs ih =>
    change IsHomogeneous (((cohnLetterW (X 0) (X 1) (X 2) x *
      cohnWordW (X 0) (X 1) (X 2) xs) : CohnMatrix CoeffUVW) i j) (xs.length+1)
    rw [Nat.add_comm xs.length 1]
    apply homogeneous_mul_matrix _ _ _ _ _ ih
    intro a b
    cases x <;> fin_cases a <;> fin_cases b <;> simp [cohnLetterW] <;>
      first | exact isHomogeneous_X ℤ _ | exact (isHomogeneous_X ℤ _).add (isHomogeneous_X ℤ _)

theorem cohnUVW_homogeneous (ls : List Bool) : (cohnUVW ls).IsHomogeneous (ls.length+1) := by
  have hrow (i j : Fin 2) : IsHomogeneous ((!![X 1,X 0;0,0] : CohnMatrix CoeffUVW) i j) 1 := by
    fin_cases i <;> fin_cases j <;> simp <;> first | exact isHomogeneous_X ℤ _ | exact isHomogeneous_zero (Fin 3) ℤ _
  have hcol (i j : Fin 2) : IsHomogeneous ((!![1,0;1,0] : CohnMatrix CoeffUVW) i j) 0 := by
    fin_cases i <;> fin_cases j <;> simp <;> first | exact isHomogeneous_one (Fin 3) ℤ | exact isHomogeneous_zero (Fin 3) ℤ _
  unfold cohnUVW cohnInteriorW
  rw [← Nat.add_zero (ls.length+1), Nat.add_comm ls.length 1]
  exact homogeneous_mul_matrix _ _ _ _ (homogeneous_mul_matrix _ _ _ _ hrow (homogeneous_word ls)) hcol 0 0

private def exponentProjection : (Fin 3 →₀ ℕ) →+ (ℕ × ℕ) where
  toFun p := (p 0, p 1)
  map_zero' := rfl
  map_add' _ _ := rfl

private def dehom : CoeffUVW →+* CoeffUV :=
  AddMonoidAlgebra.mapDomainRingHom ℤ exponentProjection

private def symU : CoeffUV := AddMonoidAlgebra.single (1,0) 1
private def symV : CoeffUV := AddMonoidAlgebra.single (0,1) 1

private theorem dehom_X (i : Fin 3) :
    dehom (X i) = ![symU,symV,1] i := by
  change Finsupp.mapDomain exponentProjection (Finsupp.single (Finsupp.single i 1) 1) = _
  rw [Finsupp.mapDomain_single]
  fin_cases i <;>
    simp [exponentProjection, symU, symV, Fin.isValue, AddMonoidAlgebra.one_def]
  rfl

private theorem map_interior {S T : Type*} [CommSemiring S] [CommSemiring T]
    (f : S →+* T) (u v w : S) (ls : List Bool) :
    f (cohnInteriorW u v w ls) = cohnInteriorW (f u) (f v) (f w) ls := by
  have hrow : f.mapMatrix (!![v,u;0,0]) = !![f v,f u;0,0] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  have hcol : f.mapMatrix (!![1,0;1,0]) = !![1,0;1,0] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  have hstep (x : Bool) : f.mapMatrix (cohnLetterW u v w x) = cohnLetterW (f u) (f v) (f w) x := by
    cases x <;> ext i j <;> fin_cases i <;> fin_cases j <;> simp [cohnLetterW]
  change f.mapMatrix (!![v,u;0,0] * cohnWordW u v w ls * !![1,0;1,0]) 0 0 = _
  simp only [cohnInteriorW, cohnWordW, map_mul, map_list_prod, List.map_map,
    Function.comp_def, hrow, hcol, hstep]

theorem cohnUVW_dehom (ls : List Bool) : dehom (cohnUVW ls) = cohnUV ls := by
  rw [cohnUVW, map_interior, dehom_X, dehom_X, dehom_X]
  change cohnInteriorW symU symV 1 ls = _
  exact cohnInteriorW_at_one symU symV ls

private def exponentTriple (i j k : ℕ) : Fin 3 →₀ ℕ :=
  Finsupp.single 0 i + Finsupp.single 1 j + Finsupp.single 2 k

/-- Homogeneity makes setting `w=1` coefficientwise at every exponent
    triple of the original degree. -/
theorem cohnUVW_coefficient (ls : List Bool) (i j k : ℕ) (ht : i+j+k = ls.length+1) :
    (cohnUVW ls).coeff (exponentTriple i j k) = cohnUV ls (i,j) := by
  classical
  rw [← cohnUVW_dehom]
  let t := exponentTriple i j k
  let P : (Fin 3 →₀ ℕ) →₀ ℤ := cohnUVW ls
  change P t = (Finsupp.mapDomain exponentProjection P) (i,j)
  have e : exponentProjection t = (i,j) := by
    simp [t, exponentTriple, exponentProjection]
  rw [Finsupp.mapDomain, Finsupp.sum_apply, Finsupp.sum_eq_single t, e, Finsupp.single_eq_same]
  · intro p hp he
    apply Finsupp.single_eq_of_ne'
    intro h
    have hdeg := cohnUVW_homogeneous ls (show MvPolynomial.coeff p (cohnUVW ls) ≠ 0 from
      hp)
    change Finsupp.weight (fun _ : Fin 3 => (1 : ℕ)) p = ls.length+1 at hdeg
    rw [← Finsupp.degree_eq_weight_one, Finsupp.degree_eq_sum, Fin.sum_univ_three, ← ht] at hdeg
    have hi : p 0 = i := congrArg Prod.fst h
    have hj : p 1 = j := congrArg Prod.snd h
    have hk : p 2 = k := by omega
    apply he
    ext z
    fin_cases z <;> simp [t, exponentTriple, hi, hj, hk]
  · intro _
    simp

/-- The actual coefficient of the EVW recurrence numerator, at its
    original total degree, is the Cohn coefficient used in B1. -/
theorem evw_coefficient_eq_cohn {a b i j k : ℕ} (ha : 0 < a) (hb : 0 < b)
    (turns : List Bool) (hlab : fareyLabel (0,1) (1,2) turns = (a,a+b))
    (ht : i+j+k = a+b-1) :
    (evwNumerator (X 0 : CoeffUVW) (X 1) (X 2) turns).coeff (exponentTriple i j k) =
      cohnUV (christoffelInternal a b) (i,j) := by
  rw [evw_exchange_eq_internal _ _ _ (X_ne_zero 0) ha hb turns hlab]
  have hlen : (christoffelInternal a b).length = a+b-2 := by simp [christoffelInternal]
  exact cohnUVW_coefficient _ i j k (by omega)

/-- Coefficient of the EVW numerator after setting `w = 1`. -/
def evwProjectedCoeffs (turns : List Bool) : CoeffUV :=
  dehom (evwNumerator (X 0 : CoeffUVW) (X 1) (X 2) turns)

theorem evwProjectedCoeffs_eq {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (turns : List Bool)
    (hlab : fareyLabel (0,1) (1,2) turns = (a,a+b)) :
    evwProjectedCoeffs turns = cohnUV (christoffelInternal a b) := by
  rw [evwProjectedCoeffs, evw_exchange_eq_internal _ _ _ (X_ne_zero 0) ha hb turns hlab]
  exact cohnUVW_dehom _

/-- The verified B1 directions for the original EVW recurrence numerator.
    The diagonal conclusion excludes the comparison with nonnegative lower
    height and upper height at or above the cutoff. -/
theorem evw_b1_partial {a b i j : ℕ} (hab : a.Coprime b) (hd : 2 ≤ b-a) (h₂ : b < a+a)
    (turns : List Bool) (hlab : fareyLabel (0,1) (1,2) turns = (a,a+b))
    (ha : a ≡ 1 [MOD (b-a)] ∨ a ≡ (b-a)-1 [MOD (b-a)])
    (hpos : 0 < heightUV a b (i,j)) (hsmall : heightUV a b (i,j) < a)
    (hsup : evwProjectedCoeffs turns (i,j) ≠ 0) :
    let c := evwProjectedCoeffs turns
    c (i-1,j) * c (i+1,j) < (c (i,j))^2 ∧
    c (i,j-1) * c (i,j+1) < (c (i,j))^2 ∧
    ((heightUV a b (i,j) < (b-a : ℕ) ∨ heightUV a b (i,j)+(b-a : ℕ) < a) →
      c (i-1,j+1) * c (i+1,j-1) < (c (i,j))^2) := by
  have hlt : a < b := by omega
  have e := evwProjectedCoeffs_eq (by omega) (by omega) turns hlab
  rw [e] at hsup
  dsimp only
  rw [e]
  obtain ⟨hx,hy⟩ := coordinate_minors_actual hab hlt h₂ hpos hsmall hsup
  refine ⟨hx,hy,?_⟩
  rintro (h | h)
  · exact diagonal_minor_lower_outside hab hlt h₂ hpos hsmall h hsup
  · exact diagonal_minor_upper_below_cutoff hab hlt h₂ hpos h ha hsup

#print axioms cohnUVW_homogeneous
#print axioms cohnUVW_dehom
#print axioms cohnUVW_coefficient
#print axioms evw_coefficient_eq_cohn
#print axioms evw_b1_partial

end

end AIMath.Markov
