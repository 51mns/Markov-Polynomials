import HeightFibers
import ShearTransfer
import Mathlib.Algebra.MonoidAlgebra.MapDomain

namespace AIMath.Markov

open LaurentPolynomial

noncomputable section

abbrev CoeffUV := AddMonoidAlgebra ℤ (ℕ × ℕ)

/-- Setting the homogeneous coordinate `w` to 1 leaves a polynomial
    with exponents of `u,v` and the original coefficient values. -/
def cohnLetter {R : Type*} [Semiring R] (u v : R) :
    Bool → Matrix (Fin 2) (Fin 2) R
  | false => !![v, u; v, u + 1]
  | true => !![v + 1, u; v, u]

def cohnNumerator {R : Type*} [Semiring R] (u v : R) (letters : List Bool) : R :=
  ((!![v, u; 0, 0] * (letters.map (cohnLetter u v)).prod) *
    !![1, 0; 1, 0] : Matrix (Fin 2) (Fin 2) R) 0 0

def cohnUV (letters : List Bool) : CoeffUV :=
  cohnNumerator (AddMonoidAlgebra.single (1, 0) 1)
    (AddMonoidAlgebra.single (0, 1) 1) letters

private def weightUV (a b : ℤ) : (ℕ × ℕ) →+ ℤ where
  toFun p := b * p.1 + a * p.2
  map_zero' := by simp
  map_add' p q := by
    change b * ((p.1 + q.1 : ℕ) : ℤ) + a * ((p.2 + q.2 : ℕ) : ℤ) =
      b * p.1 + a * p.2 + (b * q.1 + a * q.2)
    push_cast
    ring

private def weightedUV (a b : ℤ) : CoeffUV →+* LaurentPolynomial ℤ :=
  AddMonoidAlgebra.mapDomainRingHom ℤ (weightUV a b)

private theorem weighted_cohn_letter {R S : Type*} [Semiring R] [Semiring S]
    (f : R →+* S) (u v : R) (l : Bool) :
    f.mapMatrix (cohnLetter u v l) = cohnLetter (f u) (f v) l := by
  cases l <;> ext i j <;> fin_cases i <;> fin_cases j <;> simp [cohnLetter]

theorem map_cohn_numerator {R S : Type*} [Semiring R] [Semiring S]
    (f : R →+* S) (u v : R) (ls : List Bool) :
    f (cohnNumerator u v ls) = cohnNumerator (f u) (f v) ls := by
  have hrow : f.mapMatrix (!![v, u; 0, 0]) = !![f v, f u; 0, 0] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  have hcol : f.mapMatrix (!![1, 0; 1, 0]) = !![1, 0; 1, 0] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  unfold cohnNumerator
  change (f.mapMatrix (_ * _ * _) (0 : Fin 2) 0) = _
  simp only [map_mul, map_list_prod, hrow, hcol, List.map_map, Function.comp_def,
    weighted_cohn_letter]

private theorem translate_weighted (a b : ℕ) (c : CoeffUV) :
    T (-(a : ℤ)*b) * weightedUV a b c = heightProjection a b c := by
  have hshift (x : LaurentPolynomial ℤ) :
      (T (-(a : ℤ)*b) * x : LaurentPolynomial ℤ) =
        Finsupp.mapDomain (fun e : ℤ => -(a : ℤ)*b + e) x := by
    change AddMonoidAlgebra.single (-(a : ℤ)*b) (1 : ℤ) * x = _
    induction x using Finsupp.induction_linear with
    | zero => simp
    | add p q hp hq => rw [mul_add, hp, hq, Finsupp.mapDomain_add]
    | single e v =>
      change AddMonoidAlgebra.single (-(a : ℤ)*b) (1 : ℤ) *
        AddMonoidAlgebra.single e v = Finsupp.mapDomain _ (Finsupp.single e v)
      rw [AddMonoidAlgebra.single_mul_single, one_mul, Finsupp.mapDomain_single]
  rw [hshift]
  change Finsupp.mapDomain _ (Finsupp.mapDomain (weightUV a b) c) = _
  rw [← Finsupp.mapDomain_comp, heightProjection]
  congr 1
  funext p
  simp only [Function.comp_def, weightUV, AddMonoidHom.coe_mk, ZeroHom.coe_mk, heightUV]
  ring

private theorem weighted_u (a b : ℤ) :
    weightedUV a b (AddMonoidAlgebra.single (1, 0) 1) = T b := by
  change Finsupp.mapDomain (weightUV a b) (Finsupp.single (1, 0) 1) = _
  rw [Finsupp.mapDomain_single]
  change Finsupp.single (b * (1 : ℤ) + a * (0 : ℤ)) 1 = Finsupp.single b 1
  simp

private theorem weighted_v (a b : ℤ) :
    weightedUV a b (AddMonoidAlgebra.single (0, 1) 1) = T a := by
  change Finsupp.mapDomain (weightUV a b) (Finsupp.single (0, 1) 1) = _
  rw [Finsupp.mapDomain_single]
  change Finsupp.single (b * (0 : ℤ) + a * (1 : ℤ)) 1 = Finsupp.single a 1
  simp

private theorem cohn_letter_smul (a b : ℤ) (l : Bool) :
    cohnLetter (T b : LaurentPolynomial ℤ) (T a) l = (T a : LaurentPolynomial ℤ) • heightLetter a b l := by
  cases l <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [cohnLetter, heightLetter, mul_add, -LaurentPolynomial.T_mul, ← LaurentPolynomial.T_add]

private theorem cohn_prod_smul (a b : ℤ) (ls : List Bool) :
    (ls.map (cohnLetter (T b : LaurentPolynomial ℤ) (T a))).prod =
      (T a : LaurentPolynomial ℤ) ^ ls.length • (ls.map (heightLetter a b)).prod := by
  induction ls with
  | nil => simp
  | cons l ls ih =>
    simp only [List.map_cons, List.prod_cons, List.length_cons, cohn_letter_smul, ih,
      Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    rw [pow_succ]

/-- Height specialization of the original two-variable coefficients, before
    any compression or residue-class computation. -/
theorem cohn_uv_height_projection (a b : ℕ) (letters : List Bool)
    (hcount : countD letters = (a : ℤ)-1)
    (hlength : (letters.length : ℤ) = (a : ℤ)+b-2) :
    heightProjection a b (cohnUV letters) =
      (firstRow 1 * shearProduct a b ((b : ℤ)-a) letters * firstColumn) 0 0 := by
  rw [← translate_weighted, cohnUV, map_cohn_numerator, weighted_u, weighted_v]
  have hrow : (!![T (a : ℤ), T (b : ℤ); 0, 0] :
      Matrix (Fin 2) (Fin 2) (LaurentPolynomial ℤ)) =
      (T (a : ℤ) : LaurentPolynomial ℤ) • firstRow (T ((b : ℤ)-a)) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [firstRow, -LaurentPolynomial.T_mul, ← LaurentPolynomial.T_add]
  unfold cohnNumerator
  change T _ * ((!![T (a : ℤ), T (b : ℤ); 0, 0] *
    (letters.map (cohnLetter (T (b : ℤ)) (T (a : ℤ)))).prod * firstColumn :
      Matrix (Fin 2) (Fin 2) (LaurentPolynomial ℤ)) 0 0) = _
  rw [hrow, cohn_prod_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul]
  rw [← mul_assoc, ← mul_assoc, LaurentPolynomial.T_pow, ← LaurentPolynomial.T_add,
    ← LaurentPolynomial.T_add]
  have hex : -(a : ℤ)*b + a + (letters.length : ℤ)*a = a*((a : ℤ)-1) := by
    rw [hlength]
    ring
  rw [hex]
  exact height_transfer_to_shears a b letters hcount hlength

/-- For a supported point strictly below the first cutoff, reading a single
    coefficient from the shear product gives the original Cohn coefficient. -/
theorem cohn_uv_coeff_in_strip {a b : ℕ} (hab : a.Coprime b) (hlt : a < b)
    (letters : List Bool) (hcount : countD letters = (a : ℤ)-1)
    (hlength : (letters.length : ℤ) = (a : ℤ)+b-2)
    (p : ℕ × ℕ) (hpos : 0 < heightUV a b p) (hsmall : heightUV a b p < a) :
    cohnUV letters p =
      ((firstRow 1 * shearProduct a b ((b : ℤ)-a) letters * firstColumn) 0 0) (heightUV a b p) := by
  rw [← cohn_uv_height_projection a b letters hcount hlength]
  exact (heightProjection_apply_in_strip hab hlt hpos hsmall (cohnUV letters)).symm

#print axioms cohn_uv_height_projection
#print axioms cohn_uv_coeff_in_strip

end

end AIMath.Markov
