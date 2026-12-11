import FareyTree

namespace AIMath.Markov

abbrev CohnMatrix (R : Type*) := Matrix (Fin 2) (Fin 2) R

section

variable {R : Type*} [CommSemiring R]

/-- The two initial matrices in EVW equation (35). -/
def evwLeft (x y z : R) : CohnMatrix R := !![y^2, x; x*y^2, x^2+z^2]

def evwRight (x y z : R) : CohnMatrix R :=
  !![x^2*y^2+y^4+y^2*z^2, x^3+x*y^2;
     x^3*y^2+x*y^4+2*x*y^2*z^2, x^4+x^2*y^2+x^2*z^2]

def cohnLetterW (u v w : R) (l : Bool) : CohnMatrix R :=
  if l then !![v+w,u;v,u] else !![v,u;v,u+w]

def cohnWordW (u v w : R) (ls : List Bool) : CohnMatrix R :=
  (ls.map (cohnLetterW u v w)).prod

def cohnInteriorW (u v w : R) (ls : List Bool) : R :=
  ((!![v,u;0,0] * cohnWordW u v w ls * !![1,0;1,0]) : CohnMatrix R) 0 0

def fareyMatrix (L R' : CohnMatrix R) : List Bool → CohnMatrix R
  | [] => L*R'
  | false :: rest => fareyMatrix L (L*R') rest
  | true :: rest => fareyMatrix (L*R') R' rest

private def cohnGauge (x : R) : CohnMatrix R := !![1,0;0,x]

private theorem left_intertwines (x y z : R) :
    evwLeft x y z * cohnGauge x = cohnGauge x * cohnLetterW (x^2) (y^2) (z^2) false := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [evwLeft, cohnGauge, cohnLetterW, Matrix.mul_apply,
    Fin.sum_univ_two] <;> ring

private theorem right_intertwines (x y z : R) :
    evwRight x y z * cohnGauge x = cohnGauge x *
      (cohnLetterW (x^2) (y^2) (z^2) false * cohnLetterW (x^2) (y^2) (z^2) true) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [evwRight, cohnGauge, cohnLetterW, Matrix.mul_apply,
    Fin.sum_univ_two] <;> ring

private theorem matrix_intertwines (A B L R' G : CohnMatrix R) (turns : List Bool)
    (hA : A*G = G*L) (hB : B*G = G*R') :
    fareyMatrix A B turns * G = G * fareyMatrix L R' turns := by
  have hab : A*B*G = G*(L*R') := by rw [mul_assoc, hB, ← mul_assoc, hA, mul_assoc]
  induction turns generalizing A B L R' with
  | nil => exact hab
  | cons x xs ih =>
    have mulIntertwines : ∀ U V S T : CohnMatrix R, U*G = G*S → V*G = G*T → U*V*G = G*(S*T) := by
      intro U V S T hU hV
      rw [mul_assoc, hV, ← mul_assoc, hU, mul_assoc]
    cases x
    · exact ih A (A*B) L (L*R') hA hab (mulIntertwines A (A*B) L (L*R') hA hab)
    · exact ih (A*B) B (L*R') R' hab hB (mulIntertwines (A*B) B (L*R') R' hab hB)

theorem cohnWordW_append (u v w : R) (ls ms : List Bool) :
    cohnWordW u v w (ls ++ ms) = cohnWordW u v w ls * cohnWordW u v w ms := by
  simp [cohnWordW]

theorem matrix_eq_word (u v w : R) (ls ms turns : List Bool) :
    fareyMatrix (cohnWordW u v w ls) (cohnWordW u v w ms) turns =
      cohnWordW u v w (fareyWord ls ms turns) := by
  induction turns generalizing ls ms with
  | nil => exact (cohnWordW_append u v w ls ms).symm
  | cons x xs ih =>
    cases x <;> simp only [fareyMatrix, fareyWord, ← cohnWordW_append, ih]

theorem cohnWordW_endpoint (u v w : R) (ls : List Bool) :
    cohnWordW u v w ([false] ++ ls ++ [true]) 0 1 = u * cohnInteriorW u v w ls := by
  rw [cohnWordW_append, cohnWordW_append]
  simp [cohnInteriorW, cohnWordW, cohnLetterW, Matrix.mul_apply, Fin.sum_univ_two]
  ring

theorem cohnInteriorW_at_one (u v : R) (ls : List Bool) :
    cohnInteriorW u v 1 ls = cohnNumerator u v ls := by
  have he : ∀ l, cohnLetterW u v (1 : R) l = cohnLetter u v l := by
    intro l
    cases l <;> rfl
  have hfun : cohnLetterW u v (1 : R) = cohnLetter u v := funext he
  simp only [cohnInteriorW, cohnWordW, hfun, cohnNumerator]

/-- Before cancellation, the upper-right entry of the original EVW Cohn
    product intertwines with the actual internal-word numerator. -/
theorem evw_cohn_entry_mul_x (x y z : R) {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (turns : List Bool) (hlab : fareyLabel (0,1) (1,2) turns = (a,a+b)) :
    (fareyMatrix (evwLeft x y z) (evwRight x y z) turns) 0 1 * x =
      x^2 * cohnInteriorW (x^2) (y^2) (z^2) (christoffelInternal a b) := by
  have h := matrix_intertwines (evwLeft x y z) (evwRight x y z)
    (cohnLetterW (x^2) (y^2) (z^2) false)
    (cohnLetterW (x^2) (y^2) (z^2) false * cohnLetterW (x^2) (y^2) (z^2) true)
    (cohnGauge x) turns (left_intertwines x y z) (right_intertwines x y z)
  have e := fareyWord_eq_lower (0,1) (1,2) turns (by decide) (by decide) (by rfl)
  rw [hlab, lowerWord_eq_endpoints ha hb] at e
  change fareyWord [false] [false,true] turns = _ at e
  have hmatrix := matrix_eq_word (x^2) (y^2) (z^2) [false] [false,true] turns
  simp only [cohnWordW, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one] at hmatrix
  rw [hmatrix, e] at h
  have hentry := congrArg (fun M : CohnMatrix R => M 0 1) h
  simp only [cohnGauge, Matrix.mul_apply, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.of_apply, mul_zero, one_mul, zero_mul, zero_add, add_zero] at hentry
  change _ = cohnWordW _ _ _ ([false] ++ christoffelInternal a b ++ [true]) 0 1 at hentry
  rw [hentry, cohnWordW_endpoint]

end

/-- The formal version of the Cohn upper-right-entry recipe for the internal
    word. The reduced label is connected to an actual finite path separately. -/
theorem evw_cohn_entry_eq (x y z : R) [CommRing R] [NoZeroDivisors R] (hx : x ≠ 0)
    {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (turns : List Bool)
    (hlab : fareyLabel (0,1) (1,2) turns = (a,a+b)) :
    (fareyMatrix (evwLeft x y z) (evwRight x y z) turns) 0 1 =
      x * cohnInteriorW (x^2) (y^2) (z^2) (christoffelInternal a b) := by
  apply mul_right_cancel₀ hx
  rw [evw_cohn_entry_mul_x x y z ha hb turns hlab]
  ring

#print axioms cohnInteriorW_at_one
#print axioms evw_cohn_entry_mul_x
#print axioms evw_cohn_entry_eq

end AIMath.Markov
