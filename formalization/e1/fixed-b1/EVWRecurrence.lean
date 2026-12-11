import EVWCohn
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

namespace AIMath.Markov

section

variable {R : Type*} [CommRing R]

private def tr (M : CohnMatrix R) : R := M 0 0 + M 1 1

private theorem square_matrix (M : CohnMatrix R) :
    M*M = tr M • M - M.det • 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.det_fin_two, tr] <;> ring

private def markovDet (u v w : R) (l : FractionLabel) : R :=
  u^l.1 * v^l.2 * w^(l.1+l.2)

private theorem markovDet_mediant (u v w : R) (l r : FractionLabel) :
    markovDet u v w (mediant l r) = markovDet u v w l * markovDet u v w r := by
  simp only [markovDet, mediant, pow_add]
  ring

/-- EVW equation (8), starting with the left, right, and mediant numerators
    of the initial interval. Labels here are the original numerator and
    denominator, before the mechanical-word change of coordinates. -/
def exchangeNumerator (u v w : R) (l r : FractionLabel) (p q c : R) : List Bool → R
  | [] => c
  | false :: turns =>
    exchangeNumerator u v w l (mediant l r) p c ((u+v+w)*p*c - markovDet u v w l*q) turns
  | true :: turns =>
    exchangeNumerator u v w (mediant l r) r c q ((u+v+w)*q*c - markovDet u v w r*p) turns

def evwNumerator (u v w : R) : List Bool → R :=
  exchangeNumerator u v w (0,1) (1,1) 1 (u+v) ((u+v)^2+u*w)

private def givesNumerator (u v w : R) (M : CohnMatrix R) (p : R) : Prop :=
  M 0 1 = u*p ∧ tr M = (u+v+w)*p

private theorem givesNumerator_linear (u v w : R) {P Q : CohnMatrix R}
    {p q : R} (hP : givesNumerator u v w P p) (hQ : givesNumerator u v w Q q) (x y : R) :
    givesNumerator u v w (x • P - y • Q) (x*p-y*q) := by
  obtain ⟨hp, hp'⟩ := hP
  obtain ⟨hq, hq'⟩ := hQ
  refine ⟨?_, ?_⟩
  · simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, hp, hq]
    ring
  · change x * P 0 0 - y * Q 0 0 + (x * P 1 1 - y * Q 1 1) =
      (u+v+w)*(x*p-y*q)
    rw [show x * P 0 0 - y * Q 0 0 + (x * P 1 1 - y * Q 1 1) = x * tr P - y * tr Q by
      unfold tr; ring, hp', hq']
    ring

private theorem givesNumerator_exchange (u v w : R) (l r : FractionLabel)
    (P Q : CohnMatrix R) (p q c : R) (turns : List Bool)
    (hp : givesNumerator u v w P p) (hq : givesNumerator u v w Q q)
    (hc : givesNumerator u v w (P*Q) c)
    (hdp : P.det = markovDet u v w l) (hdq : Q.det = markovDet u v w r) :
    givesNumerator u v w (fareyMatrix P Q turns) (exchangeNumerator u v w l r p q c turns) := by
  induction turns generalizing l r P Q p q c with
  | nil => exact hc
  | cons turn turns ih =>
    have hdet : (P*Q).det = markovDet u v w (mediant l r) := by
      rw [Matrix.det_mul, hdp, hdq, markovDet_mediant]
    cases turn
    · apply ih l (mediant l r) P (P*Q) p c _ hp hc _ hdp hdet
      rw [← mul_assoc, square_matrix P, sub_mul, Matrix.smul_mul, Matrix.smul_mul, one_mul, hp.2, hdp]
      exact givesNumerator_linear u v w hc hq _ _
    · apply ih (mediant l r) r (P*Q) Q c q _ hc hq _ hdet hdq
      rw [mul_assoc, square_matrix Q, mul_sub, Matrix.mul_smul, Matrix.mul_smul, mul_one, hq.2, hdq]
      exact givesNumerator_linear u v w hc hp _ _

/-- The scalar numerator obtained by the exchange recurrence equals the
    actual internal-word numerator for every positive reduced label. -/
theorem evw_exchange_eq_internal (u v w : R) [NoZeroDivisors R] (hu : u ≠ 0)
    {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (turns : List Bool)
    (hlab : fareyLabel (0,1) (1,2) turns = (a,a+b)) :
    evwNumerator u v w turns = cohnInteriorW u v w (christoffelInternal a b) := by
  let A := cohnLetterW u v w false
  let D := cohnLetterW u v w true
  let B := A*D
  have hA : givesNumerator u v w A 1 := by
    constructor
    · simp [A, cohnLetterW]
    · simp [A, cohnLetterW, tr]
      ring
  have hB : givesNumerator u v w B (u+v) := by
    constructor <;> simp [A, B, D, cohnLetterW, tr] <;> ring
  have hAB : givesNumerator u v w (A*B) ((u+v)^2+u*w) := by
    constructor <;> simp [A, B, D, cohnLetterW, tr, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  have hAd : A.det = markovDet u v w (0,1) := by
    simp [A, cohnLetterW, markovDet, Matrix.det_fin_two]
    ring
  have hBd : B.det = markovDet u v w (1,1) := by
    rw [show B = A*D by rfl, Matrix.det_mul, hAd]
    simp [D, cohnLetterW, markovDet, Matrix.det_fin_two, pow_succ]
    ring
  have hP := (givesNumerator_exchange u v w (0,1) (1,1) A B 1 (u+v) ((u+v)^2+u*w) turns
    hA hB hAB hAd hBd).1
  have hW := fareyWord_eq_lower (0,1) (1,2) turns (by decide) (by decide) (by rfl)
  rw [hlab, lowerWord_eq_endpoints ha hb] at hW
  change fareyWord [false] [false,true] turns = _ at hW
  have hM := matrix_eq_word u v w [false] [false,true] turns
  simp only [cohnWordW, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one] at hM
  change fareyMatrix A B turns = cohnWordW u v w (fareyWord [false] [false,true] turns) at hM
  rw [hW] at hM
  rw [hM, cohnWordW_endpoint] at hP
  exact mul_left_cancel₀ hu hP.symm

end

#print axioms evw_exchange_eq_internal

end AIMath.Markov
