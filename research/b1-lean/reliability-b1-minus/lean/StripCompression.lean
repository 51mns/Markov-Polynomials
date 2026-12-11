import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic

namespace AIMath.Markov

section

variable {R : Type*} [CommSemiring R]

local notation "Mat" => Matrix (Fin 2) (Fin 2) R

def lowerShear (x : R) : Mat := !![1, 0; x, 1]

def upperShear (x : R) : Mat := !![1, x; 0, 1]

private theorem lower_add (x y : R) : lowerShear x * lowerShear y = lowerShear (x+y) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [lowerShear, Matrix.mul_apply, Fin.sum_univ_two]

private theorem upper_add (x y : R) : upperShear x * upperShear y = upperShear (x+y) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [upperShear, Matrix.mul_apply, Fin.sum_univ_two, add_comm]

/-- In a truncated ring, an upper/lower pair can commute once the product
    of their arguments vanishes. -/
theorem upper_lower_commute_of_mul_zero {u l : R} (hu : u*l = 0) :
    upperShear u * lowerShear l = lowerShear l * upperShear u := by
  have hl : l*u = 0 := by rwa [mul_comm]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [lowerShear, upperShear, Matrix.mul_apply, Fin.sum_univ_two, hu, hl]

/-- `false` is a lower factor and `true` is an upper factor. -/
def shearFactor (f : Bool × R) : Mat :=
  if f.1 then upperShear f.2 else lowerShear f.2

def lowerSum (fs : List (Bool × R)) : R :=
  (fs.map (fun f => if f.1 then 0 else f.2)).sum

def upperSum (fs : List (Bool × R)) : R :=
  (fs.map (fun f => if f.1 then f.2 else 0)).sum

private theorem mul_lowerSum_eq_zero (u : R) (fs : List (Bool × R))
    (hu : ∀ f ∈ fs, f.1 = false → u*f.2 = 0) : u * lowerSum fs = 0 := by
  induction fs with
  | nil => simp [lowerSum]
  | cons f fs ih =>
    have hhead : u * (if f.1 then 0 else f.2) = 0 := by
      by_cases hb : f.1 = true
      · simp [hb]
      · have hf : f.1 = false := Bool.eq_false_iff.mpr hb
        simpa [hf] using hu f (by simp) hf
    have htail : u * lowerSum fs = 0 := ih (fun g hg => hu g (List.mem_cons_of_mem _ hg))
    change u * ((if f.1 then 0 else f.2) + lowerSum fs) = 0
    rw [mul_add, hhead, htail, add_zero]

/-- Any finite ordered shear block compresses to one lower and one upper
    shear whenever each inverted pair has zero product. No rearrangement of
    non-vanishing pairs is used. -/
theorem compress_shear_factors (fs : List (Bool × R))
    (hfs : fs.Pairwise (fun f g => f.1 = true → g.1 = false → f.2*g.2 = 0)) :
    (fs.map shearFactor).prod = lowerShear (lowerSum fs) * upperShear (upperSum fs) := by
  induction fs with
  | nil =>
    have hl : lowerShear (0 : R) = 1 := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [lowerShear]
    have hu : upperShear (0 : R) = 1 := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [upperShear]
    simp [lowerSum, upperSum, hl, hu]
  | cons f fs ih =>
    obtain ⟨hf, htail⟩ := List.pairwise_cons.mp hfs
    rw [List.map_cons, List.prod_cons, ih htail]
    by_cases hb : f.1 = true
    · have hz := mul_lowerSum_eq_zero f.2 fs (fun g hg => hf g hg hb)
      change (if f.1 then upperShear f.2 else lowerShear f.2) *
        (lowerShear (lowerSum fs) * upperShear (upperSum fs)) =
        lowerShear ((if f.1 then 0 else f.2) + lowerSum fs) *
          upperShear ((if f.1 then f.2 else 0) + upperSum fs)
      simp only [hb, if_true, zero_add]
      rw [← mul_assoc, upper_lower_commute_of_mul_zero hz, mul_assoc, upper_add]
    · have hb' : f.1 = false := Bool.eq_false_iff.mpr hb
      change (if f.1 then upperShear f.2 else lowerShear f.2) *
        (lowerShear (lowerSum fs) * upperShear (upperSum fs)) =
        lowerShear ((if f.1 then 0 else f.2) + lowerSum fs) *
          upperShear ((if f.1 then f.2 else 0) + upperSum fs)
      simp only [hb', Bool.false_eq_true, if_false, zero_add]
      rw [← mul_assoc, lower_add]

#print axioms upper_lower_commute_of_mul_zero
#print axioms compress_shear_factors

end

end AIMath.Markov
