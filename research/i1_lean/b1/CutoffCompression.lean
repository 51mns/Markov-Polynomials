import StripCompression
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.RingTheory.Ideal.Quotient.Operations

namespace AIMath.Markov

open Polynomial

noncomputable section

variable {R : Type*} [CommRing R]

private def cutoffIdeal (R : Type*) [CommRing R] (a : ℕ) : Ideal (Polynomial R) :=
  Ideal.span {X^a}

def cutoffMap (R : Type*) [CommRing R] (a : ℕ) :
    Polynomial R →+* (Polynomial R ⧸ cutoffIdeal R a) :=
  Ideal.Quotient.mk _

/-- Equality modulo the cutoff preserves every lower coefficient. -/
theorem coeff_eq_of_cutoff_eq {a n : ℕ} (hn : n < a) {p q : Polynomial R}
    (h : cutoffMap R a p = cutoffMap R a q) : p.coeff n = q.coeff n := by
  have hm := (Ideal.Quotient.eq (I := cutoffIdeal R a)).mp h
  obtain ⟨w, hw⟩ := Ideal.mem_span_singleton.mp hm
  have hzero : (p-q).coeff n = 0 := by
    rw [hw, coeff_X_pow_mul', if_neg (not_le_of_gt hn)]
  exact sub_eq_zero.mp (by simpa only [coeff_sub] using hzero)

theorem cutoff_dvd_of_zero {a : ℕ} {p : Polynomial R} (h : cutoffMap R a p = 0) :
    X^a ∣ p :=
  Ideal.mem_span_singleton.mp ((Ideal.Quotient.eq_zero_iff_mem (I := cutoffIdeal R a)).mp h)

theorem cutoff_monomial_mul_zero {a e f : ℕ} (hef : a ≤ e+f) :
    cutoffMap R a (X^e) * cutoffMap R a (X^f) = 0 := by
  rw [← map_mul, ← pow_add]
  apply (Ideal.Quotient.eq_zero_iff_mem (I := cutoffIdeal R a)).mpr
  refine Ideal.mem_span_singleton.mpr ⟨X^(e+f-a), ?_⟩
  rw [← pow_add, Nat.add_sub_of_le hef]

def monomialFactor (R : Type*) [CommRing R] (f : Bool × ℕ) :
    Bool × Polynomial R := (f.1, X^f.2)

private def mapFactor {S : Type*} [Semiring S] [Semiring R]
    (F : R →+* S) (f : Bool × R) : Bool × S := (f.1, F f.2)

private theorem map_shear {S : Type*} [CommRing S] (F : R →+* S) (f : Bool × R) :
    F.mapMatrix (shearFactor f) = shearFactor (mapFactor F f) := by
  by_cases hb : f.1 = true <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [shearFactor, mapFactor, hb, upperShear, lowerShear]

private theorem map_lower_total {S : Type*} [CommRing S] (F : R →+* S)
    (fs : List (Bool × R)) :
    F (lowerSum fs) = lowerSum (fs.map (mapFactor F)) := by
  induction fs with
  | nil => simp [lowerSum]
  | cons x xs ih =>
    change F ((if x.1 then 0 else x.2) + lowerSum xs) =
      (if x.1 then 0 else F x.2) + lowerSum (xs.map (mapFactor F))
    rw [map_add, ih]
    cases x.1 <;> simp

private theorem map_upper_total {S : Type*} [CommRing S] (F : R →+* S)
    (fs : List (Bool × R)) :
    F (upperSum fs) = upperSum (fs.map (mapFactor F)) := by
  induction fs with
  | nil => simp [upperSum]
  | cons x xs ih =>
    change F ((if x.1 then x.2 else 0) + upperSum xs) =
      (if x.1 then F x.2 else 0) + upperSum (xs.map (mapFactor F))
    rw [map_add, ih]
    cases x.1 <;> simp

/-- Inverted pairs at or above the cutoff vanish in the quotient ring. -/
theorem map_compress_shear_below_cutoff (a : ℕ) (fs : List (Bool × ℕ))
    (hs : fs.Pairwise (fun f g => f.1 = true → g.1 = false → a ≤ f.2+g.2)) :
    (cutoffMap R a).mapMatrix ((fs.map (monomialFactor R)).map shearFactor).prod =
      (cutoffMap R a).mapMatrix (lowerShear (lowerSum (fs.map (monomialFactor R))) *
        upperShear (upperSum (fs.map (monomialFactor R)))) := by
  let F := cutoffMap R a
  let ms := fs.map (monomialFactor R)
  have hp : (ms.map (mapFactor F)).Pairwise
      (fun f g => f.1 = true → g.1 = false → f.2*g.2 = 0) := by
    rw [show ms.map (mapFactor F) = fs.map (mapFactor F ∘ monomialFactor R) by
      simp [ms, List.map_map], List.pairwise_map]
    refine hs.imp ?_
    intro f g hfg hf hg
    exact cutoff_monomial_mul_zero (R := R) (hfg hf hg)
  have hh := compress_shear_factors (ms.map (mapFactor F)) hp
  have hl : F.mapMatrix (lowerShear (lowerSum ms)) = lowerShear (lowerSum (ms.map (mapFactor F))) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [lowerShear, map_lower_total]
  have hu : F.mapMatrix (upperShear (upperSum ms)) = upperShear (upperSum (ms.map (mapFactor F))) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [upperShear, map_upper_total]
  change F.mapMatrix (ms.map shearFactor).prod =
    F.mapMatrix (lowerShear (lowerSum ms) * upperShear (upperSum ms))
  rw [map_mul, hl, hu, ← hh, map_list_prod]
  simp only [List.map_map, Function.comp_def, map_shear]

/-- The quotient equality preserves each coefficient strictly below `a`. -/
theorem compress_shear_coeff_below_cutoff (a : ℕ) (fs : List (Bool × ℕ))
    (hs : fs.Pairwise (fun f g => f.1 = true → g.1 = false → a ≤ f.2+g.2))
    {n : ℕ} (hn : n < a) (i j : Fin 2) :
    (((fs.map (monomialFactor R)).map shearFactor).prod i j).coeff n =
      ((lowerShear (lowerSum (fs.map (monomialFactor R))) *
        upperShear (upperSum (fs.map (monomialFactor R)))) i j).coeff n := by
  apply coeff_eq_of_cutoff_eq hn
  exact congrArg (fun M => M i j) (map_compress_shear_below_cutoff (R := R) a fs hs)

#print axioms coeff_eq_of_cutoff_eq
#print axioms map_compress_shear_below_cutoff
#print axioms compress_shear_coeff_below_cutoff

end

end AIMath.Markov
