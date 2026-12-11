import WordFourier
import EVWRecurrence

namespace AIMath.Markov.I1

open MvPolynomial
open scoped BigOperators Matrix

noncomputable section

abbrev Exp3 := Fin 3 →₀ ℕ
abbrev CoeffUVW := MvPolynomial (Fin 3) ℤ

def cohnUVW (H : List Bool) : CoeffUVW := cohnInteriorW (X 0) (X 1) (X 2) (H.map not)

def atom (dst mark : Bool) : Fin 3 :=
  if mark then 2 else if dst then 0 else 1

def suffixExponent : (H : List Bool) → SuffixChoice H → Exp3
  | [], _ => 0
  | _ :: t, ((dst, mark), p) => Finsupp.single (atom dst mark) 1 + suffixExponent t p

def fullExponent (H : List Bool) (p : FullPath H) : Exp3 :=
  Finsupp.single (atom p.1 false) 1 + suffixExponent H p.2

theorem suffixExponent_first (H : List Bool) (p : SuffixChoice H) :
    suffixExponent H p 0 = suffixI H p := by
  induction H with
  | nil => rfl
  | cons a t ih =>
    obtain ⟨⟨dst, mark⟩, p⟩ := p
    cases dst <;> cases mark <;> simp [suffixExponent, suffixI, atom, ih]

theorem suffixExponent_third (H : List Bool) (p : SuffixChoice H) :
    suffixExponent H p 2 = suffixK H p := by
  induction H with
  | nil => rfl
  | cons a t ih =>
    obtain ⟨⟨dst, mark⟩, p⟩ := p
    cases dst <;> cases mark <;> simp [suffixExponent, suffixK, atom, ih]

theorem suffixExponent_total (H : List Bool) (p : SuffixChoice H) :
    suffixExponent H p 0 + suffixExponent H p 1 + suffixExponent H p 2 = H.length := by
  induction H with
  | nil => rfl
  | cons a t ih =>
    obtain ⟨⟨dst, mark⟩, p⟩ := p
    have hp := ih p
    cases dst <;> cases mark <;> simp [suffixExponent, atom] <;> omega

theorem fullExponent_first (H : List Bool) (p : FullPath H) :
    (fullExponent H p 0 : ℤ) = fullPathI H p := by
  obtain ⟨s,p⟩ := p
  cases s <;> simp [fullExponent, atom, fullPathI, suffixExponent_first]

theorem fullExponent_third (H : List Bool) (p : FullPath H) :
    (fullExponent H p 2 : ℤ) = fullPathK H p := by
  obtain ⟨s,p⟩ := p
  cases s <;> simp [fullExponent, atom, fullPathK, suffixExponent_third]

theorem fullExponent_total (H : List Bool) (p : FullPath H) :
    fullExponent H p 0 + fullExponent H p 1 + fullExponent H p 2 = H.length+1 := by
  obtain ⟨s,p⟩ := p
  have hp := suffixExponent_total H p
  cases s <;> simp [fullExponent, atom] <;> omega

def bitFin (b : Bool) : Fin 2 := if b then 1 else 0

theorem bitFin_sum (f : Fin 2 → CoeffUVW) :
    ∑ b : Bool, f (bitFin b) = ∑ i : Fin 2, f i := by
  rw [Fintype.sum_bool, Fin.sum_univ_two]
  simp [bitFin, add_comm]

def suffixPoly (H : List Bool) (src : Bool) (p : SuffixChoice H) : CoeffUVW :=
  if suffixAllowed H src p then monomial (suffixExponent H p) 1 else 0

theorem suffixPoly_cons (a : Bool) (H : List Bool) (src dst mark : Bool) (p : SuffixChoice H) :
    suffixPoly (a::H) src ((dst, mark),p) =
      (if markAllowed a src dst mark then X (atom dst mark) else 0) * suffixPoly H dst p := by
  cases hp : suffixAllowed H dst p <;> cases hm : markAllowed a src dst mark <;>
    simp [suffixPoly, suffixAllowed, suffixExponent, hm, hp, X, monomial_mul]

theorem letter_choice_sum (a src dst : Bool) :
    (∑ mark : Bool, if markAllowed a src dst mark then X (atom dst mark) else 0 : CoeffUVW)
      = cohnLetterW (X 0) (X 1) (X 2) (!a) (bitFin src) (bitFin dst) := by
  rw [Fintype.sum_bool]
  cases a <;> cases src <;> cases dst <;>
    simp [markAllowed, atom, cohnLetterW, bitFin, add_comm]

theorem suffix_poly_matrix (H : List Bool) (src : Bool) :
    (∑ p : SuffixChoice H, suffixPoly H src p) =
      (cohnWordW (X 0) (X 1) (X 2) (H.map not) *ᵥ fun _ => 1) (bitFin src) := by
  induction H generalizing src with
  | nil =>
    simp [suffixPoly, suffixAllowed, suffixExponent, cohnWordW]
    change Fintype.card Unit = 1
    simp
  | cons a H ih =>
    change (∑ p : (Bool × Bool) × SuffixChoice H, suffixPoly (a::H) src p) = _
    simp only [Fintype.sum_prod_type, suffixPoly_cons, ← Finset.mul_sum, ih]
    have hw : cohnWordW (X 0 : CoeffUVW) (X 1) (X 2) ((a::H).map not) =
        cohnLetterW (X 0) (X 1) (X 2) (!a) * cohnWordW (X 0) (X 1) (X 2) (H.map not) := rfl
    rw [hw, ← Matrix.mulVec_mulVec]
    conv_rhs => rw [Matrix.mulVec, dotProduct]
    rw [← bitFin_sum]
    apply Finset.sum_congr rfl
    intro dst _
    rw [← Finset.sum_mul, letter_choice_sum]

def fullPoly (H : List Bool) (p : FullPath H) : CoeffUVW :=
  if suffixAllowed H p.1 p.2 then monomial (fullExponent H p) 1 else 0

theorem full_poly_matrix (H : List Bool) :
    (∑ p : FullPath H, fullPoly H p) = cohnUVW H := by
  have hp (src : Bool) (p : SuffixChoice H) :
      fullPoly H (src,p) = X (atom src false) * suffixPoly H src p := by
    cases h : suffixAllowed H src p <;> simp [fullPoly, fullExponent, suffixPoly, h, X, monomial_mul]
  simp only [FullPath, Fintype.sum_prod_type, hp, ← Finset.mul_sum, suffix_poly_matrix]
  rw [cohnUVW, cohnInteriorW, Fintype.sum_bool]
  simp only [bitFin, Bool.false_eq_true, ↓reduceIte, atom, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
    Matrix.mul_apply]
  simp
  ring

def triple (i j k : ℕ) : Exp3 :=
  Finsupp.single 0 i + Finsupp.single 1 j + Finsupp.single 2 k

theorem fullExponent_iff (H : List Bool) (p : FullPath H) (i j k : ℕ)
    (hdeg : i+j+k = H.length+1) :
    fullExponent H p = triple i j k ↔ fullPathI H p = (i:ℤ) ∧ fullPathK H p = (k:ℤ) := by
  constructor
  · intro h
    rw [← fullExponent_first, ← fullExponent_third, h]
    simp [triple]
  · rintro ⟨hI,hK⟩
    rw [← fullExponent_first] at hI
    rw [← fullExponent_third] at hK
    have h0 : fullExponent H p 0 = i := by exact_mod_cast hI
    have h2 : fullExponent H p 2 = k := by exact_mod_cast hK
    have h1 : fullExponent H p 1 = j := by
      have ht := fullExponent_total H p
      omega
    ext q
    fin_cases q <;> simp [triple, h0,h1,h2]

/-- The path counting table agrees exactly with the original homogeneous
Cohn numerator at the three-variable exponent triple. -/
theorem wordCoeff_cohn (H : List Bool) (i j k : ℕ) (hdeg : i+j+k = H.length+1) :
    ((↑((cohnUVW H).coeff (triple i j k) : ℤ)) : ℝ) = siteCoeff H ((i:ℤ),(k:ℤ)) := by
  classical
  rw [← full_poly_matrix, coeff_sum]
  unfold siteCoeff entropySiteCoefficient
  rw [Finset.sum_filter]
  push_cast
  apply Finset.sum_congr rfl
  intro p _
  have he := fullExponent_iff H p i j k hdeg
  by_cases hp : fullExponent H p = triple i j k
  · obtain ⟨hi,hk⟩ := he.mp hp
    cases hl : suffixAllowed H p.1 p.2 <;>
      simp [fullPoly, hp, fullPathWeight, hl, hi, hk]
  · have hh := fun h => hp (he.mpr h)
    cases hl : suffixAllowed H p.1 p.2 <;>
      simp [fullPoly, fullPathWeight, hl, hp, coeff_monomial]; exact fun hi hk => hh ⟨hi,hk⟩

/-- Original EVW exchange-recurrence coefficients, not a projected surrogate.
The Boolean encoding of the E1 path choices is the complement of B1's. -/
theorem wordCoeff_EVW {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (turns : List Bool)
    (hlabel : fareyLabel (0,1) (1,2) turns = (a,a+b)) (i j k : ℕ)
    (hdeg : i+j+k = a+b-1) :
    ((↑((evwNumerator (X 0 : CoeffUVW) (X 1) (X 2) turns).coeff (triple i j k) : ℤ)) : ℝ) =
      siteCoeff ((christoffelInternal a b).map not) ((i:ℤ),(k:ℤ)) := by
  rw [evw_exchange_eq_internal _ _ _ (X_ne_zero 0) ha hb turns hlabel]
  have hc : ((christoffelInternal a b).map not).map not = christoffelInternal a b := by
    simp [List.map_map, Function.comp_def]
  conv_lhs => rw [← hc]
  apply wordCoeff_cohn
  simp [christoffelInternal]
  omega

/-- Verified interface from the weighted characteristic-function estimate
to a strict minor of three original EVW coefficients on one degree plane. -/
theorem evw_minor_of_positive_contrast {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (turns : List Bool) (hlabel : fareyLabel (0,1) (1,2) turns = (a,a+b))
    (i j k iL jL kL iR jR kR : ℕ)
    (h0 : i+j+k = a+b-1) (hL : iL+jL+kL = a+b-1) (hR : iR+jR+kR = a+b-1)
    (d : Point) (hl : ((iL:ℤ),(kL:ℤ)) = ((i:ℤ),(k:ℤ)) + (-d))
    (hr : ((iR:ℤ),(kR:ℤ)) = ((i:ℤ),(k:ℤ)) + d) (sx sy : ℝ)
    (hp : let H := (christoffelInternal a b).map not
          let c : Point := ((i:ℤ),(k:ℤ))
          0 < (boxIntegral (fun s t =>
            (2 * (1 - (Real.cos ((d.1 : ℝ) * s + (d.2 : ℝ) * t) : ℂ))) *
            phi (wordSites H c) (siteProbability H c sx sy) s t)).re / (2*Real.pi)^2) :
    let P := evwNumerator (X 0 : CoeffUVW) (X 1) (X 2) turns
    P.coeff (triple iL jL kL) * P.coeff (triple iR jR kR) < (P.coeff (triple i j k))^2 := by
  dsimp only
  have hm := word_minor_of_positive_contrast ((christoffelInternal a b).map not)
    ((i:ℤ),(k:ℤ)) d sx sy hp
  rw [← hl, ← hr, ← wordCoeff_EVW ha hb turns hlabel iL jL kL hL,
    ← wordCoeff_EVW ha hb turns hlabel iR jR kR hR,
    ← wordCoeff_EVW ha hb turns hlabel i j k h0] at hm
  exact_mod_cast hm

#print axioms evw_minor_of_positive_contrast
#print axioms wordCoeff_EVW
#print axioms wordCoeff_cohn
#print axioms fullExponent_iff
#print axioms fullExponent_first
#print axioms fullExponent_third
#print axioms fullExponent_total
#print axioms suffix_poly_matrix
#print axioms full_poly_matrix

end
end AIMath.Markov.I1
