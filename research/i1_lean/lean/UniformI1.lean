/- Publication projection from AIMath Project I1 numerical source 6199637.
   Modified only to replace QualI1 with the direct SaddleMoment and WordEVW imports; theorem bodies unchanged. -/
import SaddleMoment
import WordEVW

namespace AIMath.Markov.I1
open MvPolynomial

/-- The three adjacent directions in the published (i,k) coordinates. -/
def i1Adjacent (d : Point) : Prop := d = (1,0) ∨ d = (1,-1) ∨ d = (0,-1)

theorem i1Adjacent_energy {d : Point} (hd : i1Adjacent d) :
    0 < ((d.1:ℝ)^2+(d.2:ℝ)^2) ∧ ((d.1:ℝ)^2+(d.2:ℝ)^2) ≤ 2 := by
  rcases hd with hd|hd|hd <;> subst d <;> norm_num

/-- Qualitative uniform I1: one unspecified length cutoff for all transfer
words whose center's closed ball of radius δ times the *word length*
is contained in the actual finite support convex hull. -/
theorem uniformFiniteWord_I1 (δ : ℝ) (hδ : 0 < δ) :
    ∃ K : ℝ, ∀ (H : List Bool) (c d : Point), K ≤ (H.length:ℝ) → i1Adjacent d →
      Metric.closedBall (centerVec c) (δ*(H.length:ℝ)) ⊆
        convexHull ℝ (markovPathExponents H '' (admissibleMarkovPaths H : Set (Bool × SuffixChoice H))) →
        siteCoeff H (c+(-d)) * siteCoeff H (c+d) < (siteCoeff H c)^2 := by
  let C := (Real.log 2 + Real.log 3)/δ
  have hL2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hL3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  obtain ⟨K,hK⟩ := word_stationary_eventual_positive_contrast C hC
  refine ⟨max 1 K,?_⟩
  intro H c d hLen hDir hBall
  have h1 : (1:ℝ) ≤ H.length := (le_max_left _ _).trans hLen
  have hL : 0 < H.length := by
    have hh : 0 < (H.length:ℝ) := by linarith
    exact_mod_cast hh
  have hL' : 0 < (H.length:ℝ) := by positivity
  obtain ⟨τ,hτ,hs⟩ := markovFiniteSaddle_bounded H (centerVec c) δ hδ hBall hL
  have hτ' : ‖τ‖ ≤ C := by
    apply hτ.trans
    apply (div_le_iff₀ (mul_pos hδ hL')).mpr
    have he : C*(δ*(H.length:ℝ)) = (Real.log 2+Real.log 3)*(H.length:ℝ) := by
      dsimp [C]; field_simp
    rw [he]
    nlinarith only [mul_nonneg hL2.le (sub_nonneg.mpr h1)]
  have hx : |τ 0| ≤ C := (by
    simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le τ (0:Fin 2) : |τ 0| ≤ ‖τ‖).trans hτ'
  have hy : |τ 1| ≤ C := (by
    simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le τ (1:Fin 2) : |τ 1| ≤ ‖τ‖).trans hτ'
  have hstat (d e : ℝ) := stationary_fderiv_to_word_moment H c τ d e hs
  obtain ⟨hd₁,hd₂⟩ := i1Adjacent_energy hDir
  exact word_minor_of_positive_contrast H c d (τ 0) (τ 1)
    (hK H c d (τ 0) (τ 1) ((le_max_right _ _).trans hLen) hx hy (hstat 1 0) (hstat 0 1) hd₁ hd₂)

/-- The same single uniform finite-margin cutoff for the actual EVW polynomial.
The three exponent triples are nonnegative and lie on the degree plane. -/
theorem uniformFiniteEVW_I1 (δ : ℝ) (hδ : 0 < δ) :
    ∃ K : ℝ, ∀ {a b : ℕ} (_ha : 0 < a) (_hb : 0 < b)
      (turns : List Bool) (_hlabel : fareyLabel (0,1) (1,2) turns = (a,a+b))
      (i j k iL jL kL iR jR kR : ℕ) (d : Point),
      let H := (christoffelInternal a b).map not
      let c : Point := ((i:ℤ),(k:ℤ))
      K ≤ (H.length:ℝ) → i1Adjacent d →
      Metric.closedBall (centerVec c) (δ*(H.length:ℝ)) ⊆
        convexHull ℝ (markovPathExponents H '' (admissibleMarkovPaths H : Set (Bool × SuffixChoice H))) →
      i+j+k = a+b-1 → iL+jL+kL = a+b-1 → iR+jR+kR = a+b-1 →
      ((iL:ℤ),(kL:ℤ)) = c+(-d) → ((iR:ℤ),(kR:ℤ)) = c+d →
      let P := evwNumerator (X 0 : CoeffUVW) (X 1) (X 2) turns
      P.coeff (triple iL jL kL) * P.coeff (triple iR jR kR) < (P.coeff (triple i j k))^2 := by
  obtain ⟨K,hK⟩ := uniformFiniteWord_I1 δ hδ
  refine ⟨K,?_⟩
  intro a b ha hb turns hlabel i j k iL jL kL iR jR kR d H c hlen hdir hBall h0 hL hR hl hr P
  have hm := hK H c d hlen hdir hBall
  rw [← hl, ← hr, ← wordCoeff_EVW ha hb turns hlabel iL jL kL hL,
    ← wordCoeff_EVW ha hb turns hlabel iR jR kR hR,
    ← wordCoeff_EVW ha hb turns hlabel i j k h0] at hm
  exact_mod_cast hm


theorem actualSupport_triangle (H : List Bool) {z : MarkovTiltSpace}
    (hz : z ∈ convexHull ℝ (markovPathExponents H '' (admissibleMarkovPaths H : Set (Bool × SuffixChoice H)))) :
    0 ≤ z 0 ∧ 0 ≤ z 1 ∧ z 0 + z 1 ≤ (H.length:ℝ)+1 := by
  let P (n : Fin 2) : MarkovTiltSpace →L[ℝ] ℝ := PiLp.proj 2 (fun _ => ℝ) n
  let T := {y : MarkovTiltSpace | 0 ≤ P 0 y} ∩ {y : MarkovTiltSpace | 0 ≤ P 1 y} ∩
    {y : MarkovTiltSpace | (P 0 + P 1) y ≤ (H.length:ℝ)+1}
  have hconv : Convex ℝ T :=
    ((convex_halfSpace_ge (P 0).isLinear 0).inter
      (convex_halfSpace_ge (P 1).isLinear 0)).inter
      (convex_halfSpace_le (P 0 + P 1).isLinear _)
  have hsel : markovPathExponents H '' (admissibleMarkovPaths H : Set (Bool × SuffixChoice H)) ⊆ T := by
    rintro z ⟨p,hp,rfl⟩
    change (0 ≤ markovPathExponents H p 0 ∧ 0 ≤ markovPathExponents H p 1) ∧
      markovPathExponents H p 0 + markovPathExponents H p 1 ≤ _
    have hi := congrArg (fun m : ℤ => (m:ℝ)) (fullExponent_first H p)
    have hk := congrArg (fun m : ℤ => (m:ℝ)) (fullExponent_third H p)
    change ((fullExponent H p 0 : ℕ) : ℝ) = (fullPathI H p : ℝ) at hi
    change ((fullExponent H p 2 : ℕ) : ℝ) = (fullPathK H p : ℝ) at hk
    change (0 ≤ (fullPathI H p:ℝ) ∧ 0 ≤ (fullPathK H p:ℝ)) ∧
      (fullPathI H p:ℝ)+(fullPathK H p:ℝ) ≤ _
    rw [← hi,← hk]
    refine ⟨⟨by positivity,by positivity⟩,?_⟩
    have hnat : fullExponent H p 0 + fullExponent H p 2 ≤ H.length+1 := by
      have := fullExponent_total H p
      omega
    exact_mod_cast hnat
  have hmem := convexHull_min hsel hconv hz
  exact ⟨hmem.1.1,hmem.1.2,hmem.2⟩

theorem neighbor_degree_of_margin (H : List Bool) (c d : Point) (r : ℝ) (hr : 2 ≤ r)
    (hd : i1Adjacent d)
    (hb : Metric.closedBall (centerVec c) r ⊆
      convexHull ℝ (markovPathExponents H '' (admissibleMarkovPaths H : Set (Bool × SuffixChoice H)))) :
    (∃ i j k : ℕ, i+j+k = H.length+1 ∧ ((i:ℤ),(k:ℤ)) = c+(-d)) ∧
    (∃ i j k : ℕ, i+j+k = H.length+1 ∧ ((i:ℤ),(k:ℤ)) = c+d) := by
  have hp (p : Point) (h : dist (centerVec p) (centerVec c) ≤ 2) :
      ∃ i j k : ℕ, i+j+k = H.length+1 ∧ ((i:ℤ),(k:ℤ)) = p := by
    have hB := actualSupport_triangle H (hb (Metric.mem_closedBall.mpr (h.trans hr)))
    change 0 ≤ (p.1:ℝ) ∧ 0 ≤ (p.2:ℝ) ∧ (p.1:ℝ)+(p.2:ℝ) ≤ (H.length:ℝ)+1 at hB
    have hI : 0 ≤ p.1 := by exact_mod_cast hB.1
    have hK : 0 ≤ p.2 := by exact_mod_cast hB.2.1
    have hsum : p.1+p.2 ≤ (H.length:ℤ)+1 := by exact_mod_cast hB.2.2
    let y : ℤ := (H.length:ℤ)+1 - p.1 - p.2
    have hy : 0 ≤ y := by dsimp [y]; omega
    refine ⟨p.1.toNat,y.toNat,p.2.toNat,?_,?_⟩
    · have hcast : ((p.1.toNat+y.toNat+p.2.toNat:ℕ):ℤ) = ((H.length+1:ℕ):ℤ) := by
        push_cast
        rw [Int.toNat_of_nonneg hI,Int.toNat_of_nonneg hy,Int.toNat_of_nonneg hK]
        dsimp [y]; ring
      exact_mod_cast hcast
    · exact Prod.ext (Int.toNat_of_nonneg hI) (Int.toNat_of_nonneg hK)
  have habs (p : Point) (h₁ : (p.1:ℝ) - (c.1:ℝ) = 0 ∨
      (p.1:ℝ) - (c.1:ℝ) = 1 ∨ (p.1:ℝ) - (c.1:ℝ) = -1)
      (h₂ : (p.2:ℝ) - (c.2:ℝ) = 0 ∨
      (p.2:ℝ) - (c.2:ℝ) = 1 ∨ (p.2:ℝ) - (c.2:ℝ) = -1) :
      dist (centerVec p) (centerVec c) ≤ 2 := by
    rw [dist_eq_norm, EuclideanSpace.norm_eq, Fin.sum_univ_two]
    change Real.sqrt (‖(p.1:ℝ)-(c.1:ℝ)‖^2 + ‖(p.2:ℝ)-(c.2:ℝ)‖^2) ≤ 2
    apply (Real.sqrt_le_iff).2
    refine ⟨by norm_num,?_⟩
    rcases h₁ with h₁|h₁|h₁ <;> rcases h₂ with h₂|h₂|h₂ <;> rw [h₁,h₂] <;> norm_num
  constructor <;> apply hp <;> apply habs <;>
    rcases hd with hd|hd|hd <;> subst d <;> simp [Prod.fst_add,Prod.snd_add] <;> push_cast <;> ring_nf


/-- Uniform strict EVW positivity with both required degree-plane neighbors
constructed from the radius condition, not supplied as extra assumptions. -/
theorem uniformFiniteEVW_I1_with_neighbors (δ : ℝ) (hδ : 0 < δ) :
    ∃ K : ℝ, ∀ {a b : ℕ} (_ha : 0 < a) (_hb : 0 < b)
      (turns : List Bool) (_hlabel : fareyLabel (0,1) (1,2) turns = (a,a+b))
      (i j k : ℕ) (d : Point),
      let H := (christoffelInternal a b).map not
      let c : Point := ((i:ℤ),(k:ℤ))
      K ≤ (H.length:ℝ) → i1Adjacent d →
      Metric.closedBall (centerVec c) (δ*(H.length:ℝ)) ⊆
        convexHull ℝ (markovPathExponents H '' (admissibleMarkovPaths H : Set (Bool × SuffixChoice H))) →
      i+j+k = a+b-1 →
      ∃ iL jL kL iR jR kR : ℕ,
      iL+jL+kL = a+b-1 ∧ iR+jR+kR = a+b-1 ∧
      ((iL:ℤ),(kL:ℤ)) = c+(-d) ∧ ((iR:ℤ),(kR:ℤ)) = c+d ∧
      let P := evwNumerator (X 0 : CoeffUVW) (X 1) (X 2) turns
      P.coeff (triple iL jL kL) * P.coeff (triple iR jR kR) < (P.coeff (triple i j k))^2 := by
  obtain ⟨K,hK⟩ := uniformFiniteEVW_I1 δ hδ
  refine ⟨max K (2/δ),?_⟩
  intro a b ha hb turns hlabel i j k d H c hlen hDir hBall hCenter
  have hRadius : 2 ≤ δ*(H.length:ℝ) := by
    have h : 2/δ ≤ (H.length:ℝ) := (le_max_right _ _).trans hlen
    simpa only [mul_comm] using (div_le_iff₀ hδ).mp h
  have hTotal : H.length+1 = a+b-1 := by
    dsimp [H,christoffelInternal]
    simp
    omega
  obtain ⟨⟨iL,jL,kL,hL,hl⟩,⟨iR,jR,kR,hR,hr⟩⟩ :=
    neighbor_degree_of_margin H c d _ hRadius hDir hBall
  rw [hTotal] at hL hR
  exact ⟨iL,jL,kL,iR,jR,kR,hL,hR,hl,hr,hK ha hb turns hlabel i j k iL jL kL iR jR kR d
    ((le_max_left _ _).trans hlen) hDir hBall hCenter hL hR hl hr⟩

#print axioms uniformFiniteEVW_I1_with_neighbors
#print axioms actualSupport_triangle
#print axioms neighbor_degree_of_margin
#print axioms i1Adjacent_energy
#print axioms uniformFiniteWord_I1
#print axioms uniformFiniteEVW_I1
end AIMath.Markov.I1
