import ExplicitThreshold
import UniformI1

namespace AIMath.Markov.I1
open MvPolynomial

theorem explicitFiniteWord_I1 (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (H : List Bool) (c d : Point)
    (hLen : Real.exp (800/δ) ≤ (H.length:ℝ)) (hDir : i1Adjacent d)
    (hBall : Metric.closedBall (centerVec c) (δ*(H.length:ℝ)) ⊆
      convexHull ℝ (markovPathExponents H '' (admissibleMarkovPaths H : Set (Bool × SuffixChoice H)))) :
    siteCoeff H (c+(-d)) * siteCoeff H (c+d) < (siteCoeff H c)^2 := by
  let C := 2/δ
  have hL1 : (1:ℝ) ≤ H.length :=
    (Real.one_le_exp_iff.mpr (by positivity : 0 ≤ 800/δ)).trans hLen
  have hL' : 0 < (H.length:ℝ) := zero_lt_one.trans_le hL1
  have hL : 0 < H.length := by exact_mod_cast hL'
  have hlogs : Real.log 2 + Real.log 3 ≤ 2 := by
    rw [← Real.log_mul (by norm_num : (2:ℝ) ≠ 0) (by norm_num : (3:ℝ) ≠ 0)]
    apply Real.log_le_iff_le_exp (by norm_num) |>.2
    have hE := Real.sum_le_exp_of_nonneg (by norm_num : 0 ≤ (2:ℝ)) 4
    norm_num [Finset.sum_range_succ, Nat.factorial] at hE
    nlinarith
  obtain ⟨τ,hτ,hs⟩ := markovFiniteSaddle_bounded H (centerVec c) δ hδ hBall hL
  have hτ' : ‖τ‖ ≤ C := by
    apply hτ.trans
    apply (div_le_iff₀ (mul_pos hδ hL')).mpr
    have he : C*(δ*(H.length:ℝ)) = 2*(H.length:ℝ) := by
      dsimp [C]; field_simp
    rw [he]
    have hL2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    nlinarith only [mul_nonneg hL2 (sub_nonneg.mpr hL1),
      mul_le_mul_of_nonneg_right hlogs hL'.le]
  have hx : |τ 0| ≤ C := (by
    simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le τ (0:Fin 2) : |τ 0| ≤ ‖τ‖).trans hτ'
  have hy : |τ 1| ≤ C := (by
    simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le τ (1:Fin 2) : |τ 1| ≤ ‖τ‖).trans hτ'
  have hstat (d e : ℝ) := stationary_fderiv_to_word_moment H c τ d e hs
  obtain ⟨hd₁,hd₂⟩ := i1Adjacent_energy hDir
  exact word_minor_of_positive_contrast H c d (τ 0) (τ 1)
    (explicitWordContrast δ hδ hδ1 H c d (τ 0) (τ 1) hLen hx hy (hstat 1 0) (hstat 0 1) hd₁ hd₂)

/-- Published numerical I1 threshold for actual integer EVW coefficients,
with both required neighbor triples constructed from the finite margin. -/
theorem explicitFiniteEVW_I1_with_neighbors (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (turns : List Bool) (hlabel : fareyLabel (0,1) (1,2) turns = (a,a+b))
    (i j k : ℕ) (d : Point) :
    let H := (christoffelInternal a b).map not
    let c : Point := ((i:ℤ),(k:ℤ))
    Real.exp (800/δ) ≤ (H.length:ℝ) → i1Adjacent d →
    Metric.closedBall (centerVec c) (δ*(H.length:ℝ)) ⊆
      convexHull ℝ (markovPathExponents H '' (admissibleMarkovPaths H : Set (Bool × SuffixChoice H))) →
    i+j+k = a+b-1 →
    ∃ iL jL kL iR jR kR : ℕ,
      iL+jL+kL = a+b-1 ∧ iR+jR+kR = a+b-1 ∧
      ((iL:ℤ),(kL:ℤ)) = c+(-d) ∧ ((iR:ℤ),(kR:ℤ)) = c+d ∧
      let P := evwNumerator (X 0 : CoeffUVW) (X 1) (X 2) turns
      P.coeff (triple iL jL kL) * P.coeff (triple iR jR kR) < (P.coeff (triple i j k))^2 := by
  intro H c hlen hd hBall hCenter
  have hRad : 2 ≤ δ*(H.length:ℝ) := by
    have hg : 800/δ ≤ (H.length:ℝ) := (by linarith [Real.add_one_le_exp (800/δ)] :
      800/δ ≤ Real.exp (800/δ)).trans hlen
    have hgg := (div_le_iff₀ hδ).mp hg
    linarith only [hgg,show (H.length:ℝ)*δ = δ*(H.length:ℝ) by ring]
  have hTot : H.length+1 = a+b-1 := by
    dsimp [H,christoffelInternal]
    simp
    omega
  obtain ⟨⟨iL,jL,kL,hL,hl⟩,⟨iR,jR,kR,hR,hr⟩⟩ := neighbor_degree_of_margin H c d _ hRad hd hBall
  rw [hTot] at hL hR
  have hm := explicitFiniteWord_I1 δ hδ hδ1 H c d hlen hd hBall
  rw [← hl, ← hr, ← wordCoeff_EVW ha hb turns hlabel iL jL kL hL,
    ← wordCoeff_EVW ha hb turns hlabel iR jR kR hR,
    ← wordCoeff_EVW ha hb turns hlabel i j k hCenter] at hm
  refine ⟨iL,jL,kL,iR,jR,kR,hL,hR,hl,hr,?_⟩
  exact_mod_cast hm

#print axioms explicitFiniteWord_I1
#print axioms explicitFiniteEVW_I1_with_neighbors
end AIMath.Markov.I1
