import EntropyCoefficientLimit
import EntropyStrictConcavity

namespace AIMath.Markov
open Filter Set I1 MvPolynomial
open scoped Topology

theorem actualEVW_coefficient_canonical_entropy
    (a b : ℕ → ℕ) (turns : ℕ → List Bool) (α : ℝ)
    (i j k : ℕ → ℕ) (z : MarkovTiltSpace)
    (ha : ∀ n, 0 < a n) (hab : ∀ n, a n < b n)
    (hcop : ∀ n, (a n).Coprime (b n))
    (hlab : ∀ n, fareyLabel (0,1) (1,2) (turns n) = (a n, a n+b n))
    (hdeg : ∀ n, i n+j n+k n = a n+b n-1)
    (hbInf : Tendsto (fun n => (b n : ℝ)) atTop atTop) (hα : 0 ≤ α)
    (hslope : Tendsto (fun n => (a n : ℝ)/(b n : ℝ)) atTop (𝓝 α))
    (hc : Tendsto (fun n => (b n : ℝ)⁻¹ • centerVec ((i n:ℤ),(k n:ℤ))) atTop (𝓝 z))
    (h0 : 0 < z 0) (h1 : 0 < z 1) (h2 : z 0 + z 1 < 1+α)
    (h3 : -(α^2) < (1-α)*z 0 - α*z 1) :
    let coeff n : ℝ := ((evwNumerator (X 0 : CoeffUVW) (X 1) (X 2) (turns n)).coeff
      (triple (i n) (j n) (k n)) : ℤ)
    (∀ᶠ n in atTop, 0 < coeff n) ∧
      Tendsto (fun n => Real.log (coeff n)/(b n : ℝ)) atTop
        (𝓝 (canonicalEntropy α (tiltCoordinates z))) := by
  intro coeff
  obtain ⟨x,hxmin,_,hpos,hlim⟩ := actualEVW_coefficient_entropy_limit a b turns α i j k z
    ha hab hcop hlab hdeg hbInf hα hslope hc h0 h1 h2 h3
  have hEq : canonicalEntropy α (tiltCoordinates z) =
      limitingSaddleObjective α (tiltCoordinates z) x := by
    apply IsLeast.csInf_eq
    refine ⟨⟨x,rfl⟩,?_⟩
    rintro _ ⟨y,rfl⟩
    exact hxmin y
  exact ⟨hpos,hEq.symm ▸ hlim⟩

#print axioms actualEVW_coefficient_canonical_entropy
end AIMath.Markov
