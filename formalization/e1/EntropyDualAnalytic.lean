import EntropyDualHessian
import EntropyJointAnalyticPressure

namespace AIMath.Markov
open Set Filter
open scoped Topology ContDiff

/-- Genuine joint analyticity of the canonical coefficient entropy throughout
the strict limiting interior, through the analytic inverse pressure gradient. -/
theorem canonicalEntropy_joint_analytic
    (a b : ℕ → ℕ) (turns : ℕ → List Bool) (α : ℝ)
    (ha : ∀ n, 0 < a n) (hab : ∀ n, a n < b n)
    (hcop : ∀ n, (a n).Coprime (b n))
    (hlab : ∀ n, fareyLabel (0,1) (1,2) (turns n) = (a n, a n+b n))
    (hbInf : Tendsto (fun n => (b n : ℝ)) atTop atTop) (hα : 0 ≤ α)
    (hslope : Tendsto (fun n => (a n : ℝ)/(b n : ℝ)) atTop (𝓝 α))
    (z : SaddlePlane) (hz : z ∈ entropyInterior α) :
    AnalyticAt ℝ (canonicalEntropy α) z := by
  let P := realMarkovPressure α
  let g := pressureGradient P
  have hP := realMarkovPressure_joint_analytic a b turns α ha hab hcop hlab hbInf hα hslope
  have hConv := realMarkovPressure_convexOn a b turns α ha hab hcop hlab hbInf hα hslope
  obtain ⟨_,x,A,hzA,hA,_,_⟩ :=
    canonicalEntropy_joint_Hessian_neg a b turns α ha hab hcop hlab hbInf hα hslope z hz
  have hGa : AnalyticAt ℝ g x :=
    AnalyticAt.comp (x := x) (dualToPlane.analyticAt _) (hP.fderiv x (mem_univ x))
  have hGc : ContDiffAt ℝ ω g x := hGa.contDiffAt
  have hDf : HasFDerivAt g (A : SaddlePlane →L[ℝ] SaddlePlane) x := by
    rw [hA]
    exact hGa.differentiableAt.hasFDerivAt
  have hDS := hGc.hasStrictFDerivAt' hDf (by simp)
  let J := hDS.localInverse g A x
  have hJ : ContDiffAt ℝ ω J (g x) := hGc.to_localInverse hDf (by simp)
  have gz : g x = z := hzA
  rw [gz] at hJ
  have hRight := hDS.eventually_right_inverse
  change ∀ᶠ y in 𝓝 (g x), g (J y) = y at hRight
  rw [gz] at hRight
  have hval : canonicalEntropy α =ᶠ[𝓝 z] (fun y => P (J y)-saddlePairing (J y) y) := by
    filter_upwards [hRight] with y hy
    apply IsLeast.csInf_eq
    refine ⟨⟨J y,rfl⟩,?_⟩
    rintro _ ⟨v,rfl⟩
    exact (globalMin_iff_pressureGradient P (fun v => (hP v (mem_univ v)).differentiableAt)
      hConv _ _).mpr hy v
  have hJa : AnalyticAt ℝ J z := hJ.analyticAt
  have hPL := (hP (J z) (mem_univ (J z))).comp hJa
  have h₁ : AnalyticAt ℝ (fun y => (J y).1*y.1) z :=
    (analyticAt_fst.comp hJa).mul analyticAt_fst
  have h₂ : AnalyticAt ℝ (fun y => (J y).2*y.2) z :=
    (analyticAt_snd.comp hJa).mul analyticAt_snd
  exact (hPL.sub (h₁.add h₂)).congr hval.symm

#print axioms canonicalEntropy_joint_analytic
end AIMath.Markov
