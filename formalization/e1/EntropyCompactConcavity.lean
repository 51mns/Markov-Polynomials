import EntropyDualAnalytic
import Mathlib.Analysis.Convex.Deriv

namespace AIMath.Markov
open Set Filter Metric
open scoped Topology ContDiff

private theorem compact_neg_hessian (f : SaddlePlane → ℝ) (K : Set SaddlePlane)
    (hK : IsCompact K) (hc : ∀ x ∈ K, ContDiffAt ℝ 2 f x)
    (hn : ∀ x ∈ K, ∀ d ≠ 0, ((fderiv ℝ (fderiv ℝ f) x) d) d < 0) :
    ∃ m > 0, ∀ x ∈ K, ∀ d, ((fderiv ℝ (fderiv ℝ f) x) d) d ≤ -m*‖d‖^2 := by
  by_cases hne : K.Nonempty
  · let S := K ×ˢ sphere (0:SaddlePlane) 1
    let q (p : SaddlePlane × SaddlePlane) := -((fderiv ℝ (fderiv ℝ f) p.1) p.2) p.2
    have hH : ContinuousOn (fderiv ℝ (fderiv ℝ f)) K := by
      intro x hx
      have h' : ContDiffAt ℝ ((1:WithTop ℕ∞)+1) f x := hc x hx
      have hh := h'.fderiv_right_succ
      exact ((hh.fderiv_right (show (0:WithTop ℕ∞)+1 ≤ 1 by simp)).continuousAt).continuousWithinAt
    have hQ : ContinuousOn q S := by
      have hF := hH.comp (continuous_fst.continuousOn (s := S))
        (show MapsTo Prod.fst S K from fun p hp => hp.1)
      exact ((hF.clm_apply continuous_snd.continuousOn).clm_apply continuous_snd.continuousOn).neg
    have hS : IsCompact S := hK.prod (isCompact_sphere _ _)
    have hs : (1,0) ∈ sphere (0:SaddlePlane) 1 := by
      rw [mem_sphere,dist_zero_right,Prod.norm_def]
      simp
    obtain ⟨p,hp,hmin⟩ := hS.exists_isMinOn (hne.prod ⟨_,hs⟩) hQ
    have hnz : p.2 ≠ 0 := by
      have hh : ‖p.2‖ = 1 := by simpa [mem_sphere,dist_zero_right] using hp.2
      intro e
      simp [e] at hh
    refine ⟨q p,neg_pos.mpr (hn _ hp.1 _ hnz),?_⟩
    intro x hx d
    by_cases hd : d=0
    · simp [hd]
    let e := ‖d‖⁻¹ • d
    have hnorm : ‖d‖ ≠ 0 := norm_ne_zero_iff.mpr hd
    have he : e ∈ sphere (0:SaddlePlane) 1 := by
      rw [mem_sphere,dist_zero_right]
      dsimp [e]
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity),inv_mul_cancel₀ hnorm]
    have hL := hmin (show (x,e) ∈ S from ⟨hx,he⟩)
    have hl : d = ‖d‖ • e := by
      dsimp [e]
      rw [smul_smul,mul_inv_cancel₀ hnorm,one_smul]
    calc
      _ = ‖d‖^2 * ((fderiv ℝ (fderiv ℝ f) x) e) e := by
        conv_lhs => rw [hl]
        simp only [ContinuousLinearMap.map_smul,ContinuousLinearMap.smul_apply,smul_eq_mul]
        ring
      _ ≤ _ := by
        change q p ≤ -((fderiv ℝ (fderiv ℝ f) x) e) e at hL
        have hh := mul_le_mul_of_nonneg_left (neg_le_neg hL) (sq_nonneg ‖d‖)
        simpa [mul_comm] using hh
  · refine ⟨1,zero_lt_one,?_⟩
    intro x hx
    exact False.elim (hne ⟨x,hx⟩)

theorem compact_strong_concavity_of_negative_Hessian (f : SaddlePlane → ℝ) (K : Set SaddlePlane)
    (hK : IsCompact K) (hv : Convex ℝ K) (hc : ∀ x ∈ K, ContDiffAt ℝ 2 f x)
    (hn : ∀ x ∈ K, ∀ d ≠ 0, ((fderiv ℝ (fderiv ℝ f) x) d) d < 0) :
    ∃ m > 0, ∀ x ∈ K, ∀ y ∈ K, ∀ a : ℝ, 0 ≤ a → a ≤ 1 →
      (1-a)*f x+a*f y+(m/2)*a*(1-a)*‖y-x‖^2 ≤ f ((1-a) • x+a • y) := by
  obtain ⟨m,hm,H⟩ := compact_neg_hessian f K hK hc hn
  refine ⟨m,hm,?_⟩
  intro x hx y hy a ha ha'
  let d := y-x
  let L (t : ℝ) := x+t • d
  have hLe (t : ℝ) : L t = (1-t) • x+t • y := by
    simp only [L,d,smul_sub,sub_smul,one_smul]
    abel
  have hLK (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : L t ∈ K := by
    rw [hLe]
    exact hv hx hy (sub_nonneg.mpr ht.2) ht.1 (by ring)
  let w := (m/2)*‖d‖^2
  let g (t : ℝ) := f (L t)+w*t^2
  let g' (t : ℝ) := (fderiv ℝ f (L t)) d + 2*w*t
  let g'' (t : ℝ) := ((fderiv ℝ (fderiv ℝ f) (L t)) d) d + 2*w
  have hL (t : ℝ) : HasDerivAt L d t := by
    simpa [L] using ((hasDerivAt_id t).smul_const d).const_add x
  have hDeriv (t : ℝ) (ht : ContDiffAt ℝ 2 f (L t)) : HasDerivAt g (g' t) t := by
    have hp := ((ht.differentiableAt (by norm_num)).hasFDerivAt).comp_hasDerivAt t (hL t)
    convert hp.add (((hasDerivAt_id t).pow 2).const_mul w) using 1; simp [g',w]; ring
  have hSecond (t : ℝ) (ht : ContDiffAt ℝ 2 f (L t)) : HasDerivAt (deriv g) (g'' t) t := by
    have h₁ := (ht.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
    have h₂ := h₁.hasFDerivAt.comp_hasDerivAt t (hL t)
    have h₃ := (ContinuousLinearMap.apply ℝ ℝ d).hasFDerivAt.comp_hasDerivAt t h₂
    have h₄ : HasDerivAt g' (g'' t) t := by
      simpa [g',g''] using h₃.add ((hasDerivAt_id t).const_mul (2*w))
    apply h₄.congr_of_eventuallyEq
    filter_upwards [(ht.eventually (by simp)).filter_mono (hL t).continuousAt] with u hu
    exact (hDeriv u hu).deriv
  have hConc : ConcaveOn ℝ (Icc (0:ℝ) 1) g := by
    apply concaveOn_of_deriv2_nonpos' (convex_Icc _ _)
    · exact fun t ht => (hDeriv t (hc _ (hLK t ht))).differentiableAt.differentiableWithinAt
    · exact fun t ht => (hSecond t (hc _ (hLK t ht))).differentiableAt.differentiableWithinAt
    · intro t ht
      change deriv (deriv g) t ≤ 0
      rw [(hSecond t (hc _ (hLK t ht))).deriv]
      dsimp [g'',w]
      linarith [H _ (hLK t ht) d]
  have hi := hConc.2 (show (0:ℝ) ∈ Icc 0 1 by norm_num)
    (show (1:ℝ) ∈ Icc 0 1 by norm_num) (sub_nonneg.mpr ha') ha (by ring)
  rw [show (1-a) • (0:ℝ)+a • (1:ℝ)=a by simp] at hi
  have h0 : L 0=x := by simp [L]
  have h1 : L 1=y := by simp [L,d]
  simp only [smul_eq_mul,g,h0,h1] at hi
  rw [hLe] at hi
  dsimp [w,d] at hi
  nlinarith

#print axioms compact_strong_concavity_of_negative_Hessian
#print axioms compact_neg_hessian
end AIMath.Markov
