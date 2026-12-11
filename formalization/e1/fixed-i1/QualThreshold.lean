import QualPlanar
import ConditionalI1
import ContrastThreshold

namespace AIMath.Markov.I1
open scoped BigOperators

theorem word_stationary_eventual_positive_contrast (M : ℝ) (hM : 0 ≤ M) :
    ∃ K : ℝ, ∀ (H : List Bool) (c d : Point) (sx sy : ℝ), K ≤ (H.length:ℝ) →
      |sx| ≤ M → |sy| ≤ M →
      (moment Finset.univ (baseTiltWeight H sx sy) (centeredDirectionalScore H c 1 0) 1 0 = 0) →
      (moment Finset.univ (baseTiltWeight H sx sy) (centeredDirectionalScore H c 0 1) 1 0 = 0) →
      0 < ((d.1:ℝ)^2+(d.2:ℝ)^2) → ((d.1:ℝ)^2+(d.2:ℝ)^2) ≤ 2 →
      0 < (boxIntegral (fun s t => (2 * (1 - (Real.cos
        ((d.1:ℝ)*s+(d.2:ℝ)*t):ℂ))) *
          phi (wordSites H c) (siteProbability H c sx sy) s t)).re / (2*Real.pi)^2 := by
  let η := Real.exp (-M)
  let Λ := Real.exp M
  let q := η^3/(32*Λ^3)
  let β := q^2/(18*Real.pi^2)
  have hb : 0 < β := by dsimp [β,q,η,Λ]; positivity
  obtain ⟨r,A,hr,hA,hLoc⟩ := wordLocal_planar M hM
  obtain ⟨V,hV,hCov⟩ := wordQuadratic_box_bounds M hM
  let ρ := min r Real.pi
  have hρ : 0 < ρ := lt_min hr Real.pi_pos
  let A₀ := max (1+2*A) (max (Real.sqrt β) (β/ρ))
  have hA₀ : 0 < A₀ := by
    have h := le_max_left (1+2*A) (max (Real.sqrt β) (β/ρ))
    dsimp [A₀]; linarith
  let V₀ := 4*(1+V)
  have hV₀ : 0 < V₀ := by dsimp [V₀]; positivity
  let L₀ := (16*Real.pi*A₀*V₀^2)/(β^3*Real.sqrt β)
  have hL₀ : 0 ≤ L₀ := by dsimp [L₀]; positivity
  refine ⟨max 3 (L₀^2),?_⟩
  intro H c d sx sy hL hsx hsy hX hY hE hE₂
  let L : ℝ := H.length
  let E := (d.1:ℝ)^2+(d.2:ℝ)^2
  have h3 : (3:ℝ) ≤ L := (le_max_left _ _).trans hL
  have h3n : 3 ≤ H.length := by dsimp [L] at h3; exact_mod_cast h3
  have hL1 : 1 ≤ L := by linarith
  have hLp : 0 < L := by linarith
  have hrad : β/A₀ ≤ ρ := by
    have hAA : β/ρ ≤ A₀ := (le_max_right _ _).trans (le_max_right _ _)
    exact (div_le_iff₀ hA₀).2 (by
      have := (div_le_iff₀ hρ).mp hAA
      linarith only [show ρ * A₀ = A₀*ρ by ring,this])
  have hAs : 2*A ≤ A₀ := (by linarith : 2*A ≤ 1+2*A).trans (le_max_left _ _)
  have hVS : 2*V ≤ V₀/2 := by dsimp [V₀]; linarith
  have smallA : A*(L+1) ≤ A₀*L := by nlinarith
  have smallV : V*(L+1) ≤ V₀*L/2 := by nlinarith
  have hLength : 16*Real.pi*A₀*V₀^2 ≤ β^3*Real.sqrt β*Real.sqrt L := by
    have hbase : L₀^2 ≤ L := (le_max_right _ _).trans hL
    have hroot := Real.sqrt_le_sqrt hbase
    rw [Real.sqrt_sq hL₀] at hroot
    exact (div_le_iff₀ (by positivity : 0 < β^3*Real.sqrt β)).mp hroot |>.trans_eq (by ring)
  have hGap := manuscript_scalar_gap β A₀ V₀ L E hb hA₀ hV₀ hL1 hE hE₂
    ((le_max_left _ _).trans (le_max_right _ _)) hLength
  have hdecay : β*L ≤ (q^2/(9*Real.pi^2))*L := by
    apply mul_le_mul_of_nonneg_right _ hLp.le
    dsimp [β]
    have hpi : 0 < Real.pi^2 := by positivity
    have hp : 0 ≤ q^2/(18*Real.pi^2) := by positivity
    nlinarith only [hp, show q^2/(9*Real.pi^2) = 2*(q^2/(18*Real.pi^2)) by (field_simp; ring)]
  have hfloor : L ≤ 6*((H.length/3:ℕ):ℝ) := by
    have hn : H.length ≤ 6*(H.length/3) := by omega
    dsimp [L]; exact_mod_cast hn
  have hLq : 2*(β*L) ≤ (2*q^2/(3*Real.pi^2))*((H.length/3:ℕ):ℝ) := by
    have h := mul_le_mul_of_nonneg_left hfloor (show 0 ≤ β by positivity)
    calc
      _ ≤ 2*(β*(6*((H.length/3:ℕ):ℝ))) := by linarith only [h]
      _ = _ := by dsimp [β]; ring
  apply word_positive_contrast_of_local H c d sx sy η Λ (Real.exp_pos _)
    (by simpa [η] using hM)
    (Real.exp_le_exp.mpr ((abs_le.mp hsx).1))
    (Real.exp_le_exp.mpr ((abs_le.mp hsy).1))
    (by simpa [Λ] using hM)
    (Real.exp_le_exp.mpr ((abs_le.mp hsx).2))
    (Real.exp_le_exp.mpr ((abs_le.mp hsy).2)) h3n (wordQuadratic H c sx sy) (wordQuadratic_continuous H c sx sy)
    (β*L) (A₀*L) (V₀*L/2) (β/A₀) (by positivity) (by positivity) (by positivity)
    (by positivity) (hrad.trans (min_le_right _ _)) hdecay ?_ ?_ ?_ ?_ hGap
  · field_simp; norm_num
  · intro z
    exact (mul_le_mul_of_nonneg_right hLq (sq_nonneg _)).trans (hCov H c sx sy hsx hsy hX hY z).1
  · intro z
    exact (hCov H c sx sy hsx hsy hX hY z).2.trans (mul_le_mul_of_nonneg_right smallV (sq_nonneg _))
  · intro z hz hrz
    obtain ⟨R,hR,hF⟩ := hLoc H c sx sy hsx hsy hX hY z (hrz.trans (hrad.trans (min_le_left _ _)))
    exact ⟨R,hR.trans (mul_le_mul_of_nonneg_right smallA (by positivity)),hF⟩

#print axioms word_stationary_eventual_positive_contrast
end AIMath.Markov.I1
