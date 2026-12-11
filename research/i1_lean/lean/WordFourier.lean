import EntropyTransfer
import WeightedFourier
import WeightedBridge

namespace AIMath.Markov.I1

open scoped BigOperators

abbrev FullPath (H : List Bool) := Bool × SuffixChoice H

def centeredSite (H : List Bool) (c : Point) (p : FullPath H) : Point :=
  (fullPathI H p - c.1, fullPathK H p - c.2)

def wordSites (H : List Bool) (c : Point) : Finset Point :=
  Finset.univ.image (centeredSite H c)

noncomputable def siteCoeff (H : List Bool) (c : Point) : ℝ :=
  entropySiteCoefficient Finset.univ (fullPathWeight H) (fullPathI H) (fullPathK H) c.1 c.2

noncomputable def wordZ (H : List Bool) (sx sy : ℝ) : ℝ :=
  entropyPartition Finset.univ (fullPathWeight H) (fullPathI H) (fullPathK H) sx sy

noncomputable def siteProbability (H : List Bool) (c : Point) (sx sy : ℝ) (d : Point) : ℝ :=
  (siteCoeff H (c+d) *
    Real.exp (sx * ((c+d).1 : ℝ) + sy * ((c+d).2 : ℝ))) / wordZ H sx sy

theorem siteCoeff_nonneg (H : List Bool) (c : Point) : 0 ≤ siteCoeff H c := by
  unfold siteCoeff entropySiteCoefficient
  apply Finset.sum_nonneg
  intro j _
  unfold fullPathWeight
  split <;> norm_num

theorem siteCoeff_zero_off_support (H : List Bool) (c d : Point)
    (h : d ∉ wordSites H c) : siteCoeff H (c+d) = 0 := by
  have he : (Finset.univ.filter (fun j : FullPath H =>
      fullPathI H j = (c+d).1 ∧ fullPathK H j = (c+d).2)) = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro j hj
    obtain ⟨hi,hk⟩ := (Finset.mem_filter.mp hj).2
    apply h
    apply Finset.mem_image.mpr
    refine ⟨j, Finset.mem_univ _, Prod.ext ?_ ?_⟩
    · simp only [centeredSite, Prod.fst_add] at *
      omega
    · simp only [centeredSite, Prod.snd_add] at *
      omega
  unfold siteCoeff entropySiteCoefficient
  rw [he, Finset.sum_empty]

theorem wordMass_eq_probability (H : List Bool) (c : Point) (sx sy : ℝ) (d : Point) :
    mass (wordSites H c) (siteProbability H c sx sy) d = siteProbability H c sx sy d := by
  unfold mass
  split
  · rfl
  · simp [siteProbability, siteCoeff_zero_off_support H c d (by assumption)]

noncomputable def wordPathTerm (H : List Bool) (c : Point)
    (sx sy s t : ℝ) (p : FullPath H) : ℂ :=
  (((fullPathWeight H p * Real.exp (sx * (fullPathI H p : ℝ) +
    sy * (fullPathK H p : ℝ))) / wordZ H sx sy : ℝ) : ℂ) * phase (centeredSite H c p) s t

/-- The Fourier transform of the centered occupied sites equals the
normalized characteristic function of the actual tilted transfer paths. -/
theorem word_phi_eq_path_sum (H : List Bool) (c : Point) (sx sy s t : ℝ) :
    phi (wordSites H c) (siteProbability H c sx sy) s t =
      ∑ p : FullPath H, wordPathTerm H c sx sy s t p := by
  classical
  have hm : ∀ p ∈ (Finset.univ : Finset (FullPath H)), centeredSite H c p ∈ wordSites H c :=
    fun p hp => Finset.mem_image_of_mem _ hp
  rw [← Finset.sum_fiberwise_of_maps_to hm]
  unfold phi
  apply Finset.sum_congr rfl
  intro d hd
  have hfilter : (Finset.univ.filter (fun j : FullPath H => centeredSite H c j = d)) =
      Finset.univ.filter (fun j : FullPath H =>
        fullPathI H j = (c+d).1 ∧ fullPathK H j = (c+d).2) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, centeredSite, Prod.fst_add,
      Prod.snd_add]
    constructor
    · intro he
      have hi := congrArg Prod.fst he
      have hk := congrArg Prod.snd he
      change fullPathI H j - c.1 = d.1 at hi
      change fullPathK H j - c.2 = d.2 at hk
      exact ⟨by omega, by omega⟩
    · rintro ⟨hi,hk⟩
      exact Prod.ext (by dsimp; omega) (by dsimp; omega)
  unfold siteProbability siteCoeff entropySiteCoefficient
  push_cast
  rw [Finset.sum_mul, Finset.sum_div, Finset.sum_mul, ← hfilter]
  apply Finset.sum_congr rfl
  intro p hp
  have hsite := (Finset.mem_filter.mp hp).2
  have hi := congrArg Prod.fst hsite
  have hk := congrArg Prod.snd hsite
  change fullPathI H p - c.1 = d.1 at hi
  change fullPathK H p - c.2 = d.2 at hk
  have hI : fullPathI H p = (c+d).1 := by simp only [Prod.fst_add]; omega
  have hK : fullPathK H p = (c+d).2 := by simp only [Prod.snd_add]; omega
  unfold wordPathTerm
  rw [hsite, hI, hK]
  push_cast
  rw [mul_div_assoc]

/-- Unit total mass for the finite tilted transfer-word distribution. -/
theorem word_phi_zero (H : List Bool) (c : Point) (sx sy : ℝ) :
    phi (wordSites H c) (siteProbability H c sx sy) 0 0 = 1 := by
  rw [word_phi_eq_path_sum]
  simp only [wordPathTerm, phase, mode, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one]
  rw [← Complex.ofReal_sum, ← Finset.sum_div]
  change ((wordZ H sx sy / wordZ H sx sy : ℝ) : ℂ) = 1
  have hZ : wordZ H sx sy ≠ 0 := (entropyWordPartition_pos H sx sy).ne'
  rw [div_self hZ, Complex.ofReal_one]

/-- Exact Fourier contrast of three neighboring sites of the actual
finite marked transfer-word coefficient table at one common tilt. -/
theorem word_normalized_contrast (H : List Bool) (c d : Point) (sx sy : ℝ) :
    (boxIntegral (fun s t =>
      (2 * (1 - (Real.cos ((d.1 : ℝ) * s + (d.2 : ℝ) * t) : ℂ))) *
      phi (wordSites H c) (siteProbability H c sx sy) s t)).re / (2 * Real.pi)^2 =
    2 * siteProbability H c sx sy 0 -
      siteProbability H c sx sy d - siteProbability H c sx sy (-d) := by
  rw [normalized_weighted_inversion]
  simp only [wordMass_eq_probability]

/-- A positive weighted Fourier integral gives the strict untilted minor
for the actual word coefficients. The saddle estimates must prove positivity. -/
theorem word_minor_of_positive_contrast (H : List Bool) (c d : Point) (sx sy : ℝ)
    (hp : 0 < (boxIntegral (fun s t =>
      (2 * (1 - (Real.cos ((d.1 : ℝ) * s + (d.2 : ℝ) * t) : ℂ))) *
      phi (wordSites H c) (siteProbability H c sx sy) s t)).re / (2 * Real.pi)^2) :
    siteCoeff H (c+(-d)) * siteCoeff H (c+d) < (siteCoeff H c)^2 := by
  rw [word_normalized_contrast] at hp
  let a := sx * (c.1 : ℝ) + sy * (c.2 : ℝ)
  let b := sx * (d.1 : ℝ) + sy * (d.2 : ℝ)
  let Z := wordZ H sx sy / Real.exp a
  have hword : 0 < wordZ H sx sy := entropyWordPartition_pos H sx sy
  have hZ : 0 < Z := div_pos hword (Real.exp_pos _)
  have hh₀ : siteProbability H c sx sy 0 = siteCoeff H c / Z := by
    simp [siteProbability, Z, a, div_div_eq_mul_div]
  have hhPos : siteProbability H c sx sy d =
      siteCoeff H (c+d) * Real.exp b / Z := by
    unfold siteProbability Z
    have ha : sx * (((c+d).1 : ℤ) : ℝ) + sy * (((c+d).2 : ℤ) : ℝ) = a+b := by
      simp only [Prod.fst_add, Prod.snd_add, Int.cast_add, a, b]
      ring
    rw [ha, Real.exp_add, div_div_eq_mul_div]
    ring
  have hhNeg : siteProbability H c sx sy (-d) =
      siteCoeff H (c+(-d)) * Real.exp (-b) / Z := by
    unfold siteProbability Z
    have ha : sx * (((c+(-d)).1 : ℤ) : ℝ) + sy * (((c+(-d)).2 : ℤ) : ℝ) = a + (-b) := by
      simp only [Prod.fst_add, Prod.snd_add, Prod.fst_neg, Prod.snd_neg, Int.cast_add,
        Int.cast_neg, a, b]
      ring
    rw [ha, Real.exp_add, div_div_eq_mul_div]
    ring
  rw [hh₀, hhPos, hhNeg] at hp
  exact tilted_minor_of_center_gap (siteCoeff H (c+(-d))) (siteCoeff H c)
    (siteCoeff H (c+d)) b Z (siteCoeff_nonneg _ _) (siteCoeff_nonneg _ _) hZ (by linarith)

#print axioms word_phi_zero
#print axioms word_phi_eq_path_sum
#print axioms siteCoeff_nonneg
#print axioms siteCoeff_zero_off_support
#print axioms wordMass_eq_probability
#print axioms word_normalized_contrast
#print axioms word_minor_of_positive_contrast
end AIMath.Markov.I1
