import CutoffRatio
import Mathlib.RingTheory.PowerSeries.WellKnown

namespace AIMath.Markov

def PositiveLC (x : ℕ → ℝ) : Prop :=
  (∀ n, 0 < x n) ∧ ∀ n, x (n + 1) ^ 2 ≥ x n * x (n + 2)

noncomputable def kernelRatio (M : ℝ) (n : ℕ) : ℝ := n / ((n : ℝ) + M)

noncomputable def multiplyNormalized (M c : ℝ) (x : ℕ → ℝ) : ℕ → ℝ
  | 0 => x 0
  | n + 1 => x (n + 1) + c * kernelRatio M (n + 1) * x n

theorem kernelRatio_nonneg (M : ℝ) (hM : 0 < M) (n : ℕ) :
    0 ≤ kernelRatio M n := by
  unfold kernelRatio
  positivity

theorem kernelRatio_step (M : ℝ) (hM : 0 < M) (n : ℕ) :
    kernelRatio M (n + 1) - kernelRatio M n =
      M / (((n : ℝ) + M) * ((n : ℝ) + 1 + M)) := by
  unfold kernelRatio
  push_cast
  field_simp
  ring

theorem kernelRatio_concave (M : ℝ) (hM : 0 < M) (n : ℕ) :
    kernelRatio M n + kernelRatio M (n + 2) ≤ 2 * kernelRatio M (n + 1) := by
  have h1 := kernelRatio_step M hM n
  have h2 := kernelRatio_step M hM (n + 1)
  push_cast at h2
  have hden : ((n : ℝ) + M) * ((n : ℝ) + 1 + M) ≤
      ((n : ℝ) + 1 + M) * ((n : ℝ) + 1 + 1 + M) := by
    have hpos : 0 < (n : ℝ) + 1 + M := by positivity
    nlinarith
  have h := div_le_div_of_nonneg_left hM.le (by positivity :
    0 < ((n : ℝ) + M) * ((n : ℝ) + 1 + M)) hden
  linarith

theorem kernelRatio_LC (M : ℝ) (hM : 0 < M) (n : ℕ) :
    kernelRatio M n * kernelRatio M (n + 2) ≤ kernelRatio M (n + 1) ^ 2 := by
  have h := kernelRatio_concave M hM n
  have h₀ := kernelRatio_nonneg M hM n
  have h₂ := kernelRatio_nonneg M hM (n + 2)
  have h₁ := kernelRatio_nonneg M hM (n + 1)
  have hsq := mul_le_mul h h (add_nonneg h₀ h₂) (by positivity : 0 ≤ 2 * kernelRatio M (n + 1))
  nlinarith [sq_nonneg (kernelRatio M n - kernelRatio M (n + 2))]

theorem PositiveLC.cross {x : ℕ → ℝ} (hx : PositiveLC x) (n : ℕ) :
    x n * x (n + 3) ≤ x (n + 1) * x (n + 2) := by
  have h := mul_le_mul (hx.2 n) (hx.2 (n + 1))
      (mul_nonneg (hx.1 (n + 1)).le (hx.1 (n + 3)).le) (sq_nonneg (x (n + 1)))
  have hp := mul_pos (hx.1 (n + 1)) (hx.1 (n + 2))
  apply le_of_mul_le_mul_left _ hp
  nlinarith only [h]

theorem multiplyNormalized_preserves (M c : ℝ) (hM : 0 < M) (hc : 0 ≤ c)
    {x : ℕ → ℝ} (hx : PositiveLC x) :
    PositiveLC (multiplyNormalized M c x) := by
  constructor
  · intro n
    cases n with
    | zero => exact hx.1 0
    | succ n =>
        exact add_pos_of_pos_of_nonneg (hx.1 (n + 1))
          (mul_nonneg (mul_nonneg hc (kernelRatio_nonneg M hM (n + 1))) (hx.1 n).le)
  · intro n
    cases n with
    | zero =>
        have hb := kernelRatio_concave M hM 0
        have hz : kernelRatio M 0 = 0 := by simp [kernelRatio]
        rw [hz, zero_add] at hb
        have h := cutoff_add_linear_factor_minor 0 (x 0) (x 1) (x 2)
          0 (kernelRatio M 1) (kernelRatio M 2) c (hx.1 0).le (hx.1 1).le
          le_rfl hc (hx.2 0) (by simpa using sq_nonneg (kernelRatio M 1 * x 0))
          (by simpa using hb) (by simpa using mul_nonneg (hx.1 0).le (hx.1 1).le)
        simpa [multiplyNormalized] using h
    | succ n =>
        have hd := kernelRatio_LC M hM (n + 1)
        have hp := hx.2 n
        have hs := mul_le_mul hd hp (mul_nonneg (hx.1 n).le (hx.1 (n + 2)).le)
          (sq_nonneg (kernelRatio M (n + 2)))
        have hshift :
            (kernelRatio M (n + 2) * x (n + 1)) ^ 2 ≥
              (kernelRatio M (n + 1) * x n) * (kernelRatio M (n + 3) * x (n + 2)) := by
          nlinarith only [hs]
        exact cutoff_add_linear_factor_minor (x n) (x (n + 1)) (x (n + 2)) (x (n + 3))
          (kernelRatio M (n + 1)) (kernelRatio M (n + 2)) (kernelRatio M (n + 3)) c
          (hx.1 (n + 1)).le (hx.1 (n + 2)).le (kernelRatio_nonneg M hM (n + 1)) hc
          (hx.2 (n + 1)) hshift (kernelRatio_concave M hM (n + 1)) (hx.cross n)

noncomputable def normalizedProduct (M g₀ : ℝ) : List ℝ → ℕ → ℝ
  | [] => fun _ => g₀
  | c :: cs => multiplyNormalized M c (normalizedProduct M g₀ cs)

theorem normalizedProduct_positiveLC (M g₀ : ℝ) (hM : 0 < M) (hg : 0 < g₀)
    (factors : List ℝ) (nonnegative : ∀ c ∈ factors, 0 ≤ c) :
    PositiveLC (normalizedProduct M g₀ factors) := by
  induction factors with
  | nil => exact ⟨fun _ => hg, fun _ => by simp [normalizedProduct, pow_two]⟩
  | cons c cs ih =>
      apply multiplyNormalized_preserves M c hM (nonnegative c (by simp))
      exact ih (fun a ha => nonnegative a (List.mem_cons_of_mem c ha))

theorem negativeBinomial_pos (M n : ℕ) : 0 < negativeBinomial M n := by
  unfold negativeBinomial
  exact_mod_cast Nat.choose_pos (show M ≤ n + M by omega)

theorem negativeBinomial_ratio (M n : ℕ) :
    negativeBinomial M n / negativeBinomial M (n+1) = kernelRatio M (n+1) := by
  unfold kernelRatio
  push_cast
  apply (div_eq_div_iff (negativeBinomial_pos M (n+1)).ne' (by positivity)).2
  rw [add_right_comm (n : ℝ) 1 (M : ℝ)]
  rw [mul_comm (negativeBinomial M n)]
  exact (negativeBinomial_step M n).symm

open PowerSeries

noncomputable def linearFactor (c : ℝ) : PowerSeries ℝ := 1 + C c * X

noncomputable def factoredSeries (g₀ : ℝ) : List ℝ → PowerSeries ℝ
  | [] => C g₀
  | c :: cs => linearFactor c * factoredSeries g₀ cs

noncomputable def normalizeSeries (M : ℕ) (f : PowerSeries ℝ) (n : ℕ) : ℝ :=
  coeff n f / negativeBinomial M n

theorem normalizeSeries_linear (M : ℕ) (c : ℝ) (f : PowerSeries ℝ) :
    normalizeSeries M (linearFactor c * f) =
      multiplyNormalized M c (normalizeSeries M f) := by
  funext n
  cases n with
  | zero =>
      simp [normalizeSeries, linearFactor, add_mul, mul_assoc, multiplyNormalized]
  | succ n =>
      simp only [normalizeSeries, linearFactor, add_mul, one_mul, mul_assoc,
        map_add, coeff_C_mul, coeff_succ_X_mul, multiplyNormalized]
      rw [← negativeBinomial_ratio]
      have h := (negativeBinomial_pos M n).ne'
      field_simp

theorem normalize_factoredSeries (M : ℕ) (g₀ : ℝ) (cs : List ℝ) :
    normalizeSeries M (factoredSeries g₀ cs * (invOneSubPow ℝ (M+1)).val) =
      normalizedProduct M g₀ cs := by
  induction cs with
  | nil =>
      funext n
      simp only [factoredSeries, normalizedProduct, normalizeSeries, coeff_C_mul,
        invOneSubPow_val_succ_eq_mk_add_choose, coeff_mk]
      have h := (negativeBinomial_pos M n).ne'
      change g₀ * ((M + n).choose M : ℝ) / negativeBinomial M n = g₀
      rw [Nat.add_comm M n]
      exact mul_div_cancel_right₀ g₀ h
  | cons c cs ih =>
      simp only [factoredSeries, mul_assoc, normalizeSeries_linear, ih, normalizedProduct]

/-- Normalized log concavity of coefficients of a factored numerator divided by
    `(1-X)^(M+1)`, in the formal power series ring. -/
theorem factored_negative_binomial_positiveLC (M : ℕ) (hM : 0 < M)
    (g₀ : ℝ) (hg : 0 < g₀) (cs : List ℝ) (hc : ∀ c ∈ cs, 0 ≤ c) :
    PositiveLC (normalizeSeries M (factoredSeries g₀ cs * (invOneSubPow ℝ (M+1)).val)) := by
  rw [normalize_factoredSeries]
  exact normalizedProduct_positiveLC M g₀ (by exact_mod_cast hM) hg cs hc

theorem negativeBinomial_strictLC (M n : ℕ) (hM : 0 < M) :
    negativeBinomial M n * negativeBinomial M (n+2) < negativeBinomial M (n+1)^2 := by
  have h : kernelRatio M (n+1) < kernelRatio M (n+2) := by
    have hM' : 0 < (M : ℝ) := by exact_mod_cast hM
    unfold kernelRatio
    push_cast
    apply (div_lt_div_iff₀ (by positivity) (by positivity)).2
    nlinarith only [hM']
  rw [← negativeBinomial_ratio M n, ← negativeBinomial_ratio M (n+1)] at h
  simpa [pow_two] using (div_lt_div_iff₀ (negativeBinomial_pos M (n+1))
    (negativeBinomial_pos M (n+2))).1 h

/- The original kernel curvature supplies an explicit allowance for a change
   to the upper neighbouring coefficient. -/
theorem negativeBinomial_margin_factor (M n : ℕ) (hM : 0 < M) :
    negativeBinomial M (n+1)^2 / (negativeBinomial M n * negativeBinomial M (n+2)) =
      1 + (M : ℝ) / (((n : ℝ)+1)*((n : ℝ)+1+M+1)) := by
  have h₀ := (negativeBinomial_pos M n).ne'
  have h₁ := (negativeBinomial_pos M (n+1)).ne'
  have h₂ := (negativeBinomial_pos M (n+2)).ne'
  calc
    _ = kernelRatio M (n+2) / kernelRatio M (n+1) := by
      rw [← negativeBinomial_ratio M n, ← negativeBinomial_ratio M (n+1)]
      field_simp [h₀,h₁,h₂]
    _ = _ := by
      unfold kernelRatio
      push_cast
      have hM' : 0 < (M : ℝ) := by exact_mod_cast hM
      field_simp
      <;> ring

theorem normalized_series_cutoff_margin (M : ℕ) (hM : 0 < M) (f : PowerSeries ℝ)
    (hx : PositiveLC (normalizeSeries M f)) (n : ℕ) :
    (1 + (M : ℝ) / (((n : ℝ)+1)*((n : ℝ)+1+M+1))) * coeff (n+2) f ≤
      (coeff (n+1) f)^2 / coeff n f := by
  let x := normalizeSeries M f
  have hx0 : 0 < x n := hx.1 n
  have h₀ := (negativeBinomial_pos M n).ne'
  have h₂ := (negativeBinomial_pos M (n+2)).ne'
  have he (k : ℕ) : coeff k f = x k * negativeBinomial M k := by
    exact (div_mul_cancel₀ _ (negativeBinomial_pos M k).ne').symm
  let C := negativeBinomial M (n+1)^2 / (x n * negativeBinomial M n)
  have hC : 0 ≤ C := by
    exact div_nonneg (sq_nonneg _) (mul_nonneg hx0.le (negativeBinomial_pos M n).le)
  rw [← negativeBinomial_margin_factor M n hM, he n, he (n+1), he (n+2)]
  calc
    _ = C * (x n * x (n+2)) := by
      unfold C
      field_simp [h₀, h₂, hx0.ne']
    _ ≤ C * x (n+1)^2 := mul_le_mul_of_nonneg_left (hx.2 n) hC
    _ = _ := by
      unfold C
      field_simp

theorem factored_negative_binomial_strictLC (M : ℕ) (hM : 0 < M)
    (g₀ : ℝ) (hg : 0 < g₀) (cs : List ℝ) (hc : ∀ c ∈ cs, 0 ≤ c) (n : ℕ) :
    let f := factoredSeries g₀ cs * (invOneSubPow ℝ (M+1)).val
    coeff n f * coeff (n+2) f < (coeff (n+1) f)^2 := by
  let f := factoredSeries g₀ cs * (invOneSubPow ℝ (M+1)).val
  let x := normalizeSeries M f
  have hx : PositiveLC x := factored_negative_binomial_positiveLC M hM g₀ hg cs hc
  have h0 (k : ℕ) : coeff k f = x k * negativeBinomial M k := by
    exact (div_mul_cancel₀ _ (negativeBinomial_pos M k).ne').symm
  change coeff n f * coeff (n+2) f < (coeff (n+1) f)^2
  rw [h0 n, h0 (n+1), h0 (n+2)]
  have h₁ := mul_lt_mul_of_pos_right (negativeBinomial_strictLC M n hM)
    (mul_pos (hx.1 n) (hx.1 (n+2)))
  have h₂ := mul_le_mul_of_nonneg_left (hx.2 n) (sq_nonneg (negativeBinomial M (n+1)))
  nlinarith only [h₁, h₂]

#print axioms normalizedProduct_positiveLC
#print axioms normalize_factoredSeries
#print axioms factored_negative_binomial_positiveLC
#print axioms factored_negative_binomial_strictLC
#print axioms normalized_series_cutoff_margin

end AIMath.Markov
