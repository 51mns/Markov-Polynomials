import EntropyJensen
import EntropyPressureCanonical

namespace AIMath.Markov
open Set Filter I1
open scoped Topology

noncomputable def normalizedFinitePressure (a b : ℕ → ℕ) (n : ℕ) (p : ℝ × ℝ) : ℝ :=
  Real.log (wordZ ((christoffelInternal (a n) (b n)).map Bool.not) p.1 p.2)/(b n : ℝ)

theorem normalizedFinitePressure_uniformly (a b : ℕ → ℕ) (turns : ℕ → List Bool)
    (ha : ∀ n, 0 < a n) (hab : ∀ n, a n < b n) (hcop : ∀ n, (a n).Coprime (b n))
    (hlab : ∀ n, fareyLabel (0,1) (1,2) (turns n) = (a n, a n+b n))
    (hbInf : Tendsto (fun n => (b n : ℝ)) atTop atTop)
    {α : ℝ} (hα : 0 ≤ α) (hslope : Tendsto (fun n => (a n : ℝ)/(b n : ℝ)) atTop (𝓝 α))
    (M : ℝ) (hM : 0 ≤ M) :
    TendstoUniformlyOn (normalizedFinitePressure a b) (realMarkovPressure α) atTop
      (pressureBox M) := by
  have hh := evwRealPressure_uniformly_canonical a b turns ha hab hcop hlab hbInf hα hslope M hM
  convert hh using 1
  funext n p
  unfold normalizedFinitePressure wordZ
  rw [entropyPartition_christoffel_eq_evw (ha n) ((ha n).trans (hab n)) (turns n) (hlab n)]

private theorem pressureBox_combination (M : ℝ) {x y : ℝ × ℝ} (hx : x ∈ pressureBox M)
    (hy : y ∈ pressureBox M) {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (huv : u+v=1) :
    u • x + v • y ∈ pressureBox M := by
  have he (a b : ℝ) (ha : |a| ≤ M) (hb : |b| ≤ M) : |u*a+v*b| ≤ M := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul,abs_of_nonneg hu,abs_of_nonneg hv]
    calc
      u*|a|+v*|b| ≤ u*M+v*M := add_le_add (mul_le_mul_of_nonneg_left ha hu)
        (mul_le_mul_of_nonneg_left hb hv)
      _ = M := by rw [← add_mul,huv,one_mul]
  exact ⟨he _ _ hx.1 hy.1, he _ _ hx.2 hy.2⟩

theorem realMarkovPressure_strong_jensen (a b : ℕ → ℕ) (turns : ℕ → List Bool)
    (ha : ∀ n, 0 < a n) (hab : ∀ n, a n < b n) (hcop : ∀ n, (a n).Coprime (b n))
    (hlab : ∀ n, fareyLabel (0,1) (1,2) (turns n) = (a n, a n+b n))
    (hbInf : Tendsto (fun n => (b n : ℝ)) atTop atTop)
    {α : ℝ} (hα : 0 ≤ α) (hslope : Tendsto (fun n => (a n : ℝ)/(b n : ℝ)) atTop (𝓝 α))
    (M : ℝ) (hM : 0 ≤ M) (x y : ℝ × ℝ) (hx : x ∈ pressureBox M) (hy : y ∈ pressureBox M)
    (u v : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v) (huv : u+v=1) :
    let f := realMarkovPressure α
    f (u • x+v • y) ≤ u*f x+v*f y-
      (boxCurvature M/8)*u*v*((y.1-x.1)^2+(y.2-x.2)^2) := by
  intro f
  let z := u • x+v • y
  let K := (boxCurvature M/8)*u*v*((y.1-x.1)^2+(y.2-x.2)^2)
  let F := normalizedFinitePressure a b
  have hU := normalizedFinitePressure_uniformly a b turns ha hab hcop hlab hbInf hα hslope M hM
  have hz := pressureBox_combination M hx hy hu hv huv
  have ht := (((hU.tendsto_at hx).const_mul u).add ((hU.tendsto_at hy).const_mul v)).sub_const K
  change f z ≤ u*f x+v*f y-K
  apply le_of_tendsto_of_tendsto (hU.tendsto_at hz) ht
  filter_upwards [hbInf.eventually_ge_atTop (20:ℝ)] with n hn
  let W := (christoffelInternal (a n) (b n)).map Bool.not
  let B : ℝ := b n
  have hB : 0 < B := by dsimp [B]; linarith
  have hl : W.length = a n+b n-2 := by simp [W,christoffelInternal]
  have hbn : 20 ≤ b n := by exact_mod_cast hn
  have hAnn := ha n
  have hN : b n ≤ 4*(W.length/3) := by rw [hl]; omega
  have hL : B ≤ 4*((W.length/3:ℕ):ℝ) := by dsimp [B]; exact_mod_cast hN
  have hJ := finitePressureBox_jensen W M hM x y hx hy u v hu hv huv
  dsimp only at hJ
  change F n z ≤ u*F n x+v*F n y-K
  change Real.log (wordZ W z.1 z.2)/B ≤
    u*(Real.log (wordZ W x.1 x.2)/B)+v*(Real.log (wordZ W y.1 y.2)/B)-K
  apply (div_le_iff₀ hB).mpr
  have hD : 0 ≤ (boxCurvature M/8)*u*v*((y.1-x.1)^2+(y.2-x.2)^2) := by
    have := boxCurvature_pos M
    positivity
  have hcost : K*B ≤ (boxCurvature M*((W.length/3:ℕ):ℝ))/2*u*v*((y.1-x.1)^2+(y.2-x.2)^2) := by
    exact (mul_le_mul_of_nonneg_left hL hD).trans_eq (by ring)
  refine hJ.trans ?_
  rw [show (u*(Real.log (wordZ W x.1 x.2)/B)+v*(Real.log (wordZ W y.1 y.2)/B)-K)*B =
    u*Real.log (wordZ W x.1 x.2)+v*Real.log (wordZ W y.1 y.2)-K*B by
    field_simp [hB.ne']]
  exact sub_le_sub_left hcost _

#print axioms normalizedFinitePressure_uniformly
#print axioms realMarkovPressure_strong_jensen
end AIMath.Markov
