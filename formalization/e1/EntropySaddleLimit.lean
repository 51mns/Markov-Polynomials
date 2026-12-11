import EntropyArgmin
import EntropyChristoffelSaddle

namespace AIMath.Markov
open Filter Set I1
open scoped Topology RealInnerProductSpace

def saddlePairing (p z : ℝ × ℝ) : ℝ := p.1*z.1+p.2*z.2

noncomputable def limitingSaddleObjective (α : ℝ) (z p : ℝ × ℝ) : ℝ :=
  realMarkovPressure α p-saddlePairing p z

theorem normalizedFinitePressure_continuous (a b : ℕ → ℕ) (n : ℕ) :
    Continuous (normalizedFinitePressure a b n) := by
  let H := (christoffelInternal (a n) (b n)).map Bool.not
  have hZ : Continuous (fun p : ℝ × ℝ => wordZ H p.1 p.2) := by
    unfold wordZ entropyPartition
    exact continuous_finset_sum _ (fun i _ => continuous_const.mul
      (((continuous_fst.mul continuous_const).add (continuous_snd.mul continuous_const)).rexp))
  exact (hZ.log (fun p => (entropyWordPartition_pos _ _ _).ne')).div_const _

private theorem saddleObjectives_uniformly
    {F : ℕ → (ℝ × ℝ) → ℝ} {f : (ℝ × ℝ) → ℝ}
    {w : ℕ → ℝ × ℝ} {z : ℝ × ℝ} (hw : Tendsto w atTop (𝓝 z))
    (M : ℝ) (hM : 0 ≤ M)
    (hU : TendstoUniformlyOn F f atTop (pressureBox M)) :
    TendstoUniformlyOn (fun n p => F n p-saddlePairing p (w n))
      (fun p => f p-saddlePairing p z) atTop (pressureBox M) := by
  rw [Metric.tendstoUniformlyOn_iff] at hU ⊢
  intro ε hε
  let r := ε/(4*(M+1))
  have hr : 0 < r := by positivity
  have hW : ∀ᶠ n in atTop, dist (w n) z < r := (Metric.tendsto_nhds.mp hw) _ hr
  filter_upwards [hU (ε/2) (by positivity),hW] with n hn hwn p hp
  rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq] at hwn
  have hfp := hn p hp
  rw [Real.dist_eq] at hfp ⊢
  have he : f p - saddlePairing p z - (F n p - saddlePairing p (w n)) =
      (f p-F n p)+(p.1*((w n).1-z.1)+p.2*((w n).2-z.2)) := by unfold saddlePairing; ring
  rw [he]
  apply (abs_add_le _ _).trans_lt
  have hB : |p.1*((w n).1-z.1)+p.2*((w n).2-z.2)| ≤ 2*M*r := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul]
    have h1 := mul_le_mul hp.1 hwn.1.le (abs_nonneg _) hM
    have h2 := mul_le_mul hp.2 hwn.2.le (abs_nonneg _) hM
    linarith
  have hsmall : 2*M*r ≤ ε/2 := by
    have heq : (4*(M+1))*r = ε := by dsimp [r]; field_simp
    nlinarith
  linarith

private theorem saddleObjective_midpoint_gap
    (a b : ℕ → ℕ) (turns : ℕ → List Bool)
    (ha : ∀ n, 0 < a n) (hab : ∀ n, a n < b n) (hcop : ∀ n, (a n).Coprime (b n))
    (hlab : ∀ n, fareyLabel (0,1) (1,2) (turns n) = (a n, a n+b n))
    (hbInf : Tendsto (fun n => (b n : ℝ)) atTop atTop)
    {α : ℝ} (hα : 0 ≤ α) (hslope : Tendsto (fun n => (a n : ℝ)/(b n : ℝ)) atTop (𝓝 α))
    (z : ℝ × ℝ) (M : ℝ) (hM : 0 ≤ M) :
    saddleJensenGap (limitingSaddleObjective α z) M (boxCurvature M/32) := by
  intro x hx y hy
  have h := realMarkovPressure_strong_jensen a b turns ha hab hcop hlab hbInf hα hslope M hM
    x y hx hy (1/2) (1/2) (by norm_num) (by norm_num) (by norm_num)
  dsimp only at h
  have hL : saddlePairing ((1/2:ℝ) • x+(1/2:ℝ) • y) z =
      (saddlePairing x z+saddlePairing y z)/2 := by
    unfold saddlePairing
    simp only [Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
    ring
  unfold limitingSaddleObjective
  rw [hL]
  linarith [h]

/-- Any bounded sequence of global finite saddle minimizers converges to the
unique global canonical limiting objective minimizer. The limit depends only
on the limiting slope and scaled target (not on the approximating sequence). -/
theorem markovSaddles_converge_of_bounded_minimizers
    (a b : ℕ → ℕ) (turns : ℕ → List Bool)
    (ha : ∀ n, 0 < a n) (hab : ∀ n, a n < b n) (hcop : ∀ n, (a n).Coprime (b n))
    (hlab : ∀ n, fareyLabel (0,1) (1,2) (turns n) = (a n, a n+b n))
    (hbInf : Tendsto (fun n => (b n : ℝ)) atTop atTop)
    {α : ℝ} (hα : 0 ≤ α) (hslope : Tendsto (fun n => (a n : ℝ)/(b n : ℝ)) atTop (𝓝 α))
    (w p : ℕ → ℝ × ℝ) (z : ℝ × ℝ) (hw : Tendsto w atTop (𝓝 z))
    (M : ℝ) (hM : 0 ≤ M)
    (hp : ∀ᶠ n in atTop, p n ∈ pressureBox M ∧ ∀ x : ℝ × ℝ,
      normalizedFinitePressure a b n (p n)-saddlePairing (p n) (w n) ≤
      normalizedFinitePressure a b n x-saddlePairing x (w n)) :
    ∃ x : ℝ × ℝ, (∀ y, limitingSaddleObjective α z x ≤ limitingSaddleObjective α z y) ∧
      Tendsto p atTop (𝓝 x) ∧
      (∀ y, (∀ q, limitingSaddleObjective α z y ≤ limitingSaddleObjective α z q) → y = x) := by
  let F := fun n p => normalizedFinitePressure a b n p-saddlePairing p (w n)
  let f := limitingSaddleObjective α z
  have hU (R : ℝ) (hR : 0 ≤ R) : TendstoUniformlyOn F f atTop (pressureBox R) :=
    saddleObjectives_uniformly hw R hR
      (normalizedFinitePressure_uniformly a b turns ha hab hcop hlab hbInf hα hslope R hR)
  have hC (n : ℕ) : Continuous (F n) := by
    apply (normalizedFinitePressure_continuous a b n).sub
    exact (continuous_fst.mul continuous_const).add (continuous_snd.mul continuous_const)
  have hGap (R : ℝ) (hR : 0 ≤ R) : saddleJensenGap f R (boxCurvature R/32) :=
    saddleObjective_midpoint_gap a b turns ha hab hcop hlab hbInf hα hslope z R hR
  have hK (R : ℝ) : 0 < boxCurvature R/32 := div_pos (boxCurvature_pos R) (by norm_num)
  obtain ⟨x,hx,_,hT⟩ := boundedMinimizers_tendsto_of_gap F f p M _ hM (hK M)
    ((hU M hM).continuousOn (Eventually.of_forall fun n => (hC n).continuousOn))
    (hU M hM) (hGap M hM) (hp.mono fun _ hn => ⟨hn.1,fun y _ => hn.2 y⟩)
  have hxGlob (y : ℝ × ℝ) : f x ≤ f y := by
    let R := max M (max |y.1| |y.2|)
    have hR : 0 ≤ R := hM.trans (le_max_left _ _)
    have hy : y ∈ pressureBox R :=
      ⟨(le_max_left _ _).trans (le_max_right _ _),(le_max_right _ _).trans (le_max_right _ _)⟩
    have htP : Tendsto (fun n => F n (p n)) atTop (𝓝 (f x)) :=
      (hU M hM).tendsto_comp
        ((hU M hM).continuousOn (Eventually.of_forall fun n => (hC n).continuousOn) x hx)
        (by simpa only [inf_idem] using hT.inf (tendsto_principal.mpr (hp.mono fun _ h => h.1)))
    exact le_of_tendsto_of_tendsto htP ((hU R hR).tendsto_at hy) (hp.mono fun _ hn => hn.2 y)
  exact ⟨x,hxGlob,hT,fun y hy => uniqueGlobalMinimizer_of_box_gaps f
    (fun R hR => ⟨_,hK R,hGap R hR⟩) hy hxGlob⟩

def tiltCoordinates (t : MarkovTiltSpace) : ℝ × ℝ := (t 0,t 1)

private theorem tiltCoordinates_continuous : Continuous tiltCoordinates :=
  (PiLp.continuous_apply 2 ((fun _ : Fin 2 => ℝ)) 0).prodMk
    (PiLp.continuous_apply 2 ((fun _ : Fin 2 => ℝ)) 1)

private theorem tiltCoordinates_surj : Function.Surjective tiltCoordinates := by
  intro p
  exact ⟨saddlePoint p.1 p.2,rfl⟩

private theorem tiltCoordinates_abs_le (t : MarkovTiltSpace) (i : Fin 2) : |t i| ≤ ‖t‖ := by
  simpa [EuclideanSpace.inner_single_left] using
    (abs_real_inner_le_norm (EuclideanSpace.single i (1 : ℝ)) t)

private theorem tiltPairing (x y : MarkovTiltSpace) :
    ⟪x,y⟫ = saddlePairing (tiltCoordinates x) (tiltCoordinates y) := by
  rw [PiLp.inner_apply,Fin.sum_univ_two]
  simp [tiltCoordinates,saddlePairing,mul_comm]

private theorem chooseEventualPoint {X : Type*} [Nonempty X] (P : ℕ → X → Prop)
    (hP : ∀ᶠ n in atTop, ∃ x, P n x) : ∃ f : ℕ → X, ∀ᶠ n in atTop, P n (f n) := by
  classical
  let f (n : ℕ) := if h : ∃ x, P n x then h.choose else Classical.choice inferInstance
  refine ⟨f,hP.mono fun n hn => ?_⟩
  simpa only [f,dif_pos hn] using hn.choose_spec

/-- Bounded global minimizers exist for the actual interior sequence. The
stationarity statement is carried through from the original finite objective. -/
theorem actualChristoffel_minimizers_eventually
    (a b : ℕ → ℕ) (α : ℝ) (μ : ℕ → MarkovTiltSpace) (z : MarkovTiltSpace)
    (ha : ∀ n, 0 < a n) (hab : ∀ n, a n < b n)
    (hbInf : Tendsto (fun n => (b n : ℝ)) atTop atTop)
    (hslope : Tendsto (fun n => (a n : ℝ)/(b n : ℝ)) atTop (𝓝 α))
    (hc : Tendsto (fun n => (b n : ℝ)⁻¹ • μ n) atTop (𝓝 z))
    (h0 : 0 < z 0) (h1 : 0 < z 1) (h2 : z 0 + z 1 < 1+α)
    (h3 : -(α^2) < (1-α)*z 0 - α*z 1) :
    let H := fun n => (christoffelInternal (a n) (b n)).map Bool.not
    let w := fun n => tiltCoordinates ((b n : ℝ)⁻¹ • μ n)
    ∃ M > 0, ∃ τ : ℕ → MarkovTiltSpace, ∀ᶠ n in atTop,
      tiltCoordinates (τ n) ∈ pressureBox M ∧
      (∀ x : ℝ × ℝ, normalizedFinitePressure a b n (tiltCoordinates (τ n)) -
        saddlePairing (tiltCoordinates (τ n)) (w n) ≤
        normalizedFinitePressure a b n x - saddlePairing x (w n)) ∧
      fderiv ℝ (fun t => Real.log (wordZ (H n) (t 0) (t 1)) - ⟪t,μ n⟫) (τ n) = 0 := by
  classical
  dsimp only
  have hb : ∀ n, 0 < b n := fun n => (ha n).trans (hab n)
  have hb' : ∀ n, 1 < b n := by intro n; have h := ha n; have g := hab n; omega
  have hbEv : ∀ᶠ n in atTop, 1 < b n := Eventually.of_forall hb'
  have he : Tendsto (fun n => (b n : ℝ)⁻¹) atTop (𝓝 0) := by
    simpa [one_div] using ((tendsto_const_nhds (x := (1:ℝ))).div_atTop hbInf)
  obtain ⟨δ,hδ,hBall⟩ := actualChristoffel_support_eventually_ball a b α μ z
    ha hb (fun n => (hab n).le) hbEv hslope he hc h0 h1 h2 h3
  have hL2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hL3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  let M := (Real.log 2+Real.log 3)/δ
  have hM : 0 < M := by dsimp [M]; positivity
  refine ⟨M,hM,?_⟩
  apply chooseEventualPoint (fun n (t : MarkovTiltSpace) =>
    tiltCoordinates t ∈ pressureBox M ∧
      (∀ x : ℝ × ℝ, normalizedFinitePressure a b n (tiltCoordinates t) -
        saddlePairing (tiltCoordinates t) (tiltCoordinates ((b n : ℝ)⁻¹ • μ n)) ≤
        normalizedFinitePressure a b n x - saddlePairing x (tiltCoordinates ((b n : ℝ)⁻¹ • μ n))) ∧
      fderiv ℝ (fun v => Real.log (wordZ ((christoffelInternal (a n) (b n)).map Bool.not)
        (v 0) (v 1)) - ⟪v,μ n⟫) t = 0)
  filter_upwards [hBall] with n hball
  let H := (christoffelInternal (a n) (b n)).map Bool.not
  have hL : 0 < H.length := by
    dsimp [H, christoffelInternal]
    simp
    have := ha n
    have := hb' n
    omega
  let G := finiteSaddleObjective (admissibleMarkovPaths H) (markovPathExponents H) (μ n)
  obtain ⟨τ,hτ,hmin,hstat⟩ := finiteSaddle_exists_bounded
    (admissibleMarkovPaths H) (markovAdmissiblePaths_nonempty H) (markovPathExponents H)
    (μ n) (δ*(H.length : ℝ)) (Real.log 2+(H.length:ℝ)*Real.log 3) (by positivity)
    hball (by rw [finiteSaddleObjective,markovSaddlePartition_eq_word]; simpa using wordLogPartition_at_zero_bound H)
  have hB : 0 < (b n : ℝ) := by exact_mod_cast hb n
  have hbound : ‖τ‖ ≤ M := hτ.trans (by
    have hn : (1 : ℝ) ≤ H.length := by exact_mod_cast hL
    have hL' : 0 < (H.length : ℝ) := by positivity
    apply (div_le_iff₀ (mul_pos hδ hL')).mpr
    have heq : M*(δ*(H.length : ℝ)) = (Real.log 2+Real.log 3)*(H.length : ℝ) := by
      dsimp [M]; field_simp [hδ.ne']
    rw [heq]
    nlinarith [mul_nonneg (sub_nonneg.mpr hn) hL2.le])
  have hG : G = fun t => Real.log (wordZ H (t 0) (t 1)) - ⟪t,μ n⟫ := by
    funext t
    unfold G finiteSaddleObjective wordZ
    rw [markovSaddlePartition_eq_word]
  have hscale (t : MarkovTiltSpace) :
      G t/(b n : ℝ) = normalizedFinitePressure a b n (tiltCoordinates t) -
      saddlePairing (tiltCoordinates t) (tiltCoordinates ((b n : ℝ)⁻¹ • μ n)) := by
    rw [hG]
    dsimp only
    rw [tiltPairing]
    unfold normalizedFinitePressure tiltCoordinates saddlePairing
    change (Real.log (wordZ H (t 0) (t 1)) - (t 0 * μ n 0+t 1*μ n 1)) / (b n : ℝ) =
      Real.log (wordZ H (t 0) (t 1))/(b n : ℝ) -
      (t 0*((b n : ℝ)⁻¹*μ n 0)+t 1*((b n : ℝ)⁻¹*μ n 1))
    ring
  refine ⟨τ,⟨(tiltCoordinates_abs_le τ 0).trans hbound,
    (tiltCoordinates_abs_le τ 1).trans hbound⟩,?_,?_⟩
  · intro x
    obtain ⟨t,rfl⟩ := tiltCoordinates_surj x
    rw [← hscale,← hscale]
    exact div_le_div_of_nonneg_right (hmin t) hB.le
  · change fderiv ℝ G τ = 0 at hstat
    rwa [hG] at hstat

/-- Actual finite interior saddle minimizers tend to a unique limiting
tilt that depends only on the limiting slope and coefficient coordinates. -/
theorem actualChristoffel_saddle_limit
    (a b : ℕ → ℕ) (turns : ℕ → List Bool) (α : ℝ)
    (μ : ℕ → MarkovTiltSpace) (z : MarkovTiltSpace)
    (ha : ∀ n, 0 < a n) (hab : ∀ n, a n < b n)
    (hcop : ∀ n, (a n).Coprime (b n))
    (hlab : ∀ n, fareyLabel (0,1) (1,2) (turns n) = (a n, a n+b n))
    (hbInf : Tendsto (fun n => (b n : ℝ)) atTop atTop) (hα : 0 ≤ α)
    (hslope : Tendsto (fun n => (a n : ℝ)/(b n : ℝ)) atTop (𝓝 α))
    (hc : Tendsto (fun n => (b n : ℝ)⁻¹ • μ n) atTop (𝓝 z))
    (h0 : 0 < z 0) (h1 : 0 < z 1) (h2 : z 0 + z 1 < 1+α)
    (h3 : -(α^2) < (1-α)*z 0 - α*z 1) :
    let H := fun n => (christoffelInternal (a n) (b n)).map Bool.not
    let f := limitingSaddleObjective α (tiltCoordinates z)
    ∃ x : ℝ × ℝ, (∀ y, f x ≤ f y) ∧
      (∀ y, (∀ q, f y ≤ f q) → y = x) ∧
      ∃ τ : ℕ → MarkovTiltSpace,
        Tendsto (fun n => tiltCoordinates (τ n)) atTop (𝓝 x) ∧
        ∀ᶠ n in atTop,
          fderiv ℝ (fun t => Real.log (wordZ (H n) (t 0) (t 1)) - ⟪t,μ n⟫) (τ n) = 0 := by
  dsimp only
  obtain ⟨M,hM,τ,hτ⟩ := actualChristoffel_minimizers_eventually a b α μ z
    ha hab hbInf hslope hc h0 h1 h2 h3
  obtain ⟨x,hxmin,hxT,hxUnique⟩ := markovSaddles_converge_of_bounded_minimizers
    a b turns ha hab hcop hlab hbInf hα hslope (fun n => tiltCoordinates ((b n : ℝ)⁻¹ • μ n))
    (fun n => tiltCoordinates (τ n)) (tiltCoordinates z)
    (tiltCoordinates_continuous.continuousAt.tendsto.comp hc) M hM.le
    (hτ.mono fun _ h => ⟨h.1,h.2.1⟩)
  exact ⟨x,hxmin,hxUnique,τ,hxT,hτ.mono fun _ h => h.2.2⟩

#print axioms actualChristoffel_saddle_limit
#print axioms actualChristoffel_minimizers_eventually
#print axioms markovSaddles_converge_of_bounded_minimizers
end AIMath.Markov
