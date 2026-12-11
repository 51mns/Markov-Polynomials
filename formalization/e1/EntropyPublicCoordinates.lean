import EntropyCompactConcavity
import EntropyFullTerminal

namespace AIMath.Markov
open Set Filter ContinuousLinearMap I1 MvPolynomial
open scoped Topology ContDiff

def publicEntropyInterior (α : ℝ) : Set SaddlePlane :=
  {p | 0 < p.1 ∧ 0 < p.2 ∧ α < p.1+α*p.2 ∧ p.1+p.2 < 1+α}

noncomputable def entropyAffineLinear : SaddlePlane →L[ℝ] SaddlePlane :=
  (fst ℝ ℝ ℝ).prod (-(fst ℝ ℝ ℝ)-(snd ℝ ℝ ℝ))

noncomputable def entropyAffine (α : ℝ) (p : SaddlePlane) : SaddlePlane :=
  entropyAffineLinear p + (0,1+α)

theorem entropyAffine_formula (α : ℝ) (p : SaddlePlane) :
    entropyAffine α p = (p.1,1+α-p.1-p.2) := by
  ext; simp [entropyAffine,entropyAffineLinear]; simp [entropyAffine,entropyAffineLinear]; ring

theorem entropyAffine_maps (α : ℝ) (p : SaddlePlane) :
    entropyAffine α p ∈ entropyInterior α ↔ p ∈ publicEntropyInterior α := by
  rw [entropyAffine_formula]
  simp only [entropyInterior, publicEntropyInterior, mem_setOf_eq]
  have h₁ : (1-α)*p.1-α*(1+α-p.1-p.2) = p.1+α*p.2-α-α^2 := by ring
  rw [h₁]
  constructor <;> rintro ⟨h0,h1,h2,h3⟩ <;> exact ⟨h0,by linarith,by linarith,by linarith⟩

noncomputable def publicEntropy (α : ℝ) : SaddlePlane → ℝ :=
  canonicalEntropy α ∘ entropyAffine α

private theorem affine_negative_hessian (f : SaddlePlane → ℝ) (α : ℝ) (p : SaddlePlane)
    (h : ContDiffAt ℝ 2 f (entropyAffine α p))
    (hn : ∀ d ≠ 0, ((fderiv ℝ (fderiv ℝ f) (entropyAffine α p)) d) d < 0) :
    ∀ d ≠ 0, ((fderiv ℝ (fderiv ℝ (f ∘ entropyAffine α)) p) d) d < 0 := by
  let T := entropyAffine α
  let J := entropyAffineLinear
  have hT (u : SaddlePlane) : HasFDerivAt T J u := J.hasFDerivAt.add_const _
  let C : (SaddlePlane →L[ℝ] ℝ) →L[ℝ] SaddlePlane →L[ℝ] ℝ :=
    (ContinuousLinearMap.compL ℝ SaddlePlane SaddlePlane ℝ).flip J
  have hChain : fderiv ℝ (f ∘ T) =ᶠ[𝓝 p] fun u => C (fderiv ℝ f (T u)) := by
    filter_upwards [(h.eventually (by simp)).filter_mono (hT p).continuousAt] with u hu
    change ContDiffAt ℝ 2 f (T u) at hu
    exact ((hu.differentiableAt (by norm_num)).hasFDerivAt.comp u (hT u)).fderiv
  have hD := (h.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hDD := C.hasFDerivAt.comp p (hD.hasFDerivAt.comp p (hT p))
  have hFin := hDD.congr_of_eventuallyEq hChain
  rw [hFin.fderiv]
  intro d hd
  have hj : J d ≠ 0 := by
    intro hz
    have h₁ : d.1 = 0 := congrArg Prod.fst hz
    have h₂ : -d.1-d.2 = 0 := congrArg Prod.snd hz
    have h₂' : d.2 = 0 := by linarith
    exact hd (Prod.ext h₁ h₂')
  exact hn (J d) hj

theorem publicEntropy_regularity
    (a b : ℕ → ℕ) (turns : ℕ → List Bool) (α : ℝ)
    (ha : ∀ n, 0 < a n) (hab : ∀ n, a n < b n)
    (hcop : ∀ n, (a n).Coprime (b n))
    (hlab : ∀ n, fareyLabel (0,1) (1,2) (turns n) = (a n, a n+b n))
    (hbInf : Tendsto (fun n => (b n : ℝ)) atTop atTop) (hα : 0 ≤ α)
    (hslope : Tendsto (fun n => (a n : ℝ)/(b n : ℝ)) atTop (𝓝 α)) :
    (∀ p ∈ publicEntropyInterior α, AnalyticAt ℝ (publicEntropy α) p ∧
      ∀ d ≠ 0, ((fderiv ℝ (fderiv ℝ (publicEntropy α)) p) d) d < 0) ∧
    ∀ K ⊆ publicEntropyInterior α, IsCompact K → Convex ℝ K →
      ∃ m > 0, ∀ x ∈ K, ∀ y ∈ K, ∀ c : ℝ, 0 ≤ c → c ≤ 1 →
        (1-c)*publicEntropy α x+c*publicEntropy α y+(m/2)*c*(1-c)*‖y-x‖^2 ≤
          publicEntropy α ((1-c) • x+c • y) := by
  have hReg (p : SaddlePlane) (hp : p ∈ publicEntropyInterior α) :
      AnalyticAt ℝ (publicEntropy α) p ∧
      ∀ d ≠ 0, ((fderiv ℝ (fderiv ℝ (publicEntropy α)) p) d) d < 0 := by
    have ht := (entropyAffine_maps α p).mpr hp
    have hA := canonicalEntropy_joint_analytic a b turns α ha hab hcop hlab hbInf hα hslope _ ht
    have ⟨hCD,_,_,_,_,_,hNeg⟩ :=
      canonicalEntropy_joint_Hessian_neg a b turns α ha hab hcop hlab hbInf hα hslope _ ht
    have hT : AnalyticAt ℝ (entropyAffine α) p :=
      (entropyAffineLinear.analyticAt p).add analyticAt_const
    exact ⟨hA.comp hT,affine_negative_hessian _ α p hCD hNeg⟩
  refine ⟨hReg,?_⟩
  intro K hsub hk hv
  refine compact_strong_concavity_of_negative_Hessian (publicEntropy α) K hk hv ?_ ?_
  · exact fun x hx => (hReg x (hsub hx)).1.contDiffAt
  · exact fun x hx => (hReg x (hsub hx)).2

/-- The published (i,j) scaling. As in the public polynomial definition,
a lift whose third exponent is out of range has coefficient zero. -/
noncomputable def publicMarkovCoefficient (turns : List Bool) (a b i j : ℕ) : ℝ :=
  if i+j ≤ a+b-1 then
    (((evwNumerator (X 0 : CoeffUVW) (X 1) (X 2) turns).coeff
      (triple i j (a+b-1-i-j)) : ℤ) : ℝ)
  else 0

theorem publicEVW_entropy_limit
    (a b : ℕ → ℕ) (turns : ℕ → List Bool) (α : ℝ) (i j : ℕ → ℕ) (p : SaddlePlane)
    (ha : ∀ n, 0 < a n) (hab : ∀ n, a n < b n)
    (hcop : ∀ n, (a n).Coprime (b n))
    (hlab : ∀ n, fareyLabel (0,1) (1,2) (turns n) = (a n,a n+b n))
    (hbInf : Tendsto (fun n => (b n : ℝ)) atTop atTop) (hα : 0 ≤ α)
    (hslope : Tendsto (fun n => (a n : ℝ)/(b n : ℝ)) atTop (𝓝 α))
    (hc : Tendsto (fun n => ((i n : ℝ)/(b n : ℝ),(j n : ℝ)/(b n : ℝ))) atTop (𝓝 p))
    (hp : p ∈ publicEntropyInterior α) :
    let A n := publicMarkovCoefficient (turns n) (a n) (b n) (i n) (j n)
    (∀ᶠ n in atTop, 0 < A n) ∧
      Tendsto (fun n => Real.log (A n)/(b n:ℝ)) atTop (𝓝 (publicEntropy α p)) := by
  intro A
  have hp' := (entropyAffine_maps α p).mpr hp
  let z := saddlePoint (entropyAffine α p).1 (entropyAffine α p).2
  let w (n : ℕ) := (a n : ℝ)/(b n:ℝ)+1-(b n:ℝ)⁻¹ -
      (i n:ℝ)/(b n:ℝ)-(j n:ℝ)/(b n:ℝ)
  have hi : Tendsto (fun n => (i n:ℝ)/(b n:ℝ)) atTop (𝓝 p.1) :=
    continuous_fst.continuousAt.tendsto.comp hc
  have hj : Tendsto (fun n => (j n:ℝ)/(b n:ℝ)) atTop (𝓝 p.2) :=
    continuous_snd.continuousAt.tendsto.comp hc
  have hw : Tendsto w atTop (𝓝 (entropyAffine α p).2) := by
    rw [entropyAffine_formula]
    have hI := tendsto_inv_atTop_zero.comp hbInf
    simpa only [w, sub_zero, add_comm α 1] using (((hslope.add_const 1).sub hI).sub hi).sub hj
  have hb (n : ℕ) : 0 < (b n:ℝ) := by exact_mod_cast (ha n).trans (hab n)
  have h' : ∀ᶠ n in atTop, 0 < w n := (tendsto_order.mp hw).1 0 hp'.2.1
  have hgood : ∀ᶠ n in atTop, i n+j n ≤ a n+b n-1 := by
    filter_upwards [h'] with n hn
    have he : w n = ((a n:ℝ)+b n-1-i n-j n)/(b n:ℝ) := by
      dsimp [w]
      field_simp [(hb n).ne']
    rw [he] at hn
    have hn' := (div_pos_iff_of_pos_right (hb n)).mp hn
    have haB : 1 ≤ a n+b n := by have := ha n; omega
    rw [← Nat.cast_one (R := ℝ),← Nat.cast_add,← Nat.cast_sub haB] at hn'
    have hN : ((i n:ℝ)+j n) ≤ ((a n+b n-1:ℕ):ℝ) := by linarith
    exact_mod_cast hN
  let I n := if i n+j n ≤ a n+b n-1 then i n else 0
  let J n := if i n+j n ≤ a n+b n-1 then j n else 0
  let K n := a n+b n-1-I n-J n
  have hdeg (n : ℕ) : I n+J n+K n=a n+b n-1 := by
    dsimp [I,J,K]
    split
    · simp_all
      omega
    · simp_all
  have hZ : Tendsto (fun n => (b n:ℝ)⁻¹ • centerVec ((I n:ℤ),(K n:ℤ))) atTop (𝓝 z) := by
    have hRaw : Tendsto (fun n => saddlePoint ((i n:ℝ)/(b n:ℝ)) (w n)) atTop (𝓝 z) := by
      have hS (r : SaddlePlane) : saddlePoint r.1 r.2 = WithLp.toLp 2 ![r.1,r.2] := rfl
      have hCont : Continuous (fun r : SaddlePlane => saddlePoint r.1 r.2) := by
        simp_rw [hS]
        apply (PiLp.continuous_toLp 2 _).comp
        exact continuous_pi fun t => by fin_cases t <;> simp [continuous_fst,continuous_snd]
      have hQ : Tendsto (fun n => ((i n : ℝ)/(b n:ℝ),w n)) atTop (𝓝 (entropyAffine α p)) :=
        ((show Tendsto (fun n => (i n:ℝ)/(b n:ℝ)) atTop (𝓝 (entropyAffine α p).1) by
          simpa only [entropyAffine_formula] using hi).prodMk_nhds hw)
      exact hCont.continuousAt.tendsto.comp hQ
    refine hRaw.congr' ?_
    filter_upwards [hgood] with n hn
    ext t
    fin_cases t
    · simp [I,hn,saddlePoint,centerVec,div_eq_mul_inv,mul_comm]
    · have hCast : (K n:ℝ) = (a n:ℝ)+b n-1-i n-j n := by
        have hn1 : 1 ≤ a n+b n := by have := ha n; omega
        have hn2 : i n ≤ a n+b n-1 := by omega
        have hn3 : j n ≤ a n+b n-1-i n := by omega
        simp [K,I,J,hn,Nat.cast_sub,hn1,hn2,hn3]
      simp [saddlePoint,centerVec,w,hCast]
      field_simp [(hb n).ne']
  have ⟨hP,hLim⟩ := actualEVW_coefficient_canonical_entropy a b turns α I J K z
    ha hab hcop hlab hdeg hbInf hα hslope hZ hp'.1 hp'.2.1 hp'.2.2.1 hp'.2.2.2
  have hEq : (fun n => ((evwNumerator (X 0 : CoeffUVW) (X 1) (X 2) (turns n)).coeff
      (triple (I n) (J n) (K n)) : ℤ) : ℕ → ℝ) =ᶠ[atTop] A := by
    filter_upwards [hgood] with n hn
    simp [A,publicMarkovCoefficient,I,J,K,hn]
  refine ⟨?_,?_⟩
  · filter_upwards [hP,hEq] with n hp he
    rwa [← he]
  · exact hLim.congr' (hEq.mono fun n hn => by rw [hn])

#print axioms publicEVW_entropy_limit
#print axioms publicEntropy_regularity

noncomputable def publicFareyTurns (a b : ℕ) : List Bool := by
  classical
  exact if h : ∃ t, fareyLabel (0,1) (1,2) t = (a,a+b) then Classical.choose h else []

theorem publicFareyTurns_label (a b : ℕ) (ha : 0<a) (hab : a<b) (hcop : a.Coprime b) :
    fareyLabel (0,1) (1,2) (publicFareyTurns a b) = (a,a+b) := by
  classical
  obtain ⟨t,ht,_⟩ := farey_path_of_reduced ha hab hcop
  have h : ∃ t, fareyLabel (0,1) (1,2) t = (a,a+b) := ⟨t,ht⟩
  rw [publicFareyTurns,dif_pos h]
  exact Classical.choose_spec h

noncomputable def publicEVWCoefficient (a b : ℕ) (i j : ℤ) : ℝ :=
  if 0 ≤ i ∧ 0 ≤ j then
    publicMarkovCoefficient (publicFareyTurns a b) a b i.toNat j.toNat
  else 0

/-- In public coefficient coordinates, arbitrary integer sites with the
interior scaling have the same canonical entropy, without a Farey-path hypothesis. -/
theorem publicEVW_integer_entropy_limit
    (a b : ℕ → ℕ) (α : ℝ) (i j : ℕ → ℤ) (p : SaddlePlane)
    (ha : ∀ n, 0 < a n) (hab : ∀ n, a n < b n) (hcop : ∀ n, (a n).Coprime (b n))
    (hbInf : Tendsto (fun n => (b n : ℝ)) atTop atTop) (hα : α ∈ Icc (0:ℝ) 1)
    (hslope : Tendsto (fun n => (a n : ℝ)/(b n : ℝ)) atTop (𝓝 α))
    (hc : Tendsto (fun n => ((i n : ℝ)/(b n : ℝ),(j n : ℝ)/(b n : ℝ))) atTop (𝓝 p))
    (hp : p ∈ publicEntropyInterior α) :
    let A n := publicEVWCoefficient (a n) (b n) (i n) (j n)
    (∀ᶠ n in atTop, 0 < A n) ∧
      Tendsto (fun n => Real.log (A n)/(b n:ℝ)) atTop (𝓝 (publicEntropy α p)) := by
  intro A
  let T n := publicFareyTurns (a n) (b n)
  have hT (n : ℕ) := publicFareyTurns_label _ _ (ha n) (hab n) (hcop n)
  have hb (n : ℕ) : 0 < (b n:ℝ) := by exact_mod_cast (ha n).trans (hab n)
  have hi : Tendsto (fun n => (i n:ℝ)/(b n:ℝ)) atTop (𝓝 p.1) :=
    continuous_fst.continuousAt.tendsto.comp hc
  have hj : Tendsto (fun n => (j n:ℝ)/(b n:ℝ)) atTop (𝓝 p.2) :=
    continuous_snd.continuousAt.tendsto.comp hc
  have hnon : ∀ᶠ n in atTop, 0 ≤ i n ∧ 0 ≤ j n := by
    filter_upwards [(tendsto_order.mp hi).1 0 hp.1,(tendsto_order.mp hj).1 0 hp.2.1] with n h₁ h₂
    have h₁' := (div_pos_iff_of_pos_right (hb n)).mp h₁
    have h₂' := (div_pos_iff_of_pos_right (hb n)).mp h₂
    exact ⟨by exact_mod_cast h₁'.le,by exact_mod_cast h₂'.le⟩
  have hCN : Tendsto (fun n => (((i n).toNat:ℝ)/(b n:ℝ),((j n).toNat:ℝ)/(b n:ℝ))) atTop (𝓝 p) := by
    refine hc.congr' ?_
    filter_upwards [hnon] with n hn
    have hie : ((i n).toNat:ℝ) = (i n:ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg hn.1
    have hje : ((j n).toNat:ℝ) = (j n:ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg hn.2
    rw [hie,hje]
  obtain ⟨hP,hLim⟩ := publicEVW_entropy_limit a b T α (fun n => (i n).toNat)
    (fun n => (j n).toNat) p ha hab hcop hT hbInf hα.1 hslope hCN hp
  refine ⟨?_,?_⟩
  · filter_upwards [hnon,hP] with n hn hP'
    simpa [A,publicEVWCoefficient,hn,T] using hP'
  · refine hLim.congr' ?_
    filter_upwards [hnon] with n hn
    simp [A,publicEVWCoefficient,hn,T]

/-- Public E1 Theorem 1 in its original coefficient coordinates. The entropy
is canonical and therefore independent of all approximating sequences. -/
theorem publicEVW_entropy_theorem
    (a b : ℕ → ℕ) (α : ℝ) (i j : ℕ → ℤ) (p : SaddlePlane)
    (ha : ∀ n, 0 < a n) (hab : ∀ n, a n < b n) (hcop : ∀ n, (a n).Coprime (b n))
    (hbInf : Tendsto (fun n => (b n : ℝ)) atTop atTop) (hα : α ∈ Icc (0:ℝ) 1)
    (hslope : Tendsto (fun n => (a n : ℝ)/(b n : ℝ)) atTop (𝓝 α))
    (hc : Tendsto (fun n => ((i n : ℝ)/(b n : ℝ),(j n : ℝ)/(b n : ℝ))) atTop (𝓝 p))
    (hp : p ∈ publicEntropyInterior α) :
    let A n := publicEVWCoefficient (a n) (b n) (i n) (j n)
    (∀ᶠ n in atTop, 0 < A n) ∧
    Tendsto (fun n => Real.log (A n)/(b n:ℝ)) atTop (𝓝 (publicEntropy α p)) ∧
    (∀ x ∈ publicEntropyInterior α, AnalyticAt ℝ (publicEntropy α) x ∧
      ∀ d ≠ 0, ((fderiv ℝ (fderiv ℝ (publicEntropy α)) x) d) d < 0) ∧
    ∀ K ⊆ publicEntropyInterior α, IsCompact K → Convex ℝ K →
      ∃ m > 0, ∀ x ∈ K, ∀ y ∈ K, ∀ c : ℝ, 0 ≤ c → c ≤ 1 →
        (1-c)*publicEntropy α x+c*publicEntropy α y+(m/2)*c*(1-c)*‖y-x‖^2 ≤
          publicEntropy α ((1-c) • x+c • y) := by
  intro A
  obtain ⟨hP,hLim⟩ := publicEVW_integer_entropy_limit a b α i j p ha hab hcop hbInf hα hslope hc hp
  exact ⟨hP,hLim,publicEntropy_regularity a b (fun n => publicFareyTurns (a n) (b n)) α
    ha hab hcop (fun n => publicFareyTurns_label _ _ (ha n) (hab n) (hcop n)) hbInf hα.1 hslope⟩

#print axioms publicEVW_entropy_theorem
#print axioms publicEVW_integer_entropy_limit
#print axioms publicFareyTurns_label
end AIMath.Markov
