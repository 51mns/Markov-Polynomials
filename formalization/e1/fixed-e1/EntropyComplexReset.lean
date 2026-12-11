import EntropyComplexLog

namespace AIMath.Markov
open Set
open scoped Pointwise

def complexStateTube (C r : ℝ) : Set ℂ :=
  (Complex.ofReal '' Icc (-C) C) + Metric.closedBall 0 r

theorem complexStateTube_mem {C r : ℝ} {u : ℂ} :
    u ∈ complexStateTube C r ↔ ∃ z : ℝ, |z| ≤ C ∧ ‖u-(z : ℂ)‖ ≤ r := by
  constructor
  · rintro ⟨v,⟨z,hz,rfl⟩,e,he,rfl⟩
    exact ⟨z, abs_le.mpr hz, by simpa [add_sub_cancel_left] using (mem_closedBall_zero_iff.mp he)⟩
  · rintro ⟨z,hz,hu⟩
    exact ⟨z,⟨z,abs_le.mp hz,rfl⟩,u-(z : ℂ),mem_closedBall_zero_iff.mpr hu,by ring⟩

theorem complexStateTube_convex (C r : ℝ) : Convex ℝ (complexStateTube C r) := by
  exact ((convex_Icc (-C) C).linear_image Complex.ofRealCLM.toLinearMap).add (convex_closedBall 0 r)

theorem complexRatioUpdate_contract_on_stateTube
    (M C r q x w : ℝ) (hx : |x| ≤ M) (hw : |w| ≤ M)
    (hGood : Metric.cthickening r (complexEmbed '' realRatioBox C M) ⊆ complexRatioGood q)
    (p : ℂ × ℂ) (hp : dist p ((x : ℂ),(w : ℂ)) ≤ r)
    (a : Bool) (u v : ℂ) (hu : u ∈ complexStateTube C r) (hv : v ∈ complexStateTube C r) :
    ‖complexRatioUpdate (v,p) a - complexRatioUpdate (u,p) a‖ ≤ q * ‖v-u‖ := by
  have hdom (t : ℂ) (ht : t ∈ complexStateTube C r) : (t,p) ∈ complexLetterGood a q := by
    obtain ⟨z,hz,htz⟩ := complexStateTube_mem.mp ht
    have hm : dist ((t,p) : ComplexRatioInput) (complexEmbed (z,x,w)) ≤ r := by
      change max (dist t (z : ℂ)) (dist p ((x : ℂ),(w : ℂ))) ≤ r
      exact max_le_iff.mpr ⟨htz,hp⟩
    exact complexRatioGood_letter (hGood (complexNear_mem_thickening z x w hz hx hw (t,p) hm)) a
  apply Convex.norm_image_sub_le_of_norm_deriv_le
    (s := complexStateTube C r) (f := fun t : ℂ => complexRatioUpdate (t,p) a) _ _
    (complexStateTube_convex C r) hu hv
  · intro t ht
    exact (complexRatioUpdate_z_derivative a (hdom t ht).1).differentiableAt
  · intro t ht
    rw [(complexRatioUpdate_z_derivative a (hdom t ht).1).deriv]
    exact (hdom t ht).2.le

/-- If both ratio trajectories stay inside the convex branch tube, forgetting
of the initial state on a common suffix is geometric even at complex tilts. -/
theorem complexRatioFold_forget_in_tube (M C r q x w : ℝ) (hq : 0 ≤ q)
    (hx : |x| ≤ M) (hw : |w| ≤ M)
    (hGood : Metric.cthickening r (complexEmbed '' realRatioBox C M) ⊆ complexRatioGood q)
    (p : ℂ × ℂ) (hp : dist p ((x : ℂ),(w : ℂ)) ≤ r)
    (H : List Bool) (u v : ℂ)
    (hu : ∀ V, complexRatioFold p V u ∈ complexStateTube C r)
    (hv : ∀ V, complexRatioFold p V v ∈ complexStateTube C r) :
    ‖complexRatioFold p H v - complexRatioFold p H u‖ ≤ q^H.length * ‖v-u‖ := by
  induction H generalizing u v with
  | nil => simp [complexRatioFold]
  | cons a H ih =>
    have hh := ih (complexRatioUpdate (u,p) a) (complexRatioUpdate (v,p) a)
      (fun V => hu (a::V)) (fun V => hv (a::V))
    calc
      _ ≤ q^H.length * ‖complexRatioUpdate (v,p) a - complexRatioUpdate (u,p) a‖ := hh
      _ ≤ q^H.length * (q*‖v-u‖) :=
        mul_le_mul_of_nonneg_left
          (complexRatioUpdate_contract_on_stateTube M C r q x w hx hw hGood p hp a u v (hu []) (hv []))
          (pow_nonneg hq _)
      _ = _ := by rw [List.length_cons, pow_succ, mul_assoc]

noncomputable def complexLogIncrement (p : ComplexRatioInput) (a : Bool) : ℂ :=
  Complex.log (complexAffine p a false)

noncomputable def complexLogIncrementPartial (p : ComplexRatioInput) (a : Bool) : ℂ :=
  complexBlockEntry p a true false * Complex.exp p.1 / complexAffine p a false

theorem complexLogIncrement_z_derivative {z x w : ℂ} (a : Bool)
    (hp : (z,x,w) ∈ complexLetterPositive a) :
    HasDerivAt (fun u : ℂ => complexLogIncrement (u,x,w) a)
      (complexLogIncrementPartial (z,x,w) a) z :=
  (complexAffine_z_derivative z x w a false).clog (complexLetterPositive_slit hp false)

theorem complexLogIncrementPartial_continuousOn (a : Bool) :
    ContinuousOn (fun p => complexLogIncrementPartial p a) (complexLetterPositive a) := by
  unfold complexLogIncrementPartial
  apply ((complexBlockEntry_continuous _ _ _).mul
    (Complex.continuous_exp.comp continuous_fst)).continuousOn.div
    (complexAffine_continuous _ _).continuousOn
  exact fun _ hp => Complex.slitPlane_ne_zero (complexLetterPositive_slit hp false)

theorem complexLogIncrement_lipschitz_in_tube (M C r q : ℝ)
    (hGood : Metric.cthickening r (complexEmbed '' realRatioBox C M) ⊆ complexRatioGood q) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ x w : ℝ, |x| ≤ M → |w| ≤ M →
      ∀ p : ℂ × ℂ, dist p ((x : ℂ),(w : ℂ)) ≤ r →
        ∀ a u v, u ∈ complexStateTube C r → v ∈ complexStateTube C r →
          ‖complexLogIncrement (v,p) a - complexLogIncrement (u,p) a‖ ≤ D * ‖v-u‖ := by
  let K := Metric.cthickening r (complexEmbed '' realRatioBox C M)
  have hK : IsCompact K := (complexRealRatioBox_compact C M).cthickening
  obtain ⟨dT,hdT⟩ := hK.exists_bound_of_continuousOn
    ((complexLogIncrementPartial_continuousOn true).mono (fun _ hp => (complexRatioGood_letter (hGood hp) true).1))
  obtain ⟨dF,hdF⟩ := hK.exists_bound_of_continuousOn
    ((complexLogIncrementPartial_continuousOn false).mono (fun _ hp => (complexRatioGood_letter (hGood hp) false).1))
  let D := max 0 (max dT dF)
  refine ⟨D,le_max_left _ _,?_⟩
  intro x w hx hw p hp a u v hu hv
  have hdom (t : ℂ) (ht : t ∈ complexStateTube C r) : (t,p) ∈ K := by
    obtain ⟨z,hz,htz⟩ := complexStateTube_mem.mp ht
    apply complexNear_mem_thickening z x w hz hx hw
    change max (dist t (z : ℂ)) (dist p ((x : ℂ),(w : ℂ))) ≤ r
    exact max_le_iff.mpr ⟨htz,hp⟩
  apply Convex.norm_image_sub_le_of_norm_deriv_le
    (s := complexStateTube C r) (f := fun t : ℂ => complexLogIncrement (t,p) a) _ _
    (complexStateTube_convex C r) hu hv
  · intro t ht
    exact (complexLogIncrement_z_derivative a (complexRatioGood_letter (hGood (hdom t ht)) a).1).differentiableAt
  · intro t ht
    rw [(complexLogIncrement_z_derivative a (complexRatioGood_letter (hGood (hdom t ht)) a).1).deriv]
    cases a
    · exact (hdF _ (hdom t ht)).trans ((le_max_right _ _).trans (le_max_right _ _))
    · exact (hdT _ (hdom t ht)).trans ((le_max_left _ _).trans (le_max_right _ _))

theorem complexRatioFold_append (p : ℂ × ℂ) (U V : List Bool) (z : ℂ) :
    complexRatioFold p (U++V) z = complexRatioFold p V (complexRatioFold p U z) :=
  List.foldl_append

theorem realRatioFold_in_configured_box {M C x w z : ℝ} (hM : 0 ≤ M)
    (hLC : Real.log ((1 + 2 * Real.exp M)/Real.exp (-M)) ≤ C)
    (hx : |x| ≤ M) (hw : |w| ≤ M) (hz : |z| ≤ C) (U : List Bool) :
    |U.foldl (fun v a => markovRowLogRatio (Real.exp x) (Real.exp w) a v) z| ≤ C := by
  apply markovWord_ratio_bounded (lo := Real.exp (-M)) (hi := 1 + 2 * Real.exp M)
    (Real.exp_pos _) (Real.exp_le_exp.mpr (abs_le.mp hx).1)
    (Real.exp_le_one_iff.mpr (by linarith)) (Real.exp_pos _).le
  · linarith [Real.exp_le_exp.mpr (abs_le.mp hx).2, Real.exp_le_exp.mpr (abs_le.mp hw).2,
      Real.exp_pos M]
  · linarith [Real.exp_le_exp.mpr (abs_le.mp hw).2, Real.exp_pos M]
  · exact hLC
  · exact hz

/-- With a single tilt radius for the whole real box, one increment is unchanged
up to D q^R when the ratio is reset to zero R letters earlier. -/
theorem complexLogIncrement_reset_uniform (M : ℝ) (hM : 0 ≤ M) :
    ∃ s q D : ℝ, 0 < s ∧ 0 < q ∧ q < 1 ∧ 0 ≤ D ∧
      ∀ x w : ℝ, |x| ≤ M → |w| ≤ M →
        ∀ p : ℂ × ℂ, dist p ((x : ℂ),(w : ℂ)) ≤ s → ∀ (U V : List Bool) (a : Bool),
        ‖complexLogIncrement (complexRatioFold p (U++V) p.1,p) a -
          complexLogIncrement (complexRatioFold p V 0,p) a‖ ≤ q^V.length * D := by
  obtain ⟨C,q,r,s,hC,hMC,hLC,hq₀,hq₁,hr,hs,hsr,hGood,hFold⟩ :=
    complexRatioFold_common_tube M hM
  obtain ⟨K,hK,hInc⟩ := complexLogIncrement_lipschitz_in_tube M C r q hGood
  refine ⟨s,q,K*(C+r),hs,hq₀,hq₁,by positivity,?_⟩
  intro x w hx hw p hp U V a
  have hinit : ‖p.1 - (x : ℂ)‖ ≤ r :=
    (le_max_left (dist p.1 (x : ℂ)) (dist p.2 (w : ℂ))).trans (hp.trans hsr)
  have hfold (z : ℝ) (u : ℂ) (hz : |z| ≤ C) (hu : ‖u-(z : ℂ)‖ ≤ r) (H : List Bool) :
      complexRatioFold p H u ∈ complexStateTube C r := by
    let y := H.foldl (fun v a => markovRowLogRatio (Real.exp x) (Real.exp w) a v) z
    exact complexStateTube_mem.mpr ⟨y,realRatioFold_in_configured_box hM hLC hx hw hz H,
      hFold z x w hz hx hw u p hu hp H⟩
  have hA (H : List Bool) : complexRatioFold p H p.1 ∈ complexStateTube C r :=
    hfold x p.1 (hx.trans hMC) hinit H
  have hB (H : List Bool) : complexRatioFold p H 0 ∈ complexStateTube C r :=
    hfold 0 0 (by simpa using hC) (by simpa using hr.le) H
  have hU (H : List Bool) : complexRatioFold p H (complexRatioFold p U p.1) ∈ complexStateTube C r := by
    rw [← complexRatioFold_append]
    exact hA _
  have hForget := complexRatioFold_forget_in_tube M C r q x w hq₀.le hx hw hGood p
    (hp.trans hsr) V 0 (complexRatioFold p U p.1) hB hU
  have hbound : ‖complexRatioFold p U p.1 - 0‖ ≤ C+r := by
    obtain ⟨z,hz,hd⟩ := complexStateTube_mem.mp (hA U)
    have he : complexRatioFold p U p.1 - 0 =
      (complexRatioFold p U p.1 - (z : ℂ)) + (z : ℂ) := by ring
    rw [he]
    exact (norm_add_le _ _).trans (by rw [Complex.norm_real, Real.norm_eq_abs]; linarith)
  rw [complexRatioFold_append]
  calc
    _ ≤ _ := hInc x w hx hw p (hp.trans hsr) a _ _ (hB V) (hU V)
    _ ≤ K*(q^V.length*‖complexRatioFold p U p.1 - 0‖) := mul_le_mul_of_nonneg_left hForget hK
    _ ≤ K*(q^V.length*(C+r)) := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hbound (pow_nonneg hq₀.le _)) hK
    _ = _ := by ring

noncomputable def complexWindowRatio (p : ℂ × ℂ) (R : ℕ) (P : List Bool) : ℂ :=
  if R ≤ P.length then complexRatioFold p (P.drop (P.length-R)) 0
  else complexRatioFold p P p.1

noncomputable def complexWindowLogSum (p : ℂ × ℂ) (R : ℕ) : List Bool → List Bool → ℂ
  | P, [] => Complex.log (1 + Complex.exp (complexRatioFold p P p.1))
  | P, a::H => complexLogIncrement (complexWindowRatio p R P,p) a +
      complexWindowLogSum p R (P ++ [a]) H

/-- There is a single complex box radius for which the full reset-window
approximation differs from the exact branch-safe log by at most L D q^R. -/
theorem complexWindowLogSum_uniform_error (M : ℝ) (hM : 0 ≤ M) :
    ∃ s q D : ℝ, 0 < s ∧ 0 < q ∧ q < 1 ∧ 0 ≤ D ∧
      ∀ x w : ℝ, |x| ≤ M → |w| ≤ M → ∀ p : ℂ × ℂ,
        dist p ((x : ℂ),(w : ℂ)) ≤ s → ∀ (R : ℕ) (P H : List Bool),
          ‖complexLogIncrements p H (complexRatioFold p P p.1) -
            complexWindowLogSum p R P H‖ ≤ (H.length : ℝ) * (q^R*D) := by
  obtain ⟨s,q,D,hs,hq₀,hq₁,hD,h⟩ := complexLogIncrement_reset_uniform M hM
  refine ⟨s,q,D,hs,hq₀,hq₁,hD,?_⟩
  intro x w hx hw p hp R P H
  induction H generalizing P with
  | nil => simp [complexLogIncrements, complexWindowLogSum]
  | cons a H ih =>
    have h₁ : ‖complexLogIncrement (complexRatioFold p P p.1,p) a -
        complexLogIncrement (complexWindowRatio p R P,p) a‖ ≤ q^R*D := by
      unfold complexWindowRatio
      split_ifs with hR
      · let U := P.take (P.length-R)
        let V := P.drop (P.length-R)
        have hUV : U++V = P := List.take_append_drop _ _
        have hV : V.length = R := by dsimp [V]; rw [List.length_drop]; omega
        have hE := h x w hx hw p hp U V a
        rw [hUV,hV] at hE
        exact hE
      · simp only [sub_self,norm_zero]
        positivity
    have h₂ := ih (P++[a])
    have hAppend : complexRatioFold p (P++[a]) p.1 =
        complexRatioUpdate (complexRatioFold p P p.1,p) a := by
      rw [complexRatioFold_append]; rfl
    rw [hAppend] at h₂
    change ‖(complexLogIncrement (complexRatioFold p P p.1,p) a +
        complexLogIncrements p H (complexRatioUpdate (complexRatioFold p P p.1,p) a)) -
        (complexLogIncrement (complexWindowRatio p R P,p) a +
          complexWindowLogSum p R (P++[a]) H)‖ ≤ _
    rw [show ∀ a b c d : ℂ, (a+b)-(c+d) = (a-c)+(b-d) by intros; ring]
    calc
      _ ≤ _ := norm_add_le _ _
      _ ≤ q^R*D+(H.length : ℝ)*(q^R*D) := add_le_add h₁ h₂
      _ = _ := by simp [List.length_cons]; ring

#print axioms complexStateTube_convex
#print axioms complexRatioUpdate_contract_on_stateTube
#print axioms complexRatioFold_forget_in_tube
#print axioms complexLogIncrement_z_derivative
#print axioms complexLogIncrement_lipschitz_in_tube
#print axioms complexLogIncrement_reset_uniform
#print axioms complexWindowLogSum_uniform_error
end AIMath.Markov
