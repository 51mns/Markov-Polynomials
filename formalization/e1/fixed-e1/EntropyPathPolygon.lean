import EntropySaddlePolygon

namespace AIMath.Markov
open Set Filter
open scoped Topology

noncomputable def saddlePoint (x y : ℝ) : MarkovTiltSpace := WithLp.toLp 2 ![x,y]

private theorem saddle_coords (x y : ℝ) : saddlePoint x y 0 = x ∧ saddlePoint x y 1 = y :=
  ⟨rfl,rfl⟩

private theorem saddle_eta (p : MarkovTiltSpace) : saddlePoint (p 0) (p 1) = p := by
  apply PiLp.ext
  intro i
  fin_cases i <;> rfl

def fixedStateChoice (s m : Bool) : (H : List Bool) → SuffixChoice H
  | [] => ()
  | a :: t => ((s,m && (a == s)), fixedStateChoice s m t)

private theorem fixedStateChoice_allowed (s m : Bool) (H : List Bool) :
    suffixAllowed H s (fixedStateChoice s m H) = true := by
  induction H with
  | nil => rfl
  | cons a t ih =>
    cases s <;> cases m <;> cases a <;> simp [fixedStateChoice, suffixAllowed, markAllowed, ih]

private theorem fixedStateChoice_stats (H : List Bool) :
    suffixI H (fixedStateChoice false false H) = 0 ∧
    suffixK H (fixedStateChoice false false H) = 0 ∧
    suffixI H (fixedStateChoice true false H) = H.length ∧
    suffixK H (fixedStateChoice true false H) = 0 ∧
    suffixI H (fixedStateChoice false true H) = 0 ∧
    suffixK H (fixedStateChoice false true H) = H.count false ∧
    suffixI H (fixedStateChoice true true H) = H.count false ∧
    suffixK H (fixedStateChoice true true H) = H.count true := by
  induction H with
  | nil => simp [suffixI, suffixK]
  | cons a t ih =>
    rcases ih with ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩
    cases a <;> simp [fixedStateChoice, suffixI, suffixK, h1,h2,h3,h4,h5,h6,h7,h8,
      Nat.add_comm]

noncomputable def actualSaddleSupport (H : List Bool) : Set MarkovTiltSpace :=
  convexHull ℝ (markovPathExponents H '' (admissibleMarkovPaths H : Set (Bool × SuffixChoice H)))

theorem actualSaddleSupport_vertices (H : List Bool) :
    saddlePoint 0 0 ∈ actualSaddleSupport H ∧
    saddlePoint ((H.length : ℝ)+1) 0 ∈ actualSaddleSupport H ∧
    saddlePoint 0 (H.count false : ℝ) ∈ actualSaddleSupport H ∧
    saddlePoint ((H.count false : ℝ)+1) (H.count true : ℝ) ∈ actualSaddleSupport H := by
  rcases fixedStateChoice_stats H with ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩
  have hMem (s m : Bool) :
      markovPathExponents H (s,fixedStateChoice s m H) ∈ actualSaddleSupport H :=
    subset_convexHull ℝ _ ⟨(s,fixedStateChoice s m H), by
      simp [admissibleMarkovPaths, fixedStateChoice_allowed],rfl⟩
  exact ⟨by simpa [markovPathExponents,saddlePoint,fullPathI,fullPathK,h1,h2] using hMem false false,
    by simpa [markovPathExponents,saddlePoint,fullPathI,fullPathK,h3,h4,add_comm] using hMem true false,
    by simpa [markovPathExponents,saddlePoint,fullPathI,fullPathK,h5,h6] using hMem false true,
    by simpa [markovPathExponents,saddlePoint,fullPathI,fullPathK,h7,h8,add_comm] using hMem true true⟩

private theorem saddle_convex {S : Set MarkovTiltSpace} (h : Convex ℝ S)
    {x y u v t : ℝ} (hp : saddlePoint x y ∈ S) (hq : saddlePoint u v ∈ S)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    saddlePoint ((1-t)*x+t*u) ((1-t)*y+t*v) ∈ S := by
  have hh := h hp hq (show 0 ≤ 1-t by linarith) ht0 (show (1-t)+t = 1 by ring)
  convert hh using 1
  apply PiLp.ext
  intro i
  fin_cases i <;> rfl

theorem bool_count_total (H : List Bool) : H.count false + H.count true = H.length := by
  induction H with
  | nil => rfl
  | cons u t ih => cases u <;> simp <;> omega

theorem actualSaddleSupport_polygon (H : List Bool) (a b : ℝ)
    (ha : a = (H.count false : ℝ)+1) (hb : b = (H.count true : ℝ)+1)
    (hb1 : 1 < b) (p : MarkovTiltSpace)
    (h0 : 0 ≤ p 0) (h1 : 0 ≤ p 1)
    (h2 : p 0+p 1 ≤ a+b-1) (h3 : -(a*(a-1)) ≤ (b-a)*p 0-a*p 1) :
    p ∈ actualSaddleSupport H := by
  have a0 : 0 < a := by rw [ha]; positivity
  have b0 : 0 < b := by linarith
  let T := a+b-1
  have hT : 0 < T := by dsimp [T]; linarith
  have hL : (H.length : ℝ)+1 = T := by
    have hh := congrArg (fun n : ℕ => (n : ℝ)) (bool_count_total H)
    push_cast at hh
    dsimp [T]; rw [ha,hb]; linarith
  rcases actualSaddleSupport_vertices H with ⟨v0,v1,v2,v3⟩
  rw [hL] at v1
  have hfa : (H.count false : ℝ) = a-1 := by linarith
  have htb : (H.count true : ℝ) = b-1 := by linarith
  rw [hfa] at v2
  rw [← ha, htb] at v3
  have hcv : Convex ℝ (actualSaddleSupport H) := convex_convexHull ℝ _
  obtain ⟨x,y,hx0,hy0,hxy,hsl,rfl⟩ : ∃ x y : ℝ, 0 ≤ x ∧ 0 ≤ y ∧
      x+y ≤ T ∧ -(a*(a-1)) ≤ (b-a)*x-a*y ∧ saddlePoint x y = p :=
    ⟨p 0,p 1,h0,h1,h2,h3,saddle_eta p⟩
  have hxT : x ≤ T := by linarith
  have hbase : saddlePoint x 0 ∈ actualSaddleSupport H := by
    have hh := saddle_convex hcv v0 v1 (div_nonneg hx0 hT.le) ((div_le_one hT).mpr hxT)
    have e : (1-x/T)*0+x/T*T = x := by field_simp [hT.ne']; ring
    rw [e] at hh
    simpa using hh
  have hvertical (Y : ℝ) (hY : y ≤ Y)
      (hupper : saddlePoint x Y ∈ actualSaddleSupport H) :
      saddlePoint x y ∈ actualSaddleSupport H := by
    by_cases hYz : Y = 0
    · have hy : y = 0 := by linarith
      simpa [hy] using hbase
    · have hYp : 0 < Y := lt_of_le_of_ne (hy0.trans hY) (Ne.symm hYz)
      have hh := saddle_convex hcv hbase hupper (div_nonneg hy0 hYp.le) ((div_le_one hYp).mpr hY)
      have e₁ : (1-y/Y)*x+y/Y*x = x := by ring
      have e₂ : (1-y/Y)*0+y/Y*Y = y := by field_simp [hYz]; ring
      rwa [e₁,e₂] at hh
  by_cases hxa : x ≤ a
  · let Y := (1-x/a)*(a-1)+(x/a)*(b-1)
    apply hvertical Y
    · have hh : Y*a = a*(a-1)+(b-a)*x := by
        dsimp [Y]
        field_simp [a0.ne']
        ring
      have hYeq : Y = (a*(a-1)+(b-a)*x)/a := by
        apply (eq_div_iff a0.ne').mpr
        simpa using hh
      rw [hYeq]
      exact (le_div_iff₀ a0).mpr (by nlinarith [hsl])
    · have hh := saddle_convex hcv v2 v3 (div_nonneg hx0 a0.le) ((div_le_one a0).mpr hxa)
      have e₁ : (1-x/a)*0+x/a*a = x := by field_simp [a0.ne']; ring
      rwa [e₁] at hh
  · let Y := T-x
    apply hvertical Y
    · dsimp [Y]; linarith
    · have hp : 0 < T-a := by dsimp [T]; linarith
      have hh := saddle_convex hcv v3 v1 (t := (x-a)/(T-a)) (div_nonneg (by linarith) hp.le)
        ((div_le_one hp).mpr (by linarith))
      have htb' : b-1 = T-a := by dsimp [T]; ring
      rw [htb'] at hh
      have e₁ : (1-(x-a)/(T-a))*a+(x-a)/(T-a)*T = x := by
        field_simp [hp.ne']
        ring
      have e₂ : (1-(x-a)/(T-a))*(T-a)+(x-a)/(T-a)*0 = T-x := by
        field_simp [hp.ne']
        ring
      rwa [e₁,e₂] at hh

/-- The normalized four-halfspace description belongs to the convex hull of
actual admissible paths; no appeal to a support-saturation claim. -/
theorem normalizedSaddlePolygon_subset_actual (H : List Bool) (a b : ℝ)
    (ha : a = (H.count false : ℝ)+1) (hb : b = (H.count true : ℝ)+1)
    (hb1 : 1 < b) (p : MarkovTiltSpace)
    (hp : b⁻¹ • p ∈ normalizedSaddlePolygon (a/b) b⁻¹) :
    p ∈ actualSaddleSupport H := by
  have b0 : 0 < b := by linarith
  change 0 ≤ b⁻¹*p 0 ∧ 0 ≤ b⁻¹*p 1 ∧ b⁻¹*p 0+b⁻¹*p 1 ≤ 1+a/b-b⁻¹ ∧
    -((a/b)^2)+(a/b)*b⁻¹ ≤ (1-a/b)*(b⁻¹*p 0)-(a/b)*(b⁻¹*p 1) at hp
  rcases hp with ⟨h0,h1,h2,h3⟩
  apply actualSaddleSupport_polygon H a b ha hb hb1 p
  · have hh := mul_le_mul_of_nonneg_left h0 b0.le
    field_simp [b0.ne'] at hh
    simpa using hh
  · have hh := mul_le_mul_of_nonneg_left h1 b0.le
    field_simp [b0.ne'] at hh
    simpa using hh
  · field_simp [b0.ne'] at h2
    nlinarith
  · field_simp [b0.ne'] at h3
    nlinarith

theorem actualSaddleSupport_eventually_from_counts
    (H : ℕ → List Bool) (a b : ℕ → ℝ) (α : ℝ)
    (μ : ℕ → MarkovTiltSpace) (z : MarkovTiltSpace)
    (hact : ∀ n, a n = ((H n).count false : ℝ)+1 ∧ b n = ((H n).count true : ℝ)+1)
    (hSlope : ∀ n, a n ≤ b n) (hb : ∀ᶠ n in atTop, 1 < b n)
    (ha : Tendsto (fun n => a n/b n) atTop (𝓝 α))
    (he : Tendsto (fun n => (b n)⁻¹) atTop (𝓝 0))
    (hc : Tendsto (fun n => (b n)⁻¹ • μ n) atTop (𝓝 z))
    (h0 : 0 < z 0) (h1 : 0 < z 1) (h2 : z 0 + z 1 < 1+α)
    (h3 : -(α^2) < (1-α)*z 0 - α*z 1) :
    ∃ δ > 0, ∀ᶠ n in atTop,
      Metric.closedBall (μ n) (δ*((H n).length : ℝ)) ⊆ actualSaddleSupport (H n) := by
  apply markovActual_support_eventually_ball H b (fun n => a n/b n) (fun n => (b n)⁻¹) α
    μ z ha he hc _ _ _ h0 h1 h2 h3
  · intro n
    obtain ⟨hna,hnb⟩ := hact n
    have b0 : 0 < b n := by rw [hnb]; positivity
    have a0 : 0 ≤ a n := by rw [hna]; positivity
    exact ⟨div_nonneg a0 b0.le,(div_le_one b0).mpr (hSlope n)⟩
  · filter_upwards [hb] with n hnb1
    have hh := congrArg (fun k : ℕ => (k : ℝ)) (bool_count_total (H n))
    push_cast at hh
    obtain ⟨hna,hnb⟩ := hact n
    exact ⟨by linarith,by linarith [hSlope n]⟩
  · filter_upwards [hb] with n hnb1 p hp
    exact normalizedSaddlePolygon_subset_actual (H n) (a n) (b n)
      (hact n).1 (hact n).2 hnb1 p hp

#print axioms actualSaddleSupport_eventually_from_counts
#print axioms normalizedSaddlePolygon_subset_actual
#print axioms actualSaddleSupport_vertices
#print axioms actualSaddleSupport_polygon
end AIMath.Markov
