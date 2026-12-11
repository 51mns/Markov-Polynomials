import Mathlib.Data.Finsupp.Basic
import Mathlib.Data.Int.ModEq
import Mathlib.Tactic

namespace AIMath.Markov

/-- The signed affine height of the coefficient of `u^i v^j`. -/
def heightUV (a b : ℕ) (p : ℕ × ℕ) : ℤ :=
  (b : ℤ) * p.1 + (a : ℤ) * p.2 - (a : ℤ) * b

/-- Specialization to one variable adds coefficients on each height fiber. -/
noncomputable def heightProjection {R : Type*} [AddCommMonoid R] (a b : ℕ)
    (coeffs : (ℕ × ℕ) →₀ R) : ℤ →₀ R :=
  Finsupp.mapDomain (heightUV a b) coeffs

theorem height_difference {a b : ℕ} (ha : 0 < a) (hab : a.Coprime b)
    {p q : ℕ × ℕ} (heq : heightUV a b p = heightUV a b q) :
    ∃ k : ℤ, (p.1 : ℤ) - q.1 = a * k ∧ (p.2 : ℤ) - q.2 = -(b * k) := by
  have hprod : (b : ℤ) * ((p.1 : ℤ) - q.1) =
      (a : ℤ) * ((q.2 : ℤ) - p.2) := by
    unfold heightUV at heq
    linarith only [heq]
  have hdvd : (a : ℤ) ∣ (b : ℤ) * ((p.1 : ℤ) - q.1) := ⟨_, hprod⟩
  have hgcd : Int.gcd (a : ℤ) (b : ℤ) = 1 := hab.gcd_eq_one
  obtain ⟨k, hk⟩ := Int.dvd_of_dvd_mul_right_of_gcd_one hdvd hgcd
  refine ⟨k, hk, (mul_left_cancel₀ (show (a : ℤ) ≠ 0 by exact_mod_cast ha.ne') ?_)⟩
  rw [hk] at hprod
  linear_combination hprod

theorem fiber_unique_at_interior {a b : ℕ} (ha : 0 < a) (hab : a.Coprime b)
    {p q : ℕ × ℕ} (hpa : p.1 < a) (hpb : p.2 < b)
    (heq : heightUV a b q = heightUV a b p) : q = p := by
  obtain ⟨k, hfirst, hsecond⟩ := height_difference ha hab heq
  have ha' : (0 : ℤ) < a := by exact_mod_cast ha
  have hb' : (0 : ℤ) < b := by exact_mod_cast (Nat.zero_lt_of_lt hpb)
  have hpa' : (p.1 : ℤ) < a := by exact_mod_cast hpa
  have hpb' : (p.2 : ℤ) < b := by exact_mod_cast hpb
  have hq₁ : (0 : ℤ) ≤ q.1 := Int.natCast_nonneg _
  have hq₂ : (0 : ℤ) ≤ q.2 := Int.natCast_nonneg _
  have hk : k = 0 := by
    by_contra hk
    rcases lt_or_gt_of_ne hk with hneg | hpos
    · have h := mul_nonneg ha'.le (show 0 ≤ -1-k by omega)
      nlinarith only [h, hfirst, hpa', hq₁]
    · have h := mul_nonneg hb'.le (show 0 ≤ k-1 by omega)
      nlinarith only [h, hsecond, hpb', hq₂]
  apply Prod.ext
  · simpa [hk, sub_eq_zero] using hfirst
  · simpa [hk, sub_eq_zero] using hsecond

/-- At every positive height below `a` there is one nonnegative exponent pair,
    and it lies strictly inside the rectangle of side lengths `a,b`. -/
theorem height_fiber_in_strip {a b : ℕ} (hab : a.Coprime b) (hlt : a < b)
    {h : ℤ} (hpos : 0 < h) (hsmall : h < a) :
    ∃ p : ℕ × ℕ, 0 < p.1 ∧ p.1 < a ∧ 0 < p.2 ∧ p.2 < b ∧ heightUV a b p = h ∧
      ∀ q : ℕ × ℕ, heightUV a b q = h → q = p := by
  have ha : 0 < a := by omega
  have ha' : (0 : ℤ) < a := by exact_mod_cast ha
  have hlt' : (a : ℤ) < b := by exact_mod_cast hlt
  obtain ⟨u, hu⟩ := Int.mod_coprime hab.symm
  obtain ⟨i, hi₀, hi₁, hiu⟩ := Int.existsUnique_equiv (u*h) ha'
  have hbi : (b : ℤ)*i ≡ h [ZMOD a] := by
    calc
      (b : ℤ)*i ≡ (b : ℤ)*(u*h) [ZMOD a] := hiu.mul_left _
      _ = ((b : ℤ)*u)*h := by ring
      _ ≡ 1*h [ZMOD a] := hu.mul_right _
      _ = h := one_mul _
  obtain ⟨z, hz⟩ := Int.modEq_iff_dvd.mp hbi
  have hip : 0 < i := by
    rcases eq_or_lt_of_le hi₀ with hi | hi
    · rw [← hi, mul_zero, sub_zero] at hz
      have hzpos : 1 ≤ z := by
        by_contra! hneg
        have hnonpos := mul_nonpos_of_nonneg_of_nonpos ha'.le (show z ≤ 0 by omega)
        omega
      have h := mul_nonneg ha'.le (show 0 ≤ z - 1 by omega)
      linarith only [h, hz, hsmall]
    · exact hi
  let j : ℤ := (b : ℤ) + z
  have hsum : (b : ℤ)*i + (a : ℤ)*j = (a : ℤ)*b+h := by
    dsimp [j]
    linarith only [hz]
  have hj₀ : 0 < j := by
    by_contra! hle
    have h := mul_nonneg (show (0 : ℤ) ≤ b by positivity) (show 0 ≤ (a : ℤ)-i by omega)
    have hjterm := mul_nonpos_of_nonneg_of_nonpos ha'.le hle
    nlinarith only [hsum, h, hpos, hjterm]
  have hj₁ : j < (b : ℤ) := by
    have h := mul_nonneg (show (0 : ℤ) ≤ b by positivity) (show 0 ≤ i-1 by omega)
    by_contra! hne
    have hjterm := mul_nonneg ha'.le (show 0 ≤ j-(b : ℤ) by omega)
    nlinarith only [hsum, h, hjterm, hsmall, hlt']
  let p : ℕ × ℕ := (i.toNat, j.toNat)
  have hcasti : (p.1 : ℤ) = i := Int.toNat_of_nonneg hi₀
  have hcastj : (p.2 : ℤ) = j := Int.toNat_of_nonneg hj₀.le
  have hpa : p.1 < a := by omega
  have hpb : p.2 < b := by omega
  have hp : heightUV a b p = h := by
    unfold heightUV
    rw [hcasti, hcastj]
    linarith only [hsum]
  refine ⟨p, by omega, hpa, by omega, hpb, hp, ?_⟩
  intro q hq
  exact fiber_unique_at_interior ha hab hpa hpb (hq.trans hp.symm)

/-- The one-variable coefficient agrees with the original coefficient at a
    singleton height fiber. No assumption about the coefficient values is needed. -/
theorem heightProjection_apply_in_strip {R : Type*} [AddCommMonoid R]
    {a b : ℕ} (hab : a.Coprime b) (hlt : a < b)
    {p : ℕ × ℕ} (hpos : 0 < heightUV a b p) (hsmall : heightUV a b p < a)
    (coeffs : (ℕ × ℕ) →₀ R) : heightProjection a b coeffs (heightUV a b p) = coeffs p := by
  classical
  obtain ⟨center, _, _, _, _, _, hcenter⟩ := height_fiber_in_strip hab hlt hpos hsmall
  have hp := hcenter p rfl
  rw [heightProjection, Finsupp.mapDomain, Finsupp.sum_apply, Finsupp.sum_eq_single p,
    Finsupp.single_eq_same]
  · intro q _ hqp
    apply Finsupp.single_eq_of_ne'
    exact fun heq => hqp ((hcenter q heq).trans hp.symm)
  · intro _
    simp

/-- Between the first cutoff and the next height bound, the height itself
    identifies the coefficient except at height exactly equal to `a`. -/
theorem height_fiber_unique_first_cutoff {a b : ℕ} (hab : a.Coprime b)
    (hlt : a < b) (h₂ : b < a+a) (p q : ℕ × ℕ)
    (hlo : (a : ℤ) < heightUV a b p) (hhi : heightUV a b p < b)
    (he : heightUV a b q = heightUV a b p) : q = p := by
  have ha : (0 : ℤ) < a := by omega
  have hb : (0 : ℤ) < b := by omega
  have hh₂ : (b : ℤ) < a+a := by exact_mod_cast h₂
  have hfirst : p.1 < a := by
    by_contra! h
    have h' : (a : ℤ) ≤ p.1 := by exact_mod_cast h
    have hp : (p.1 : ℤ) = a := by
      by_contra hne
      have hm := mul_nonneg hb.le (show 0 ≤ (p.1 : ℤ)-a-1 by omega)
      have hn := mul_nonneg ha.le (Int.natCast_nonneg p.2)
      unfold heightUV at hhi
      nlinarith only [hm, hn, hhi]
    rw [heightUV, hp] at hlo hhi
    have hm := mul_le_mul_of_nonneg_left (show (2 : ℤ) ≤ p.2 by nlinarith only [hlo, ha]) ha.le
    nlinarith only [hm, hhi, hh₂]
  have hsecond : p.2 < b := by
    by_contra! h
    have h' : (b : ℤ) ≤ p.2 := by exact_mod_cast h
    have hp : (p.1 : ℤ) = 0 := by
      by_contra hne
      have hm := mul_nonneg hb.le (show 0 ≤ (p.1 : ℤ)-1 by omega)
      have hn := mul_nonneg ha.le (show 0 ≤ (p.2 : ℤ)-b by omega)
      unfold heightUV at hhi
      nlinarith only [hm, hn, hhi]
    rw [heightUV, hp] at hlo hhi
    have htwo : (b : ℤ)+2 ≤ p.2 := by
      by_contra! hn
      have hm := mul_nonneg ha.le (show 0 ≤ (b : ℤ)+1-p.2 by omega)
      nlinarith only [hlo, hm]
    have hm := mul_nonneg ha.le (show 0 ≤ (p.2 : ℤ)-b-2 by omega)
    nlinarith only [hm, hhi, hh₂]
  exact fiber_unique_at_interior (by omega) hab hfirst hsecond he

/-- The two vertices on the slanted face are exactly the height-zero fiber. -/
theorem height_zero_fiber {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hab : a.Coprime b)
    (p : ℕ × ℕ) : heightUV a b p = 0 ↔ p = (a, 0) ∨ p = (0, b) := by
  constructor
  · intro hp
    have hleft : heightUV a b (a, 0) = 0 := by simp [heightUV, mul_comm]
    obtain ⟨k, hi, hj⟩ := height_difference ha hab (hp.trans hleft.symm)
    simp only [Int.natCast_zero, sub_zero] at hj
    have ha' : (0 : ℤ) < a := by exact_mod_cast ha
    have hb' : (0 : ℤ) < b := by exact_mod_cast hb
    have hi₀ : (0 : ℤ) ≤ p.1 := Int.natCast_nonneg _
    have hj₀ : (0 : ℤ) ≤ p.2 := Int.natCast_nonneg _
    have hlo : -1 ≤ k := by
      by_contra! h
      have hmul := mul_pos ha' (show 0 < -1-k by omega)
      change (p.1 : ℤ) - a = a*k at hi
      nlinarith only [hmul, hi, hi₀]
    have hhi : k ≤ 0 := by
      by_contra! h
      have hmul := mul_pos hb' h
      nlinarith only [hmul, hj, hj₀]
    have hk : k = 0 ∨ k = -1 := by omega
    rcases hk with rfl | rfl
    · left
      apply Prod.ext
      · simpa [sub_eq_zero] using hi
      · simpa using hj
    · right
      apply Prod.ext
      · change p.1 = 0
        change (p.1 : ℤ) - a = a * (-1) at hi
        omega
      · simpa using hj
  · rintro (rfl | rfl) <;> simp [heightUV, mul_comm]

/-- Keeping the exponent of `u` separates every height fiber, including at a cutoff. -/
theorem tangential_height_injective {a : ℕ} (ha : 0 < a) (b : ℕ) :
    Function.Injective (fun p : ℕ × ℕ => (p.1, heightUV a b p)) := by
  intro p q heq
  change (p.1, heightUV a b p) = (q.1, heightUV a b q) at heq
  have hi : p.1 = q.1 := congrArg (fun e : ℕ × ℤ => e.1) heq
  have hh : heightUV a b p = heightUV a b q := congrArg (fun e : ℕ × ℤ => e.2) heq
  unfold heightUV at hh
  rw [hi] at hh
  have ha' : (a : ℤ) ≠ 0 := by exact_mod_cast ha.ne'
  have hj : (p.2 : ℤ) = q.2 := mul_left_cancel₀ ha' (by linarith only [hh])
  exact Prod.ext hi (by exact_mod_cast hj)

#print axioms height_fiber_in_strip
#print axioms heightProjection_apply_in_strip
#print axioms height_fiber_unique_first_cutoff
#print axioms height_zero_fiber
#print axioms tangential_height_injective

end AIMath.Markov
