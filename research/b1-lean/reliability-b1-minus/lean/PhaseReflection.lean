import OccupancyBands
import Mathlib.Algebra.Polynomial.Reverse

namespace AIMath.Markov

open Polynomial

noncomputable section

private theorem interior_residue_modEq (a d j : ℕ) (hd : 0 < d) (hj : 0 < j) :
    (blockResidue a d j : ℤ) ≡ -(a : ℤ)*j [ZMOD (d : ℤ)] := by
  rw [(block_residue_interior a d j hd hj.ne').1]
  exact Int.mod_modEq _ _

private theorem residue_complement {a a' d j : ℕ} (ha : a.Coprime d)
    (hph : d ∣ a+a') (hj : 0 < j) (hjd : j < d) :
    blockResidue a d j + blockResidue a' d j = d := by
  have hd : 0 < d := by omega
  let r := blockResidue a d j
  let r' := blockResidue a' d j
  have hrlt : r < d := (block_residue_interior a d j hd hj.ne').2
  have hr'lt : r' < d := (block_residue_interior a' d j hd hj.ne').2
  have hrne : r ≠ 0 := by
    intro hz
    have h := (interior_residue_modEq a d j hd hj).dvd
    change (d : ℤ) ∣ -(a : ℤ)*j - r at h
    rw [hz, Nat.cast_zero, sub_zero, neg_mul, Int.dvd_neg] at h
    have h' : d ∣ a*j := by exact_mod_cast h
    exact hj.ne' (Nat.eq_zero_of_dvd_of_lt (ha.symm.dvd_of_dvd_mul_left h') hjd)
  have hsum := (interior_residue_modEq a d j hd hj).add (interior_residue_modEq a' d j hd hj)
  have hsum' : ((r+r' : ℕ) : ℤ) ≡ -(((a+a' : ℕ) : ℤ))*j [ZMOD (d : ℤ)] := by
    push_cast
    convert hsum using 1; ring
  have hmul : (d : ℤ) ∣ -(((a+a' : ℕ) : ℤ))*j := by
    rw [neg_mul, Int.dvd_neg]
    exact dvd_mul_of_dvd_left (by exact_mod_cast hph) _
  have hzero := hsum'.trans hmul.modEq_zero_int
  have hdiv : d ∣ r+r' := by
    have h := hzero.dvd
    rw [zero_sub, Int.dvd_neg] at h
    exact_mod_cast h
  obtain ⟨k, hk⟩ := hdiv
  suffices k = 1 by simpa [r, r', this] using hk
  have hl : 1 ≤ k := by by_contra! h; interval_cases k; simp at hk; omega
  have hu : k ≤ 1 := by
    by_contra! h
    have hx := Nat.mul_le_mul_left d (show 2 ≤ k by omega)
    omega
  omega

/-- Complementing the phase replaces each switching height `V` by `p*d-V`,
    where `p` is the number of switches on that path. -/
theorem complementary_path_heights {a a' d j : ℕ} (ha : a.Coprime d)
    (hph : d ∣ a+a') (x : Bool) (xs : List Bool) (hjd : j+xs.length < d) :
    pathHeight a d j x xs + pathHeight a' d j x xs = switchCount x xs * d := by
  induction xs generalizing j x with
  | nil => simp [pathHeight, switchCount]
  | cons y ys ih =>
    have hlen : j+1+ys.length < d := by simp at hjd; omega
    have hnext := ih y hlen
    have he := residue_complement ha hph (show 0 < j+1 by omega) (show j+1 < d by omega)
    have hs : switchHeight a d (j+1) x y + switchHeight a' d (j+1) x y =
        (if x = y then 0 else 1)*d := by
      cases x <;> cases y <;> simp [switchHeight] <;> omega
    simp only [pathHeight, switchCount, Nat.add_mul]
    omega

/-- Interior occupation excludes zero residue. The quotients of the two
    complementary heights therefore add up to one less than switch count. -/
theorem complementary_path_quotients {a a' d : ℕ} (ha : a.Coprime d)
    (hph : d ∣ a+a') (hda : d ≤ a) (x : Bool) (xs : List Bool) (hlen : xs.length+1 = d)
    (hm : 0 < occupancy (x :: xs)) (hmd : occupancy (x :: xs) < d) :
    pathHeight a d 0 x xs / d + pathHeight a' d 0 x xs / d + 1 = switchCount x xs := by
  let v := pathHeight a d 0 x xs
  let v' := pathHeight a' d 0 x xs
  let p := switchCount x xs
  let m := occupancy (x :: xs)
  have hd : 0 < d := by omega
  have hsum : v+v' = p*d := by
    exact complementary_path_heights ha hph x xs (by omega)
  have hv : v ≡ a*m [MOD d] := path_height_modEq a d x xs hd hda hlen
  have hpos : 0 < v%d := by
    by_contra! hz
    have hh : a*m ≡ a*0 [MOD d] := by
      change v%d = (a*m)%d at hv
      simp [show v%d = 0 by omega] at hv
      simpa [Nat.ModEq] using hv.symm
    have hh' := occupancy_residue_injective ha (show m ≤ d by exact hmd.le) (Nat.zero_le d) hh
    dsimp [m] at hh'
    omega
  have h₁ := Nat.mod_add_div v d
  have h₂ := Nat.mod_add_div v' d
  have h₃ := Nat.mod_lt v hd
  have h₄ := Nat.mod_lt v' hd
  have he : v%d + v'%d + d*(v/d+v'/d) = p*d := by
    rw [Nat.mul_add]
    omega
  have hlo : v/d+v'/d+1 ≤ p := by
    by_contra! hh
    have hx := Nat.mul_le_mul_left d (show p ≤ v/d+v'/d by omega)
    rw [Nat.mul_comm d p] at hx
    omega
  have hhi : p ≤ v/d+v'/d+1 := by
    by_contra! hh
    have hx := Nat.mul_le_mul_left d (show v/d+v'/d+2 ≤ p by omega)
    rw [Nat.mul_comm d p, Nat.mul_add] at hx
    omega
  exact le_antisymm hlo hhi

private theorem one_add_X_degree (n : ℕ) : ((1+X : Polynomial ℤ)^n).natDegree ≤ n := by
  have h : (1+X : Polynomial ℤ).natDegree ≤ 1 := (natDegree_add_le _ _).trans (by simp)
  simpa using natDegree_pow_le_of_le n h

private theorem reflect_one_add_X_pow (n : ℕ) :
    reflect n ((1+X : Polynomial ℤ)^n) = (1+X)^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, reflect_mul _ _ (one_add_X_degree n) (by
      simpa using one_add_X_degree 1), ih]
    have h : reflect 1 (1+X : Polynomial ℤ) = 1+X := by simp [add_comm]
    rw [h, ← pow_succ]

private theorem reflected_exponents {m p q q' : ℕ} (he : q+q'+1 = p) (hp : p ≤ 2*m) :
    2*m-1 = (p-1)+(2*m-p) ∧ q ≤ p-1 ∧ p-1-q = q' := by omega

private theorem path_numerator_reflect {a a' d m : ℕ} (ha : a.Coprime d)
    (hph : d ∣ a+a') (hda : d ≤ a) (hm0 : 0 < m) (hmd : m < d)
    (w : Bool × List Bool) (hw : w ∈ pathsWithOccupancy d m) :
    reflect (2*m-1) (pathNumerator a d w) = pathNumerator a' d w := by
  obtain ⟨hmem, hm⟩ := List.mem_filter.mp hw
  have hm' : occupancy (w.1 :: w.2) = m := by simpa using hm
  let p := switchCount w.1 w.2
  let q := pathHeight a d 0 w.1 w.2 / d
  let q' := pathHeight a' d 0 w.1 w.2 / d
  have he : q+q'+1 = p := complementary_path_quotients ha hph hda w.1 w.2
    (fullPaths_length (by omega) hmem) (by omega) (by omega)
  have hp : p ≤ 2*m := by
    have hh := endCount_switch w.1 w.2
    rw [hm'] at hh
    change _ + _ + p = _ at hh
    omega
  obtain ⟨hn, hqle, hqe⟩ := reflected_exponents he hp
  have hq : revAt (p-1) q = q' := (revAt_le hqle).trans hqe
  simp only [pathNumerator, hm']
  change reflect (2*m-1) ((2 : Polynomial ℤ)^p * X^q * (1+X)^(2*m-p)) =
    2^p * X^q' * (1+X)^(2*m-p)
  rw [hn, mul_assoc, ← show C ((2 : ℤ)^p) = (2 : Polynomial ℤ)^p by simp,
    reflect_C_mul, reflect_mul _ _ (by simpa using hqle) (one_add_X_degree _),
    reflect_monomial, hq, reflect_one_add_X_pow, ← mul_assoc]

/-- The phase-reflected band numerator is exactly the coefficient reversal
    in degree `2*m-1` for interior occupation. In particular this identifies
    the two B1 phases once the phase `+1` Jacobi identity is established. -/
theorem occupancy_band_phase_reflection {a a' d m : ℕ} (ha : a.Coprime d)
    (hph : d ∣ a+a') (hda : d ≤ a) (hm0 : 0 < m) (hmd : m < d) :
    reflect (2*m-1) (bandNumerator a d m) = bandNumerator a' d m := by
  have h (xs : List (Bool × List Bool)) (hx : ∀ w ∈ xs, w ∈ pathsWithOccupancy d m) :
      reflect (2*m-1) ((xs.map (pathNumerator a d)).sum) =
        (xs.map (pathNumerator a' d)).sum := by
    induction xs with
    | nil => simp
    | cons w xs ih =>
      rw [List.map_cons, List.sum_cons, reflect_add,
        path_numerator_reflect ha hph hda hm0 hmd w (hx w List.mem_cons_self),
        ih (fun y hy => hx y (List.mem_cons_of_mem _ hy))]
      rfl
  exact h _ (fun _ hw => hw)

#print axioms complementary_path_heights
#print axioms complementary_path_quotients
#print axioms occupancy_band_phase_reflection

end

end AIMath.Markov
