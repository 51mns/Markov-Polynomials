import PhaseReflection

namespace AIMath.Markov

open Polynomial

def rise (x y : Bool) : ℕ := if !x && y then 1 else 0

def rises (x : Bool) : List Bool → ℕ
  | [] => 0
  | y :: ys => rise x y + rises y ys

def lastOccupation (x : Bool) : List Bool → ℕ
  | [] => occupied x
  | y :: ys => lastOccupation y ys

def occupancyRuns (x : Bool) (xs : List Bool) : ℕ := occupied x + rises x xs

def endpointOccupancy (x : Bool) (xs : List Bool) : ℕ := occupied x + lastOccupation x xs

private theorem phase_one_residue {a d j : ℕ} (ha : a ≡ 1 [MOD d]) (hj : 0 < j) (hjd : j < d) :
    blockResidue a d j = d-j := by
  have hd : 0 < d := by omega
  have hd' : (0 : ℤ) < d := by exact_mod_cast hd
  have hh₁ := (block_residue_interior a d j hd hj.ne').1
  have hi : (a : ℤ) ≡ 1 [ZMOD (d : ℤ)] := by exact_mod_cast ha
  have hi' := (hi.neg.mul_right (j : ℤ)).symm
  have hr : (d : ℤ)-(j : ℤ) ≡ -(a : ℤ)*j [ZMOD (d : ℤ)] := by
    have hx : (d : ℤ)+(-(j : ℤ)) ≡ -(j : ℤ) [ZMOD (d : ℤ)] := Int.add_modEq_left
    exact hx.trans (by simpa using hi')
  have he : (-(a : ℤ)*j) % d = (d : ℤ)-j := by
    rw [← hr]
    exact Int.emod_eq_of_lt (by omega) (by omega)
  rw [he] at hh₁
  exact_mod_cast (show (blockResidue a d j : ℤ) = ((d-j : ℕ) : ℤ) by
    rw [Nat.cast_sub hjd.le]; exact hh₁)

private theorem phase_one_path {a d j : ℕ} (ha : a ≡ 1 [MOD d]) (x : Bool) (xs : List Bool)
    (hj : j+xs.length+1 = d) :
    pathHeight a d j x xs + d*lastOccupation x xs =
      d*rises x xs + j*occupied x + occupancy (x :: xs) := by
  induction xs generalizing j x with
  | nil =>
    simp at hj
    subst d
    simp [pathHeight, lastOccupation, rises, occupancy, Nat.add_mul]
  | cons y ys ih =>
    have hnext : j+1+ys.length+1 = d := by simp at hj; omega
    have hh := ih y hnext
    have hr := phase_one_residue ha (show 0 < j+1 by omega) (show j+1 < d by omega)
    have hs : switchHeight a d (j+1) x y + (j+1)*occupied y = d*rise x y + (j+1)*occupied x := by
      cases x <;> cases y <;> simp [switchHeight, hr, occupied, rise] <;> omega
    simp only [pathHeight, lastOccupation, rises, occupancy, Nat.mul_add, Nat.add_mul, one_mul] at hs hh ⊢
    omega

/-- A binary path's switches and occupied endpoints count both ends of
    each of its maximal occupied intervals. -/
theorem path_switches_and_runs (x : Bool) (xs : List Bool) :
    switchCount x xs + endpointOccupancy x xs = 2*occupancyRuns x xs := by
  induction xs generalizing x with
  | nil => simp [switchCount, endpointOccupancy, occupancyRuns, lastOccupation, rises, two_mul]
  | cons y ys ih =>
    have hh := ih y
    cases x <;> cases y <;>
      simp [switchCount, endpointOccupancy, occupancyRuns, lastOccupation, rises, rise, occupied] at hh ⊢ <;>
      omega

/-- In phase `+1`, with `m < d`, the quotient of the height is the number
    of occupied intervals minus the number of occupied endpoints. -/
theorem phase_one_quotient_runs {a d : ℕ} (ha : a ≡ 1 [MOD d]) (hda : d ≤ a)
    (x : Bool) (xs : List Bool) (hlen : xs.length+1 = d) (hm : occupancy (x :: xs) < d) :
    pathHeight a d 0 x xs / d + endpointOccupancy x xs = occupancyRuns x xs := by
  let v := pathHeight a d 0 x xs
  let m := occupancy (x :: xs)
  let e := lastOccupation x xs
  let r := rises x xs
  have hh : v+d*e = d*r+m := by
    have h := phase_one_path ha x xs (show 0+xs.length+1 = d by omega)
    simpa only [Nat.zero_mul, add_zero] using h
  have he : v%d = m := by
    have hv := path_height_modEq a d x xs (by omega) hda hlen
    change v ≡ a*m [MOD d] at hv
    have h := hv.trans (ha.mul_right m)
    change v%d = (1*m)%d at h
    simpa [Nat.mod_eq_of_lt hm, m] using h
  have h := Nat.mod_add_div v d
  rw [he] at h
  have hprod : d*(v/d+e) = d*r := by rw [Nat.mul_add]; omega
  have hrs := Nat.eq_of_mul_eq_mul_left (show 0 < d by omega) hprod
  change v/d+(occupied x+e) = occupied x+r
  omega

/-- In phase `+1`, all paths with the same occupation, run count and
    endpoint occupation give identical terms of the band numerator. -/
theorem phase_one_path_numerator {a d m : ℕ} (ha : a ≡ 1 [MOD d]) (hda : d ≤ a)
    (w : Bool × List Bool) (hw : w ∈ pathsWithOccupancy d m) (hm : m < d) :
    let r := occupancyRuns w.1 w.2
    let e := endpointOccupancy w.1 w.2
    pathNumerator a d w = 2^(2*r-e) * X^(r-e) * (1+X)^(2*m-(2*r-e)) := by
  obtain ⟨h₁, h₂⟩ := List.mem_filter.mp hw
  have hm' : occupancy (w.1 :: w.2) = m := by simpa using h₂
  have hlen := fullPaths_length (by omega) h₁
  have h := phase_one_quotient_runs ha hda w.1 w.2 hlen (hm' ▸ hm)
  have h' := path_switches_and_runs w.1 w.2
  have hp := Nat.eq_sub_of_add_eq h'
  have hv := Nat.eq_sub_of_add_eq h
  simp only [pathNumerator, hm', hp, hv]

#print axioms path_switches_and_runs
#print axioms phase_one_quotient_runs
#print axioms phase_one_path_numerator

end AIMath.Markov
