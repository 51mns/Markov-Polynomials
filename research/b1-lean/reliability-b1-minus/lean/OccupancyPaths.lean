import OccupancyResidue

namespace AIMath.Markov

open Polynomial

noncomputable section

def stateIndex (x : Bool) : Fin 2 := if x then 0 else 1

def switchCount (x : Bool) : List Bool → ℕ
  | [] => 0
  | y :: ys => (if x = y then 0 else 1) + switchCount y ys

def endCount (x : Bool) : List Bool → ℕ
  | [] => occupied x
  | y :: ys => 2 * (if x && y then 1 else 0) + endCount y ys

def stateWeight (a d : ℕ) (x : Bool) : Polynomial ℤ := stripK a d ^ occupied x

def transitionWeight (a d j : ℕ) (x y : Bool) : Polynomial ℤ :=
  match x, y with
  | true, true => stripK a d ^ 2
  | false, false => 1
  | _, _ => stripE a d * X^(switchHeight a d j x y)

def pathWeight (a d j : ℕ) (x : Bool) : List Bool → Polynomial ℤ
  | [] => stateWeight a d x
  | y :: ys => transitionWeight a d (j+1) x y * pathWeight a d (j+1) y ys

theorem endCount_switch (x : Bool) (xs : List Bool) :
    occupied x + endCount x xs + switchCount x xs = 2 * occupancy (x :: xs) := by
  induction xs generalizing x with
  | nil => simp [endCount, switchCount, occupancy]; omega
  | cons y ys ih =>
    have hh := ih y
    cases x <;> cases y <;>
      simp only [endCount, switchCount, occupancy, occupied, Bool.false_and, Bool.true_and,
        if_true, if_false, Bool.false_eq_true, Bool.true_eq_false] at hh ⊢ <;> omega

private theorem pathWeight_factored (a d j : ℕ) (x : Bool) (xs : List Bool) :
    pathWeight a d j x xs =
      stripK a d ^ endCount x xs * stripE a d ^ switchCount x xs * X^pathHeight a d j x xs := by
  induction xs generalizing x j with
  | nil => simp [pathWeight, stateWeight, endCount, switchCount, pathHeight]
  | cons y ys ih =>
    simp only [pathWeight, ih, endCount, switchCount, pathHeight, pow_add]
    cases x <;> cases y <;>
      simp [transitionWeight, switchHeight, stripK] <;> ring

/-- For a complete path with occupation `m` and switch count `p`, the factors
    are `K^(2m-p) E^p X^V`, including both boundary weights. -/
theorem occupied_path_weight (a d j : ℕ) (x : Bool) (xs : List Bool) :
    stateWeight a d x * pathWeight a d j x xs =
      stripK a d ^ (2 * occupancy (x :: xs) - switchCount x xs) *
        stripE a d ^ switchCount x xs * X^pathHeight a d j x xs := by
  have hc := endCount_switch x xs
  rw [show 2*occupancy (x :: xs)-switchCount x xs = occupied x+endCount x xs by omega,
    stateWeight, pathWeight_factored, pow_add]
  ring

def allTails : ℕ → List (List Bool)
  | 0 => [[]]
  | n+1 => (allTails n).map (true :: ·) ++ (allTails n).map (false :: ·)

def pathSum (a d j : ℕ) (x : Bool) (n : ℕ) : Polynomial ℤ :=
  ((allTails n).map (pathWeight a d j x)).sum

private theorem sum_map_mul {α : Type*} (p : Polynomial ℤ) (f : α → Polynomial ℤ) (xs : List α) :
    (xs.map (fun x => p * f x)).sum = p * (xs.map f).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [ih, mul_add]

private theorem pathSum_succ (a d j : ℕ) (x : Bool) (n : ℕ) :
    pathSum a d j x (n+1) =
      transitionWeight a d (j+1) x true * pathSum a d (j+1) true n +
      transitionWeight a d (j+1) x false * pathSum a d (j+1) false n := by
  simp only [pathSum, allTails, List.map_append, List.sum_append, List.map_map, Function.comp_def,
    pathWeight, sum_map_mul]

private theorem stateWeight_index (a d : ℕ) (x : Bool) :
    stripRight a d (stateIndex x) 0 = stateWeight a d x := by
  cases x <;> simp [stateIndex, stripRight, stateWeight, occupied]

private theorem transition_mapped (a d j c : ℕ) (x y : Bool) (hd : 0 < d) (hc : c ≤ d*a) :
    cutoffMap ℤ c ((residueUpper a d j * residueLower a d j) (stateIndex x) (stateIndex y)) =
      cutoffMap ℤ c (transitionWeight a d j x y) := by
  have h := residue_step_at a d j c hd hc
  have he := congrArg (fun M => M (stateIndex x) (stateIndex y)) h
  cases x <;> cases y <;>
    simpa only [RingHom.mapMatrix_apply, Matrix.map_apply, stateIndex, if_true, if_false,
      Bool.false_eq_true, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      Matrix.of_apply, transitionWeight, switchHeight] using he

private theorem pathSum_mapped (a d j n c : ℕ) (x : Bool) (hd : 0 < d) (hc : c ≤ d*a) :
    cutoffMap ℤ c (pathSum a d j x n) =
      cutoffMap ℤ c ((residueCore a d (j+1) n * stripRight a d) (stateIndex x) 0) := by
  induction n generalizing j x with
  | zero => simp [pathSum, allTails, residueCore, pathWeight, stateWeight_index]
  | succ n ih =>
    rw [pathSum_succ, residueCore, mul_assoc, Matrix.mul_apply, Fin.sum_univ_two]
    simp only [map_add, map_mul, ih]
    rw [show (0 : Fin 2) = stateIndex true by rfl, show (1 : Fin 2) = stateIndex false by rfl]
    rw [transition_mapped a d _ c _ _ hd hc, transition_mapped a d _ c _ _ hd hc]

def stripPathSum (a d : ℕ) : Polynomial ℤ :=
  stateWeight a d true * pathSum a d 0 true (d-1) +
  stateWeight a d false * pathSum a d 0 false (d-1)

/-- An exhaustive sum over binary state paths computes the full projected
    coefficient, with the precise boundary weights retained. -/
theorem residueStrip_eq_paths_at (a d c : ℕ) (hd : 0 < d) (hc : c ≤ d*a) :
    cutoffMap ℤ c (residueStrip a d) = cutoffMap ℤ c (stripPathSum a d) := by
  unfold residueStrip stripPathSum
  rw [mul_assoc, Matrix.mul_apply, Fin.sum_univ_two]
  simp only [map_add, map_mul, pathSum_mapped a d _ _ c _ hd hc]
  simp [stripLeft, stateWeight, occupied, stateIndex]

theorem residueStrip_eq_paths (a d : ℕ) (hd : 0 < d) :
    cutoffMap ℤ a (residueStrip a d) = cutoffMap ℤ a (stripPathSum a d) :=
  residueStrip_eq_paths_at a d a hd (by
    simpa using Nat.mul_le_mul_right a (show 1 ≤ d by omega))

/-- The half-open strip coefficient of the Cohn transfer is given by the
    exhaustive weighted state sum. -/
theorem christoffel_coeff_eq_paths {a b : ℕ} (hab : a.Coprime b) (hlt : a < b)
    (h₂ : b < a+a) (p : ℕ × ℕ) (hpos : 0 < heightUV a b p) (hsmall : heightUV a b p < a) :
    cohnUV (christoffelInternal a b) p = (stripPathSum a (b-a)).coeff (heightUV a b p).toNat := by
  rw [christoffel_coeff_eq_residue_strip hab hlt h₂ p hpos hsmall]
  have hk : (heightUV a b p).toNat < a := by omega
  exact coeff_eq_of_cutoff_eq hk (residueStrip_eq_paths a (b-a) (by omega))

private theorem geometric_K {R : Type*} [CommRing R] (g t : R) (h : g*(1-t) = 1) :
    1 + 2*g*t = g*(1+t) := by
  linear_combination -h

private theorem map_stripK (a d c : ℕ) (hc : c ≤ d*a) :
    cutoffMap ℤ c (stripK a d) = cutoffMap ℤ c (geometricKernel a d * (1+X^d)) := by
  have h := geometricKernel_inverse_at a d c hc
  rw [map_mul, map_sub, map_one] at h
  simpa only [stripK, stripE, map_add, map_mul, map_ofNat, map_one] using geometric_K _ _ h

/-- Every path in the occupation `m` sum has the same kernel, representing
    the denominator `(1-X^d)^(2m)` of the rational function. -/
theorem occupied_path_common_kernel_at (a d j c : ℕ) (x : Bool) (xs : List Bool) (hc : c ≤ d*a) :
    let m := occupancy (x :: xs)
    let p := switchCount x xs
    let v := pathHeight a d j x xs
    cutoffMap ℤ c (stateWeight a d x * pathWeight a d j x xs) =
      cutoffMap ℤ c ((2^p * X^v * (1+X^d)^(2*m-p)) * geometricKernel a d^(2*m)) := by
  let m := occupancy (x :: xs)
  let p := switchCount x xs
  let v := pathHeight a d j x xs
  have hp : p ≤ 2*m := by have h := endCount_switch x xs; dsimp [p, m]; omega
  rw [occupied_path_weight]
  change cutoffMap ℤ c (stripK a d ^ (2*m-p) * stripE a d^p * X^v) =
    cutoffMap ℤ c ((2^p * X^v * (1+X^d)^(2*m-p)) * geometricKernel a d^(2*m))
  simp only [map_mul, map_pow, map_stripK a d c hc, stripE, map_ofNat]
  have hn : 2*m = (2*m-p)+p := by omega
  have he : cutoffMap ℤ c (geometricKernel a d)^(2*m) =
      cutoffMap ℤ c (geometricKernel a d)^(2*m-p) * cutoffMap ℤ c (geometricKernel a d)^p := by
    rw [← pow_add, ← hn]
  rw [he]
  simp only [mul_pow]
  ring

theorem occupied_path_common_kernel (a d j : ℕ) (x : Bool) (xs : List Bool) (hd : 0 < d) :
    let m := occupancy (x :: xs)
    let p := switchCount x xs
    let v := pathHeight a d j x xs
    cutoffMap ℤ a (stateWeight a d x * pathWeight a d j x xs) =
      cutoffMap ℤ a ((2^p * X^v * (1+X^d)^(2*m-p)) * geometricKernel a d^(2*m)) :=
  occupied_path_common_kernel_at a d j a x xs (by
    simpa using Nat.mul_le_mul_right a (show 1 ≤ d by omega))

#print axioms occupied_path_weight
#print axioms residueStrip_eq_paths
#print axioms christoffel_coeff_eq_paths
#print axioms occupied_path_common_kernel

end

end AIMath.Markov
