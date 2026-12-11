import OccupancyPaths

namespace AIMath.Markov

open Polynomial

noncomputable section

def fullPaths (d : ℕ) : List (Bool × List Bool) :=
  (allTails (d-1)).map (true, ·) ++ (allTails (d-1)).map (false, ·)

def pathsWithOccupancy (d m : ℕ) : List (Bool × List Bool) :=
  (fullPaths d).filter (fun w => occupancy (w.1 :: w.2) = m)

def fullPathWeight (a d : ℕ) (w : Bool × List Bool) : Polynomial ℤ :=
  stateWeight a d w.1 * pathWeight a d 0 w.1 w.2

def pathNumerator (a d : ℕ) (w : Bool × List Bool) : Polynomial ℤ :=
  let p := switchCount w.1 w.2
  let m := occupancy (w.1 :: w.2)
  2^p * X^(pathHeight a d 0 w.1 w.2 / d) * (1+X)^(2*m-p)

def bandNumerator (a d m : ℕ) : Polynomial ℤ :=
  ((pathsWithOccupancy d m).map (pathNumerator a d)).sum

private theorem allTails_length {n : ℕ} {xs : List Bool} (h : xs ∈ allTails n) : xs.length = n := by
  induction n generalizing xs with
  | zero => simpa [allTails] using h
  | succ n ih =>
    rw [allTails, List.mem_append] at h
    rcases h with h | h <;> obtain ⟨ys, hy, rfl⟩ := List.mem_map.mp h <;> simp [ih hy]

theorem fullPaths_length {d : ℕ} {w : Bool × List Bool} (hd : 0 < d)
    (hw : w ∈ fullPaths d) : w.2.length+1 = d := by
  rw [fullPaths, List.mem_append] at hw
  rcases hw with hw | hw <;> obtain ⟨xs, hx, rfl⟩ := List.mem_map.mp hw <;>
    simpa [allTails_length hx] using Nat.sub_add_cancel hd

private theorem path_numerator_substitute (a d m : ℕ) (w : Bool × List Bool)
    (hd : 0 < d) (hda : d ≤ a) (hw : w ∈ pathsWithOccupancy d m) (hc : c ≤ d*a) :
    cutoffMap ℤ c (fullPathWeight a d w) =
      cutoffMap ℤ c (X^((a*m)%d) * (pathNumerator a d w).comp (X^d) *
        geometricKernel a d^(2*m)) := by
  obtain ⟨hmem, hm⟩ := List.mem_filter.mp hw
  have hm' : occupancy (w.1 :: w.2) = m := by simpa using hm
  have hh := path_height_modEq a d w.1 w.2 hd hda (fullPaths_length hd hmem)
  rw [hm'] at hh
  have hmod : pathHeight a d 0 w.1 w.2 % d = (a*m)%d := hh
  have hv : (a*m)%d + d*(pathHeight a d 0 w.1 w.2 / d) = pathHeight a d 0 w.1 w.2 := by
    rw [← hmod, Nat.mod_add_div]
  rw [fullPathWeight, occupied_path_common_kernel_at a d 0 c w.1 w.2 hc]
  dsimp only [pathNumerator]
  simp only [hm', Polynomial.mul_comp, Polynomial.pow_comp, Polynomial.add_comp, Polynomial.one_comp,
    Polynomial.X_comp, Polynomial.ofNat_comp, ← pow_mul, ← mul_assoc]
  congr 1
  have hv' : (X : Polynomial ℤ)^((a*m)%d) * X^(d*(pathHeight a d 0 w.1 w.2/d)) =
      X^pathHeight a d 0 w.1 w.2 := by rw [← pow_add, hv]
  rw [← hv']
  ring

private theorem map_list_weight {R S α : Type*} [Semiring R] [Semiring S] (φ : R →+* S)
    (xs : List α) (f : α → R) : φ ((xs.map f).sum) = (xs.map (fun x => φ (f x))).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [ih]

private theorem factor_weight_sum {α : Type*} (xs : List α) (z g x : Polynomial ℤ)
    (f : α → Polynomial ℤ) :
    (xs.map (fun w => z * (f w).comp x * g)).sum = z * ((xs.map f).sum).comp x * g := by
  induction xs with
  | nil => simp
  | cons w xs ih => simp [ih, add_comp, mul_add, add_mul]

/-- The exact fixed-occupation contribution in the quotient equals the
    geometric representative of `X^s G_m(X^d)/(1-X^d)^(2m)`. -/
theorem occupancy_band_quotient_at (a d m c : ℕ) (hd : 0 < d) (hda : d ≤ a) (hc : c ≤ d*a) :
    cutoffMap ℤ c (((pathsWithOccupancy d m).map (fullPathWeight a d)).sum) =
      cutoffMap ℤ c (X^((a*m)%d) * (bandNumerator a d m).comp (X^d) *
        geometricKernel a d^(2*m)) := by
  rw [bandNumerator, ← factor_weight_sum, map_list_weight, map_list_weight]
  apply congrArg List.sum
  apply List.map_congr_left
  intro w hw
  exact path_numerator_substitute a d m w hd hda hw hc

theorem occupancy_band_quotient (a d m : ℕ) (hd : 0 < d) (hda : d ≤ a) :
    cutoffMap ℤ a (((pathsWithOccupancy d m).map (fullPathWeight a d)).sum) =
      cutoffMap ℤ a (X^((a*m)%d) * (bandNumerator a d m).comp (X^d) *
        geometricKernel a d^(2*m)) :=
  occupancy_band_quotient_at a d m a hd hda (by
    simpa using Nat.mul_le_mul_right a (show 1 ≤ d by omega))

private theorem occupancy_le_length (xs : List Bool) : occupancy xs ≤ xs.length := by
  induction xs with
  | nil => simp [occupancy]
  | cons x xs ih => cases x <;> simp [occupancy, occupied] <;> omega

theorem sum_by_key {α S : Type*} [AddCommMonoid S] (key : α → ℕ) (f : α → S)
    (xs : List α) (d : ℕ) (h : ∀ x ∈ xs, key x ≤ d) :
    (xs.map f).sum = ∑ m ∈ Finset.range (d+1), ((xs.filter (fun x => key x = m)).map f).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have hx := h x List.mem_cons_self
    rw [List.map_cons, List.sum_cons, ih (fun y hy => h y (List.mem_cons_of_mem _ hy))]
    calc
      _ = ∑ m ∈ Finset.range (d+1), ((if m = key x then f x else 0) +
          ((xs.filter fun y => key y = m).map f).sum) := by
        rw [Finset.sum_add_distrib]
        simp [Finset.mem_range.mpr (show key x < d+1 by omega)]
      _ = _ := by
        apply Finset.sum_congr rfl
        intro m _
        by_cases hm : m = key x
        · simp [hm]
        · simp [hm, Ne.symm hm]

private theorem stripPathSum_full (a d : ℕ) :
    stripPathSum a d = ((fullPaths d).map (fullPathWeight a d)).sum := by
  have ht := factor_weight_sum (allTails (d-1)) (stateWeight a d true) 1 X (pathWeight a d 0 true)
  have hf := factor_weight_sum (allTails (d-1)) (stateWeight a d false) 1 X (pathWeight a d 0 false)
  simp only [comp_X, mul_one] at ht hf
  simp only [fullPaths, List.map_append, List.sum_append, List.map_map, Function.comp_def,
    fullPathWeight, stripPathSum, pathSum, ht, hf]

def fullBand (a d : ℕ) : Polynomial ℤ :=
  ∑ m ∈ Finset.range (d+1), X^((a*m)%d) * (bandNumerator a d m).comp (X^d) *
    geometricKernel a d^(2*m)

/-- The full transfer partitions into the occupations `0, …, d`, with the
    exponent residue and power of the geometric denominator explicit. -/
theorem strip_eq_occupancy_bands_at (a d c : ℕ) (hd : 0 < d) (hda : d ≤ a) (hc : c ≤ d*a) :
    cutoffMap ℤ c (stripPathSum a d) = cutoffMap ℤ c (fullBand a d) := by
  rw [stripPathSum_full, sum_by_key (fun w => occupancy (w.1 :: w.2)) _ _ d, fullBand]
  · rw [map_sum, map_sum]
    exact Finset.sum_congr rfl (fun m _ => occupancy_band_quotient_at a d m c hd hda hc)
  · intro w hw
    exact (occupancy_le_length _).trans (by simpa using (fullPaths_length hd hw).le)

theorem strip_eq_occupancy_bands (a d : ℕ) (hd : 0 < d) (hda : d ≤ a) :
    cutoffMap ℤ a (stripPathSum a d) = cutoffMap ℤ a (fullBand a d) :=
  strip_eq_occupancy_bands_at a d a hd hda (by
    simpa using Nat.mul_le_mul_right a (show 1 ≤ d by omega))

/-- The common rational-kernel decomposition computes every positive
    height below the cutoff in the original mechanical transfer. -/
theorem christoffel_coeff_eq_occupancy_bands {a b : ℕ} (hab : a.Coprime b) (hlt : a < b)
    (h₂ : b < a+a) (p : ℕ × ℕ) (hpos : 0 < heightUV a b p) (hsmall : heightUV a b p < a) :
    cohnUV (christoffelInternal a b) p = (fullBand a (b-a)).coeff (heightUV a b p).toNat := by
  rw [christoffel_coeff_eq_paths hab hlt h₂ p hpos hsmall]
  have hk : (heightUV a b p).toNat < a := by omega
  exact coeff_eq_of_cutoff_eq hk (strip_eq_occupancy_bands a (b-a) (by omega) (by omega))

#print axioms occupancy_band_quotient
#print axioms strip_eq_occupancy_bands
#print axioms christoffel_coeff_eq_occupancy_bands

end

end AIMath.Markov
