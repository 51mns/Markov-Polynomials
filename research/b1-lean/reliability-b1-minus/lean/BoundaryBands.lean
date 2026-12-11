import JacobiBandLC
import ZeroResidue

namespace AIMath.Markov

open Polynomial
open scoped PowerSeries

noncomputable section

theorem cast_bandSeries (a d m : ℕ) :
    PowerSeries.map (Int.castRingHom ℝ) (bandSeries a d m) =
      ((bandNumerator a d m).map (Int.castRingHom ℝ) : ℝ⟦X⟧) *
        (PowerSeries.invOneSubPow ℝ (2*m)).val := by
  unfold bandSeries
  rw [map_mul]
  congr 1
  · ext n
    rw [PowerSeries.coeff_map, Polynomial.coeff_coe, Polynomial.coeff_coe, Polynomial.coeff_map]
  · generalize 2*m = k
    cases k with
    | zero => simp [PowerSeries.invOneSubPow_zero]
    | succ k =>
      ext n
      simp [PowerSeries.invOneSubPow_val_succ_eq_mk_add_choose, PowerSeries.coeff_map]

/-- The integer band coefficients satisfy the same strict inequality. -/
theorem integer_band_strictLC {a d m : ℕ} (hm : 0 < m) (hmd : m < d) (hda : d ≤ a)
    (ha : a ≡ 1 [MOD d] ∨ a ≡ d-1 [MOD d]) (n : ℕ) :
    PowerSeries.coeff n (bandSeries a d m) * PowerSeries.coeff (n+2) (bandSeries a d m) <
      (PowerSeries.coeff (n+1) (bandSeries a d m))^2 := by
  let v := d-m
  have hmv : m+v = d := by omega
  have e := jacobi_band_strictLC hm (show 0 < v by omega) (hmv ▸ hda) (hmv ▸ ha) n
  dsimp only at e
  rw [hmv, ← cast_bandSeries] at e
  simp only [PowerSeries.coeff_map] at e
  change ((PowerSeries.coeff n (bandSeries a d m) : ℤ) : ℝ) *
    ((PowerSeries.coeff (n+2) (bandSeries a d m) : ℤ) : ℝ) <
    (((PowerSeries.coeff (n+1) (bandSeries a d m) : ℤ) : ℝ))^2 at e
  exact_mod_cast e

private theorem filter_unoccupied (n : ℕ) :
    (allTails n).filter (fun xs => occupancy xs = 0) = [List.replicate n false] := by
  induction n with
  | zero => simp [allTails, occupancy]
  | succ n ih =>
    simpa [allTails, List.filter_append, List.filter_map, Function.comp_def, occupancy, occupied,
      List.replicate_succ] using congrArg (List.map (false :: ·)) ih

private theorem filter_occupied (n : ℕ) :
    (allTails n).filter (fun xs => occupancy xs = n) = [List.replicate n true] := by
  induction n with
  | zero => simp [allTails, occupancy]
  | succ n ih =>
    have hnone : (allTails n).filter (fun xs => occupancy xs = n+1) = [] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro xs h
      obtain ⟨hm, he⟩ := List.mem_filter.mp h
      have hlen := (same_count_length true xs).trans (all_tails_exact hm)
      have eqOcc : ∀ ys : List Bool, sameCount true ys = occupancy ys := by
        intro ys
        induction ys with
        | nil => rfl
        | cons y ys hy => cases y <;> simp [sameCount, occupancy, occupied, hy]
      rw [eqOcc] at hlen
      have he' : occupancy xs = n+1 := of_decide_eq_true he
      omega
    simp [allTails, List.filter_append, List.filter_map, Function.comp_def, occupancy, occupied,
      show ∀ k : ℕ, 1+k = n+1 ↔ k=n by omega, List.replicate_succ, ih, hnone]

private theorem zero_occupancy_paths (d : ℕ) :
    pathsWithOccupancy d 0 = [(false, List.replicate (d-1) false)] := by
  simp [pathsWithOccupancy, fullPaths, List.filter_append, List.filter_map, Function.comp_def,
    occupancy, occupied, filter_unoccupied]

private theorem full_occupancy_paths {d : ℕ} (hd : 0 < d) :
    pathsWithOccupancy d d = [(true, List.replicate (d-1) true)] := by
  have he : ∀ k : ℕ, 1+k = d ↔ k = d-1 := by omega
  have hnone : (allTails (d-1)).filter (fun xs => occupancy xs = d) = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro xs h
    obtain ⟨hm, he⟩ := List.mem_filter.mp h
    have hmem : (false, xs) ∈ fullPaths d := by
      simp [fullPaths, hm]
    have hlen := fullPaths_length hd hmem
    have hle : ∀ ys : List Bool, occupancy ys ≤ ys.length := by
      intro ys
      induction ys with
      | nil => decide
      | cons y ys hy => cases y <;> simp [occupancy, occupied] <;> omega
    have he' : occupancy xs = d := of_decide_eq_true he
    have := hle xs
    simp only at hlen
    omega
  simp [pathsWithOccupancy, fullPaths, List.filter_append, List.filter_map, Function.comp_def,
    occupancy, occupied, he, filter_occupied, hnone]

private theorem constant_path_stats (a d j n : ℕ) (x : Bool) :
    switchCount x (List.replicate n x) = 0 ∧ pathHeight a d j x (List.replicate n x) = 0 ∧
      occupancy (List.replicate n x) = n*occupied x := by
  induction n generalizing j with
  | zero => simp [switchCount, pathHeight, occupancy]
  | succ n ih =>
    have h := ih (j+1)
    cases x <;> simp [List.replicate_succ, switchCount, pathHeight, switchHeight,
      occupancy, occupied, h.1, h.2.1, h.2.2, Nat.add_comm]

/-- The two residue-zero occupations are the two constant paths. -/
theorem zero_and_full_band_numerators (a d : ℕ) (hd : 0 < d) :
    bandNumerator a d 0 = 1 ∧ bandNumerator a d d = (1+X)^(2*d) := by
  have hf := constant_path_stats a d 0 (d-1) false
  have ht := constant_path_stats a d 0 (d-1) true
  constructor
  · simp [bandNumerator, zero_occupancy_paths, pathNumerator, occupancy, occupied, hf.1, hf.2.1, hf.2.2]
  · have h : 1+(d-1) = d := by omega
    simp [bandNumerator, full_occupancy_paths hd, pathNumerator, occupancy, occupied,
      ht.1, ht.2.1, ht.2.2, h]

theorem christoffel_coeff_eq_full_band {a b : ℕ} (hab : a.Coprime b) (hlt : a < b)
    (h₂ : b < a+a) (p : ℕ × ℕ) (hpos : 0 < heightUV a b p) (hsmall : heightUV a b p < a)
    (hres : (heightUV a b p).toNat % (b-a) = 0) :
    cohnUV (christoffelInternal a b) p =
      PowerSeries.coeff ((heightUV a b p).toNat/(b-a)) (bandSeries a (b-a) (b-a)) := by
  let h := (heightUV a b p).toNat
  let d := b-a
  change h%d = 0 at hres
  have hd : 0 < d := by omega
  have hdv : d ≤ h := Nat.le_of_dvd (by omega) (Nat.dvd_of_mod_eq_zero hres)
  have hq : 0 < h/d := Nat.div_pos hdv hd
  have had : a.Coprime d := by
    apply Nat.coprime_add_self_right.mp
    have hb : d+a = b := by dsimp [d]; omega
    simpa only [hb] using hab
  have hz : PowerSeries.coeff (h/d) (bandSeries a d 0) = 0 := by
    simp [bandSeries, (zero_and_full_band_numerators a d hd).1,
      PowerSeries.invOneSubPow_zero, PowerSeries.coeff_one, hq.ne']
  rw [christoffel_coeff_eq_band_series hab hlt h₂ p hpos hsmall,
    Finset.sum_eq_single_of_mem d (Finset.mem_range.mpr (Nat.lt_succ_self d))]
  · change (if (a*d)%d = h%d then _ else _) = _
    simp [hres]
    rfl
  · intro m hm hne
    have hmle := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    split_ifs with he
    · change (a*m)%d = h%d at he
      have hmodeq : a*m ≡ a*0 [MOD d] := by simpa [hres, Nat.ModEq] using he
      rcases occupancy_residue_injective had hmle (Nat.zero_le d) hmodeq with h₀ | h₀ | h₀
      · subst m
        exact hz
      · omega
      · omega
    · rfl

theorem integer_full_band_strictLC (a d n : ℕ) (hd : 0 < d) :
    PowerSeries.coeff n (bandSeries a d d) * PowerSeries.coeff (n+2) (bandSeries a d d) <
      (PowerSeries.coeff (n+1) (bandSeries a d d))^2 := by
  have he : PowerSeries.map (Int.castRingHom ℝ) (bandSeries a d d) = zeroResidueSeries d := by
    rw [cast_bandSeries, (zero_and_full_band_numerators a d hd).2]
    simp [zeroResidueSeries]
  have h := zero_residue_series_strictLC d hd n
  rw [← he] at h
  simp only [PowerSeries.coeff_map] at h
  change ((PowerSeries.coeff n (bandSeries a d d) : ℤ) : ℝ) *
    ((PowerSeries.coeff (n+2) (bandSeries a d d) : ℤ) : ℝ) <
    (((PowerSeries.coeff (n+1) (bandSeries a d d) : ℤ) : ℝ))^2 at h
  exact_mod_cast h

/-- Each nonzero residue fixes one interior occupation in either Jacobi phase. -/
theorem occupation_of_residue {a d s : ℕ} (hs : 0 < s) (hsd : s < d)
    (ha : a ≡ 1 [MOD d] ∨ a ≡ d-1 [MOD d]) :
    ∃ m, 0 < m ∧ m < d ∧ (a*m)%d = s := by
  rcases ha with ha | ha
  · refine ⟨s, hs, hsd, ?_⟩
    have h := ha.mul_right s
    simpa [Nat.ModEq, Nat.mod_eq_of_lt hsd] using h
  · refine ⟨d-s, by omega, by omega, ?_⟩
    have he : a*(d-s) ≡ (d-1)*(d-s) [MOD d] := ha.mul_right _
    have hdvd : (d : ℤ) ∣ (s : ℤ) - (d-1 : ℕ)*(d-s : ℕ) := by
      refine ⟨(s : ℤ)+1-d, ?_⟩
      rw [Nat.cast_sub (show 1 ≤ d by omega), Nat.cast_sub hsd.le]
      push_cast
      ring
    have h : (d-1)*(d-s) ≡ s [MOD d] := by
      apply Int.natCast_modEq_iff.mp
      apply Int.modEq_iff_dvd.mpr
      push_cast
      exact hdvd
    simpa [Nat.ModEq, Nat.mod_eq_of_lt hsd] using he.trans h

/-- A strict diagonal minor of the actual two-variable Cohn coefficients.
    The three heights are positive and lie below the first cutoff. -/
theorem diagonal_minor_inside_strip {a b i j : ℕ} (hab : a.Coprime b) (hlt : a < b)
    (h₂ : b < a+a) (hj : 2 ≤ j)
    (ha : a ≡ 1 [MOD (b-a)] ∨ a ≡ (b-a)-1 [MOD (b-a)])
    (hpos : 0 < heightUV a b (i,j)) (hsmall : heightUV a b (i+2,j-2) < a) :
    cohnUV (christoffelInternal a b) (i,j) * cohnUV (christoffelInternal a b) (i+2,j-2) <
      (cohnUV (christoffelInternal a b) (i+1,j-1))^2 := by
  let d := b-a
  let h := (heightUV a b (i,j)).toNat
  have hd : 0 < d := by omega
  have e₁ : heightUV a b (i+1,j-1) = heightUV a b (i,j)+d := by
    simp only [heightUV, d, Nat.cast_add, Nat.cast_one, Nat.cast_sub hlt.le,
      Nat.cast_sub (show 1 ≤ j by omega)]
    ring
  have e₂ : heightUV a b (i+2,j-2) = heightUV a b (i,j)+2*d := by
    simp only [heightUV, d, Nat.cast_add, Nat.cast_ofNat, Nat.cast_sub hlt.le, Nat.cast_sub hj]
    ring
  have e₁' : (heightUV a b (i+1,j-1)).toNat = h+d := by omega
  have e₂' : (heightUV a b (i+2,j-2)).toNat = h+d*2 := by omega
  have d₁ : (h+d)/d = h/d+1 := by rw [Nat.add_div_right _ hd]
  have d₂ : (h+d*2)/d = h/d+2 := Nat.add_mul_div_left _ _ hd
  let s := h%d
  by_cases hs : s = 0
  · have hres₁ : (heightUV a b (i+1,j-1)).toNat%d = 0 := by
      simpa [e₁'] using hs
    have hres₂ : (heightUV a b (i+2,j-2)).toNat%d = 0 := by
      simpa [e₂', Nat.add_mul_mod_self_left] using hs
    rw [christoffel_coeff_eq_full_band hab hlt h₂ (i,j) hpos (by omega) hs,
      christoffel_coeff_eq_full_band hab hlt h₂ (i+1,j-1) (by omega) (by omega) hres₁,
      christoffel_coeff_eq_full_band hab hlt h₂ (i+2,j-2) (by omega) hsmall hres₂,
      e₁', e₂', d₁, d₂]
    exact integer_full_band_strictLC a d (h/d) hd
  · obtain ⟨m, hm, hmd, hmod⟩ := occupation_of_residue (Nat.pos_of_ne_zero hs)
      (Nat.mod_lt h hd) ha
    have hm₁ : (a*m)%d = (heightUV a b (i+1,j-1)).toNat%d := by
      simpa [e₁'] using hmod
    have hm₂ : (a*m)%d = (heightUV a b (i+2,j-2)).toNat%d := by
      simpa [e₂', Nat.add_mul_mod_self_left] using hmod
    rw [christoffel_coeff_eq_single_band hab hlt h₂ (i,j) hpos (by omega) hm hmd hmod,
      christoffel_coeff_eq_single_band hab hlt h₂ (i+1,j-1) (by omega) (by omega) hm hmd hm₁,
      christoffel_coeff_eq_single_band hab hlt h₂ (i+2,j-2) (by omega) hsmall hm hmd hm₂,
      e₁', e₂', d₁, d₂]
    exact integer_band_strictLC hm hmd (by omega) ha (h/d)

#print axioms integer_band_strictLC
#print axioms zero_and_full_band_numerators
#print axioms christoffel_coeff_eq_full_band
#print axioms integer_full_band_strictLC
#print axioms diagonal_minor_inside_strip

end

end AIMath.Markov
