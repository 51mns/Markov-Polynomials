import PathCounting

namespace AIMath.Markov

open Polynomial

noncomputable section

def initialTails (d m : ℕ) (x : Bool) : List (List Bool) :=
  (allTails (d-1)).filter (fun xs => occupancy (x :: xs) = m)

def sameQuota (m v : ℕ) (x : Bool) : ℕ := if x then m-1 else v-1

def otherQuota (m v : ℕ) (x : Bool) : ℕ := if x then v else m

def startExponent (x : Bool) (p : ℕ) : ℕ :=
  if x then p-(1+p/2) else p-(p+1)/2

def switchWeight (m p e : ℕ) : ℤ[X] :=
  2^p * X^e * (1+X)^(2*m-p)

private theorem same_count_true (xs : List Bool) : sameCount true xs = occupancy xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [sameCount, occupancy, occupied, ih]

private theorem rises_from_switches (x : Bool) (xs : List Bool) :
    rises x xs = if x then switchCount x xs/2 else (switchCount x xs+1)/2 := by
  induction xs generalizing x with
  | nil => cases x <;> rfl
  | cons y ys ih =>
    have h := ih y
    cases x <;> cases y <;> simp [rises, rise, switchCount] at h ⊢ <;> omega

private theorem runs_weight_eq_switch_weight {a d m : ℕ} (ha : a ≡ 1 [MOD d]) (hda : d ≤ a)
    {x : Bool} {xs : List Bool} (hw : (x,xs) ∈ pathsWithOccupancy d m) (hm : m < d) :
    pathNumerator a d (x,xs) = switchWeight m (switchCount x xs) (startExponent x (switchCount x xs)) := by
  have h₁ := phase_one_path_numerator ha hda (x,xs) hw hm
  have h₂ := path_switches_and_runs x xs
  have h₃ := rises_from_switches x xs
  dsimp [Prod.fst, Prod.snd] at h₁
  change pathNumerator a d (x,xs) = _
  rw [switchWeight, h₁]
  have hp : 2 * occupancyRuns x xs - endpointOccupancy x xs = switchCount x xs := by omega
  have he : occupancyRuns x xs - endpointOccupancy x xs = startExponent x (switchCount x xs) := by
    have hr : occupancyRuns x xs = occupied x + rises x xs := rfl
    cases x <;> simp [startExponent, occupied] at h₃ hr ⊢ <;> omega
  rw [hp, he]

private theorem filtered_tails_eq_class (m v p : ℕ) (x : Bool) (hm : 0 < m) (hv : 0 < v) :
    (initialTails (m+v) m x).filter (fun xs => switchCount x xs = p) =
      tailClass (m+v-1) x (sameQuota m v x) (otherQuota m v x) p := by
  rw [initialTails, List.filter_filter, tailClass]
  apply List.filter_congr
  intro xs hx
  have hl := all_tails_exact hx
  have h := same_count_length x xs
  have he := same_count_true xs
  cases x <;> simp [sameQuota, otherQuota, occupancy, occupied] at h ⊢ <;>
    apply Bool.eq_iff_iff.mpr <;> simp only [Bool.and_eq_true, decide_eq_true_eq] <;> omega

private theorem full_mem_of_initial {d m : ℕ} {x : Bool} {xs : List Bool}
    (h : xs ∈ initialTails d m x) : (x,xs) ∈ pathsWithOccupancy d m := by
  obtain ⟨hmem, hocc⟩ := List.mem_filter.mp h
  rw [pathsWithOccupancy, List.mem_filter]
  refine ⟨?_,hocc⟩
  cases x
  · exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨xs,hmem,rfl⟩))
  · exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨xs,hmem,rfl⟩))

private theorem constant_weight_sum (l : List (List Bool)) (g : List Bool → ℤ[X]) (w : ℤ[X])
    (h : ∀ xs ∈ l, g xs = w) : (l.map g).sum = (l.length : ℤ[X])* w := by
  induction l with
  | nil => simp
  | cons xs l ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
    rw [h xs List.mem_cons_self, ih (fun ys hy => h ys (List.mem_cons_of_mem _ hy))]
    ring

private theorem phase_one_start_sum {a m v : ℕ} (x : Bool) (hm : 0 < m) (hv : 0 < v)
    (ha : a ≡ 1 [MOD (m+v)]) (hda : m+v ≤ a) :
    ((initialTails (m+v) m x).map (fun xs => pathNumerator a (m+v) (x,xs))).sum =
      ∑ p ∈ Finset.range (2*m+1),
        (switchCountFormula (sameQuota m v x) (otherQuota m v x) p : ℤ[X]) *
          switchWeight m p (startExponent x p) := by
  rw [sum_by_key (switchCount x) _ _ (2*m)]
  · apply Finset.sum_congr rfl
    intro p _
    let ls := (initialTails (m+v) m x).filter (fun xs => switchCount x xs = p)
    change (ls.map _).sum = _
    rw [constant_weight_sum ls _ (switchWeight m p (startExponent x p))]
    · have hlen : ls.length = switchCountFormula (sameQuota m v x) (otherQuota m v x) p := by
        rw [show ls = _ by exact filtered_tails_eq_class m v p x hm hv]
        apply tail_class_count
        cases x <;> simp [sameQuota, otherQuota] <;> omega
      rw [hlen]
    · intro xs hx
      obtain ⟨hmem, hp⟩ := List.mem_filter.mp hx
      have hp' : switchCount x xs = p := of_decide_eq_true hp
      rw [runs_weight_eq_switch_weight ha hda (full_mem_of_initial hmem) (by omega), hp']
  · intro xs hx
    have hh := endCount_switch x xs
    have he : occupancy (x :: xs) = m := of_decide_eq_true (List.mem_filter.mp hx).2
    omega

/-- Exact switch-count expansion of the band numerator in phase `+1`. -/
theorem phase_one_band_switch_sum {a m v : ℕ} (hm : 0 < m) (hv : 0 < v)
    (ha : a ≡ 1 [MOD (m+v)]) (hda : m+v ≤ a) :
    bandNumerator a (m+v) m = ∑ p ∈ Finset.range (2*m+1), (
      (switchCountFormula (m-1) v p : ℤ[X]) * switchWeight m p (startExponent true p) +
      (switchCountFormula (v-1) m p : ℤ[X]) * switchWeight m p (startExponent false p)) := by
  rw [bandNumerator, pathsWithOccupancy, fullPaths, List.filter_append, List.map_append,
    List.sum_append, Finset.sum_add_distrib]
  simp only [List.filter_map, List.map_map, Function.comp_def]
  exact congrArg₂ (·+·) (phase_one_start_sum true hm hv ha hda) (phase_one_start_sum false hm hv ha hda)

#print axioms phase_one_band_switch_sum

end

end AIMath.Markov
