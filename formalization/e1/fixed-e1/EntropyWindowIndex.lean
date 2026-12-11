import EntropyRegroup

namespace AIMath.Markov
open scoped BigOperators

def markovWindowAt (R : ℕ) (L : List Bool) (n : ℕ) : MarkovWindowKey R :=
  (fun j => L[n - R + j.val]?.getD false, L[n]?.getD false)

theorem markovFirstWindowAt_eq (R : ℕ) (P H : List Bool) (a : Bool) (hR : R ≤ P.length) :
    markovWindowAt R (P ++ a :: H) P.length =
      markovEncodeWindow R (P.drop (P.length - R)) a := by
  apply Prod.ext
  · funext j
    have hj := j.isLt
    simp only [markovWindowAt, markovEncodeWindow, List.getElem?_drop]
    rw [List.getElem?_append_left (by omega)]
  · simp [markovWindowAt, markovEncodeWindow]

theorem markovLateWindowCount_indexed (R : ℕ) (P H : List Bool) (k : MarkovWindowKey R) :
    (markovLateWindowKeys R P H).count k =
      ∑ i ∈ Finset.range H.length,
        if R ≤ P.length + i ∧ markovWindowAt R (P ++ H) (P.length + i) = k then 1 else 0 := by
  induction H generalizing P with
  | nil => simp [markovLateWindowKeys]
  | cons a H ih =>
    rw [List.length_cons, Finset.sum_range_succ']
    rw [show (∑ i ∈ Finset.range H.length,
        if R ≤ P.length + (i+1) ∧
          markovWindowAt R (P ++ a :: H) (P.length + (i+1)) = k then 1 else 0) =
        (markovLateWindowKeys R (P ++ [a]) H).count k by
      rw [ih]
      simp only [List.length_append, List.length_singleton, List.append_assoc, List.singleton_append]
      congr 1
      funext i
      rw [show P.length + (i+1) = P.length + 1 + i by omega]]
    by_cases h : R ≤ P.length
    · rw [markovLateWindowKeys, if_pos h, List.count_cons]
      simp only [Nat.add_zero, h, true_and, markovFirstWindowAt_eq R P H a h]
      simp
    · rw [markovLateWindowKeys, if_neg h]
      simp [h]

theorem markovLateWindowCount_eq_filteredIco (H : List Bool) (R : ℕ) (k : MarkovWindowKey R) :
    (markovLateWindowKeys R [] H).count k =
      ((Finset.Ico R H.length).filter (fun i => markovWindowAt R H i = k)).card := by
  classical
  rw [markovLateWindowCount_indexed]
  simp only [List.length_nil, List.nil_append, zero_add]
  rw [← Finset.card_filter]
  congr 1
  ext i
  simp [and_assoc, and_left_comm]

#print axioms markovFirstWindowAt_eq
#print axioms markovLateWindowCount_indexed
#print axioms markovLateWindowCount_eq_filteredIco
end AIMath.Markov
