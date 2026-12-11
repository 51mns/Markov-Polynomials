import EntropyEVWBridge
import EntropyWindowIndex
import EntropyWindowCounts
import EntropyChristoffelCoding

namespace AIMath.Markov

open Filter Set
open scoped BigOperators Topology

def markovKeyLetter {R : ℕ} (k : MarkovWindowKey R) (j : ℕ) : Bool :=
  if h : j < R then k.1 ⟨j,h⟩ else k.2

def markovKeyDigit {R : ℕ} (k : MarkovWindowKey R) (j : ℕ) : ℤ :=
  if markovKeyLetter k j then 0 else 1

def markovKeyPrefix {R : ℕ} (k : MarkovWindowKey R) (j : Fin (R+2)) : ℤ :=
  ∑ u ∈ Finset.range j.val, markovKeyDigit k u

theorem markovKeyDigit_inj {R : ℕ} {k l : MarkovWindowKey R}
    (h : ∀ j < R+1, markovKeyDigit k j = markovKeyDigit l j) : k = l := by
  have hinj (a b : Bool) : (if a then (0 : ℤ) else 1) = (if b then 0 else 1) → a = b := by
    cases a <;> cases b <;> simp
  apply Prod.ext
  · funext j
    simpa [markovKeyDigit, markovKeyLetter, j.isLt] using
      hinj (markovKeyLetter k j.val) (markovKeyLetter l j.val)
        (h j.val (by have := j.isLt; omega))
  · simpa [markovKeyDigit, markovKeyLetter] using
      hinj (markovKeyLetter k R) (markovKeyLetter l R) (h R (by omega))

private theorem prefix_eq_iff_digit (R : ℕ) (f : ℕ → ℤ) (k : MarkovWindowKey R) :
    (∀ j : Fin (R+2), f j.val - f 0 = markovKeyPrefix k j) ↔
    ∀ j < R+1, f (j+1) - f j = markovKeyDigit k j := by
  constructor
  · intro h j hj
    have h0 := h ⟨j, by omega⟩
    have h1 := h ⟨j+1, by omega⟩
    simp only [markovKeyPrefix] at h0 h1
    rw [Finset.sum_range_succ] at h1
    omega
  · intro h j
    unfold markovKeyPrefix
    rw [← Finset.sum_range_sub f]
    exact Finset.sum_congr rfl (fun u hu => h u (by have := Finset.mem_range.mp hu; have := j.isLt; omega))

noncomputable def rotationPrefixMatch {R : ℕ} (A T : ℤ) (k : MarkovWindowKey R) (r : ℤ) : Prop :=
  ∀ j : Fin (R+2),
    ⌊((r : ℝ) + (j.val : ℝ)) * ((A : ℝ)/(T : ℝ))⌋ -
      ⌊(r : ℝ) * ((A : ℝ)/(T : ℝ))⌋ = markovKeyPrefix k j

theorem markovChristoffelWindow_match {a b R i : ℕ} (hb : 0 < b)
    (hi : R ≤ i ∧ i < a+b-2) (k : MarkovWindowKey R) :
    markovWindowAt R ((christoffelInternal a b).map Bool.not) i = k ↔
      rotationPrefixMatch (a : ℤ) ((a : ℤ)+(b : ℤ)) k ((i-R : ℕ) + 1 : ℕ) := by
  let L := christoffelInternal a b
  let p := (a : ℝ) / ((a : ℝ) + (b : ℝ))
  let r := i - R + 1
  let f := fun j : ℕ => ⌊((r : ℝ) + (j : ℝ)) * p⌋
  have hdigit (j : ℕ) (hj : j < R+1) :
      markovKeyDigit (markovWindowAt R (L.map Bool.not) i) j = f (j+1) - f j := by
    have hindex : i-R+j < L.length := by simp [L, christoffelInternal]; omega
    have hc := christoffelInternal_get_eq_floor_increment hb (a := a) (i := i-R+j)
      (by dsimp [L] at hindex; simpa [christoffelInternal] using hindex)
    have hidx : i-R+j < (L.map Bool.not).length := by simpa using hindex
    have hiR : ¬ j < R → i-R+j = i := by omega
    have hm : markovKeyLetter (markovWindowAt R (L.map Bool.not) i) j =
        !(L[i-R+j]'hindex) := by
      by_cases hjR : j < R
      · simp only [markovKeyLetter, markovWindowAt, dif_pos hjR, List.getElem?_map]
        rw [List.getElem?_eq_getElem hindex]
        rfl
      · simp only [markovKeyLetter, dif_neg hjR, markovWindowAt, List.getElem?_map]
        conv_lhs => rw [← hiR hjR, List.getElem?_eq_getElem hindex]
        rfl
    rw [markovKeyDigit, hm]
    have hval (z : Bool) :
        (if !z then (0 : ℤ) else 1) = (if z then (1 : ℤ) else 0) := by cases z <;> decide
    rw [hval, hc]
    dsimp [f, p, r]
    push_cast
    congr 2 <;> ring
  change markovWindowAt R (L.map Bool.not) i = k ↔ _
  have hdef : rotationPrefixMatch (a : ℤ) ((a : ℤ) + (b : ℤ)) k (r : ℕ) ↔
      (∀ j : Fin (R+2), f j.val - f 0 = markovKeyPrefix k j) := by
    simp [rotationPrefixMatch, f, p]
  rw [show ((i-R : ℕ)+1) = r from rfl, hdef, prefix_eq_iff_digit]
  constructor
  · intro h j hj
    rw [← h, hdigit j hj]
  · intro h
    apply markovKeyDigit_inj
    intro j hj
    exact (hdigit j hj).trans (h j hj)

open scoped Classical

theorem markovChristoffelWindow_count {a b R : ℕ} (hb : 0 < b) (k : MarkovWindowKey R) :
    (markovLateWindowKeys R [] ((christoffelInternal a b).map Bool.not)).count k =
      ((Finset.Ico 1 ((a : ℤ) + (b : ℤ) - (R : ℤ) - 1)).filter
        (rotationPrefixMatch (a : ℤ) ((a : ℤ)+(b : ℤ)) k)).card := by
  rw [markovLateWindowCount_eq_filteredIco]
  have hlen : ((christoffelInternal a b).map Bool.not).length = a+b-2 := by
    simp [christoffelInternal]
  rw [hlen]
  let F (i : ℕ) : ℤ := ((i - R : ℕ) : ℤ) + 1
  let G (r : ℤ) : ℕ := (r - 1).toNat + R
  let P (i : ℕ) : Prop := markovWindowAt R ((christoffelInternal a b).map Bool.not) i = k
  let Q (r : ℤ) : Prop := rotationPrefixMatch (a : ℤ) ((a : ℤ)+(b : ℤ)) k r
  change ((Finset.Ico R (a+b-2)).filter P).card =
      ((Finset.Ico 1 ((a : ℤ) + (b : ℤ) - (R : ℤ) - 1)).filter Q).card
  have hFG (r : ℤ) (hr : 1 ≤ r) : F (G r) = r := by
    dsimp [F,G]
    rw [Nat.add_sub_cancel, Int.toNat_of_nonneg (by omega : 0 ≤ r-1)]
    omega
  have hGF (i : ℕ) (hi : R ≤ i) : G (F i) = i := by
    dsimp [F,G]
    simp only [add_sub_cancel_right, Int.toNat_natCast]
    omega
  apply Finset.card_nbij' F G
  · intro i hi
    have h := Finset.mem_filter.mp hi
    have hi₁ := Finset.mem_Ico.mp h.1
    refine Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨?_,?_⟩,?_⟩
    · dsimp [F]; omega
    · dsimp [F]; omega
    · have hh := (markovChristoffelWindow_match hb hi₁ k).mp h.2
      simpa only [Q,F,Nat.cast_add, Nat.cast_one] using hh
  · intro r hr
    have h := Finset.mem_filter.mp hr
    have hr₁ := Finset.mem_Ico.mp h.1
    have hrN : ((r - 1).toNat : ℤ) = r-1 := Int.toNat_of_nonneg (by omega)
    have hi : R ≤ G r ∧ G r < a+b-2 := by dsimp [G]; omega
    refine Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr hi,?_⟩
    apply (markovChristoffelWindow_match hb hi k).mpr
    have hh : (((G r - R : ℕ)+1 : ℕ) : ℤ) = r := by
      simpa [F] using hFG r hr₁.1
    rw [hh]
    exact h.2
  · intro i hi
    exact hGF i (Finset.mem_Ico.mp (Finset.mem_filter.mp hi).1).1
  · intro r hr
    exact hFG r (Finset.mem_Ico.mp (Finset.mem_filter.mp hr).1).1

private theorem christoffelSlope_tendsto (a b : ℕ → ℕ) (hb : ∀ n, 0 < b n)
    {α : ℝ} (hα : 0 ≤ α)
    (h : Tendsto (fun n => (a n : ℝ)/(b n : ℝ)) atTop (𝓝 α)) :
    Tendsto (fun n => (a n : ℝ)/((a n : ℝ)+(b n : ℝ))) atTop (𝓝 (α/(α+1))) ∧
    Tendsto (fun n => ((a n : ℝ)+(b n : ℝ))/(b n : ℝ)) atTop (𝓝 (α+1)) := by
  have hT : Tendsto (fun n => (a n : ℝ)/(b n : ℝ)+1) atTop (𝓝 (α+1)) :=
    h.add_const 1
  have hb' (n : ℕ) : 0 < (b n : ℝ) := by exact_mod_cast hb n
  have ha' (n : ℕ) : 0 ≤ (a n : ℝ) := Nat.cast_nonneg _
  have hid (n : ℕ) : (a n : ℝ) / (b n : ℝ) + 1 =
      ((a n : ℝ)+(b n : ℝ))/(b n : ℝ) := by
    field_simp [(hb' n).ne']
  have hs := h.div hT (by positivity : α+1 ≠ 0)
  have hid' (n : ℕ) : (a n : ℝ)/(b n : ℝ)/((a n : ℝ)/(b n : ℝ)+1) =
      (a n : ℝ)/((a n : ℝ)+(b n : ℝ)) := by
    rw [hid]
    have ht : (0 : ℝ) < (a n : ℝ)+(b n : ℝ) := add_pos_of_nonneg_of_pos (ha' n) (hb' n)
    field_simp [(hb' n).ne', ht.ne']
  constructor
  · change Tendsto (fun n => (a n : ℝ)/(b n : ℝ)/((a n : ℝ)/(b n : ℝ)+1))
       atTop _ at hs
    simpa only [hid'] using hs
  · simpa only [hid] using hT

theorem normalizedChristoffelWindowCount_tendsto (a b : ℕ → ℕ)
    (hb : ∀ n, 0 < b n) (hcop : ∀ n, (a n).Coprime (b n))
    (hbInf : Tendsto (fun n => (b n : ℝ)) atTop atTop)
    {α : ℝ} (hα : 0 ≤ α) (h : Tendsto (fun n => (a n : ℝ)/(b n : ℝ)) atTop (𝓝 α))
    (R : ℕ) (k : MarkovWindowKey R) :
    Tendsto (fun n => normalizedLateWindowCount
      (fun m => (christoffelInternal (a m) (b m)).map Bool.not) (fun m => (b m : ℝ)) R n k)
      atTop (𝓝 (rotationCylinderLength (markovKeyPrefix k) (α/(α+1)) * (α+1))) := by
  let A (n : ℕ) : ℤ := a n
  let T (n : ℕ) : ℤ := (a n : ℤ)+(b n : ℤ)
  let C (n : ℕ) : ℝ := ((Finset.Ico 0 (T n)).filter (rotationPrefixMatch (A n) (T n) k)).card
  let O (n : ℕ) : ℝ := ((Finset.Ico 1 (T n-(R : ℤ)-1)).filter
    (rotationPrefixMatch (A n) (T n) k)).card
  have hT (n : ℕ) : 0 < T n := by dsimp [T]; have := hb n; omega
  have hp₀ : markovKeyPrefix k 0 = 0 := by simp [markovKeyPrefix]
  have hcop' (n : ℕ) : IsCoprime (A n) (T n) := by
    dsimp [A,T]
    rw [← Nat.cast_add, Nat.isCoprime_iff_coprime, Nat.coprime_self_add_right]
    exact hcop n
  obtain ⟨hs,hscale⟩ := christoffelSlope_tendsto a b hb hα h
  have hgrid : Tendsto (fun n => C n / (T n : ℝ)) atTop
      (𝓝 (rotationCylinderLength (markovKeyPrefix k) (α/(α+1)))) := by
    have hs' : Tendsto (fun n => (A n : ℝ)/(T n : ℝ)) atTop (𝓝 (α/(α+1))) := by
      simpa [A,T] using hs
    have Q (n : ℕ) : (Finset.Ico 0 (T n)).filter
        (fun r : ℤ => ∀ j : Fin (R+2),
          ⌊((r : ℝ)+(j.val : ℝ))*((A n : ℝ)/(T n : ℝ))⌋ -
           ⌊(r : ℝ)*((A n : ℝ)/(T n : ℝ))⌋ = markovKeyPrefix k j) =
        (Finset.Ico 0 (T n)).filter (rotationPrefixMatch (A n) (T n) k) := by
      ext r
      simp only [Finset.mem_filter, rotationPrefixMatch]
    simpa only [Q] using
      rotationPrefixFrequency_tendsto (markovKeyPrefix k) hp₀ A T hT hcop' hs'
  have hs' : Tendsto (fun n => (T n : ℝ)/(b n : ℝ)) atTop (𝓝 (α+1)) := by
    simpa [T] using hscale
  have hmain := hgrid.mul hs'
  have hmul (n : ℕ) : C n / (T n : ℝ) * ((T n : ℝ)/(b n : ℝ)) = C n / (b n : ℝ) := by
    have hT' : 0 < (T n : ℝ) := by exact_mod_cast hT n
    field_simp [hT'.ne']
  simp only [hmul] at hmain
  have hErr : Tendsto (fun n => C n / (b n : ℝ) - O n / (b n : ℝ)) atTop (𝓝 0) := by
    have him : Tendsto (fun n => ((R : ℝ)+2)/(b n : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hbInf
    refine squeeze_zero_norm ?_ him
    · intro n
      rw [Real.norm_eq_abs]
      have hb' : 0 < (b n : ℤ) := by exact_mod_cast hb n
      have hcrop := rotationInterior_normalization_error (T n) ((R : ℤ)+1) (b n : ℤ)
        (hT n).le (by positivity) hb' (rotationPrefixMatch (A n) (T n) k)
      simpa [C,O,sub_add_eq_sub_sub, add_assoc, one_add_one_eq_two] using hcrop
  have hO := hmain.sub hErr
  simp only [sub_sub_cancel, sub_zero] at hO
  have hcount (n : ℕ) : normalizedLateWindowCount
      (fun m => (christoffelInternal (a m) (b m)).map Bool.not) (fun m => (b m : ℝ)) R n k =
      O n / (b n : ℝ) := by
    unfold normalizedLateWindowCount O
    rw [markovChristoffelWindow_count (hb n)]
  simpa only [hcount] using hO

/-- Real compact-uniform pressure convergence along any fixed sequence of
reduced interior fractions approaching the stated slope. This includes the original
EVW recurrence evaluation, with denominator b, not Christoffel word length. -/
theorem evwRealPressure_uniformLimit (a b : ℕ → ℕ) (turns : ℕ → List Bool)
    (ha : ∀ n, 0 < a n) (hab : ∀ n, a n < b n)
    (hcop : ∀ n, (a n).Coprime (b n))
    (hlab : ∀ n, fareyLabel (0,1) (1,2) (turns n) = (a n, a n + b n))
    (hbInf : Tendsto (fun n => (b n : ℝ)) atTop atTop)
    {α : ℝ} (hα : 0 ≤ α) (h : Tendsto (fun n => (a n : ℝ)/(b n : ℝ)) atTop (𝓝 α))
    (M : ℝ) (hM : 0 ≤ M) :
    ∃ f : ℝ × ℝ → ℝ, TendstoUniformlyOn
      (fun n p => Real.log (evwNumerator (Real.exp p.1) 1 (Real.exp p.2) (turns n)) /
        (b n : ℝ)) f atTop (pressureBox M) := by
  let H n := (christoffelInternal (a n) (b n)).map Bool.not
  have hb (n : ℕ) : 0 < b n := (ha n).trans (hab n)
  have hb' (n : ℕ) : (0 : ℝ) < b n := by exact_mod_cast hb n
  have hHK (n : ℕ) : ((H n).length : ℝ) / (b n : ℝ) ≤ 2 := by
    apply (div_le_iff₀ (hb' n)).mpr
    have hlen : (H n).length ≤ a n + b n := by simp [H, christoffelInternal]
    have hug : ((H n).length : ℝ) ≤ (a n : ℝ) + (b n : ℝ) := by exact_mod_cast hlen
    have h₁ : (a n : ℝ) < (b n : ℝ) := by exact_mod_cast hab n
    linarith
  obtain ⟨f,hf⟩ := normalizedPressure_uniformLimit_of_lateWindowCounts H
    (fun n => (b n : ℝ)) M 2 hM hb' hbInf hHK
    (fun _ k => rotationCylinderLength (markovKeyPrefix k) (α/(α+1)) * (α+1))
    (normalizedChristoffelWindowCount_tendsto a b hb hcop hbInf hα h)
  refine ⟨f,?_⟩
  have heq (n : ℕ) (p : ℝ × ℝ) :
      normalizedEntropyPressure H (fun n => (b n : ℝ)) n p =
      Real.log (evwNumerator (Real.exp p.1) 1 (Real.exp p.2) (turns n)) / (b n : ℝ) := by
    dsimp [normalizedEntropyPressure,H]
    rw [entropyPartition_christoffel_eq_evw (ha n) (hb n) (turns n) (hlab n)]
  rwa [funext (fun n => funext (heq n))] at hf

#print axioms markovKeyDigit_inj
#print axioms markovChristoffelWindow_match
#print axioms markovChristoffelWindow_count
#print axioms normalizedChristoffelWindowCount_tendsto
#print axioms evwRealPressure_uniformLimit
end AIMath.Markov
