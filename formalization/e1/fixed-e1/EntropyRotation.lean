import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Topology.Order.Lattice
import Mathlib.Tactic
import Mathlib.Data.Int.ModEq

namespace AIMath.Markov

open Set
open Filter
open scoped Topology

private theorem finNonempty (R : ℕ) : (Finset.univ : Finset (Fin (R + 1))).Nonempty :=
  Finset.univ_nonempty

/-- Largest of the prefix-count lower constraints, including j=0. -/
noncomputable def rotationLower {R : ℕ} (c : Fin (R + 1) → ℤ) (p : ℝ) : ℝ :=
  Finset.univ.sup' (finNonempty R) (fun j => (c j : ℝ) - (j.val : ℝ) * p)

/-- Smallest of the prefix-count upper constraints, including j=0. -/
noncomputable def rotationUpper {R : ℕ} (c : Fin (R + 1) → ℤ) (p : ℝ) : ℝ :=
  Finset.univ.inf' (finNonempty R) (fun j => (c j : ℝ) + 1 - (j.val : ℝ) * p)

noncomputable def rotationCylinderLength {R : ℕ} (c : Fin (R + 1) → ℤ) (p : ℝ) : ℝ :=
  max 0 (rotationUpper c p - rotationLower c p)

/-- All prefix-count constraints describe a single half-open interval, not a union
over phases; for c(0)=0 the j=0 condition is exactly phase in [0,1). -/
theorem rotationPhase_iff {R : ℕ} (c : Fin (R + 1) → ℤ) (p x : ℝ) :
    (∀ j : Fin (R + 1), ⌊x + (j.val : ℝ) * p⌋ = c j) ↔
    x ∈ Ico (rotationLower c p) (rotationUpper c p) := by
  constructor
  · intro h
    refine ⟨(Finset.sup'_le_iff _ _).mpr ?_, (Finset.lt_inf'_iff _).mpr ?_⟩
    · intro j _
      have H := (Int.floor_eq_iff.mp (h j)).1
      try dsimp at *
      linarith only [H]
    · intro j _
      have H := (Int.floor_eq_iff.mp (h j)).2
      try dsimp at *
      linarith only [H]
  · intro h j
    apply Int.floor_eq_iff.mpr
    have h₁ := ((Finset.sup'_le_iff _ _).mp h.1) j (Finset.mem_univ j)
    have h₂ := ((Finset.lt_inf'_iff _).mp h.2) j (Finset.mem_univ j)
    try dsimp at *
    exact ⟨by linarith only [h₁], by linarith only [h₂]⟩

theorem rotationCylinderLength_continuous {R : ℕ} (c : Fin (R + 1) → ℤ) :
    Continuous (rotationCylinderLength c) := by
  have hL : Continuous (rotationLower c) := by
    apply Continuous.finset_sup'_apply
    intro j _
    fun_prop
  have hU : Continuous (rotationUpper c) := by
    apply Continuous.finset_inf'_apply
    intro j _
    fun_prop
  exact continuous_const.max (hU.sub hL)

/-- Fixed phase-cylinder lengths converge at every slope, including rational endpoints. -/
theorem rotationCylinderLength_tendsto {R : ℕ} (c : Fin (R + 1) → ℤ)
    {p : ℕ → ℝ} {p' : ℝ} (h : Tendsto p atTop (𝓝 p')) :
    Tendsto (fun n => rotationCylinderLength c (p n)) atTop (𝓝 (rotationCylinderLength c p')) :=
  (rotationCylinderLength_continuous c).continuousAt.tendsto.comp h

/-- Count phase points r/T with an exact matching prefix. At rational p=A/T this
equals the cylinder length times T, without an equidistribution approximation. -/
theorem rotation_grid_card {R : ℕ} (c : Fin (R + 1) → ℤ) (hc : c 0 = 0)
    (A T : ℤ) (hT : 0 < T) :
    (↑(((Finset.Ico 0 T).filter
      (fun (r : ℤ) => ∀ j : Fin (R + 1), ⌊(r : ℝ) / (T : ℝ) +
        (j.val : ℝ) * ((A : ℝ) / (T : ℝ))⌋ = c j)).card) : ℝ) / (T : ℝ) =
        rotationCylinderLength c ((A : ℝ) / (T : ℝ)) := by
  classical
  let p : ℝ := (A : ℝ) / (T : ℝ)
  let S : Finset (Fin (R + 1)) := Finset.univ
  obtain ⟨i, _, hL⟩ := Finset.exists_mem_eq_sup' (s := S) (finNonempty R)
    (fun j => (c j : ℝ) - (j.val : ℝ) * p)
  obtain ⟨k, _, hU⟩ := Finset.exists_mem_eq_inf' (s := S) (finNonempty R)
    (fun j => (c j : ℝ) + 1 - (j.val : ℝ) * p)
  let L : ℤ := c i * T - (i.val : ℤ) * A
  let U : ℤ := (c k + 1) * T - (k.val : ℤ) * A
  have hT' : (0 : ℝ) < T := by exact_mod_cast hT
  change rotationLower c p = (c i : ℝ) - (i.val : ℝ) * p at hL
  change rotationUpper c p = (c k : ℝ) + 1 - (k.val : ℝ) * p at hU
  have hL' : rotationLower c p = (L : ℝ) / (T : ℝ) := by
    rw [hL]
    dsimp [L, p]
    push_cast
    field_simp
  have hU' : rotationUpper c p = (U : ℝ) / (T : ℝ) := by
    rw [hU]
    dsimp [U, p]
    push_cast
    field_simp
  let K : Finset ℤ := (Finset.Ico 0 T).filter
    (fun (r : ℤ) => ∀ j : Fin (R + 1), ⌊(r : ℝ) / (T : ℝ) + (j.val : ℝ) * p⌋ = c j)
  have heq : K = Finset.Ico L U := by
    ext r
    simp only [K, Finset.mem_filter, Finset.mem_Ico]
    constructor
    · rintro ⟨_, hr⟩
      have h := (rotationPhase_iff c p ((r : ℝ) / (T : ℝ))).mp hr
      rw [hL', hU'] at h
      exact ⟨by exact_mod_cast (div_le_div_iff_of_pos_right hT').mp h.1,
        by exact_mod_cast (div_lt_div_iff_of_pos_right hT').mp h.2⟩
    · intro hr
      have hz : (r : ℝ) / (T : ℝ) ∈ Ico (rotationLower c p) (rotationUpper c p) := by
        rw [hL', hU']
        exact ⟨(div_le_div_iff_of_pos_right hT').mpr (by exact_mod_cast hr.1),
          (div_lt_div_iff_of_pos_right hT').mpr (by exact_mod_cast hr.2)⟩
      have h := (rotationPhase_iff c p ((r : ℝ) / (T : ℝ))).mpr hz
      have h₀ := h 0
      have hzero : ((0 : Fin (R + 1)).val : ℝ) = 0 := by simp
      rw [hzero, zero_mul, add_zero, hc] at h₀
      have hzero' := Int.floor_eq_zero_iff.mp h₀
      have hr₁ : 0 ≤ r := by exact_mod_cast (by simpa using (le_div_iff₀ hT').mp hzero'.1 : (0 : ℝ) ≤ (r : ℝ))
      have hr₂ : r < T := by exact_mod_cast (div_lt_one hT').mp hzero'.2
      exact ⟨⟨hr₁, hr₂⟩, h⟩
  change (K.card : ℝ) / (T : ℝ) = rotationCylinderLength c p
  rw [heq, Int.card_Ico, rotationCylinderLength, hL', hU', ← sub_div]
  by_cases hLU : L ≤ U
  · have hn : 0 ≤ U - L := sub_nonneg.mpr hLU
    have hn' : (0 : ℝ) ≤ (U : ℝ) - L := by exact_mod_cast hn
    rw [max_eq_right (div_nonneg hn' hT'.le)]
    congr 1
    exact_mod_cast Int.toNat_of_nonneg hn
  · have hn : U - L ≤ 0 := by omega
    have hn' : (U : ℝ) - L ≤ 0 := by exact_mod_cast hn
    rw [Int.toNat_of_nonpos hn, Nat.cast_zero, zero_div,
      max_eq_left (div_nonpos_of_nonpos_of_nonneg hn' hT'.le)]

/-- Reindexing by a coprime rotation gives exactly the same finite count as the
ordered phase grid. Does not assume the limiting slope is irrational. -/
theorem rotationCyclic_card {R : ℕ} (c : Fin (R + 1) → ℤ) (hc : c 0 = 0)
    (A T : ℤ) (hT : 0 < T) (hcop : IsCoprime A T) :
    (↑(((Finset.Ico 0 T).filter
      (fun (r : ℤ) => ∀ j : Fin (R + 1), ⌊((r * A % T : ℤ) : ℝ) / (T : ℝ) +
        (j.val : ℝ) * ((A : ℝ) / (T : ℝ))⌋ = c j)).card) : ℝ) / (T : ℝ) =
        rotationCylinderLength c ((A : ℝ) / (T : ℝ)) := by
  classical
  obtain ⟨u, v, huv⟩ := hcop
  let p : ℝ := (A : ℝ) / (T : ℝ)
  let P (r : ℤ) : Prop :=
    ∀ j : Fin (R + 1), ⌊(r : ℝ) / (T : ℝ) + (j.val : ℝ) * p⌋ = c j
  let F (r : ℤ) := r * A % T
  let G (r : ℤ) := r * u % T
  have hres (r : ℤ) : r % T ∈ Finset.Ico 0 T :=
    Finset.mem_Ico.mpr ⟨Int.emod_nonneg _ hT.ne', Int.emod_lt_of_pos _ hT⟩
  have hmod : u * A ≡ 1 [ZMOD T] := Int.modEq_of_dvd ⟨v, by linarith [huv]⟩
  have hGF (r : ℤ) (hr : r ∈ Finset.Ico 0 T) : G (F r) = r := by
    have hr' := Finset.mem_Ico.mp hr
    have h₁ : F r * u ≡ (r * A) * u [ZMOD T] := (Int.mod_modEq _ _).mul_right _
    have h₂ : (r * A) * u ≡ r [ZMOD T] := by
      convert hmod.mul_left r using 1 <;> ring
    exact (h₁.trans h₂).eq.trans (Int.emod_eq_of_lt hr'.1 hr'.2)
  have hFG (r : ℤ) (hr : r ∈ Finset.Ico 0 T) : F (G r) = r := by
    have hr' := Finset.mem_Ico.mp hr
    have h₁ : G r * A ≡ (r * u) * A [ZMOD T] := (Int.mod_modEq _ _).mul_right _
    have h₂ : (r * u) * A ≡ r [ZMOD T] := by
      convert hmod.mul_left r using 1 <;> ring
    exact (h₁.trans h₂).eq.trans (Int.emod_eq_of_lt hr'.1 hr'.2)
  have hcount : (((Finset.Ico 0 T).filter (fun r => P (F r))).card) =
      (((Finset.Ico 0 T).filter P).card) := by
    apply Finset.card_nbij' F G
    · intro r hr
      exact Finset.mem_filter.mpr ⟨hres _, (Finset.mem_filter.mp hr).2⟩
    · intro r hr
      obtain ⟨hr₁, hr₂⟩ := Finset.mem_filter.mp hr
      exact Finset.mem_filter.mpr ⟨hres _, by rw [hFG r hr₁]; exact hr₂⟩
    · intro r hr
      exact hGF r (Finset.mem_filter.mp hr).1
    · intro r hr
      exact hFG r (Finset.mem_filter.mp hr).1
  change (((Finset.Ico 0 T).filter (fun r => P (F r))).card : ℝ) / (T : ℝ) =
    rotationCylinderLength c p
  rw [hcount]
  exact rotation_grid_card c hc A T hT

/-- Prefix floors of the unwrapped coding can be evaluated at the wrapped phase;
the integer quotient disappears from the floor difference. -/
theorem rotation_prefix_eq {A T r j : ℤ} (hT : 0 < T) :
    ⌊((r : ℝ) + (j : ℝ)) * ((A : ℝ) / (T : ℝ))⌋ -
      ⌊(r : ℝ) * ((A : ℝ) / (T : ℝ))⌋ =
    ⌊((r * A % T : ℤ) : ℝ) / (T : ℝ) + (j : ℝ) * ((A : ℝ) / (T : ℝ))⌋ := by
  let d := r * A / T
  let m := r * A % T
  have hd : m + T * d = r * A := Int.emod_add_mul_ediv _ _
  have hd' : (m : ℝ) + (T : ℝ) * (d : ℝ) = (r : ℝ) * (A : ℝ) := by exact_mod_cast hd
  have hT' : (0 : ℝ) < T := by exact_mod_cast hT
  have hmn : (0 : ℝ) ≤ m := by exact_mod_cast Int.emod_nonneg (r * A) hT.ne'
  have hml : (m : ℝ) < T := by exact_mod_cast Int.emod_lt_of_pos (r * A) hT
  have hbase : (r : ℝ) * ((A : ℝ) / (T : ℝ)) = (m : ℝ) / (T : ℝ) + (d : ℝ) := by
    field_simp
    linarith only [hd']
  have hfloor : ⌊(m : ℝ) / (T : ℝ)⌋ = 0 :=
    Int.floor_eq_zero_iff.mpr ⟨div_nonneg hmn hT'.le, (div_lt_one hT').mpr hml⟩
  rw [add_mul, hbase, add_right_comm ((m : ℝ) / (T : ℝ)), Int.floor_add_intCast,
    Int.floor_add_intCast, hfloor, zero_add, add_sub_cancel_right]

/-- Cyclic frequencies for the specified floor-increment prefix counts, as in
equation (24), converge at every limiting slope. -/
theorem rotationPrefixFrequency_tendsto {R : ℕ} (c : Fin (R + 1) → ℤ) (hc : c 0 = 0)
    (A T : ℕ → ℤ) (hT : ∀ n, 0 < T n) (hcop : ∀ n, IsCoprime (A n) (T n))
    {p' : ℝ} (hp : Tendsto (fun n => (A n : ℝ) / (T n : ℝ)) atTop (𝓝 p')) :
    Tendsto (fun n => (↑(((Finset.Ico 0 (T n)).filter
      (fun (r : ℤ) => ∀ j : Fin (R + 1),
        ⌊((r : ℝ) + (j.val : ℝ)) * ((A n : ℝ) / (T n : ℝ))⌋ -
        ⌊(r : ℝ) * ((A n : ℝ) / (T n : ℝ))⌋ = c j)).card) : ℝ) /
        (T n : ℝ)) atTop (𝓝 (rotationCylinderLength c p')) := by
  have hEq n : (↑(((Finset.Ico 0 (T n)).filter
      (fun (r : ℤ) => ∀ j : Fin (R + 1),
        ⌊((r : ℝ) + (j.val : ℝ)) * ((A n : ℝ) / (T n : ℝ))⌋ -
        ⌊(r : ℝ) * ((A n : ℝ) / (T n : ℝ))⌋ = c j)).card) : ℝ) /
        (T n : ℝ) = rotationCylinderLength c ((A n : ℝ) / (T n : ℝ)) := by
    simp_rw [show ∀ (r : ℤ) (j : Fin (R + 1)),
        ⌊((r : ℝ) + (j.val : ℝ)) * ((A n : ℝ) / (T n : ℝ))⌋ -
          ⌊(r : ℝ) * ((A n : ℝ) / (T n : ℝ))⌋ =
        ⌊((r * A n % T n : ℤ) : ℝ) / (T n : ℝ) +
          (j.val : ℝ) * ((A n : ℝ) / (T n : ℝ))⌋ from fun r j => by
        simpa only [Int.cast_natCast] using
          (rotation_prefix_eq (A := A n) (r := r) (j := (j.val : ℤ)) (hT n))]
    exact rotationCyclic_card c hc (A n) (T n) (hT n) (hcop n)
  simpa only [hEq] using rotationCylinderLength_tendsto c hp

#print axioms rotationPhase_iff
#print axioms rotationCylinderLength_continuous
#print axioms rotationCylinderLength_tendsto
#print axioms rotation_grid_card
#print axioms rotationCyclic_card
#print axioms rotation_prefix_eq
#print axioms rotationPrefixFrequency_tendsto
end AIMath.Markov
