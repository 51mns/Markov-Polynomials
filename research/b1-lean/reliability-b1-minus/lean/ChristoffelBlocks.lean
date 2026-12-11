import BlockWord

namespace AIMath.Markov

open Polynomial

/-- At internal index `i`, the two quotients are the counts after `i+1`
    and `i+2` letters of the lower mechanical word. -/
def christoffelLetter (a b i : ℕ) : Bool :=
  decide (a * (i+1) / (a+b) < a * (i+2) / (a+b))

def christoffelInternal (a b : ℕ) : List Bool :=
  (List.range' 0 (a+b-2)).map (christoffelLetter a b)

def christoffelBalance (a b i : ℕ) : ℤ :=
  (b : ℤ) - ((a * (i+1)) % (a+b) : ℕ)

/-- The first block uses the representative `d`; subsequent blocks use the
    least nonnegative residue of `-a*j`. -/
def blockResidue (a d j : ℕ) : ℕ :=
  if j = 0 then d else ((-(a : ℤ) * j) % d).toNat

def blockPairs (a d j : ℕ) : ℕ :=
  (a + blockResidue a d (j+1) - blockResidue a d j) / d

def christoffelBlocks (a d : ℕ) : List ℕ :=
  (List.range' 0 d).map (blockPairs a d)

theorem block_residue_start (a d : ℕ) : blockResidue a d 0 = d := by simp [blockResidue]

theorem block_residue_end (a : ℕ) {d : ℕ} (hd : 0 < d) : blockResidue a d d = 0 := by
  simp [blockResidue, hd.ne']

theorem block_residue_interior (a d j : ℕ) (hd : 0 < d) (hj : j ≠ 0) :
    (blockResidue a d j : ℤ) = (-(a : ℤ) * j) % d ∧ blockResidue a d j < d := by
  have hd' : (0 : ℤ) < d := by exact_mod_cast hd
  have hc : (blockResidue a d j : ℤ) = (-(a : ℤ) * j) % d := by
    rw [blockResidue, if_neg hj, Int.toNat_of_nonneg (Int.emod_nonneg _ hd'.ne')]
  exact ⟨hc, by exact_mod_cast hc ▸ Int.emod_lt_of_pos (-(a : ℤ) * j) hd'⟩

private theorem block_residue_modEq (a d j : ℕ) (hd : 0 < d) :
    (blockResidue a d j : ℤ) ≡ -(a : ℤ)*j [ZMOD (d : ℤ)] := by
  by_cases hj : j = 0
  · subst j
    simpa [blockResidue] using (Int.dvd_refl (d : ℤ)).modEq_zero_int
  · rw [(block_residue_interior a d j hd hj).1]
    exact Int.mod_modEq _ _

/-- Before the terminal residue, the coprime orbit stays positive. -/
theorem block_residue_pos {a d : ℕ} (hd : 0 < d) (had : a.Coprime d)
    {j : ℕ} (hj : j < d) : 0 < blockResidue a d j := by
  by_contra! h
  have hh : blockResidue a d j = 0 := by omega
  have hz := (Int.modEq_iff_dvd.mp (block_residue_modEq a d j hd))
  rw [hh, Nat.cast_zero, sub_zero, neg_mul, Int.dvd_neg] at hz
  have hm : d ∣ a*j := by exact_mod_cast hz
  have hj0 : j = 0 := Nat.eq_zero_of_dvd_of_lt (had.symm.dvd_of_dvd_mul_left hm) hj
  rw [hj0, block_residue_start] at hh
  omega

theorem block_rotation (a d j : ℕ) (hd : 0 < d) (hda : d ≤ a) :
    blockResidue a d j + blockPairs a d j * d = a + blockResidue a d (j+1) := by
  have hbound : blockResidue a d j ≤ d := by
    by_cases h : j = 0
    · simp [h, blockResidue]
    · exact (block_residue_interior a d j hd h).2.le
  have hle : blockResidue a d j ≤ a + blockResidue a d (j+1) := by omega
  have hmod : (blockResidue a d j : ℤ) ≡
      (a : ℤ) + blockResidue a d (j+1) [ZMOD (d : ℤ)] := by
    refine (block_residue_modEq a d j hd).trans ?_
    have hh := (block_residue_modEq a d (j+1) hd).symm.add_left (a : ℤ)
    convert hh using 1
    push_cast
    ring
  have hdiv : d ∣ a + blockResidue a d (j+1) - blockResidue a d j := by
    apply Int.natCast_dvd_natCast.mp
    rw [Nat.cast_sub hle, Nat.cast_add]
    exact hmod.dvd
  unfold blockPairs
  rw [Nat.div_mul_cancel hdiv]
  omega

/-- The rotation rule ties each letter to the sign of the current balance
    and records the terminal balance after a finite word. -/
private def rotationRun (a b stop : ℤ) : ℤ → List Bool → Prop
  | r, [] => r = stop
  | r, l :: ls => l = decide (r ≤ 0) ∧ rotationRun a b stop (nextBalance a b r l) ls

private theorem rotation_append (a b : ℤ) (ls ms : List Bool) {r s t : ℤ}
    (hl : rotationRun a b s r ls) (hm : rotationRun a b t s ms) :
    rotationRun a b t r (ls ++ ms) := by
  induction ls generalizing r with
  | nil =>
    have he : r = s := hl
    simpa only [he, List.nil_append] using hm
  | cons l ls ih =>
    exact ⟨hl.1, ih hl.2⟩

private theorem rotation_unique (a b : ℤ) (ls ms : List Bool) {r s t : ℤ}
    (hl : rotationRun a b s r ls) (hm : rotationRun a b t r ms)
    (hlen : ls.length = ms.length) : ls = ms := by
  induction ls generalizing ms r with
  | nil => exact (List.length_eq_zero_iff.mp hlen.symm).symm
  | cons l ls ih =>
    cases ms with
    | nil => simp at hlen
    | cons m ms =>
      have h : l = m := hl.1.trans hm.1.symm
      subst m
      exact congrArg (l :: ·) (ih _ hl.2 hm.2 (by simpa using hlen))

private theorem rotation_balance (a b : ℤ) (ls : List Bool) {r s : ℤ}
    (hr : rotationRun a b s r ls) : balanceAfter a b r ls = s := by
  induction ls generalizing r with
  | nil => simpa [balanceAfter, countD, rotationRun] using hr
  | cons l ls ih =>
    have he : balanceAfter a b (nextBalance a b r l) ls = balanceAfter a b r (l :: ls) := by
      cases l <;> simp [balanceAfter, nextBalance, countD, nextCount] <;> ring
    rw [← he]
    exact ih hr.2

private theorem rotation_alternating (a d r n : ℕ) (hr : 0 < r)
    (hlo : a ≤ r+n*d) (hhi : r+n*d < a+d) :
    rotationRun a ((a : ℤ)+d) ((r+n*d-a : ℕ) : ℤ) r (alternatingWord n) := by
  induction n generalizing r with
  | zero =>
    have hle : a ≤ r := by simpa using hlo
    simp [alternatingWord, rotationRun, nextBalance, hr.ne', Nat.cast_sub hle]
  | succ n ih =>
    rw [Nat.succ_mul] at hlo hhi
    have hlt : r < a := by omega
    have hlo' : a ≤ r+d+n*d := by omega
    have hhi' : r+d+n*d < a+d := by omega
    have hs : ¬ (r : ℤ) ≤ 0 := by omega
    have hs' : (r : ℤ)-a ≤ 0 := by omega
    have he : r+(n+1)*d-a = r+d+n*d-a := by rw [Nat.succ_mul]; omega
    have hnext : (r : ℤ)-a+((a : ℤ)+d) = ((r+d : ℕ) : ℤ) := by push_cast; ring
    rw [he]
    simpa only [alternatingWord, rotationRun, nextBalance, hs, decide_false, hs', decide_true,
      true_and, hnext] using ih (r+d) (by omega) hlo' hhi'

private theorem source_step (a b i : ℕ) (ha : 0 < a) (hb : 0 < b) :
    christoffelLetter a b i = decide (christoffelBalance a b i ≤ 0) ∧
    nextBalance a b (christoffelBalance a b i) (christoffelLetter a b i) =
      christoffelBalance a b (i+1) := by
  let N := a+b
  let k := a*(i+1)
  let r := k % N
  have hN : 0 < N := by dsimp [N]; omega
  have hr : r < N := Nat.mod_lt _ hN
  have hx : a*(i+2) = (r+a) + N*(k/N) := by
    have h := Nat.mod_add_div k N
    dsimp only [r, k] at h ⊢
    linear_combination -h
  have hdiv : a*(i+2) / N = (r+a)/N + k/N := by
    rw [hx, Nat.add_mul_div_left _ _ hN]
  have hmod : a*((i+1)+1) % N = (r+a)%N := by
    change a*(i+2) % N = _
    rw [hx, Nat.add_mul_mod_self_left]
  have hform : christoffelLetter a b i = decide (N ≤ r+a) := by
    unfold christoffelLetter
    change decide (k/N < a*(i+2)/N) = _
    rw [hdiv]
    have he : k/N < (r+a)/N + k/N ↔ N ≤ r+a := by
      constructor
      · intro h
        simpa using (Nat.le_div_iff_mul_le hN).mp (show 1 ≤ (r+a)/N by omega)
      · intro h
        have hh := (Nat.le_div_iff_mul_le hN).mpr (show 1*N ≤ r+a by simpa using h)
        omega
    simp only [he]
  constructor
  · rw [hform]
    have h : N ≤ r+a ↔ christoffelBalance a b i ≤ 0 := by
      change a+b ≤ r+a ↔ (b : ℤ) - (r : ℤ) ≤ 0
      omega
    simp [h]
  · rw [hform]
    change nextBalance a b ((b : ℤ) - r) (decide (N ≤ r+a)) =
      (b : ℤ) - (a*((i+1)+1) % N : ℕ)
    rw [hmod]
    by_cases hh : N ≤ r+a
    · have hl : r+a-N < N := by dsimp [N] at *; omega
      rw [decide_eq_true hh, nextBalance, Nat.mod_eq_sub_mod hh, Nat.mod_eq_of_lt hl,
        Nat.cast_sub hh, Nat.cast_add]
      dsimp [N]
      ring
    · rw [decide_eq_false hh, nextBalance, Nat.mod_eq_of_lt (by omega : r+a < N), Nat.cast_add]
      ring

private theorem mechanical_run (a b i n : ℕ) (ha : 0 < a) (hb : 0 < b) :
    rotationRun a b (christoffelBalance a b (i+n)) (christoffelBalance a b i)
      ((List.range' i n).map (christoffelLetter a b)) := by
  induction n generalizing i with
  | zero => simp [rotationRun]
  | succ n ih =>
    have he : i+(n+1) = i+1+n := by omega
    rw [List.range'_succ, List.map_cons, he]
    refine ⟨(source_step a b i ha hb).1, ?_⟩
    rw [(source_step a b i ha hb).2]
    exact ih (i+1)

private theorem block_suffix {a d : ℕ} (hd : 0 < d) (hda : d ≤ a) (had : a.Coprime d)
    (j n : ℕ) (hjn : j+n ≤ d) :
    let blocks := (List.range' j n).map (blockPairs a d)
    BalancedBlocks a d (blockResidue a d j) blocks ∧
      rotationRun a ((a : ℤ)+d) (blockResidue a d (j+n)) (blockResidue a d j) (wordOfBlocks blocks) ∧
      blockResidue a d j + blocks.sum*d = n*a + blockResidue a d (j+n) := by
  induction n generalizing j with
  | zero => simp [BalancedBlocks, rotationRun, wordOfBlocks]
  | succ n ih =>
    have he : j+(n+1) = j+1+n := by omega
    obtain ⟨hbal, hrun, hsum⟩ := ih (j+1) (by omega)
    have hrot := block_rotation a d j hd hda
    have hsmall := (block_residue_interior a d (j+1) hd (by omega)).2
    have hpos := block_residue_pos hd had (show j < d by omega)
    have hnext : blockResidue a d j + blockPairs a d j*d-a =
        blockResidue a d (j+1) := by omega
    simp only [List.range'_succ, List.map_cons, BalancedBlocks, wordOfBlocks, List.flatMap_cons,
      List.sum_cons, Nat.add_mul, he, hnext]
    refine ⟨⟨by omega, by omega, hbal⟩, ?_, ?_⟩
    · have hh := rotation_alternating a d (blockResidue a d j) (blockPairs a d j)
        hpos (by omega) (by omega)
      rw [hnext] at hh
      exact rotation_append _ _ _ _ hh hrun
    · rw [Nat.succ_mul]
      omega

private theorem countD_append (xs ys : List Bool) :
    countD (xs++ys) = countD xs + countD ys := by
  induction xs with
  | nil => simp [countD]
  | cons l ls ih => cases l <;> simp [countD, nextCount, ih, add_comm, add_left_comm]

private theorem alternating_size (n : ℕ) :
    (alternatingWord n).length = 2*n+1 ∧ countD (alternatingWord n) = n := by
  induction n with
  | zero => decide
  | succ n ih =>
    simp [alternatingWord, countD, nextCount, ih.1, ih.2]
    omega

private theorem block_word_size (ls : List ℕ) :
    (wordOfBlocks ls).length = 2*ls.sum+ls.length ∧ countD (wordOfBlocks ls) = ls.sum := by
  induction ls with
  | nil => simp [wordOfBlocks, countD]
  | cons l ls ih =>
    change (alternatingWord l ++ wordOfBlocks ls).length = _ ∧
      countD (alternatingWord l ++ wordOfBlocks ls) = _
    simp only [List.length_append, (alternating_size l).1,
      ih.1, countD_append, (alternating_size l).2, ih.2, List.sum_cons, List.length_cons,
      Nat.cast_add]
    constructor
    · omega
    · trivial

/-- Every reduced slope in the range of B1 has the explicit balanced
    decomposition of its lower mechanical internal word. -/
theorem christoffel_balanced_blocks {a b : ℕ} (hab : a.Coprime b) (h₁ : a < b) (h₂ : b < a+a) :
    let d := b-a
    let blocks := christoffelBlocks a d
    BalancedBlocks a d d blocks ∧
    christoffelInternal a b = wordOfBlocks blocks ∧
    countD (christoffelInternal a b) = (a : ℤ)-1 ∧
    ((christoffelInternal a b).length : ℤ) = (a : ℤ)+b-2 := by
  let d := b-a
  let blocks := christoffelBlocks a d
  have hd : 0 < d := by dsimp [d]; omega
  have hda : d ≤ a := by dsimp [d]; omega
  have hb : a+d = b := by dsimp [d]; omega
  have ha : 0 < a := by omega
  have had : a.Coprime d := by
    apply Nat.coprime_add_self_right.mp
    simpa only [Nat.add_comm d a, hb] using hab
  obtain ⟨hbal, hrun, hsum⟩ := block_suffix hd hda had 0 d (by omega)
  change BalancedBlocks a d (blockResidue a d 0) blocks at hbal
  change rotationRun a ((a : ℤ)+d) (blockResidue a d (0+d)) (blockResidue a d 0) (wordOfBlocks blocks) at hrun
  change blockResidue a d 0 + blocks.sum*d = d*a + blockResidue a d (0+d) at hsum
  rw [block_residue_start, zero_add, block_residue_end a hd] at hsum hrun
  rw [block_residue_start] at hbal
  have hb' : (a : ℤ)+d = b := by exact_mod_cast hb
  rw [hb'] at hrun
  have hmul : (1+blocks.sum)*d = a*d := by
    rw [Nat.add_mul, one_mul, hsum, add_zero, Nat.mul_comm]
  have hsum' : 1+blocks.sum = a := Nat.eq_of_mul_eq_mul_right hd hmul
  have hlen : blocks.length = d := by simp [blocks, christoffelBlocks]
  have hwordLen : (wordOfBlocks blocks).length = a+b-2 := by
    rw [(block_word_size blocks).1, hlen]
    omega
  have hstart : christoffelBalance a b 0 = (d : ℤ) := by
    have hlt : a < a+b := by omega
    simp [christoffelBalance, Nat.mod_eq_of_lt hlt, d, Nat.cast_sub h₁.le]
  have hw : christoffelInternal a b = wordOfBlocks blocks := by
    apply rotation_unique a b _ _ (r := (d : ℤ)) (s := christoffelBalance a b (a+b-2)) (t := 0)
    · simpa only [christoffelInternal, hstart, zero_add] using mechanical_run a b 0 (a+b-2) ha (by omega)
    · exact hrun
    · simp [christoffelInternal, hwordLen]
  refine ⟨hbal, hw, ?_, ?_⟩
  · rw [hw, (block_word_size blocks).2]
    omega
  · rw [hw, hwordLen]
    omega

/-- The residue is the exact balance after the first `j` blocks, including
    the terminal balance zero at `j = d`. -/
theorem christoffel_block_prefix_balance {a d j : ℕ} (hd : 0 < d) (hda : d ≤ a)
    (had : a.Coprime d) (hj : j ≤ d) :
    balanceAfter a ((a : ℤ)+d) d (wordOfBlocks ((christoffelBlocks a d).take j)) =
      blockResidue a d j := by
  have hr := (block_suffix hd hda had 0 j (by omega)).2.1
  rw [block_residue_start, zero_add] at hr
  have ht : (christoffelBlocks a d).take j = (List.range' 0 j).map (blockPairs a d) := by
    rw [christoffelBlocks, ← List.map_take, List.take_range'_of_length_ge hj]
  rw [ht]
  exact rotation_balance _ _ _ hr

/-- The coefficient comparison needs only the slope and the height bound.
    The block list and its balance conditions are constructed from the slope. -/
theorem christoffel_coeff_eq_compressed_blocks {a b : ℕ} (hab : a.Coprime b)
    (hlt : a < b) (h₂ : b < a+a) (p : ℕ × ℕ) (hpos : 0 < heightUV a b p)
    (hsmall : heightUV a b p < a) :
    let d := b-a
    let blocks := christoffelBlocks a d
    cohnUV (christoffelInternal a b) p =
      ((!![1, 1; 0, 0] * compressedBlocks a d d blocks *
        !![1, 0; 1, 0] : PolynomialTransfer) 0 0).coeff (heightUV a b p).toNat := by
  obtain ⟨hbal, hw, hcount, hlength⟩ := christoffel_balanced_blocks hab hlt h₂
  rw [hw] at hcount hlength ⊢
  exact cohn_coeff_eq_compressed_blocks hab hlt _ hbal hcount hlength p hpos hsmall

#print axioms block_residue_start
#print axioms block_residue_end
#print axioms block_residue_interior
#print axioms block_rotation
#print axioms christoffel_balanced_blocks
#print axioms christoffel_block_prefix_balance
#print axioms christoffel_coeff_eq_compressed_blocks

end AIMath.Markov
