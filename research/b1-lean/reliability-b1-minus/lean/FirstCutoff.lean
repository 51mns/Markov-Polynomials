import CohnSupport

namespace AIMath.Markov

open Polynomial

noncomputable section

abbrev BlockPair := PolynomialTransfer × PolynomialTransfer

/-- The ordered sum with exactly one block difference inserted, with the
    unchanged factors all taken from the reference product. -/
def firstCutoffCorrection : List BlockPair → PolynomialTransfer
  | [] => 0
  | (p,q) :: rest => (p-q) * (rest.map Prod.snd).prod + q * firstCutoffCorrection rest

private theorem cutoff_square_zero {a b : ℕ} (hb : b ≤ 2*a)
    (p q : Polynomial ℤ) (hp : cutoffMap ℤ a p = 0) (hq : cutoffMap ℤ a q = 0) :
    cutoffMap ℤ b p * cutoffMap ℤ b q = 0 := by
  obtain ⟨p', e₁⟩ := cutoff_dvd_of_zero hp
  obtain ⟨q', e₂⟩ := cutoff_dvd_of_zero hq
  rw [e₁, e₂, map_mul, map_mul, mul_mul_mul_comm,
    cutoff_monomial_mul_zero (R := ℤ) (show b ≤ a+a by omega), zero_mul]

private theorem cutoff_matrix_square_zero {a b : ℕ} (hb : b ≤ 2*a)
    (p q : PolynomialTransfer) (hp : (cutoffMap ℤ a).mapMatrix p = 0)
    (hq : (cutoffMap ℤ a).mapMatrix q = 0) :
    (cutoffMap ℤ b).mapMatrix p * (cutoffMap ℤ b).mapMatrix q = 0 := by
  ext i j
  rw [Matrix.mul_apply, Matrix.zero_apply]
  apply Finset.sum_eq_zero
  intro k _
  apply cutoff_square_zero hb
  · exact congrArg (fun M => M i k) hp
  · exact congrArg (fun M => M k j) hq

/-- In the first cutoff window, every contribution with two block
    differences vanishes. This identity preserves the full matrix. -/
theorem first_cutoff_single_insertion {a b : ℕ} (hb : b ≤ 2*a) (xs : List BlockPair)
    (hx : ∀ x ∈ xs, (cutoffMap ℤ a).mapMatrix x.1 = (cutoffMap ℤ a).mapMatrix x.2) :
    (cutoffMap ℤ b).mapMatrix ((xs.map Prod.fst).prod) =
      (cutoffMap ℤ b).mapMatrix ((xs.map Prod.snd).prod + firstCutoffCorrection xs) := by
  induction xs with
  | nil => simp [firstCutoffCorrection]
  | cons x xs ih =>
    let p := (xs.map Prod.fst).prod
    let q := (xs.map Prod.snd).prod
    let f : PolynomialTransfer →+* Matrix (Fin 2) (Fin 2) _ := (cutoffMap ℤ b).mapMatrix
    have hs : ∀ y ∈ xs, (cutoffMap ℤ a).mapMatrix y.1 = (cutoffMap ℤ a).mapMatrix y.2 :=
      fun y hy => hx y (List.mem_cons_of_mem _ hy)
    have ht : (cutoffMap ℤ a).mapMatrix p = (cutoffMap ℤ a).mapMatrix q := by
      simp only [p, q, map_list_prod, List.map_map]
      congr 1
      exact List.map_congr_left hs
    have hz : f (x.1-x.2) * f (p-q) = 0 := by
      apply cutoff_matrix_square_zero hb
      · rw [map_sub, hx x List.mem_cons_self, sub_self]
      · rw [map_sub, ht, sub_self]
    have hi : f (p-q) = f (firstCutoffCorrection xs) := by
      rw [map_sub, ih hs, map_add, add_sub_cancel_left]
    change f (x.1*p) = f (x.2*q + ((x.1-x.2)*q + x.2*firstCutoffCorrection xs))
    calc
      _ = f (x.2*q + ((x.1-x.2)*q + x.2*(p-q)) + (x.1-x.2)*(p-q)) := by
        congr 1
        noncomm_ring
      _ = _ := by
        simp only [map_mul, map_add]
        rw [hz, add_zero, hi]

/-- The actual coefficient above the cutoff is still read off from the
    uncompressed ordered polynomial product at every height in `(a,b)`. -/
theorem christoffel_coeff_first_cutoff_window {a b : ℕ} (hab : a.Coprime b)
    (hlt : a < b) (h₂ : b < a+a) (p : ℕ × ℕ)
    (hlo : (a : ℤ) < heightUV a b p) (hhi : heightUV a b p < b) :
    cohnUV (christoffelInternal a b) p =
      (sandwich (uncompressedBlocks a (b-a) (b-a) (christoffelBlocks a (b-a)))).coeff
        (heightUV a b p).toNat := by
  let c := cohnUV (christoffelInternal a b)
  let h := heightUV a b p
  have hproj : heightProjection a b c h = c p := by
    classical
    rw [heightProjection, Finsupp.mapDomain, Finsupp.sum_apply, Finsupp.sum_eq_single p,
      Finsupp.single_eq_same]
    · intro q _ hqp
      apply Finsupp.single_eq_of_ne'
      exact fun he => hqp (height_fiber_unique_first_cutoff hab hlt h₂ p q hlo hhi he)
    · intro _
      simp
  rw [← hproj, christoffel_height_projection_polynomial hab hlt h₂]
  have hc : (h.toNat : ℤ) = h := Int.toNat_of_nonneg (by omega)
  change _ = (sandwich _).coeff h.toNat
  rw [← toLaurent_coefficient, hc]

/-- True ordered blocks paired with their geometric references. -/
def christoffelBlockPairs (a d j n : ℕ) : List BlockPair :=
  (List.range' j n).map fun k =>
    (alternatingPolynomialProduct a d (blockResidue a d k) (blockPairs a d k),
      residueLower a d k * residueUpper a d (k+1))

private theorem christoffel_pairs_prod (a d j n : ℕ) (hd : 0 < d) (hda : d ≤ a) :
    ((christoffelBlockPairs a d j n).map Prod.fst).prod =
      uncompressedBlocks a d (blockResidue a d j) ((List.range' j n).map (blockPairs a d)) ∧
    ((christoffelBlockPairs a d j n).map Prod.snd).prod = residueBlocks a d j n := by
  induction n generalizing j with
  | zero => exact ⟨rfl, rfl⟩
  | succ n ih =>
    have h := block_rotation a d j hd hda
    have e : blockResidue a d j + blockPairs a d j*d-a = blockResidue a d (j+1) := by omega
    have hi := ih (j+1)
    simp only [christoffelBlockPairs, List.range'_succ, List.map_cons, List.prod_cons] at hi ⊢
    constructor
    · rw [uncompressedBlocks, e, hi.1]
    · rw [residueBlocks, hi.2]

private theorem christoffel_pair_same (a d k : ℕ) (hd : 0 < d) (hda : d ≤ a) :
    (cutoffMap ℤ a).mapMatrix
        (alternatingPolynomialProduct a d (blockResidue a d k) (blockPairs a d k)) =
      (cutoffMap ℤ a).mapMatrix (residueLower a d k * residueUpper a d (k+1)) := by
  let r := blockResidue a d k
  let s := blockResidue a d (k+1)
  let n := blockPairs a d k
  have h := map_compress_shear_below_cutoff (R := ℤ) a _
    (alternating_heights_pairwise a d r n)
  have e : (cutoffMap ℤ a).mapMatrix (alternatingPolynomialProduct a d r n) =
      (cutoffMap ℤ a).mapMatrix (lowerShear (blockLower a d r n) * upperShear (blockUpper a d r n)) := by
    simpa only [alternatingPolynomialProduct, List.map_map, Function.comp_def, blockLower, blockUpper] using h
  obtain ⟨hl, hu⟩ := block_arguments_below_cutoff a d r n s hd
    (strip_residue_le a d k hd) (strip_residue_le a d (k+1) hd) (block_rotation a d k hd hda)
  rw [e, map_mul, map_mul, residueLower, residueUpper, map_lower a, map_upper a]
  · simpa only [stripE, mul_right_comm (2 : Polynomial ℤ) (X^(d-s))] using hu
  · simpa only [stripE, mul_right_comm (2 : Polynomial ℤ) (X^r)] using hl

/-- The exact difference from the common geometric transfer, with all
    true ordered block differences retained. -/
def christoffelCutoffCorrection (a d : ℕ) : Polynomial ℤ :=
  sandwich (firstCutoffCorrection (christoffelBlockPairs a d 0 d))

theorem christoffel_projection_coeff_correction {a d h : ℕ} (hd : 0 < d) (hda : d ≤ a)
    (hh : h < a+d) :
    (sandwich (uncompressedBlocks a d d (christoffelBlocks a d))).coeff h =
      (residueStrip a d).coeff h + (christoffelCutoffCorrection a d).coeff h := by
  have e := first_cutoff_single_insertion (show a+d ≤ 2*a by omega) (christoffelBlockPairs a d 0 d) (by
    intro x hx
    obtain ⟨k, _, rfl⟩ := List.mem_map.mp hx
    exact christoffel_pair_same a d k hd hda)
  rw [(christoffel_pairs_prod a d 0 d hd hda).1, (christoffel_pairs_prod a d 0 d hd hda).2,
    block_residue_start, ← christoffelBlocks] at e
  rw [← coeff_add]
  apply coeff_eq_of_cutoff_eq hh
  have he : sandwich (residueBlocks a d 0 d + firstCutoffCorrection (christoffelBlockPairs a d 0 d)) =
      residueStrip a d + christoffelCutoffCorrection a d := by
    unfold sandwich christoffelCutoffCorrection
    rw [mul_add, add_mul, Matrix.add_apply, outside_residue_blocks a d hd]
    rfl
  rw [← he]
  change ((cutoffMap ℤ (a+d)).mapMatrix (!![1,1;0,0] * uncompressedBlocks a d d (christoffelBlocks a d) *
      !![1,0;1,0])) 0 0 =
    ((cutoffMap ℤ (a+d)).mapMatrix (!![1,1;0,0] *
      (residueBlocks a d 0 d + firstCutoffCorrection (christoffelBlockPairs a d 0 d)) *
      !![1,0;1,0])) 0 0
  simp only [map_mul, e]

/-- A coefficient above the cutoff agrees with the geometric transfer plus
    the single-insertion correction, at the original bivariate position. -/
theorem christoffel_coeff_first_cutoff_correction {a b : ℕ} (hab : a.Coprime b)
    (hlt : a < b) (h₂ : b < a+a) (p : ℕ × ℕ)
    (hlo : (a : ℤ) < heightUV a b p) (hhi : heightUV a b p < b) :
    let d := b-a
    let h := (heightUV a b p).toNat
    cohnUV (christoffelInternal a b) p =
      (residueStrip a d).coeff h + (christoffelCutoffCorrection a d).coeff h := by
  dsimp only
  rw [christoffel_coeff_first_cutoff_window hab hlt h₂ p hlo hhi]
  exact christoffel_projection_coeff_correction (by omega) (by omega) (by omega)

/-- Joined reference series in the true height variable. -/
def rationalBandCoeff (a d h : ℕ) : ℤ :=
  ∑ m ∈ Finset.range (d+1),
    if (a*m)%d = h%d then PowerSeries.coeff (h/d) (bandSeries a d m) else 0

theorem residueStrip_coeff_eq_rationalBand {a d h : ℕ} (hd : 2 ≤ d) (hda : d ≤ a)
    (hh : h < a+d) : (residueStrip a d).coeff h = rationalBandCoeff a d h := by
  have hdpos : 0 < d := by omega
  have hc : a+d ≤ d*a := by
    have hm := Nat.mul_le_mul_right a hd
    omega
  have he := (residueStrip_eq_paths_at a d (a+d) hdpos hc).trans
    (strip_eq_occupancy_bands_at a d (a+d) hdpos hda hc)
  rw [coeff_eq_of_cutoff_eq hh he]
  exact fullBand_coeff_eq_series_at a d h hdpos ((Nat.div_lt_iff_lt_mul hdpos).mpr ((hh.trans_le hc).trans_eq (Nat.mul_comm d a)))

/-- Exact difference from the rational band coefficient at every actual
    bivariate position of height strictly between `a` and `b`. -/
theorem christoffel_coeff_first_cutoff_rational {a b : ℕ} (hab : a.Coprime b)
    (hd : 2 ≤ b-a) (h₂ : b < a+a) (p : ℕ × ℕ)
    (hlo : (a : ℤ) < heightUV a b p) (hhi : heightUV a b p < b) :
    let d := b-a
    let h := (heightUV a b p).toNat
    cohnUV (christoffelInternal a b) p =
      rationalBandCoeff a d h + (christoffelCutoffCorrection a d).coeff h := by
  dsimp only
  rw [christoffel_coeff_first_cutoff_correction hab (by omega) h₂ p hlo hhi,
    residueStrip_coeff_eq_rationalBand hd (by omega) (by omega)]

#print axioms first_cutoff_single_insertion
#print axioms christoffel_coeff_first_cutoff_window
#print axioms christoffel_projection_coeff_correction
#print axioms christoffel_coeff_first_cutoff_correction
#print axioms residueStrip_coeff_eq_rationalBand
#print axioms christoffel_coeff_first_cutoff_rational

end

end AIMath.Markov
