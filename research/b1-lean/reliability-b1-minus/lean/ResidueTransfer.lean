import GeometricBlocks

namespace AIMath.Markov

open Polynomial

noncomputable section

def stripE (a d : ℕ) : Polynomial ℤ := 2 * geometricKernel a d

def stripK (a d : ℕ) : Polynomial ℤ := 1 + stripE a d * X^d

def residueLower (a d j : ℕ) : PolynomialTransfer :=
  lowerShear (stripE a d * X^(blockResidue a d j))

def residueUpper (a d j : ℕ) : PolynomialTransfer :=
  upperShear (stripE a d * X^(d-blockResidue a d j))

def residueBlocks (a d j : ℕ) : ℕ → PolynomialTransfer
  | 0 => 1
  | n+1 => residueLower a d j * residueUpper a d (j+1) * residueBlocks a d (j+1) n

theorem strip_residue_le (a d j : ℕ) (hd : 0 < d) : blockResidue a d j ≤ d := by
  by_cases hj : j = 0
  · simp [hj, block_residue_start]
  · exact (block_residue_interior a d j hd hj).2.le

theorem map_lower (a : ℕ) {p q : Polynomial ℤ}
    (h : cutoffMap ℤ a p = cutoffMap ℤ a q) :
    (cutoffMap ℤ a).mapMatrix (lowerShear p) = (cutoffMap ℤ a).mapMatrix (lowerShear q) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [lowerShear, h]

theorem map_upper (a : ℕ) {p q : Polynomial ℤ}
    (h : cutoffMap ℤ a p = cutoffMap ℤ a q) :
    (cutoffMap ℤ a).mapMatrix (upperShear p) = (cutoffMap ℤ a).mapMatrix (upperShear q) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [upperShear, h]

/-- Every explicit Christoffel block may be replaced by its common geometric
    kernel while retaining the full matrix, with the factors in order. -/
theorem residue_blocks_below_cutoff (a d j n : ℕ) (hd : 0 < d) (hda : d ≤ a) :
    (cutoffMap ℤ a).mapMatrix (compressedBlocks a d (blockResidue a d j)
        ((List.range' j n).map (blockPairs a d))) =
      (cutoffMap ℤ a).mapMatrix (residueBlocks a d j n) := by
  induction n generalizing j with
  | zero => rfl
  | succ n ih =>
    let r := blockResidue a d j
    let s := blockResidue a d (j+1)
    let p := blockPairs a d j
    have hrot : r+p*d = a+s := block_rotation a d j hd hda
    have hnext : r+p*d-a = s := by omega
    have ⟨hl, hu⟩ := block_arguments_below_cutoff a d r p s hd
      (strip_residue_le a d j hd) (strip_residue_le a d (j+1) hd) hrot
    rw [List.range'_succ, List.map_cons]
    change (cutoffMap ℤ a).mapMatrix (lowerShear (blockLower a d r p) *
      upperShear (blockUpper a d r p) * compressedBlocks a d (r+p*d-a)
        ((List.range' (j+1) n).map (blockPairs a d))) = _
    rw [residueBlocks, hnext]
    simp only [map_mul, ih, residueLower, residueUpper, ← show blockResidue a d j = r by rfl,
      ← show blockResidue a d (j+1) = s by rfl]
    have hl' : cutoffMap ℤ a (blockLower a d r p) = cutoffMap ℤ a (stripE a d * X^r) := by
      simpa only [stripE, mul_right_comm (2 : Polynomial ℤ) (X^r)] using hl
    have hu' : cutoffMap ℤ a (blockUpper a d r p) = cutoffMap ℤ a (stripE a d * X^(d-s)) := by
      simpa only [stripE, mul_right_comm (2 : Polynomial ℤ) (X^(d-s))] using hu
    rw [map_lower a hl', map_upper a hu']

/-- Interior transitions have one factor for each of the positive residues
    in Christoffel order. The endpoints are kept separate. -/
def residueCore (a d j : ℕ) : ℕ → PolynomialTransfer
  | 0 => 1
  | n+1 => residueUpper a d j * residueLower a d j * residueCore a d (j+1) n

private theorem residueBlocks_separate (a d j n : ℕ) :
    residueBlocks a d j (n+1) = residueLower a d j * residueCore a d (j+1) n *
      residueUpper a d (j+n+1) := by
  induction n generalizing j with
  | zero => simp [residueBlocks, residueCore]
  | succ n ih =>
    rw [residueBlocks, ih, residueCore]
    rw [show j+1+n+1 = j+(n+1)+1 by omega]
    simp only [mul_assoc]

def stripLeft (a d : ℕ) : PolynomialTransfer := !![stripK a d, 1; 0, 0]

def stripRight (a d : ℕ) : PolynomialTransfer := !![stripK a d, 0; 1, 0]

def residueStrip (a d : ℕ) : Polynomial ℤ :=
  (stripLeft a d * residueCore a d 1 (d-1) * stripRight a d) 0 0

theorem outside_residue_blocks (a d : ℕ) (hd : 0 < d) :
    (!![1, 1; 0, 0] * residueBlocks a d 0 d * !![1, 0; 1, 0] : PolynomialTransfer) =
      stripLeft a d * residueCore a d 1 (d-1) * stripRight a d := by
  have h := residueBlocks_separate a d 0 (d-1)
  simp only [zero_add, Nat.sub_add_cancel hd] at h
  have hleft : (!![1, 1; 0, 0] : PolynomialTransfer) * residueLower a d 0 = stripLeft a d := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, residueLower, lowerShear, stripLeft, stripK,
        block_residue_start]
  have hright : residueUpper a d d * (!![1, 0; 1, 0] : PolynomialTransfer) = stripRight a d := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, residueUpper, upperShear, stripRight, stripK,
        block_residue_end a hd]
  rw [h, ← hleft, ← hright]
  simp only [mul_assoc]

private theorem kernel_diagonal {R : Type*} [CommRing R] (e t : R)
    (h : e*(1-t) = 2) : 1+e^2*t = (1+e*t)^2 := by
  linear_combination (e*t) * h

/-- The interior factors have diagonal weights `K^2, 1` in the cutoff
    quotient, and retain their two different off-diagonal residues. -/
theorem residue_step_at (a d j c : ℕ) (hd : 0 < d) (hc : c ≤ d*a) :
    (cutoffMap ℤ c).mapMatrix (residueUpper a d j * residueLower a d j) =
      (cutoffMap ℤ c).mapMatrix (!![stripK a d ^ 2, stripE a d * X^(d-blockResidue a d j);
        stripE a d * X^(blockResidue a d j), (1 : Polynomial ℤ)]) := by
  have hp : (X : Polynomial ℤ)^(d-blockResidue a d j) * X^(blockResidue a d j) = X^d := by
    rw [← pow_add, Nat.sub_add_cancel (strip_residue_le a d j hd)]
  have he : cutoffMap ℤ c (stripE a d * (1-X^d)) = 2 := by
    rw [stripE, mul_assoc, map_mul, geometricKernel_inverse_at a d c hc, mul_one, map_ofNat]
  have he' : cutoffMap ℤ c (stripE a d) * (1-cutoffMap ℤ c (X^d)) = 2 := by
    simpa only [map_mul, map_sub, map_one] using he
  have hdiag := kernel_diagonal _ _ he'
  have hp' : cutoffMap ℤ c (X^(d-blockResidue a d j)) *
      cutoffMap ℤ c (X^(blockResidue a d j)) = cutoffMap ℤ c (X^d) := by
    rw [← map_mul, hp]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [residueUpper, residueLower, upperShear, lowerShear]
  calc
    _ = 1 + cutoffMap ℤ c (stripE a d)^2 *
        (cutoffMap ℤ c (X^(d-blockResidue a d j)) * cutoffMap ℤ c (X^(blockResidue a d j))) := by
      simp only [map_pow]
      ring
    _ = cutoffMap ℤ c (stripK a d)^2 := by rw [hp']; simpa only [stripK, map_add, map_one, map_mul] using hdiag

theorem residue_step_below_cutoff (a d j : ℕ) (hd : 0 < d) :
    (cutoffMap ℤ a).mapMatrix (residueUpper a d j * residueLower a d j) =
      (cutoffMap ℤ a).mapMatrix (!![stripK a d ^ 2, stripE a d * X^(d-blockResidue a d j);
        stripE a d * X^(blockResidue a d j), (1 : Polynomial ℤ)]) :=
  residue_step_at a d j a hd (by
    simpa using Nat.mul_le_mul_right a (show 1 ≤ d by omega))

/-- The actual mechanical word's coefficient equals the residue transfer
    coefficient at every positive height below the first cutoff. -/
theorem christoffel_coeff_eq_residue_strip {a b : ℕ} (hab : a.Coprime b) (hlt : a < b)
    (h₂ : b < a+a) (p : ℕ × ℕ) (hpos : 0 < heightUV a b p) (hsmall : heightUV a b p < a) :
    cohnUV (christoffelInternal a b) p = (residueStrip a (b-a)).coeff (heightUV a b p).toNat := by
  let d := b-a
  have hd : 0 < d := by dsimp [d]; omega
  have hda : d ≤ a := by dsimp [d]; omega
  rw [christoffel_coeff_eq_compressed_blocks hab hlt h₂ p hpos hsmall]
  have hk : (heightUV a b p).toNat < a := by omega
  apply coeff_eq_of_cutoff_eq hk
  have h := residue_blocks_below_cutoff a d 0 d hd hda
  rw [block_residue_start] at h
  change (cutoffMap ℤ a).mapMatrix (!![1, 1; 0, 0] * compressedBlocks a d d
    (christoffelBlocks a d) * !![1, 0; 1, 0]) 0 0 = _
  simp only [christoffelBlocks, map_mul, h]
  rw [← map_mul, ← map_mul, outside_residue_blocks a d hd]
  rfl

#print axioms residue_blocks_below_cutoff
#print axioms residue_step_below_cutoff
#print axioms christoffel_coeff_eq_residue_strip

end

end AIMath.Markov
