import AlternatingBlock
import CohnProjection

namespace AIMath.Markov

open LaurentPolynomial Polynomial

noncomputable section

/-- The final A of each block starts between balances `a` and `a+d`.
    Its new nonnegative balance is the start of the next block. -/
def BalancedBlocks (a d : ℕ) (r : ℕ) : List ℕ → Prop
  | [] => True
  | n :: ns => a ≤ r+n*d ∧ r+n*d ≤ a+d ∧ BalancedBlocks a d (r+n*d-a) ns

def wordOfBlocks (blocks : List ℕ) : List Bool :=
  blocks.flatMap alternatingWord

abbrev PolynomialTransfer := Matrix (Fin 2) (Fin 2) (Polynomial ℤ)

def uncompressedBlocks (a d r : ℕ) : List ℕ → PolynomialTransfer
  | [] => 1
  | n :: ns => alternatingPolynomialProduct a d r n * uncompressedBlocks a d (r+n*d-a) ns

def compressedBlocks (a d r : ℕ) : List ℕ → PolynomialTransfer
  | [] => 1
  | n :: ns =>
    let factors := (alternatingHeights a d r n).map (monomialFactor ℤ)
    lowerShear (lowerSum factors) * upperShear (upperSum factors) *
      compressedBlocks a d (r+n*d-a) ns

private theorem alternating_word_length (n : ℕ) : (alternatingWord n).length = 2*n+1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [alternatingWord, List.length_cons, ih]
    omega

private theorem alternating_word_count (n : ℕ) : countD (alternatingWord n) = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [alternatingWord, countD, nextCount, ih]

private theorem balance_of_alternating_block (a d r n : ℕ) (ha : a ≤ r+n*d) :
    balanceAfter a ((a : ℤ)+d) r (alternatingWord n) = ((r+n*d-a : ℕ) : ℤ) := by
  rw [balanceAfter, alternating_word_length, alternating_word_count, Nat.cast_sub ha]
  push_cast
  ring

/-- Ordered multiplication of the verified polynomial blocks recovers the
    full Laurent shear product of their concatenated word. -/
theorem blocks_laurent (a d r : ℕ) (blocks : List ℕ) (hb : BalancedBlocks a d r blocks) :
    (Polynomial.toLaurent : Polynomial ℤ →+* LaurentPolynomial ℤ).mapMatrix
      (uncompressedBlocks a d r blocks) =
    shearProduct a ((a : ℤ)+d) r (wordOfBlocks blocks) := by
  induction blocks generalizing r with
  | nil => simp [uncompressedBlocks, wordOfBlocks, shearProduct]
  | cons n ns ih =>
    obtain ⟨hlo, hhi, hrest⟩ := hb
    simp only [uncompressedBlocks, map_mul, wordOfBlocks, List.flatMap_cons]
    rw [alternating_block_laurent a d r n hhi, ih _ hrest]
    rw [shearProduct_append, balance_of_alternating_block a d r n hlo]
    rfl

/-- Block compression preserves the product modulo the first cutoff. -/
theorem blocks_below_cutoff (a d r : ℕ) (blocks : List ℕ) :
    (cutoffMap ℤ a).mapMatrix (uncompressedBlocks a d r blocks) =
    (cutoffMap ℤ a).mapMatrix (compressedBlocks a d r blocks) := by
  induction blocks generalizing r with
  | nil => rfl
  | cons n ns ih =>
    simp only [uncompressedBlocks, compressedBlocks, map_mul]
    rw [ih, ← map_mul (cutoffMap ℤ a).mapMatrix]
    have hh := map_compress_shear_below_cutoff (R := ℤ) a _ (alternating_heights_pairwise a d r n)
    simpa only [alternatingPolynomialProduct, List.map_map, Function.comp_def] using
      congrArg (fun M => M * (cutoffMap ℤ a).mapMatrix (compressedBlocks a d (r+n*d-a) ns)) hh

def sandwich (p : PolynomialTransfer) : Polynomial ℤ :=
  (!![1, 1; 0, 0] * p * !![1, 0; 1, 0] : PolynomialTransfer) 0 0

theorem map_sandwich (p : PolynomialTransfer) :
    Polynomial.toLaurent (sandwich p) =
      (firstRow 1 * (Polynomial.toLaurent : Polynomial ℤ →+* LaurentPolynomial ℤ).mapMatrix p *
        firstColumn) 0 0 := by
  have hl : (Polynomial.toLaurent : Polynomial ℤ →+* LaurentPolynomial ℤ).mapMatrix
      (!![1, 1; 0, 0] : PolynomialTransfer) = firstRow 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [firstRow]
  have hr : (Polynomial.toLaurent : Polynomial ℤ →+* LaurentPolynomial ℤ).mapMatrix
      (!![1, 0; 1, 0] : PolynomialTransfer) = firstColumn := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [firstColumn]
  change ((Polynomial.toLaurent : Polynomial ℤ →+* LaurentPolynomial ℤ).mapMatrix
    (!![1, 1; 0, 0] * p * !![1, 0; 1, 0])) 0 0 = _
  rw [map_mul, map_mul, hl, hr]

theorem toLaurent_coefficient (q : Polynomial ℤ) (n : ℕ) :
    (Polynomial.toLaurent q) (n : ℤ) = q.coeff n := by
  rw [Polynomial.toLaurent_apply]
  change (Finsupp.mapDomain Int.ofNat q.toFinsupp) (Int.ofNat n) = _
  rw [Finsupp.mapDomain_apply Int.ofNat_injective]
  rfl

/-- For any valid alternating decomposition of the Cohn word, the original
    coefficient at positive height below the cutoff is the coefficient in
    the product of compressed polynomial blocks. -/
theorem cohn_coeff_eq_compressed_blocks {a b : ℕ} (hab : a.Coprime b) (hlt : a < b)
    (blocks : List ℕ) (hb : BalancedBlocks a (b-a) (b-a) blocks)
    (hcount : countD (wordOfBlocks blocks) = (a : ℤ)-1)
    (hlength : ((wordOfBlocks blocks).length : ℤ) = (a : ℤ)+b-2)
    (p : ℕ × ℕ) (hpos : 0 < heightUV a b p) (hsmall : heightUV a b p < a) :
    cohnUV (wordOfBlocks blocks) p =
      (sandwich (compressedBlocks a (b-a) (b-a) blocks)).coeff (heightUV a b p).toNat := by
  have hk : (heightUV a b p).toNat < a := by omega
  have hcast : (((heightUV a b p).toNat : ℕ) : ℤ) = heightUV a b p :=
    Int.toNat_of_nonneg hpos.le
  have hs := blocks_laurent a (b-a) (b-a) blocks hb
  simp only [Nat.cast_sub hlt.le, add_sub_cancel] at hs
  have hproj := cohn_uv_coeff_in_strip hab hlt _ hcount hlength p hpos hsmall
  rw [← hs, ← map_sandwich, ← hcast, toLaurent_coefficient] at hproj
  rw [hproj]
  apply coeff_eq_of_cutoff_eq hk
  let F := cutoffMap ℤ a
  have hcut : F.mapMatrix (uncompressedBlocks a (b-a) (b-a) blocks) =
      F.mapMatrix (compressedBlocks a (b-a) (b-a) blocks) :=
    blocks_below_cutoff a (b-a) (b-a) blocks
  change (F.mapMatrix (!![1, 1; 0, 0] * uncompressedBlocks a (b-a) (b-a) blocks *
    !![1, 0; 1, 0])) 0 0 = (F.mapMatrix
    (!![1, 1; 0, 0] * compressedBlocks a (b-a) (b-a) blocks * !![1, 0; 1, 0])) 0 0
  simp only [map_mul, hcut]

#print axioms blocks_laurent
#print axioms blocks_below_cutoff
#print axioms cohn_coeff_eq_compressed_blocks

end

end AIMath.Markov
