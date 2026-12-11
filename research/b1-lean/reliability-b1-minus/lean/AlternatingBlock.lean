import ShearTransfer
import CutoffCompression

namespace AIMath.Markov

open LaurentPolynomial Polynomial

noncomputable section

/-- Heights of the shears in `(AD)^n A`, starting at balance `r` and with
    the two letter counts differing by `d`. -/
def alternatingHeights (a d r : ℕ) : ℕ → List (Bool × ℕ)
  | 0 => [(false, r), (true, a+d-r)]
  | n+1 => (false, r) :: (true, a+d-r) :: (true, a-r) :: (false, r) ::
    alternatingHeights a d (r+d) n

def alternatingWord : ℕ → List Bool
  | 0 => [false]
  | n+1 => false :: true :: alternatingWord n

private theorem lower_height_ge (a d r n : ℕ) (f : Bool × ℕ)
    (hf : f ∈ alternatingHeights a d r n) (hfLower : f.1 = false) : r ≤ f.2 := by
  induction n generalizing r with
  | zero =>
    simp [alternatingHeights] at hf
    rcases hf with rfl | rfl
    · exact le_rfl
    · simp at hfLower
  | succ n ih =>
    simp only [alternatingHeights, List.mem_cons] at hf
    rcases hf with rfl | rfl | rfl | rfl | hg
    · exact le_rfl
    · simp at hfLower
    · simp at hfLower
    · exact le_rfl
    · exact (Nat.le_add_right r d).trans (ih (r+d) hg)

private theorem bound_upper_pair {a e r : ℕ} (he : a ≤ e+r)
    (fs : List (Bool × ℕ)) (hfs : ∀ f ∈ fs, f.1 = false → r ≤ f.2) :
    ∀ f ∈ fs, (true : Bool) = true → f.1 = false → a ≤ e+f.2 := by
  intro f hf _ h
  exact he.trans (Nat.add_le_add_left (hfs f hf h) e)

/-- In an alternating block, every inverted upper/lower pair has total
    height at least the cutoff `a`. -/
theorem alternating_heights_pairwise (a d r n : ℕ) :
    (alternatingHeights a d r n).Pairwise
      (fun f g => f.1 = true → g.1 = false → a ≤ f.2+g.2) := by
  induction n generalizing r with
  | zero => simp [alternatingHeights, List.pairwise_cons]
  | succ n ih =>
    simp only [alternatingHeights]
    apply List.pairwise_cons.mpr
    refine ⟨by simp, List.pairwise_cons.mpr ⟨?_, ?_⟩⟩
    · apply bound_upper_pair (r := r) (by omega)
      intro f hf h
      simp only [List.mem_cons] at hf
      rcases hf with rfl | rfl | hf
      · simp at h
      · exact le_rfl
      · exact (Nat.le_add_right r d).trans (lower_height_ge a d (r+d) n f hf h)
    · refine List.pairwise_cons.mpr ⟨?_, List.pairwise_cons.mpr ⟨by simp, ih (r+d)⟩⟩
      apply bound_upper_pair (r := r) (by omega)
      intro f hf h
      simp only [List.mem_cons] at hf
      rcases hf with rfl | hf
      · exact le_rfl
      · exact (Nat.le_add_right r d).trans (lower_height_ge a d (r+d) n f hf h)

def alternatingPolynomialProduct (a d r n : ℕ) :
    Matrix (Fin 2) (Fin 2) (Polynomial ℤ) :=
  ((alternatingHeights a d r n).map (fun f => shearFactor (monomialFactor ℤ f))).prod

private theorem map_lower_pow (r : ℕ) :
    (Polynomial.toLaurent : Polynomial ℤ →+* LaurentPolynomial ℤ).mapMatrix (lowerShear (X^r)) =
      lower (T (r : ℤ)) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [lowerShear, lower, Polynomial.toLaurent_X_pow]

private theorem map_upper_pow (r : ℕ) :
    (Polynomial.toLaurent : Polynomial ℤ →+* LaurentPolynomial ℤ).mapMatrix (upperShear (X^r)) =
      upper (T (r : ℤ)) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [upperShear, upper, Polynomial.toLaurent_X_pow]

/-- The polynomial block is the actual Laurent shear product whenever the
    final A starts at balance at most `a+d`. The preceding AD pairs then
    start at balance at most `a`. -/
theorem alternating_block_laurent (a d r n : ℕ) (hr : r+n*d ≤ a+d) :
    (Polynomial.toLaurent : Polynomial ℤ →+* LaurentPolynomial ℤ).mapMatrix
      (alternatingPolynomialProduct a d r n) =
    shearProduct a ((a : ℤ)+d) r (alternatingWord n) := by
  induction n generalizing r with
  | zero =>
    have hr' : r ≤ a+d := by omega
    simp only [alternatingPolynomialProduct, alternatingHeights, alternatingWord, List.map_cons,
      List.map_nil, List.prod_cons, List.prod_nil, mul_one, monomialFactor, shearFactor,
      ite_true, Bool.false_eq_true, if_false, map_mul, map_lower_pow, map_upper_pow,
      Nat.cast_sub hr', Nat.cast_add, shearProduct, shearLetter]
  | succ n ih =>
    have hr₁ : r ≤ a := by rw [Nat.succ_mul] at hr; omega
    have hr₂ : r ≤ a+d := by omega
    have htail : r+d+n*d ≤ a+d := by rw [Nat.succ_mul] at hr; omega
    have hex : ((r : ℤ)-a) + ((a : ℤ)+d) = (r+d : ℕ) := by push_cast; ring
    have hex' : (a : ℤ) + ((r : ℤ)-a) = r := by ring
    have hex'' : -((r : ℤ)-a) = (a : ℤ)-r := by ring
    simp only [alternatingPolynomialProduct, alternatingHeights, alternatingWord, List.map_cons,
      List.prod_cons, monomialFactor, shearFactor, ite_true, Bool.false_eq_true, if_false,
      map_mul, map_lower_pow, map_upper_pow, Nat.cast_sub hr₁, Nat.cast_sub hr₂, Nat.cast_add,
      shearProduct, shearLetter, nextBalance, hex, hex', hex'']
    change _ * (_ * (_ * (_ * (Polynomial.toLaurent :
      Polynomial ℤ →+* LaurentPolynomial ℤ).mapMatrix (alternatingPolynomialProduct a d (r+d) n)))) = _
    rw [ih _ htail]
    simp only [Nat.cast_add, mul_assoc]

/-- The entrywise compression of the alternating Christoffel block preserves
    all degrees below `a`. -/
theorem alternating_block_coeff_below_cutoff (a d r n k : ℕ) (hk : k < a) (i j : Fin 2) :
    (alternatingPolynomialProduct a d r n i j).coeff k =
      ((lowerShear (lowerSum ((alternatingHeights a d r n).map (monomialFactor ℤ))) *
        upperShear (upperSum ((alternatingHeights a d r n).map (monomialFactor ℤ)))) i j).coeff k := by
  simpa only [alternatingPolynomialProduct, List.map_map, Function.comp_def] using
    compress_shear_coeff_below_cutoff (R := ℤ) a _ (alternating_heights_pairwise a d r n) hk i j

#print axioms alternating_heights_pairwise
#print axioms alternating_block_laurent
#print axioms alternating_block_coeff_below_cutoff

end

end AIMath.Markov
