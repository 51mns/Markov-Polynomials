import MinusCutoffComparison
import MinusCutoffTop

namespace AIMath.Markov

open MvPolynomial

noncomputable section

private theorem plus_phase_parameter {a d : ℕ} (hd : 2 ≤ d) (ha : a ≡ 1 [MOD d]) :
    a = a/d*d+1 := by
  change a%d = 1%d at ha
  rw [Nat.mod_eq_of_lt (by omega : 1 < d)] at ha
  have h := Nat.mod_add_div a d
  rw [ha, Nat.mul_comm] at h
  omega

private theorem minus_phase_parameter {a d : ℕ} (hd : 2 ≤ d) (ha : a ≡ d-1 [MOD d]) :
    a = (a/d+1)*d-1 := by
  change a%d = (d-1)%d at ha
  rw [Nat.mod_eq_of_lt (by omega : d-1 < d)] at ha
  have h := Nat.mod_add_div a d
  rw [ha, Nat.mul_comm d] at h
  rw [Nat.add_mul, Nat.one_mul]
  omega

/-- All three directions in the minus phase, including the final degree
    of the first cutoff window. -/
theorem evw_b1_minus {a b i j p : ℕ} (hab : a.Coprime b)
    (hd : 2 ≤ b-a) (h₂ : b < a+a) (hp : 2 ≤ p) (ea : a = p*(b-a)-1)
    (turns : List Bool) (hlab : fareyLabel (0,1) (1,2) turns = (a,a+b))
    (ha : a ≡ (b-a)-1 [MOD (b-a)])
    (hpos : 0 < heightUV a b (i,j)) (hsmall : heightUV a b (i,j) < a)
    (hsup : evwProjectedCoeffs turns (i,j) ≠ 0) :
    let c := evwProjectedCoeffs turns
    c (i-1,j) * c (i+1,j) < (c (i,j))^2 ∧
    c (i,j-1) * c (i,j+1) < (c (i,j))^2 ∧
    c (i-1,j+1) * c (i+1,j-1) < (c (i,j))^2 := by
  let d := b-a
  have hlt : a < b := by omega
  have e := evwProjectedCoeffs_eq (by omega) (by omega) turns hlab
  rw [e] at hsup
  dsimp only
  rw [e]
  obtain ⟨hx, hy⟩ := coordinate_minors_actual hab hlt h₂ hpos hsmall hsup
  refine ⟨hx, hy, ?_⟩
  by_cases h : heightUV a b (i,j) < (d : ℕ)
  · exact diagonal_minor_lower_outside hab hlt h₂ hpos hsmall h hsup
  rcases lt_trichotomy (heightUV a b (i,j)+(d : ℕ)) a with hlo | he | hhi
  · exact diagonal_minor_upper_below_cutoff hab hlt h₂ hpos hlo (Or.inr ha) hsup
  · exact diagonal_minor_upper_at_cutoff hab hd h₂ (Or.inr ha) (by omega) he
  · let r := (heightUV a b (i,j)+(d : ℕ)).toNat-a
    have hr : 1 ≤ r := by dsimp only [r]; omega
    have hrd : r < d := by dsimp only [r]; omega
    by_cases hh : r+1 < d
    · exact diagonal_minor_minus_interior_cutoff hab hd h₂ hp ea (by omega)
        hsmall hr hh (by dsimp only [r]; omega)
    apply diagonal_minor_cutoff_of_nonpositive hab hd h₂ (Or.inr ha) (by omega) hsmall hhi
    change (sandwich (cutoffInsertion a d 0 d)).coeff r ≤ 0
    rw [show r = d-1 by omega, show a = p*d-1 from ea, cutoff_minus_scalar_last hp hd]
    have h2 : (2 : ℤ) ≤ d := by exact_mod_cast hd
    have h1 : (1 : ℤ) ≤ d := by omega
    have h3 : 0 ≤ ((d : ℤ)-2)*(p : ℤ)+2 := by
      have h4 := mul_nonneg (sub_nonneg.mpr h2) (Int.natCast_nonneg p)
      omega
    exact mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (sub_nonneg.mpr h1)) h3

/-- Published B1 for the coefficients of the EVW exchange numerator
    after setting the third variable equal to one. -/
theorem evw_b1_projected {a b i j : ℕ} (hab : a.Coprime b)
    (hd : 2 ≤ b-a) (h₂ : b < a+a)
    (ha : a ≡ 1 [MOD (b-a)] ∨ a ≡ (b-a)-1 [MOD (b-a)])
    (turns : List Bool) (hlab : fareyLabel (0,1) (1,2) turns = (a,a+b))
    (hpos : 0 < heightUV a b (i,j)) (hsmall : heightUV a b (i,j) < a)
    (hsup : evwProjectedCoeffs turns (i,j) ≠ 0) :
    let c := evwProjectedCoeffs turns
    c (i-1,j) * c (i+1,j) < (c (i,j))^2 ∧
    c (i,j-1) * c (i,j+1) < (c (i,j))^2 ∧
    c (i-1,j+1) * c (i+1,j-1) < (c (i,j))^2 := by
  rcases ha with e | e
  · exact evw_b1_plus hab hd h₂ (plus_phase_parameter hd e) turns hlab hpos hsmall hsup
  · have hp : 2 ≤ a/(b-a)+1 := by
      exact Nat.succ_le_succ (Nat.div_pos (by omega : b-a ≤ a) (by omega))
    exact evw_b1_minus hab hd h₂ hp (minus_phase_parameter hd e) turns hlab e hpos hsmall hsup

open private exponentTriple from EVWHomogeneity

/-- Coefficient of `u^i v^j w^k` in the homogeneous EVW recurrence numerator. -/
def evwCoeff (turns : List Bool) (i j k : ℕ) : ℤ :=
  (evwNumerator (X 0 : CoeffUVW) (X 1) (X 2) turns).coeff (exponentTriple i j k)

/-- All three directions for the original three-variable EVW numerator.
    The total degree follows from the nonzero center coefficient. -/
theorem evw_b1 {a b i j k : ℕ} (hab : a.Coprime b)
    (hd : 2 ≤ b-a) (h₂ : b < a+a)
    (ha : a ≡ 1 [MOD (b-a)] ∨ a ≡ (b-a)-1 [MOD (b-a)])
    (turns : List Bool) (hlab : fareyLabel (0,1) (1,2) turns = (a,a+b))
    (hpos : 0 < heightUV a b (i,j)) (hsmall : heightUV a b (i,j) < a)
    (hsup : evwCoeff turns i j k ≠ 0) :
    let c := evwCoeff turns
    c (i-1) j (k+1) * c (i+1) j (k-1) < (c i j k)^2 ∧
    c i (j-1) (k+1) * c i (j+1) (k-1) < (c i j k)^2 ∧
    c (i-1) (j+1) k * c (i+1) (j-1) k < (c i j k)^2 := by
  have he := evw_exchange_eq_internal (X 0 : CoeffUVW) (X 1) (X 2)
    (X_ne_zero 0) (by omega : 0 < a) (by omega : 0 < b) turns hlab
  change evwNumerator (X 0 : CoeffUVW) (X 1) (X 2) turns = cohnUVW (christoffelInternal a b) at he
  have hc : (cohnUVW (christoffelInternal a b)).coeff (exponentTriple i j k) ≠ 0 := by
    simpa only [evwCoeff, he] using hsup
  have ht : i+j+k = a+b-1 := by
    have hdg := cohnUVW_homogeneous (christoffelInternal a b) hc
    change Finsupp.weight (fun _ : Fin 3 => (1 : ℕ)) (exponentTriple i j k) =
      (christoffelInternal a b).length+1 at hdg
    rw [← Finsupp.degree_eq_weight_one, Finsupp.degree_eq_sum, Fin.sum_univ_three] at hdg
    simp only [exponentTriple, Finsupp.add_apply, Finsupp.single_eq_same,
      Finsupp.single_eq_of_ne (by decide : (1 : Fin 3) ≠ 0),
      Finsupp.single_eq_of_ne (by decide : (2 : Fin 3) ≠ 0),
      Finsupp.single_eq_of_ne (by decide : (2 : Fin 3) ≠ 1),
      Finsupp.single_eq_of_ne (by decide : (0 : Fin 3) ≠ 1),
      Finsupp.single_eq_of_ne (by decide : (0 : Fin 3) ≠ 2),
      Finsupp.single_eq_of_ne (by decide : (1 : Fin 3) ≠ 2), zero_add, add_zero] at hdg
    have hlen : (christoffelInternal a b).length = a+b-2 := by simp [christoffelInternal]
    omega
  have hlt : a < b := by omega
  obtain ⟨pt, hi, hia, hj, hjb, _, huniq⟩ := height_fiber_in_strip hab hlt hpos hsmall
  rw [← huniq (i,j) rfl] at hi hia hj hjb
  change 0 < i at hi
  change i < a at hia
  change 0 < j at hj
  change j < b at hjb
  have hk : 0 < k := by omega
  have eq (u v w : ℕ) (h : u+v+w = a+b-1) :
      evwCoeff turns u v w = evwProjectedCoeffs turns (u,v) := by
    rw [evwCoeff, evw_coefficient_eq_cohn (by omega) (by omega) turns hlab h,
      evwProjectedCoeffs_eq (by omega) (by omega) turns hlab]
  rw [eq _ _ _ ht] at hsup
  dsimp only
  rw [eq (i-1) j (k+1) (by omega), eq (i+1) j (k-1) (by omega), eq i j k ht,
    eq i (j-1) (k+1) (by omega), eq i (j+1) (k-1) (by omega),
    eq (i-1) (j+1) k (by omega), eq (i+1) (j-1) k (by omega)]
  exact evw_b1_projected hab hd h₂ ha turns hlab hpos hsmall hsup

/-- Every reduced fraction in B1 is reached by the EVW recurrence, at
    whose numerator all support points in the strip satisfy the three
    strict log-concavity comparisons. -/
theorem evw_b1_all_reduced {a b : ℕ} (hab : a.Coprime b)
    (hd : 2 ≤ b-a) (h₂ : b < a+a)
    (ha : a ≡ 1 [MOD (b-a)] ∨ a ≡ (b-a)-1 [MOD (b-a)]) :
    ∃ turns, fareyLabel (0,1) (1,2) turns = (a,a+b) ∧
      ∀ i j k,
        0 < heightUV a b (i,j) → heightUV a b (i,j) < a → evwCoeff turns i j k ≠ 0 →
        let c := evwCoeff turns
        c (i-1) j (k+1) * c (i+1) j (k-1) < (c i j k)^2 ∧
        c i (j-1) (k+1) * c i (j+1) (k-1) < (c i j k)^2 ∧
        c (i-1) (j+1) k * c (i+1) (j-1) k < (c i j k)^2 := by
  obtain ⟨turns, h, _⟩ := farey_path_of_reduced (by omega : 0 < a) (by omega : a < b) hab
  exact ⟨turns, h, fun _ _ _ hpos hsmall hsup => evw_b1 hab hd h₂ ha turns h hpos hsmall hsup⟩

#print axioms evw_b1_minus
#print axioms evw_b1_projected
#print axioms evw_b1
#print axioms evw_b1_all_reduced

end

end AIMath.Markov
