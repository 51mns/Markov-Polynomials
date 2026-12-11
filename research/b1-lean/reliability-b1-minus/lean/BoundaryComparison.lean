import CohnSupport

namespace AIMath.Markov

open scoped PowerSeries

noncomputable section

private theorem center_coordinates {a b i j : ℕ} (hab : a.Coprime b) (hlt : a < b)
    (hpos : 0 < heightUV a b (i,j)) (hsmall : heightUV a b (i,j) < a) :
    0 < i ∧ 0 < j := by
  obtain ⟨p, h₁, _, h₂, _, _, huniq⟩ := height_fiber_in_strip hab hlt hpos hsmall
  have e := huniq (i,j) rfl
  rw [← e] at h₁ h₂
  exact ⟨h₁, h₂⟩

/-- At a supported center in the whole B1 strip both coordinate directions
    have a zero neighbor below height zero. -/
theorem coordinate_minors_actual {a b i j : ℕ} (hab : a.Coprime b) (hlt : a < b)
    (h₂ : b < a+a) (hpos : 0 < heightUV a b (i,j)) (hsmall : heightUV a b (i,j) < a)
    (hsup : cohnUV (christoffelInternal a b) (i,j) ≠ 0) :
    let c := cohnUV (christoffelInternal a b)
    c (i-1,j) * c (i+1,j) < (c (i,j))^2 ∧
      c (i,j-1) * c (i,j+1) < (c (i,j))^2 := by
  obtain ⟨hi, hj⟩ := center_coordinates hab hlt hpos hsmall
  have hx : heightUV a b (i-1,j) = heightUV a b (i,j)-b := by
    simp only [heightUV, Nat.cast_sub hi, Nat.cast_one]
    ring
  have hy : heightUV a b (i,j-1) = heightUV a b (i,j)-a := by
    simp only [heightUV, Nat.cast_sub hj, Nat.cast_one]
    ring
  dsimp only
  rw [christoffel_coeff_eq_zero_at_negative_height hab hlt h₂ (i-1,j) (by omega),
    christoffel_coeff_eq_zero_at_negative_height hab hlt h₂ (i,j-1) (by omega), zero_mul, zero_mul]
  exact ⟨sq_pos_of_ne_zero hsup, sq_pos_of_ne_zero hsup⟩

theorem diagonal_heights_actual {a b i j : ℕ} (hlt : a < b) (hi : 0 < i) (hj : 0 < j) :
    heightUV a b (i-1,j+1) = heightUV a b (i,j)-(b-a : ℕ) ∧
      heightUV a b (i+1,j-1) = heightUV a b (i,j)+(b-a : ℕ) := by
  constructor
  · simp only [heightUV, Nat.cast_sub hlt.le, Nat.cast_sub hi, Nat.cast_add, Nat.cast_one]
    ring
  · simp only [heightUV, Nat.cast_sub hlt.le, Nat.cast_sub hj, Nat.cast_add, Nat.cast_one]
    ring

/-- If the lower neighbor has negative height, no estimate on the upper
    neighbor is needed, including when the upper neighbor crosses the cutoff. -/
theorem diagonal_minor_lower_outside {a b i j : ℕ} (hab : a.Coprime b) (hlt : a < b)
    (h₂ : b < a+a) (hpos : 0 < heightUV a b (i,j)) (hsmall : heightUV a b (i,j) < a)
    (hlo : heightUV a b (i,j) < (b-a : ℕ))
    (hsup : cohnUV (christoffelInternal a b) (i,j) ≠ 0) :
    let c := cohnUV (christoffelInternal a b)
    c (i-1,j+1) * c (i+1,j-1) < (c (i,j))^2 := by
  obtain ⟨hi, hj⟩ := center_coordinates hab hlt hpos hsmall
  have hlo' := (diagonal_heights_actual hlt hi hj).1
  dsimp only
  rw [christoffel_coeff_eq_zero_at_negative_height hab hlt h₂ (i-1,j+1) (by omega), zero_mul]
  exact sq_pos_of_ne_zero hsup

/-- If the upper neighbor lies below the cutoff, the diagonal comparison
    holds even when the lower neighbor is a height-zero vertex. -/
theorem diagonal_minor_upper_below_cutoff {a b i j : ℕ} (hab : a.Coprime b) (hlt : a < b)
    (h₂ : b < a+a) (hpos : 0 < heightUV a b (i,j))
    (hsmall : heightUV a b (i,j)+(b-a : ℕ) < a)
    (ha : a ≡ 1 [MOD (b-a)] ∨ a ≡ (b-a)-1 [MOD (b-a)])
    (hsup : cohnUV (christoffelInternal a b) (i,j) ≠ 0) :
    let c := cohnUV (christoffelInternal a b)
    c (i-1,j+1) * c (i+1,j-1) < (c (i,j))^2 := by
  let d := b-a
  have hd : 0 < d := by omega
  obtain ⟨hi, hj⟩ := center_coordinates hab hlt hpos (by omega)
  have ⟨elo,ehi⟩ := diagonal_heights_actual hlt hi hj
  rcases lt_trichotomy (heightUV a b (i,j)) (d : ℤ) with hlo | he | hhi
  · exact diagonal_minor_lower_outside hab hlt h₂ hpos (by omega) hlo hsup
  · have hel : heightUV a b (i-1,j+1) = 0 := by omega
    have hvertices := (height_zero_fiber (by omega : 0 < a) (by omega : 0 < b) hab (i-1,j+1)).mp hel
    have hunit : cohnUV (christoffelInternal a b) (i-1,j+1) = 1 := by
      rcases hvertices with hv | hv
      · rw [hv]
        exact (christoffel_endpoints_coeff_one hab hlt h₂).1
      · rw [hv]
        exact (christoffel_endpoints_coeff_one hab hlt h₂).2
    have en : (heightUV a b (i,j)).toNat = d := by omega
    have en' : (heightUV a b (i+1,j-1)).toNat = 2*d := by omega
    have hval := integer_full_band_strictLC a d 0 hd
    have hmap : PowerSeries.coeff 0 (bandSeries a d d) = 1 := by
      have hd' : 2*d = (2*d-1)+1 := by omega
      rw [bandSeries, (zero_and_full_band_numerators a d hd).2,
        PowerSeries.coeff_zero_eq_constantCoeff, map_mul]
      have h₀ : PowerSeries.constantCoeff (((1+Polynomial.X : Polynomial ℤ)^(2*d) : Polynomial ℤ) : ℤ⟦X⟧) = 1 := by
        rw [← PowerSeries.coeff_zero_eq_constantCoeff, Polynomial.coeff_coe, Polynomial.coeff_zero_eq_eval_zero]
        simp
      rw [h₀, one_mul, hd', PowerSeries.invOneSubPow_val_succ_eq_mk_add_choose,
        ← PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_mk]
      simp
    dsimp only
    rw [hunit, christoffel_coeff_eq_full_band hab hlt h₂ (i,j) hpos (by omega) (by rw [en, Nat.mod_self]),
      christoffel_coeff_eq_full_band hab hlt h₂ (i+1,j-1) (by omega) (by omega) (by rw [en', Nat.mul_mod_left]),
      en, en', Nat.div_self hd, Nat.mul_div_cancel _ hd]
    simpa [hmap] using hval
  · have e := diagonal_minor_inside_strip hab hlt h₂ (i := i-1) (j := j+1) (by omega) ha
      (show 0 < heightUV a b (i-1,j+1) by omega)
    simpa only [show i-1+2 = i+1 by omega, show j+1-2 = j-1 by omega,
      Nat.sub_add_cancel hi, Nat.add_sub_cancel] using e (by
        rw [show i-1+2 = i+1 by omega, show j+1-2 = j-1 by omega, ehi]
        exact hsmall)

#print axioms coordinate_minors_actual
#print axioms diagonal_heights_actual
#print axioms diagonal_minor_lower_outside
#print axioms diagonal_minor_upper_below_cutoff

end

end AIMath.Markov
