import CutoffInsertion
import EVWHomogeneity

namespace AIMath.Markov

open scoped PowerSeries

noncomputable section

/-- The matching interior occupation eliminates the other terms in the
    extended rational-band coefficient, even at the cutoff. -/
theorem rationalBandCoeff_eq_interior {a d m h : ℕ} (had : a.Coprime d)
    (hm : 0 < m) (hmd : m < d) (he : (a*m)%d = h%d) :
    rationalBandCoeff a d h = PowerSeries.coeff (h/d) (bandSeries a d m) := by
  rw [rationalBandCoeff, Finset.sum_eq_single_of_mem m (Finset.mem_range.mpr (by omega)), if_pos he]
  intro k hk hne
  apply if_neg
  intro h
  have hm' : a*k ≡ a*m [MOD d] := h.trans he.symm
  rcases occupancy_residue_injective had (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
    hmd.le hm' with h₁ | h₁ | h₁ <;> omega

/-- The genuine upper-neighbor coefficient at height exactly `a` gives
    a strict diagonal comparison for both Jacobi phases. -/
theorem diagonal_minor_upper_at_cutoff {a b i j : ℕ} (hab : a.Coprime b) (hd : 2 ≤ b-a)
    (h₂ : b < a+a) (ha : a ≡ 1 [MOD (b-a)] ∨ a ≡ (b-a)-1 [MOD (b-a)])
    (hlo : (b-a : ℕ) ≤ heightUV a b (i,j))
    (hcut : heightUV a b (i,j)+(b-a : ℕ) = a) :
    let c := cohnUV (christoffelInternal a b)
    c (i-1,j+1) * c (i+1,j-1) < (c (i,j))^2 := by
  let d := b-a
  let h := (heightUV a b (i-1,j+1)).toNat
  have hlt : a < b := by omega
  have hdp : 0 < d := by omega
  have had := (Nat.coprime_sub_self_right hlt.le).mpr hab
  have hpos : 0 < heightUV a b (i,j) := by omega
  have hsmall : heightUV a b (i,j) < a := by omega
  obtain ⟨p, h₁, _, h₂', _, _, huniq⟩ := height_fiber_in_strip hab hlt hpos hsmall
  have e := huniq (i,j) rfl
  rw [← e] at h₁ h₂'
  have hi : 0 < i := h₁
  have hj : 0 < j := h₂'
  have ⟨el, eu⟩ := diagonal_heights_actual hlt hi hj
  have hstrict : (2*d : ℕ) < a := by
    have hweak : 2*d ≤ a := by omega
    by_contra! he
    have hdvd : d ∣ a := by
      refine ⟨2, ?_⟩
      omega
    have hd1 : d ∣ 1 := had.gcd_eq_one ▸ Nat.dvd_gcd hdvd (dvd_refl _)
    exact (show ¬ d ∣ 1 from by simp; omega) hd1
  have hpₗ : 0 < heightUV a b (i-1,j+1) := by omega
  have hₘ : (heightUV a b (i,j)).toNat = h+d := by omega
  have hᵤ : a = h+d*2 := by omega
  have hlmod : (a*1)%d = h%d := by rw [Nat.mul_one, hᵤ, Nat.add_mul_mod_self_left]
  have hcmod : (a*1)%d = (heightUV a b (i,j)).toNat%d := by simpa [hₘ] using hlmod
  have hupper : (i+1,j-1) = (a,1) := by
    rcases (height_cutoff_fiber (by omega) (by omega) hab (i+1,j-1)).mp (by omega) with hh | hh
    · exact hh
    · have hh' := congrArg Prod.fst hh
      simp at hh'
  have hca := christoffel_coeff_at_cutoff_closed hab hd h₂
  have hbd := rationalBandCoeff_eq_interior had (m := 1) (h := a) (by omega) (by omega) (by simp)
  have h₁' : (h+d)/d = h/d+1 := Nat.add_div_right h hdp
  have h₂'' : (h+d*2)/d = h/d+2 := Nat.add_mul_div_left h 2 hdp
  let f := bandSeries a d 1
  let c := cohnUV (christoffelInternal a b)
  have hcₗ : c (i-1,j+1) = PowerSeries.coeff (h/d) f :=
    christoffel_coeff_eq_single_band hab hlt h₂ _ hpₗ (by omega) (by omega) (by omega) hlmod
  have hcₘ : c (i,j) = PowerSeries.coeff (h/d+1) f := by
    rw [christoffel_coeff_eq_single_band hab hlt h₂ _ hpos hsmall (by omega) (by omega) hcmod, hₘ, h₁']
  have hcᵤ : c (i+1,j-1) = PowerSeries.coeff (h/d+2) f - ((a : ℤ)+1) := by
    rw [hupper, hca, hbd]
    have he : a/d = h/d+2 := by rw [hᵤ, h₂'']
    rw [he]
  have hn : 0 ≤ PowerSeries.coeff (h/d) f := by
    rw [← hcₗ]
    exact cohn_coefficient_nonneg _ _
  have hLC := integer_band_strictLC (m := 1) (by omega) (by omega : 1 < b-a)
    (by omega : b-a ≤ a) ha (h/d)
  change c (i-1,j+1) * c (i+1,j-1) < (c (i,j))^2
  rw [hcₗ, hcₘ, hcᵤ]
  have hdown : PowerSeries.coeff (h/d+2) f - ((a : ℤ)+1) ≤ PowerSeries.coeff (h/d+2) f :=
    sub_le_self _ (by positivity)
  exact (mul_le_mul_of_nonneg_left hdown hn).trans_lt hLC

theorem rationalBandCoeff_eq_full {a d h : ℕ} (had : a.Coprime d)
    (hd : 0 < d) (hh : 0 < h) (hm : h%d = 0) :
    rationalBandCoeff a d h = PowerSeries.coeff (h/d) (bandSeries a d d) := by
  have hdv : d ≤ h := Nat.le_of_dvd hh (Nat.dvd_of_mod_eq_zero hm)
  have hq : 0 < h/d := Nat.div_pos hdv hd
  have hz : PowerSeries.coeff (h/d) (bandSeries a d 0) = 0 := by
    simp [bandSeries, (zero_and_full_band_numerators a d hd).1,
      PowerSeries.invOneSubPow_zero, PowerSeries.coeff_one, hq.ne']
  rw [rationalBandCoeff, Finset.sum_eq_single_of_mem d (Finset.mem_range.mpr (Nat.lt_succ_self d))]
  · simp [hm]
  · intro k hk hne
    split_ifs with he
    · have hmod : a*k ≡ a*0 [MOD d] := by simpa [hm, Nat.ModEq] using he
      rcases occupancy_residue_injective had (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
        (Nat.zero_le d) hmod with h₁ | h₁ | h₁
      · subst k
        exact hz
      · omega
      · omega
    · rfl

/-- Each actual height-zero endpoint has coefficient one. The unadjusted
    projected reference at height zero counts both of them. -/
def diagonalBandCoeff (a d h : ℕ) : ℤ :=
  if h = 0 then 1 else rationalBandCoeff a d h

theorem diagonalBandCoeff_strictLC {a d : ℕ} (had : a.Coprime d) (hd : 2 ≤ d) (hda : d ≤ a)
    (ha : a ≡ 1 [MOD d] ∨ a ≡ d-1 [MOD d]) (h : ℕ) :
    diagonalBandCoeff a d h * diagonalBandCoeff a d (h+d*2) <
      (diagonalBandCoeff a d (h+d))^2 := by
  have hd' : 0 < d := by omega
  have hm₁ : (h+d)%d = h%d := by simp
  have hm₂ : (h+d*2)%d = h%d := by simp [Nat.add_mul_mod_self_left]
  have hq₁ : (h+d)/d = h/d+1 := Nat.add_div_right h hd'
  have hq₂ : (h+d*2)/d = h/d+2 := Nat.add_mul_div_left h 2 hd'
  by_cases hr : h%d = 0
  · have hh : diagonalBandCoeff a d h = PowerSeries.coeff (h/d) (bandSeries a d d) := by
      by_cases h0 : h = 0
      · subst h
        have hn : 2*d = (2*d-1)+1 := by omega
        simp only [diagonalBandCoeff, Nat.zero_div, bandSeries]
        rw [(zero_and_full_band_numerators a d hd').2, PowerSeries.coeff_zero_eq_constantCoeff, map_mul]
        have h₀ : PowerSeries.constantCoeff (((1+Polynomial.X : Polynomial ℤ)^(2*d) : Polynomial ℤ) : ℤ⟦X⟧) = 1 := by
          rw [← PowerSeries.coeff_zero_eq_constantCoeff, Polynomial.coeff_coe, Polynomial.coeff_zero_eq_eval_zero]
          simp
        rw [h₀, one_mul, hn, PowerSeries.invOneSubPow_val_succ_eq_mk_add_choose,
          ← PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_mk]
        simp
      · rw [diagonalBandCoeff, if_neg h0, rationalBandCoeff_eq_full had hd' (Nat.pos_of_ne_zero h0) hr]
    rw [hh, diagonalBandCoeff, if_neg (by omega : h+d*2 ≠ 0), diagonalBandCoeff,
      if_neg (by omega : h+d ≠ 0), rationalBandCoeff_eq_full had hd' (by omega) (hm₂.trans hr),
      rationalBandCoeff_eq_full had hd' (by omega) (hm₁.trans hr), hq₁, hq₂]
    exact integer_full_band_strictLC a d (h/d) hd'
  · obtain ⟨m, hm, hmd, he⟩ := occupation_of_residue (Nat.pos_of_ne_zero hr) (Nat.mod_lt h hd') ha
    have h0 : h ≠ 0 := by intro e; simp [e] at hr
    simp only [diagonalBandCoeff, if_neg h0,
      if_neg (by omega : h+d*2 ≠ 0), if_neg (by omega : h+d ≠ 0)]
    rw [rationalBandCoeff_eq_interior had hm hmd he,
      rationalBandCoeff_eq_interior had hm hmd (he.trans hm₂.symm),
      rationalBandCoeff_eq_interior had hm hmd (he.trans hm₁.symm), hq₁, hq₂]
    exact integer_band_strictLC hm hmd hda ha (h/d)

theorem cohn_eq_diagonalBand_below {a b : ℕ} (hab : a.Coprime b) (hlt : a < b)
    (h₂ : b < a+a) (p : ℕ × ℕ) (hlo : 0 ≤ heightUV a b p) (hhi : heightUV a b p < a) :
    cohnUV (christoffelInternal a b) p = diagonalBandCoeff a (b-a) (heightUV a b p).toNat := by
  by_cases h : heightUV a b p = 0
  · obtain h' | h' := (height_zero_fiber (by omega) (by omega) hab p).mp h
    · rw [h, h']
      exact (christoffel_endpoints_coeff_one hab hlt h₂).1
    · rw [h, h']
      exact (christoffel_endpoints_coeff_one hab hlt h₂).2
  · rw [diagonalBandCoeff, if_neg (by omega),
      christoffel_coeff_eq_band_series hab hlt h₂ p (by omega) hhi]
    rfl

/-- For any genuine first-window diagonal, a nonpositive correction is
    already sufficient. The lower point may be a height-zero endpoint. -/
theorem diagonal_minor_cutoff_of_nonpositive {a b i j : ℕ} (hab : a.Coprime b)
    (hd : 2 ≤ b-a) (h₂ : b < a+a)
    (ha : a ≡ 1 [MOD (b-a)] ∨ a ≡ (b-a)-1 [MOD (b-a)])
    (hlo : (b-a : ℕ) ≤ heightUV a b (i,j)) (hsmall : heightUV a b (i,j) < a)
    (hcross : (a : ℤ) < heightUV a b (i,j)+(b-a : ℕ))
    (hδ : (sandwich (cutoffInsertion a (b-a) 0 (b-a))).coeff
      ((heightUV a b (i,j)+(b-a : ℕ)).toNat-a) ≤ 0) :
    let c := cohnUV (christoffelInternal a b)
    c (i-1,j+1) * c (i+1,j-1) < (c (i,j))^2 := by
  let d := b-a
  let h := (heightUV a b (i-1,j+1)).toNat
  have hlt : a < b := by omega
  have had := (Nat.coprime_sub_self_right hlt.le).mpr hab
  have hpos : 0 < heightUV a b (i,j) := by omega
  obtain ⟨p, h₁, _, h₂', _, _, huniq⟩ := height_fiber_in_strip hab hlt hpos hsmall
  have e := huniq (i,j) rfl
  rw [← e] at h₁ h₂'
  have hi : 0 < i := h₁
  have hj : 0 < j := h₂'
  have ⟨el, eu⟩ := diagonal_heights_actual hlt hi hj
  have e₁ : (heightUV a b (i,j)).toNat = h+d := by omega
  have e₂ : (heightUV a b (i+1,j-1)).toNat = h+d*2 := by omega
  let c := cohnUV (christoffelInternal a b)
  have hl : c (i-1,j+1) = diagonalBandCoeff a d h :=
    cohn_eq_diagonalBand_below hab hlt h₂ _ (by omega) (by omega)
  have hm : c (i,j) = diagonalBandCoeff a d (h+d) := by
    rw [cohn_eq_diagonalBand_below hab hlt h₂ _ hpos.le hsmall, e₁]
  have hu : c (i+1,j-1) ≤ diagonalBandCoeff a d (h+d*2) := by
    have he := christoffel_coeff_first_cutoff_rational hab hd h₂ (i+1,j-1) (by omega) (by omega)
    dsimp only at he
    have eo := christoffel_cutoff_explicit_insertion (a := a) hd (by omega)
      (j := (heightUV a b (i+1,j-1)).toNat-a) (by omega)
    have en : a+((heightUV a b (i+1,j-1)).toNat-a) = (heightUV a b (i+1,j-1)).toNat := by omega
    rw [en] at eo
    rw [diagonalBandCoeff, if_neg (by omega : h+d*2 ≠ 0), he, eo, e₂]
    rw [← eu, e₂] at hδ
    exact add_le_of_nonpos_right hδ
  have hnonneg : 0 ≤ diagonalBandCoeff a d h := hl ▸ cohn_coefficient_nonneg _ _
  change c (i-1,j+1) * c (i+1,j-1) < (c (i,j))^2
  rw [hl, hm]
  exact (mul_le_mul_of_nonneg_left hu hnonneg).trans_lt
    (diagonalBandCoeff_strictLC had hd (by omega) ha h)

/-- EVW's actual coefficients satisfy all B1 comparisons outside the
    strictly positive-increment part of the first window. -/
theorem evw_b1_of_nonpositive_window {a b i j : ℕ} (hab : a.Coprime b)
    (hd : 2 ≤ b-a) (h₂ : b < a+a)
    (turns : List Bool) (hlab : fareyLabel (0,1) (1,2) turns = (a,a+b))
    (ha : a ≡ 1 [MOD (b-a)] ∨ a ≡ (b-a)-1 [MOD (b-a)])
    (hpos : 0 < heightUV a b (i,j)) (hsmall : heightUV a b (i,j) < a)
    (hsup : evwProjectedCoeffs turns (i,j) ≠ 0)
    (hcorr : (b-a : ℕ) ≤ heightUV a b (i,j) →
      (a : ℤ) < heightUV a b (i,j)+(b-a : ℕ) →
      (sandwich (cutoffInsertion a (b-a) 0 (b-a))).coeff
        ((heightUV a b (i,j)+(b-a : ℕ)).toNat-a) ≤ 0) :
    let c := evwProjectedCoeffs turns
    c (i-1,j) * c (i+1,j) < (c (i,j))^2 ∧
    c (i,j-1) * c (i,j+1) < (c (i,j))^2 ∧
    c (i-1,j+1) * c (i+1,j-1) < (c (i,j))^2 := by
  have hlt : a < b := by omega
  have e := evwProjectedCoeffs_eq (by omega) (by omega) turns hlab
  rw [e] at hsup
  dsimp only
  rw [e]
  obtain ⟨hx, hy⟩ := coordinate_minors_actual hab hlt h₂ hpos hsmall hsup
  refine ⟨hx, hy, ?_⟩
  by_cases h : heightUV a b (i,j) < (b-a : ℕ)
  · exact diagonal_minor_lower_outside hab hlt h₂ hpos hsmall h hsup
  · rcases lt_trichotomy (heightUV a b (i,j)+(b-a : ℕ)) a with hlo | he | hhi
    · exact diagonal_minor_upper_below_cutoff hab hlt h₂ hpos hlo ha hsup
    · exact diagonal_minor_upper_at_cutoff hab hd h₂ ha (by omega) he
    · exact diagonal_minor_cutoff_of_nonpositive hab hd h₂ ha (by omega) hsmall hhi (hcorr (by omega) hhi)

#print axioms diagonalBandCoeff_strictLC
#print axioms diagonal_minor_cutoff_of_nonpositive
#print axioms evw_b1_of_nonpositive_window

#print axioms rationalBandCoeff_eq_interior
#print axioms diagonal_minor_upper_at_cutoff

end

end AIMath.Markov
