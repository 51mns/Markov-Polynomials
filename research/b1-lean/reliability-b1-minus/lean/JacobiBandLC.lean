import PhaseOneJacobi
import BandCoefficients
import SplitSeries

namespace AIMath.Markov

open Polynomial
open scoped PowerSeries

noncomputable section

private def coreTerm (r s n j : ℕ) : ℝ[X] :=
  C (jacobiCoeff r s j * 4^j) * X^j * (1+X)^(2*(n-j))

private theorem monic_one_add_X_real : Monic (1+X : ℝ[X]) := by
  simpa [add_comm] using monic_X_add_C (1 : ℝ)

private theorem degree_one_add_X_real : (1+X : ℝ[X]).natDegree = 1 := by
  simpa [add_comm] using natDegree_X_add_C (1 : ℝ)

private theorem coreTerm_degree_bound (r s n j : ℕ) (hj : j ≤ n) :
    (coreTerm r s n j).natDegree ≤ 2*n-j := by
  unfold coreTerm
  have h₁ : (C (jacobiCoeff r s j * 4^j) * X^j).natDegree ≤ j :=
    natDegree_C_mul_X_pow_le _ _
  have h₂ : ((1+X : ℝ[X])^(2*(n-j))).natDegree = 2*(n-j) := by
    rw [monic_one_add_X_real.natDegree_pow, degree_one_add_X_real, mul_one]
  exact natDegree_mul_le.trans (by omega)

private theorem stripCore_degree (r s n : ℕ) (hr : r ≤ n) :
    (stripCore r s n).natDegree = 2*n := by
  change (∑ j ∈ Finset.range (r+1), coreTerm r s n j).natDegree = _
  apply le_antisymm
  · apply natDegree_sum_le_of_forall_le
    intro j hj
    exact (coreTerm_degree_bound r s n j (by have := Finset.mem_range.mp hj; omega)).trans (Nat.sub_le _ _)
  · apply le_natDegree_of_ne_zero
    rw [finset_sum_coeff, Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr (by omega))]
    · have hzero : coreTerm r s n 0 = (1+X)^(2*n) := by simp [coreTerm, jacobiCoeff]
      have hdegree : ((1+X : ℝ[X])^(2*n)).natDegree = 2*n := by
        rw [monic_one_add_X_real.natDegree_pow, degree_one_add_X_real, mul_one]
      have hcoeff := (monic_one_add_X_real.pow (2*n)).coeff_natDegree
      rw [hdegree] at hcoeff
      rw [hzero, hcoeff]
      exact one_ne_zero
    · intro j hj h0
      apply coeff_eq_zero_of_natDegree_lt
      have hjn : j ≤ n := by have := Finset.mem_range.mp hj; omega
      have h := coreTerm_degree_bound r s n j hjn
      omega

/-- The exact degree makes the phase reflection the ordinary polynomial reversal. -/
theorem stripNumerator_degree {m v : ℕ} (hm : 0 < m) (hv : 0 < v) :
    (stripNumerator m v).natDegree = 2*m-1 := by
  have hdeg := stripCore_degree (min (m-1) (v-1)) (max (m-1) (v-1)) (m-1) (min_le_left _ _)
  have hlin : (C (m : ℝ) + C (v : ℝ) * X).natDegree = 1 := by
    have hv' : (v : ℝ) ≠ 0 := by exact_mod_cast hv.ne'
    have h : (C (v : ℝ) * X).natDegree = 1 := natDegree_C_mul_X _ hv'
    have hlt : (C (m : ℝ)).natDegree < (C (v : ℝ) * X).natDegree := by rw [natDegree_C, h]; decide
    rw [natDegree_add_eq_right_of_natDegree_lt hlt, h]
  have hnlin : (C (m : ℝ) + C (v : ℝ) * X) ≠ 0 := by
    intro he
    rw [he, natDegree_zero] at hlin
    contradiction
  have hcore : stripCore (min (m-1) (v-1)) (max (m-1) (v-1)) (m-1) ≠ 0 := by
    intro he
    have hz := stripNumerator_eval_pos m v hm (z := 0) le_rfl
    simp [stripNumerator, he] at hz
  rw [stripNumerator, mul_assoc, natDegree_C_mul (by norm_num), natDegree_mul hnlin hcore, hlin, hdeg]
  omega

/-- Complementing the phase produces the reverse of the verified Jacobi numerator. -/
theorem phase_minus_one_band_eq_jacobi_reverse {a m v : ℕ} (hm : 0 < m) (hv : 0 < v)
    (ha : a ≡ (m+v)-1 [MOD (m+v)]) :
    (bandNumerator a (m+v) m).map (Int.castRingHom ℝ) = (stripNumerator m v).reverse := by
  let d := m+v
  have hd : 0 < d := by omega
  have hc : (d+1).Coprime d := Nat.coprime_self_add_left.mpr (Nat.coprime_one_left _)
  have hplus : d+1 ≡ 1 [MOD d] := ((Nat.modEq_iff_dvd' (by omega : 1 ≤ d+1)).mpr
    (by simp)).symm
  have hneg : d ∣ d+1+a := by
    have f : d+1+a ≡ 1+(d-1) [MOD d] := hplus.add ha
    rw [show 1+(d-1) = d by omega] at f
    exact Nat.dvd_of_mod_eq_zero (f.trans (Nat.modEq_zero_iff_dvd.mpr (dvd_refl d)))
  rw [← occupancy_band_phase_reflection hc hneg (by omega : d ≤ d+1) hm (by omega : m < d),
    ← reflect_map, phase_one_band_eq_jacobi hm hv hplus (by omega), Polynomial.reverse,
    stripNumerator_degree hm hv]

/-- Strict log-concavity for the ordinary real band series in both phases.
    The transfer comparison applies to heights below the first cutoff. -/
theorem jacobi_band_strictLC {a m v : ℕ} (hm : 0 < m) (hv : 0 < v) (hla : m+v ≤ a)
    (ha : a ≡ 1 [MOD (m+v)] ∨ a ≡ (m+v)-1 [MOD (m+v)]) (n : ℕ) :
    let f := ((bandNumerator a (m+v) m).map (Int.castRingHom ℝ) : ℝ⟦X⟧) *
      (PowerSeries.invOneSubPow ℝ (2*m)).val
    PowerSeries.coeff n f * PowerSeries.coeff (n+2) f < (PowerSeries.coeff (n+1) f)^2 := by
  dsimp only
  rcases ha with h | h
  · rw [phase_one_band_eq_jacobi hm hv h hla]
    exact explicit_strip_coefficients_strictLC m v hm n
  · rw [phase_minus_one_band_eq_jacobi_reverse hm hv h]
    exact reversed_strip_coefficients_strictLC m v hm n

#print axioms stripNumerator_degree
#print axioms phase_minus_one_band_eq_jacobi_reverse
#print axioms jacobi_band_strictLC

end

end AIMath.Markov
