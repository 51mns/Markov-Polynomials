import ChristoffelBlocks

namespace AIMath.Markov

/-- The full lower mechanical word with numerator `p` and length `q`. -/
def lowerWord (p q : ℕ) : List Bool :=
  (List.range' 0 q).map (fun i => decide (p*i/q < p*(i+1)/q))

private theorem div_of_scaled_slack {n d k c t : ℕ} (hd : 0 < d) (hc : 0 < c)
    (he : c*n = c*d*k+t) (ht : t < c*d) : n/d = k := by
  have h₀ : c*(k*d) ≤ c*n := by rw [he]; nlinarith only [Nat.zero_le t]
  have h₁ : c*n < c*((k+1)*d) := by rw [he]; nlinarith only [ht]
  exact le_antisymm (Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul hd).mpr
    (Nat.lt_of_mul_lt_mul_left h₁))) ((Nat.le_div_iff_mul_le hd).mpr
    (Nat.le_of_mul_le_mul_left h₀ hc))

private theorem floor_of_mediant_prefix {p q r s i : ℕ} (hq : 0 < q) (hs : 0 < s)
    (hdet : q*r = p*s+1) (hi : i ≤ q) : (p+r)*i/(q+s) = p*i/q := by
  let k := p*i/q
  let t := p*i%q
  have ht : t < q := Nat.mod_lt _ hq
  have hpi : t + q*k = p*i := Nat.mod_add_div _ _
  have hid : q*((p+r)*i) = (q+s)*(p*i)+i := by
    linear_combination i * hdet
  have he : q*((p+r)*i) = q*(q+s)*k + ((q+s)*t+i) := by
    rw [hid, ← hpi]
    ring
  have hgap : (q+s)*t+i < q*(q+s) := by
    have hh := Nat.mul_le_mul_left (q+s) (show t+1 ≤ q by omega)
    rw [Nat.mul_add, mul_one] at hh
    nlinarith only [hh, hi, hs]
  exact div_of_scaled_slack (by omega) hq he hgap

private theorem floor_of_mediant_suffix {p q r s j : ℕ} (hq : 0 < q) (hs : 0 < s)
    (hdet : q*r = p*s+1) (hj : j ≤ s) : (p+r)*(q+j)/(q+s) = p+r*j/s := by
  let k := r*j/s
  let t := r*j%s
  have ht : t < s := Nat.mod_lt _ hs
  have hrj : t + s*k = r*j := Nat.mod_add_div _ _
  have hid : s*((p+r)*(q+j)) = s*(q+s)*p+(q+s)*(r*j)+(s-j) := by
    apply Int.natCast_inj.mp
    push_cast [Nat.cast_sub hj]
    have hh : (q : ℤ)*r = p*s+1 := by exact_mod_cast hdet
    linear_combination ((s : ℤ)-j) * hh
  have he : s*((p+r)*(q+j)) = s*(q+s)*(p+k) + ((q+s)*t+(s-j)) := by
    rw [hid, ← hrj]
    ring
  have hgap : (q+s)*t+(s-j) < s*(q+s) := by
    have hh := Nat.mul_le_mul_left (q+s) (show t+1 ≤ s by omega)
    rw [Nat.mul_add, mul_one] at hh
    have hj' := Nat.sub_le s j
    nlinarith only [hh, hj', hq]
  exact div_of_scaled_slack (by omega) hs he hgap

/-- Positively ordered Farey neighbours concatenate in the same order as
    the generalized Cohn matrices. -/
theorem lowerWord_mediant {p q r s : ℕ} (hq : 0 < q) (hs : 0 < s)
    (hdet : q*r = p*s+1) : lowerWord (p+r) (q+s) = lowerWord p q ++ lowerWord r s := by
  unfold lowerWord
  rw [← List.range'_append_1 (s := 0) (m := q), List.map_append, zero_add]
  congr 1
  · apply List.map_congr_left
    intro i hi
    have h : i < q := by simpa using hi
    rw [floor_of_mediant_prefix hq hs hdet h.le,
      floor_of_mediant_prefix hq hs hdet (show i+1 ≤ q by omega)]
  · have hshift : List.range' q s = (List.range' 0 s).map (q+·) := by
      simpa only [add_zero] using (List.map_add_range' (a := q) 0 s 1).symm
    rw [hshift, List.map_map]
    apply List.map_congr_left
    intro j hj
    have hj' : j < s := by simpa using hj
    simp only [Function.comp_apply, add_assoc]
    rw [floor_of_mediant_suffix hq hs hdet hj'.le,
      floor_of_mediant_suffix hq hs hdet (show j+1 ≤ s by omega)]
    simp

/-- `christoffelInternal` removes precisely the two endpoint letters in the
    exact normalization used by the two-state transfer. -/
theorem lowerWord_eq_endpoints {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    lowerWord a (a+b) = [false] ++ christoffelInternal a b ++ [true] := by
  let n := a+b
  have hn : 0 < n := by dsimp [n]; omega
  have hfirst : a/n = 0 := Nat.div_eq_of_lt (by dsimp [n]; omega)
  have hlast : a*(n-1)/n < a*n/n := by
    rw [Nat.mul_div_cancel _ hn, Nat.div_lt_iff_lt_mul hn]
    exact Nat.mul_lt_mul_of_pos_left (by omega) ha
  change (List.range' 0 n).map (fun i => decide (a*i/n < a*(i+1)/n)) = _
  have hRange : List.range' 0 n = 0 :: (List.range' 1 (n-2) ++ [n-1]) := by
    calc
      List.range' 0 n = List.range' 0 ((n-2)+1+1) := by congr 1; dsimp [n]; omega
      _ = 0 :: List.range' 1 ((n-2)+1) := rfl
      _ = _ := by rw [List.range'_1_concat, show 1+(n-2)=n-1 by dsimp [n]; omega]
  rw [hRange, List.map_cons, List.map_append, List.map_cons, List.map_nil]
  simp only [zero_add, mul_one, hfirst]
  rw [show n-1+1 = n by dsimp [n]; omega, decide_eq_true hlast]
  unfold christoffelInternal
  change [false] ++ (List.range' 1 (n-2)).map _ ++ [true] = _
  congr 1
  congr 1
  have hshift : List.range' 1 (n-2) = (List.range' 0 (n-2)).map (1+·) := by
    simpa only [add_zero] using (List.map_add_range' (a := 1) 0 (n-2) 1).symm
  rw [hshift, List.map_map]
  apply List.map_congr_left
  intro i _
  simp [christoffelLetter, add_comm 1 i, n, add_assoc]

#print axioms lowerWord_mediant
#print axioms lowerWord_eq_endpoints

end AIMath.Markov
