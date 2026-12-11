import Mathlib.Tactic

namespace MarkovBottomBounds

theorem discriminant (n m e : ℚ) :
    (n*m+e)^2 - n*(n-1)*m*(m-1) =
      n*m*(n+m+2*e) + e^2 - n*m := by ring

theorem second_bottom_first_minor (a d : ℚ) (ha : 1 ≤ a) (hd : 1 ≤ d) :
    (a+d-1)*(4*(a-d)) < (3*a-1)^2 := by
  have h : 0 ≤ d*(d-1) := mul_nonneg (by linarith) (by linarith)
  nlinarith only [h, ha, sq_nonneg (a-1)]

theorem second_bottom_second_minor (a d : ℚ) (hd : 0 < d) (ha : 2*d ≤ a) :
    (3*a-1)*(4*(a-2*d)) < (4*(a-d))^2 := by
  have h : 0 < d^2 := sq_pos_of_pos hd
  nlinarith only [h, ha, sq_nonneg (a-d)]

theorem arithmetic_minor (x d : ℚ) (hd : 0 < d) :
    (x-d)*(x+d) < x^2 := by
  nlinarith only [sq_pos_of_pos hd]

theorem long_runs_third_bottom_minor (a n : ℚ) (ha : 1 ≤ a) (hn : 2*a ≤ n) :
    (n*(n-1)/2)*((9*a^2-5*a+2)/2) < (3*a*n-5*a+2)^2 := by
  have h0 : 0 < n := by linarith
  have h1 : 0 ≤ n*(n-1)/2 := by
    exact div_nonneg (mul_nonneg h0.le (by linarith)) (by norm_num)
  have hc : (9*a^2-5*a+2)/2 ≤ 9*a^2/2 := by linarith
  have hb : n*(n-1)/2 < n^2/2 := by nlinarith only [h0]
  have hsq : 0 < 9*a^2/2 := by positivity
  have hp : (n*(n-1)/2)*((9*a^2-5*a+2)/2) < (n^2/2)*(9*a^2/2) :=
    calc
      _ ≤ (n*(n-1)/2)*(9*a^2/2) := mul_le_mul_of_nonneg_left hc h1
      _ < _ := mul_lt_mul_of_pos_right hb hsq
  have hr : (3/2)*a*n ≤ 3*a*n-5*a+2 := by
    have h : 0 ≤ a*(n-2*a) := mul_nonneg (by linarith) (by linarith)
    nlinarith only [h, ha, sq_nonneg (a-1)]
  have hbase : 0 ≤ (3/2)*a*n := by positivity
  have hs : ((3/2)*a*n)^2 ≤ (3*a*n-5*a+2)^2 := by
    gcongr
  rw [show (n^2/2)*(9*a^2/2) = ((3/2)*a*n)^2 by ring] at hp
  exact lt_of_lt_of_le hp hs

theorem long_runs_tail_minor (a b : ℚ) (ha : 2 ≤ a) (hb : 2*a+1 ≤ b)
    (hc : b ≤ 3*a) :
    (3*a*(b-1)-5*a+2)*(4*(3*a-b)) < ((9*a^2-5*a+2)/2)^2 := by
  have hA : 0 ≤ a := by linarith
  have hC : 0 ≤ 4*(3*a-b) := by linarith
  have h1 : 3*a*(b-1)-5*a+2 ≤ 9*a^2 := by
    have h : 0 ≤ a*(3*a-b) := mul_nonneg hA (by linarith)
    nlinarith only [h, ha]
  have h2 : 4*(3*a-b) ≤ 4*(a-1) := by linarith
  have hprod : (3*a*(b-1)-5*a+2)*(4*(3*a-b)) ≤ 36*a^2*(a-1) := by
    calc
      _ ≤ (9*a^2)*(4*(3*a-b)) := mul_le_mul_of_nonneg_right h1 hC
      _ ≤ (9*a^2)*(4*(a-1)) := mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = _ := by ring
  have h3 : 36*a^2*(a-1) ≤ (3*a^2)^2 := by
    have h : 0 ≤ a^2*(a-2)^2 := by positivity
    nlinarith only [h]
  have h4 : 3*a^2 < (9*a^2-5*a+2)/2 := by
    nlinarith only [ha, sq_nonneg (a-2)]
  have h5 : (3*a^2)^2 < ((9*a^2-5*a+2)/2)^2 := by
    have h : 0 ≤ 3*a^2 := by positivity
    exact sq_lt_sq' (by linarith) h4
  exact lt_of_le_of_lt (le_trans hprod h3) h5

def squareSum (x : ℚ) : ℚ := x*(x+1)*(2*x+1)/6

theorem one_defect_left (r : ℚ) (hr : 1 ≤ r) :
    squareSum r * squareSum (r+2) < (squareSum (r+1))^2 := by
  have id : (squareSum (r+1))^2 - squareSum r * squareSum (r+2) =
      (r+1)*(r+2)*(2*(r+1)*(r+2)-1)/6 := by unfold squareSum; ring
  have hx : 0 < 2*(r+1)*(r+2)-1 := by nlinarith only [hr, sq_nonneg (r-1)]
  have hp : 0 < (r+1)*(r+2)*(2*(r+1)*(r+2)-1)/6 := by positivity
  linarith

theorem one_defect_cut (h : ℚ) (hh : 1 ≤ h) :
    squareSum h * (squareSum (h+2)-8*squareSum 1) < (squareSum (h+1))^2 := by
  have id : (squareSum (h+1))^2 - squareSum h * (squareSum (h+2)-8*squareSum 1) =
      (h+1)*(2*h^3+26*h^2+23*h+6)/6 := by unfold squareSum; ring
  have hp : 0 < (h+1)*(2*h^3+26*h^2+23*h+6)/6 := by positivity
  linarith

theorem one_defect_right (J T : ℚ) (hJ : 0 ≤ J) (hT : 0 ≤ T) :
    let h := J+T+2
    let j := J+1
    let c := fun r d => squareSum (r+1) - 8*squareSum d
    c (h+j-1) (j-1) * c (h+j+1) (j+1) < (c (h+j) j)^2 := by
  dsimp
  let P := 1644+1695*T+649*T^2+84*T^3+2*T^4
    +J*(3078+2244*T+648*T^2+48*T^3)+J^2*(2172+864*T+144*T^2)
    +J^3*(720+96*T)+96*J^4
  have hp : 0 < P := by dsimp [P]; positivity
  have id :
      (squareSum (J+T+2+(J+1)+1)-8*squareSum (J+1))^2 -
        (squareSum (J+T+2+(J+1)-1+1)-8*squareSum (J+1-1)) *
          (squareSum (J+T+2+(J+1)+1+1)-8*squareSum (J+1+1)) = P/6 := by
    unfold squareSum
    dsimp [P]
    ring
  linarith

#print axioms discriminant
#print axioms second_bottom_first_minor
#print axioms second_bottom_second_minor
#print axioms arithmetic_minor
#print axioms long_runs_third_bottom_minor
#print axioms long_runs_tail_minor
#print axioms one_defect_left
#print axioms one_defect_cut
#print axioms one_defect_right

end MarkovBottomBounds
