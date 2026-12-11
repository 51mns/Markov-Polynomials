/- Publication projection from AIMath Project I1 numerical source 6199637.
   Modified only to import EntropyPathPolygon directly; theorem bodies unchanged. -/
import ExplicitI1
import EntropyPathPolygon

namespace AIMath.Markov.I1
open Set MvPolynomial

theorem closedBall_subset_of_frontier_distance {s : Set MarkovTiltSpace} {x : MarkovTiltSpace}
    {r : ℝ} (hr : 0 < r) (hs : IsClosed s) (hx : x ∈ interior s)
    (hd : r ≤ Metric.infDist x (frontier s)) :
    Metric.closedBall x r ⊆ s := by
  have hsub : Metric.ball x r ⊆ interior s ∪ sᶜ := by
    intro y hy
    rcases em (y ∈ interior s) with h|h
    · exact Or.inl h
    · refine Or.inr ?_
      intro hys
      have hf : y ∈ frontier s := by
        rw [frontier,hs.closure_eq]
        exact ⟨hys,h⟩
      have hh := Metric.infDist_le_dist_of_mem (x:=x) hf
      rw [dist_comm] at hh
      exact not_lt_of_ge (hd.trans hh) hy
  have hdj : Disjoint (interior s) sᶜ :=
    Set.disjoint_left.mpr (fun _ h h' => h' (interior_subset h))
  have hmem : (Metric.ball x r ∩ interior s).Nonempty := ⟨x,Metric.mem_ball_self hr,hx⟩
  have hBall := IsPreconnected.subset_left_of_subset_union isOpen_interior hs.isOpen_compl
    hdj hsub hmem (convex_ball x r).isPreconnected
  rw [← closure_ball x hr.ne']
  exact closure_minimal (hBall.trans interior_subset) hs

theorem actual_support_closed (H : List Bool) :
    IsClosed (convexHull ℝ
      (markovPathExponents H '' (admissibleMarkovPaths H : Set (Bool × SuffixChoice H)))) :=
  ((admissibleMarkovPaths H).finite_toSet.image (markovPathExponents H)).isClosed_convexHull

/-- Literal Newton-boundary distance formulation for the actual marked word. -/
theorem explicitFiniteWord_I1_of_boundary_distance (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (H : List Bool) (c d : Point)
    (hLen : Real.exp (800/δ) ≤ (H.length:ℝ)) (hDir : i1Adjacent d)
    (hInt : centerVec c ∈ interior (actualSaddleSupport H))
    (hDist : δ*(H.length:ℝ) ≤ Metric.infDist (centerVec c) (frontier (actualSaddleSupport H))) :
    siteCoeff H (c+(-d)) * siteCoeff H (c+d) < (siteCoeff H c)^2 := by
  have hL : 0 < (H.length:ℝ) := (Real.exp_pos _).trans_le hLen
  exact explicitFiniteWord_I1 δ hδ hδ1 H c d hLen hDir
    (closedBall_subset_of_frontier_distance (mul_pos hδ hL) (actual_support_closed H) hInt hDist)

theorem explicitFiniteEVW_I1_of_boundary_distance (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (turns : List Bool) (hlabel : fareyLabel (0,1) (1,2) turns = (a,a+b))
    (i j k : ℕ) (d : Point) :
    let H := (christoffelInternal a b).map not
    let c : Point := ((i:ℤ),(k:ℤ))
    Real.exp (800/δ) ≤ (H.length:ℝ) → i1Adjacent d →
    centerVec c ∈ interior (actualSaddleSupport H) →
    δ*(H.length:ℝ) ≤ Metric.infDist (centerVec c) (frontier (actualSaddleSupport H)) →
    i+j+k = a+b-1 →
    ∃ iL jL kL iR jR kR : ℕ,
      iL+jL+kL = a+b-1 ∧ iR+jR+kR = a+b-1 ∧
      ((iL:ℤ),(kL:ℤ)) = c+(-d) ∧ ((iR:ℤ),(kR:ℤ)) = c+d ∧
      let P := evwNumerator (X 0 : CoeffUVW) (X 1) (X 2) turns
      P.coeff (triple iL jL kL) * P.coeff (triple iR jR kR) < (P.coeff (triple i j k))^2 := by
  intro H c hLen hDir hInt hDist hCenter
  have hL : 0 < (H.length:ℝ) := (Real.exp_pos _).trans_le hLen
  exact explicitFiniteEVW_I1_with_neighbors δ hδ hδ1 ha hb turns hlabel i j k d hLen hDir
    (closedBall_subset_of_frontier_distance (mul_pos hδ hL) (actual_support_closed H) hInt hDist) hCenter

#print axioms explicitFiniteEVW_I1_of_boundary_distance
#print axioms closedBall_subset_of_frontier_distance
#print axioms actual_support_closed
#print axioms explicitFiniteWord_I1_of_boundary_distance
end AIMath.Markov.I1
