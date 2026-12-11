import BlockCovariance
import EntropyTiltLimit
import Mathlib.Data.Matrix.Mul

namespace AIMath.Markov

open scoped BigOperators

/-- Exactly one next-state bit and one marked-choice bit per letter. -/
def SuffixChoice : List Bool → Type
  | [] => Unit
  | _ :: t => (Bool × Bool) × SuffixChoice t

instance suffixChoiceFintype (H : List Bool) : Fintype (SuffixChoice H) := by
  induction H with
  | nil => exact inferInstanceAs (Fintype Unit)
  | cons a t ih =>
      letI := ih
      exact inferInstanceAs (Fintype ((Bool × Bool) × SuffixChoice t))

/-- Exponent I in the specialized Cohn transfer, excluding the initial bit. -/
def suffixI : (H : List Bool) → SuffixChoice H → ℕ
  | [], _ => 0
  | _ :: t, ((dst, mark), p) =>
      (if !mark && dst then 1 else 0) + suffixI t p

/-- Exponent K, i.e. number of marked choices. -/
def suffixK : (H : List Bool) → SuffixChoice H → ℕ
  | [], _ => 0
  | _ :: t, ((_, mark), p) => (if mark then 1 else 0) + suffixK t p

/-- Invalid marked choices are included in the product type but weighted zero. -/
def suffixAllowed : (H : List Bool) → Bool → SuffixChoice H → Bool
  | [], _, _ => true
  | a :: t, src, ((dst, mark), p) =>
      markAllowed a src dst mark && suffixAllowed t dst p

/-- Sum over unrestricted terminal bit, i.e. multiplication by the column of ones. -/
noncomputable def suffixTransfer (x w : ℝ) : List Bool → Bool → ℝ
  | [], _ => 1
  | a :: t, src => ∑ dst : Bool, blockTransfer x w a src dst * suffixTransfer x w t dst

noncomputable def pathMonomial (x w : ℝ) (H : List Bool)
    (src : Bool) (p : SuffixChoice H) : ℝ :=
  if suffixAllowed H src p then x ^ suffixI H p * w ^ suffixK H p else 0

theorem pathMonomial_cons (x w : ℝ) (a : Bool) (t : List Bool)
    (src dst mark : Bool) (p : SuffixChoice t) :
    pathMonomial x w (a :: t) src ((dst, mark), p) =
      (if markAllowed a src dst mark then transitionWeight x w dst mark else 0) *
        pathMonomial x w t dst p := by
  cases h : suffixAllowed t dst p <;> cases a <;> cases src <;> cases dst <;> cases mark <;>
    simp [pathMonomial, suffixAllowed, suffixI, suffixK, h, transitionWeight,
      markAllowed, pow_add] <;> ring

theorem choice_sum_eq_transfer (x w : ℝ) (a src dst : Bool) :
    (∑ m : Bool, if markAllowed a src dst m then transitionWeight x w dst m else 0) =
      blockTransfer x w a src dst := by
  cases a <;> cases src <;> cases dst <;>
    simp [markAllowed, transitionWeight, blockTransfer] <;> ring

theorem path_partition_transfer (x w : ℝ) (H : List Bool) (src : Bool) :
    (∑ p : SuffixChoice H, pathMonomial x w H src p) = suffixTransfer x w H src := by
  induction H generalizing src with
  | nil =>
      simp [pathMonomial, suffixAllowed, suffixI, suffixK, suffixTransfer]
      change Fintype.card Unit = 1
      simp
  | cons a t ih =>
      change (∑ p : (Bool × Bool) × SuffixChoice t,
        pathMonomial x w (a :: t) src p) = _
      simp only [Fintype.sum_prod_type, pathMonomial_cons, ← Finset.mul_sum, ih, suffixTransfer]
      apply Finset.sum_congr rfl
      intro dst _
      rw [← Finset.sum_mul, choice_sum_eq_transfer]

/-- Nonnegative transfer weights give a strictly positive partition for every word. -/
theorem suffixTransfer_pos (x w : ℝ) (hx : 0 < x) (hw : 0 ≤ w)
    (H : List Bool) (src : Bool) : 0 < suffixTransfer x w H src := by
  induction H generalizing src with
  | nil => simp [suffixTransfer]
  | cons a t ih =>
      unfold suffixTransfer
      have hb (dst : Bool) : 0 < blockTransfer x w a src dst := by
        unfold blockTransfer
        apply add_pos_of_pos_of_nonneg
        · cases dst <;> simp [hx]
        · split <;> simp [hw]
      rw [Fintype.sum_bool]
      exact add_pos (mul_pos (hb _) (ih _)) (mul_pos (hb _) (ih _))

noncomputable def transferMatrix (x w : ℝ) (a : Bool) : Matrix Bool Bool ℝ :=
  fun src dst => blockTransfer x w a src dst

open scoped Matrix

theorem suffixTransfer_matrix (x w : ℝ) (H : List Bool) :
    suffixTransfer x w H = ((H.map (transferMatrix x w)).prod) *ᵥ (fun _ => 1) := by
  induction H with
  | nil => simp [suffixTransfer]
  | cons a H ih =>
      rw [List.map_cons, List.prod_cons, ← Matrix.mulVec_mulVec, ← ih]
      rfl

/-- Complete path exponents include the ordinary initial-state weight x^s₀. -/
def fullPathI (H : List Bool) (p : Bool × SuffixChoice H) : ℤ :=
  (if p.1 then 1 else 0) + (suffixI H p.2 : ℤ)

def fullPathK (H : List Bool) (p : Bool × SuffixChoice H) : ℤ :=
  (suffixK H p.2 : ℤ)

noncomputable def fullPathWeight (H : List Bool) (p : Bool × SuffixChoice H) : ℝ :=
  if suffixAllowed H p.1 p.2 then 1 else 0

/-- Weighted finite path tilt is precisely the manuscript's Q_H(e^sx,e^sy),
with the initial row (1,x) and unrestricted terminal state. -/
theorem entropyPartition_word_transfer (H : List Bool) (sx sy : ℝ) :
    entropyPartition Finset.univ (fullPathWeight H) (fullPathI H) (fullPathK H) sx sy =
      ∑ src : Bool, (if src then Real.exp sx else 1) *
        (((H.map (transferMatrix (Real.exp sx) (Real.exp sy))).prod) *ᵥ (fun _ => 1)) src := by
  have ep (s : ℝ) (n : ℕ) : Real.exp (s * (n : ℝ)) = Real.exp s ^ n := by
    rw [mul_comm, Real.exp_nat_mul]
  have hTerm (src : Bool) (p : SuffixChoice H) :
      fullPathWeight H (src, p) * Real.exp
        (sx * (fullPathI H (src, p) : ℝ) + sy * (fullPathK H (src, p) : ℝ)) =
      (if src then Real.exp sx else 1) * pathMonomial (Real.exp sx) (Real.exp sy) H src p := by
    cases h : suffixAllowed H src p
    · simp [fullPathWeight, pathMonomial, h]
    · cases src <;> simp [fullPathWeight, pathMonomial, h, fullPathI, fullPathK, mul_add,
        Real.exp_add, ep, mul_assoc]
  unfold entropyPartition
  simp only [Fintype.sum_prod_type, hTerm]
  apply Finset.sum_congr rfl
  intro src _
  let c := if src then Real.exp sx else 1
  calc
    _ = c * (∑ p : SuffixChoice H, pathMonomial (Real.exp sx) (Real.exp sy) H src p) :=
      (Finset.mul_sum Finset.univ _ c).symm
    _ = _ := by
      rw [path_partition_transfer]
      exact congrArg (fun f : Bool → ℝ => c * f src) (suffixTransfer_matrix _ _ _)

def allOrdinaryChoice : (H : List Bool) → SuffixChoice H
  | [] => ()
  | _ :: t => ((false, false), allOrdinaryChoice t)

theorem allOrdinaryChoice_allowed (H : List Bool) (src : Bool) :
    suffixAllowed H src (allOrdinaryChoice H) = true := by
  induction H generalizing src with
  | nil => rfl
  | cons a t ih => simp [suffixAllowed, allOrdinaryChoice, markAllowed, ih]

theorem entropyWordPartition_pos (H : List Bool) (sx sy : ℝ) :
    0 < entropyPartition Finset.univ (fullPathWeight H) (fullPathI H) (fullPathK H) sx sy := by
  apply entropyPartition_pos
  · intro p _
    unfold fullPathWeight
    split <;> norm_num
  · exact ⟨(false, allOrdinaryChoice H), Finset.mem_univ _,
      by simp [fullPathWeight, allOrdinaryChoice_allowed]⟩

#print axioms entropyWordPartition_pos
#print axioms suffixTransfer_matrix
#print axioms entropyPartition_word_transfer
#print axioms path_partition_transfer
#print axioms suffixTransfer_pos
end AIMath.Markov
