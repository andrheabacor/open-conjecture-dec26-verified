import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
open Matrix Finset

/- The deterministic rank step in the written lower bound for MO 227246. -/
namespace D30X8Rank
variable {m n t : ℕ}

private theorem rankAdd (A B : Matrix (Fin m) (Fin m) ℝ) :
    (A + B).rank ≤ A.rank + B.rank := by
  let b := Pi.basisFun ℝ (Fin m)
  rw [rank_eq_finrank_range_toLin _ b b, rank_eq_finrank_range_toLin A b b,
      rank_eq_finrank_range_toLin B b b, map_add]
  exact (Submodule.finrank_mono (LinearMap.range_add_le _ _)).trans
    (le_of_le_of_eq (Nat.le_add_right _ _) (Submodule.finrank_sup_add_finrank_inf_eq _ _))

private theorem rankSub (A B : Matrix (Fin m) (Fin m) ℝ) :
    (A - B).rank ≤ A.rank + B.rank := by
  have he : (-B).rank = B.rank := by
    let b := Pi.basisFun ℝ (Fin m)
    rw [rank_eq_finrank_range_toLin _ b b, rank_eq_finrank_range_toLin B b b,
        map_neg, LinearMap.range_neg]
  rw [sub_eq_add_neg]
  exact (rankAdd _ _).trans_eq (by rw [he])

/-- Flip the diagonal bits at the indices strictly below s. -/
noncomputable def flipPrefix (A : Matrix (Fin m) (Fin m) ℝ) (s : ℕ) :=
  A + diagonal (fun i => if i.val < s then 1 - 2*A i i else 0)

/-- Any binary matrix of rank at most n on side m can be brought to rank n
by flipping a diagonal prefix if the original rank plus n is at most m. -/
theorem rank_by_flips (A : Matrix (Fin m) (Fin m) ℝ)
    (hb : ∀ i j, A i j = 0 ∨ A i j = 1)
    (lo : A.rank ≤ n) (hi : n + A.rank ≤ m) :
    ∃ s ≤ m, (flipPrefix A s).rank = n := by
  classical
  have start : (flipPrefix A 0).rank ≤ n := by simpa [flipPrefix] using lo
  have finish : n ≤ (flipPrefix A m).rank := by
    have he : (flipPrefix A m - A).rank = m := by
      rw [flipPrefix, add_sub_cancel_left, rank_diagonal, Fintype.card_subtype]
      have ne (i : Fin m) : 1 - 2*A i i ≠ 0 := by
        rcases hb i i with h|h <;> norm_num [h]
      simp [ne]
    have := rankSub (flipPrefix A m) A
    omega
  have step (s : ℕ) : (flipPrefix A (s+1)).rank ≤ (flipPrefix A s).rank + 1 := by
    let E := flipPrefix A (s+1) - flipPrefix A s
    have hr : E.rank ≤ 1 := by
      unfold E flipPrefix
      rw [add_sub_add_left_eq_sub, diagonal_sub, rank_diagonal, Fintype.card_le_one_iff]
      intro a b
      have atS (x : Fin m) (hx : (if x.val < s+1 then 1 - 2*A x x else 0) -
          (if x.val < s then 1 - 2*A x x else 0) ≠ 0) : x.val = s := by
        split_ifs at hx <;> first | omega | simp at hx
      exact Subtype.ext (Fin.ext ((atS a.val a.property).trans (atS b.val b.property).symm))
    have hu := rankAdd (flipPrefix A s) E
    rw [show flipPrefix A s + E = flipPrefix A (s+1) by unfold E; rw [add_sub_cancel]] at hu
    omega
  have hex : ∃ s, n ≤ (flipPrefix A s).rank := ⟨m, finish⟩
  refine ⟨Nat.find hex, Nat.find_min' hex finish, le_antisymm ?_ (Nat.find_spec hex)⟩
  cases e : Nat.find hex with
  | zero => exact start
  | succ s =>
    have small := Nat.find_min hex (show s < Nat.find hex by omega)
    have := step s
    omega

/-- The binary encoding of a sign matrix whose class rectangles are
outer products. U gives row signs by column class and V the reverse. -/
noncomputable def sample (g : Fin m → Fin t) (U V : Fin m → Fin t → ℝ) :
    Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun i j => (1 + U i (g j) * V j (g i)) / 2

/-- The rank cost of the class construction is at most one per class
pair and one for the constant term. -/
theorem sample_rank (g : Fin m → Fin t) (U V : Fin m → Fin t → ℝ) :
    (sample g U V).rank ≤ t*t + 1 := by
  let L : Matrix (Fin m) (Fin t × Fin t) ℝ :=
    Matrix.of fun i p => if g i = p.1 then U i p.2 else 0
  let R : Matrix (Fin t × Fin t) (Fin m) ℝ :=
    Matrix.of fun p j => if g j = p.2 then V j p.1 / 2 else 0
  let J := vecMulVec (fun _ : Fin m => (1:ℝ)) (fun _ : Fin m => (1:ℝ) / 2)
  have e : sample g U V = L * R + J := by
    ext i j
    rw [Matrix.add_apply, Matrix.mul_apply, sum_eq_single (g i, g j)]
    · simp [sample, L, R, J, vecMulVec_apply, add_div, mul_div_assoc, add_comm]
    · intro p _ hne
      by_cases hi : g i = p.1
      · have hj : g j ≠ p.2 := fun hj => hne (Prod.ext hi.symm hj.symm)
        simp [R, hj]
      · simp [L, hi]
    · simp
  rw [e]
  refine (rankAdd _ _).trans (Nat.add_le_add ?_ (rank_vecMulVec_le _ _))
  exact (rank_mul_le_left L R).trans (by simpa using rank_le_card_width L)


/-- For any choices of signs a diagonal prefix makes the sample binary
of exact real rank n under the stated dimension bounds. -/
theorem exact_rank_sample (g : Fin m → Fin t) (U V : Fin m → Fin t → ℝ)
    (hu : ∀ i a, U i a = 1 ∨ U i a = -1) (hv : ∀ i a, V i a = 1 ∨ V i a = -1)
    (hl : t*t + 1 ≤ n) (hh : n + (t*t + 1) ≤ m) :
    ∃ s ≤ m, (flipPrefix (sample g U V) s).rank = n ∧
      ∀ i j, flipPrefix (sample g U V) s i j = 0 ∨ flipPrefix (sample g U V) s i j = 1 := by
  have hb (i j) : sample g U V i j = 0 ∨ sample g U V i j = 1 := by
    rcases hu i (g j) with a|a <;> rcases hv j (g i) with b|b <;> norm_num [sample, a, b]
  have bound := sample_rank g U V
  obtain ⟨s,hs,he⟩ := rank_by_flips (sample g U V) hb (bound.trans hl)
    ((Nat.add_le_add_left bound n).trans hh)
  refine ⟨s,hs,he,?_⟩
  intro i j
  by_cases h : i = j
  · subst j
    rcases hb i i with heq|heq <;> by_cases hi : i.val < s <;>
      norm_num [flipPrefix, heq, hi]
  · simpa [flipPrefix, diagonal_apply, h] using hb i j

#print axioms exact_rank_sample
#print axioms sample_rank
#print axioms rank_by_flips
end D30X8Rank