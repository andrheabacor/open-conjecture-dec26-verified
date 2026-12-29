import Mathlib.Data.Finset.Sort
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
open Finset

/-!
MathOverflow 227246, "A combinatorial problem".
Submatrices may skip rows and columns and preserve both orders.
The rank restriction is unnecessary for this upper bound.
-/
namespace D30X8

/-- An ordered choice of k different indices from 0 through m-1. -/
def Pick (k m : ℕ) (f : Fin k → ℕ) : Prop :=
  StrictMono f ∧ ∀ i, f i < m

/-- In the first m rows and columns of a binary array, every k by k
submatrix determines both of its ordered index sets. -/
def DistinctAt (A : ℕ → ℕ → Bool) (m k : ℕ) : Prop :=
  ∀ r c s d, Pick k m r → Pick k m c → Pick k m s → Pick k m d →
    (∀ i j, A (r i) (c j) = A (s i) (d j)) → r = s ∧ c = d

private theorem transpose {A : ℕ → ℕ → Bool} {m k : ℕ} (h : DistinctAt A m k) :
    DistinctAt (fun i j => A j i) m k := by
  intro r c s d hr hc hs hd he
  exact (h c r d s hc hr hd hs (fun i j => he j i)).symm

/-- Change only the row at position t. -/
private def pickRow {k : ℕ} (t u : ℕ) (i : Fin k) :=
  if i.val < t then i.val else if i.val = t then t+u else i.val+k

private theorem pickRow_ok {k m t u : ℕ} (hm : 2*k ≤ m) (hu : u ≤ k) :
    Pick k m (pickRow t u) := by
  constructor
  · intro i j hij
    have : i.val < j.val := hij
    unfold pickRow
    split_ifs <;> omega
  · intro i
    unfold pickRow
    split_ifs <;> omega

/-- Agreement count on the first 2k columns. -/
private def agree (k : ℕ) (a b : ℕ → Bool) : ℕ :=
  ((range (2*k)).filter fun j => a j = b j).card

private theorem few {A : ℕ → ℕ → Bool} {k m t u v : ℕ}
    (h : DistinctAt A m k) (hm : 2*k ≤ m) (ht : t < k)
    (hu : u ≤ k) (hv : v ≤ k) (hne : u ≠ v) :
    agree k (A (t+u)) (A (t+v)) < k := by
  by_contra! hh
  let S := (range (2*k)).filter fun j => A (t+u) j = A (t+v) j
  let c : Fin k ↪o ℕ := (Fin.castLEOrderEmb (show k ≤ S.card from hh)).trans (S.orderEmbOfFin rfl)
  have hc (j : Fin k) : c j < 2*k ∧ A (t+u) (c j) = A (t+v) (c j) := by
    have hmem : c j ∈ S := S.orderEmbOfFin_mem rfl _
    exact ⟨mem_range.mp (mem_filter.mp hmem).1, (mem_filter.mp hmem).2⟩
  have hp : Pick k m c := ⟨c.strictMono, fun j => lt_of_lt_of_le (hc j).1 hm⟩
  have he : @pickRow k t u = pickRow t v := by
    apply (h _ c _ c (pickRow_ok hm hu) hp (pickRow_ok hm hv) hp ?_).1
    intro i j
    unfold pickRow
    split_ifs
    · rfl
    · exact (hc j).2
    · rfl
  have := congrFun he ⟨t, ht⟩
  simp [pickRow, hne] at this

/-- Encode a bit by a sign for the squared-sum calculation. -/
private def sgn (x : Bool) : ℤ := if x then 1 else -1

private theorem dot (k : ℕ) (a b : ℕ → Bool) :
    ∑ j ∈ range (2*k), sgn (a j) * sgn (b j) = 2*(agree k a b : ℤ) - 2*k := by
  have aux (x y : Bool) : sgn x * sgn y = 2 * (if x = y then (1 : ℤ) else 0) - 1 := by
    cases x <;> cases y <;> decide
  simp_rw [aux]
  rw [sum_sub_distrib, ← mul_sum, sum_boole]
  simp [agree]

private theorem window {A : ℕ → ℕ → Bool} {k m t : ℕ}
    (h : DistinctAt A m k) (hm : 2*k ≤ m) (ht : t < k) :
    (∀ j < 2*k, ∑ i ∈ range (k+1), sgn (A (t+i) j) = 0) ∧
    (∀ u ≤ k, ∀ v ≤ k, u ≠ v → agree k (A (t+u)) (A (t+v)) + 1 = k) := by
  let D (u v : ℕ) := ∑ j ∈ range (2*k), sgn (A (t+u) j) * sgn (A (t+v) j)
  let B (u v : ℕ) := (if u = v then 2*((k:ℤ)+1) else 0) - 2
  have upper (u) (hu : u ∈ range (k+1)) (v) (hv : v ∈ range (k+1)) : D u v ≤ B u v := by
    rw [show D u v = _ from dot k (A (t+u)) (A (t+v))]
    unfold B
    split
    · subst v
      simp [agree]
      omega
    · rename_i ne
      have := few h hm ht (Nat.le_of_lt_succ (mem_range.mp hu))
        (Nat.le_of_lt_succ (mem_range.mp hv)) ne
      omega
  have bz (u) (hu : u ∈ range (k+1)) : ∑ v ∈ range (k+1), B u v = 0 := by
    unfold B
    rw [sum_sub_distrib, sum_ite_eq]
    simp [hu]
    ring
  let F (j : ℕ) := ∑ u ∈ range (k+1), sgn (A (t+u) j)
  have identity : ∑ u ∈ range (k+1), ∑ v ∈ range (k+1), D u v =
      ∑ j ∈ range (2*k), (F j)^2 := by
    unfold D F
    simp_rw [show ∀ u, (∑ v ∈ range (k+1), ∑ j ∈ range (2*k),
        sgn (A (t+u) j) * sgn (A (t+v) j)) =
        ∑ j ∈ range (2*k), ∑ v ∈ range (k+1), sgn (A (t+u) j) * sgn (A (t+v) j)
        from fun u => sum_comm]
    rw [sum_comm]
    simp_rw [pow_two, sum_mul, mul_sum]
  have ub : ∑ u ∈ range (k+1), ∑ v ∈ range (k+1), B u v = 0 :=
    sum_eq_zero bz
  have hle := sum_le_sum (fun u hu => sum_le_sum (upper u hu))
  rw [ub, identity] at hle
  have hz := le_antisymm hle (sum_nonneg fun _ _ => sq_nonneg _)
  constructor
  · intro j hj
    exact mul_self_eq_zero.mp (by simpa only [pow_two] using
      (sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp hz j (mem_range.mpr hj))
  · intro u hu v hv ne
    have mu := mem_range.mpr (Nat.lt_succ_of_le hu)
    have mv := mem_range.mpr (Nat.lt_succ_of_le hv)
    have eq : D u v = B u v := by
      by_contra bad
      have lt := sum_lt_sum (fun i hi => sum_le_sum (upper i hi))
        ⟨u, mu, sum_lt_sum (upper u mu) ⟨v, mv, lt_of_le_of_ne (upper u mu v mv) bad⟩⟩
      rw [identity, hz, ub] at lt
      exact (lt_irrefl _ lt)
    unfold D B at eq
    rw [dot, ite_eq_right ne] at eq
    omega

private theorem period {A : ℕ → ℕ → Bool} {k m : ℕ}
    (h : DistinctAt A m k) (hm : 2*k ≤ m) (t j : ℕ) (ht : t+1 < k) (hj : j < 2*k) :
    A (k+1+t) j = A t j := by
  have hl := (window h hm (by omega : t < k)).1 j hj
  have hr := (window h hm ht).1 j hj
  rw [sum_range_succ', Nat.add_zero] at hl
  rw [sum_range_succ] at hr
  have heq : (∑ i ∈ range k, sgn (A (t+(i+1)) j)) =
      ∑ i ∈ range k, sgn (A (t+1+i) j) := by
    refine sum_congr rfl fun i _ => ?_
    rw [show t + (i+1) = t+1+i by omega]
  rw [heq] at hl
  rw [show t+1+k = k+1+t by omega] at hr
  have he : sgn (A (k+1+t) j) = sgn (A t j) := by omega
  revert he
  cases A (k+1+t) j <;> cases A t j <;> decide

private theorem odd_size {A : ℕ → ℕ → Bool} {k m : ℕ}
    (h : DistinctAt A m k) (hm : 2*k ≤ m) (hk : 2 ≤ k) : k % 2 = 1 := by
  have hs := (window h hm (by omega : 0 < k)).1 0 (by omega)
  have aux (x : Bool) : sgn x = 2 * (if x then (1:ℤ) else 0) - 1 := by
    cases x <;> decide
  simp_rw [aux] at hs
  rw [sum_sub_distrib, ← mul_sum, sum_boole, sum_const, card_range, nsmul_eq_mul] at hs
  omega

private theorem count_eq (k : ℕ) (a b : ℕ → Bool) :
    agree k a b = ∑ j ∈ range (2*k), if a j = b j then (1:ℕ) else 0 := by
  rw [sum_boole]
  rfl

-- Every column occurs twice except k-1 and k. An even agreement count
-- forces rows to agree on both exceptional columns or on neither.
private theorem same_relation {A : ℕ → ℕ → Bool} {k m : ℕ}
    (h : DistinctAt A m k) (hm : 2*k ≤ m) (hk : 2 ≤ k)
    (i : ℕ) (hi : i ≤ k) :
    (A i (k-1) = A i k ↔ A 0 (k-1) = A 0 k) := by
  by_cases hz : i = 0
  · subst i
    rfl
  have he := (window h hm (by omega : 0 < k)).2 i hi 0 (by omega) hz
  rw [Nat.zero_add, Nat.zero_add, count_eq] at he
  let f (j : ℕ) := if A i j = A 0 j then (1:ℕ) else 0
  have hp : ∑ j ∈ range (k-1), f (k+1+j) = ∑ j ∈ range (k-1), f j := by
    refine sum_congr rfl ?_
    intro j hj
    have := mem_range.mp hj
    unfold f
    rw [period (transpose h) hm j i (by omega) (by omega),
        period (transpose h) hm j 0 (by omega) (by omega)]
  change (∑ j ∈ range (2*k), f j) + 1 = k at he
  rw [show 2*k = k+1+(k-1) by omega, sum_range_add, hp, sum_range_succ,
      show (∑ j ∈ range k, f j) = (∑ j ∈ range (k-1), f j) + f (k-1) from
        by simpa only [Nat.sub_add_cancel (show 1 ≤ k by omega)] using
          sum_range_succ f (k-1)] at he
  have ho := odd_size h hm hk
  have iff : (A i (k-1) = A 0 (k-1) ↔ A i k = A 0 k) := by
    unfold f at he
    split_ifs at he <;> first | tauto | omega
  revert iff
  cases A i (k-1) <;> cases A i k <;> cases A 0 (k-1) <;> cases A 0 k <;> decide

/-- If all occurrences of k by k submatrices are distinct, the side of a
binary square matrix is at most 2k-1. No rank hypothesis is required. -/
theorem side_lt_twice {A : ℕ → ℕ → Bool} {m k : ℕ}
    (hk : 0 < k) (h : DistinctAt A m k) : m < 2*k := by
  by_contra! hm
  have hk : 2 ≤ k := by
    by_contra! hs
    have : k = 1 := by omega
    subst k
    have inj (i j u v : ℕ) (hi : i < 2) (hj : j < 2) (hu : u < 2) (hv : v < 2)
        (eq : A i j = A u v) : i = u ∧ j = v := by
      have hp (a : ℕ) (ha : a < 2) : Pick 1 m (fun _ => a) := by
        refine ⟨fun x y hxy => ?_, fun _ => lt_of_lt_of_le ha hm⟩
        exact ((lt_irrefl x) (Subsingleton.elim y x ▸ hxy)).elim
      obtain ⟨e,f⟩ := h _ _ _ _ (hp i hi) (hp j hj) (hp u hu) (hp v hv) (fun _ _ => eq)
      exact ⟨congrFun e 0, congrFun f 0⟩
    have ne₁ : A 0 0 ≠ A 0 1 := fun e => Nat.zero_ne_one
      (inj 0 0 0 1 (by decide) (by decide) (by decide) (by decide) e).2
    have ne₂ : A 0 0 ≠ A 1 0 := fun e => Nat.zero_ne_one
      (inj 0 0 1 0 (by decide) (by decide) (by decide) (by decide) e).1
    have ne₃ : A 0 1 ≠ A 1 0 := fun e => Nat.zero_ne_one
      (inj 0 1 1 0 (by decide) (by decide) (by decide) (by decide) e).1
    revert ne₁ ne₂ ne₃
    cases A 0 0 <;> cases A 0 1 <;> cases A 1 0 <;> decide
  have rel (i : ℕ) (hi : i < 2*k) : (A i (k-1) = A i k ↔ A 0 (k-1) = A 0 k) := by
    by_cases hs : i ≤ k
    · exact same_relation h hm hk i hs
    let t := i - (k+1)
    have ht : t+1 < k := by unfold t; omega
    rw [show i = k+1+t by unfold t; omega,
      period h hm t (k-1) ht (by omega), period h hm t k ht (by omega)]
    exact same_relation h hm hk t (by omega)
  have hc := (window (transpose h) hm (by omega : 0 < k)).2
    (k-1) (by omega) k (by omega) (by omega)
  simp only [Nat.zero_add, count_eq] at hc
  have he : (∑ j ∈ range (2*k), if A j (k-1) = A j k then (1:ℕ) else 0) =
      ∑ _j ∈ range (2*k), if A 0 (k-1) = A 0 k then (1:ℕ) else 0 := by
    refine sum_congr rfl ?_
    intro i hi
    simp only [rel i (mem_range.mp hi)]
  rw [he] at hc
  split_ifs at hc <;> simp at hc <;> omega

#print axioms side_lt_twice
end D30X8