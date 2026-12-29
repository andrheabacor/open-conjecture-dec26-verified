import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Order.Lattice.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# When is the average exactly one half?  Equality and a sharp gap for self-supporting vertex sets

Let `N v` be the set of out-neighbours of `v` in a finite loopless digraph on `V` in which every
vertex has an out-neighbour.  `selfSupporting N` is the family of vertex sets `S` (the empty set
included) in which every vertex has an out-neighbour inside `S`.  The family is union-closed.

* `digraph_average_ge_half` (**known**): the average size of a member is at least `|V| / 2`.
* `digraph_equality_iff`: the average is exactly `|V| / 2` iff the digraph is a permutation, i.e. a
  disjoint union of directed cycles.
* `digraph_gap`: if the digraph is weakly connected and not a permutation (so not a directed cycle),
  then `2 ∑ |S| ≥ (number of members) * |V| + (|V| - 2)`.
* `gap_sharp`: for every number of vertices `≥ 3` this bound is attained.
* `graph_equality_iff`, `graph_gap`: for a graph without isolated vertices and the vertex sets
  inducing no isolated vertex, equality holds iff the graph is a perfect matching; and the same gap for
  connected graphs on at least three vertices (for graphs the bound is not claimed to be sharp).

**Credit.**  For graphs the inequality is due to W. Imrich, N. Sauer and W. Woess, *The average size
of nonsingular sets in a graph* (1993).  For digraphs it follows from the proof of Theorem 4 of V. Lozin and V. Zamaraev,
*Union-closed sets and Horn Boolean functions*, J. Combin. Theory Ser. A 202 (2024) 105818, and from
Lemma 3.1 of Hexagon 2610.00373 (M. Mislan, 2026).  It is the special case of Conjecture 6.1 of
Hachimori and Kashiwabara (arXiv:2511.19833) in which every element is the root of one rooted set.
Frankl's union-closed conjecture is **not** proved here.

**Proof.**  For a choice `g v ∈ N v`, the walk `x, g x, g (g x), …` gives an injection from pairs
(member, vertex outside) to pairs (member, vertex inside).  The section `Core` repeats this from the
file `F3UnionClosedClaude`.  Hence `2 ∑ |S| - (number of members) * |V|` counts the pairs missed by
the injection (`exc_eq`), and this number can only grow when passing from a member `W` to a larger
one.  The gap is an induction over connected members, producing missed pairs by hand:
`exc_insert` (one more vertex), `exc_insert_min` (one more vertex on a chordless cycle) and
`exc_union` (a terminal piece joined to the rest).
-/

namespace PmL3

open Finset

section Core

variable {α : Type*} [DecidableEq α]

/-- Union-closed families (same definition as `UnionClosed.IsUnionClosed` in
`google-deepmind/formal-conjectures`). -/
abbrev IsUnionClosed (A : Finset (Finset α)) : Prop :=
  ∀ X ∈ A, ∀ Y ∈ A, X ∪ Y ∈ A

/-- `g` *supports* `T` in `A`: it maps `T` to itself, a member containing `g t` can absorb `t`, and
nonempty `g`-invariant subsets of `T` (it is enough to think of the cycles of `g`) are members. -/
structure Supports (A : Finset (Finset α)) (T : Finset α) (g : α → α) : Prop where
  maps : ∀ t ∈ T, g t ∈ T
  step : ∀ t ∈ T, ∀ U ∈ A, g t ∈ U → insert t U ∈ A
  invariant_mem : ∀ K ⊆ T, K.Nonempty → (∀ k ∈ K, g k ∈ K) → K ∈ A

/-- The initial piece `{x, g x, …, g^n x}` of the walk from `x`. -/
def walk (g : α → α) (x : α) (n : ℕ) : Finset α := (range (n + 1)).image fun i => g^[i] x

theorem mem_walk {g : α → α} {x z : α} {n : ℕ} : z ∈ walk g x n ↔ ∃ i ≤ n, g^[i] x = z := by
  simp [walk]

theorem walk_zero (g : α → α) (x : α) : walk g x 0 = {x} := by simp [walk]

theorem walk_succ (g : α → α) (x : α) (n : ℕ) :
    walk g x (n + 1) = insert (g^[n + 1] x) (walk g x n) := by
  rw [walk, range_add_one, image_insert]; rfl

/-- The number of steps of the walk from `x` until adding it to `U` gives a member of `A`. -/
noncomputable def stop (A : Finset (Finset α)) (g : α → α) (U : Finset α) (x : α) : ℕ :=
  sInf {i | U ∪ walk g x i ∈ A}

variable {A : Finset (Finset α)} {T : Finset α} {g : α → α}

theorem Supports.iterate_mem (h : Supports A T g) {x : α} (hx : x ∈ T) (i : ℕ) :
    g^[i] x ∈ T := by
  induction i with
  | zero => exact hx
  | succ i ih => rw [Function.iterate_succ_apply']; exact h.maps _ ih

/-- A member that contains the `i`-th point of a walk can absorb all earlier points. -/
theorem Supports.absorb (h : Supports A T g) {x : α} (hx : x ∈ T) (i : ℕ) :
    ∀ W ∈ A, g^[i] x ∈ W → W ∪ walk g x i ∈ A := by
  induction i with
  | zero =>
    intro W hW hxW
    have h1 : W ∪ walk g x 0 = W := by
      rw [walk_zero]
      exact union_eq_left.2 (singleton_subset_iff.2 hxW)
    rwa [h1]
  | succ i ih =>
    intro W hW hxW
    have h1 : insert (g^[i] x) W ∈ A :=
      h.step _ (h.iterate_mem hx i) W hW (by rwa [← Function.iterate_succ_apply' g i x])
    have h2 := ih _ h1 (mem_insert_self _ _)
    have h3 : W ∪ walk g x (i + 1) = insert (g^[i] x) W ∪ walk g x i := by
      have h4 : g^[i] x ∈ walk g x i := mem_walk.2 ⟨i, le_rfl, rfl⟩
      ext z
      rw [walk_succ]
      simp only [mem_union, mem_insert]
      constructor
      · rintro (hz | rfl | hz) <;> tauto
      · rintro ((rfl | hz) | hz) <;> tauto
    rwa [h3]

/-- As long as the walk has not stopped, its next point is new. -/
theorem Supports.next_notMem (hA : IsUnionClosed A) (h : Supports A T g) {U : Finset α}
    (hU : U ∈ A) {x : α} (hx : x ∈ T) {i : ℕ} (hi : U ∪ walk g x i ∉ A) :
    g^[i + 1] x ∉ U ∪ walk g x i := by
  intro hmem
  apply hi
  rcases mem_union.1 hmem with h1 | h1
  · have h2 := h.absorb hx (i + 1) U hU h1
    rwa [walk_succ, union_insert, insert_eq_of_mem hmem] at h2
  · refine hA _ hU _ (h.invariant_mem _ ?_ ⟨x, mem_walk.2 ⟨0, Nat.zero_le _, rfl⟩⟩ ?_)
    · intro z hz
      obtain ⟨j, -, rfl⟩ := mem_walk.1 hz
      exact h.iterate_mem hx j
    · intro z hz
      obtain ⟨j, hj, rfl⟩ := mem_walk.1 hz
      rw [← Function.iterate_succ_apply' g j x]
      rcases hj.lt_or_eq with hj | rfl
      · exact mem_walk.2 ⟨j + 1, hj, rfl⟩
      · exact h1

theorem Supports.exists_stop (hA : IsUnionClosed A) (h : Supports A T g) {U : Finset α}
    (hU : U ∈ A) {x : α} (hx : x ∈ T) : ∃ i, U ∪ walk g x i ∈ A := by
  by_contra hcon
  push Not at hcon
  have hinj : Function.Injective fun i : ℕ => (⟨g^[i] x, h.iterate_mem hx i⟩ : T) := by
    intro i j hij
    have hij' : g^[i] x = g^[j] x := congrArg Subtype.val hij
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
    · obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
      exact h.next_notMem hA hU hx (hcon k)
        (mem_union_right _ (mem_walk.2 ⟨i, by omega, hij'⟩))
    · obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
      exact h.next_notMem hA hU hx (hcon k)
        (mem_union_right _ (mem_walk.2 ⟨j, by omega, hij'.symm⟩))
  exact not_injective_infinite_finite _ hinj

theorem Supports.stop_mem (hA : IsUnionClosed A) (h : Supports A T g) {U : Finset α}
    (hU : U ∈ A) {x : α} (hx : x ∈ T) : U ∪ walk g x (stop A g U x) ∈ A :=
  Nat.sInf_mem (s := {i | U ∪ walk g x i ∈ A}) (h.exists_stop hA hU hx)

theorem notMem_of_lt_stop {U : Finset α} {x : α} {i : ℕ} (hi : i < stop A g U x) :
    U ∪ walk g x i ∉ A :=
  Nat.notMem_of_lt_sInf hi

/-- No point of the walk lies in `U`. -/
theorem Supports.iterate_notMem (hA : IsUnionClosed A) (h : Supports A T g) {U : Finset α}
    (hU : U ∈ A) {x : α} (hx : x ∈ T) (hxU : x ∉ U) {i : ℕ} (hi : i ≤ stop A g U x) :
    g^[i] x ∉ U := by
  cases i with
  | zero => exact hxU
  | succ i =>
    exact fun hmem => h.next_notMem hA hU hx (notMem_of_lt_stop hi) (mem_union_left _ hmem)

/-- The points of the walk are pairwise distinct. -/
theorem Supports.iterate_inj (hA : IsUnionClosed A) (h : Supports A T g) {U : Finset α}
    (hU : U ∈ A) {x : α} (hx : x ∈ T) {i j : ℕ} (hi : i ≤ stop A g U x)
    (hj : j ≤ stop A g U x) (hij : g^[i] x = g^[j] x) : i = j := by
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
  · obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
    exact h.next_notMem hA hU hx (notMem_of_lt_stop hj)
      (mem_union_right _ (mem_walk.2 ⟨i, by omega, hij⟩))
  · obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
    exact h.next_notMem hA hU hx (notMem_of_lt_stop hi)
      (mem_union_right _ (mem_walk.2 ⟨j, by omega, hij.symm⟩))

/-- `U` is the largest member of `A` inside `U ∪ walk` that avoids the last point. -/
theorem Supports.subset_of_avoids (hA : IsUnionClosed A) (h : Supports A T g) {U : Finset α}
    (hU : U ∈ A) {x : α} (hx : x ∈ T) {W : Finset α} (hW : W ∈ A)
    (hsub : W ⊆ U ∪ walk g x (stop A g U x)) (hlast : g^[stop A g U x] x ∉ W) : W ⊆ U := by
  have key : ∀ i ≤ stop A g U x, g^[i] x ∉ W → W ⊆ U ∪ walk g x i → W ⊆ U := by
    intro i
    induction i with
    | zero =>
      intro _ hxW hWU z hz
      rcases mem_union.1 (hWU hz) with h1 | h1
      · exact h1
      · rw [walk_zero, mem_singleton] at h1
        exact absurd (h1 ▸ hz) hxW
    | succ i ih =>
      intro hi hxW hWU
      have h1 : W ⊆ U ∪ walk g x i := by
        intro z hz
        have h2 := hWU hz
        rw [walk_succ, union_insert, mem_insert] at h2
        rcases h2 with rfl | h2
        · exact absurd hz hxW
        · exact h2
      refine ih (by omega) (fun hmem => ?_) h1
      apply notMem_of_lt_stop (show i < stop A g U x by omega)
      have h3 := h.absorb hx i _ (hA _ hU _ hW) (mem_union_right _ hmem)
      rwa [union_right_comm, union_eq_left.2 h1] at h3
  exact key _ le_rfl hlast hsub

/-- The map of the proof: `(U, x) ↦ (U ∪ walk, last point of the walk)`. -/
noncomputable def shift (A : Finset (Finset α)) (g : α → α) (p : Finset α × α) :
    Finset α × α :=
  (p.1 ∪ walk g p.2 (stop A g p.1 p.2), g^[stop A g p.1 p.2] p.2)

/-- Pairs (member, point of `T` outside it). -/
def outPairs (A : Finset (Finset α)) (T : Finset α) : Finset (Finset α × α) :=
  (A ×ˢ T).filter fun p => p.2 ∉ p.1

/-- Pairs (member, point of `T` inside it). -/
def inPairs (A : Finset (Finset α)) (T : Finset α) : Finset (Finset α × α) :=
  (A ×ˢ T).filter fun p => p.2 ∈ p.1

theorem Supports.shift_mem (hA : IsUnionClosed A) (h : Supports A T g) {p : Finset α × α}
    (hp : p ∈ outPairs A T) : shift A g p ∈ inPairs A T := by
  simp only [outPairs, inPairs, mem_filter, mem_product] at hp ⊢
  exact ⟨⟨h.stop_mem hA hp.1.1 hp.1.2, h.iterate_mem hp.1.2 _⟩,
    mem_union_right _ (mem_walk.2 ⟨_, le_rfl, rfl⟩)⟩

theorem Supports.shift_injOn (hA : IsUnionClosed A) (h : Supports A T g) :
    Set.InjOn (shift A g) (outPairs A T) := by
  rintro ⟨U, x⟩ hp ⟨V, y⟩ hq heq
  simp only [outPairs, coe_filter, mem_product, Set.mem_ofPred_eq] at hp hq
  obtain ⟨⟨hU, hx⟩, hxU⟩ := hp
  obtain ⟨⟨hV, hy⟩, hyV⟩ := hq
  simp only [shift, Prod.mk.injEq] at heq
  obtain ⟨h1, h2⟩ := heq
  have hUV : U = V := by
    apply Subset.antisymm
    · refine h.subset_of_avoids hA hV hy hU (h1 ▸ subset_union_left) ?_
      rw [← h2]
      exact h.iterate_notMem hA hU hx hxU le_rfl
    · refine h.subset_of_avoids hA hU hx hV (h1 ▸ subset_union_left) ?_
      rw [h2]
      exact h.iterate_notMem hA hV hy hyV le_rfl
  subst hUV
  have hy1 : y ∈ walk g x (stop A g U x) := by
    have : y ∈ U ∪ walk g x (stop A g U x) :=
      h1 ▸ mem_union_right _ (mem_walk.2 ⟨0, Nat.zero_le _, rfl⟩)
    exact (mem_union.1 this).resolve_left hyV
  have hx1 : x ∈ walk g y (stop A g U y) := by
    have : x ∈ U ∪ walk g y (stop A g U y) :=
      h1 ▸ mem_union_right _ (mem_walk.2 ⟨0, Nat.zero_le _, rfl⟩)
    exact (mem_union.1 this).resolve_left hxU
  obtain ⟨j, hj, hjy⟩ := mem_walk.1 hy1
  obtain ⟨k, hk, hkx⟩ := mem_walk.1 hx1
  rcases le_total (stop A g U x) (stop A g U y) with hle | hle
  · have h3 : g^[stop A g U x - j] y = g^[stop A g U y] y := by
      rw [← h2, ← hjy, ← Function.iterate_add_apply, Nat.sub_add_cancel hj]
    have h4 := h.iterate_inj hA hU hy (by omega) le_rfl h3
    obtain rfl : j = 0 := by omega
    exact Prod.ext rfl hjy
  · have h3 : g^[stop A g U y - k] x = g^[stop A g U x] x := by
      rw [h2, ← hkx, ← Function.iterate_add_apply, Nat.sub_add_cancel hk]
    have h4 := h.iterate_inj hA hU hx (by omega) le_rfl h3
    obtain rfl : k = 0 := by omega
    exact Prod.ext rfl hkx.symm

end Core

section Families

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The vertex sets `S` (the empty set included) in which every vertex has an out-neighbour
inside `S`.  `N v` is the set of out-neighbours of `v`. -/
def selfSupporting (N : V → Finset V) : Finset (Finset V) :=
  univ.filter fun S => ∀ v ∈ S, ∃ u ∈ N v, u ∈ S

variable {N : V → Finset V} {g : V → V}

theorem mem_fam {S : Finset V} : S ∈ selfSupporting N ↔ ∀ v ∈ S, ∃ u ∈ N v, u ∈ S := by
  simp [selfSupporting]

theorem fam_union : IsUnionClosed (selfSupporting N) := by
  intro X hX Y hY
  rw [mem_fam] at *
  intro v hv
  rcases mem_union.1 hv with h | h
  · obtain ⟨u, hu, hs⟩ := hX v h
    exact ⟨u, hu, mem_union_left _ hs⟩
  · obtain ⟨u, hu, hs⟩ := hY v h
    exact ⟨u, hu, mem_union_right _ hs⟩

theorem empty_fam : ∅ ∈ selfSupporting N := mem_fam.2 fun v hv => absurd hv (notMem_empty v)

theorem maps_mem_fam (hg : ∀ v, g v ∈ N v) {S : Finset V} (h : ∀ v ∈ S, g v ∈ S) :
    S ∈ selfSupporting N := mem_fam.2 fun v hv => ⟨g v, hg v, h v hv⟩

theorem fam_supports (hg : ∀ v, g v ∈ N v) : Supports (selfSupporting N) univ g where
  maps _ _ := mem_univ _
  step t _ U hU hgt := by
    rw [mem_fam] at *
    intro v hv
    rcases mem_insert.1 hv with rfl | h
    · exact ⟨g v, hg v, mem_insert_of_mem hgt⟩
    · obtain ⟨u, hu, hs⟩ := hU v h
      exact ⟨u, hu, mem_insert_of_mem hs⟩
  invariant_mem _ _ _ h := maps_mem_fam hg h

/-- Twice the total size minus `|W|` times the number of members, over the members inside `W`. -/
def exc (N : V → Finset V) (W : Finset V) : ℤ :=
  2 * (∑ S ∈ (selfSupporting N).filter (· ⊆ W), (#S : ℤ)) -
    #W * #((selfSupporting N).filter (· ⊆ W))

/-- The pairs `(S, y)`, `y ∈ S`, that are not hit by the walk injection. -/
noncomputable def Bad (N : V → Finset V) (g : V → V) (q : Finset V × V) : Prop :=
  q.1 ∈ selfSupporting N ∧ q.2 ∈ q.1 ∧
    q ∉ (outPairs (selfSupporting N) univ).image (shift (selfSupporting N) g)

open Classical in
/-- The bad pairs inside `W`. -/
noncomputable def badPairs (N : V → Finset V) (g : V → V) (W : Finset V) :
    Finset (Finset V × V) :=
  univ.filter fun q => q.1 ⊆ W ∧ Bad N g q

theorem mem_badPairs {W : Finset V} {q : Finset V × V} :
    q ∈ badPairs N g W ↔ q.1 ⊆ W ∧ Bad N g q := by simp [badPairs]

omit [Fintype V] in
theorem walk_subset {W : Finset V} (hW : ∀ v ∈ W, g v ∈ W) {x : V} (hx : x ∈ W) (n : ℕ) :
    walk g x n ⊆ W := by
  have key : ∀ i, g^[i] x ∈ W := by
    intro i
    induction i with
    | zero => exact hx
    | succ i ih => rw [Function.iterate_succ_apply']; exact hW _ ih
  intro z hz
  obtain ⟨i, -, rfl⟩ := mem_walk.1 hz
  exact key i

/-- The excess counts the bad pairs. -/
theorem exc_eq (hg : ∀ v, g v ∈ N v) {W : Finset V} (hW : ∀ v ∈ W, g v ∈ W) :
    exc N W = #(badPairs N g W) := by
  classical
  set A := selfSupporting N with hA
  set AW := A.filter (· ⊆ W) with hAW
  have hs := fam_supports hg
  have hin : #((AW ×ˢ W).filter fun p => p.2 ∈ p.1) = ∑ S ∈ AW, #S := by
    rw [card_filter, sum_product]
    refine sum_congr rfl fun S hS => ?_
    rw [← card_filter, filter_mem_eq_inter, inter_eq_right.2 (mem_filter.1 hS).2]
  have hall : #((AW ×ˢ W).filter fun p => p.2 ∈ p.1) +
      #((AW ×ˢ W).filter fun p => p.2 ∉ p.1) = #AW * #W := by
    rw [card_filter_add_card_filter_not, card_product]
  have hsplit : (AW ×ˢ W).filter (fun p => p.2 ∈ p.1) =
      ((AW ×ˢ W).filter fun p => p.2 ∉ p.1).image (shift A g) ∪ badPairs N g W := by
    ext ⟨S, y⟩
    simp only [mem_filter, mem_product, mem_union, mem_image, mem_badPairs, Bad, outPairs,
      hAW, Prod.exists, mem_univ, and_true]
    constructor
    · rintro ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
      by_cases h : ∃ U x, (U ∈ A ∧ x ∉ U) ∧ shift A g (U, x) = (S, y)
      · left
        obtain ⟨U, x, ⟨hU, hx⟩, he⟩ := h
        have he1 : U ∪ walk g x (stop A g U x) = S := congrArg Prod.fst he
        refine ⟨U, x, ⟨⟨⟨hU, ?_⟩, ?_⟩, hx⟩, he⟩
        · exact (he1 ▸ subset_union_left).trans h2
        · exact h2 (he1 ▸ mem_union_right _ (mem_walk.2 ⟨0, Nat.zero_le _, rfl⟩))
      · exact Or.inr ⟨h2, h1, h4, h⟩
    · rintro (⟨U, x, ⟨⟨⟨hU, hUW⟩, hx⟩, hxU⟩, he⟩ | ⟨h1, h2, h3, h4⟩)
      · have he1 : U ∪ walk g x (stop A g U x) = S := congrArg Prod.fst he
        have he2 : g^[stop A g U x] x = y := congrArg Prod.snd he
        have hSW : S ⊆ W := he1 ▸ union_subset hUW (walk_subset hW hx _)
        have hyS : y ∈ S := he1 ▸ he2 ▸ mem_union_right _ (mem_walk.2 ⟨_, le_rfl, rfl⟩)
        exact ⟨⟨⟨he1 ▸ hs.stop_mem fam_union hU (mem_univ x), hSW⟩, hSW hyS⟩, hyS⟩
      · exact ⟨⟨⟨h2, h1⟩, h1 h3⟩, h3⟩
  have hdisj : Disjoint (((AW ×ˢ W).filter fun p => p.2 ∉ p.1).image (shift A g))
      (badPairs N g W) := by
    rw [disjoint_left]
    intro q hq hb
    refine (mem_badPairs.1 hb).2.2.2 (image_subset_image ?_ hq)
    intro p hp
    simp only [mem_filter, mem_product, hAW] at hp
    simp only [outPairs, mem_filter, mem_product, mem_univ, and_true]
    exact ⟨hp.1.1.1, hp.2⟩
  have hinj : #(((AW ×ˢ W).filter fun p => p.2 ∉ p.1).image (shift A g)) =
      #((AW ×ˢ W).filter fun p => p.2 ∉ p.1) := by
    refine card_image_of_injOn ((hs.shift_injOn fam_union).mono ?_)
    intro p hp
    simp only [coe_filter, mem_product, Set.mem_ofPred_eq, hAW, mem_filter] at hp
    simp only [outPairs, coe_filter, mem_product, Set.mem_ofPred_eq, mem_univ, and_true]
    exact ⟨hp.1.1.1, hp.2⟩
  have h5 := congrArg card hsplit
  rw [card_union_of_disjoint hdisj, hinj] at h5
  rw [exc, ← hA, ← hAW, ← Nat.cast_sum]
  have h6 : 2 * ∑ S ∈ AW, #S = #W * #AW + #(badPairs N g W) := by
    rw [mul_comm #W]
    omega
  have h7 : (2 * (∑ S ∈ AW, #S : ℕ) : ℤ) = #W * #AW + #(badPairs N g W) := by exact_mod_cast h6
  linarith

theorem exc_nonneg (hN : ∀ v, (N v).Nonempty) {W : Finset V} (hW : W ∈ selfSupporting N) :
    ∃ g : V → V, (∀ v, g v ∈ N v) ∧ (∀ v ∈ W, g v ∈ W) ∧ 0 ≤ exc N W := by
  have : ∀ v, ∃ u, u ∈ N v ∧ (v ∈ W → u ∈ W) := by
    intro v
    by_cases hv : v ∈ W
    · obtain ⟨u, hu, h⟩ := mem_fam.1 hW v hv
      exact ⟨u, hu, fun _ => h⟩
    · obtain ⟨u, hu⟩ := hN v
      exact ⟨u, hu, fun h => absurd h hv⟩
  choose g hg using this
  refine ⟨g, fun v => (hg v).1, fun v => (hg v).2, ?_⟩
  rw [exc_eq (fun v => (hg v).1) fun v => (hg v).2]
  exact Int.natCast_nonneg _

/-- What it means for a pair not to be bad. -/
theorem of_not_bad (hg : ∀ v, g v ∈ N v) {S : Finset V} {y : V} (hS : S ∈ selfSupporting N)
    (hy : y ∈ S) (hb : ¬ Bad N g (S, y)) :
    ∃ U ∈ selfSupporting N, U ⊆ S ∧ y ∉ U ∧
      (∀ z ∈ S, z ∉ U → z ≠ y → g z ∈ S ∧ g z ∉ U) ∧
      ∀ z ∈ S, z ∉ U → z ≠ y → ∀ z' ∈ S, z' ∉ U → z' ≠ y → g z = g z' → z = z' := by
  have h := fam_supports hg
  have hA := fam_union (N := N)
  simp only [Bad, not_and, not_not] at hb
  obtain ⟨⟨U, x⟩, hp, hs⟩ := mem_image.1 (hb hS hy)
  simp only [outPairs, mem_filter, mem_product, mem_univ, and_true] at hp
  obtain ⟨hU, hxU⟩ := hp
  have hx := mem_univ x
  simp only [shift, Prod.mk.injEq] at hs
  obtain ⟨rfl, rfl⟩ := hs
  have hpt : ∀ z ∈ U ∪ walk g x (stop (selfSupporting N) g U x), z ∉ U →
      z ≠ g^[stop (selfSupporting N) g U x] x →
      ∃ i < stop (selfSupporting N) g U x, g^[i] x = z := by
    intro z hz hzU hzy
    obtain ⟨i, hi, rfl⟩ := mem_walk.1 ((mem_union.1 hz).resolve_left hzU)
    rcases hi.lt_or_eq with hi | rfl
    · exact ⟨i, hi, rfl⟩
    · exact absurd rfl hzy
  refine ⟨U, hU, subset_union_left, h.iterate_notMem hA hU hx hxU le_rfl, ?_, ?_⟩
  · intro z hz hzU hzy
    obtain ⟨i, hi, rfl⟩ := hpt z hz hzU hzy
    rw [← Function.iterate_succ_apply' g i x]
    exact ⟨mem_union_right _ (mem_walk.2 ⟨i + 1, hi, rfl⟩),
      h.iterate_notMem hA hU hx hxU hi⟩
  · intro z hz hzU hzy z' hz' hzU' hzy' hgz
    obtain ⟨i, hi, rfl⟩ := hpt z hz hzU hzy
    obtain ⟨j, hj, rfl⟩ := hpt z' hz' hzU' hzy'
    rw [← Function.iterate_succ_apply' g i x, ← Function.iterate_succ_apply' g j x] at hgz
    have := h.iterate_inj hA hU hx (Nat.succ_le_of_lt hi) (Nat.succ_le_of_lt hj) hgz
    rw [Nat.succ_injective this]


/-- `S` is a smallest nonempty member: a chordless directed cycle. -/
def IsMin (N : V → Finset V) (S : Finset V) : Prop :=
  S ∈ selfSupporting N ∧ S.Nonempty ∧ ∀ U ∈ selfSupporting N, U ⊆ S → U = ∅ ∨ U = S

theorem orbit_exists (hg : ∀ v, g v ∈ N v) (x : V) :
    ∃ m, walk g x m ∈ selfSupporting N ∧
      ∀ i ≤ m, ∀ j ≤ m, g^[i] x = g^[j] x → i = j := by
  have hs := fam_supports hg
  refine ⟨stop (selfSupporting N) g ∅ x, ?_, fun i hi j hj h =>
    hs.iterate_inj fam_union empty_fam (mem_univ x) hi hj h⟩
  simpa using hs.stop_mem fam_union empty_fam (mem_univ x)

omit [Fintype V] in
theorem card_walk {x : V} {m : ℕ} (h : ∀ i ≤ m, ∀ j ≤ m, g^[i] x = g^[j] x → i = j) :
    #(walk g x m) = m + 1 := by
  rw [walk, card_image_of_injOn, card_range]
  intro i hi j hj hij
  simp only [coe_range, Set.mem_Iio] at hi hj
  exact h i (by omega) j (by omega) hij

omit [Fintype V] in
theorem self_mem_walk (x : V) (m : ℕ) : x ∈ walk g x m := mem_walk.2 ⟨0, Nat.zero_le _, rfl⟩

/-- A map preserving a smallest member permutes it. -/
theorem IsMin.injOn {S : Finset V} (hS : IsMin N S) (hg : ∀ v ∈ S, g v ∈ N v)
    (hW : ∀ v ∈ S, g v ∈ S) : S.image g = S ∧ Set.InjOn g S := by
  have h1 : S.image g ⊆ S := image_subset_iff.2 hW
  have h2 : S.image g ∈ selfSupporting N := mem_fam.2 fun v hv =>
    ⟨g v, hg v (h1 hv), mem_image_of_mem _ (h1 hv)⟩
  have h3 : S.image g = S := by
    rcases hS.2.2 _ h2 h1 with h | h
    · exact absurd h (hS.2.1.image g).ne_empty
    · exact h
  exact ⟨h3, card_image_iff.1 (by rw [h3])⟩

/-- A smallest member has no chords. -/
theorem IsMin.out {S : Finset V} (hS : IsMin N S) (hg : ∀ v ∈ S, g v ∈ N v)
    (hW : ∀ v ∈ S, g v ∈ S) {v u : V} (hv : v ∈ S) (hu : u ∈ N v) (huS : u ∈ S) : u = g v := by
  by_contra hne
  have h1 := hS.injOn (g := Function.update g v u) (by
      intro w hw
      by_cases h : w = v
      · subst h; simpa using hu
      · rw [Function.update_of_ne h]; exact hg w hw) (by
      intro w hw
      by_cases h : w = v
      · subst h; simpa using huS
      · rw [Function.update_of_ne h]; exact hW w hw)
  have h2 : g v ∈ S.image (Function.update g v u) := by rw [h1.1]; exact hW v hv
  obtain ⟨w, hw, hwv⟩ := mem_image.1 h2
  by_cases h : w = v
  · subst h
    rw [Function.update_self] at hwv
    exact hne hwv
  · rw [Function.update_of_ne h] at hwv
    exact h ((hS.injOn hg hW).2 hw hv hwv)

theorem IsMin.orbit {S : Finset V} (hS : IsMin N S) (hg : ∀ v, g v ∈ N v)
    (hW : ∀ v ∈ S, g v ∈ S) {x : V} (hx : x ∈ S) :
    ∃ m, #S = m + 1 ∧ S = walk g x m ∧ (∀ i ≤ m, ∀ j ≤ m, g^[i] x = g^[j] x → i = j) ∧
      g^[m + 1] x = x := by
  obtain ⟨m, hm, hinj⟩ := orbit_exists hg x
  have h1 : walk g x m = S := by
    rcases hS.2.2 _ hm (walk_subset hW hx m) with h | h
    · exact absurd (h ▸ self_mem_walk x m) (notMem_empty _)
    · exact h
  refine ⟨m, by rw [← h1, card_walk hinj], h1.symm, hinj, ?_⟩
  have h2 : g^[m + 1] x ∈ walk g x m := by
    rw [h1, Function.iterate_succ_apply']
    exact hW _ (h1 ▸ mem_walk.2 ⟨m, le_rfl, rfl⟩)
  obtain ⟨i, hi, hix⟩ := mem_walk.1 h2
  cases i with
  | zero => exact hix.symm
  | succ i =>
    exfalso
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply'] at hix
    have h3 := (hS.injOn (fun v _ => hg v) hW).2
      (h1 ▸ mem_walk.2 ⟨i, by omega, rfl⟩) (h1 ▸ mem_walk.2 ⟨m, le_rfl, rfl⟩) hix
    have := hinj i (by omega) m le_rfl h3
    omega

/-- First source of bad pairs. -/
theorem bad_of_leave (hg : ∀ v, g v ∈ N v) {S : Finset V} {s y : V}
    (hS : S ∈ selfSupporting N) (hy : y ∈ S) (hs : s ∈ S) (hsy : s ≠ y) (hgs : g s ∉ S)
    (hU : ∀ U ∈ selfSupporting N, U ⊆ S → y ∉ U → s ∉ U) : Bad N g (S, y) := by
  by_contra hb
  obtain ⟨U, hUA, hUS, hyU, h1, -⟩ := of_not_bad hg hS hy hb
  exact hgs (h1 s hs (hU U hUA hUS hyU) hsy).1

/-- Second source of bad pairs. -/
theorem bad_of_erase (hg : ∀ v, g v ∈ N v) {S : Finset V} {p : V}
    (hS : S ∈ selfSupporting N) (hp : p ∈ S) (he : S.erase p ∉ selfSupporting N)
    (hgp : ∀ z ∈ S, g z ≠ p) : Bad N g (S, p) := by
  by_contra hb
  obtain ⟨U, hUA, hUS, hpU, h1, -⟩ := of_not_bad hg hS hp hb
  refine he (mem_fam.2 fun v hv => ?_)
  obtain ⟨hvp, hvS⟩ := mem_erase.1 hv
  by_cases hvU : v ∈ U
  · obtain ⟨u, hu, huU⟩ := mem_fam.1 hUA v hvU
    exact ⟨u, hu, mem_erase.2 ⟨fun h => hpU (h ▸ huU), hUS huU⟩⟩
  · exact ⟨g v, hg v, mem_erase.2 ⟨hgp v hvS, (h1 v hvS hvU hvp).1⟩⟩

theorem badPairs_mono {S W : Finset V} (h : S ⊆ W) : badPairs N g S ⊆ badPairs N g W := by
  intro q hq
  rw [mem_badPairs] at *
  exact ⟨hq.1.trans h, hq.2⟩

/-- A choice of out-neighbours respecting finitely many constraints. -/
theorem choice_of (hN : ∀ v, (N v).Nonempty) {S Y : Finset V} (hS : S ∈ selfSupporting N)
    (hY : Y ∈ selfSupporting N) (hYS : Y ⊆ S) :
    ∃ g : V → V, (∀ v, g v ∈ N v) ∧ (∀ v ∈ S, g v ∈ S) ∧ ∀ v ∈ Y, g v ∈ Y := by
  have : ∀ v, ∃ u, u ∈ N v ∧ (v ∈ S → u ∈ S) ∧ (v ∈ Y → u ∈ Y) := by
    intro v
    by_cases hvY : v ∈ Y
    · obtain ⟨u, hu, h⟩ := mem_fam.1 hY v hvY
      exact ⟨u, hu, fun _ => hYS h, fun _ => h⟩
    · by_cases hv : v ∈ S
      · obtain ⟨u, hu, h⟩ := mem_fam.1 hS v hv
        exact ⟨u, hu, fun _ => h, fun h => absurd h hvY⟩
      · obtain ⟨u, hu⟩ := hN v
        exact ⟨u, hu, fun h => absurd h hv, fun h => absurd h hvY⟩
  choose g hg using this
  exact ⟨g, fun v => (hg v).1, fun v => (hg v).2.1, fun v => (hg v).2.2⟩

/-- A smallest member of a given member that meets a given set. -/
theorem exists_least {S M : Finset V} (hS : S ∈ selfSupporting N) (h : ∃ u ∈ M, u ∈ S) :
    ∃ Y ∈ selfSupporting N, Y ⊆ S ∧ (∃ u ∈ M, u ∈ Y) ∧
      ∀ U ∈ selfSupporting N, U ⊆ Y → (∃ u ∈ M, u ∈ U) → U = Y := by
  obtain ⟨Y, hY, hmin⟩ := exists_min_image
    ((selfSupporting N).filter fun U => U ⊆ S ∧ ∃ u ∈ M, u ∈ U) card
    ⟨S, mem_filter.2 ⟨hS, Subset.rfl, h⟩⟩
  obtain ⟨h1, h2, h3⟩ := mem_filter.1 hY
  exact ⟨Y, h1, h2, h3, fun U hU hUY hU3 => eq_of_subset_of_card_le hUY
    (hmin U (mem_filter.2 ⟨hU, hUY.trans h2, hU3⟩))⟩

/-- **One more vertex.**  If `W` is a member and `p ∉ W` has an out-neighbour in `W`, adding `p`
raises the excess by at least one. -/
theorem exc_insert (hN : ∀ v, (N v).Nonempty) (hl : ∀ v, v ∉ N v) {W : Finset V} {p : V}
    (hW : W ∈ selfSupporting N) (hp : p ∉ W) (hpW : ∃ u ∈ N p, u ∈ W) :
    exc N W + 1 ≤ exc N (insert p W) := by
  classical
  obtain ⟨Y, hY, hYW, ⟨w, hwp, hwY⟩, hmin⟩ := exists_least hW hpW
  obtain ⟨g₀, hg₀, hg₀W, hg₀Y⟩ := choice_of hN hW hY hYW
  set g := Function.update g₀ p w with hgdef
  have hgp : g p = w := Function.update_self ..
  have hgne : ∀ v, v ≠ p → g v = g₀ v := fun v hv => Function.update_of_ne hv ..
  have hg : ∀ v, g v ∈ N v := by
    intro v
    by_cases h : v = p
    · rw [h, hgp]; exact hwp
    · rw [hgne v h]; exact hg₀ v
  have hgW : ∀ v ∈ W, g v ∈ W := fun v hv => by
    rw [hgne v fun h => hp (h ▸ hv)]; exact hg₀W v hv
  have hgY : ∀ v ∈ Y, g v ∈ Y := fun v hv => by
    rw [hgne v fun h => hp (h ▸ hYW hv)]; exact hg₀Y v hv
  have hgW' : ∀ v ∈ insert p W, g v ∈ insert p W := by
    intro v hv
    rcases mem_insert.1 hv with rfl | h
    · rw [hgp]; exact mem_insert_of_mem (hYW hwY)
    · exact mem_insert_of_mem (hgW v h)
  have hnp : ∀ v ∈ insert p W, g v ≠ p := by
    intro v hv h
    rcases mem_insert.1 hv with rfl | h1
    · rw [hgp] at h; exact hp (h ▸ hYW hwY)
    · exact hp (h ▸ hgW v h1)
  suffices h : ∃ q, q.1 ⊆ insert p W ∧ p ∈ q.1 ∧ Bad N g q by
    obtain ⟨q, h1, h2, h3⟩ := h
    rw [exc_eq hg hgW, exc_eq hg hgW']
    have h4 : badPairs N g W ⊂ badPairs N g (insert p W) := by
      refine Finset.ssubset_iff_subset_ne.2 ⟨badPairs_mono (subset_insert _ _), fun he => ?_⟩
      have h5 : q ∈ badPairs N g W := by rw [he]; exact mem_badPairs.2 ⟨h1, h3⟩
      exact hp ((mem_badPairs.1 h5).1 h2)
    exact_mod_cast card_lt_card h4
  by_cases hcase : ∃ S ∈ selfSupporting N, S ⊆ insert p W ∧ p ∈ S ∧ S.erase p ∉ selfSupporting N
  · obtain ⟨S, hS, hSW, hpS, he⟩ := hcase
    exact ⟨(S, p), hSW, hpS, bad_of_erase hg hS hpS he fun z hz => hnp z (hSW hz)⟩
  push Not at hcase
  obtain ⟨m, hm, hinj⟩ := orbit_exists hg w
  have hwalk : walk g w m = Y :=
    hmin _ hm (walk_subset hgY hwY m) ⟨w, hwp, self_mem_walk w m⟩
  have hin : ∀ i ≤ m, g^[i] w ∈ Y := fun i hi => hwalk ▸ mem_walk.2 ⟨i, hi, rfl⟩
  have hpY : p ∉ Y := fun h => hp (hYW h)
  have hm0 : m ≠ 0 := by
    rintro rfl
    have h1 := hgY w hwY
    rw [← hwalk, walk_zero, mem_singleton] at h1
    exact hl w (by have := hg w; rwa [h1] at this)
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  have hS : insert p Y ∈ selfSupporting N :=
    (fam_supports hg).step p (mem_univ _) Y hY (by rw [hgp]; exact hwY)
  have hSW : insert p Y ⊆ insert p W := insert_subset_insert _ hYW
  refine ⟨(insert p Y, g^[k] w), hSW, mem_insert_self _ _, ?_⟩
  by_contra hb
  have hky : g^[k] w ∈ Y := hin k (by omega)
  obtain ⟨U, hU, hUS, hyU, h1, h2⟩ := of_not_bad hg hS (mem_insert_of_mem hky) hb
  have hpU : p ∉ U := by
    intro hpU
    have h3 := hcase U hU (hUS.trans hSW) hpU
    obtain ⟨u, hu, huU⟩ := mem_fam.1 hU p hpU
    have h4 : U.erase p = Y := hmin _ h3 (by
      intro z hz
      obtain ⟨hz1, hz2⟩ := mem_erase.1 hz
      exact (mem_insert.1 (hUS hz2)).resolve_left hz1)
      ⟨u, hu, mem_erase.2 ⟨fun h => hl p (h ▸ hu), huU⟩⟩
    exact hyU (mem_of_mem_erase (h4.symm ▸ hky : g^[k] w ∈ U.erase p))
  have hpk : p ≠ g^[k] w := fun h => hpY (h ▸ hky)
  have hpS : p ∈ insert p Y := mem_insert_self _ _
  have hchain : ∀ i ≤ k, g^[i] w ∉ U := by
    intro i
    induction i with
    | zero =>
      intro _
      have := (h1 p hpS hpU hpk).2
      rwa [hgp] at this
    | succ i ih =>
      intro hi
      rw [Function.iterate_succ_apply']
      refine (h1 _ (mem_insert_of_mem (hin i (by omega))) (ih (by omega)) fun h => ?_).2
      have := hinj i (by omega) k (by omega) h
      omega
  have hlast := hin (k + 1) le_rfl
  have hlk : g^[k + 1] w ≠ g^[k] w := fun h => by
    have := hinj (k + 1) le_rfl k (by omega) h
    omega
  by_cases hlU : g^[k + 1] w ∈ U
  · obtain ⟨u, hu, huU⟩ := mem_fam.1 hU _ hlU
    have huY : u ∈ Y :=
      (mem_insert.1 (hUS huU)).resolve_left fun h => hpU (h ▸ huU)
    rw [← hwalk] at huY
    obtain ⟨i, hi, rfl⟩ := mem_walk.1 huY
    rcases Nat.lt_or_ge i (k + 1) with hi' | hi'
    · exact hchain i (by omega) huU
    · obtain rfl : i = k + 1 := by omega
      exact hl _ hu
  · have h3 := hgY _ hlast
    rw [← hwalk] at h3
    obtain ⟨i, hi, hiw⟩ := mem_walk.1 h3
    cases i with
    | zero =>
      have h4 := h2 p hpS hpU hpk _ (mem_insert_of_mem hlast) hlU hlk (by rw [hgp]; exact hiw)
      exact hpY (h4 ▸ hlast)
    | succ i =>
      rw [Function.iterate_succ_apply'] at hiw
      by_cases hik : i = k
      · subst hik
        have h5 : g^[i + 1] w = g (g^[i + 1] w) := by
          rw [← hiw, ← Function.iterate_succ_apply' g i w]
        exact hl _ (by have := hg (g^[i + 1] w); rwa [← h5] at this)
      · have h4 := h2 _ (mem_insert_of_mem (hin i (by omega))) (hchain i (by omega))
          (fun h => hik (hinj i (by omega) k (by omega) h)) _ (mem_insert_of_mem hlast) hlU hlk hiw
        have := hinj i (by omega) (k + 1) le_rfl h4
        omega

omit [Fintype V] [DecidableEq V] in
theorem iterate_congr {S : Finset V} {g₀ g : V → V} (hW : ∀ v ∈ S, g₀ v ∈ S)
    (h : ∀ v ∈ S, g v = g₀ v) {x : V} (hx : x ∈ S) (n : ℕ) :
    g^[n] x = g₀^[n] x ∧ g₀^[n] x ∈ S := by
  induction n with
  | zero => exact ⟨rfl, hx⟩
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih.1]
    exact ⟨h _ ih.2, hW _ ih.2⟩

/-- **One more vertex on a cycle.**  If `S` is a chordless cycle and `p ∉ S` has an out-neighbour in
`S`, the excess of `S ∪ {p}` is at least `|S| - 1`. -/
theorem exc_insert_min (hN : ∀ v, (N v).Nonempty) (hl : ∀ v, v ∉ N v) {S : Finset V} {p : V}
    (hS : IsMin N S) (hp : p ∉ S) (hpS : ∃ u ∈ N p, u ∈ S) :
    (#S : ℤ) - 1 ≤ exc N (insert p S) := by
  classical
  obtain ⟨g₀, hg₀, hg₀S, -⟩ := choice_of hN hS.1 hS.1 Subset.rfl
  -- a base point `z`, an index `a` with `p → g₀^a z`, and what the pair `(z, a)` has to satisfy
  have hpick : ∃ z ∈ S, ∃ a, a < #S ∧ g₀^[a] z ∈ N p ∧
      (a = 0 ∨ ∃ c ∈ S, p ∈ N c ∧ g₀ c = z) ∧
      ∀ c' ∈ S, p ∈ N c' → ∀ a' < #S, g₀^[a'] (g₀ c') ∈ N p → a' ≤ a := by
    obtain ⟨w, hwp, hwS⟩ := hpS
    by_cases hI : ∃ v ∈ S, p ∈ N v
    · obtain ⟨c, hc, hcp⟩ := hI
      obtain ⟨m, hm, hwalk, -, -⟩ := hS.orbit hg₀ hg₀S (hg₀S c hc)
      obtain ⟨i, hi, hiw⟩ := mem_walk.1 (hwalk ▸ hwS)
      obtain ⟨⟨c', a⟩, hca, hmax⟩ := exists_max_image
        ((S ×ˢ range #S).filter fun q => p ∈ N q.1 ∧ g₀^[q.2] (g₀ q.1) ∈ N p) Prod.snd
        ⟨(c, i), by
          simp only [mem_filter, mem_product, mem_range]
          exact ⟨⟨hc, by omega⟩, hcp, by rw [hiw]; exact hwp⟩⟩
      simp only [mem_filter, mem_product, mem_range] at hca
      refine ⟨g₀ c', hg₀S _ hca.1.1, a, hca.1.2, hca.2.2, Or.inr ⟨c', hca.1.1, hca.2.1, rfl⟩, ?_⟩
      intro d hd hdp a' ha' h
      exact hmax (d, a') (by
        simp only [mem_filter, mem_product, mem_range]
        exact ⟨⟨hd, ha'⟩, hdp, h⟩)
    · exact ⟨w, hwS, 0, hS.2.1.card_pos, hwp, Or.inl rfl,
        fun c hc hcp => absurd ⟨c, hc, hcp⟩ hI⟩
  obtain ⟨z, hz, a, ha, hap, hc, hmax⟩ := hpick
  have hg₀a : g₀^[a] z ∈ S := (iterate_congr hg₀S (fun _ _ => rfl) hz a).2
  set g := Function.update g₀ p (g₀^[a] z) with hgdef
  have hgp : g p = g₀^[a] z := Function.update_self ..
  have hgne : ∀ v, v ≠ p → g v = g₀ v := fun v hv => Function.update_of_ne hv ..
  have hgS₀ : ∀ v ∈ S, g v = g₀ v := fun v hv => hgne v fun h => hp (h ▸ hv)
  have hit : ∀ x ∈ S, ∀ n, g^[n] x = g₀^[n] x := fun x hx n =>
    (iterate_congr hg₀S hgS₀ hx n).1
  rw [← hit z hz] at hap hgp hg₀a
  have hg : ∀ v, g v ∈ N v := by
    intro v
    by_cases h : v = p
    · rw [h, hgp]; exact hap
    · rw [hgne v h]; exact hg₀ v
  have hgS : ∀ v ∈ S, g v ∈ S := fun v hv => by rw [hgS₀ v hv]; exact hg₀S v hv
  have hgS' : ∀ v ∈ insert p S, g v ∈ insert p S := by
    intro v hv
    rcases mem_insert.1 hv with rfl | h
    · rw [hgp]; exact mem_insert_of_mem hg₀a
    · exact mem_insert_of_mem (hgS v h)
  have hnp : ∀ v ∈ insert p S, g v ≠ p := by
    intro v hv h
    rcases mem_insert.1 hv with rfl | h1
    · rw [hgp] at h; exact hp (h ▸ hg₀a)
    · exact hp (h ▸ hgS v h1)
  obtain ⟨m, hcard, hwalk, hinj, hper⟩ := hS.orbit hg hgS hz
  have hin : ∀ i, g^[i] z ∈ S := fun i => by
    have := walk_subset hgS hz i
    exact this (mem_walk.2 ⟨i, le_rfl, rfl⟩)
  -- the final segments of the cycle
  let X : ℕ → Finset V := fun b => (Icc b m).image fun i => g^[i] z
  have hX : ∀ b x, x ∈ X b ↔ ∃ i, b ≤ i ∧ i ≤ m ∧ g^[i] z = x := by
    intro b x
    simp only [X, mem_image, mem_Icc, and_assoc]
  have hXS : ∀ b, X b ⊆ S := by
    intro b x hx
    obtain ⟨i, -, -, rfl⟩ := (hX b x).1 hx
    exact hin i
  have hpX : ∀ b, p ∉ X b := fun b h => hp (hXS b h)
  have hsmall : ∀ b, 1 ≤ b → z ∉ X b := by
    intro b hb h
    obtain ⟨i, h1, h2, h3⟩ := (hX b z).1 h
    have := hinj i h2 0 (Nat.zero_le _) h3
    omega
  have hpI : ∀ b, 1 ≤ b → b ≤ a → p ∈ N (g^[m] z) := by
    intro b hb hba
    rcases hc with h0 | ⟨c, hcS, hcp, hcz⟩
    · omega
    · have h1 : g c = g (g^[m] z) := by
        rw [hgS₀ c hcS, hcz, ← Function.iterate_succ_apply' g m z, hper]
      rw [← (hS.injOn (fun v _ => hg v) hgS).2 hcS (hin m) h1]
      exact hcp
  have hK : ∀ b ≤ a, insert p (X b) ∈ selfSupporting N := by
    intro b hb
    refine mem_fam.2 fun v hv => ?_
    rcases mem_insert.1 hv with rfl | h
    · exact ⟨_, hap, mem_insert_of_mem ((hX b _).2 ⟨a, hb, by omega, rfl⟩)⟩
    · obtain ⟨i, h1, h2, rfl⟩ := (hX b v).1 h
      rcases h2.lt_or_eq with h2 | rfl
      · exact ⟨g^[i + 1] z, by rw [Function.iterate_succ_apply']; exact hg _,
          mem_insert_of_mem ((hX b _).2 ⟨i + 1, by omega, h2, rfl⟩)⟩
      · rcases Nat.eq_zero_or_pos b with rfl | hb0
        · exact ⟨z, by
              have := hg (g^[i] z)
              rwa [← Function.iterate_succ_apply' g i z, hper] at this,
            mem_insert_of_mem ((hX 0 z).2 ⟨0, le_rfl, Nat.zero_le _, rfl⟩)⟩
        · exact ⟨p, hpI b hb0 hb, mem_insert_self _ _⟩
  have hKS : ∀ b, insert p (X b) ⊆ insert p S := fun b => insert_subset_insert _ (hXS b)
  -- the bad pairs of the first kind
  have hbad1 : ∀ b, 1 ≤ b → b ≤ a → Bad N g (insert p (X b), p) := by
    intro b hb hba
    refine bad_of_erase hg (hK b hba) (mem_insert_self _ _) ?_ fun v hv => hnp v (hKS b hv)
    rw [erase_insert (hpX b)]
    intro h
    rcases hS.2.2 _ h (hXS b) with h1 | h1
    · exact notMem_empty (g^[a] z) (h1 ▸ (hX b _).2 ⟨a, hba, by omega, rfl⟩)
    · exact hsmall b hb (h1 ▸ hz)
  -- the bad pairs of the second kind
  have hbad2 : ∀ t, a ≤ t → t < m → Bad N g (insert p (X a), g^[t] z) := by
    intro t hat htm
    have htX : g^[t] z ∈ X a := (hX a _).2 ⟨t, hat, htm.le, rfl⟩
    by_contra hb
    obtain ⟨U, hU, hUS, htU, h1, h2⟩ := of_not_bad hg (hK a le_rfl) (mem_insert_of_mem htX) hb
    have hpU : p ∉ U := by
      intro hpU
      obtain ⟨u, hu, huU⟩ := mem_fam.1 hU p hpU
      have huX : u ∈ X a := (mem_insert.1 (hUS huU)).resolve_left fun h => hl p (h ▸ hu)
      obtain ⟨l, hl1, hl2, rfl⟩ := (hX a u).1 huX
      have hmax' : ∀ c ∈ S, p ∈ N c → ∀ a' ≤ m, g^[a' + 1] c ∈ N p → a' ≤ a := by
        intro c hcS hcp a' ha' h
        refine hmax c hcS hcp a' (by omega) ?_
        rw [Function.iterate_succ_apply, hgS₀ c hcS, hit _ (hg₀S c hcS)] at h
        exact h
      -- no point of the segment before the last one has an arc to `p`
      have hno : ∀ k, a ≤ k → k < m → p ∉ N (g^[k] z) := by
        intro k hk1 hk2 hk3
        have h3 := hmax' _ (hin k) hk3 (a + m - k) (by omega) (by
          rw [← Function.iterate_add_apply, show a + m - k + 1 + k = a + (m + 1) by omega,
            Function.iterate_add_apply, hper]
          exact hap)
        omega
      have hstep : ∀ k, a ≤ k → k < m → g^[k] z ∈ U → g^[k + 1] z ∈ U := by
        intro k hk1 hk2 hk3
        obtain ⟨v, hv, hvU⟩ := mem_fam.1 hU _ hk3
        have hvS : v ∈ S := hXS a ((mem_insert.1 (hUS hvU)).resolve_left fun h =>
          hno k hk1 hk2 (h ▸ hv))
        rw [Function.iterate_succ_apply', ← hS.out (fun v _ => hg v) hgS (hin k) hv hvS]
        exact hvU
      have hup : ∀ k, a ≤ k → g^[k] z ∈ U → ∀ d, k + d ≤ m → g^[k + d] z ∈ U := by
        intro k hk hkU d
        induction d with
        | zero => intro _; exact hkU
        | succ d ih => intro hd; exact hstep (k + d) (by omega) (by omega) (ih (by omega))
      rcases Nat.lt_or_ge t l with htl | htl
      · rcases hc with h0 | ⟨c, hcS, hcp, hcz⟩
        · have hmU := hup l hl1 huU (m - l) (by omega)
          rw [show l + (m - l) = m by omega] at hmU
          obtain ⟨v, hv, hvU⟩ := mem_fam.1 hU _ hmU
          by_cases hvp : v = p
          · have h3 := hmax' _ (hin m) (hvp ▸ hv) l hl2 (by
              rw [← Function.iterate_add_apply, show l + 1 + m = l + (m + 1) by omega,
                Function.iterate_add_apply, hper]
              exact hu)
            omega
          · have hvS : v ∈ S := hXS a ((mem_insert.1 (hUS hvU)).resolve_left hvp)
            have h3 := hS.out (fun v _ => hg v) hgS (hin m) hv hvS
            rw [← Function.iterate_succ_apply' g m z, hper] at h3
            have h4 := hup 0 (by omega) (by rw [h3] at hvU; exact hvU) t (by omega)
            rw [Nat.zero_add] at h4
            exact htU h4
        · have h3 := hmax c hcS hcp l (by omega) (by rw [hcz, ← hit z hz]; exact hu)
          omega
      · have h4 := hup l hl1 huU (t - l) (by omega)
        rw [show l + (t - l) = t by omega] at h4
        exact htU h4
    have hUX : U ⊆ X a := fun x hx =>
      (mem_insert.1 (hUS hx)).resolve_left fun h => hpU (h ▸ hx)
    have hU0 : U = ∅ := by
      rcases hS.2.2 _ hU (hUX.trans (hXS a)) with h | h
      · exact h
      · exact absurd (h ▸ hin t) htU
    have hmX : g^[m] z ∈ X a := (hX a _).2 ⟨m, by omega, le_rfl, rfl⟩
    have hmt : g^[m] z ≠ g^[t] z := fun h => by
      have := hinj m le_rfl t htm.le h
      omega
    have hmU : g^[m] z ∉ U := by rw [hU0]; exact notMem_empty _
    have hgm : g (g^[m] z) = z := by rw [← Function.iterate_succ_apply' g m z, hper]
    rcases Nat.eq_zero_or_pos a with rfl | ha0
    · have := h2 p (mem_insert_self _ _) hpU (fun h => hp (h ▸ hin t)) _
        (mem_insert_of_mem hmX) hmU hmt (by rw [hgp, hgm]; rfl)
      exact hp (this ▸ hin m)
    · have := (h1 _ (mem_insert_of_mem hmX) hmU hmt).1
      rw [hgm] at this
      rcases mem_insert.1 this with h | h
      · exact hp (h ▸ hz)
      · exact hsmall a ha0 h
  -- count them
  let f : ℕ → Finset V × V := fun t =>
    if t < a then (insert p (X (t + 1)), p) else (insert p (X a), g^[t] z)
  have hf : #((range m).image f) = m := by
    rw [card_image_of_injOn, card_range]
    intro t ht t' ht' h
    simp only [coe_range, Set.mem_Iio] at ht ht'
    have hne : ∀ i, g^[i] z ≠ p := fun i h => hp (h ▸ hin i)
    have hlow : ∀ i j, i < j → j < a → insert p (X (i + 1)) ≠ insert p (X (j + 1)) := by
      intro i j hij hja h
      have h1 : g^[i + 1] z ∈ insert p (X (j + 1)) := by
        rw [← h]
        exact mem_insert_of_mem ((hX _ _).2 ⟨i + 1, le_rfl, by omega, rfl⟩)
      obtain ⟨k, hk1, hk2, hk3⟩ := (hX _ _).1 ((mem_insert.1 h1).resolve_left (hne _))
      have := hinj k hk2 (i + 1) (by omega) hk3
      omega
    simp only [f] at h
    split_ifs at h with h1 h2 h2
    · rcases Nat.lt_trichotomy t t' with h3 | h3 | h3
      · exact absurd (congrArg Prod.fst h) (hlow t t' h3 h2)
      · exact h3
      · exact absurd (congrArg Prod.fst h).symm (hlow t' t h3 h1)
    · exact absurd (congrArg Prod.snd h).symm (hne _)
    · exact absurd (congrArg Prod.snd h) (hne _)
    · exact hinj t ht.le t' ht'.le (congrArg Prod.snd h)
  have hsub : (range m).image f ⊆ badPairs N g (insert p S) := by
    intro q hq
    obtain ⟨t, ht, rfl⟩ := mem_image.1 hq
    rw [mem_range] at ht
    rw [mem_badPairs]
    simp only [f]
    split_ifs with h1
    · exact ⟨hKS _, hbad1 _ (by omega) (by omega)⟩
    · exact ⟨hKS _, hbad2 t (by omega) ht⟩
  rw [exc_eq hg hgS', hcard]
  have := card_le_card hsub
  rw [hf] at this
  push_cast
  linarith [(Int.ofNat_le.2 this : (m : ℤ) ≤ #(badPairs N g (insert p S)))]


/-- **Two disjoint pieces.**  Let `S` and `Y ⊆ Q` be members, `S ∩ Q = ∅`, no arcs from `Q` to `S`,
and let `Y` be smallest among the members of `Q` meeting `N s`.  Each `X ∈ 𝒳` with
`s ∈ X ⊆ S`, no arc from `s` into `X`, `X ∪ Y` a member, gives `|Y|` new bad pairs. -/
theorem exc_union (hg : ∀ v, g v ∈ N v) {S Q Y : Finset V} {s : V}
    (hgS : ∀ v ∈ S, g v ∈ S) (hgQ : ∀ v ∈ Q, g v ∈ Q) (hSQ : Disjoint S Q)
    (hno : ∀ v ∈ Q, ∀ u ∈ N v, u ∉ S) (hs : s ∈ S) (hYQ : Y ⊆ Q)
    (hmin : ∀ U ∈ selfSupporting N, U ⊆ Y → (∃ u ∈ N s, u ∈ U) → U = Y)
    (𝒳 : Finset (Finset V)) (h𝒳 : ∀ X ∈ 𝒳, X ⊆ S ∧ s ∈ X ∧ (∀ u ∈ N s, u ∉ X) ∧ X ∪ Y ∈ selfSupporting N) :
    exc N S + exc N Q + #𝒳 * #Y ≤ exc N (S ∪ Q) := by
  classical
  have hgU : ∀ v ∈ S ∪ Q, g v ∈ S ∪ Q := by
    intro v hv
    rcases mem_union.1 hv with h | h
    · exact mem_union_left _ (hgS v h)
    · exact mem_union_right _ (hgQ v h)
  rw [exc_eq hg hgS, exc_eq hg hgQ, exc_eq hg hgU]
  let F : Finset (Finset V × V) := (𝒳 ×ˢ Y).image fun q => (q.1 ∪ Y, q.2)
  have hYS : ∀ v ∈ Y, v ∉ S := fun v hv h => disjoint_left.1 hSQ h (hYQ hv)
  have hFcard : #F = #𝒳 * #Y := by
    rw [card_image_of_injOn, card_product]
    rintro ⟨X, y⟩ hq ⟨X', y'⟩ hq' h
    simp only [coe_product, Set.mem_prod, mem_coe] at hq hq'
    simp only [Prod.mk.injEq] at h
    have key : ∀ X₁ ∈ 𝒳, (X₁ ∪ Y) ∩ S = X₁ := by
      intro X₁ h1
      ext v
      simp only [mem_inter, mem_union]
      constructor
      · rintro ⟨h2 | h2, h3⟩
        · exact h2
        · exact absurd h3 (hYS v h2)
      · exact fun h2 => ⟨Or.inl h2, (h𝒳 X₁ h1).1 h2⟩
    refine Prod.ext ?_ h.2
    change X = X'
    rw [← key X hq.1, h.1, key X' hq'.1]
  have hF : F ⊆ badPairs N g (S ∪ Q) := by
    intro q hq
    obtain ⟨⟨X, y⟩, hXy, rfl⟩ := mem_image.1 hq
    obtain ⟨hX, hy⟩ := mem_product.1 hXy
    obtain ⟨hXS, hsX, hgs, hXA⟩ := h𝒳 X hX
    refine mem_badPairs.2 ⟨union_subset_union hXS hYQ, ?_⟩
    refine bad_of_leave hg hXA (mem_union_right _ hy) (mem_union_left _ hsX)
      (fun h => hYS y hy (by rw [← show s = y from h]; exact hs)) ?_ ?_
    · intro h
      rcases mem_union.1 h with h | h
      · exact hgs _ (hg s) h
      · exact hYS _ h (hgS s hs)
    · intro U hU hUX hyU hsU
      obtain ⟨u, hu, huU⟩ := mem_fam.1 hU s hsU
      have huY : u ∈ Y := (mem_union.1 (hUX huU)).resolve_left (hgs u hu)
      have h1 : U ∩ Y ∈ selfSupporting N := by
        refine mem_fam.2 fun v hv => ?_
        obtain ⟨hvU, hvY⟩ := mem_inter.1 hv
        obtain ⟨w, hw, hwU⟩ := mem_fam.1 hU v hvU
        have hwY : w ∈ Y := (mem_union.1 (hUX hwU)).resolve_left fun h =>
          hno v (hYQ hvY) w hw (hXS h)
        exact ⟨w, hw, mem_inter.2 ⟨hwU, hwY⟩⟩
      have h2 := hmin _ h1 inter_subset_right ⟨u, hu, mem_inter.2 ⟨huU, huY⟩⟩
      exact hyU (mem_inter.1 (h2.symm ▸ hy : y ∈ U ∩ Y)).1
  have hdisj1 : Disjoint (badPairs N g S) (badPairs N g Q) := by
    rw [disjoint_left]
    intro q h1 h2
    rw [mem_badPairs] at h1 h2
    exact disjoint_left.1 hSQ (h1.1 h1.2.2.1) (h2.1 h1.2.2.1)
  have hdisj2 : Disjoint (badPairs N g S ∪ badPairs N g Q) F := by
    rw [disjoint_left]
    intro q h1 h2
    obtain ⟨⟨X, y⟩, hXy, rfl⟩ := mem_image.1 h2
    obtain ⟨hX, hy⟩ := mem_product.1 hXy
    obtain ⟨-, hsX, -, -⟩ := h𝒳 X hX
    rcases mem_union.1 h1 with h | h
    · exact hYS y hy ((mem_badPairs.1 h).1 (mem_union_right _ hy))
    · exact disjoint_left.1 hSQ hs ((mem_badPairs.1 h).1 (mem_union_left _ hsX))
  have hsub : badPairs N g S ∪ badPairs N g Q ∪ F ⊆ badPairs N g (S ∪ Q) :=
    union_subset (union_subset (badPairs_mono subset_union_left)
      (badPairs_mono subset_union_right)) hF
  have h := card_le_card hsub
  rw [card_union_of_disjoint hdisj2, card_union_of_disjoint hdisj1, hFcard] at h
  exact_mod_cast h


/-- `W` spans a weakly connected subdigraph: every proper nonempty part of `W` is joined to the rest of
`W` by an arc in one direction or the other. -/
def Conn (N : V → Finset V) (W : Finset V) : Prop :=
  ∀ X ⊆ W, X.Nonempty → X ≠ W → ∃ x ∈ X, ∃ y ∈ W \ X, y ∈ N x ∨ x ∈ N y

omit [Fintype V] in
theorem conn_singleton (x : V) : Conn N {x} := by
  intro X hX hne hX'
  rcases subset_singleton_iff.1 hX with h | h
  · exact absurd h hne.ne_empty
  · exact absurd h hX'

omit [Fintype V] in
theorem Conn.union {S Q : Finset V} (hS : Conn N S) (hQ : Conn N Q) {s q : V} (hs : s ∈ S)
    (hq : q ∈ Q) (hsq : q ∈ N s ∨ s ∈ N q) : Conn N (S ∪ Q) := by
  intro X hX hne hX'
  by_cases h1 : (X ∩ S).Nonempty ∧ X ∩ S ≠ S
  · obtain ⟨x, hx, y, hy, h⟩ := hS _ inter_subset_right h1.1 h1.2
    simp only [mem_inter, mem_sdiff, not_and] at hx hy
    exact ⟨x, hx.1, y, mem_sdiff.2 ⟨mem_union_left _ hy.1, fun h2 => hy.2 h2 hy.1⟩, h⟩
  by_cases h2 : (X ∩ Q).Nonempty ∧ X ∩ Q ≠ Q
  · obtain ⟨x, hx, y, hy, h⟩ := hQ _ inter_subset_right h2.1 h2.2
    simp only [mem_inter, mem_sdiff, not_and] at hx hy
    exact ⟨x, hx.1, y, mem_sdiff.2 ⟨mem_union_right _ hy.1, fun h2 => hy.2 h2 hy.1⟩, h⟩
  have h3 : X ∩ S = ∅ ∨ S ⊆ X := by
    by_cases h : (X ∩ S).Nonempty
    · exact Or.inr (inter_eq_right.1 (by_contra fun h' => h1 ⟨h, h'⟩))
    · exact Or.inl (not_nonempty_iff_eq_empty.1 h)
  have h4 : X ∩ Q = ∅ ∨ Q ⊆ X := by
    by_cases h : (X ∩ Q).Nonempty
    · exact Or.inr (inter_eq_right.1 (by_contra fun h' => h2 ⟨h, h'⟩))
    · exact Or.inl (not_nonempty_iff_eq_empty.1 h)
  rcases h3 with h3 | h3 <;> rcases h4 with h4 | h4
  · obtain ⟨x, hx⟩ := hne
    rcases mem_union.1 (hX hx) with h | h
    · exact absurd (h3 ▸ mem_inter.2 ⟨hx, h⟩) (notMem_empty x)
    · exact absurd (h4 ▸ mem_inter.2 ⟨hx, h⟩) (notMem_empty x)
  · exact ⟨q, h4 hq, s, mem_sdiff.2 ⟨mem_union_left _ hs, fun h =>
      notMem_empty s (h3 ▸ mem_inter.2 ⟨h, hs⟩)⟩, hsq.symm⟩
  · exact ⟨s, h3 hs, q, mem_sdiff.2 ⟨mem_union_right _ hq, fun h =>
      notMem_empty q (h4 ▸ mem_inter.2 ⟨h, hq⟩)⟩, hsq⟩
  · exact absurd (Subset.antisymm hX (union_subset h3 h4)) hX'

omit [Fintype V] in
theorem conn_walk (hg : ∀ v, g v ∈ N v) (x : V) (n : ℕ) : Conn N (walk g x n) := by
  induction n with
  | zero => rw [walk_zero]; exact conn_singleton x
  | succ n ih =>
    rw [walk_succ, insert_eq, union_comm]
    refine ih.union (conn_singleton _) (mem_walk.2 ⟨n, le_rfl, rfl⟩) (mem_singleton_self _) ?_
    left
    rw [Function.iterate_succ_apply']
    exact hg _

theorem two_le_card (hl : ∀ v, v ∉ N v) {S : Finset V} (hS : S ∈ selfSupporting N)
    (hne : S.Nonempty) : 2 ≤ #S := by
  obtain ⟨v, hv⟩ := hne
  obtain ⟨u, hu, huS⟩ := mem_fam.1 hS v hv
  exact one_lt_card.2 ⟨v, hv, u, huS, fun h => hl v (by rw [← h] at hu; exact hu)⟩

/-- **The gap, inside a member `W`.** -/
theorem gap_aux (hN : ∀ v, (N v).Nonempty) (hl : ∀ v, v ∉ N v) (n : ℕ) :
    ∀ W : Finset V, #W = n → W ∈ selfSupporting N → W.Nonempty → Conn N W → ¬ IsMin N W →
      (#W : ℤ) - 2 ≤ exc N W := by
  classical
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro W hWn hW hWne hWc hWm
  -- a proper connected member
  have hex : ((selfSupporting N).filter fun S => S.Nonempty ∧ S ⊂ W ∧ Conn N S).Nonempty := by
    simp only [IsMin, not_and, not_forall, not_or] at hWm
    obtain ⟨U, hU, hUW, hU0, hU1⟩ := hWm hW hWne
    obtain ⟨g, hg, hgW, hgU⟩ := choice_of hN hW hU hUW
    obtain ⟨x, hx⟩ := ne_empty_iff_nonempty.1 hU0
    obtain ⟨m, hm, -⟩ := orbit_exists hg x
    exact ⟨walk g x m, mem_filter.2 ⟨hm, ⟨x, self_mem_walk x m⟩,
      lt_of_le_of_lt (walk_subset hgU hx m) (Finset.ssubset_iff_subset_ne.2 ⟨hUW, hU1⟩),
      conn_walk hg x m⟩⟩
  obtain ⟨S, hS, hmax⟩ := exists_max_image _ card hex
  obtain ⟨hSA, hSne, hSW, hSc⟩ := mem_filter.1 hS
  have hbig : ∀ T ∈ selfSupporting N, S ⊂ T → T ⊆ W → Conn N T → T = W := by
    intro T hT hST hTW hTc
    by_contra hne
    have h1 := hmax T (mem_filter.2 ⟨hT, hSne.mono hST.subset,
      Finset.ssubset_iff_subset_ne.2 ⟨hTW, hne⟩, hTc⟩)
    have h2 := card_lt_card hST
    omega
  have hSlt : #S < n := hWn ▸ card_lt_card hSW
  by_cases hcase : ∃ p ∈ W \ S, ∃ u ∈ N p, u ∈ S
  · obtain ⟨p, hp, u, hu, huS⟩ := hcase
    obtain ⟨hpW, hpS⟩ := mem_sdiff.1 hp
    have hT : insert p S ∈ selfSupporting N := by
      refine mem_fam.2 fun v hv => ?_
      rcases mem_insert.1 hv with rfl | h
      · exact ⟨u, hu, mem_insert_of_mem huS⟩
      · obtain ⟨w, hw, hwS⟩ := mem_fam.1 hSA v h
        exact ⟨w, hw, mem_insert_of_mem hwS⟩
    have hTc : Conn N (insert p S) := by
      rw [insert_eq]
      exact (conn_singleton p).union hSc (mem_singleton_self p) huS (Or.inl hu)
    have hTW := hbig _ hT (ssubset_insert hpS) (insert_subset hpW hSW.subset) hTc
    have hcard : #W = #S + 1 := by rw [← hTW, card_insert_of_notMem hpS]
    rw [hcard]
    push_cast
    by_cases hSm : IsMin N S
    · have := exc_insert_min hN hl hSm hpS ⟨u, hu, huS⟩
      rw [hTW] at this
      linarith
    · have h1 := ih _ hSlt S rfl hSA hSne hSc hSm
      have h2 := exc_insert hN hl hSA hpS ⟨u, hu, huS⟩
      rw [hTW] at h2
      linarith
  · push Not at hcase
    obtain ⟨s, hs, q, hq, hsq⟩ := hWc S hSW.subset hSne hSW.ne
    have hqs : q ∈ N s := hsq.resolve_right fun h => hcase q hq s h hs
    set Q := W \ S with hQ
    have hQA : Q ∈ selfSupporting N := by
      refine mem_fam.2 fun v hv => ?_
      obtain ⟨u, hu, huW⟩ := mem_fam.1 hW v (mem_sdiff.1 hv).1
      exact ⟨u, hu, mem_sdiff.2 ⟨huW, hcase v hv u hu⟩⟩
    have hSQ : Disjoint S Q := disjoint_sdiff
    have hSQW : S ∪ Q = W := union_sdiff_of_subset hSW.subset
    have hQW : Q ⊆ W := sdiff_subset
    -- a choice of out-neighbours respecting both pieces
    obtain ⟨g, hg, hgS, hgQ⟩ : ∃ g : V → V, (∀ v, g v ∈ N v) ∧ (∀ v ∈ S, g v ∈ S) ∧
        ∀ v ∈ Q, g v ∈ Q := by
      obtain ⟨g₁, h1, h2, h3⟩ := choice_of hN hW hSA hSW.subset
      refine ⟨g₁, h1, h3, fun v hv => mem_sdiff.2 ⟨h2 v (hQW hv), hcase v hv _ (h1 v)⟩⟩
    have hQc : Conn N Q := by
      obtain ⟨m, hm, -⟩ := orbit_exists hg q
      have h1 := walk_subset hgQ hq m
      have h2 := hbig (S ∪ walk g q m) (fam_union _ hSA _ hm) (by
          refine Finset.ssubset_iff_subset_ne.2 ⟨subset_union_left, fun h => ?_⟩
          exact disjoint_left.1 hSQ (h ▸ mem_union_right _ (self_mem_walk q m)) hq)
        (union_subset hSW.subset (h1.trans hQW))
        (hSc.union (conn_walk hg q m) hs (self_mem_walk q m) (Or.inl hqs))
      have h3 : walk g q m = Q := by
        refine Subset.antisymm h1 fun v hv => ?_
        have : v ∈ S ∪ walk g q m := by rw [h2]; exact hQW hv
        exact (mem_union.1 this).resolve_left fun h => disjoint_left.1 hSQ h hv
      rw [← h3]
      exact conn_walk hg q m
    have hQne : Q.Nonempty := ⟨q, hq⟩
    have hcard : #W = #S + #Q := by rw [← hSQW, card_union_of_disjoint hSQ]
    have hQlt : #Q < n := by have := hSne.card_pos; omega
    obtain ⟨Y, hY, hYQ, ⟨w, hws, hwY⟩, hmin⟩ := exists_least hQA ⟨q, hqs, hq⟩
    have hY2 := two_le_card hl hY ⟨w, hwY⟩
    have hS2 := two_le_card hl hSA hSne
    have hQe : (#Q : ℤ) ≤ exc N Q + 2 ∨ (0 ≤ exc N Q ∧ #Y = #Q) := by
      by_cases hQm : IsMin N Q
      · have h1 : Y = Q := (hQm.2.2 Y hY hYQ).resolve_left fun h => notMem_empty w (h ▸ hwY)
        obtain ⟨_, _, _, h2⟩ := exc_nonneg hN hQA
        rw [h1]
        exact Or.inr ⟨h2, rfl⟩
      · have h1 := ih _ hQlt Q rfl hQA hQne hQc hQm
        exact Or.inl (by linarith)
    have hYz : (2 : ℤ) ≤ #Y := by exact_mod_cast hY2
    have hSz : (2 : ℤ) ≤ #S := by exact_mod_cast hS2
    rw [hcard]
    push_cast
    by_cases hSm : IsMin N S
    · -- the final segments of the cycle `S`, ending at `s`
      obtain ⟨m, hm, hwalk, hinj, hper⟩ := hSm.orbit hg hgS (hgS s hs)
      have hms : g^[m] (g s) = s := by
        have h1 : g^[m] (g s) ∈ S := hwalk ▸ mem_walk.2 ⟨m, le_rfl, rfl⟩
        refine (hSm.injOn (fun v _ => hg v) hgS).2 h1 hs ?_
        rw [← Function.iterate_succ_apply' g m (g s), hper]
      let X : ℕ → Finset V := fun b => (Icc b m).image fun i => g^[i] (g s)
      have hX : ∀ b x, x ∈ X b ↔ ∃ i, b ≤ i ∧ i ≤ m ∧ g^[i] (g s) = x := by
        intro b x
        simp only [X, mem_image, mem_Icc, and_assoc]
      have hXS : ∀ b, X b ⊆ S := by
        intro b x hx
        obtain ⟨i, -, hi, rfl⟩ := (hX b x).1 hx
        exact hwalk ▸ mem_walk.2 ⟨i, hi, rfl⟩
      have hXcard : #((Icc 1 m).image X) = m := by
        rw [card_image_of_injOn, Nat.card_Icc]
        · omega
        have hlow : ∀ i j, i < j → j ≤ m → X i ≠ X j := by
          intro i j hij hj h
          obtain ⟨k, h1, h2, h3⟩ := (hX j _).1 (h ▸ (hX i _).2 ⟨i, le_rfl, by omega, rfl⟩)
          have := hinj k h2 i (by omega) h3
          omega
        intro i hi j hj h
        simp only [coe_Icc, Set.mem_Icc] at hi hj
        rcases Nat.lt_trichotomy i j with h3 | h3 | h3
        · exact absurd h (hlow i j h3 hj.2)
        · exact h3
        · exact absurd h.symm (hlow j i h3 hi.2)
      have h1 := exc_union hg hgS hgQ hSQ (fun v hv u hu => hcase v hv u hu) hs hYQ hmin
        ((Icc 1 m).image X) (by
          intro X' hX'
          obtain ⟨b, hb, rfl⟩ := mem_image.1 hX'
          rw [mem_Icc] at hb
          refine ⟨hXS b, (hX b s).2 ⟨m, hb.2, le_rfl, hms⟩, fun u hu huX => ?_, ?_⟩
          · have h2 := hSm.out (fun v _ => hg v) hgS hs hu (hXS b huX)
            obtain ⟨i, h3, h4, h5⟩ := (hX b u).1 huX
            have := hinj i h4 0 (Nat.zero_le _) (by rw [h5, h2]; rfl)
            omega
          · refine mem_fam.2 fun v hv => ?_
            rcases mem_union.1 hv with h | h
            · obtain ⟨i, h3, h4, rfl⟩ := (hX b v).1 h
              rcases h4.lt_or_eq with h4 | rfl
              · exact ⟨g^[i + 1] (g s), by rw [Function.iterate_succ_apply']; exact hg _,
                  mem_union_left _ ((hX b _).2 ⟨i + 1, by omega, h4, rfl⟩)⟩
              · exact ⟨w, by rw [hms]; exact hws, mem_union_right _ hwY⟩
            · obtain ⟨u, hu, huY⟩ := mem_fam.1 hY v h
              exact ⟨u, hu, mem_union_right _ huY⟩)
      rw [hSQW, hXcard] at h1
      obtain ⟨_, _, _, h0⟩ := exc_nonneg hN hSA
      have hmz : (#S : ℤ) = m + 1 := by exact_mod_cast hm
      rcases hQe with h2 | ⟨h2, h3⟩
      · nlinarith
      · rw [h3] at h1 hYz
        nlinarith
    · have h0 := ih _ hSlt S rfl hSA hSne hSc hSm
      have h1 := exc_union hg hgS hgQ hSQ (fun v hv u hu => hcase v hv u hu) hs hYQ hmin {{s}} (by
        intro X' hX'
        rw [mem_singleton.1 hX']
        refine ⟨singleton_subset_iff.2 hs, mem_singleton_self s, fun u hu h => ?_, ?_⟩
        · exact hl s (by rwa [mem_singleton.1 h] at hu)
        · refine mem_fam.2 fun v hv => ?_
          rcases mem_union.1 hv with h | h
          · rw [mem_singleton.1 h]
            exact ⟨w, hws, mem_union_right _ hwY⟩
          · obtain ⟨u, hu, huY⟩ := mem_fam.1 hY v h
            exact ⟨u, hu, mem_union_right _ huY⟩)
      rw [hSQW, card_singleton] at h1
      push_cast at h1
      rcases hQe with h2 | ⟨h2, h3⟩
      · linarith
      · rw [h3] at h1
        linarith


theorem exc_univ : exc N univ =
    2 * (∑ S ∈ selfSupporting N, (#S : ℤ)) - Fintype.card V * #(selfSupporting N) := by
  simp [exc, card_univ]

theorem univ_fam (hN : ∀ v, (N v).Nonempty) : univ ∈ selfSupporting N :=
  mem_fam.2 fun v _ => (hN v).imp fun _ hu => ⟨hu, mem_univ _⟩

/-- If every choice of out-neighbours is onto, the digraph is a permutation. -/
theorem perm_of_surjective (hN : ∀ v, (N v).Nonempty)
    (h : ∀ g : V → V, (∀ v, g v ∈ N v) → Function.Surjective g) :
    ∃ σ : Equiv.Perm V, ∀ v, N v = {σ v} := by
  choose g hg using hN
  have hs := h g hg
  have hinj : Function.Injective g := Finite.injective_iff_surjective.2 hs
  refine ⟨Equiv.ofBijective g ⟨hinj, hs⟩, fun v => ?_⟩
  change N v = {g v}
  refine Subset.antisymm (fun u hu => ?_) (singleton_subset_iff.2 (hg v))
  rw [mem_singleton]
  by_contra hne
  obtain ⟨w, hw⟩ := h (Function.update g v u) (by
    intro w
    by_cases hwv : w = v
    · subst hwv; simpa using hu
    · rw [Function.update_of_ne hwv]; exact hg w) (g v)
  by_cases hwv : w = v
  · subst hwv
    rw [Function.update_self] at hw
    exact hne hw
  · rw [Function.update_of_ne hwv] at hw
    exact hwv (hinj hw)

theorem conn_univ (h : (SimpleGraph.fromRel fun v u => u ∈ N v).Connected) : Conn N univ := by
  intro X _ hne hX
  obtain ⟨x, hx⟩ := hne
  obtain ⟨y, hy⟩ : ∃ y, y ∉ X := by
    by_contra hcon
    push Not at hcon
    exact hX (eq_univ_iff_forall.2 hcon)
  obtain ⟨p⟩ := h.preconnected x y
  obtain ⟨d, -, h1, h2⟩ := p.exists_boundary_dart (X : Set V) hx hy
  have h3 := d.adj
  rw [SimpleGraph.fromRel_adj] at h3
  exact ⟨d.fst, h1, d.snd, mem_sdiff.2 ⟨mem_univ _, h2⟩, h3.2⟩

/-- **Average at least one half** (known: Lozin--Zamaraev 2024, Mislan 2026). -/
theorem digraph_average_ge_half (hN : ∀ v, (N v).Nonempty) :
    #(selfSupporting N) * Fintype.card V ≤ 2 * ∑ S ∈ selfSupporting N, #S := by
  obtain ⟨_, _, _, h⟩ := exc_nonneg hN (univ_fam hN)
  rw [exc_univ] at h
  zify
  linarith

/-- **Gap theorem.**  Let `N v` be the set of out-neighbours of `v` in a finite loopless digraph
which is weakly connected and in which every vertex has an out-neighbour.  If the digraph is not a
permutation (for a connected digraph: not a directed cycle), then over the vertex sets `S` in which
every vertex has an out-neighbour inside `S`,
`2 ∑ |S| ≥ (number of sets) * |V| + (|V| - 2)`. -/
theorem digraph_gap (hN : ∀ v, (N v).Nonempty) (hl : ∀ v, v ∉ N v)
    (hc : (SimpleGraph.fromRel fun v u => u ∈ N v).Connected)
    (hσ : ¬ ∃ σ : Equiv.Perm V, ∀ v, N v = {σ v}) :
    #(selfSupporting N) * Fintype.card V + Fintype.card V ≤
      2 * ∑ S ∈ selfSupporting N, #S + 2 := by
  have hm : ¬ IsMin N univ := fun hm => hσ <| perm_of_surjective hN fun g hg => by
    have h := (hm.injOn (fun v _ => hg v) fun _ _ => mem_univ _).1
    intro v
    obtain ⟨w, -, hw⟩ := mem_image.1 (h ▸ mem_univ v)
    exact ⟨w, hw⟩
  have hne : (univ : Finset V).Nonempty := by
    obtain ⟨v⟩ := hc.nonempty
    exact ⟨v, mem_univ v⟩
  have h := gap_aux hN hl _ univ rfl (univ_fam hN) hne (conn_univ hc) hm
  rw [exc_univ, card_univ] at h
  zify
  linarith

/-- For a permutation the complement of a member is a member, so the average is exactly half. -/
theorem equality_of_perm (σ : Equiv.Perm V) (hσ : ∀ v, N v = {σ v}) :
    2 * ∑ S ∈ selfSupporting N, #S = #(selfSupporting N) * Fintype.card V := by
  have hmem : ∀ S, S ∈ selfSupporting N ↔ ∀ v ∈ S, σ v ∈ S := by
    intro S
    simp [mem_fam, hσ]
  have hcompl : ∀ S ∈ selfSupporting N, Sᶜ ∈ selfSupporting N := by
    intro S hS
    rw [hmem] at *
    have h1 : S.image σ = S := eq_of_subset_of_card_le (image_subset_iff.2 hS)
      (card_image_of_injective _ σ.injective).ge
    intro v hv
    rw [mem_compl] at *
    intro h
    rw [← h1] at h
    obtain ⟨w, hw, hwv⟩ := mem_image.1 h
    exact hv (σ.injective hwv ▸ hw)
  have h1 : ∑ S ∈ selfSupporting N, #S = ∑ S ∈ selfSupporting N, #Sᶜ :=
    sum_nbij' compl compl hcompl hcompl (fun S _ => compl_compl S) (fun S _ => compl_compl S)
      fun S _ => by rw [compl_compl]
  calc 2 * ∑ S ∈ selfSupporting N, #S
      = ∑ S ∈ selfSupporting N, (#S + #Sᶜ) := by rw [sum_add_distrib, ← h1, two_mul]
    _ = ∑ _S ∈ selfSupporting N, Fintype.card V := sum_congr rfl fun S _ => card_add_card_compl S
    _ = _ := by rw [sum_const, smul_eq_mul]

/-- **Equality case, digraphs.**  In a finite loopless digraph in which every vertex has an
out-neighbour, the average size of the sets in `selfSupporting N` is exactly `|V| / 2` if and only if
the digraph is a permutation, that is, a disjoint union of directed cycles. -/
theorem digraph_equality_iff (hN : ∀ v, (N v).Nonempty) (hl : ∀ v, v ∉ N v) :
    2 * ∑ S ∈ selfSupporting N, #S = #(selfSupporting N) * Fintype.card V ↔
      ∃ σ : Equiv.Perm V, ∀ v, N v = {σ v} := by
  refine ⟨fun heq => ?_, fun ⟨σ, hσ⟩ => equality_of_perm σ hσ⟩
  have h0 : exc N univ = 0 := by
    rw [exc_univ]
    have : (2 * ∑ S ∈ selfSupporting N, (#S : ℤ)) = #(selfSupporting N) * Fintype.card V := by
      exact_mod_cast heq
    linarith
  have key : ∀ W ∈ selfSupporting N, ∀ p, (∃ u ∈ N p, u ∈ W) → p ∈ W := by
    intro W hW p hpW
    by_contra hp
    have h1 := exc_insert hN hl hW hp hpW
    obtain ⟨_, _, _, h2⟩ := exc_nonneg hN hW
    have hT : insert p W ∈ selfSupporting N := by
      refine mem_fam.2 fun v hv => ?_
      rcases mem_insert.1 hv with rfl | h
      · obtain ⟨u, hu, huW⟩ := hpW
        exact ⟨u, hu, mem_insert_of_mem huW⟩
      · obtain ⟨u, hu, huW⟩ := mem_fam.1 hW v h
        exact ⟨u, hu, mem_insert_of_mem huW⟩
    obtain ⟨g, hg, -, hgT⟩ := choice_of hN (univ_fam hN) hT (subset_univ _)
    have h3 := card_le_card (badPairs_mono (N := N) (g := g) (subset_univ (insert p W)))
    have h4 := exc_eq hg hgT
    have h5 := exc_eq hg (W := univ) fun _ _ => mem_univ _
    omega
  refine perm_of_surjective hN fun g hg v => ?_
  obtain ⟨m, hm, -⟩ := orbit_exists hg (g v)
  obtain ⟨i, -, hi⟩ := mem_walk.1 (key _ hm v ⟨g v, hg v, self_mem_walk _ _⟩)
  rw [← Function.iterate_succ_apply, Function.iterate_succ_apply'] at hi
  exact ⟨_, hi⟩

/-- The vertex sets `S` (the empty set included) that induce a subgraph without isolated vertices. -/
def isolateFree (G : SimpleGraph V) [DecidableRel G.Adj] : Finset (Finset V) :=
  univ.filter fun S => ∀ v ∈ S, ∃ u ∈ S, G.Adj v u

theorem isolateFree_eq (G : SimpleGraph V) [DecidableRel G.Adj] :
    isolateFree G = selfSupporting fun v => univ.filter fun u => G.Adj v u := by
  ext S
  simp only [isolateFree, mem_fam, mem_filter, mem_univ, true_and]
  exact forall₂_congr fun v _ => exists_congr fun u => and_comm

omit [DecidableEq V] in
theorem perm_iff_matching (G : SimpleGraph V) [DecidableRel G.Adj] :
    (∃ σ : Equiv.Perm V, ∀ v, (univ.filter fun u => G.Adj v u) = {σ v}) ↔
      ∀ v, ∃! u, G.Adj v u := by
  constructor
  · rintro ⟨σ, hσ⟩ v
    have h : ∀ u, G.Adj v u ↔ u = σ v := by
      intro u
      have := Finset.ext_iff.1 (hσ v) u
      simpa using this
    exact ⟨σ v, (h _).2 rfl, fun u hu => (h u).1 hu⟩
  · intro h
    choose f hf hf' using h
    have hinv : Function.Involutive f := fun v => (hf' (f v) v (hf v).symm).symm
    refine ⟨hinv.toPerm f, fun v => ?_⟩
    ext u
    simp only [mem_filter, mem_univ, true_and, mem_singleton, Function.Involutive.coe_toPerm]
    exact ⟨hf' v u, fun hu => hu ▸ hf v⟩

/-- **Equality case, graphs.**  In a finite graph without isolated vertices, the vertex sets inducing
no isolated vertex have average size exactly `|V| / 2` if and only if every vertex has exactly one
neighbour, that is, the graph is a perfect matching. -/
theorem graph_equality_iff (G : SimpleGraph V) [DecidableRel G.Adj] (hG : ∀ v, ∃ u, G.Adj v u) :
    2 * ∑ S ∈ isolateFree G, #S = #(isolateFree G) * Fintype.card V ↔ ∀ v, ∃! u, G.Adj v u := by
  rw [isolateFree_eq, ← perm_iff_matching]
  exact digraph_equality_iff (fun v => (hG v).imp fun u hu => by simpa using hu) (by simp)

/-- **Gap, graphs.**  For a connected graph on at least three vertices,
`2 ∑ |S| ≥ (number of sets) * |V| + (|V| - 2)`.  Not claimed to be sharp for graphs. -/
theorem graph_gap (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.Connected)
    (h3 : 3 ≤ Fintype.card V) :
    #(isolateFree G) * Fintype.card V + Fintype.card V ≤ 2 * ∑ S ∈ isolateFree G, #S + 2 := by
  have hrel : (SimpleGraph.fromRel fun v u => u ∈ univ.filter fun u => G.Adj v u) = G := by
    ext v u
    simp only [SimpleGraph.fromRel_adj, mem_filter, mem_univ, true_and]
    exact ⟨fun h => h.2.elim id fun h => h.symm, fun h => ⟨h.ne, Or.inl h⟩⟩
  have hcross : ∀ X : Finset V, X.Nonempty → X ≠ univ → ∃ x ∈ X, ∃ y, y ∉ X ∧ G.Adj x y := by
    intro X hX hX'
    have hc := conn_univ (N := fun v => univ.filter fun u => G.Adj v u) (by rw [hrel]; exact hG)
    obtain ⟨x, hx, y, hy, h⟩ := hc X (subset_univ _) hX hX'
    simp only [mem_filter, mem_univ, true_and] at h
    exact ⟨x, hx, y, (mem_sdiff.1 hy).2, h.elim id fun h => h.symm⟩
  rw [isolateFree_eq]
  refine digraph_gap (fun v => ?_) (by simp) (by rw [hrel]; exact hG) ?_
  · obtain ⟨x, hx, y, -, h⟩ := hcross {v} ⟨v, mem_singleton_self v⟩ fun h => by
      have := congrArg card h
      rw [card_singleton, card_univ] at this
      omega
    rw [mem_singleton.1 hx] at h
    exact ⟨y, by simpa using h⟩
  · rw [perm_iff_matching]
    intro h
    obtain ⟨v⟩ := hG.nonempty
    obtain ⟨u, hu, hu'⟩ := h v
    obtain ⟨x, hx, y, hy, hxy⟩ := hcross {v, u} ⟨v, by simp⟩ fun h => by
      have h1 := congrArg card h
      have h2 := card_le_two (a := v) (b := u)
      rw [h1, card_univ] at h2
      omega
    simp only [mem_insert, mem_singleton, not_or] at hx hy
    rcases hx with rfl | rfl
    · exact hy.2 (hu' y hxy)
    · exact hy.1 ((h x).unique hxy hu.symm)

end Families

section Sharp

/-- The digraph `k+1 → k → ⋯ → 1 ⇄ 0` on `k + 2` vertices. -/
def tail (k : ℕ) (v : Fin (k + 2)) : Finset (Fin (k + 2)) :=
  univ.filter fun u => u.val + 1 = v.val ∨ (v.val = 0 ∧ u.val = 1)

theorem tail_members (k : ℕ) : selfSupporting (tail k) =
    insert ∅ ((range (k + 1)).image fun j => univ.filter fun v : Fin (k + 2) => v.val < j + 2) := by
  ext S
  simp only [mem_fam, tail, mem_filter, mem_univ, true_and, mem_insert, mem_image, mem_range]
  constructor
  · intro h
    rcases S.eq_empty_or_nonempty with h0 | hne
    · exact Or.inl h0
    right
    have hdown : ∀ d (v : Fin (k + 2)), v ∈ S → ∀ u : Fin (k + 2), u.val + d = v.val → u ∈ S := by
      intro d
      induction d with
      | zero =>
        intro v hv u hu
        rwa [show u = v from Fin.ext (by omega)]
      | succ d ih =>
        intro v hv u hu
        obtain ⟨w, hw, hwS⟩ := h v hv
        exact ih w hwS u (by omega)
    obtain ⟨M, hM, hmax⟩ := S.exists_max_image Fin.val hne
    have h0 : (⟨0, by omega⟩ : Fin (k + 2)) ∈ S := hdown M.val M hM _ (by simp)
    obtain ⟨w, hw, hwS⟩ := h _ h0
    have h1 : 1 ≤ M.val := by
      have := hmax w hwS
      simp only at hw
      omega
    have h2 := M.isLt
    refine ⟨M.val - 1, by omega, ?_⟩
    ext v
    simp only [mem_filter, mem_univ, true_and]
    constructor
    · intro hv
      exact hdown (M.val - v.val) M hM v (by omega)
    · intro hv
      have := hmax v hv
      omega
  · rintro (rfl | ⟨j, hj, rfl⟩) v hv
    · exact absurd hv (notMem_empty v)
    · simp only [mem_filter, mem_univ, true_and] at hv ⊢
      by_cases h0 : v.val = 0
      · exact ⟨⟨1, by omega⟩, Or.inr ⟨h0, rfl⟩, by simp⟩
      · exact ⟨⟨v.val - 1, by omega⟩, Or.inl (by simp only; omega), by simp only; omega⟩

/-- **The gap is sharp** for every number `k + 2 ≥ 3` of vertices. -/
theorem gap_sharp (k : ℕ) (hk : 1 ≤ k) :
    (∀ v, (tail k v).Nonempty) ∧ (∀ v, v ∉ tail k v) ∧
      (SimpleGraph.fromRel fun v u => u ∈ tail k v).Connected ∧
      (¬ ∃ σ : Equiv.Perm (Fin (k + 2)), ∀ v, tail k v = {σ v}) ∧
      #(selfSupporting (tail k)) * Fintype.card (Fin (k + 2)) + Fintype.card (Fin (k + 2)) =
        2 * ∑ S ∈ selfSupporting (tail k), #S + 2 := by
  have hmem : ∀ v u, u ∈ tail k v ↔ u.val + 1 = v.val ∨ (v.val = 0 ∧ u.val = 1) := by
    intro v u; simp [tail]
  refine ⟨fun v => ?_, fun v hv => ?_, ?_, ?_, ?_⟩
  · by_cases h0 : v.val = 0
    · exact ⟨⟨1, by omega⟩, (hmem _ _).2 (Or.inr ⟨h0, rfl⟩)⟩
    · exact ⟨⟨v.val - 1, by omega⟩, (hmem _ _).2 (Or.inl (by simp only; omega))⟩
  · have := (hmem v v).1 hv
    omega
  · have h0 : ∀ n (hn : n < k + 2), (SimpleGraph.fromRel fun v u => u ∈ tail k v).Reachable
        ⟨n, hn⟩ ⟨0, by omega⟩ := by
      intro n
      induction n with
      | zero => intro _; exact SimpleGraph.Reachable.refl _
      | succ n ih =>
        intro hn
        refine SimpleGraph.Reachable.trans (SimpleGraph.Adj.reachable ?_) (ih (by omega))
        rw [SimpleGraph.fromRel_adj]
        refine ⟨fun h => ?_, Or.inl ((hmem _ _).2 (Or.inl rfl))⟩
        have := congrArg Fin.val h
        simp only at this
        omega
    have : Nonempty (Fin (k + 2)) := ⟨⟨0, by omega⟩⟩
    exact SimpleGraph.Connected.mk fun u v => (h0 u.val u.isLt).trans (h0 v.val v.isLt).symm
  · rintro ⟨σ, hσ⟩
    have h1 : (⟨1, by omega⟩ : Fin (k + 2)) ∈ tail k ⟨0, by omega⟩ :=
      (hmem _ _).2 (Or.inr ⟨rfl, rfl⟩)
    have h2 : (⟨1, by omega⟩ : Fin (k + 2)) ∈ tail k ⟨2, by omega⟩ := (hmem _ _).2 (Or.inl rfl)
    rw [hσ, mem_singleton] at h1 h2
    have := congrArg Fin.val (σ.injective (h1.symm.trans h2))
    simp only at this
    omega
  · have hc : ∀ j ∈ range (k + 1), #(univ.filter fun v : Fin (k + 2) => v.val < j + 2) = j + 2 := by
      intro j hj
      rw [mem_range] at hj
      have h : (univ.filter fun v : Fin (k + 2) => v.val < j + 2).image Fin.val = range (j + 2) := by
        ext i
        simp only [mem_image, mem_filter, mem_univ, true_and, mem_range]
        exact ⟨fun ⟨v, hv, h⟩ => h ▸ hv, fun h => ⟨⟨i, by omega⟩, h, rfl⟩⟩
      rw [← card_image_of_injective _ Fin.val_injective, h, card_range]
    have hinj : Set.InjOn (fun j => univ.filter fun v : Fin (k + 2) => v.val < j + 2)
        (range (k + 1) : Set ℕ) := by
      intro i hi j hj h
      have h1 := congrArg card h
      simp only at h1
      rw [hc i hi, hc j hj] at h1
      omega
    have hnot : (∅ : Finset (Fin (k + 2))) ∉
        (range (k + 1)).image fun j => univ.filter fun v : Fin (k + 2) => v.val < j + 2 := by
      intro h
      obtain ⟨j, hj, h⟩ := mem_image.1 h
      have := hc j hj
      rw [h, card_empty] at this
      omega
    have hsum : ∀ n, 2 * ∑ j ∈ range n, (j + 2) = n * (n + 3) := by
      intro n
      induction n with
      | zero => rfl
      | succ n ih => rw [sum_range_succ, mul_add, ih]; ring
    rw [tail_members, card_insert_of_notMem hnot, sum_insert hnot, card_image_of_injOn hinj,
      sum_image hinj, sum_congr rfl hc, card_empty, Nat.zero_add, card_range, hsum, Fintype.card_fin]
    ring

end Sharp

end PmL3

#print axioms PmL3.digraph_average_ge_half
#print axioms PmL3.digraph_equality_iff
#print axioms PmL3.digraph_gap
#print axioms PmL3.gap_sharp
#print axioms PmL3.graph_equality_iff
#print axioms PmL3.graph_gap
