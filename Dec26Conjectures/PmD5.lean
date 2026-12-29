import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Set.Card
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto
import Mathlib.Combinatorics.SimpleGraph.Connectivity.EdgeConnectivity

/-!
# 5-partitions of 3-edge-connected graphs with nested 3-edge cuts

An `s`-partition of a graph (Jünger, Reinelt and Pulleyblank, 1985) divides the edge set into
connected subgraphs with exactly `s` edges each, except that one last part may be smaller.  They
conjectured that every 3-edge-connected graph has an `s`-partition for every `s`.  This is known for
`s ≤ 4`, and false for very large `s`.

This file treats `s = 5`.  Call a vertex set *hard* if it has at least two vertices, exactly three
edges leave it, and the number of edges inside it is 1, 2 or 3 modulo 5.  All graphs are finite and
simple, and the first three theorems are about 3-edge-connected graphs.

* `five_partition_of_no_five_hard`: no five pairwise disjoint hard sets implies a 5-partition;
* `five_partition_of_easy_three_cuts`: in particular this holds if no nontrivial 3-edge cut has a
  hard side, with no limit on the number or the nesting of the nontrivial 3-edge cuts;
* `three_edge_connected_has_five_partition`: it also holds if no five pairwise disjoint sets with at
  least two vertices have exactly three edges leaving them;
* `five_partition_of_cubic_easy_three_cuts`: the second theorem for cubic graphs, where the
  condition is about the number of vertices.

It does NOT settle `s = 5` for all 3-edge-connected graphs.

Idea.  Remove vertices one at a time.  For a connected vertex set `C` with a reserved boundary edge
`p`, look at the family of all sets `x` of other boundary edges such that the edges inside `C`,
together with `p` and `x`, split into connected 5-edge pieces and one small piece containing `p`.
The invariant `H` says that this family is not covered by three nested "hyperplanes" modulo 5.  A
non-hard side of a 3-edge cut behaves at least as well as a single vertex of degree 3.  Sets that
contain one, two or three disjoint hard sets satisfy weaker invariants: not covered by two
hyperplanes (`H2`), not covered by one (`H1`), or just nonempty.
-/


namespace PmD5

section Comb
variable {E : Type*} [DecidableEq E]

/-- The number of elements of `T` chosen by `x`, modulo 5. -/
def n (x T : Finset E) : ZMod 5 := ((x ∩ T).card : ZMod 5)

lemma n_empty_left (T : Finset E) : n ∅ T = 0 := by simp [n]
lemma n_empty_right (x : Finset E) : n x ∅ = 0 := by simp [n]

lemma n_insert {e : E} {x : Finset E} (h : e ∉ x) (T : Finset E) :
    n (insert e x) T = (if e ∈ T then 1 else 0) + n x T := by
  unfold n
  split_ifs with ht
  · rw [Finset.insert_inter_of_mem ht, Finset.card_insert_of_notMem (by simp [h])]
    push_cast; ring
  · rw [Finset.insert_inter_of_notMem ht]; simp

lemma n_union_right (x : Finset E) {T T' : Finset E} (h : Disjoint T T') :
    n x (T ∪ T') = n x T + n x T' := by
  unfold n
  rw [Finset.inter_union_distrib_left, Finset.card_union_of_disjoint]
  · push_cast; rfl
  · exact h.mono Finset.inter_subset_right Finset.inter_subset_right

lemma n_union_left {x y : Finset E} (h : Disjoint x y) (T : Finset E) :
    n (x ∪ y) T = n x T + n y T := by
  unfold n
  rw [Finset.union_inter_distrib_right, Finset.card_union_of_disjoint]
  · push_cast; rfl
  · exact h.mono Finset.inter_subset_left Finset.inter_subset_left

lemma n_congr {x y P T : Finset E} (h : x ∩ P = y ∩ P) (hT : T ⊆ P) : n x T = n y T := by
  have : ∀ z : Finset E, z ∩ T = (z ∩ P) ∩ T := fun z => by
    rw [Finset.inter_assoc, Finset.inter_eq_right.mpr hT]
  unfold n; rw [this x, this y, h]

lemma n_inter (x T P : Finset E) (h : x ⊆ P) : n x (T ∩ P) = n x T := by
  unfold n
  rw [Finset.inter_comm T P, ← Finset.inter_assoc, Finset.inter_eq_left.mpr h]

lemma n_singleton (x : Finset E) (f : E) : n x {f} = if f ∈ x then 1 else 0 := by
  unfold n; split_ifs with h
  · rw [Finset.inter_singleton_of_mem h]; simp
  · rw [Finset.inter_singleton_of_notMem h]; simp

lemma n_pair (x : Finset E) {f g : E} (h : f ≠ g) :
    n x {f, g} = (if f ∈ x then 1 else 0) + if g ∈ x then 1 else 0 := by
  rw [← n_singleton, ← n_singleton, ← n_union_right x (by simpa using h)]; rfl

/-- The key invariant: the family `A` of subsets of `δ` is not covered by three "hyperplanes"
`|x ∩ T| = t`, `|x ∩ S'| = s'`, `|x ∩ S| = s` modulo 5 with `T ⊆ S' ⊆ S ⊆ δ` and
`|T| ≥ 1`, `|S'| ≥ 2`, `|S| ≥ 3`. -/
def H (δ : Finset E) (A : Finset E → Prop) : Prop :=
  ∀ T S' S : Finset E, T ⊆ S' → S' ⊆ S → S ⊆ δ → 1 ≤ T.card → 2 ≤ S'.card → 3 ≤ S.card →
    ∀ t s' s : ZMod 5, ∃ x ⊆ δ, A x ∧ n x T ≠ t ∧ n x S' ≠ s' ∧ n x S ≠ s

/-- Two residues (sizes of the two pieces that arrive at a branching vertex, with `0` standing
for `5`) which can be combined at that vertex. -/
def L (a b : ZMod 5) : Prop :=
  a = 0 ∨ a = 1 ∨ b = 0 ∨ b = 1 ∨ (a = 2 ∧ b ≠ 4) ∨ (b = 2 ∧ a ≠ 4)

instance (a b : ZMod 5) : Decidable (L a b) := by unfold L; infer_instance

lemma L_symm {a b : ZMod 5} : L a b → L b a := by revert a b; decide
lemma L_one : ∀ {a b : ZMod 5}, a ≠ 2 → a ≠ 3 → a ≠ 4 → L a b := by decide
lemma L_two : ∀ {a b : ZMod 5}, a ≠ 3 → a ≠ 4 → b ≠ 4 → L a b := by decide

lemma fin3 : ∀ (β2 β3 γ3 : Bool) (t s' s : ZMod 5), ∃ b1 b2 b3 : Bool,
    ((if b1 then 1 else 0) + ((if b2 && β2 then 1 else 0) + (if b3 && β3 then 1 else 0)) ≠ t) ∧
    ((if b1 then 1 else 0) + ((if b2 then 1 else 0) + (if b3 && γ3 then 1 else 0)) ≠ s') ∧
    ((if b1 then 1 else 0) + ((if b2 then 1 else 0) + (if b3 then 1 else 0)) ≠ s) := by
  decide +kernel

/-- choose a subset of three given elements -/
def mk (e1 e2 e3 : E) (b1 b2 b3 : Bool) : Finset E :=
  (if b1 then {e1} else ∅) ∪ ((if b2 then {e2} else ∅) ∪ (if b3 then {e3} else ∅))

lemma mk_sub (e1 e2 e3 : E) (b1 b2 b3 : Bool) : mk e1 e2 e3 b1 b2 b3 ⊆ {e1, e2, e3} := by
  unfold mk; intro a; cases b1 <;> cases b2 <;> cases b3 <;> simp <;> tauto

lemma n_ite (e : E) (b : Bool) (T : Finset E) :
    n (if b then {e} else ∅) T = if b && decide (e ∈ T) then 1 else 0 := by
  cases b
  · simp [n]
  · by_cases h : e ∈ T <;> simp [n, h]

lemma n_mk {e1 e2 e3 : E} (h12 : e1 ≠ e2) (h13 : e1 ≠ e3) (h23 : e2 ≠ e3) (b1 b2 b3 : Bool)
    (T : Finset E) : n (mk e1 e2 e3 b1 b2 b3) T =
      (if b1 && decide (e1 ∈ T) then 1 else 0) + ((if b2 && decide (e2 ∈ T) then 1 else 0) +
        (if b3 && decide (e3 ∈ T) then 1 else 0)) := by
  unfold mk
  rw [n_union_left, n_union_left, n_ite, n_ite, n_ite]
  · cases b2 <;> cases b3 <;> simp [h23]
  · cases b1 <;> cases b2 <;> cases b3 <;> simp [h12, h13]

/-- A full cube satisfies the invariant, using at most three chosen elements. -/
lemma full3 {T S' S : Finset E} (h1 : T ⊆ S') (h2 : S' ⊆ S) (c1 : 1 ≤ T.card) (c2 : 2 ≤ S'.card)
    (c3 : 3 ≤ S.card) (t s' s : ZMod 5) :
    ∃ x ⊆ S, x.card ≤ 3 ∧ n x T ≠ t ∧ n x S' ≠ s' ∧ n x S ≠ s := by
  obtain ⟨e1, he1⟩ := Finset.card_pos.mp c1
  obtain ⟨e2, he2, h21⟩ := Finset.exists_mem_ne (by omega : 1 < S'.card) e1
  obtain ⟨e3, he3, h3⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (lt_of_le_of_lt (Finset.card_le_two (a := e1) (b := e2)) (by omega : 2 < S.card))
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at h3
  obtain ⟨b1, b2, b3, q1, q2, q3⟩ :=
    fin3 (decide (e2 ∈ T)) (decide (e3 ∈ T)) (decide (e3 ∈ S')) t s' s
  have hsub := mk_sub e1 e2 e3 b1 b2 b3
  refine ⟨mk e1 e2 e3 b1 b2 b3, hsub.trans ?_, ?_, ?_, ?_, ?_⟩
  · intro a ha
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl | rfl
    · exact h2 (h1 he1)
    · exact h2 he2
    · exact he3
  · exact (Finset.card_le_card hsub).trans Finset.card_le_three
  all_goals rw [n_mk h21.symm (Ne.symm h3.1) (Ne.symm h3.2)]
  · simpa [he1] using q1
  · simpa [h1 he1, he2] using q2
  · simpa [h2 (h1 he1), h2 he2, he3] using q3

lemma H_full {δ : Finset E} {A : Finset E → Prop} (hA : ∀ x ⊆ δ, A x) : H δ A := by
  intro T S' S h1 h2 h3 c1 c2 c3 t s' s
  obtain ⟨x, hx, -, q⟩ := full3 h1 h2 c1 c2 c3 t s' s
  exact ⟨x, hx.trans h3, hA x (hx.trans h3), q⟩

lemma fin2 : ∀ (β : Bool) (t s : ZMod 5), ∃ b1 b2 : Bool,
    ((if b1 then 1 else 0) + ((if b2 && β then 1 else 0) + 0) ≠ t) ∧
    ((if b1 then 1 else 0) + ((if b2 then 1 else 0) + 0) ≠ s) := by
  decide

lemma full2 {T S : Finset E} (h1 : T ⊆ S) (c1 : 1 ≤ T.card) (c2 : 2 ≤ S.card)
    (t s : ZMod 5) : ∃ x ⊆ S, n x T ≠ t ∧ n x S ≠ s := by
  obtain ⟨e1, he1⟩ := Finset.card_pos.mp c1
  obtain ⟨e2, he2, h21⟩ := Finset.exists_mem_ne (by omega : 1 < S.card) e1
  obtain ⟨b1, b2, q1, q2⟩ := fin2 (decide (e2 ∈ T)) t s
  have key : ∀ T : Finset E, n ((if b1 then {e1} else ∅) ∪ (if b2 then {e2} else ∅)) T =
      (if b1 && decide (e1 ∈ T) then 1 else 0) + (if b2 && decide (e2 ∈ T) then 1 else 0) := by
    intro T
    rw [n_union_left, n_ite, n_ite]
    cases b1 <;> cases b2 <;> simp [h21.symm]
  refine ⟨(if b1 then {e1} else ∅) ∪ (if b2 then {e2} else ∅), ?_, ?_, ?_⟩
  rotate_left
  · rw [key]; simpa [he1] using q1
  · rw [key]; simpa [h1 he1, he2] using q2
  · intro a ha
    cases b1 <;> cases b2 <;> simp at ha <;> rcases ha with rfl | rfl <;>
      first | exact h1 he1 | exact he2

/-- prescribe the choice at one element -/
lemma fix1 {δ : Finset E} {A : Finset E → Prop} (h : H δ A) {f : E} {S' S : Finset E} (hf : f ∈ S')
    (h2 : S' ⊆ S) (h3 : S ⊆ δ) (c2 : 2 ≤ S'.card) (c3 : 3 ≤ S.card) (x0 : Finset E)
    (s' s : ZMod 5) :
    ∃ x ⊆ δ, A x ∧ x ∩ {f} = x0 ∩ {f} ∧ n x S' ≠ s' ∧ n x S ≠ s := by
  obtain ⟨x, hx, ha, q1, q2, q3⟩ := h {f} S' S (by simpa using hf) h2 h3 (by simp) c2 c3
    (1 - n x0 {f}) s' s
  refine ⟨x, hx, ha, ?_, q2, q3⟩
  rw [n_singleton, n_singleton] at q1
  by_cases a : f ∈ x <;> by_cases b : f ∈ x0 <;> simp [a, b] at q1 ⊢

/-- prescribe the choice at two elements -/
lemma fix2 {δ : Finset E} {A : Finset E → Prop} (h : H δ A) {P S : Finset E} (hP : P.card = 2)
    (h2 : P ⊆ S) (h3 : S ⊆ δ) (c3 : 3 ≤ S.card) (x0 : Finset E) (s : ZMod 5) :
    ∃ x ⊆ δ, A x ∧ x ∩ P = x0 ∩ P ∧ n x S ≠ s := by
  obtain ⟨f, g, hfg, rfl⟩ := Finset.card_eq_two.mp hP
  obtain ⟨x, hx, ha, q1, q2, q3⟩ := h {f} {f, g} S (by simp) h2 h3 (by simp) hP.ge c3
    (1 - n x0 {f}) (n x0 {f} + (1 - n x0 {g})) s
  refine ⟨x, hx, ha, ?_, q3⟩
  rw [n_pair _ hfg] at q2
  simp only [n_singleton] at q1 q2
  ext a
  simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
  by_cases a1 : f ∈ x <;> by_cases b1 : f ∈ x0 <;> by_cases a2 : g ∈ x <;> by_cases b2 : g ∈ x0 <;>
    simp [a1, b1, a2, b2] at q1 q2 ⊢ <;> rintro (rfl | rfl) <;> simp_all

lemma ne1 {a b t : ZMod 5} (h : a ≠ t - b) : a + b ≠ t := fun e => h (by linear_combination e)
lemma ne2 {a b t : ZMod 5} (h : b ≠ t - a) : a + b ≠ t := fun e => h (by linear_combination e)

/-- What has to be found at a branching vertex. -/
def Br (δ1 : Finset E) (A1 : Finset E → Prop) (δ2 : Finset E) (A2 : Finset E → Prop)
    (c1 c2 : ZMod 5) (T1 S1' S1 T2 S2' S2 : Finset E) (t s' s : ZMod 5) : Prop :=
  ∃ x ⊆ δ1, ∃ y ⊆ δ2, A1 x ∧ A2 y ∧ L (c1 + n x δ1) (c2 + n y δ2) ∧
    n x T1 + n y T2 ≠ t ∧ n x S1' + n y S2' ≠ s' ∧ n x S1 + n y S2 ≠ s

lemma Br.symm {δ1 δ2 : Finset E} {A1 A2 : Finset E → Prop} {c1 c2 : ZMod 5}
    {T1 S1' S1 T2 S2' S2 : Finset E} {t s' s : ZMod 5}
    (h : Br δ2 A2 δ1 A1 c2 c1 T2 S2' S2 T1 S1' S1 t s' s) :
    Br δ1 A1 δ2 A2 c1 c2 T1 S1' S1 T2 S2' S2 t s' s := by
  obtain ⟨y, hy, x, hx, a2, a1, l, q1, q2, q3⟩ := h
  exact ⟨x, hx, y, hy, a1, a2, L_symm l, by rwa [add_comm], by rwa [add_comm], by rwa [add_comm]⟩

lemma v_eq (x : Finset E) (f : E) :
    (if decide (f ∈ x) = true then (1 : ZMod 5) else 0) = if f ∈ x then 1 else 0 := by simp

lemma fin6 : ∀ t s' : ZMod 5, ∃ r, ∀ u, u ≠ r → ∃ b : Bool,
    ((if b then 1 else 0) + u ≠ t ∧ (if b then 1 else 0) + u ≠ s') := by decide
lemma fin6' : ∀ t s' : ZMod 5, ∃ r : ZMod 5, ∀ g h : Bool, (if g then 1 else 0) ≠ r → ∃ b : Bool,
    ((if b then 1 else 0) + (if g then 1 else 0) ≠ t ∧
      (if b then 1 else 0) + ((if g then 1 else 0) + (if h then 1 else 0)) ≠ s') := by decide

/-- three shapes of families of patterns on two coordinates -/
def good (i : Fin 3) (b b' : Bool) : Bool :=
  if i = 0 then b == b' else if i = 1 then !(b && b') else b || b'

lemma good_of (Q : Bool → Bool → Prop) (h0 : ∃ b, Q b b) (h1 : ∀ b, ∃ b', Q b b')
    (h2 : ∀ b', ∃ b, Q b b') : ∃ i, ∀ b b', good i b b' = true → Q b b' := by
  have a1 := h1 true
  have a2 := h1 false
  have a3 := h2 true
  have a4 := h2 false
  simp only [Bool.exists_bool] at h0 a1 a2 a3 a4
  by_cases q0 : Q false false
  · by_cases q1 : Q true true
    · exact ⟨0, by intro b b' h; cases b <;> cases b' <;> simp_all [good]⟩
    · exact ⟨1, by intro b b' h; cases b <;> cases b' <;> simp_all [good]⟩
  · exact ⟨2, by intro b b' h; cases b <;> cases b' <;> simp_all [good]⟩

lemma fin7 (i : Fin 3) : ∀ (j : Fin 3) (p p' q q' : Bool), (p || p') = true → (q || q') = true →
    ∀ t s' s : ZMod 5, ∃ b b' e e' : Bool, (good i b b' || good j e e') = true ∧
    ((if b && p then 1 else 0) + (if b' && p' then 1 else 0)) +
      ((if e && q then 1 else 0) + (if e' && q' then 1 else 0)) ≠ t ∧
    ((if b then 1 else 0) + (if b' then 1 else 0)) +
      ((if e then 1 else 0) + (if e' then 1 else 0)) ≠ s' ∧
    ((if b then 1 else 0) + (if b' then 1 else 0)) +
      ((if e then 1 else 0) + (if e' then 1 else 0)) ≠ s := by
  fin_cases i <;> decide +kernel

lemma fin8 (i : Fin 3) : ∀ (p p' q q' r r' : Bool), (p || p') = true → (q && !r) = false →
    (q' && !r') = false →
    ∀ t s' s : ZMod 5, ∃ b b' e e' : Bool, (good i b b' || !(e && e')) = true ∧
    ((if b && p then 1 else 0) + (if b' && p' then 1 else 0)) +
      ((if e && q then 1 else 0) + (if e' && q' then 1 else 0)) ≠ t ∧
    ((if b then 1 else 0) + (if b' then 1 else 0)) +
      ((if e && r then 1 else 0) + (if e' && r' then 1 else 0)) ≠ s' ∧
    ((if b then 1 else 0) + (if b' then 1 else 0)) +
      ((if e then 1 else 0) + (if e' then 1 else 0)) ≠ s := by
  fin_cases i <;> decide +kernel

lemma n_sub_pair (x : Finset E) {f g : E} (h : f ≠ g) {T : Finset E} (hT : T ⊆ {f, g}) :
    n x T = (if decide (f ∈ x) && decide (f ∈ T) then 1 else 0) +
      (if decide (g ∈ x) && decide (g ∈ T) then 1 else 0) := by
  have e : T = (if f ∈ T then {f} else ∅) ∪ (if g ∈ T then {g} else ∅) := by
    ext a
    have h1 := @hT a
    simp only [Finset.mem_insert, Finset.mem_singleton] at h1
    have h2 : ∀ u : E, a ∈ (if u ∈ T then ({u} : Finset E) else ∅) ↔ u ∈ T ∧ a = u := by
      intro u; by_cases hu : u ∈ T <;> simp [hu]
    rw [Finset.mem_union, h2, h2]
    constructor
    · intro ha
      rcases h1 ha with rfl | rfl
      · exact Or.inl ⟨ha, rfl⟩
      · exact Or.inr ⟨ha, rfl⟩
    · rintro (⟨ha, rfl⟩ | ⟨ha, rfl⟩) <;> exact ha
  conv_lhs => rw [e]
  by_cases hf : f ∈ T <;> by_cases hg : g ∈ T <;>
    simp [hf, hg, n_singleton, n_empty_right, n_pair x h]

/-- the subset of `{f, g}` with a prescribed pattern -/
def pat (f g : E) (b b' : Bool) : Finset E := (if b then {f} else ∅) ∪ (if b' then {g} else ∅)

lemma pat_fst {f g : E} (h : f ≠ g) (b b' : Bool) : decide (f ∈ pat f g b b') = b := by
  cases b <;> cases b' <;> simp [pat, h]
lemma pat_snd {f g : E} (h : f ≠ g) (b b' : Bool) : decide (g ∈ pat f g b b') = b' := by
  cases b <;> cases b' <;> simp [pat, h.symm]

/-- the patterns on two coordinates reachable with total avoiding 3 and 4 -/
lemma goodH {δ : Finset E} {A : Finset E → Prop} (h : H δ A) (d : 3 ≤ δ.card) {f g : E}
    (hfg : f ≠ g) (hf : f ∈ δ) (hg : g ∈ δ) (c : ZMod 5) :
    ∃ i, ∀ b b', good i b b' = true → ∃ x ⊆ δ, A x ∧ c + n x δ ≠ 3 ∧ c + n x δ ≠ 4 ∧
      decide (f ∈ x) = b ∧ decide (g ∈ x) = b' := by
  have key : ∀ T ⊆ δ, 1 ≤ T.card → ∀ t, ∃ x ⊆ δ, A x ∧ c + n x δ ≠ 3 ∧ c + n x δ ≠ 4 ∧
      n x T ≠ t := by
    intro T hT cT t
    obtain ⟨x, hx, a, q1, q2, q3⟩ := h T δ δ hT subset_rfl subset_rfl cT (by omega) d t (3 - c)
      (4 - c)
    exact ⟨x, hx, a, ne2 q2, ne2 q3, q1⟩
  apply good_of
  · obtain ⟨x, hx, a, q1, q2, q3⟩ := key {f, g} (by
      intro a; simp only [Finset.mem_insert, Finset.mem_singleton]; rintro (rfl | rfl) <;> assumption)
      (by rw [Finset.card_pair hfg]; omega) 1
    rw [n_pair _ hfg] at q3
    refine ⟨decide (f ∈ x), x, hx, a, q1, q2, rfl, ?_⟩
    by_cases a1 : f ∈ x <;> by_cases a2 : g ∈ x <;> simp [a1, a2] at q3 ⊢
  · intro b
    obtain ⟨x, hx, a, q1, q2, q3⟩ := key {f} (by simpa using hf) (by simp) (if b then 0 else 1)
    refine ⟨_, x, hx, a, q1, q2, ?_, rfl⟩
    rw [n_singleton] at q3
    cases b <;> by_cases a1 : f ∈ x <;> simp [a1] at q3 ⊢
  · intro b
    obtain ⟨x, hx, a, q1, q2, q3⟩ := key {g} (by simpa using hg) (by simp) (if b then 0 else 1)
    refine ⟨_, x, hx, a, q1, q2, rfl, ?_⟩
    rw [n_singleton] at q3
    cases b <;> by_cases a1 : g ∈ x <;> simp [a1] at q3 ⊢

lemma some_mem {f g : E} {T : Finset E} (hT : T ⊆ {f, g}) (c : 1 ≤ T.card) :
    (decide (f ∈ T) || decide (g ∈ T)) = true := by
  obtain ⟨a, ha⟩ := Finset.card_pos.mp c
  have := hT ha
  simp only [Finset.mem_insert, Finset.mem_singleton] at this
  rcases this with rfl | rfl <;> simp [ha]

section nn
variable {δ1 δ2 : Finset E} {A1 A2 : Finset E → Prop} (h1 : H δ1 A1) (h2 : H δ2 A2)
  (d1 : 3 ≤ δ1.card) (d2 : 3 ≤ δ2.card) {T1 S1' S1 T2 S2' S2 : Finset E}
  (i1 : T1 ⊆ S1') (j1 : S1' ⊆ S1) (k1 : S1 ⊆ δ1) (i2 : T2 ⊆ S2') (j2 : S2' ⊆ S2) (k2 : S2 ⊆ δ2)
  (t s' s c1 c2 : ZMod 5)
include h1 h2 d1 d2 i1 j1 k1 i2 j2 k2

omit d1 i2 j2 k2 in
lemma P1 (n1 : 1 ≤ T1.card) (m1 : 2 ≤ S1'.card) (l1 : 3 ≤ S1.card) :
    Br δ1 A1 δ2 A2 c1 c2 T1 S1' S1 T2 S2' S2 t s' s := by
  obtain ⟨y, hy, a2, q1, q2, q3⟩ := h2 δ2 δ2 δ2 subset_rfl subset_rfl subset_rfl (by omega)
    (by omega) d2 (2 - c2) (3 - c2) (4 - c2)
  obtain ⟨x, hx, a1, p1, p2, p3⟩ := h1 T1 S1' S1 i1 j1 k1 n1 m1 l1 (t - n y T2) (s' - n y S2')
    (s - n y S2)
  exact ⟨x, hx, y, hy, a1, a2, L_symm (L_one (ne2 q1) (ne2 q2) (ne2 q3)), ne1 p1, ne1 p2, ne1 p3⟩

omit i2 in
lemma P2 (n1 : 1 ≤ T1.card) (n2 : T2 = ∅) (m2 : 1 ≤ S2'.card) (l2 : 2 ≤ S2.card) :
    Br δ1 A1 δ2 A2 c1 c2 T1 S1' S1 T2 S2' S2 t s' s := by
  subst n2
  obtain ⟨x, hx, a1, p1, p2, p3⟩ := h1 T1 δ1 δ1 (i1.trans (j1.trans k1)) subset_rfl subset_rfl n1
    (by omega) d1 t (3 - c1) (4 - c1)
  obtain ⟨y, hy, a2, q1, q2, q3⟩ := h2 S2' S2 δ2 j2 k2 subset_rfl m2 l2 d2 (s' - n x S1')
    (s - n x S1) (4 - c2)
  exact ⟨x, hx, y, hy, a1, a2, L_two (ne2 p2) (ne2 p3) (ne2 q3), by simpa [n_empty_right] using p1,
    ne2 q1, ne2 q2⟩

omit i2 j2 in
lemma P3 (n1 : 1 ≤ T1.card) (n2 : T2 = ∅) (m2 : S2' = ∅) (m1 : 2 ≤ S1'.card)
    (l2 : 1 ≤ S2.card) : Br δ1 A1 δ2 A2 c1 c2 T1 S1' S1 T2 S2' S2 t s' s := by
  subst n2 m2
  obtain ⟨x, hx, a1, p1, p2, p3⟩ := h1 T1 S1' δ1 i1 (j1.trans k1) subset_rfl n1
    m1 d1 t s' (4 - c1)
  obtain ⟨y, hy, a2, q1, q2, q3⟩ := h2 S2 δ2 δ2 k2 subset_rfl subset_rfl l2 (by omega) d2
    (s - n x S1) (3 - c2) (4 - c2)
  exact ⟨x, hx, y, hy, a1, a2, L_symm (L_two (ne2 q2) (ne2 q3) (ne2 p3)),
    by simpa [n_empty_right] using p1, by simpa [n_empty_right] using p2, ne2 q1⟩

/-- three coordinates in total, two on the first side -/
lemma P4 (dd : Disjoint δ1 δ2) (n0 : 1 ≤ T1.card + T2.card) (m0 : 2 ≤ S1'.card + S2'.card)
    (l1 : S1.card = 2) (l2 : S2.card = 1) :
    Br δ1 A1 δ2 A2 c1 c2 T1 S1' S1 T2 S2' S2 t s' s := by
  have D : ∀ U V, U ⊆ S1 → V ⊆ S2 → Disjoint U V := fun U V a b =>
    dd.mono (a.trans k1) (b.trans k2)
  have e1 := D T1 T2 (i1.trans j1) (i2.trans j2)
  have e2 := D S1' S2' j1 j2
  have e3 := D S1 S2 subset_rfl subset_rfl
  obtain ⟨z, -, -, r1, r2, r3⟩ := full3 (Finset.union_subset_union i1 i2)
    (Finset.union_subset_union j1 j2) (by rwa [Finset.card_union_of_disjoint e1])
    (by rwa [Finset.card_union_of_disjoint e2])
    (by rw [Finset.card_union_of_disjoint e3]; omega) t s' s
  rw [n_union_right _ e1] at r1
  rw [n_union_right _ e2] at r2
  rw [n_union_right _ e3] at r3
  obtain ⟨x, hx, a1, p1, p2⟩ := fix2 h1 l1 k1 subset_rfl d1 z (4 - c1)
  obtain ⟨g, rfl⟩ := Finset.card_eq_one.mp l2
  obtain ⟨y, hy, a2, q1, q2, q3⟩ := fix1 h2 (S' := δ2) (S := δ2) (k2 (Finset.mem_singleton_self _)) subset_rfl
    subset_rfl (by omega) d2 z (3 - c2) (4 - c2)
  refine ⟨x, hx, y, hy, a1, a2, L_symm (L_two (ne2 q2) (ne2 q3) (ne2 p2)), ?_, ?_, ?_⟩
  · rwa [n_congr p1 (i1.trans j1), n_congr q1 (i2.trans j2)]
  · rwa [n_congr p1 j1, n_congr q1 j2]
  · rwa [n_congr p1 subset_rfl, n_congr q1 subset_rfl]

/-- the two smaller sets use one coordinate on each side -/
lemma P5 (dd : Disjoint δ1 δ2) (n0 : 1 ≤ T1.card + T2.card) (m1 : S1'.card = 1)
    (m2 : S2'.card = 1) (l1 : 2 ≤ S1.card) :
    Br δ1 A1 δ2 A2 c1 c2 T1 S1' S1 T2 S2' S2 t s' s := by
  have e1 : Disjoint T1 T2 := dd.mono (i1.trans (j1.trans k1)) (i2.trans (j2.trans k2))
  have e2 : Disjoint S1' S2' := dd.mono (j1.trans k1) (j2.trans k2)
  obtain ⟨z, -, r1, r2⟩ := full2 (Finset.union_subset_union i1 i2)
    (by rwa [Finset.card_union_of_disjoint e1])
    (by rw [Finset.card_union_of_disjoint e2]; omega) t s'
  rw [n_union_right _ e1] at r1
  rw [n_union_right _ e2] at r2
  obtain ⟨f, rfl⟩ := Finset.card_eq_one.mp m1
  obtain ⟨g, rfl⟩ := Finset.card_eq_one.mp m2
  obtain ⟨y, hy, a2, q1, q2, q3⟩ := fix1 h2 (S' := δ2) (S := δ2) (k2 (j2 (Finset.mem_singleton_self _))) subset_rfl
    subset_rfl (by omega) d2 z (3 - c2) (4 - c2)
  obtain ⟨x, hx, a1, p1, p2, p3⟩ := fix1 h1 (j1 (Finset.mem_singleton_self _)) k1 subset_rfl l1 d1 z (s - n y S2)
    (4 - c1)
  refine ⟨x, hx, y, hy, a1, a2, L_symm (L_two (ne2 q2) (ne2 q3) (ne2 p3)), ?_, ?_, ne1 p2⟩
  · rwa [n_congr p1 i1, n_congr q1 i2]
  · rwa [n_congr p1 subset_rfl, n_congr q1 subset_rfl]

omit i1 i2 j2 k2 in
lemma P6a (m1 : S1'.card = 1) (n1 : T1 = S1') (l1 : 2 ≤ S1.card)
    {U : Finset E} (hU : U ⊆ δ2) (cU : 1 ≤ U.card) (r : ZMod 5)
    (hr : ∀ y, n y U ≠ r → ∃ b : Bool, (if b then 1 else 0) + n y T2 ≠ t ∧
      (if b then 1 else 0) + n y S2' ≠ s') :
    Br δ1 A1 δ2 A2 c1 c2 T1 S1' S1 T2 S2' S2 t s' s := by
  subst n1
  obtain ⟨y, hy, a2, q1, q2, q3⟩ := h2 U δ2 δ2 hU subset_rfl subset_rfl cU (by omega) d2 r
    (3 - c2) (4 - c2)
  obtain ⟨b, r1, r2⟩ := hr y q1
  obtain ⟨f, rfl⟩ := Finset.card_eq_one.mp m1
  obtain ⟨x, hx, a1, p1, p2, p3⟩ := fix1 h1 (j1 (Finset.mem_singleton_self _)) k1 subset_rfl l1 d1
    (if b then {f} else ∅) (s - n y S2) (4 - c1)
  have key : n x {f} = if b then 1 else 0 := by
    rw [n_congr p1 subset_rfl]; cases b <;> simp [n]
  refine ⟨x, hx, y, hy, a1, a2, L_symm (L_two (ne2 q2) (ne2 q3) (ne2 p3)), ?_, ?_, ne1 p2⟩
  · rwa [key]
  · rwa [key]

lemma P6 (n1 : 1 ≤ T1.card) (m1 : S1'.card = 1) (l1 : 2 ≤ S1.card) (n2 : 1 ≤ T2.card)
    (l2 : S2.card = 2) (m2 : S2' = S2) :
    Br δ1 A1 δ2 A2 c1 c2 T1 S1' S1 T2 S2' S2 t s' s := by
  have n1' : T1 = S1' := Finset.eq_of_subset_of_card_le i1 (by omega)
  subst m2
  by_cases hT : T2 = S2'
  · obtain ⟨r, hr⟩ := fin6 t s'
    subst hT
    exact P6a h1 h2 d1 d2 j1 k1 t s' s c1 c2 m1 n1' l1 k2 (by omega) r (fun y hy => hr _ hy)
  · have : T2.card < S2'.card := Finset.card_lt_card (i2.ssubset_of_ne hT)
    obtain ⟨g, rfl⟩ := Finset.card_eq_one.mp (by omega : T2.card = 1)
    obtain ⟨h, hh, hne⟩ := Finset.exists_mem_ne (by omega : 1 < S2'.card) g
    have e : S2' = {g, h} := by
      symm; apply Finset.eq_of_subset_of_card_le
      · intro a; simp only [Finset.mem_insert, Finset.mem_singleton]
        rintro (rfl | rfl)
        · exact i2 (by simp)
        · exact hh
      · rw [l2, Finset.card_pair hne.symm]
    obtain ⟨r, hr⟩ := fin6' t s'
    refine P6a h1 h2 d1 d2 j1 k1 t s' s c1 c2 m1 n1' l1 (i2.trans k2) (by simp) r ?_
    intro y hy
    rw [n_singleton] at hy
    obtain ⟨b, r1, r2⟩ := hr (decide (g ∈ y)) (decide (h ∈ y)) (by simpa using hy)
    refine ⟨b, by simpa [n_singleton] using r1, ?_⟩
    rw [e, n_pair _ hne.symm]; simpa using r2

lemma P7 (n1 : 1 ≤ T1.card) (m1 : S1' = S1) (l1 : S1.card = 2) (n2 : 1 ≤ T2.card)
    (m2 : S2' = S2) (l2 : S2.card = 2) :
    Br δ1 A1 δ2 A2 c1 c2 T1 S1' S1 T2 S2' S2 t s' s := by
  subst m1 m2
  obtain ⟨f, f', hf, rfl⟩ := Finset.card_eq_two.mp l1
  obtain ⟨g, g', hg, rfl⟩ := Finset.card_eq_two.mp l2
  obtain ⟨i, hi⟩ := goodH h1 d1 hf (k1 (by simp)) (k1 (by simp)) c1
  obtain ⟨j, hj⟩ := goodH h2 d2 hg (k2 (by simp)) (k2 (by simp)) c2
  obtain ⟨b, b', e, e', hor, r1, r2, r3⟩ := fin7 i j _ _ _ _ (some_mem i1 n1) (some_mem i2 n2) t s' s
  rw [Bool.or_eq_true] at hor
  rcases hor with hb | he
  · obtain ⟨x, hx, a1, p1, p2, rfl, rfl⟩ := hi b b' hb
    obtain ⟨y, hy, a2, q1, q2⟩ := fix2 h2 l2 k2 subset_rfl d2 (pat g g' e e') (4 - c2)
    refine ⟨x, hx, y, hy, a1, a2, L_two p1 p2 (ne2 q2), ?_, ?_, ?_⟩
    · rw [n_congr q1 i2, n_sub_pair _ hf i1, n_sub_pair _ hg i2, pat_fst hg, pat_snd hg]
      exact r1
    · rw [n_congr q1 subset_rfl, n_pair _ hf, n_pair _ hg, ← v_eq (pat g g' e e'),
        ← v_eq (pat g g' e e'), pat_fst hg, pat_snd hg, ← v_eq x, ← v_eq x]
      exact r2
    · rw [n_congr q1 subset_rfl, n_pair _ hf, n_pair _ hg, ← v_eq (pat g g' e e'),
        ← v_eq (pat g g' e e'), pat_fst hg, pat_snd hg, ← v_eq x, ← v_eq x]
      exact r3
  · obtain ⟨y, hy, a2, q1, q2, rfl, rfl⟩ := hj e e' he
    obtain ⟨x, hx, a1, p1, p2⟩ := fix2 h1 l1 k1 subset_rfl d1 (pat f f' b b') (4 - c1)
    refine ⟨x, hx, y, hy, a1, a2, L_symm (L_two q1 q2 (ne2 p2)), ?_, ?_, ?_⟩
    · rw [n_congr p1 i1, n_sub_pair _ hf i1, n_sub_pair _ hg i2, pat_fst hf, pat_snd hf]
      exact r1
    · rw [n_congr p1 subset_rfl, n_pair _ hf, n_pair _ hg, ← v_eq (pat f f' b b'),
        ← v_eq (pat f f' b b'), pat_fst hf, pat_snd hf, ← v_eq y, ← v_eq y]
      exact r2
    · rw [n_congr p1 subset_rfl, n_pair _ hf, n_pair _ hg, ← v_eq (pat f f' b b'),
        ← v_eq (pat f f' b b'), pat_fst hf, pat_snd hf, ← v_eq y, ← v_eq y]
      exact r3

/-- all cases in which `T2` is empty -/
lemma branch_zero (dd : Disjoint δ1 δ2) (n0 : 1 ≤ T1.card + T2.card)
    (m0 : 2 ≤ S1'.card + S2'.card) (l0 : 3 ≤ S1.card + S2.card) (n2 : T2 = ∅) :
    Br δ1 A1 δ2 A2 c1 c2 T1 S1' S1 T2 S2' S2 t s' s := by
  have u1 := Finset.card_le_card i1
  have u2 := Finset.card_le_card j1
  have u3 := Finset.card_le_card i2
  have u4 := Finset.card_le_card j2
  have n2' : T2.card = 0 := by simp [n2]
  by_cases C1 : 2 ≤ S1'.card ∧ 3 ≤ S1.card
  · exact P1 h1 h2 d2 i1 j1 k1 t s' s c1 c2 (by omega) C1.1 C1.2
  rcases Nat.eq_zero_or_pos S2'.card with m2 | m2
  · exact P3 h1 h2 d1 d2 i1 j1 k1 k2 t s' s c1 c2 (by omega) n2 (Finset.card_eq_zero.mp m2)
      (by omega) (by omega)
  by_cases l2 : 2 ≤ S2.card
  · exact P2 h1 h2 d1 d2 i1 j1 k1 j2 k2 t s' s c1 c2 (by omega) n2 m2 l2
  by_cases l1 : S1.card = 2
  · exact P4 h1 h2 d1 d2 i1 j1 k1 i2 j2 k2 t s' s c1 c2 dd n0 m0 l1 (by omega)
  · exact P5 h1 h2 d1 d2 i1 j1 k1 i2 j2 k2 t s' s c1 c2 dd n0 (by omega) (by omega) (by omega)

/-- both `T1`, `T2` nonempty, `S1'` a singleton -/
lemma branch_one (dd : Disjoint δ1 δ2) (n1 : 1 ≤ T1.card) (n2 : 1 ≤ T2.card)
    (l0 : 3 ≤ S1.card + S2.card) (m1 : S1'.card = 1) :
    Br δ1 A1 δ2 A2 c1 c2 T1 S1' S1 T2 S2' S2 t s' s := by
  have u2 := Finset.card_le_card j1
  have u3 := Finset.card_le_card i2
  have u4 := Finset.card_le_card j2
  by_cases C1 : 2 ≤ S2'.card ∧ 3 ≤ S2.card
  · exact (P1 h2 h1 d1 i2 j2 k2 t s' s c2 c1 n2 C1.1 C1.2).symm
  by_cases m2 : S2'.card = 1
  · by_cases l1 : 2 ≤ S1.card
    · exact P5 h1 h2 d1 d2 i1 j1 k1 i2 j2 k2 t s' s c1 c2 dd (by omega) m1 m2 l1
    · exact (P5 h2 h1 d2 d1 i2 j2 k2 i1 j1 k1 t s' s c2 c1 dd.symm (by omega) m2 m1
        (by omega)).symm
  have m2' : S2' = S2 := Finset.eq_of_subset_of_card_le j2 (by omega)
  by_cases l1 : 2 ≤ S1.card
  · exact P6 h1 h2 d1 d2 i1 j1 k1 i2 j2 k2 t s' s c1 c2 n1 m1 l1 n2 (by omega) m2'
  · exact (P4 h2 h1 d2 d1 i2 j2 k2 i1 j1 k1 t s' s c2 c1 dd.symm (by omega) (by omega)
      (by omega) (by omega)).symm

/-- The branching step when both subtrees have at least three free edges. -/
lemma branch_nn (dd : Disjoint δ1 δ2) (n0 : 1 ≤ T1.card + T2.card)
    (m0 : 2 ≤ S1'.card + S2'.card) (l0 : 3 ≤ S1.card + S2.card) :
    Br δ1 A1 δ2 A2 c1 c2 T1 S1' S1 T2 S2' S2 t s' s := by
  have u1 := Finset.card_le_card i1
  have u2 := Finset.card_le_card j1
  have u3 := Finset.card_le_card i2
  have u4 := Finset.card_le_card j2
  rcases Nat.eq_zero_or_pos T2.card with n2 | n2
  · exact branch_zero h1 h2 d1 d2 i1 j1 k1 i2 j2 k2 t s' s c1 c2 dd n0 m0 l0
      (Finset.card_eq_zero.mp n2)
  rcases Nat.eq_zero_or_pos T1.card with n1 | n1
  · exact (branch_zero h2 h1 d2 d1 i2 j2 k2 i1 j1 k1 t s' s c2 c1 dd.symm (by omega) (by omega)
      (by omega) (Finset.card_eq_zero.mp n1)).symm
  by_cases m1 : S1'.card = 1
  · exact branch_one h1 h2 d1 d2 i1 j1 k1 i2 j2 k2 t s' s c1 c2 dd n1 n2 l0 m1
  by_cases m2 : S2'.card = 1
  · exact (branch_one h2 h1 d2 d1 i2 j2 k2 i1 j1 k1 t s' s c2 c1 dd.symm n2 n1 (by omega)
      m2).symm
  by_cases l1 : 3 ≤ S1.card
  · exact P1 h1 h2 d2 i1 j1 k1 t s' s c1 c2 n1 (by omega) l1
  by_cases l2 : 3 ≤ S2.card
  · exact (P1 h2 h1 d1 i2 j2 k2 t s' s c2 c1 n2 (by omega) l2).symm
  exact P7 h1 h2 d1 d2 i1 j1 k1 i2 j2 k2 t s' s c1 c2 n1
    (Finset.eq_of_subset_of_card_le j1 (by omega)) (by omega) n2
    (Finset.eq_of_subset_of_card_le j2 (by omega)) (by omega)

end nn

section leaf
variable {δ1 δ2 : Finset E} {A1 A2 : Finset E → Prop} (h1 : H δ1 A1) (h2 : ∀ y ⊆ δ2, A2 y)
  (d1 : 3 ≤ δ1.card) (d2 : δ2.card = 2) {T1 S1' S1 T2 S2' S2 : Finset E}
  (i1 : T1 ⊆ S1') (j1 : S1' ⊆ S1) (k1 : S1 ⊆ δ1) (i2 : T2 ⊆ S2') (j2 : S2' ⊆ S2) (k2 : S2 ⊆ δ2)
  (t s' s c1 : ZMod 5)

lemma leaf_two {y δ : Finset E} (d : δ.card = 2) {a : ZMod 5} (p3 : a ≠ 3)
    (p4 : a ≠ 4) : L a (1 + n y δ) := by
  apply L_two p3 p4
  unfold n
  have : (y ∩ δ).card ≤ 2 := (Finset.card_le_card Finset.inter_subset_right).trans d.le
  interval_cases (y ∩ δ).card <;> decide

lemma L_a1 : ∀ {a : ZMod 5}, a ≠ 4 → L a (1 + 0) ∧ L a (1 + 1) := by decide

lemma leaf_one {y δ : Finset E} (d : (y ∩ δ).card ≤ 1) {a : ZMod 5}
    (p4 : a ≠ 4) : L a (1 + n y δ) := by
  unfold n
  interval_cases (y ∩ δ).card
  · simpa using (L_a1 p4).1
  · simpa using (L_a1 p4).2

include h1 h2 d1 d2 i1 j1 k1 i2 j2 k2

/-- one coordinate on the big side, two on the leaf side -/
lemma Q4 (dd : Disjoint δ1 δ2) (n0 : 1 ≤ T1.card + T2.card) (m0 : 2 ≤ S1'.card + S2'.card)
    (l1 : S1.card = 1) (l2 : S2.card = 2) :
    Br δ1 A1 δ2 A2 c1 1 T1 S1' S1 T2 S2' S2 t s' s := by
  have D : ∀ U V, U ⊆ S1 → V ⊆ S2 → Disjoint U V := fun U V a b =>
    dd.mono (a.trans k1) (b.trans k2)
  have e1 := D T1 T2 (i1.trans j1) (i2.trans j2)
  have e2 := D S1' S2' j1 j2
  have e3 := D S1 S2 subset_rfl subset_rfl
  obtain ⟨z, -, -, r1, r2, r3⟩ := full3 (Finset.union_subset_union i1 i2)
    (Finset.union_subset_union j1 j2) (by rwa [Finset.card_union_of_disjoint e1])
    (by rwa [Finset.card_union_of_disjoint e2])
    (by rw [Finset.card_union_of_disjoint e3]; omega) t s' s
  rw [n_union_right _ e1] at r1
  rw [n_union_right _ e2] at r2
  rw [n_union_right _ e3] at r3
  obtain ⟨f, rfl⟩ := Finset.card_eq_one.mp l1
  obtain ⟨x, hx, a1, p1, p2, p3⟩ := fix1 h1 (S' := δ1) (S := δ1)
    (k1 (Finset.mem_singleton_self _)) subset_rfl subset_rfl (by omega) d1 z (3 - c1) (4 - c1)
  have q1 : (z ∩ S2) ∩ S2 = z ∩ S2 := by simp
  refine ⟨x, hx, z ∩ S2, Finset.inter_subset_right.trans k2, a1,
    h2 _ (Finset.inter_subset_right.trans k2), leaf_two d2 (ne2 p2) (ne2 p3), ?_, ?_, ?_⟩
  · rwa [n_congr p1 (i1.trans j1), n_congr q1 (i2.trans j2)]
  · rwa [n_congr p1 j1, n_congr q1 j2]
  · rwa [n_congr p1 subset_rfl, n_congr q1 subset_rfl]

lemma leaf_zero (dd : Disjoint δ1 δ2) (n0 : 1 ≤ T1.card + T2.card)
    (m0 : 2 ≤ S1'.card + S2'.card) (l0 : 3 ≤ S1.card + S2.card) (n1 : T1 = ∅) :
    Br δ1 A1 δ2 A2 c1 1 T1 S1' S1 T2 S2' S2 t s' s := by
  have u2 := Finset.card_le_card j1
  have u4 := Finset.card_le_card j2
  have u5 := Finset.card_le_card k2
  by_cases l1 : S1.card = 1
  · exact Q4 h1 h2 d1 d2 i1 j1 k1 i2 j2 k2 t s' s c1 dd n0 m0 l1 (by omega)
  subst n1
  simp only [Finset.card_empty, zero_add] at n0
  rcases Nat.eq_zero_or_pos S1'.card with m1 | m1
  · obtain ⟨y, hy, r1, r2⟩ := full2 i2 n0 (by omega) t s'
    obtain ⟨x, hx, a1, p1, p2, p3⟩ := h1 S1 δ1 δ1 k1 subset_rfl subset_rfl (by omega) (by omega)
      d1 (s - n y S2) (3 - c1) (4 - c1)
    have hy2 := hy.trans (j2.trans k2)
    refine ⟨x, hx, y, hy2, a1, h2 _ hy2, leaf_two d2 (ne2 p2) (ne2 p3), ?_, ?_, ne1 p1⟩
    · simpa [n_empty_right] using r1
    · rw [Finset.card_eq_zero.mp m1]; simpa [n_empty_right] using r2
  · obtain ⟨g, hg⟩ := Finset.card_pos.mp n0
    have hg2 : g ∈ δ2 := k2 (j2 (i2 hg))
    have hy : ∃ y ⊆ δ2, (y ∩ δ2).card ≤ 1 ∧ n y T2 ≠ t := by
      by_cases ht : t = 0
      · refine ⟨{g}, by simpa using hg2, (Finset.card_le_card Finset.inter_subset_left).trans
          (by simp), ?_⟩
        rw [ht, n, Finset.singleton_inter_of_mem hg]; simp; decide
      · exact ⟨∅, by simp, by simp, by simpa [n_empty_left] using Ne.symm ht⟩
    obtain ⟨y, hy, cy, r1⟩ := hy
    obtain ⟨x, hx, a1, p1, p2, p3⟩ := h1 S1' S1 δ1 j1 k1 subset_rfl m1 (by omega)
      d1 (s' - n y S2') (s - n y S2) (4 - c1)
    exact ⟨x, hx, y, hy, a1, h2 _ hy, leaf_one cy (ne2 p3), by simpa [n_empty_right] using r1,
      ne1 p1, ne1 p2⟩

/-- The branching step when the second subtree is a single vertex. -/
lemma branch_nl (dd : Disjoint δ1 δ2) (n0 : 1 ≤ T1.card + T2.card)
    (m0 : 2 ≤ S1'.card + S2'.card) (l0 : 3 ≤ S1.card + S2.card) :
    Br δ1 A1 δ2 A2 c1 1 T1 S1' S1 T2 S2' S2 t s' s := by
  have u1 := Finset.card_le_card i1
  have u2 := Finset.card_le_card j1
  have u3 := Finset.card_le_card i2
  have u4 := Finset.card_le_card j2
  have u5 := Finset.card_le_card k2
  rcases Nat.eq_zero_or_pos T1.card with n1 | n1
  · exact leaf_zero h1 h2 d1 d2 i1 j1 k1 i2 j2 k2 t s' s c1 dd n0 m0 l0
      (Finset.card_eq_zero.mp n1)
  by_cases l1 : S1.card = 1
  · exact Q4 h1 h2 d1 d2 i1 j1 k1 i2 j2 k2 t s' s c1 dd n0 m0 l1 (by omega)
  by_cases C1 : 2 ≤ S1'.card ∧ 3 ≤ S1.card
  · obtain ⟨x, hx, a1, p1, p2, p3⟩ := h1 T1 S1' S1 i1 j1 k1 n1 C1.1 C1.2 t s' s
    exact ⟨x, hx, ∅, by simp, a1, h2 _ (by simp), by rw [n_empty_left]; unfold L; simp,
      by simpa [n_empty_left] using p1, by simpa [n_empty_left] using p2,
      by simpa [n_empty_left] using p3⟩
  by_cases m1 : 2 ≤ S1'.card
  · have l1' : S1.card = 2 := by omega
    have m1' : S1' = S1 := Finset.eq_of_subset_of_card_le j1 (by omega)
    subst m1'
    by_cases l2 : S2.card = 1
    · have D : ∀ U V, U ⊆ S1' → V ⊆ S2 → Disjoint U V := fun U V a b =>
        dd.mono (a.trans k1) (b.trans k2)
      have e1 := D T1 T2 i1 (i2.trans j2)
      have e2 := D S1' S2' subset_rfl j2
      have e3 := D S1' S2 subset_rfl subset_rfl
      obtain ⟨z, -, -, r1, r2, r3⟩ := full3 (Finset.union_subset_union i1 i2)
        (Finset.union_subset_union j1 j2) (by rwa [Finset.card_union_of_disjoint e1])
        (by rwa [Finset.card_union_of_disjoint e2])
        (by rw [Finset.card_union_of_disjoint e3]; omega) t s' s
      rw [n_union_right _ e1] at r1
      rw [n_union_right _ e2] at r2
      rw [n_union_right _ e3] at r3
      obtain ⟨x, hx, a1, p1, p2⟩ := fix2 h1 l1' k1 subset_rfl d1 z (4 - c1)
      have q1 : (z ∩ S2) ∩ S2 = z ∩ S2 := by simp
      refine ⟨x, hx, z ∩ S2, Finset.inter_subset_right.trans k2, a1,
        h2 _ (Finset.inter_subset_right.trans k2), leaf_one ?_ (ne2 p2), ?_, ?_, ?_⟩
      · exact (Finset.card_le_card (Finset.inter_subset_left.trans
          Finset.inter_subset_right)).trans l2.le
      · rwa [n_congr p1 i1, n_congr q1 (i2.trans j2)]
      · rwa [n_congr p1 j1, n_congr q1 j2]
      · rwa [n_congr p1 subset_rfl, n_congr q1 subset_rfl]
    · have l2' : S2.card = 2 := by omega
      obtain ⟨f, f', hf, rfl⟩ := Finset.card_eq_two.mp l1'
      obtain ⟨g, g', hg, rfl⟩ := Finset.card_eq_two.mp l2'
      have hδ : δ2 = {g, g'} := (Finset.eq_of_subset_of_card_le k2 (by omega)).symm
      obtain ⟨i, hi⟩ := goodH h1 d1 hf (k1 (by simp)) (k1 (by simp)) c1
      obtain ⟨b, b', e, e', hor, r1, r2, r3⟩ := fin8 i _ _ (decide (g ∈ T2)) (decide (g' ∈ T2))
        (decide (g ∈ S2')) (decide (g' ∈ S2')) (some_mem i1 n1)
        (by by_cases a : g ∈ T2 <;> simp [a]; exact i2 a)
        (by by_cases a : g' ∈ T2 <;> simp [a]; exact i2 a) t s' s
      have hp : pat g g' e e' ⊆ {g, g'} := by
        unfold pat; intro a; cases e <;> cases e' <;> simp <;> tauto
      have fin : ∀ x : Finset E, decide (f ∈ x) = b → decide (f' ∈ x) = b' →
          n x T1 + n (pat g g' e e') T2 ≠ t ∧ n x {f, f'} + n (pat g g' e e') S2' ≠ s' ∧
          n x {f, f'} + n (pat g g' e e') {g, g'} ≠ s := by
        intro x hb hb'
        refine ⟨?_, ?_, ?_⟩
        · rw [n_sub_pair _ hf i1, n_sub_pair _ hg (i2.trans j2), pat_fst hg, pat_snd hg, hb, hb']
          exact r1
        · rw [n_pair _ hf, n_sub_pair _ hg j2, pat_fst hg, pat_snd hg, ← v_eq x, ← v_eq x, hb,
            hb']
          exact r2
        · rw [n_pair _ hf, n_pair _ hg, ← v_eq (pat g g' e e'),
            ← v_eq (pat g g' e e'), pat_fst hg, pat_snd hg, ← v_eq x, ← v_eq x, hb, hb']
          exact r3
      rw [Bool.or_eq_true] at hor
      rcases hor with hb | he
      · obtain ⟨x, hx, a1, p1, p2, q1, q2⟩ := hi b b' hb
        obtain ⟨r1, r2, r3⟩ := fin x q1 q2
        exact ⟨x, hx, _, hp.trans k2, a1, h2 _ (hp.trans k2), leaf_two d2 p1 p2, r1, r2, r3⟩
      · obtain ⟨x, hx, a1, p1, p2⟩ := fix2 h1 l1' k1 subset_rfl d1 (pat f f' b b') (4 - c1)
        have q0 : ∀ a ∈ ({f, f'} : Finset E), decide (a ∈ x) = decide (a ∈ pat f f' b b') := by
          intro a ha
          have := congrArg (a ∈ ·) p1
          simp only [Finset.mem_inter, ha, and_true] at this
          simp only [this]
        obtain ⟨r1, r2, r3⟩ := fin x (by rw [q0 f (by simp), pat_fst hf])
          (by rw [q0 f' (by simp), pat_snd hf])
        refine ⟨x, hx, _, hp.trans k2, a1, h2 _ (hp.trans k2), leaf_one ?_ (ne2 p2), r1, r2, r3⟩
        refine (Finset.card_le_card Finset.inter_subset_left).trans ?_
        unfold pat; cases e <;> cases e' <;> simp at he ⊢
  · have hS1 : S1'.card = 1 := by omega
    have hT : T1 = S1' := Finset.eq_of_subset_of_card_le i1 (by omega)
    subst hT
    obtain ⟨f, rfl⟩ := Finset.card_eq_one.mp hS1
    obtain ⟨g, hg⟩ := Finset.card_pos.mp (by omega : 0 < S2'.card)
    have hfδ : f ∈ δ1 := k1 (j1 (Finset.mem_singleton_self _))
    have hgδ : g ∈ δ2 := k2 (j2 hg)
    have hfg : f ≠ g := fun h => Finset.disjoint_left.mp dd hfδ (h ▸ hgδ)
    have e1 : Disjoint ({f} : Finset E) (T2 ∩ {g}) := by
      rw [Finset.disjoint_left]; simp only [Finset.mem_singleton, Finset.mem_inter]
      rintro a rfl ⟨-, h⟩; exact hfg h
    have e2 : Disjoint ({f} : Finset E) {g} := by simpa using hfg
    obtain ⟨z, -, r1, r2⟩ := full2 (T := {f} ∪ (T2 ∩ {g})) (S := {f} ∪ {g})
      (Finset.union_subset_union subset_rfl Finset.inter_subset_right)
      (by rw [Finset.card_union_of_disjoint e1]; simp)
      (by rw [Finset.card_union_of_disjoint e2]; simp) t s'
    rw [n_union_right _ e1] at r1
    rw [n_union_right _ e2] at r2
    have hz : z ∩ {g} ⊆ δ2 := Finset.inter_subset_right.trans (by simpa using hgδ)
    obtain ⟨x, hx, a1, p1, p2, p3⟩ := fix1 h1 (j1 (Finset.mem_singleton_self _)) k1 subset_rfl
      (by omega) d1 z (s - n (z ∩ {g}) S2) (4 - c1)
    have a1' : ∀ U : Finset E, n (z ∩ {g}) U = n z (U ∩ {g}) := by
      intro U; unfold n; congr 2
      ext a; simp only [Finset.mem_inter]; tauto
    refine ⟨x, hx, z ∩ {g}, hz, a1, h2 _ hz, leaf_one ?_ (ne2 p3), ?_, ?_, ne1 p2⟩
    · exact (Finset.card_le_card (Finset.inter_subset_left.trans
          Finset.inter_subset_right)).trans (by simp)
    · rwa [n_congr p1 subset_rfl, a1']
    · rw [n_congr p1 subset_rfl, a1', Finset.inter_singleton_of_mem hg]; exact r2

end leaf

lemma L_ll : ∀ i j : Fin 3, (i : ℕ) + j ≤ 3 → L (1 + ((i : ℕ) : ZMod 5)) (1 + ((j : ℕ) : ZMod 5)) := by
  decide

/-- The branching step when both subtrees are single vertices. -/
lemma branch_ll {δ1 δ2 : Finset E} {A1 A2 : Finset E → Prop} (h1 : ∀ y ⊆ δ1, A1 y)
    (h2 : ∀ y ⊆ δ2, A2 y) (d1 : δ1.card = 2) (d2 : δ2.card = 2) {T1 S1' S1 T2 S2' S2 : Finset E}
    (i1 : T1 ⊆ S1') (j1 : S1' ⊆ S1) (k1 : S1 ⊆ δ1) (i2 : T2 ⊆ S2') (j2 : S2' ⊆ S2) (k2 : S2 ⊆ δ2)
    (t s' s : ZMod 5) (dd : Disjoint δ1 δ2) (n0 : 1 ≤ T1.card + T2.card)
    (m0 : 2 ≤ S1'.card + S2'.card) (l0 : 3 ≤ S1.card + S2.card) :
    Br δ1 A1 δ2 A2 1 1 T1 S1' S1 T2 S2' S2 t s' s := by
  have D : ∀ U V, U ⊆ S1 → V ⊆ S2 → Disjoint U V := fun U V a b =>
    dd.mono (a.trans k1) (b.trans k2)
  have e1 := D T1 T2 (i1.trans j1) (i2.trans j2)
  have e2 := D S1' S2' j1 j2
  have e3 := D S1 S2 subset_rfl subset_rfl
  obtain ⟨z, -, cz, r1, r2, r3⟩ := full3 (Finset.union_subset_union i1 i2)
    (Finset.union_subset_union j1 j2) (by rwa [Finset.card_union_of_disjoint e1])
    (by rwa [Finset.card_union_of_disjoint e2])
    (by rwa [Finset.card_union_of_disjoint e3]) t s' s
  rw [n_union_right _ e1] at r1
  rw [n_union_right _ e2] at r2
  rw [n_union_right _ e3] at r3
  have p1 : (z ∩ δ1) ∩ δ1 = z ∩ δ1 := by simp
  have p2 : (z ∩ δ2) ∩ δ2 = z ∩ δ2 := by simp
  refine ⟨z ∩ δ1, Finset.inter_subset_right, z ∩ δ2, Finset.inter_subset_right,
    h1 _ Finset.inter_subset_right, h2 _ Finset.inter_subset_right, ?_, ?_, ?_, ?_⟩
  · have c1 : (z ∩ δ1).card ≤ 2 := (Finset.card_le_card Finset.inter_subset_right).trans d1.le
    have c2 : (z ∩ δ2).card ≤ 2 := (Finset.card_le_card Finset.inter_subset_right).trans d2.le
    have c3 : (z ∩ δ1).card + (z ∩ δ2).card ≤ 3 := by
      rw [← Finset.card_union_of_disjoint
        (dd.mono Finset.inter_subset_right Finset.inter_subset_right)]
      exact (Finset.card_le_card (Finset.union_subset Finset.inter_subset_left
        Finset.inter_subset_left)).trans cz
    have := L_ll ⟨(z ∩ δ1).card, by omega⟩ ⟨(z ∩ δ2).card, by omega⟩ c3
    unfold n; rw [p1, p2]; exact this
  · rwa [n_congr p1 (i1.trans (j1.trans k1)), n_congr p2 (i2.trans (j2.trans k2))]
  · rwa [n_congr p1 (j1.trans k1), n_congr p2 (j2.trans k2)]
  · rwa [n_congr p1 k1, n_congr p2 k2]

end Comb

section Pieces
variable {V : Type*} [DecidableEq V] {G : SimpleGraph V}

/-- `F` is the edge set of a connected subgraph of `G`. -/
def Conn (G : SimpleGraph V) (F : Finset (Sym2 V)) : Prop :=
  ∃ K : G.Subgraph, K.Connected ∧ K.edgeSet = (F : Set (Sym2 V))

lemma Conn.union {F F' : Finset (Sym2 V)} (h : Conn G F) (h' : Conn G F') {u : V}
    {e e' : Sym2 V} (he : e ∈ F) (hu : u ∈ e) (he' : e' ∈ F') (hu' : u ∈ e') :
    Conn G (F ∪ F') := by
  obtain ⟨K, hK, eK⟩ := h
  obtain ⟨K', hK', eK'⟩ := h'
  refine ⟨K ⊔ K', SimpleGraph.Subgraph.connected_sup hK.preconnected hK'.preconnected ⟨u, ?_, ?_⟩, ?_⟩
  · exact K.mem_verts_of_mem_edge (e := e) (by rw [eK]; exact_mod_cast he) hu
  · exact K'.mem_verts_of_mem_edge (e := e') (by rw [eK']; exact_mod_cast he') hu'
  · rw [SimpleGraph.Subgraph.edgeSet_sup, eK, eK']; push_cast; rfl

omit [DecidableEq V] in
lemma Conn.single {e : Sym2 V} (he : e ∈ G.edgeSet) : Conn G {e} := by
  induction e with
  | _ a b =>
    have he' : G.Adj a b := he
    exact ⟨G.subgraphOfAdj he', SimpleGraph.Subgraph.subgraphOfAdj_connected he', by
      rw [SimpleGraph.edgeSet_subgraphOfAdj]; simp⟩

/-- `M` can be partitioned into connected pieces with exactly 5 edges. -/
inductive Tiled (G : SimpleGraph V) : Finset (Sym2 V) → Prop
  | nil : Tiled G ∅
  | cons {R M : Finset (Sym2 V)} : Conn G R → R.card = 5 → Disjoint R M → Tiled G M →
      Tiled G (R ∪ M)

lemma Tiled.union {M M' : Finset (Sym2 V)} (h : Tiled G M) (h' : Tiled G M')
    (d : Disjoint M M') : Tiled G (M ∪ M') := by
  induction h with
  | nil => simpa using h'
  | @cons R M c r dd _ ih =>
    rw [Finset.disjoint_union_left] at d
    rw [Finset.union_assoc]
    exact Tiled.cons c r (Finset.disjoint_union_right.mpr ⟨dd, d.1⟩) (ih d.2)

lemma Tiled.card {M : Finset (Sym2 V)} (h : Tiled G M) : 5 ∣ M.card := by
  induction h with
  | nil => simp
  | @cons R M c r dd _ ih => rw [Finset.card_union_of_disjoint dd]; omega

/-- `F` can be partitioned into connected pieces with exactly 5 edges and one connected piece with
at most 5 edges that contains `p`. -/
def PT (G : SimpleGraph V) (F : Finset (Sym2 V)) (p : Sym2 V) : Prop :=
  ∃ R M, F = R ∪ M ∧ Disjoint R M ∧ p ∈ R ∧ R.card ≤ 5 ∧ Conn G R ∧ Tiled G M

/-- Enlarging a rooted piece at a vertex `u` by at most one edge there and then passing to `p`. -/
lemma PT.step {F X : Finset (Sym2 V)} {e1 e2 p : Sym2 V} {u : V} (h : PT G F e1)
    (u1 : u ∈ e1) (u2 : u ∈ e2) (up : u ∈ p) (hp : p ∈ G.edgeSet) (h2 : e2 ∈ G.edgeSet)
    (hX : X = ∅ ∨ X = {e2}) (d : Disjoint F X) (pF : p ∉ F) (pX : p ∉ X) :
    PT G (insert p (F ∪ X)) p := by
  obtain ⟨R, M, rfl, dRM, e1R, cR, connR, tM⟩ := h
  rw [Finset.disjoint_union_left] at d
  simp only [Finset.mem_union, not_or] at pF
  have cp := Conn.single (G := G) hp
  have cX : X.card ≤ 1 := by rcases hX with rfl | rfl <;> simp
  by_cases c : R.card + X.card ≤ 4
  · refine ⟨insert p (R ∪ X), M, ?_, ?_, by simp, ?_, ?_, tM⟩
    · ext a; simp only [Finset.mem_insert, Finset.mem_union]; grind
    · rw [Finset.disjoint_insert_left, Finset.disjoint_union_left]
      exact ⟨pF.2, dRM, d.2.symm⟩
    · have := Finset.card_insert_le p (R ∪ X)
      have := Finset.card_union_le R X
      omega
    · rw [Finset.insert_eq]
      refine cp.union (u := u) (e' := e1) ?_ (by simp) up (by simp [e1R]) u1
      rcases hX with rfl | rfl
      · simpa using connR
      · exact connR.union (Conn.single h2) e1R u1 (by simp) u2
  · by_cases c5 : R.card = 5
    · refine ⟨insert p X, R ∪ M, ?_, ?_, by simp, ?_, ?_, Tiled.cons connR c5 dRM tM⟩
      · ext a; simp only [Finset.mem_insert, Finset.mem_union]; grind
      · rw [Finset.disjoint_insert_left, Finset.disjoint_union_right]
        exact ⟨by simp [pF], d.1.symm, d.2.symm⟩
      · have := Finset.card_insert_le p X
        omega
      · rcases hX with rfl | rfl
        · simpa using cp
        · rw [Finset.insert_eq]; exact cp.union (Conn.single h2) (by simp) up (by simp) u2
    · have hX' : X = {e2} := by
        rcases hX with rfl | rfl
        · simp at c; omega
        · rfl
      subst hX'
      have c5' : (R ∪ {e2}).card = 5 := by
        rw [Finset.card_union_of_disjoint d.1]; simp at c ⊢; omega
      refine ⟨{p}, (R ∪ {e2}) ∪ M, ?_, ?_, by simp, by simp, cp, Tiled.cons
        (connR.union (Conn.single h2) e1R u1 (by simp) u2) c5' ?_ tM⟩
      · ext a; simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_singleton]; grind
      · rw [Finset.disjoint_singleton_left]
        simp only [Finset.mem_union, not_or]; exact ⟨⟨pF.1, pX⟩, pF.2⟩
      · rw [Finset.disjoint_union_left]; exact ⟨dRM, d.2.symm⟩

/-- Joining two rooted pieces at a branching vertex `u`. -/
lemma PT.branch {F1 F2 : Finset (Sym2 V)} {e1 e2 p : Sym2 V} {u : V} (h1 : PT G F1 e1)
    (h2 : PT G F2 e2) (u1 : u ∈ e1) (u2 : u ∈ e2) (up : u ∈ p) (hp : p ∈ G.edgeSet)
    (d : Disjoint F1 F2) (p1 : p ∉ F1) (p2 : p ∉ F2)
    (l : ∀ a b, 1 ≤ a → a ≤ 5 → 1 ≤ b → b ≤ 5 → a % 5 = F1.card % 5 → b % 5 = F2.card % 5 →
      a = 5 ∨ b = 5 ∨ a + b ≤ 5) :
    PT G (insert p (F1 ∪ F2)) p := by
  obtain ⟨R1, M1, rfl, d1, r1, c1, conn1, t1⟩ := h1
  obtain ⟨R2, M2, rfl, d2, r2, c2, conn2, t2⟩ := h2
  simp only [Finset.disjoint_union_left, Finset.disjoint_union_right] at d
  simp only [Finset.mem_union, not_or] at p1 p2
  obtain ⟨⟨dRR, dMR'⟩, dRM', dMM⟩ := d
  have dRM : Disjoint R1 M2 := by assumption
  have dMR : Disjoint M1 R2 := by assumption
  have cp := Conn.single (G := G) hp
  have tt := t1.union t2 dMM
  have l' := l R1.card R2.card (Finset.card_pos.mpr ⟨_, r1⟩) c1 (Finset.card_pos.mpr ⟨_, r2⟩) c2
    (by rw [Finset.card_union_of_disjoint d1]; have := t1.card; omega)
    (by rw [Finset.card_union_of_disjoint d2]; have := t2.card; omega)
  have cc := conn1.union conn2 r1 u1 r2 u2
  by_cases c51 : R1.card = 5
  · by_cases c52 : R2.card = 5
    · refine ⟨{p}, R1 ∪ (R2 ∪ (M1 ∪ M2)), ?_, ?_, by simp, by simp, cp,
        Tiled.cons conn1 c51 ?_ (Tiled.cons conn2 c52 ?_ tt)⟩
      · ext a; simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_singleton]; grind
      · rw [Finset.disjoint_singleton_left]
        simp only [Finset.mem_union, not_or]; grind
      · simp only [Finset.disjoint_union_right]; exact ⟨dRR, d1, dRM⟩
      · simp only [Finset.disjoint_union_right]; exact ⟨dMR.symm, d2⟩
    · refine ⟨insert p R2, R1 ∪ (M1 ∪ M2), ?_, ?_, by simp, ?_, ?_, Tiled.cons conn1 c51 ?_ tt⟩
      · ext a; simp only [Finset.mem_insert, Finset.mem_union]; grind
      · rw [Finset.disjoint_insert_left]
        simp only [Finset.mem_union, not_or, Finset.disjoint_union_right]
        exact ⟨⟨p1.1, p1.2, p2.2⟩, dRR.symm, dMR.symm, d2⟩
      · have := Finset.card_insert_le p R2; omega
      · rw [Finset.insert_eq]; exact cp.union conn2 (by simp) up r2 u2
      · simp only [Finset.disjoint_union_right]; exact ⟨d1, dRM⟩
  · by_cases c52 : R2.card = 5
    · refine ⟨insert p R1, R2 ∪ (M1 ∪ M2), ?_, ?_, by simp, ?_, ?_, Tiled.cons conn2 c52 ?_ tt⟩
      · ext a; simp only [Finset.mem_insert, Finset.mem_union]; grind
      · rw [Finset.disjoint_insert_left]
        simp only [Finset.mem_union, not_or, Finset.disjoint_union_right]
        exact ⟨⟨p2.1, p1.2, p2.2⟩, dRR, d1, dRM⟩
      · have := Finset.card_insert_le p R1; omega
      · rw [Finset.insert_eq]; exact cp.union conn1 (by simp) up r1 u1
      · simp only [Finset.disjoint_union_right]; exact ⟨dMR.symm, d2⟩
    · have hd : Disjoint (R1 ∪ R2) (M1 ∪ M2) := by
        simp only [Finset.disjoint_union_right, Finset.disjoint_union_left]
        exact ⟨⟨d1, dMR.symm⟩, dRM, d2⟩
      have hc := Finset.card_union_of_disjoint dRR
      by_cases c5 : R1.card + R2.card = 5
      · refine ⟨{p}, (R1 ∪ R2) ∪ (M1 ∪ M2), ?_, ?_, by simp, by simp, cp,
          Tiled.cons cc (by omega) hd tt⟩
        · ext a; simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_singleton]; grind
        · rw [Finset.disjoint_singleton_left]
          simp only [Finset.mem_union, not_or]; grind
      · refine ⟨insert p (R1 ∪ R2), M1 ∪ M2, ?_, ?_, by simp, ?_, ?_, tt⟩
        · ext a; simp only [Finset.mem_insert, Finset.mem_union]; grind
        · rw [Finset.disjoint_insert_left]
          simp only [Finset.mem_union, not_or]; exact ⟨⟨p1.2, p2.2⟩, hd⟩
        · have := Finset.card_insert_le p (R1 ∪ R2); omega
        · rw [Finset.insert_eq]
          exact cp.union cc (by simp) up (Finset.mem_union_left _ r1) u1

/-- An `s`-partition of `G` in the sense of Jünger, Reinelt and Pulleyblank: connected subgraphs
`P 0, ..., P (k-1)` of `G` with pairwise disjoint edge sets that cover all edges of `G`, all with
exactly `s` edges except possibly the last one, which has between `1` and `s` edges. -/
def IsSPartition (G : SimpleGraph V) (s : ℕ) {k : ℕ} (P : Fin k → G.Subgraph) : Prop :=
  (∀ i, (P i).Connected) ∧
  (∀ i j, i ≠ j → Disjoint (P i).edgeSet (P j).edgeSet) ∧
  (⋃ i, (P i).edgeSet) = G.edgeSet ∧
  (∀ i, 1 ≤ (P i).edgeSet.ncard ∧ (P i).edgeSet.ncard ≤ s) ∧
  (∀ i : Fin k, (i : ℕ) + 1 < k → (P i).edgeSet.ncard = s)

/-- `G` has an `s`-partition. -/
def HasSPartition (G : SimpleGraph V) (s : ℕ) : Prop :=
  ∃ (k : ℕ) (P : Fin k → G.Subgraph), IsSPartition G s P

lemma exists_parts {M : Finset (Sym2 V)} (h : Tiled G M) {R : Finset (Sym2 V)} (hR : Conn G R)
    (c1 : 1 ≤ R.card) (c5 : R.card ≤ 5) (d : Disjoint M R) :
    ∃ (k : ℕ) (P : Fin (k + 1) → G.Subgraph), (∀ i, (P i).Connected) ∧
      (∀ i j, i ≠ j → Disjoint (P i).edgeSet (P j).edgeSet) ∧
      (⋃ i, (P i).edgeSet) = ((M ∪ R : Finset (Sym2 V)) : Set (Sym2 V)) ∧
      (∀ i, 1 ≤ (P i).edgeSet.ncard ∧ (P i).edgeSet.ncard ≤ 5) ∧
      (∀ i : Fin (k + 1), (i : ℕ) + 1 < k + 1 → (P i).edgeSet.ncard = 5) := by
  induction h with
  | nil =>
    obtain ⟨K, hK, eK⟩ := hR
    refine ⟨0, fun _ => K, fun _ => hK, fun i j hij => absurd (Fin.ext (by omega)) hij, ?_, ?_,
      fun i hi => by omega⟩
    · rw [Set.iUnion_const, eK]; simp
    · intro _; rw [eK, Set.ncard_coe_finset]; exact ⟨c1, c5⟩
  | @cons R' M c r dd _ ih =>
    rw [Finset.disjoint_union_left] at d
    obtain ⟨k, P, h1, h2, h3, h4, h5⟩ := ih d.2
    obtain ⟨K, hK, eK⟩ := c
    have cK : K.edgeSet.ncard = 5 := by rw [eK, Set.ncard_coe_finset, r]
    have dK : ∀ i, Disjoint K.edgeSet (P i).edgeSet := by
      intro i
      have : (P i).edgeSet ⊆ ((M ∪ R : Finset (Sym2 V)) : Set (Sym2 V)) := by
        rw [← h3]; exact Set.subset_iUnion (fun i => (P i).edgeSet) i
      refine Set.disjoint_of_subset_right this ?_
      rw [eK, Finset.disjoint_coe, Finset.disjoint_union_right]
      exact ⟨dd, d.1⟩
    refine ⟨k + 1, Fin.cons K P, ?_, ?_, ?_, ?_, ?_⟩
    · intro i; refine Fin.cases ?_ (fun i => ?_) i
      · simpa using hK
      · simpa using h1 i
    · intro i j
      refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
      · intro h; exact absurd rfl h
      · intro _; simpa using dK j
      · intro _; simpa using (dK i).symm
      · intro h; simpa using h2 i j (fun e => h (by rw [e]))
    · rw [Set.iUnion_fin_add_one_eq_iUnion_succ]
      have e : (fun i => (Fin.cons (α := fun _ => G.Subgraph) K P i).edgeSet) ∘ Fin.succ =
          fun i => (P i).edgeSet := by funext i; simp
      rw [e, h3]
      simp only [Fin.cons_zero]
      rw [eK]; push_cast; rw [Set.union_assoc]
    · intro i; refine Fin.cases ?_ (fun i => ?_) i
      · simp [cK]
      · simpa using h4 i
    · intro i; refine Fin.cases ?_ (fun i => ?_) i
      · intro _; simpa using cK
      · intro hi; simpa using h5 i (by simpa using hi)

end Pieces

section Graph
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The edges of `G` with both ends in `C`. -/
def ins (C : Finset V) : Finset (Sym2 V) := G.edgeFinset.filter fun e => ∀ v ∈ e, v ∈ C

/-- The edge boundary of `C`: the edges of `G` with exactly one end in `C`. -/
def bd (C : Finset V) : Finset (Sym2 V) :=
  G.edgeFinset.filter fun e => (∃ v ∈ e, v ∈ C) ∧ ∃ v ∈ e, v ∉ C

variable {G}

lemma mem_ins {C : Finset V} {a b : V} : s(a, b) ∈ ins G C ↔ G.Adj a b ∧ a ∈ C ∧ b ∈ C := by
  simp [ins]

lemma mem_bd {C : Finset V} {a b : V} :
    s(a, b) ∈ bd G C ↔ G.Adj a b ∧ ((a ∈ C ∧ b ∉ C) ∨ (a ∉ C ∧ b ∈ C)) := by
  simp only [bd, Finset.mem_filter, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet,
    Sym2.mem_iff, exists_eq_or_imp, exists_eq_left]
  tauto

variable (G) in
/-- `C` induces a connected subgraph (stated through cuts). -/
def Cn (C : Finset V) : Prop :=
  ∀ K ⊆ C, K.Nonempty → K ≠ C → ∃ a ∈ K, ∃ b ∈ C, b ∉ K ∧ G.Adj a b

variable (G) in
/-- The free boundary edges of `C` when the boundary edge `p` is reserved. -/
def dl (C : Finset V) (p : Sym2 V) : Finset (Sym2 V) := (bd G C).erase p

variable (G) in
/-- The edges inside `C`, the edge `p` and the edges in `x` can be partitioned into connected
5-edge pieces and one connected piece with at most 5 edges containing `p`. -/
def Pr (C : Finset V) (p : Sym2 V) (x : Finset (Sym2 V)) : Prop :=
  PT G (insert p (ins G C ∪ x)) p

lemma ins_disj {C : Finset V} {x : Finset (Sym2 V)} (hx : x ⊆ bd G C) : Disjoint (ins G C) x := by
  rw [Finset.disjoint_left]
  intro e he hx'
  have := hx hx'
  induction e with
  | _ a b => rw [mem_ins] at he; rw [mem_bd] at this; tauto

lemma Pr_card {C : Finset V} {p : Sym2 V} (hp : p ∈ bd G C) {x : Finset (Sym2 V)}
    (hx : x ⊆ dl G C p) : (insert p (ins G C ∪ x)).card = (ins G C).card + 1 + x.card := by
  have h1 : x ⊆ bd G C := hx.trans (Finset.erase_subset _ _)
  rw [Finset.card_insert_of_notMem, Finset.card_union_of_disjoint (ins_disj h1)]
  · omega
  · rw [Finset.mem_union, not_or]
    refine ⟨fun h => Finset.disjoint_left.mp (ins_disj (Finset.singleton_subset_iff.mpr hp)) h
      (by simp), fun h => ?_⟩
    have := hx h
    simp [dl] at this

end Graph

section Main
variable {E : Type*} [DecidableEq E]

lemma n_erase {x T : Finset E} {e : E} (h : e ∉ T) : n (x.erase e) T = n x T := by
  unfold n; congr 2; ext a; simp only [Finset.mem_inter, Finset.mem_erase]
  constructor
  · tauto
  · rintro ⟨h1, h2⟩; exact ⟨⟨fun h' => h (h' ▸ h2), h1⟩, h2⟩

lemma H_close {δ' δ : Finset E} {A' A : Finset E → Prop} {e : E} (h : H δ' A') (he : e ∉ δ)
    (hd : δ' = insert e δ) (hA : ∀ x ⊆ δ', A' x → A (x.erase e)) : H δ A := by
  intro T S' S h1 h2 h3 c1 c2 c3 t s' s
  obtain ⟨x, hx, a, q1, q2, q3⟩ := h T S' S h1 h2 (h3.trans (hd ▸ Finset.subset_insert _ _))
    c1 c2 c3 t s' s
  have k3 : e ∉ S := fun h => he (h3 h)
  have k2 : e ∉ S' := fun h => k3 (h2 h)
  have k1 : e ∉ T := fun h => k2 (h1 h)
  refine ⟨x.erase e, ?_, hA x hx a, by rwa [n_erase k1], by rwa [n_erase k2], by rwa [n_erase k3]⟩
  intro a ha
  have := hx (Finset.mem_of_mem_erase ha)
  rw [hd, Finset.mem_insert] at this
  exact this.resolve_left (Finset.ne_of_mem_erase ha)

lemma n_split {x z U δ' : Finset E} {e : E} (hx : x ⊆ δ') (he : e ∉ δ') :
    n (x ∪ (z ∩ {e})) U = n x (U.erase e) + n (z ∩ {e}) (U ∩ {e}) := by
  have hex : e ∉ x := fun h => he (hx h)
  rw [n_union_left]
  · congr 1
    · unfold n; congr 2; ext a; simp only [Finset.mem_inter, Finset.mem_erase]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨h1, fun h' => hex (h' ▸ h1), h2⟩
      · tauto
    · rw [n_inter _ _ _ Finset.inter_subset_right]
  · rw [Finset.disjoint_left]; intro a ha h
    simp only [Finset.mem_inter, Finset.mem_singleton] at h
    exact hex (h.2 ▸ ha)

lemma H_up {δ' δ : Finset E} {A' A : Finset E → Prop} {e : E} (h : H δ' A') (c : 3 ≤ δ'.card)
    (he : e ∉ δ') (hd : δ = insert e δ') (hA : ∀ x ⊆ δ', A' x → A x ∧ A (insert e x)) :
    H δ A := by
  intro T S' S h1 h2 h3 c1 c2 c3 t s' s
  have hA2 : ∀ x ⊆ δ', A' x → ∀ z : Finset E, A (x ∪ (z ∩ {e})) := by
    intro x hx a z
    by_cases hz : e ∈ z
    · rw [Finset.inter_singleton_of_mem hz, Finset.union_comm, ← Finset.insert_eq]
      exact (hA x hx a).2
    · rw [Finset.inter_singleton_of_notMem hz, Finset.union_empty]; exact (hA x hx a).1
  have hsub : ∀ x ⊆ δ', ∀ z : Finset E, x ∪ (z ∩ {e}) ⊆ δ := by
    intro x hx z a ha
    rw [hd, Finset.mem_insert]
    rcases Finset.mem_union.mp ha with ha | ha
    · exact Or.inr (hx ha)
    · exact Or.inl (by simpa using (Finset.mem_inter.mp ha).2)
  have k : ∀ U ⊆ S, U.erase e ⊆ δ' := by
    intro U hU a ha
    have := h3 (hU (Finset.mem_of_mem_erase ha))
    rw [hd, Finset.mem_insert] at this
    exact this.resolve_left (Finset.ne_of_mem_erase ha)
  have kS := k S subset_rfl
  have kS' := k S' h2
  have kT := k T (h1.trans h2)
  have g1 := Finset.erase_subset_erase e h1
  have g2 := Finset.erase_subset_erase e h2
  have cT := Finset.pred_card_le_card_erase (a := e) (s := T)
  have cS' := Finset.pred_card_le_card_erase (a := e) (s := S')
  have cS := Finset.pred_card_le_card_erase (a := e) (s := S)
  have dec : ∀ z U : Finset E, n z U = n z (U.erase e) + n (z ∩ {e}) (U ∩ {e}) := by
    intro z U
    rw [n_inter _ _ _ Finset.inter_subset_right]
    unfold n
    rw [← Nat.cast_add, ← Finset.card_union_of_disjoint]
    · congr 2; ext a
      simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_erase, Finset.mem_singleton]
      by_cases ha : a = e <;> simp [ha]
    · rw [Finset.disjoint_left]; intro a ha h
      simp only [Finset.mem_inter, Finset.mem_erase, Finset.mem_singleton] at ha h
      exact ha.2.1 h.1.2
  by_cases A3 : 3 ≤ (S.erase e).card
  · by_cases A2 : 2 ≤ (S'.erase e).card
    · by_cases A1 : 1 ≤ (T.erase e).card
      · obtain ⟨x, hx, a, q1, q2, q3⟩ := h _ _ _ g1 g2 kS A1 A2 A3 t s' s
        refine ⟨_, hsub x hx ∅, hA2 x hx a ∅, ?_, ?_, ?_⟩ <;>
          rw [n_split hx he] <;> simpa [n_empty_left] using (by assumption)
      · have hT0 : T.erase e = ∅ := Finset.card_eq_zero.mp (by omega)
        have heT : e ∈ T := by
          by_contra h
          rw [Finset.erase_eq_of_notMem h] at hT0; simp [hT0] at c1
        have hz : ∃ z : Finset E, n (z ∩ {e}) (T ∩ {e}) ≠ t := by
          rw [Finset.inter_singleton_of_mem heT]
          by_cases ht : t = 0
          · refine ⟨{e}, ?_⟩; rw [ht, n_singleton]; simp; decide
          · refine ⟨∅, ?_⟩; simpa [n_empty_left] using Ne.symm ht
        obtain ⟨z, hz⟩ := hz
        obtain ⟨x, hx, a, q1, q2, -⟩ := h _ _ δ' g2 kS subset_rfl (by omega) (by omega) c
          (s' - n (z ∩ {e}) (S' ∩ {e})) (s - n (z ∩ {e}) (S ∩ {e})) 0
        refine ⟨_, hsub x hx z, hA2 x hx a z, ?_, ?_, ?_⟩ <;> rw [n_split hx he]
        · rw [hT0, n_empty_right, zero_add]; exact hz
        · exact ne1 q1
        · exact ne1 q2
    · obtain ⟨z, -, r1, r2⟩ := full2 h1 c1 c2 t s'
      obtain ⟨f, hf⟩ := Finset.card_eq_one.mp (by omega : (S'.erase e).card = 1)
      have hfS : f ∈ S.erase e := g2 (hf ▸ Finset.mem_singleton_self f)
      obtain ⟨x, hx, a, p, q1, -⟩ := fix1 h hfS kS subset_rfl (by omega) c z
        (s - n (z ∩ {e}) (S ∩ {e})) 0
      rw [dec] at r1 r2
      refine ⟨_, hsub x hx z, hA2 x hx a z, ?_, ?_, ?_⟩ <;> rw [n_split hx he]
      · rwa [n_congr p (hf ▸ g1)]
      · rwa [n_congr p hf.le]
      · exact ne1 q1
  · obtain ⟨z, -, -, r1, r2, r3⟩ := full3 h1 h2 c1 c2 c3 t s' s
    obtain ⟨x, hx, a, p, -⟩ := fix2 h (by omega : (S.erase e).card = 2) kS subset_rfl c z 0
    rw [dec] at r1 r2 r3
    refine ⟨_, hsub x hx z, hA2 x hx a z, ?_, ?_, ?_⟩ <;> rw [n_split hx he]
    · rwa [n_congr p (g1.trans g2)]
    · rwa [n_congr p g2]
    · rwa [n_congr p subset_rfl]

lemma H_branch {δ δ1 δ2 : Finset E} {A1 A2 A : Finset E → Prop} {c1 c2 : ZMod 5}
    (hd : δ = δ1 ∪ δ2) (dd : Disjoint δ1 δ2)
    (hA : ∀ x ⊆ δ1, ∀ y ⊆ δ2, A1 x → A2 y → L (c1 + n x δ1) (c2 + n y δ2) → A (x ∪ y))
    (hB : ∀ T1 S1' S1 T2 S2' S2 : Finset E, T1 ⊆ S1' → S1' ⊆ S1 → S1 ⊆ δ1 → T2 ⊆ S2' → S2' ⊆ S2 →
      S2 ⊆ δ2 → 1 ≤ T1.card + T2.card → 2 ≤ S1'.card + S2'.card → 3 ≤ S1.card + S2.card →
      ∀ t s' s, Br δ1 A1 δ2 A2 c1 c2 T1 S1' S1 T2 S2' S2 t s' s) : H δ A := by
  intro T S' S h1 h2 h3 k1 k2 k3 t s' s
  have cd : ∀ U ⊆ S, U.card = (U ∩ δ1).card + (U ∩ δ2).card := by
    intro U hU
    rw [← Finset.card_union_of_disjoint
      (dd.mono Finset.inter_subset_right Finset.inter_subset_right),
      ← Finset.inter_union_distrib_left, ← hd, Finset.inter_eq_left.mpr (hU.trans h3)]
  obtain ⟨x, hx, y, hy, a1, a2, l, q1, q2, q3⟩ := hB (T ∩ δ1) (S' ∩ δ1) (S ∩ δ1) (T ∩ δ2)
    (S' ∩ δ2) (S ∩ δ2) (Finset.inter_subset_inter_right h1) (Finset.inter_subset_inter_right h2)
    Finset.inter_subset_right (Finset.inter_subset_inter_right h1)
    (Finset.inter_subset_inter_right h2) Finset.inter_subset_right
    (by rwa [← cd T (h1.trans h2)]) (by rwa [← cd S' h2]) (by rwa [← cd S subset_rfl]) t s' s
  have dxy : Disjoint x y := dd.mono hx hy
  refine ⟨x ∪ y, hd ▸ Finset.union_subset_union hx hy, hA x hx y hy a1 a2 l, ?_, ?_, ?_⟩ <;>
    rw [n_union_left dxy, ← n_inter x _ δ1 hx, ← n_inter y _ δ2 hy] <;> assumption

lemma H_nonempty {δ : Finset E} {A : Finset E → Prop} (h : H δ A) (c : 3 ≤ δ.card) :
    ∃ x ⊆ δ, A x := by
  obtain ⟨x, hx, a, -⟩ := h δ δ δ subset_rfl subset_rfl subset_rfl (by omega) (by omega) c 0 0 0
  exact ⟨x, hx, a⟩

lemma L_nat : ∀ a b : Fin 6, 1 ≤ a → 1 ≤ b → L ((a : ℕ) : ZMod 5) ((b : ℕ) : ZMod 5) →
    (a : ℕ) = 5 ∨ (b : ℕ) = 5 ∨ (a : ℕ) + b ≤ 5 := by decide

lemma L_use {m1 m2 : ℕ} (h : L (m1 : ZMod 5) (m2 : ZMod 5)) (a b : ℕ) (a1 : 1 ≤ a) (a5 : a ≤ 5)
    (b1 : 1 ≤ b) (b5 : b ≤ 5) (ha : a % 5 = m1 % 5) (hb : b % 5 = m2 % 5) :
    a = 5 ∨ b = 5 ∨ a + b ≤ 5 := by
  have e1 : (m1 : ZMod 5) = a := (ZMod.natCast_eq_natCast_iff' _ _ _).mpr ha.symm
  have e2 : (m2 : ZMod 5) = b := (ZMod.natCast_eq_natCast_iff' _ _ _).mpr hb.symm
  rw [e1, e2] at h
  exact L_nat ⟨a, by omega⟩ ⟨b, by omega⟩ (by rw [Fin.le_def]; simpa using a1)
    (by rw [Fin.le_def]; simpa using b1) h

end Main

section Recursion
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

omit [Fintype V] [DecidableRel G.Adj] in
lemma star {u : V} {x : Finset (Sym2 V)} (hx : ∀ e ∈ x, u ∈ e ∧ e ∈ G.edgeSet)
    (ne : x.Nonempty) : Conn G x := by
  induction ne using Finset.Nonempty.cons_induction with
  | singleton a => exact Conn.single (hx a (by simp)).2
  | cons a s ha hs ih =>
    rw [Finset.cons_eq_insert] at hx ⊢
    obtain ⟨b, hb⟩ := hs
    rw [Finset.insert_eq]
    exact (Conn.single (hx a (by simp)).2).union (ih fun e he => hx e (by simp [he]))
      (Finset.mem_singleton_self a) (hx a (by simp)).1 hb (hx b (by simp [hb])).1

lemma ins_single (u : V) : ins G {u} = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro e
  induction e with
  | _ a b =>
    rw [mem_ins]; rintro ⟨h, h1, h2⟩
    rw [Finset.mem_singleton] at h1 h2; exact h.ne (h1.trans h2.symm)

lemma bd_single (u : V) : bd G {u} = G.incidenceFinset u := by
  ext e
  induction e with
  | _ a b =>
    rw [mem_bd, SimpleGraph.mem_incidenceFinset, SimpleGraph.mk'_mem_incidenceSet_iff]
    simp only [Finset.mem_singleton]
    constructor
    · rintro ⟨h, h' | h'⟩ <;> exact ⟨h, by tauto⟩
    · rintro ⟨h, rfl | rfl⟩
      · exact ⟨h, Or.inl ⟨rfl, h.ne.symm⟩⟩
      · exact ⟨h, Or.inr ⟨h.ne, rfl⟩⟩


end Recursion

section Two
variable {E : Type*} [DecidableEq E]

/-- The weaker invariant, used for sets that contain one side of a nontrivial 3-edge cut: the family
`A` of subsets of `δ` is not covered by two "hyperplanes" `|x ∩ T| = t`, `|x ∩ S| = s` modulo 5 with
`T ⊆ S ⊆ δ`, `|T| ≥ 1` and `|S| ≥ 2`. -/
def H2 (δ : Finset E) (A : Finset E → Prop) : Prop :=
  ∀ T S : Finset E, T ⊆ S → S ⊆ δ → 1 ≤ T.card → 2 ≤ S.card →
    ∀ t s : ZMod 5, ∃ x ⊆ δ, A x ∧ n x T ≠ t ∧ n x S ≠ s

lemma H2_of_H {δ : Finset E} {A : Finset E → Prop} (h : H δ A) (d : 3 ≤ δ.card) : H2 δ A := by
  intro T S i j c1 c2 t s
  obtain ⟨x, hx, a, q1, q2, -⟩ := h T S δ i j subset_rfl c1 c2 d t s 0
  exact ⟨x, hx, a, q1, q2⟩

lemma H2_full {δ : Finset E} {A : Finset E → Prop} (hA : ∀ x ⊆ δ, A x) : H2 δ A := by
  intro T S i j c1 c2 t s
  obtain ⟨x, hx, q⟩ := full2 i c1 c2 t s
  exact ⟨x, hx.trans j, hA x (hx.trans j), q⟩

lemma H2_nonempty {δ : Finset E} {A : Finset E → Prop} (h : H2 δ A) (d : 2 ≤ δ.card) :
    ∃ x ⊆ δ, A x := by
  obtain ⟨x, hx, a, -⟩ := h δ δ subset_rfl subset_rfl (by omega) d 0 0
  exact ⟨x, hx, a⟩

lemma H2_closes {δ J : Finset E} {A' A : Finset E → Prop} (h : H2 δ A')
    (hA : ∀ x ⊆ δ, A' x → A (x \ J)) : H2 (δ \ J) A := by
  intro T S i j c1 c2 t s
  obtain ⟨x, hx, a, q1, q2⟩ := h T S i (j.trans Finset.sdiff_subset) c1 c2 t s
  have k : ∀ U ⊆ S, n (x \ J) U = n x U := by
    intro U hU
    unfold n; congr 2; ext a
    simp only [Finset.mem_inter, Finset.mem_sdiff]
    constructor
    · tauto
    · rintro ⟨h1, h2⟩; exact ⟨⟨h1, (Finset.mem_sdiff.mp (j (hU h2))).2⟩, h2⟩
  exact ⟨x \ J, Finset.sdiff_subset_sdiff hx subset_rfl, hA x hx a, by rwa [k T i],
    by rwa [k S subset_rfl]⟩

/-- choose a set of at most one element that avoids one hyperplane -/
lemma pick_one {δ U : Finset E} (hU : U ⊆ δ) (c : 1 ≤ U.card) (t : ZMod 5) :
    ∃ y ⊆ δ, y.card ≤ 1 ∧ n y U ≠ t := by
  obtain ⟨g, hg⟩ := Finset.card_pos.mp c
  by_cases ht : t = 0
  · refine ⟨{g}, by simpa using hU hg, by simp, ?_⟩
    unfold n
    rw [Finset.singleton_inter_of_mem hg, ht]; simp; decide
  · exact ⟨∅, by simp, by simp, by rw [n_empty_left]; exact Ne.symm ht⟩

lemma H2_up {δ : Finset E} {A0 A : Finset E → Prop} {e : E} (h : H2 δ A0) (c : 2 ≤ δ.card)
    (he : e ∉ δ) (hA : ∀ x ⊆ δ, A0 x → A x ∧ A (insert e x)) : H2 (insert e δ) A := by
  intro T S i j c1 c2 t s
  have dec : ∀ U : Finset E, ∀ x ⊆ δ, n x (U.erase e) = n x U ∧
      n (insert e x) U = (if e ∈ U then 1 else 0) + n x (U.erase e) := by
    intro U x hx
    have hex : e ∉ x := fun h => he (hx h)
    have h1 : n x (U.erase e) = n x U := by
      unfold n; congr 2; ext a; simp only [Finset.mem_inter, Finset.mem_erase]
      constructor
      · tauto
      · rintro ⟨h1, h2⟩; exact ⟨h1, fun h' => hex (h' ▸ h1), h2⟩
    exact ⟨h1, by rw [n_insert hex, h1]⟩
  have sub : ∀ U ⊆ S, U.erase e ⊆ δ := by
    intro U hU a ha
    exact (Finset.mem_insert.mp (j (hU (Finset.mem_of_mem_erase ha)))).resolve_left
      (Finset.ne_of_mem_erase ha)
  have g := Finset.erase_subset_erase e i
  have cT := Finset.pred_card_le_card_erase (a := e) (s := T)
  have cS := Finset.pred_card_le_card_erase (a := e) (s := S)
  -- it suffices to find `x ⊆ δ` and one bit for `e`
  suffices H : ∃ x ⊆ δ, A0 x ∧ ((n x (T.erase e) ≠ t ∧ n x (S.erase e) ≠ s) ∨
      ((if e ∈ T then (1 : ZMod 5) else 0) + n x (T.erase e) ≠ t ∧
        (if e ∈ S then (1 : ZMod 5) else 0) + n x (S.erase e) ≠ s)) by
    obtain ⟨x, hx, a, q | q⟩ := H
    · rw [(dec T x hx).1, (dec S x hx).1] at q
      exact ⟨x, hx.trans (Finset.subset_insert _ _), (hA x hx a).1, q⟩
    · rw [← (dec T x hx).2, ← (dec S x hx).2] at q
      exact ⟨insert e x, Finset.insert_subset_insert _ hx, (hA x hx a).2, q⟩
  by_cases hT : 1 ≤ (T.erase e).card
  · by_cases hS : 2 ≤ (S.erase e).card
    · obtain ⟨x, hx, a, q⟩ := h _ _ g (sub S subset_rfl) hT hS t s
      exact ⟨x, hx, a, Or.inl q⟩
    · -- `S = {e, f}` and `f ∈ T`
      have eS : e ∈ S := by
        by_contra h; rw [Finset.erase_eq_of_notMem h] at hS; exact hS c2
      obtain ⟨f, hf⟩ := Finset.card_eq_one.mp (by omega : (S.erase e).card = 1)
      have hTf : T.erase e = {f} := by
        apply Finset.eq_of_subset_of_card_le (hf ▸ g)
        simpa using hT
      have hfδ : ({f} : Finset E) ⊆ δ := hf ▸ sub S subset_rfl
      have bit : ∀ b : Bool, ∃ x ⊆ δ, A0 x ∧ n x {f} = if b then 1 else 0 := by
        intro b
        obtain ⟨x, hx, a, q, -⟩ := h {f} δ hfδ subset_rfl (by simp) c (if b then 0 else 1) 0
        refine ⟨x, hx, a, ?_⟩
        rw [n_singleton] at q ⊢
        cases b <;> by_cases k : f ∈ x <;> simp [k] at q ⊢
      have fin : ∀ (p : Bool) (t s : ZMod 5), ∃ b : Bool,
          ((if b then (1 : ZMod 5) else 0) ≠ t ∧ (if b then (1 : ZMod 5) else 0) ≠ s) ∨
          ((if p then (1 : ZMod 5) else 0) + (if b then (1 : ZMod 5) else 0) ≠ t ∧
            1 + (if b then (1 : ZMod 5) else 0) ≠ s) := by decide
      obtain ⟨b, hb⟩ := fin (decide (e ∈ T)) t s
      obtain ⟨x, hx, a, q⟩ := bit b
      refine ⟨x, hx, a, ?_⟩
      rw [hTf, hf, q, ite_eq_left eS]
      simpa using hb
  · -- `T = {e}`
    have hT0 : T.erase e = ∅ := Finset.card_eq_zero.mp (by omega)
    have eT : e ∈ T := by
      by_contra h; rw [Finset.erase_eq_of_notMem h] at hT0; simp [hT0] at c1
    have hS : 1 ≤ (S.erase e).card := by omega
    simp only [hT0, n_empty_right, ite_eq_left eT, ite_eq_left (i eT)]
    by_cases ht : t = 0
    · obtain ⟨x, hx, a, q, -⟩ := h _ δ (sub S subset_rfl) subset_rfl hS c (s - 1) 0
      exact ⟨x, hx, a, Or.inr ⟨by rw [ht]; decide, ne2 q⟩⟩
    · obtain ⟨x, hx, a, q, -⟩ := h _ δ (sub S subset_rfl) subset_rfl hS c s 0
      exact ⟨x, hx, a, Or.inl ⟨Ne.symm ht, q⟩⟩

lemma H2_ups {δ : Finset E} {A0 : Finset E → Prop} (h : H2 δ A0) (c : 2 ≤ δ.card) (F : Finset E) :
    ∀ A : Finset E → Prop, Disjoint δ F → (∀ x ⊆ δ, A0 x → ∀ z ⊆ F, A (x ∪ z)) →
      H2 (δ ∪ F) A := by
  induction F using Finset.induction_on with
  | empty =>
    intro A _ hA
    rw [Finset.union_empty]
    intro T S i j c1 c2 t s
    obtain ⟨x, hx, a, q⟩ := h T S i j c1 c2 t s
    exact ⟨x, hx, by simpa using hA x hx a ∅ (by simp), q⟩
  | insert e F he ih =>
    intro A d hA
    rw [Finset.disjoint_insert_right] at d
    rw [Finset.union_insert]
    refine H2_up (A0 := fun y => A y ∧ A (insert e y))
      (ih _ d.2 fun x hx a z hz => ⟨hA x hx a z (hz.trans (Finset.subset_insert _ _)), ?_⟩) ?_ ?_
      fun x _ h => h
    · rw [← Finset.union_insert]
      exact hA x hx a _ (Finset.insert_subset_insert _ hz)
    · exact c.trans (Finset.card_le_card Finset.subset_union_left)
    · simp [d.1, he]

/-- What has to be shown for the weaker invariant at a branching vertex. -/
def Br2 (δ1 : Finset E) (A1 : Finset E → Prop) (δ2 : Finset E) (A2 : Finset E → Prop)
    (c1 c2 : ZMod 5) (T1 S1 T2 S2 : Finset E) (t s : ZMod 5) : Prop :=
  ∃ x ⊆ δ1, ∃ y ⊆ δ2, A1 x ∧ A2 y ∧ L (c1 + n x δ1) (c2 + n y δ2) ∧
    n x T1 + n y T2 ≠ t ∧ n x S1 + n y S2 ≠ s

lemma Br2.symm {δ1 δ2 : Finset E} {A1 A2 : Finset E → Prop} {c1 c2 : ZMod 5}
    {T1 S1 T2 S2 : Finset E} {t s : ZMod 5} (h : Br2 δ2 A2 δ1 A1 c2 c1 T2 S2 T1 S1 t s) :
    Br2 δ1 A1 δ2 A2 c1 c2 T1 S1 T2 S2 t s := by
  obtain ⟨y, hy, x, hx, a2, a1, l, q1, q2⟩ := h
  exact ⟨x, hx, y, hy, a1, a2, L_symm l, by rwa [add_comm], by rwa [add_comm]⟩

lemma H2_bit {δ : Finset E} {A : Finset E → Prop} (h : H2 δ A) (d : 2 ≤ δ.card) {f : E}
    (hf : {f} ⊆ δ) (r : ZMod 5) (b : Bool) : ∃ x ⊆ δ, A x ∧ (n x {f} = if b then 1 else 0) ∧
      n x δ ≠ r := by
  obtain ⟨x, hx, a, q, q'⟩ := h {f} δ hf subset_rfl (by simp) d (if b then 0 else 1) r
  refine ⟨x, hx, a, ?_, q'⟩
  rw [n_singleton] at q ⊢
  cases b <;> by_cases k : f ∈ x <;> simp [k] at q ⊢

lemma bits : ∀ t s : ZMod 5, ∃ b c : Bool,
    ((if b then (1 : ZMod 5) else 0) + (if c then 1 else 0)) ≠ t ∧
    ((if b then (1 : ZMod 5) else 0) + (if c then 1 else 0)) ≠ s := by decide

omit [DecidableEq E] in
lemma eq_of_one {T S : Finset E} (i : T ⊆ S) (c : 1 ≤ T.card) (c' : S.card ≤ 1) : T = S :=
  Finset.eq_of_subset_of_card_le i (c'.trans c)

section
variable {δ1 δ2 : Finset E} {A1 A2 : Finset E → Prop} {T1 S1 T2 S2 : Finset E}

/-- a set with the weaker invariant joined with a set with the key invariant -/
lemma branch2_h (h1 : H2 δ1 A1) (d1 : 2 ≤ δ1.card) (h2 : H δ2 A2) (d2 : 3 ≤ δ2.card)
    (i1 : T1 ⊆ S1) (k1 : S1 ⊆ δ1) (i2 : T2 ⊆ S2) (k2 : S2 ⊆ δ2) (t s c1 c2 : ZMod 5)
    (n0 : 1 ≤ T1.card + T2.card) (m0 : 2 ≤ S1.card + S2.card) :
    Br2 δ1 A1 δ2 A2 c1 c2 T1 S1 T2 S2 t s := by
  have u1 := Finset.card_le_card i1
  have u2 := Finset.card_le_card i2
  by_cases a1 : 2 ≤ S1.card ∧ 1 ≤ T1.card
  · obtain ⟨y, hy, a, q1, q2, q3⟩ := h2 δ2 δ2 δ2 subset_rfl subset_rfl subset_rfl (by omega)
      (by omega) d2 (2 - c2) (3 - c2) (4 - c2)
    obtain ⟨x, hx, a', p1, p2⟩ := h1 T1 S1 i1 k1 a1.2 a1.1 (t - n y T2) (s - n y S2)
    exact ⟨x, hx, y, hy, a', a, L_symm (L_one (ne2 q1) (ne2 q2) (ne2 q3)), ne1 p1, ne1 p2⟩
  by_cases a2 : 2 ≤ S2.card ∧ 1 ≤ T2.card
  · obtain ⟨x, hx, a, p1, p2⟩ := h1 δ1 δ1 subset_rfl subset_rfl (by omega) d1 (3 - c1) (4 - c1)
    obtain ⟨y, hy, a', q1, q2, q3⟩ := h2 T2 S2 δ2 i2 k2 subset_rfl a2.2 a2.1 d2 (t - n x T1)
      (s - n x S1) (4 - c2)
    exact ⟨x, hx, y, hy, a, a', L_two (ne2 p1) (ne2 p2) (ne2 q3), ne2 q1, ne2 q2⟩
  rcases Nat.eq_zero_or_pos T2.card with n2 | n2
  · have e1 : T1 = S1 := eq_of_one i1 (by omega) (by omega)
    have e2 : T2 = ∅ := Finset.card_eq_zero.mp n2
    subst e1 e2
    obtain ⟨x, hx, a, p1, p2⟩ := h1 T1 δ1 k1 subset_rfl (by omega) d1 t (4 - c1)
    obtain ⟨y, hy, a', q1, q2, q3⟩ := h2 S2 δ2 δ2 k2 subset_rfl subset_rfl (by omega) (by omega) d2
      (s - n x T1) (3 - c2) (4 - c2)
    exact ⟨x, hx, y, hy, a, a', L_symm (L_two (ne2 q2) (ne2 q3) (ne2 p2)),
      by simpa [n_empty_right] using p1, ne2 q1⟩
  · have e2 : T2 = S2 := eq_of_one i2 (by omega) (by omega)
    subst e2
    rcases Nat.eq_zero_or_pos T1.card with n1 | n1
    · have e1 : T1 = ∅ := Finset.card_eq_zero.mp n1
      subst e1
      obtain ⟨y, hy, a', q1, q2, q3⟩ := h2 T2 δ2 δ2 k2 subset_rfl subset_rfl (by omega) (by omega)
        d2 t (3 - c2) (4 - c2)
      obtain ⟨x, hx, a, p1, p2⟩ := h1 S1 δ1 k1 subset_rfl (by omega) d1 (s - n y T2) (4 - c1)
      exact ⟨x, hx, y, hy, a, a', L_symm (L_two (ne2 q2) (ne2 q3) (ne2 p2)),
        by simpa [n_empty_right] using q1, ne1 p1⟩
    · have e1 : T1 = S1 := eq_of_one i1 (by omega) (by omega)
      subst e1
      obtain ⟨f, rfl⟩ := Finset.card_eq_one.mp (by omega : T1.card = 1)
      obtain ⟨g, rfl⟩ := Finset.card_eq_one.mp (by omega : T2.card = 1)
      obtain ⟨b, c, r1, r2⟩ := bits t s
      obtain ⟨x, hx, a, p1, p2⟩ := H2_bit h1 d1 k1 (4 - c1) b
      obtain ⟨y, hy, a', q1, q2, q3⟩ := h2 {g} δ2 δ2 k2 subset_rfl subset_rfl (by simp) (by omega)
        d2 (if c then 0 else 1) (3 - c2) (4 - c2)
      have q1' : n y {g} = if c then 1 else 0 := by
        rw [n_singleton] at q1 ⊢
        cases c <;> by_cases k : g ∈ y <;> simp [k] at q1 ⊢
      exact ⟨x, hx, y, hy, a, a', L_symm (L_two (ne2 q2) (ne2 q3) (ne2 p2)),
        by rwa [p1, q1'], by rwa [p1, q1']⟩

/-- a set with the weaker invariant joined with a single vertex of degree 3 -/
lemma branch2_l (h1 : H2 δ1 A1) (d1 : 2 ≤ δ1.card) (h2 : ∀ y ⊆ δ2, A2 y) (d2 : δ2.card = 2)
    (i1 : T1 ⊆ S1) (k1 : S1 ⊆ δ1) (i2 : T2 ⊆ S2) (k2 : S2 ⊆ δ2) (t s c1 : ZMod 5)
    (n0 : 1 ≤ T1.card + T2.card) (m0 : 2 ≤ S1.card + S2.card) :
    Br2 δ1 A1 δ2 A2 c1 1 T1 S1 T2 S2 t s := by
  have u1 := Finset.card_le_card i1
  have u2 := Finset.card_le_card i2
  have u3 := Finset.card_le_card k2
  have one : ∀ y : Finset E, y.card ≤ 1 → (y ∩ δ2).card ≤ 1 := fun y h =>
    (Finset.card_le_card Finset.inter_subset_left).trans h
  by_cases a1 : 2 ≤ S1.card ∧ 1 ≤ T1.card
  · obtain ⟨x, hx, a', p1, p2⟩ := h1 T1 S1 i1 k1 a1.2 a1.1 t s
    refine ⟨x, hx, ∅, by simp, a', h2 _ (by simp), ?_, ?_, ?_⟩ <;> rw [n_empty_left, add_zero]
    · exact L_symm (L_one (by decide) (by decide) (by decide))
    · exact p1
    · exact p2
  by_cases a2 : 2 ≤ S2.card ∧ 1 ≤ T2.card
  · obtain ⟨x, hx, a, p1, p2⟩ := h1 δ1 δ1 subset_rfl subset_rfl (by omega) d1 (3 - c1) (4 - c1)
    obtain ⟨y, hy, q1, q2⟩ := full2 i2 a2.2 a2.1 (t - n x T1) (s - n x S1)
    exact ⟨x, hx, y, hy.trans k2, a, h2 _ (hy.trans k2), leaf_two d2 (ne2 p1) (ne2 p2), ne2 q1,
      ne2 q2⟩
  rcases Nat.eq_zero_or_pos T2.card with n2 | n2
  · have e1 : T1 = S1 := eq_of_one i1 (by omega) (by omega)
    have e2 : T2 = ∅ := Finset.card_eq_zero.mp n2
    subst e1 e2
    obtain ⟨x, hx, a, p1, p2⟩ := h1 T1 δ1 k1 subset_rfl (by omega) d1 t (4 - c1)
    obtain ⟨y, hy, cy, q⟩ := pick_one k2 (by omega) (s - n x T1)
    exact ⟨x, hx, y, hy, a, h2 y hy, leaf_one (one y cy) (ne2 p2),
      by simpa [n_empty_right] using p1, ne2 q⟩
  · have e2 : T2 = S2 := eq_of_one i2 (by omega) (by omega)
    subst e2
    rcases Nat.eq_zero_or_pos T1.card with n1 | n1
    · have e1 : T1 = ∅ := Finset.card_eq_zero.mp n1
      subst e1
      obtain ⟨y, hy, cy, q⟩ := pick_one k2 (by omega) t
      obtain ⟨x, hx, a, p1, p2⟩ := h1 S1 δ1 k1 subset_rfl (by omega) d1 (s - n y T2) (4 - c1)
      exact ⟨x, hx, y, hy, a, h2 y hy, leaf_one (one y cy) (ne2 p2),
        by simpa [n_empty_right] using q, ne1 p1⟩
    · have e1 : T1 = S1 := eq_of_one i1 (by omega) (by omega)
      subst e1
      obtain ⟨f, rfl⟩ := Finset.card_eq_one.mp (by omega : T1.card = 1)
      obtain ⟨g, rfl⟩ := Finset.card_eq_one.mp (by omega : T2.card = 1)
      obtain ⟨b, c, r1, r2⟩ := bits t s
      obtain ⟨x, hx, a, p1, p2⟩ := H2_bit h1 d1 k1 (4 - c1) b
      have hy : (if c then {g} else ∅ : Finset E) ⊆ δ2 := by
        cases c
        · simp
        · simpa using k2
      have q : n (if c then {g} else ∅ : Finset E) {g} = if c then 1 else 0 := by
        rw [n_singleton]; cases c <;> simp
      exact ⟨x, hx, _, hy, a, h2 _ hy, leaf_one (one _ (by cases c <;> simp)) (ne2 p2),
        by rwa [p1, q], by rwa [p1, q]⟩
end

/-- With two free edges the weaker invariant says that every choice is possible. -/
lemma H2_two {δ : Finset E} {A : Finset E → Prop} (h : H2 δ A) (d : δ.card = 2) :
    ∀ x ⊆ δ, A x := by
  intro x hx
  obtain ⟨f, g, hfg, rfl⟩ := Finset.card_eq_two.mp d
  obtain ⟨y, hy, a, q1, q2⟩ := H2_bit h d.ge (f := f) (by simp)
    ((if f ∈ x then 1 else 0) + (if g ∈ x then 0 else 1)) (decide (f ∈ x))
  have e : y = x := by
    rw [n_pair _ hfg] at q2
    rw [n_singleton] at q1
    have h1 : f ∈ y ↔ f ∈ x := by
      by_cases k1 : f ∈ x <;> by_cases k2 : f ∈ y <;> simp [k1, k2] at q1 ⊢ <;>
        exact absurd q1 (by decide)
    have h2 : g ∈ y ↔ g ∈ x := by
      by_cases k1 : f ∈ x <;> by_cases k2 : g ∈ y <;> by_cases k3 : g ∈ x <;>
        simp [h1, k1, k2, k3] at q2 ⊢
    ext c
    constructor
    · intro hc
      rcases Finset.mem_insert.mp (hy hc) with rfl | k
      · exact h1.mp hc
      · rw [Finset.mem_singleton] at k; subst k; exact h2.mp hc
    · intro hc
      rcases Finset.mem_insert.mp (hx hc) with rfl | k
      · exact h1.mpr hc
      · rw [Finset.mem_singleton] at k; subst k; exact h2.mpr hc
  exact e ▸ a

lemma L_mono : ∀ (a : ZMod 5) (i : Fin 3), L a (1 + ((i : ℕ) : ZMod 5)) →
    L a (0 + ((i : ℕ) : ZMod 5)) := by decide

lemma L_leaf {y δ : Finset E} (d : δ.card = 2) {a c : ZMod 5} (e : c = 1 ∨ c = 0)
    (l : L a (1 + n y δ)) : L a (c + n y δ) := by
  rcases e with rfl | rfl
  · exact l
  · have : (y ∩ δ).card ≤ 2 := (Finset.card_le_card Finset.inter_subset_right).trans d.le
    exact L_mono a ⟨(y ∩ δ).card, by omega⟩ l

/-- A side of residue 0 is at least as flexible as a single vertex. -/
lemma Br.leaf {δ1 δ2 : Finset E} {A1 A2 : Finset E → Prop} {c1 c2 : ZMod 5}
    {T1 S1' S1 T2 S2' S2 : Finset E} {t s' s : ZMod 5} (d : δ2.card = 2) (e : c2 = 1 ∨ c2 = 0)
    (h : Br δ1 A1 δ2 A2 c1 1 T1 S1' S1 T2 S2' S2 t s' s) :
    Br δ1 A1 δ2 A2 c1 c2 T1 S1' S1 T2 S2' S2 t s' s := by
  obtain ⟨x, hx, y, hy, a1, a2, l, q⟩ := h
  exact ⟨x, hx, y, hy, a1, a2, L_leaf d e l, q⟩

lemma Br2.leaf {δ1 δ2 : Finset E} {A1 A2 : Finset E → Prop} {c1 c2 : ZMod 5}
    {T1 S1 T2 S2 : Finset E} {t s : ZMod 5} (d : δ2.card = 2) (e : c2 = 1 ∨ c2 = 0)
    (h : Br2 δ1 A1 δ2 A2 c1 1 T1 S1 T2 S2 t s) : Br2 δ1 A1 δ2 A2 c1 c2 T1 S1 T2 S2 t s := by
  obtain ⟨x, hx, y, hy, a1, a2, l, q⟩ := h
  exact ⟨x, hx, y, hy, a1, a2, L_leaf d e l, q⟩

lemma cast_leaf {m : ℕ} (h : m % 5 = 1 ∨ m % 5 = 0) : (m : ZMod 5) = 1 ∨ (m : ZMod 5) = 0 := by
  rw [← ZMod.natCast_mod]
  rcases h with h | h <;> rw [h] <;> simp

lemma H2_branch {δ δ1 δ2 : Finset E} {A1 A2 A : Finset E → Prop} {c1 c2 : ZMod 5}
    (hd : δ = δ1 ∪ δ2) (dd : Disjoint δ1 δ2)
    (hA : ∀ x ⊆ δ1, ∀ y ⊆ δ2, A1 x → A2 y → L (c1 + n x δ1) (c2 + n y δ2) → A (x ∪ y))
    (hB : ∀ T1 S1 T2 S2 : Finset E, T1 ⊆ S1 → S1 ⊆ δ1 → T2 ⊆ S2 → S2 ⊆ δ2 →
      1 ≤ T1.card + T2.card → 2 ≤ S1.card + S2.card →
      ∀ t s, Br2 δ1 A1 δ2 A2 c1 c2 T1 S1 T2 S2 t s) : H2 δ A := by
  intro T S i j k1 k2 t s
  have cd : ∀ U ⊆ S, U.card = (U ∩ δ1).card + (U ∩ δ2).card := by
    intro U hU
    rw [← Finset.card_union_of_disjoint
      (dd.mono Finset.inter_subset_right Finset.inter_subset_right),
      ← Finset.inter_union_distrib_left, ← hd, Finset.inter_eq_left.mpr (hU.trans j)]
  obtain ⟨x, hx, y, hy, a1, a2, l, q1, q2⟩ := hB (T ∩ δ1) (S ∩ δ1) (T ∩ δ2) (S ∩ δ2)
    (Finset.inter_subset_inter_right i) Finset.inter_subset_right
    (Finset.inter_subset_inter_right i) Finset.inter_subset_right
    (by rwa [← cd T i]) (by rwa [← cd S subset_rfl]) t s
  have dxy : Disjoint x y := dd.mono hx hy
  refine ⟨x ∪ y, hd ▸ Finset.union_subset_union hx hy, hA x hx y hy a1 a2 l, ?_, ?_⟩ <;>
    rw [n_union_left dxy, ← n_inter x _ δ1 hx, ← n_inter y _ δ2 hy] <;> assumption

/-- The next weaker invariant: the family `A` is not contained in one "hyperplane" `|x ∩ T| = t`
modulo 5 with `T ⊆ δ` nonempty. -/
def H1 (δ : Finset E) (A : Finset E → Prop) : Prop :=
  ∀ T ⊆ δ, 1 ≤ T.card → ∀ t : ZMod 5, ∃ x ⊆ δ, A x ∧ n x T ≠ t

lemma n_sdiff (x : Finset E) {T J : Finset E} (h : Disjoint T J) : n (x \ J) T = n x T := by
  unfold n; congr 2; ext a
  simp only [Finset.mem_inter, Finset.mem_sdiff]
  constructor
  · tauto
  · rintro ⟨h1, h2⟩; exact ⟨⟨h1, Finset.disjoint_left.mp h h2⟩, h2⟩

lemma H1_lift {δ F J : Finset E} {A0 A : Finset E → Prop} (h : H1 δ A0) (c : 1 ≤ δ.card)
    (d : Disjoint δ F) (hA : ∀ x ⊆ δ, A0 x → ∀ z ⊆ F, A ((x ∪ z) \ J)) :
    H1 ((δ ∪ F) \ J) A := by
  intro T hT cT t
  have dT : Disjoint T J := Finset.sdiff_disjoint.mono_left hT
  have sub : ∀ x ⊆ δ, ∀ z ⊆ F, (x ∪ z) \ J ⊆ (δ ∪ F) \ J := fun x hx z hz =>
    Finset.sdiff_subset_sdiff (Finset.union_subset_union hx hz) subset_rfl
  by_cases hF : ∃ e ∈ T, e ∈ F
  · obtain ⟨e, eT, eF⟩ := hF
    obtain ⟨x, hx, a, -⟩ := h δ subset_rfl c 0
    have ex : e ∉ x := fun k => Finset.disjoint_left.mp d (hx k) eF
    by_cases q : n x T = t
    · refine ⟨(x ∪ {e}) \ J, sub x hx _ (by simpa using eF), hA x hx a _ (by simpa using eF), ?_⟩
      rw [n_sdiff _ dT, Finset.union_comm, ← Finset.insert_eq, n_insert ex, ite_eq_left eT, q]
      exact fun k => absurd (add_eq_right.mp k) (by decide)
    · refine ⟨(x ∪ ∅) \ J, sub x hx _ (by simp), hA x hx a _ (by simp), ?_⟩
      rw [n_sdiff _ dT, Finset.union_empty]; exact q
  · push Not at hF
    have hTδ : T ⊆ δ := fun e he =>
      (Finset.mem_union.mp (Finset.mem_sdiff.mp (hT he)).1).resolve_right (hF e he)
    obtain ⟨x, hx, a, q⟩ := h T hTδ cT t
    refine ⟨(x ∪ ∅) \ J, sub x hx _ (by simp), hA x hx a _ (by simp), ?_⟩
    rw [n_sdiff _ dT, Finset.union_empty]; exact q

lemma H1_branch {δ δ1 δ2 : Finset E} {A1 A2 A : Finset E → Prop} {c1 c2 : ZMod 5}
    (hd : δ = δ1 ∪ δ2) (dd : Disjoint δ1 δ2)
    (hA : ∀ x ⊆ δ1, ∀ y ⊆ δ2, A1 x → A2 y → L (c1 + n x δ1) (c2 + n y δ2) → A (x ∪ y))
    (hB : ∀ T1 T2 : Finset E, T1 ⊆ δ1 → T2 ⊆ δ2 → 1 ≤ T1.card + T2.card → ∀ t,
      ∃ x ⊆ δ1, ∃ y ⊆ δ2, A1 x ∧ A2 y ∧ L (c1 + n x δ1) (c2 + n y δ2) ∧
        n x T1 + n y T2 ≠ t) : H1 δ A := by
  intro T hT cT t
  have cd : T.card = (T ∩ δ1).card + (T ∩ δ2).card := by
    rw [← Finset.card_union_of_disjoint
      (dd.mono Finset.inter_subset_right Finset.inter_subset_right),
      ← Finset.inter_union_distrib_left, ← hd, Finset.inter_eq_left.mpr hT]
  obtain ⟨x, hx, y, hy, a1, a2, l, q⟩ := hB (T ∩ δ1) (T ∩ δ2) Finset.inter_subset_right
    Finset.inter_subset_right (by omega) t
  refine ⟨x ∪ y, hd ▸ Finset.union_subset_union hx hy, hA x hx y hy a1 a2 l, ?_⟩
  rw [n_union_left (dd.mono hx hy), ← n_inter x _ δ1 hx, ← n_inter y _ δ2 hy]
  exact q

section
variable {δ1 δ2 : Finset E} {A1 A2 : Finset E → Prop} {c1 c2 : ZMod 5}

/-- a set with the key invariant can supply a piece that fits everything -/
lemma H_free (h : H δ1 A1) (d : 3 ≤ δ1.card) (c1 : ZMod 5) :
    ∃ x ⊆ δ1, A1 x ∧ ∀ b, L (c1 + n x δ1) b := by
  obtain ⟨x, hx, a, q1, q2, q3⟩ := h δ1 δ1 δ1 subset_rfl subset_rfl subset_rfl (by omega)
    (by omega) d (2 - c1) (3 - c1) (4 - c1)
  exact ⟨x, hx, a, fun b => L_one (ne2 q1) (ne2 q2) (ne2 q3)⟩

lemma L_zero : ∀ (b : ZMod 5), L 1 b ∧ L 0 b := by decide

/-- a leaf can supply a piece that fits everything -/
lemma leaf_free (h : ∀ x ⊆ δ1, A1 x) (e : c1 = 1 ∨ c1 = 0) :
    ∃ x ⊆ δ1, A1 x ∧ ∀ b, L (c1 + n x δ1) b := by
  refine ⟨∅, by simp, h _ (by simp), fun b => ?_⟩
  rw [n_empty_left, add_zero]
  rcases e with rfl | rfl
  · exact (L_zero b).1
  · exact (L_zero b).2

lemma one_22 (h1 : H2 δ1 A1) (d1 : 2 ≤ δ1.card) (h2 : H2 δ2 A2) (d2 : 2 ≤ δ2.card)
    {T1 T2 : Finset E} (k1 : T1 ⊆ δ1) (k2 : T2 ⊆ δ2) (c : 1 ≤ T1.card + T2.card) (t : ZMod 5) :
    ∃ x ⊆ δ1, ∃ y ⊆ δ2, A1 x ∧ A2 y ∧ L (c1 + n x δ1) (c2 + n y δ2) ∧ n x T1 + n y T2 ≠ t := by
  rcases Nat.eq_zero_or_pos T1.card with z | z
  · obtain ⟨x, hx, a, p1, p2⟩ := h1 δ1 δ1 subset_rfl subset_rfl (by omega) d1 (3 - c1) (4 - c1)
    obtain ⟨y, hy, a', q1, q2⟩ := h2 T2 δ2 k2 subset_rfl (by omega) d2 (t - n x T1) (4 - c2)
    exact ⟨x, hx, y, hy, a, a', L_two (ne2 p1) (ne2 p2) (ne2 q2), ne2 q1⟩
  · obtain ⟨y, hy, a, p1, p2⟩ := h2 δ2 δ2 subset_rfl subset_rfl (by omega) d2 (3 - c2) (4 - c2)
    obtain ⟨x, hx, a', q1, q2⟩ := h1 T1 δ1 k1 subset_rfl z d1 (t - n y T2) (4 - c1)
    exact ⟨x, hx, y, hy, a', a, L_symm (L_two (ne2 p1) (ne2 p2) (ne2 q2)), ne1 q1⟩

lemma one_H (h1 : H δ1 A1) (d1 : 3 ≤ δ1.card) (h2 : H1 δ2 A2) (d2 : 2 ≤ δ2.card)
    {T1 T2 : Finset E} (k1 : T1 ⊆ δ1) (k2 : T2 ⊆ δ2) (c : 1 ≤ T1.card + T2.card) (t : ZMod 5) :
    ∃ x ⊆ δ1, ∃ y ⊆ δ2, A1 x ∧ A2 y ∧ L (c1 + n x δ1) (c2 + n y δ2) ∧ n x T1 + n y T2 ≠ t := by
  rcases Nat.eq_zero_or_pos T2.card with z | z
  · obtain ⟨y, hy, a, p⟩ := h2 δ2 subset_rfl (by omega) (4 - c2)
    obtain ⟨x, hx, a', q1, q2, q3⟩ := h1 T1 δ1 δ1 k1 subset_rfl subset_rfl (by omega) (by omega) d1
      (t - n y T2) (3 - c1) (4 - c1)
    exact ⟨x, hx, y, hy, a', a, L_two (ne2 q2) (ne2 q3) (ne2 p), ne1 q1⟩
  · obtain ⟨x, hx, a, l⟩ := H_free h1 d1 c1
    obtain ⟨y, hy, a', q⟩ := h2 T2 k2 z (t - n x T1)
    exact ⟨x, hx, y, hy, a, a', l _, ne2 q⟩

lemma one_leaf (h1 : ∀ x ⊆ δ1, A1 x) (d1 : δ1.card = 2) (e : c1 = 1 ∨ c1 = 0) (h2 : H1 δ2 A2)
    (d2 : 2 ≤ δ2.card) {T1 T2 : Finset E} (k1 : T1 ⊆ δ1) (k2 : T2 ⊆ δ2)
    (c : 1 ≤ T1.card + T2.card) (t : ZMod 5) :
    ∃ x ⊆ δ1, ∃ y ⊆ δ2, A1 x ∧ A2 y ∧ L (c1 + n x δ1) (c2 + n y δ2) ∧ n x T1 + n y T2 ≠ t := by
  rcases Nat.eq_zero_or_pos T2.card with z | z
  · obtain ⟨y, hy, a, p⟩ := h2 δ2 subset_rfl (by omega) (4 - c2)
    obtain ⟨x, hx, cx, q⟩ := pick_one k1 (by omega) (t - n y T2)
    exact ⟨x, hx, y, hy, h1 x hx, a, L_symm (L_leaf d1 e (leaf_one
      ((Finset.card_le_card Finset.inter_subset_left).trans cx) (ne2 p))), ne1 q⟩
  · obtain ⟨x, hx, a, l⟩ := leaf_free h1 e
    obtain ⟨y, hy, a', q⟩ := h2 T2 k2 z (t - n x T1)
    exact ⟨x, hx, y, hy, a, a', l _, ne2 q⟩

lemma zero_21 (h1 : H2 δ1 A1) (d1 : 2 ≤ δ1.card) (h2 : H1 δ2 A2) (d2 : 2 ≤ δ2.card) :
    ∃ x ⊆ δ1, ∃ y ⊆ δ2, A1 x ∧ A2 y ∧ L (c1 + n x δ1) (c2 + n y δ2) := by
  obtain ⟨x, hx, a, p1, p2⟩ := h1 δ1 δ1 subset_rfl subset_rfl (by omega) d1 (3 - c1) (4 - c1)
  obtain ⟨y, hy, a', q⟩ := h2 δ2 subset_rfl (by omega) (4 - c2)
  exact ⟨x, hx, y, hy, a, a', L_two (ne2 p1) (ne2 p2) (ne2 q)⟩
end

end Two
section Star
variable {V : Type*} [DecidableEq V] {G : SimpleGraph V}

/-- `F` can be partitioned into connected 5-edge pieces and one connected piece with at most
5 edges which has an edge at `u`. -/
def UT (G : SimpleGraph V) (u : V) (F : Finset (Sym2 V)) : Prop := ∃ e, u ∈ e ∧ PT G F e

lemma UT.join {F1 F2 : Finset (Sym2 V)} {u : V} (h1 : UT G u F1) (h2 : UT G u F2)
    (d : Disjoint F1 F2)
    (l : ∀ a b, 1 ≤ a → a ≤ 5 → 1 ≤ b → b ≤ 5 → a % 5 = F1.card % 5 → b % 5 = F2.card % 5 →
      a = 5 ∨ b = 5 ∨ a + b ≤ 5) : UT G u (F1 ∪ F2) := by
  obtain ⟨e1, u1, R1, M1, rfl, d1, r1, c1, conn1, t1⟩ := h1
  obtain ⟨e2, u2, R2, M2, rfl, d2, r2, c2, conn2, t2⟩ := h2
  simp only [Finset.disjoint_union_left, Finset.disjoint_union_right] at d
  obtain ⟨⟨dRR, dMR⟩, dRM, dMM⟩ := d
  have tt := t1.union t2 dMM
  rcases l R1.card R2.card (Finset.card_pos.mpr ⟨_, r1⟩) c1 (Finset.card_pos.mpr ⟨_, r2⟩) c2
    (by rw [Finset.card_union_of_disjoint d1]; have := t1.card; omega)
    (by rw [Finset.card_union_of_disjoint d2]; have := t2.card; omega) with c | c | c
  · refine ⟨e2, u2, R2, R1 ∪ (M1 ∪ M2), ?_, ?_, r2, c2, conn2, Tiled.cons conn1 c ?_ tt⟩
    · ext a; simp only [Finset.mem_union]; tauto
    · simp only [Finset.disjoint_union_right]; exact ⟨dRR.symm, dMR.symm, d2⟩
    · simp only [Finset.disjoint_union_right]; exact ⟨d1, dRM⟩
  · refine ⟨e1, u1, R1, R2 ∪ (M1 ∪ M2), ?_, ?_, r1, c1, conn1, Tiled.cons conn2 c ?_ tt⟩
    · ext a; simp only [Finset.mem_union]; tauto
    · simp only [Finset.disjoint_union_right]; exact ⟨dRR, d1, dRM⟩
    · simp only [Finset.disjoint_union_right]; exact ⟨dMR.symm, d2⟩
  · refine ⟨e1, u1, R1 ∪ R2, M1 ∪ M2, ?_, ?_, Finset.mem_union_left _ r1, ?_,
      conn1.union conn2 r1 u1 r2 u2, tt⟩
    · ext a; simp only [Finset.mem_union]; tauto
    · simp only [Finset.disjoint_union_right, Finset.disjoint_union_left]
      exact ⟨⟨d1, dMR.symm⟩, dRM, d2⟩
    · rw [Finset.card_union_of_disjoint dRR]; exact c

lemma UT.root {F : Finset (Sym2 V)} {u : V} (h : UT G u F) {p : Sym2 V} (up : u ∈ p)
    (hp : p ∈ G.edgeSet) (pF : p ∉ F) : PT G (insert p F) p := by
  obtain ⟨e, ue, h⟩ := h
  simpa using PT.step (X := ∅) h ue up up hp hp (Or.inl rfl) (by simp) pF (by simp)

lemma UT.add {F Z : Finset (Sym2 V)} {u : V} (h : UT G u F)
    (hZ : ∀ e ∈ Z, u ∈ e ∧ e ∈ G.edgeSet) (d : Disjoint F Z) : UT G u (F ∪ Z) := by
  induction Z using Finset.induction_on with
  | empty => simpa using h
  | insert a s ha ih =>
    rw [Finset.disjoint_insert_right] at d
    rw [Finset.union_insert]
    exact ⟨a, (hZ a (by simp)).1, (ih (fun e he => hZ e (by simp [he])) d.2).root
      (hZ a (by simp)).1 (hZ a (by simp)).2 (by simp [d.1, ha])⟩

lemma UT.of_star {Z : Finset (Sym2 V)} {u : V} (hZ : ∀ e ∈ Z, u ∈ e ∧ e ∈ G.edgeSet)
    (ne : Z.Nonempty) : UT G u Z := by
  obtain ⟨e, he⟩ := ne
  have h1 : UT G u {e} := ⟨e, (hZ e he).1, {e}, ∅, by simp, by simp, by simp, by simp,
    Conn.single (hZ e he).2, Tiled.nil⟩
  have := h1.add (Z := Z.erase e) (fun f hf => hZ f (Finset.mem_of_mem_erase hf)) (by simp)
  rwa [← Finset.insert_eq, Finset.insert_erase he] at this

end Star

section Lifts
variable {E : Type*} [DecidableEq E]

lemma H_ups {δ : Finset E} {A0 : Finset E → Prop} (h : H δ A0) (c : 3 ≤ δ.card) (F : Finset E) :
    ∀ A : Finset E → Prop, Disjoint δ F → (∀ x ⊆ δ, A0 x → ∀ z ⊆ F, A (x ∪ z)) →
      H (δ ∪ F) A := by
  induction F using Finset.induction_on with
  | empty =>
    intro A _ hA
    rw [Finset.union_empty]
    intro T S' S i1 i2 i3 c1 c2 c3 t s' s
    obtain ⟨x, hx, a, q⟩ := h T S' S i1 i2 i3 c1 c2 c3 t s' s
    exact ⟨x, hx, by simpa using hA x hx a ∅ (by simp), q⟩
  | insert e F he ih =>
    intro A d hA
    rw [Finset.disjoint_insert_right] at d
    refine H_up (δ' := δ ∪ F) (e := e) (A' := fun y => A y ∧ A (insert e y))
      (ih _ d.2 fun x hx a z hz => ⟨hA x hx a z (hz.trans (Finset.subset_insert _ _)), ?_⟩) ?_ ?_
      (by rw [Finset.union_insert]) fun x _ h => h
    · rw [← Finset.union_insert]
      exact hA x hx a _ (Finset.insert_subset_insert _ hz)
    · exact c.trans (Finset.card_le_card Finset.subset_union_left)
    · simp [d.1, he]

lemma H_closes {δ J : Finset E} {A' A : Finset E → Prop} (h : H δ A')
    (hA : ∀ x ⊆ δ, A' x → A (x \ J)) : H (δ \ J) A := by
  intro T S' S i1 i2 i3 c1 c2 c3 t s' s
  obtain ⟨x, hx, a, q1, q2, q3⟩ := h T S' S i1 i2 (i3.trans Finset.sdiff_subset) c1 c2 c3 t s' s
  have k : ∀ U ⊆ S, n (x \ J) U = n x U := by
    intro U hU
    unfold n; congr 2; ext a
    simp only [Finset.mem_inter, Finset.mem_sdiff]
    constructor
    · tauto
    · rintro ⟨h1, h2⟩; exact ⟨⟨h1, (Finset.mem_sdiff.mp (i3 (hU h2))).2⟩, h2⟩
  exact ⟨x \ J, Finset.sdiff_subset_sdiff hx subset_rfl, hA x hx a, by rwa [k T (i1.trans i2)],
    by rwa [k S' i2], by rwa [k S subset_rfl]⟩

end Lifts

section General
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

variable (G) in
/-- `K` is a *hard* side of a 3-edge cut: it has at least two vertices, exactly three edges leave
it, and the number of edges inside it leaves remainder 1, 2 or 3 modulo 5. -/
def Hard (K : Finset V) : Prop :=
  2 ≤ K.card ∧ (bd G K).card = 3 ∧ (ins G K).card % 5 ≠ 0 ∧ (ins G K).card % 5 ≠ 4

variable (G) in
/-- `W` contains at least `k` pairwise disjoint hard sets. -/
def Many (W : Finset V) (k : ℕ) : Prop :=
  ∃ S : Finset (Finset V), S.card = k ∧ (∀ K ∈ S, Hard G K ∧ K ⊆ W) ∧
    ∀ K ∈ S, ∀ K' ∈ S, K ≠ K' → Disjoint K K'

variable (G) in
/-- What is known about the family `A` of good subsets of the free edges `δ` of a set `W`, where `c`
is the number of edges that are always used: either `W` behaves at least as well as a single vertex
of degree 3, or the key invariant holds, or `W` contains one, two or three disjoint hard sets and a
correspondingly weaker invariant holds. -/
def Fam (W : Finset V) (δ : Finset (Sym2 V)) (A : Finset (Sym2 V) → Prop) (c : ℕ) : Prop :=
  2 ≤ δ.card ∧ (((∀ x ⊆ δ, A x) ∧ δ.card = 2 ∧ (c % 5 = 1 ∨ c % 5 = 0)) ∨
    (H δ A ∧ 3 ≤ δ.card) ∨ (H2 δ A ∧ Many G W 1) ∨ (H1 δ A ∧ Many G W 2) ∨
    ((∃ x ⊆ δ, A x) ∧ Many G W 3))

variable (G) in
/-- The recursive statement about a connected set `C` with reserved boundary edge `p`. -/
def Good (C : Finset V) (p : Sym2 V) : Prop :=
  Fam G C (dl G C p) (Pr G C p) ((ins G C).card + 1)

variable (G) in
/-- The state after the vertex `u` has been removed: `N` is a set of edges from `u` to `W`, one for
each component of `W`, and the pieces that arrive at `u` along `N` have been joined. -/
def St (u : V) (W : Finset V) (N : Finset (Sym2 V)) : Prop :=
  N.Nonempty ∧ N ⊆ bd G W ∧ (∀ e ∈ N, u ∈ e) ∧
    Fam G W (bd G W \ N) (fun x => UT G u (ins G W ∪ N ∪ x)) ((ins G W).card + N.card)

omit [Fintype V] in
lemma H_mono {δ : Finset (Sym2 V)} {A A' : Finset (Sym2 V) → Prop} (h : ∀ x, A x → A' x)
    (a : H δ A) : H δ A' := by
  intro T S' S i1 i2 i3 c1 c2 c3 t s' s
  obtain ⟨x, hx, a, q⟩ := a T S' S i1 i2 i3 c1 c2 c3 t s' s
  exact ⟨x, hx, h x a, q⟩

omit [Fintype V] in
lemma H2_mono {δ : Finset (Sym2 V)} {A A' : Finset (Sym2 V) → Prop} (h : ∀ x, A x → A' x)
    (a : H2 δ A) : H2 δ A' := by
  intro T S i j c1 c2 t s
  obtain ⟨x, hx, a, q⟩ := a T S i j c1 c2 t s
  exact ⟨x, hx, h x a, q⟩

lemma Fam.mono {W : Finset V} {δ : Finset (Sym2 V)} {A A' : Finset (Sym2 V) → Prop} {c : ℕ}
    (h : ∀ x, A x → A' x) (a : Fam G W δ A c) : Fam G W δ A' c := by
  obtain ⟨d, ⟨g, r⟩ | ⟨g, r⟩ | ⟨g, r⟩ | ⟨g, r⟩ | ⟨⟨x, hx, g⟩, r⟩⟩ := a
  · exact ⟨d, Or.inl ⟨fun x hx => h x (g x hx), r⟩⟩
  · exact ⟨d, Or.inr (Or.inl ⟨H_mono h g, r⟩)⟩
  · exact ⟨d, Or.inr (Or.inr (Or.inl ⟨H2_mono h g, r⟩))⟩
  · refine ⟨d, Or.inr (Or.inr (Or.inr (Or.inl ⟨?_, r⟩)))⟩
    intro T hT cT t
    obtain ⟨x, hx, a, q⟩ := g T hT cT t
    exact ⟨x, hx, h x a, q⟩
  · exact ⟨d, Or.inr (Or.inr (Or.inr (Or.inr ⟨⟨x, hx, h x g⟩, r⟩)))⟩

lemma Many.mono {W W' : Finset V} {k : ℕ} (h : Many G W k) (s : W ⊆ W') : Many G W' k := by
  obtain ⟨S, c, h1, h2⟩ := h
  exact ⟨S, c, fun K hK => ⟨(h1 K hK).1, (h1 K hK).2.trans s⟩, h2⟩

lemma Many.le {W : Finset V} {j k : ℕ} (h : Many G W k) (l : j ≤ k) : Many G W j := by
  obtain ⟨S, c, h1, h2⟩ := h
  obtain ⟨S', s, c'⟩ := Finset.exists_subset_card_eq (c ▸ l)
  exact ⟨S', c', fun K hK => h1 K (s hK), fun K hK K' hK' => h2 K (s hK) K' (s hK')⟩

lemma Many.add {W W1 W2 : Finset V} {j k : ℕ} (h : Many G W1 j) (h' : Many G W2 k)
    (d : Disjoint W1 W2) (s1 : W1 ⊆ W) (s2 : W2 ⊆ W) : Many G W (j + k) := by
  obtain ⟨S, c, h1, h2⟩ := h
  obtain ⟨S', c', h1', h2'⟩ := h'
  have dS : Disjoint S S' := by
    rw [Finset.disjoint_left]
    intro K hK hK'
    have e : Disjoint K K := d.mono (h1 K hK).2 (h1' K hK').2
    have := (h1 K hK).1.1
    rw [disjoint_self, Finset.bot_eq_empty] at e
    rw [e] at this; simp at this
  refine ⟨S ∪ S', by rw [Finset.card_union_of_disjoint dS, c, c'], ?_, ?_⟩
  · intro K hK
    rcases Finset.mem_union.mp hK with hK | hK
    · exact ⟨(h1 K hK).1, (h1 K hK).2.trans s1⟩
    · exact ⟨(h1' K hK).1, (h1' K hK).2.trans s2⟩
  · intro K hK K' hK' ne
    rcases Finset.mem_union.mp hK with hK | hK <;> rcases Finset.mem_union.mp hK' with hK' | hK'
    · exact h2 K hK K' hK' ne
    · exact d.mono (h1 K hK).2 (h1' K' hK').2
    · exact (d.mono (h1 K' hK').2 (h1' K hK).2).symm
    · exact h2' K hK K' hK' ne

/-- The data for joining two families at a vertex. -/
def Setup (W W1 W2 : Finset V) (δ δ1 δ2 : Finset (Sym2 V)) (A A1 A2 : Finset (Sym2 V) → Prop)
    (c1 c2 : ℕ) : Prop :=
  Disjoint W1 W2 ∧ W1 ⊆ W ∧ W2 ⊆ W ∧ δ = δ1 ∪ δ2 ∧ Disjoint δ1 δ2 ∧
    (∀ x ⊆ δ1, ∀ y ⊆ δ2, A1 x → A2 y →
      L ((c1 : ZMod 5) + n x δ1) ((c2 : ZMod 5) + n y δ2) → A (x ∪ y)) ∧
    2 ≤ δ1.card ∧ 2 ≤ δ2.card ∧ δ.card = δ1.card + δ2.card

section
variable {W W1 W2 : Finset V} {δ δ1 δ2 : Finset (Sym2 V)}
  {A A1 A2 : Finset (Sym2 V) → Prop} {c1 c2 : ℕ}

omit [Fintype V] in
lemma Setup.symm (h : Setup W W1 W2 δ δ1 δ2 A A1 A2 c1 c2) :
    Setup W W2 W1 δ δ2 δ1 A A2 A1 c2 c1 := by
  obtain ⟨a, b, c, d, e, f, g, i, j⟩ := h
  refine ⟨a.symm, c, b, by rw [d, Finset.union_comm], e.symm, ?_, i, g, by omega⟩
  intro x hx y hy a1 a2 l
  rw [Finset.union_comm]
  exact f y hy x hx a2 a1 (L_symm l)

lemma Fam.join_leaf (h : Setup W W1 W2 δ δ1 δ2 A A1 A2 c1 c2) (g1 : ∀ x ⊆ δ1, A1 x)
    (d1 : δ1.card = 2) (e1 : c1 % 5 = 1 ∨ c1 % 5 = 0) (h2 : Fam G W2 δ2 A2 c2) (c : ℕ) :
    Fam G W δ A c := by
  obtain ⟨-, -, w2, hd, dd, hA, m1, m2, m⟩ := h
  have e1' := cast_leaf e1
  refine ⟨by omega, Or.inr ?_⟩
  obtain ⟨-, ⟨g2, d2, e2⟩ | ⟨g2, d2⟩ | ⟨g2, r⟩ | ⟨g2, r⟩ | ⟨⟨y, hy, g2⟩, r⟩⟩ := h2
  · refine Or.inl ⟨H_branch hd dd hA ?_, by omega⟩
    intro T1 S1' S1 T2 S2' S2 i1 j1 k1 i2 j2 k2 m1 m2 m3 t s' s
    exact Br.leaf d2 (cast_leaf e2) (Br.leaf d1 e1'
      (branch_ll g1 g2 d1 d2 i1 j1 k1 i2 j2 k2 t s' s dd m1 m2 m3).symm).symm
  · refine Or.inl ⟨H_branch hd dd hA ?_, by omega⟩
    intro T1 S1' S1 T2 S2' S2 i1 j1 k1 i2 j2 k2 m1 m2 m3 t s' s
    exact (Br.leaf d1 e1' (branch_nl g2 g1 d2 d1 i2 j2 k2 i1 j1 k1 t s' s _ dd.symm (by omega)
      (by omega) (by omega))).symm
  · refine Or.inr (Or.inl ⟨H2_branch hd dd hA ?_, r.mono w2⟩)
    intro T1 S1 T2 S2 i1 k1 i2 k2 n1 n2 t s
    exact (Br2.leaf d1 e1' (branch2_l g2 m2 g1 d1 i2 k2 i1 k1 t s _ (by omega) (by omega))).symm
  · refine Or.inr (Or.inr (Or.inl ⟨H1_branch hd dd hA ?_, r.mono w2⟩))
    intro T1 T2 k1 k2 n1 t
    exact one_leaf g1 d1 e1' g2 m2 k1 k2 n1 t
  · refine Or.inr (Or.inr (Or.inr ⟨?_, r.mono w2⟩))
    obtain ⟨x, hx, a, l⟩ := leaf_free g1 e1'
    exact ⟨x ∪ y, hd ▸ Finset.union_subset_union hx hy, hA x hx y hy a g2 (l _)⟩

lemma Fam.join_H (h : Setup W W1 W2 δ δ1 δ2 A A1 A2 c1 c2) (g1 : H δ1 A1) (d1 : 3 ≤ δ1.card)
    (h2 : Fam G W2 δ2 A2 c2) (c : ℕ) : Fam G W δ A c := by
  obtain ⟨-, -, w2, hd, dd, hA, m1, m2, m⟩ := h
  refine ⟨by omega, Or.inr ?_⟩
  obtain ⟨-, ⟨g2, d2, e2⟩ | ⟨g2, d2⟩ | ⟨g2, r⟩ | ⟨g2, r⟩ | ⟨⟨y, hy, g2⟩, r⟩⟩ := h2
  · refine Or.inl ⟨H_branch hd dd hA ?_, by omega⟩
    intro T1 S1' S1 T2 S2' S2 i1 j1 k1 i2 j2 k2 m1 m2 m3 t s' s
    exact Br.leaf d2 (cast_leaf e2) (branch_nl g1 g2 d1 d2 i1 j1 k1 i2 j2 k2 t s' s _ dd m1 m2 m3)
  · refine Or.inl ⟨H_branch hd dd hA ?_, by omega⟩
    intro T1 S1' S1 T2 S2' S2 i1 j1 k1 i2 j2 k2 m1 m2 m3 t s' s
    exact branch_nn g1 g2 d1 d2 i1 j1 k1 i2 j2 k2 t s' s _ _ dd m1 m2 m3
  · refine Or.inr (Or.inl ⟨H2_branch hd dd hA ?_, r.mono w2⟩)
    intro T1 S1 T2 S2 i1 k1 i2 k2 n1 n2 t s
    exact (branch2_h g2 m2 g1 d1 i2 k2 i1 k1 t s _ _ (by omega) (by omega)).symm
  · refine Or.inr (Or.inr (Or.inl ⟨H1_branch hd dd hA ?_, r.mono w2⟩))
    intro T1 T2 k1 k2 n1 t
    exact one_H g1 d1 g2 m2 k1 k2 n1 t
  · refine Or.inr (Or.inr (Or.inr ⟨?_, r.mono w2⟩))
    obtain ⟨x, hx, a, l⟩ := H_free g1 d1 c1
    exact ⟨x ∪ y, hd ▸ Finset.union_subset_union hx hy, hA x hx y hy a g2 (l _)⟩

lemma Fam.join_H2 (hW : ¬ Many G W 4) (h : Setup W W1 W2 δ δ1 δ2 A A1 A2 c1 c2) (g1 : H2 δ1 A1)
    (r1 : Many G W1 1) (h1 : Fam G W1 δ1 A1 c1) (h2 : Fam G W2 δ2 A2 c2) (c : ℕ) :
    Fam G W δ A c := by
  have h0 := h
  obtain ⟨dW, w1, w2, hd, dd, hA, m1, m2, m⟩ := h
  have h2' := h2
  obtain ⟨-, ⟨g2, d2, e2⟩ | ⟨g2, d2⟩ | ⟨g2, r⟩ | ⟨g2, r⟩ | ⟨⟨y, hy, g2⟩, r⟩⟩ := h2'
  · exact Fam.join_leaf h0.symm g2 d2 e2 h1 c
  · exact Fam.join_H h0.symm g2 d2 h1 c
  · refine ⟨by omega, Or.inr (Or.inr (Or.inr (Or.inl
      ⟨H1_branch hd dd hA ?_, r1.add r dW w1 w2⟩)))⟩
    intro T1 T2 k1 k2 n1 t
    exact one_22 g1 m1 g2 m2 k1 k2 n1 t
  · refine ⟨by omega, Or.inr (Or.inr (Or.inr (Or.inr ⟨?_, r1.add r dW w1 w2⟩)))⟩
    obtain ⟨x, hx, y, hy, a, a', l⟩ := zero_21 (c1 := c1) (c2 := c2) g1 m1 g2 m2
    exact ⟨x ∪ y, hd ▸ Finset.union_subset_union hx hy, hA x hx y hy a a' l⟩
  · exact absurd (r1.add r dW w1 w2) hW

/-- Joining two families at a vertex. -/
lemma Fam.join (hW : ¬ Many G W 4) (h : Setup W W1 W2 δ δ1 δ2 A A1 A2 c1 c2)
    (h1 : Fam G W1 δ1 A1 c1) (h2 : Fam G W2 δ2 A2 c2) (c : ℕ) : Fam G W δ A c := by
  have rest : Many G W1 2 → Fam G W δ A c := by
    intro r1
    have h2' := h2
    obtain ⟨-, ⟨g2, d2, e2⟩ | ⟨g2, d2⟩ | ⟨g2, r⟩ | ⟨g2, r⟩ | ⟨g2, r⟩⟩ := h2'
    · exact Fam.join_leaf h.symm g2 d2 e2 h1 c
    · exact Fam.join_H h.symm g2 d2 h1 c
    · exact Fam.join_H2 hW h.symm g2 r h2 h1 c
    · exact absurd (r1.add r h.1 h.2.1 h.2.2.1) hW
    · exact absurd (r1.add (r.le (show 2 ≤ 3 by omega)) h.1 h.2.1 h.2.2.1) hW
  have h1' := h1
  obtain ⟨-, ⟨g1, d1, e1⟩ | ⟨g1, d1⟩ | ⟨g1, r⟩ | ⟨g1, r⟩ | ⟨g1, r⟩⟩ := h1'
  · exact Fam.join_leaf h g1 d1 e1 h2 c
  · exact Fam.join_H h g1 d1 h2 c
  · exact Fam.join_H2 hW h g1 r h1 h2 c
  · exact rest r
  · exact rest (r.le (by omega))
end

lemma union_facts {K W : Finset V} (hK : K ⊆ W) (no : ∀ a ∈ K, ∀ b ∈ W, b ∉ K → ¬ G.Adj a b) :
    ins G W = ins G K ∪ ins G (W \ K) ∧ bd G W = bd G K ∪ bd G (W \ K) ∧
      Disjoint (ins G K ∪ bd G K) (ins G (W \ K) ∪ bd G (W \ K)) := by
  refine ⟨?_, ?_, ?_⟩
  · ext e
    induction e with
    | _ a b =>
      have h1 := no a; have h2 := no b
      have := @hK a; have := @hK b; have := G.adj_comm a b
      simp only [Finset.mem_union, mem_ins, Finset.mem_sdiff]; grind
  · ext e
    induction e with
    | _ a b =>
      have h1 := no a; have h2 := no b
      have := @hK a; have := @hK b; have := G.adj_comm a b
      simp only [Finset.mem_union, mem_bd, Finset.mem_sdiff]; grind
  · rw [Finset.disjoint_left]
    intro e
    induction e with
    | _ a b =>
      have h1 := no a; have h2 := no b
      have := @hK a; have := @hK b; have := G.adj_comm a b
      simp only [Finset.mem_union, mem_ins, mem_bd, Finset.mem_sdiff]; grind

lemma union_shuffle {E : Type*} [DecidableEq E] (a b c d x y : Finset E) :
    (a ∪ b) ∪ (c ∪ d) ∪ (x ∪ y) = (a ∪ c ∪ x) ∪ (b ∪ d ∪ y) := by
  ext e; simp only [Finset.mem_union]; tauto

lemma St.card {u : V} {W : Finset V} {N : Finset (Sym2 V)} (h : St G u W N) :
    2 ≤ (bd G W \ N).card := h.2.2.2.1

/-- Joining the states of two parts of `W` without edges between them. -/
lemma St.join {u v : V} {K W : Finset V} {N1 N2 : Finset (Sym2 V)} (hK : K ⊆ W)
    (hv : ∀ W, v ∉ W → ¬ Many G W 4) (hvW : v ∉ W)
    (no : ∀ a ∈ K, ∀ b ∈ W, b ∉ K → ¬ G.Adj a b) (h1 : St G u K N1) (h2 : St G u (W \ K) N2) :
    St G u W (N1 ∪ N2) := by
  have c1 := h1.card
  have c2 := h2.card
  obtain ⟨fi, fb, fd⟩ := union_facts hK no
  obtain ⟨ne1, sub1, u1, s1⟩ := h1
  obtain ⟨ne2, sub2, u2, s2⟩ := h2
  have fdb : Disjoint (bd G K) (bd G (W \ K)) :=
    fd.mono Finset.subset_union_right Finset.subset_union_right
  have hδ : bd G W \ (N1 ∪ N2) = (bd G K \ N1) ∪ (bd G (W \ K) \ N2) := by
    rw [fb]; ext e
    have a1 := @sub1 e; have a2 := @sub2 e
    have a3 : e ∈ bd G K → e ∉ bd G (W \ K) := fun h => Finset.disjoint_left.mp fdb h
    clear s1 s2 u1 u2 ne1 ne2 fi fb fd hv c1 c2
    simp only [Finset.mem_sdiff, Finset.mem_union]; tauto
  have dd : Disjoint (bd G K \ N1) (bd G (W \ K) \ N2) :=
    fdb.mono Finset.sdiff_subset Finset.sdiff_subset
  have cW : (bd G W \ (N1 ∪ N2)).card = (bd G K \ N1).card + (bd G (W \ K) \ N2).card := by
    rw [hδ, Finset.card_union_of_disjoint dd]
  have cc : ∀ (K' : Finset V) (N x : Finset (Sym2 V)), N ⊆ bd G K' → x ⊆ bd G K' \ N →
      (ins G K' ∪ N ∪ x).card = (ins G K').card + N.card + x.card := by
    intro K' N x hN hx
    rw [Finset.card_union_of_disjoint, Finset.card_union_of_disjoint (ins_disj hN)]
    rw [Finset.disjoint_union_left]
    refine ⟨ins_disj (hx.trans Finset.sdiff_subset), ?_⟩
    rw [Finset.disjoint_left]; intro a ha hb; exact (Finset.mem_sdiff.mp (hx hb)).2 ha
  have hA : ∀ x ⊆ bd G K \ N1, ∀ y ⊆ bd G (W \ K) \ N2, UT G u (ins G K ∪ N1 ∪ x) →
      UT G u (ins G (W \ K) ∪ N2 ∪ y) →
      L ((((ins G K).card + N1.card : ℕ) : ZMod 5) + n x (bd G K \ N1))
        ((((ins G (W \ K)).card + N2.card : ℕ) : ZMod 5) + n y (bd G (W \ K) \ N2)) →
      UT G u (ins G W ∪ (N1 ∪ N2) ∪ (x ∪ y)) := by
    intro x hx y hy a1 a2 l
    have key := UT.join a1 a2 (by
      have s1 := hx.trans Finset.sdiff_subset
      have s2 := hy.trans Finset.sdiff_subset
      refine fd.mono ?_ ?_
      · rw [Finset.union_assoc]
        exact Finset.union_subset_union_right (Finset.union_subset sub1 s1)
      · rw [Finset.union_assoc]
        exact Finset.union_subset_union_right (Finset.union_subset sub2 s2)) (by
      apply L_use
      rw [cc K N1 x sub1 hx, cc _ N2 y sub2 hy]
      unfold n at l
      rw [Finset.inter_eq_left.mpr hx, Finset.inter_eq_left.mpr hy] at l
      push_cast at l ⊢
      exact l)
    convert key using 1
    rw [fi]; exact union_shuffle _ _ _ _ _ _
  refine ⟨ne1.mono Finset.subset_union_left, ?_, ?_, ?_⟩
  · rw [fb]; exact Finset.union_subset_union sub1 sub2
  · intro e he; rcases Finset.mem_union.mp he with h | h
    · exact u1 e h
    · exact u2 e h
  exact Fam.join (hv W hvW) ⟨Finset.disjoint_sdiff, hK, Finset.sdiff_subset, hδ, dd, hA, c1, c2, cW⟩
    s1 s2 _

/-- If all connected parts of `W` are good, then all of `W` can be joined at `u`. -/
lemma exists_St {u v : V}
    (hv : ∀ W, v ∉ W → ¬ Many G W 4) :
    ∀ (m : ℕ) (W : Finset V), W.card = m → W.Nonempty → u ∉ W → v ∉ W →
    (∀ K ⊆ W, K.Nonempty → (∀ a ∈ K, ∀ b ∈ W, b ∉ K → ¬ G.Adj a b) → ∃ a ∈ K, G.Adj u a) →
    (∀ K ⊆ W, K.Nonempty → Cn G K → ∀ f ∈ bd G K, Good G K f) → ∃ N, St G u W N := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro W hm ne hu hvW lk hg
    by_cases hW : Cn G W
    · obtain ⟨a, ha, hua⟩ := lk W subset_rfl ne (fun a _ b hb h => absurd hb h)
      have hb : s(u, a) ∈ bd G W := by rw [mem_bd]; exact ⟨hua, Or.inr ⟨hu, ha⟩⟩
      have hd : bd G W \ {s(u, a)} = dl G W s(u, a) := by rw [dl, Finset.sdiff_singleton_eq_erase]
      have conv : ∀ x, Pr G W s(u, a) x → UT G u (ins G W ∪ {s(u, a)} ∪ x) := by
        intro x h
        refine ⟨s(u, a), by simp, ?_⟩
        unfold Pr at h
        convert h using 1
        ext e; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]; tauto
      refine ⟨{s(u, a)}, by simp, by simpa using hb, by simp, ?_⟩
      rw [hd]
      rw [Finset.card_singleton]
      exact (hg W subset_rfl ne hW _ hb).mono conv
    · unfold Cn at hW
      push Not at hW
      obtain ⟨K, hK, neK, hne, no⟩ := hW
      have neD : (W \ K).Nonempty := by
        rw [Finset.sdiff_nonempty]; exact fun h => hne (Finset.Subset.antisymm hK h)
      obtain ⟨N1, h1⟩ := ih K.card (hm ▸ Finset.card_lt_card (hK.ssubset_of_ne hne)) K rfl neK
        (fun h => hu (hK h)) (fun h => hvW (hK h)) (fun J hJ neJ no' => lk J (hJ.trans hK) neJ (by
          intro a ha b hb hbJ
          by_cases hbK : b ∈ K
          · exact no' a ha b hbK hbJ
          · exact no a (hJ ha) b hb hbK)) (fun J hJ => hg J (hJ.trans hK))
      obtain ⟨N2, h2⟩ := ih (W \ K).card (hm ▸ Finset.card_lt_card (by
          refine Finset.sdiff_ssubset hK neK)) (W \ K) rfl neD
        (fun h => hu (Finset.mem_sdiff.mp h).1) (fun h => hvW (Finset.mem_sdiff.mp h).1) (fun J hJ neJ no' =>
          lk J (hJ.trans Finset.sdiff_subset) neJ (by
          intro a ha b hb hbJ h
          by_cases hbK : b ∈ K
          · exact no b hbK a (Finset.mem_sdiff.mp (hJ ha)).1 (Finset.mem_sdiff.mp (hJ ha)).2 h.symm
          · exact no' a ha b (Finset.mem_sdiff.mpr ⟨hb, hbK⟩) hbJ h))
        (fun J hJ => hg J (hJ.trans Finset.sdiff_subset))
      exact ⟨N1 ∪ N2, h1.join hK hv hvW no h2⟩

lemma prop_aux {P B N X Z I : Prop} (h1 : ¬ I) (h2 : N → B) (h3 : X → B ∧ ¬ N) (h4 : Z → ¬ B) :
    P ∨ B ∨ (X ∨ Z) ∧ ¬ (B ∧ ¬ N) ↔ P ∨ ((I ∨ N) ∨ X) ∨ Z ∨ (B ∧ ¬ N) ∧ ¬ X := by
  tauto

/-- Passing from the joined state at `u` to the set `insert u W`. -/
lemma St.lift {u : V} {W : Finset V} {N : Finset (Sym2 V)} (h : St G u W N) (hu : u ∉ W)
    {p : Sym2 V} (hp : p ∈ bd G (insert u W)) (up : u ∈ p) :
    let F := (dl G (insert u W) p).filter fun e => u ∈ e
    let J := (bd G W \ N).filter fun e => u ∈ e
    Disjoint (bd G W \ N) F ∧ dl G (insert u W) p = ((bd G W \ N) ∪ F) \ J ∧
    ∀ x ⊆ bd G W \ N, UT G u (ins G W ∪ N ∪ x) → ∀ z ⊆ F, Pr G (insert u W) p ((x ∪ z) \ J) := by
  intro F J
  obtain ⟨neN, sub, uN, -⟩ := h
  have hF : ∀ e, e ∈ F ↔ (e ≠ p ∧ e ∈ bd G (insert u W)) ∧ u ∈ e := by
    intro e; simp [F, dl]
  have hJ : ∀ e, e ∈ J ↔ (e ∈ bd G W ∧ e ∉ N) ∧ u ∈ e := by intro e; simp [J]
  have f1 : ∀ e, u ∈ e → e ∉ ins G W ∧ (e ∈ bd G W → e ∉ bd G (insert u W)) ∧
      (e ∈ ins G (insert u W) ↔ e ∈ bd G W) := by
    intro e
    induction e with
    | _ a b =>
      simp only [mem_bd, mem_ins, Finset.mem_insert, Sym2.mem_iff]
      have := G.adj_comm a b
      have : ¬ G.Adj a a := G.irrefl
      grind
  have f2 : ∀ e, u ∉ e → (e ∈ bd G (insert u W) ↔ e ∈ bd G W) ∧
      (e ∈ ins G (insert u W) ↔ e ∈ ins G W) := by
    intro e
    induction e with
    | _ a b =>
      simp only [mem_bd, mem_ins, Finset.mem_insert, Sym2.mem_iff]
      grind
  have f3 : ∀ e, e ∈ ins G W → e ∉ bd G W := fun e h h' =>
    Finset.disjoint_left.mp (ins_disj (C := W) subset_rfl) h h'
  have pW : p ∉ ins G W ∧ p ∉ bd G W := ⟨(f1 p up).1, fun h => (f1 p up).2.1 h hp⟩
  refine ⟨?_, ?_, ?_⟩
  · rw [Finset.disjoint_left]; intro e h1 h2
    have h2' := (hF e).mp h2
    exact (f1 e h2'.2).2.1 (Finset.mem_sdiff.mp h1).1 h2'.1.2
  · ext e
    have a1 := @sub e
    have a2 := uN e
    simp only [Finset.mem_sdiff, Finset.mem_union, hF, hJ, dl, Finset.mem_erase]
    by_cases hue : u ∈ e
    · have k := (f1 e hue).2.1
      simp only [hue, and_true]
      clear a2 f1 f2 f3 hF hJ sub uN neN pW hp up
      tauto
    · have b1 := (f2 e hue).1
      have b2 : e ∉ N := fun h => hue (a2 h)
      have b3 : e ≠ p := fun h => hue (h ▸ up)
      simp only [hue, and_false, or_false, not_false_eq_true, and_true, b1, b2, ne_eq, b3,
        true_and]
  · intro x hx a z hz
    have edge : ∀ e, e ∈ bd G W ∨ e ∈ bd G (insert u W) → e ∈ G.edgeSet := by
      intro e; induction e with
      | _ a b => simp only [mem_bd, SimpleGraph.mem_edgeSet]; tauto
    have hz' : ∀ e ∈ z, (e ≠ p ∧ e ∈ bd G (insert u W)) ∧ u ∈ e := fun e h => (hF e).mp (hz h)
    have hx' : ∀ e ∈ x, e ∈ bd G W ∧ e ∉ N := fun e h => Finset.mem_sdiff.mp (hx h)
    clear_value F J
    clear hz hx hF
    have key := (a.add (Z := z ∪ (J \ x)) (by
      intro e he
      rcases Finset.mem_union.mp he with he | he
      · have := hz' e he; exact ⟨this.2, edge e (Or.inr this.1.2)⟩
      · have := (hJ e).mp (Finset.mem_sdiff.mp he).1; exact ⟨this.2, edge e (Or.inl this.1.1)⟩) (by
      rw [Finset.disjoint_left]; intro e h1 h2
      have b1 : u ∈ e ∧ (e ∈ bd G W → e ∈ J \ x) := by
        rcases Finset.mem_union.mp h2 with h | h
        · have := hz' e h
          exact ⟨this.2, fun h' => absurd this.1.2 ((f1 e this.2).2.1 h')⟩
        · exact ⟨((hJ e).mp (Finset.mem_sdiff.mp h).1).2, fun _ => h⟩
      rcases Finset.mem_union.mp h1 with h | h
      · rcases Finset.mem_union.mp h with h | h
        · exact (f1 e b1.1).1 h
        · exact ((hJ e).mp (Finset.mem_sdiff.mp (b1.2 (sub h))).1).1.2 h
      · exact (Finset.mem_sdiff.mp (b1.2 (hx' e h).1)).2 h)).root up (edge p (Or.inr hp)) (by
      intro h
      rcases Finset.mem_union.mp h with h | h
      · rcases Finset.mem_union.mp h with h | h
        · rcases Finset.mem_union.mp h with h | h
          · exact pW.1 h
          · exact pW.2 (sub h)
        · exact pW.2 (hx' p h).1
      · rcases Finset.mem_union.mp h with h | h
        · exact (hz' p h).1.1 rfl
        · exact pW.2 ((hJ p).mp (Finset.mem_sdiff.mp h).1).1.1)
    unfold Pr
    convert key using 1
    ext e
    have h3 := hz' e
    have h4 := hx' e
    have h5 := @sub e
    have h6 := uN e
    have h7 := hJ e
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_sdiff]
    clear key a hz' hx' hJ edge pW sub uN neN
    by_cases hue : u ∈ e
    · have a1 := f1 e hue
      clear f1 f2 f3
      simp only [hue, and_true] at h3 h7
      rw [a1.2.2, h7]
      exact prop_aux a1.1 h5 h4 fun h k => a1.2.1 k (h3 h).2
    · have k1 : e ∉ N := fun h => hue (h6 h)
      have k2 : e ∉ z := fun h => hue (h3 h).2
      have k3 : e ∉ J := fun h => hue (h7.mp h).2
      rw [(f2 e hue).2]
      simp [k1, k2, k3]

end General
section Top
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

lemma St.exists {u : V} {W : Finset V} {N : Finset (Sym2 V)} (h : St G u W N) :
    ∃ x ⊆ bd G W \ N, UT G u (ins G W ∪ N ∪ x) := by
  obtain ⟨-, -, -, d, ⟨h1, -⟩ | ⟨h1, h2⟩ | ⟨h1, -⟩ | ⟨h1, -⟩ | ⟨h1, -⟩⟩ := h
  · exact ⟨∅, by simp, h1 _ (by simp)⟩
  · exact H_nonempty h1 h2
  · exact H2_nonempty h1 d
  · obtain ⟨x, hx, a, -⟩ := h1 _ subset_rfl (by omega) 0
    exact ⟨x, hx, a⟩
  · exact h1

lemma St.good {u : V} {W : Finset V} {N : Finset (Sym2 V)} (h : St G u W N) (hu : u ∉ W)
    (ne : W.Nonempty) {p : Sym2 V} (hp : p ∈ bd G (insert u W)) (up : u ∈ p)
    (hc : 3 ≤ (bd G (insert u W)).card) : Good G (insert u W) p := by
  have cdl : (dl G (insert u W) p).card = (bd G (insert u W)).card - 1 := by
    rw [dl, Finset.card_erase_of_mem hp]
  have c2 := h.card
  obtain ⟨d, e, key⟩ := h.lift hu hp up
  have weak : ∀ A0 : Finset (Sym2 V) → Prop, H2 (bd G W \ N) A0 →
      (∀ x ⊆ bd G W \ N, A0 x → UT G u (ins G W ∪ N ∪ x)) →
      H2 (dl G (insert u W) p) (Pr G (insert u W) p) := by
    intro A0 h1 hA
    rw [e]
    exact H2_closes (H2_ups h1 c2 _
      (fun x => Pr G (insert u W) p (x \ (bd G W \ N).filter fun e => u ∈ e)) d
      fun x hx a => key x hx (hA x hx a)) fun x _ hx => hx
  have tight : H2 (dl G (insert u W) p) (Pr G (insert u W) p) →
      (bd G (insert u W)).card = 3 → Good G (insert u W) p := by
    intro hw h3
    by_cases hr : (ins G (insert u W)).card % 5 = 0 ∨ (ins G (insert u W)).card % 5 = 4
    · exact ⟨by omega, Or.inl ⟨H2_two hw (by omega), by omega, by omega⟩⟩
    · push Not at hr
      refine ⟨by omega, Or.inr (Or.inr (Or.inl ⟨hw, {insert u W}, by simp, ?_, by simp⟩))⟩
      intro K hK
      rw [Finset.mem_singleton] at hK
      subst hK
      refine ⟨⟨?_, h3, hr⟩, subset_rfl⟩
      rw [Finset.card_insert_of_notMem hu]
      have := ne.card_pos
      omega
  have sW := Finset.subset_insert u W
  obtain ⟨-, -, -, -, ⟨h1, -, -⟩ | ⟨h1, h2⟩ | ⟨h1, r⟩ | ⟨h1, r⟩ | ⟨⟨x, hx, a⟩, r⟩⟩ := h
  · have full : ∀ y ⊆ dl G (insert u W) p, Pr G (insert u W) p y := fun y hy => by
      rw [e] at hy
      have k := key (y ∩ (bd G W \ N)) Finset.inter_subset_right (h1 _ Finset.inter_subset_right)
        (y ∩ (dl G (insert u W) p).filter fun e => u ∈ e) Finset.inter_subset_right
      convert k using 1
      ext a
      have := @hy a
      simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_inter] at this ⊢
      tauto
    by_cases h3 : (bd G (insert u W)).card = 3
    · exact tight (H2_full full) h3
    · exact ⟨by omega, Or.inr (Or.inl ⟨H_full full, by omega⟩)⟩
  · by_cases h3 : (bd G (insert u W)).card = 3
    · exact tight (weak _ (H2_of_H h1 h2) fun _ _ a => a) h3
    · refine ⟨by omega, Or.inr (Or.inl ⟨?_, by omega⟩)⟩
      rw [e]
      exact H_closes (H_ups h1 h2 _
        (fun x => Pr G (insert u W) p (x \ (bd G W \ N).filter fun e => u ∈ e)) d key)
        fun x _ hx => hx
  · exact ⟨by omega, Or.inr (Or.inr (Or.inl ⟨weak _ h1 fun _ _ a => a, r.mono sW⟩))⟩
  · refine ⟨by omega, Or.inr (Or.inr (Or.inr (Or.inl ⟨?_, r.mono sW⟩)))⟩
    rw [e]
    exact H1_lift h1 (by omega) d key
  · refine ⟨by omega, Or.inr (Or.inr (Or.inr (Or.inr ⟨⟨_, ?_, key x hx a ∅ (by simp)⟩, r.mono sW⟩)))⟩
    rw [e]
    exact Finset.sdiff_subset_sdiff (Finset.union_subset_union hx (by simp)) subset_rfl

omit [Fintype V] [DecidableRel G.Adj] in
/-- In a connected set every part that is closed after the removal of `u` has a neighbour `u`. -/
lemma cn_link {C : Finset V} {u : V} (hC : Cn G C) (hu : u ∈ C) : ∀ K ⊆ C.erase u, K.Nonempty →
    (∀ a ∈ K, ∀ b ∈ C.erase u, b ∉ K → ¬ G.Adj a b) → ∃ a ∈ K, G.Adj u a := by
  intro K hK ne no
  obtain ⟨a, ha, b, hb, hbK, hab⟩ := hC K (hK.trans (Finset.erase_subset _ _)) ne
    (fun h => by have := hK (h ▸ hu); simp at this)
  by_cases hbu : b = u
  · exact ⟨a, ha, hbu ▸ hab.symm⟩
  · exact absurd hab (no a ha b (Finset.mem_erase.mpr ⟨hbu, hb⟩) hbK)

lemma good_gen (hc : ∀ C : Finset V, C.Nonempty → Cᶜ.Nonempty → 3 ≤ (bd G C).card) {v : V}
    (hv : ∀ W, v ∉ W → ¬ Many G W 4) :
    ∀ (m : ℕ) (C : Finset V) (p : Sym2 V), C.card = m → Cn G C → p ∈ bd G C → v ∉ C →
      Good G C p := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro C p hm hC hp hvC
    obtain ⟨u, w, rfl, hu, hw, huv⟩ : ∃ u w, p = s(u, w) ∧ u ∈ C ∧ w ∉ C ∧ G.Adj u w := by
      induction p with
      | _ a b =>
        rw [mem_bd] at hp
        rcases hp with ⟨h, ⟨ha, hb⟩ | ⟨ha, hb⟩⟩
        · exact ⟨a, b, rfl, ha, hb, h⟩
        · exact ⟨b, a, Sym2.eq_swap, hb, ha, h.symm⟩
    rcases Finset.eq_empty_or_nonempty (C.erase u) with h0 | ne
    · obtain rfl : C = {u} := by
        rw [← Finset.insert_erase hu, h0]; rfl
      have full : ∀ x ⊆ dl G {u} s(u, w), Pr G {u} s(u, w) x := by
        intro x hx
        have hx' : ∀ e ∈ insert s(u, w) x, u ∈ e ∧ e ∈ G.edgeSet := by
          intro e he
          have h1 : e ∈ bd G {u} := by
            rcases Finset.mem_insert.mp he with rfl | he
            · exact hp
            · exact Finset.mem_of_mem_erase (hx he)
          rw [bd_single, SimpleGraph.mem_incidenceFinset] at h1
          exact ⟨h1.2, h1.1⟩
        unfold Pr
        rw [ins_single, Finset.empty_union]
        rcases Finset.eq_empty_or_nonempty x with rfl | nx
        · exact ⟨{s(u, w)}, ∅, by simp, by simp, by simp, by simp, Conn.single huv, Tiled.nil⟩
        · exact (UT.of_star (fun e he => hx' e (Finset.mem_insert_of_mem he)) nx).root (by simp)
            huv (fun h => by have := hx h; simp [dl] at this)
      have cd : (dl G {u} s(u, w)).card = (bd G {u}).card - 1 := by
        rw [dl, Finset.card_erase_of_mem hp]
      have := hc {u} (by simp) ⟨v, by simpa using hvC⟩
      by_cases h3 : (bd G {u}).card = 3
      · exact ⟨by omega, Or.inl ⟨full, by omega, by simp [ins_single]⟩⟩
      · exact ⟨by omega, Or.inr (Or.inl ⟨H_full full, by omega⟩)⟩
    · have huW : u ∉ C.erase u := by simp
      have hvW : v ∉ C.erase u := fun h => hvC (Finset.mem_of_mem_erase h)
      obtain ⟨N, hN⟩ := exists_St (G := G) (u := u) hv _ (C.erase u) rfl ne huW hvW (cn_link hC hu)
        (fun K hK _ cK f hf => ih K.card
          (hm ▸ (Finset.card_le_card hK).trans_lt (Finset.card_erase_lt_of_mem hu)) K f rfl cK hf
          (fun h => hvW (hK h)))
      have eC : insert u (C.erase u) = C := Finset.insert_erase hu
      have g := hN.good huW ne (p := s(u, w)) (by rwa [eC]) (by simp)
        (by rw [eC]; exact hc C ⟨u, hu⟩ ⟨v, by simpa using hvC⟩)
      rwa [eC] at g

lemma UT.partition {v : V} {Y : Finset (Sym2 V)} (h : UT G v Y) (hY : Y ⊆ G.edgeFinset)
    (hv : ∀ e ∈ G.edgeFinset, v ∉ e → e ∈ Y) : HasSPartition G 5 := by
  have key := h.add (Z := G.edgeFinset \ Y) (by
    intro e he
    rw [Finset.mem_sdiff] at he
    refine ⟨?_, SimpleGraph.mem_edgeFinset.mp he.1⟩
    by_contra h; exact he.2 (hv e he.1 h)) Finset.disjoint_sdiff
  rw [Finset.union_sdiff_of_subset hY] at key
  obtain ⟨e, -, R, M, hE, d, he, c, cR, tM⟩ := key
  obtain ⟨k, P, h1, h2, h3, h4, h5⟩ := exists_parts tM cR (Finset.card_pos.mpr ⟨e, he⟩) c d.symm
  exact ⟨k + 1, P, h1, h2, by rw [h3, Finset.union_comm, ← hE, SimpleGraph.coe_edgeFinset], h4, h5⟩

omit [Fintype V] [DecidableEq V] in
lemma hasSPartition_of_subsingleton [Subsingleton V] (G : SimpleGraph V) (s : ℕ) :
    HasSPartition G s := by
  refine ⟨0, Fin.elim0, fun i => i.elim0, fun i => i.elim0, ?_, fun i => i.elim0,
    fun i => i.elim0⟩
  ext e; induction e with
  | _ a b =>
    simp only [Set.iUnion_of_empty, Set.mem_empty_iff_false, SimpleGraph.mem_edgeSet, false_iff]
    exact fun h => h.ne (Subsingleton.elim a b)

/-- **General theorem.** If every edge cut has at least three edges, and there is a vertex `v` such
that no four pairwise disjoint hard sets avoid `v`, then the graph has a 5-partition. -/
theorem five_partition_of_root (hc : ∀ C : Finset V, C.Nonempty → Cᶜ.Nonempty → 3 ≤ (bd G C).card)
    (v : V) (hv : ∀ W, v ∉ W → ¬ Many G W 4) :
    HasSPartition G 5 := by
  rcases subsingleton_or_nontrivial V with hV | hV
  · exact hasSPartition_of_subsingleton G 5
  have mW : ∀ a, a ∈ Finset.univ.erase v ↔ a ≠ v := fun a => by simp
  obtain ⟨w, hw⟩ := exists_ne v
  have neW : (Finset.univ.erase v).Nonempty := ⟨w, by simp [hw]⟩
  have hvW : v ∉ Finset.univ.erase v := by simp
  have lk : ∀ K ⊆ Finset.univ.erase v, K.Nonempty →
      (∀ a ∈ K, ∀ b ∈ Finset.univ.erase v, b ∉ K → ¬ G.Adj a b) → ∃ a ∈ K, G.Adj v a := by
    intro K hK ne no
    by_contra hcon
    push Not at hcon
    have hvK : v ∉ K := fun h => hvW (hK h)
    have cl : ∀ a ∈ K, ∀ b, G.Adj a b → b ∈ K := by
      intro a ha b hab
      by_contra hb
      by_cases hbv : b = v
      · exact hcon a ha (hbv ▸ hab.symm)
      · exact no a ha b ((mW b).mpr hbv) hb hab
    have b0 : bd G K = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro e
      induction e with
      | _ a b =>
        rw [mem_bd]
        rintro ⟨h, ⟨ha, hb⟩ | ⟨ha, hb⟩⟩
        · exact hb (cl a ha b h)
        · exact ha (cl b hb a h.symm)
    have := hc K ne ⟨v, by simpa using hvK⟩
    rw [b0] at this; simp at this
  have insub : ∀ K : Finset V, ins G K ⊆ G.edgeFinset := fun K => Finset.filter_subset _ _
  have bdsub : ∀ K : Finset V, bd G K ⊆ G.edgeFinset := fun K => Finset.filter_subset _ _
  have cover : ∀ e ∈ G.edgeFinset, v ∉ e → e ∈ ins G (Finset.univ.erase v) := by
    intro e
    induction e with
    | _ a b =>
      rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, mem_ins, mW, mW, Sym2.mem_iff]
      intro h h'
      exact ⟨h, fun e => h' (Or.inl e.symm), fun e => h' (Or.inr e.symm)⟩
  obtain ⟨N, hN⟩ := exists_St (G := G) (u := v) hv _ _ rfl neW hvW hvW lk
    (fun K hK _ cK f hf => good_gen hc hv _ K f rfl cK hf (fun h => hvW (hK h)))
  obtain ⟨x, hx, h⟩ := hN.exists
  refine h.partition ?_ fun e he hve =>
    Finset.mem_union_left _ (Finset.mem_union_left _ (cover e he hve))
  refine Finset.union_subset (Finset.union_subset (insub _) (hN.2.1.trans (bdsub _))) ?_
  exact (hx.trans Finset.sdiff_subset).trans (bdsub _)

/-- Posi-modularity of the edge boundary. -/
lemma bd_posi (A B : Finset V) :
    (bd G (A \ B)).card + (bd G (B \ A)).card ≤ (bd G A).card + (bd G B).card := by
  have h1 : bd G (A \ B) ∪ bd G (B \ A) ⊆ bd G A ∪ bd G B := by
    intro e
    induction e with
    | _ a b => simp only [Finset.mem_union, mem_bd, Finset.mem_sdiff]; tauto
  have h2 : bd G (A \ B) ∩ bd G (B \ A) ⊆ bd G A ∩ bd G B := by
    intro e
    induction e with
    | _ a b => simp only [Finset.mem_inter, mem_bd, Finset.mem_sdiff]; tauto
  have := Finset.card_le_card h1
  have := Finset.card_le_card h2
  have := Finset.card_union_add_card_inter (bd G (A \ B)) (bd G (B \ A))
  have := Finset.card_union_add_card_inter (bd G A) (bd G B)
  omega

/-- Submodularity of the edge boundary. -/
lemma bd_sub (A B : Finset V) :
    (bd G (A ∩ B)).card + (bd G (A ∪ B)).card ≤ (bd G A).card + (bd G B).card := by
  have h1 : bd G (A ∩ B) ∪ bd G (A ∪ B) ⊆ bd G A ∪ bd G B := by
    intro e
    induction e with
    | _ a b => simp only [Finset.mem_union, mem_bd, Finset.mem_inter]; tauto
  have h2 : bd G (A ∩ B) ∩ bd G (A ∪ B) ⊆ bd G A ∩ bd G B := by
    intro e
    induction e with
    | _ a b => simp only [Finset.mem_inter, mem_bd, Finset.mem_union]; tauto
  have := Finset.card_le_card h1
  have := Finset.card_le_card h2
  have := Finset.card_union_add_card_inter (bd G (A ∩ B)) (bd G (A ∪ B))
  have := Finset.card_union_add_card_inter (bd G A) (bd G B)
  omega

/-- For disjoint `A`, `B`: every edge at one of them leaves the union or joins the two. -/
lemma bd_disj {A B : Finset V} (d : Disjoint A B) :
    (bd G A).card + (bd G B).card = (bd G (A ∪ B)).card + 2 * (bd G A ∩ bd G B).card := by
  have h1 : bd G A ∪ bd G B = bd G (A ∪ B) ∪ (bd G A ∩ bd G B) := by
    ext e
    induction e with
    | _ a b =>
      have h1 : a ∈ A → a ∉ B := fun h => Finset.disjoint_left.mp d h
      have h2 : b ∈ A → b ∉ B := fun h => Finset.disjoint_left.mp d h
      simp only [Finset.mem_union, Finset.mem_inter, mem_bd]; tauto
  have h2 : Disjoint (bd G (A ∪ B)) (bd G A ∩ bd G B) := by
    rw [Finset.disjoint_left]
    intro e
    induction e with
    | _ a b =>
      have h1 : a ∈ A → a ∉ B := fun h => Finset.disjoint_left.mp d h
      have h2 : b ∈ A → b ∉ B := fun h => Finset.disjoint_left.mp d h
      simp only [Finset.mem_union, Finset.mem_inter, mem_bd]; tauto
  have h3 := Finset.card_union_add_card_inter (bd G A) (bd G B)
  rw [h1, Finset.card_union_of_disjoint h2] at h3
  omega

/-- 3-edge cuts of a graph without smaller cuts do not cross. -/
lemma no_cross (hc : ∀ C : Finset V, C.Nonempty → Cᶜ.Nonempty → 3 ≤ (bd G C).card)
    {A B : Finset V} (hA : (bd G A).card = 3) (hB : (bd G B).card = 3) (h1 : (A ∩ B).Nonempty)
    (h2 : (A \ B).Nonempty) (h3 : (B \ A).Nonempty) (h4 : (A ∪ B)ᶜ.Nonempty) : False := by
  obtain ⟨o, ho⟩ := h4
  rw [Finset.mem_compl, Finset.mem_union, not_or] at ho
  have co : ∀ C : Finset V, o ∉ C → Cᶜ.Nonempty := fun C h => ⟨o, Finset.mem_compl.mpr h⟩
  have b1 := hc _ h1 (co _ fun h => ho.1 (Finset.mem_inter.mp h).1)
  have b2 := hc _ h2 (co _ fun h => ho.1 (Finset.mem_sdiff.mp h).1)
  have b3 := hc _ h3 (co _ fun h => ho.2 (Finset.mem_sdiff.mp h).1)
  have b4 := hc (A ∪ B) (h1.mono (Finset.inter_subset_left.trans Finset.subset_union_left))
    (co _ fun h => (Finset.mem_union.mp h).elim ho.1 ho.2)
  have b5 := bd_posi (G := G) A B
  have b6 := bd_sub (G := G) A B
  have b7 := bd_disj (G := G) (Finset.disjoint_sdiff_inter A B)
  rw [Finset.sdiff_union_inter] at b7
  omega

/-- If there are no five pairwise disjoint hard sets, then some vertex can serve as a root. -/
lemma exists_root [Nonempty V]
    (hc : ∀ C : Finset V, C.Nonempty → Cᶜ.Nonempty → 3 ≤ (bd G C).card)
    (h : ∀ S : Finset (Finset V), S.card = 5 → (∀ K ∈ S, Hard G K) →
      ¬ ∀ K ∈ S, ∀ K' ∈ S, K ≠ K' → Disjoint K K') :
    ∃ v, ∀ W, v ∉ W → ¬ Many G W 4 := by
  classical
  by_cases ex : ∃ K, Hard G K
  swap
  · refine ⟨Classical.arbitrary V, fun W _ ⟨S, c, h1, _⟩ => ?_⟩
    obtain ⟨K, hK⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
    exact ex ⟨K, (h1 K hK).1⟩
  obtain ⟨K0, t0, hmin⟩ := Finset.exists_min_image (Finset.univ.filter fun K => Hard G K)
    Finset.card (by obtain ⟨K, hK⟩ := ex; exact ⟨K, by simpa using hK⟩)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at t0 hmin
  obtain ⟨v, hv⟩ := Finset.card_pos.mp (by have := t0.1; omega : 0 < K0.card)
  have sub : ∀ K, Hard G K → v ∉ K → ¬ K ⊆ K0 := fun K t hvK hs =>
    hvK (Finset.eq_of_subset_of_card_le hs (hmin K t) ▸ hv)
  have key : ∀ K1 K2, Hard G K1 → Hard G K2 → v ∉ K1 → v ∉ K2 → Disjoint K1 K2 →
      Disjoint K1 K0 := by
    intro K1 K2 t1 t2 v1 v2 d
    by_contra hnd
    rw [Finset.disjoint_iff_inter_eq_empty, ← ne_eq, Finset.ne_empty_iff_nonempty] at hnd
    refine no_cross hc t1.2.1 t0.2.1 hnd (Finset.sdiff_nonempty.mpr (sub K1 t1 v1))
      ⟨v, Finset.mem_sdiff.mpr ⟨hv, v1⟩⟩ ?_
    obtain ⟨a, ha, ha'⟩ := Finset.not_subset.mp (sub K2 t2 v2)
    refine ⟨a, ?_⟩
    rw [Finset.mem_compl, Finset.mem_union, not_or]
    exact ⟨fun h => Finset.disjoint_left.mp d h ha, ha'⟩
  refine ⟨v, fun W hvW ⟨S, c, h1, h2⟩ => ?_⟩
  have av : ∀ K ∈ S, v ∉ K := fun K hK hvK => hvW ((h1 K hK).2 hvK)
  have far : ∀ K ∈ S, Disjoint K K0 := by
    intro K hK
    obtain ⟨K', hK', ne⟩ := Finset.exists_mem_ne (by omega : 1 < S.card) K
    exact key K K' (h1 K hK).1 (h1 K' hK').1 (av K hK) (av K' hK') (h2 K hK K' hK' ne.symm)
  have h0 : K0 ∉ S := fun k => av K0 k hv
  refine h (insert K0 S) (by rw [Finset.card_insert_of_notMem h0, c]) ?_ ?_
  · intro K hK
    rcases Finset.mem_insert.mp hK with rfl | hK
    · exact t0
    · exact (h1 K hK).1
  · intro K hK K' hK' ne
    rcases Finset.mem_insert.mp hK with e | k <;>
      rcases Finset.mem_insert.mp hK' with e' | k'
    · exact absurd (e.trans e'.symm) ne
    · exact e ▸ (far K' k').symm
    · exact e' ▸ far K k
    · exact h2 K k K' k' ne

/-- In a 3-edge-connected graph every edge cut has at least three edges. -/
lemma three_le_bd (h3 : G.IsEdgeConnected 3) {C : Finset V} (ne : C.Nonempty)
    (ne' : Cᶜ.Nonempty) : 3 ≤ (bd G C).card := by
  by_contra hlt
  obtain ⟨a, ha⟩ := ne
  obtain ⟨b, hb⟩ := ne'
  have hs : ((bd G C : Finset (Sym2 V)) : Set (Sym2 V)).encard < 3 := by
    rw [Set.encard_coe_eq_coe_finsetCard]; exact_mod_cast not_le.mp hlt
  obtain ⟨p⟩ := h3 a b hs
  have key : ∀ x y : V, (G.deleteEdges (bd G C : Set (Sym2 V))).Walk x y → x ∈ C → y ∈ C := by
    intro x y q
    induction q with
    | nil => exact id
    | cons h q ih =>
      intro hx
      apply ih
      rw [SimpleGraph.deleteEdges_adj] at h
      by_contra hy
      exact h.2 (by rw [Finset.mem_coe, mem_bd]; exact ⟨h.1, Or.inl ⟨hx, hy⟩⟩)
  exact (Finset.mem_compl.mp hb) (key a b p ha)

/-- **Main theorem.** Let `G` be a finite simple 3-edge-connected graph.  Call a vertex set hard if
it has at least two vertices, exactly three edges leave it, and the number of edges inside it is
congruent to 1, 2 or 3 modulo 5.  If `G` does not have five pairwise disjoint hard sets, then `G`
has a 5-partition: its edges can be divided into connected subgraphs with exactly five edges each,
except that one last part may have between one and five edges. -/
theorem five_partition_of_no_five_hard (G : SimpleGraph V) [DecidableRel G.Adj]
    (h3 : G.IsEdgeConnected 3)
    (h : ∀ S : Finset (Finset V), S.card = 5 → (∀ K ∈ S, Hard G K) →
      ¬ ∀ K ∈ S, ∀ K' ∈ S, K ≠ K' → Disjoint K K') : HasSPartition G 5 := by
  rcases isEmpty_or_nonempty V with hV | hV
  · exact hasSPartition_of_subsingleton G 5
  have hc : ∀ C : Finset V, C.Nonempty → Cᶜ.Nonempty → 3 ≤ (bd G C).card := fun C a b =>
    three_le_bd h3 a b
  obtain ⟨v, hv⟩ := exists_root hc h
  exact five_partition_of_root hc v hv

/-- **Arbitrarily nested 3-edge cuts.** A finite simple 3-edge-connected graph has a 5-partition if
for every edge cut with exactly three edges and at least two vertices on both sides, each side has a
number of internal edges congruent to 0 or 4 modulo 5.  There is no limit on the number of such cuts
or on how they are nested. -/
theorem five_partition_of_easy_three_cuts (G : SimpleGraph V) [DecidableRel G.Adj]
    (h3 : G.IsEdgeConnected 3)
    (h : ∀ C : Finset V, 2 ≤ C.card → 2 ≤ Cᶜ.card → (bd G C).card = 3 →
      (ins G C).card % 5 = 0 ∨ (ins G C).card % 5 = 4) : HasSPartition G 5 :=
  five_partition_of_no_five_hard G h3 fun S c a d => by
    obtain ⟨A, hA, B, hB, ne⟩ := Finset.one_lt_card.mp (by omega : 1 < S.card)
    have h1 : B ⊆ Aᶜ := fun x hx => by
      rw [Finset.mem_compl]; exact fun h => Finset.disjoint_left.mp (d A hA B hB ne) h hx
    have a1 := a A hA
    exact (h A a1.1 ((a B hB).1.trans (Finset.card_le_card h1)) a1.2.1).elim a1.2.2.1 a1.2.2.2

/-- Special case: no five pairwise disjoint vertex sets, each with at least two vertices and each
with exactly three edges leaving it. -/
theorem three_edge_connected_has_five_partition (G : SimpleGraph V) [DecidableRel G.Adj]
    (h3 : G.IsEdgeConnected 3)
    (h : ∀ S : Finset (Finset V), S.card = 5 → (∀ K ∈ S, 2 ≤ K.card ∧ (bd G K).card = 3) →
      ¬ ∀ K ∈ S, ∀ K' ∈ S, K ≠ K' → Disjoint K K') : HasSPartition G 5 :=
  five_partition_of_no_five_hard G h3 fun S c a =>
    h S c fun K hK => ⟨(a K hK).1, (a K hK).2.1⟩

/-- Special case: every finite simple 3-edge-connected graph in which each edge cut with exactly
three edges separates a single vertex from the rest has a 5-partition. -/
theorem five_partition_of_trivial_three_cuts (G : SimpleGraph V) [DecidableRel G.Adj]
    (h3 : G.IsEdgeConnected 3)
    (h : ∀ C : Finset V, (bd G C).card = 3 → C.card = 1 ∨ Cᶜ.card = 1) : HasSPartition G 5 := by
  refine three_edge_connected_has_five_partition G h3 fun S c a d => ?_
  obtain ⟨A, hA, B, hB, ne⟩ := Finset.one_lt_card.mp (by omega : 1 < S.card)
  have h1 : B ⊆ Aᶜ := fun x hx => by
    rw [Finset.mem_compl]; exact fun h => Finset.disjoint_left.mp (d A hA B hB ne) h hx
  have := Finset.card_le_card h1
  have := h A (a A hA).2
  have := (a A hA).1
  have := (a B hB).1
  omega

end Top
section Cubic
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

variable (G) in
/-- Every cut with at least two vertices on both sides has at least four edges. -/
def Cut4 : Prop := ∀ C : Finset V, 2 ≤ C.card → 2 ≤ Cᶜ.card → 4 ≤ (bd G C).card

variable (G) in
/-- `G` is cyclically 4-edge-connected: every edge cut that separates two cycles (that is, both
sides `C` and `Cᶜ` induce a subgraph containing a cycle) has at least four edges. -/
def IsCyclicallyFourEdgeConnected : Prop :=
  ∀ C : Finset V, ¬ (G.induce (C : Set V)).IsAcyclic →
    ¬ (G.induce ((Cᶜ : Finset V) : Set V)).IsAcyclic → 4 ≤ (bd G C).card

lemma handshake (h3 : G.IsRegularOfDegree 3) (C : Finset V) :
    3 * C.card = 2 * (ins G C).card + (bd G C).card := by
  have h1 : ∑ v ∈ C, (G.edgeFinset.filter fun e => v ∈ e).card =
      ∑ e ∈ G.edgeFinset, (C.filter fun v => v ∈ e).card :=
    Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (fun v e => v ∈ e)
  have h2 : ∀ v ∈ C, (G.edgeFinset.filter fun e => v ∈ e).card = 3 := by
    intro v _
    rw [← h3 v, ← SimpleGraph.card_incidenceFinset_eq_degree]
    congr 1; ext e; simp [SimpleGraph.mem_incidenceFinset, SimpleGraph.incidenceSet]
  rw [Finset.sum_congr rfl h2, Finset.sum_const, smul_eq_mul] at h1
  have h4 : ∀ e ∈ G.edgeFinset, (C.filter fun v => v ∈ e).card =
      2 * (if e ∈ ins G C then 1 else 0) + (if e ∈ bd G C then 1 else 0) := by
    intro e
    induction e with
    | _ a b =>
      intro he
      rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at he
      have e1 : (C.filter fun v => v ∈ s(a, b)) =
          (if a ∈ C then {a} else ∅) ∪ (if b ∈ C then {b} else ∅) := by
        ext x
        rw [Finset.mem_filter, Sym2.mem_iff, Finset.mem_union]
        by_cases ha : a ∈ C <;> by_cases hb : b ∈ C <;> simp only [ha, hb, ite_true, ite_false,
          Finset.mem_singleton, Finset.notMem_empty] <;> grind
      rw [e1]
      simp only [mem_ins, mem_bd]
      by_cases ha : a ∈ C <;> by_cases hb : b ∈ C <;> simp [ha, hb, he]
      exact Finset.card_pair he.ne
  rw [Finset.sum_congr rfl h4, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.card_filter,
    ← Finset.card_filter] at h1
  have f1 : (G.edgeFinset.filter fun e => e ∈ ins G C) = ins G C := by
    rw [Finset.filter_mem_eq_inter, Finset.inter_eq_right]; exact Finset.filter_subset _ _
  have f2 : (G.edgeFinset.filter fun e => e ∈ bd G C) = bd G C := by
    rw [Finset.filter_mem_eq_inter, Finset.inter_eq_right]; exact Finset.filter_subset _ _
  rw [f1, f2] at h1
  omega

lemma acyclic_ins {C : Finset V} (h : (G.induce (C : Set V)).IsAcyclic) (ne : C.Nonempty) :
    (ins G C).card + 1 ≤ C.card := by
  have : Nonempty (C : Set V) := ⟨⟨ne.choose, ne.choose_spec⟩⟩
  have h1 := h.ncard_edgeSet_add_one_le_card
  have h2 : (ins G C : Set (Sym2 V)) = Sym2.map (Subtype.val) '' (G.induce (C : Set V)).edgeSet := by
    ext e
    induction e with
    | _ a b =>
      rw [Finset.mem_coe, mem_ins]
      constructor
      · rintro ⟨h, ha, hb⟩
        exact ⟨s(⟨a, ha⟩, ⟨b, hb⟩), h, rfl⟩
      · rintro ⟨f, hf, he⟩
        induction f with
        | _ c d =>
          have hcd : G.Adj c.1 d.1 := hf
          rw [Sym2.map_mk, Sym2.eq_iff] at he
          rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact ⟨hcd, c.2, d.2⟩
          · exact ⟨hcd.symm, d.2, c.2⟩
  have h3 : (ins G C).card = (G.induce (C : Set V)).edgeSet.ncard := by
    rw [← Set.ncard_coe_finset, h2, Set.ncard_image_of_injective _
      (Sym2.map.injective Subtype.val_injective)]
  rw [h3]
  simpa using h1

lemma bd_compl (C : Finset V) : bd G Cᶜ = bd G C := by
  ext e
  induction e with
  | _ a b => simp only [mem_bd, Finset.mem_compl]; tauto

lemma cut4_of_cyclic (h3 : G.IsRegularOfDegree 3) (h : IsCyclicallyFourEdgeConnected G) :
    Cut4 G := by
  have key : ∀ C : Finset V, 2 ≤ C.card → (G.induce (C : Set V)).IsAcyclic →
      4 ≤ (bd G C).card := by
    intro C c hC
    have h1 := handshake h3 C
    have h2 := acyclic_ins hC (Finset.card_pos.mp (by omega))
    omega
  intro C c c'
  by_cases a1 : (G.induce (C : Set V)).IsAcyclic
  · exact key C c a1
  by_cases a2 : (G.induce ((Cᶜ : Finset V) : Set V)).IsAcyclic
  · rw [← bd_compl]; exact key _ c' a2
  exact h C a1 a2

lemma five_partition_of_cut4 (hdeg : ∀ v, 3 ≤ G.degree v) (h4 : Cut4 G) :
    HasSPartition G 5 := by
  rcases isEmpty_or_nonempty V with hV | ⟨⟨v⟩⟩
  · exact hasSPartition_of_subsingleton G 5
  have hs : ∀ C : Finset V, C.card = 1 → 3 ≤ (bd G C).card := by
    intro C h
    obtain ⟨u, rfl⟩ := Finset.card_eq_one.mp h
    rw [bd_single, SimpleGraph.card_incidenceFinset_eq_degree]; exact hdeg u
  refine five_partition_of_root (fun C ne ne' => ?_) v fun W _ ⟨S, c, a, d⟩ => ?_
  · have p1 := ne.card_pos
    have p2 := ne'.card_pos
    by_cases c1 : C.card = 1
    · exact hs C c1
    by_cases c2 : Cᶜ.card = 1
    · rw [← bd_compl]; exact hs _ c2
    have := h4 C (by omega) (by omega)
    omega
  · obtain ⟨K1, hK1, K2, hK2, ne⟩ := Finset.one_lt_card.mp (by omega : 1 < S.card)
    have t1 := (a K1 hK1).1
    have t2 := (a K2 hK2).1
    have d := d K1 hK1 K2 hK2 ne
    have h1 : K2 ⊆ K1ᶜ := fun x hx => by
      rw [Finset.mem_compl]; exact fun h => Finset.disjoint_left.mp d h hx
    have := Finset.card_le_card h1
    have := h4 K1 t1.1 (t2.1.trans this)
    have := t1.2.1
    omega

/-- **Cubic case.** Every cyclically 4-edge-connected cubic graph has a 5-partition. -/
theorem cyclically_four_edge_connected_cubic_has_five_partition
    (G : SimpleGraph V) [DecidableRel G.Adj] (h3 : G.IsRegularOfDegree 3)
    (h : IsCyclicallyFourEdgeConnected G) : HasSPartition G 5 :=
  five_partition_of_cut4 (fun v => (h3 v).ge) (cut4_of_cyclic h3 h)

/-- **Cubic graphs with nested 3-edge cuts.** A finite simple 3-edge-connected cubic graph has a
5-partition if for every edge cut with exactly three edges and at least two vertices on both sides,
each side has a number of vertices congruent to 1 or 7 modulo 10. -/
theorem five_partition_of_cubic_easy_three_cuts (G : SimpleGraph V) [DecidableRel G.Adj]
    (hr : G.IsRegularOfDegree 3) (h3 : G.IsEdgeConnected 3)
    (h : ∀ C : Finset V, 2 ≤ C.card → 2 ≤ Cᶜ.card → (bd G C).card = 3 →
      C.card % 10 = 1 ∨ C.card % 10 = 7) :
    HasSPartition G 5 := by
  refine five_partition_of_easy_three_cuts G h3 fun C c c' b => ?_
  have h1 := handshake hr C
  have h2 := h C c c' b
  omega

end Cubic
section Controls

/-- Sanity check of the definition: two disjoint edges have no 2-partition, although the number of
edges is right, because the pieces must be connected. -/
theorem control_two_disjoint_edges :
    ¬ HasSPartition (SimpleGraph.fromEdgeSet {s((0 : Fin 4), 1), s((2 : Fin 4), 3)}) 2 := by
  rintro ⟨k, P, hc, hd, hu, hb, hf⟩
  have e0 : s((0 : Fin 4), 1) ∈ ⋃ i, (P i).edgeSet := by rw [hu]; simp
  have e1 : s((2 : Fin 4), 3) ∈ ⋃ i, (P i).edgeSet := by rw [hu]; simp
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp e0
  obtain ⟨j, hj⟩ := Set.mem_iUnion.mp e1
  have sub : ∀ i, (P i).edgeSet ⊆ {s((0 : Fin 4), 1), s((2 : Fin 4), 3)} := by
    intro i e he
    have : e ∈ ⋃ i, (P i).edgeSet := Set.mem_iUnion.mpr ⟨i, he⟩
    rw [hu, SimpleGraph.edgeSet_fromEdgeSet] at this
    exact this.1
  -- no piece contains both edges
  have no : ∀ i, s((0 : Fin 4), 1) ∈ (P i).edgeSet → s((2 : Fin 4), 3) ∈ (P i).edgeSet → False := by
    intro i h1 h2
    have m0 : (0 : Fin 4) ∈ (P i).verts := (P i).mem_verts_of_mem_edge h1 (by simp)
    have m2 : (2 : Fin 4) ∈ (P i).verts := (P i).mem_verts_of_mem_edge h2 (by simp)
    obtain ⟨w⟩ := (hc i).preconnected ⟨0, m0⟩ ⟨2, m2⟩
    have key : ∀ x y : (P i).verts, (P i).coe.Walk x y → (x : Fin 4) < 2 → (y : Fin 4) < 2 := by
      intro x y q
      induction q with
      | nil => exact id
      | @cons a b c h q ih =>
        intro hx
        apply ih
        have h' : s((a : Fin 4), (b : Fin 4)) ∈ (P i).edgeSet := h
        have k : ∀ a b : Fin 4, (s(a, b) = s(0, 1) ∨ s(a, b) = s(2, 3)) → a < 2 → b < 2 := by
          decide
        exact k _ _ (sub i h') hx
    have h02 : (2 : Fin 4) < 2 := key _ _ w (show (0 : Fin 4) < 2 by decide)
    exact absurd h02 (by decide)
  have small : ∀ i, (P i).edgeSet.ncard ≤ 1 := by
    intro i
    rw [Set.ncard_le_one_iff_eq]
    by_cases h1 : s((0 : Fin 4), 1) ∈ (P i).edgeSet
    · refine Or.inr ⟨s((0 : Fin 4), 1), Set.Subset.antisymm (fun e he => ?_) (by simpa using h1)⟩
      rcases sub i he with rfl | h
      · rfl
      · exact (no i h1 (h ▸ he)).elim
    · by_cases h2 : s((2 : Fin 4), 3) ∈ (P i).edgeSet
      · refine Or.inr ⟨s((2 : Fin 4), 3), Set.Subset.antisymm (fun e he => ?_) (by simpa using h2)⟩
        rcases sub i he with rfl | h
        · exact absurd he h1
        · exact h
      · refine Or.inl (Set.eq_empty_of_forall_notMem fun e he => ?_)
        rcases sub i he with rfl | h
        · exact h1 he
        · exact h2 (h ▸ he)
  have hij : i ≠ j := by rintro rfl; exact no i hi hj
  rcases lt_or_gt_of_ne hij with h | h
  · have := hf i (by omega); have := small i; omega
  · have := hf j (by omega); have := small j; omega

/-- Sanity check: the main theorem applies to the complete graph on five vertices, whose ten edges
therefore split into two connected pieces with five edges each. -/
theorem control_complete_five : HasSPartition (⊤ : SimpleGraph (Fin 5)) 5 :=
  five_partition_of_cut4 (by decide) (by unfold Cut4; decide +kernel)

end Controls
end PmD5

#print axioms PmD5.three_edge_connected_has_five_partition

#print axioms PmD5.five_partition_of_trivial_three_cuts

#print axioms PmD5.cyclically_four_edge_connected_cubic_has_five_partition

#print axioms PmD5.five_partition_of_root

#print axioms PmD5.five_partition_of_no_five_hard

#print axioms PmD5.five_partition_of_easy_three_cuts

#print axioms PmD5.five_partition_of_cubic_easy_three_cuts

#print axioms PmD5.control_two_disjoint_edges

#print axioms PmD5.control_complete_five
