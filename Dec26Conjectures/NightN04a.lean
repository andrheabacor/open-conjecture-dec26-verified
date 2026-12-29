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
# 5-partitions of 3-edge-connected graphs without nontrivial 3-edge cuts

An `s`-partition of a graph (Jünger, Reinelt and Pulleyblank, 1985) divides the edge set into
connected subgraphs with exactly `s` edges each, except that one last part may be smaller.  They
conjectured that every 3-edge-connected graph has an `s`-partition for every `s`.  This is known for
`s ≤ 4`, and false for very large `s`.

This file treats `s = 5`:

* `three_edge_connected_has_five_partition`: every finite simple 3-edge-connected graph whose only
  3-edge cuts are the ones that isolate a single vertex has a 5-partition;
* `cyclically_four_edge_connected_cubic_has_five_partition`: every cyclically 4-edge-connected cubic
  graph has a 5-partition.

It does NOT settle `s = 5` for all 3-edge-connected graphs.

Idea.  Remove vertices one at a time.  For a connected vertex set `C` with a reserved boundary edge
`p`, look at the family of all sets `x` of other boundary edges such that the edges inside `C`,
together with `p` and `x`, split into connected 5-edge pieces and one small piece containing `p`.
The invariant `H` says that this family is not covered by three nested "hyperplanes" modulo 5.
-/


namespace NightN04a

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
/-- Every cut with at least two vertices on both sides has at least four edges. -/
def Cut4 : Prop := ∀ C : Finset V, 2 ≤ C.card → 2 ≤ Cᶜ.card → 4 ≤ (bd G C).card

variable (G) in
/-- The recursive statement about a connected set `C` with reserved boundary edge `p`: either `C`
behaves like a single vertex of degree 3, or the family of good sets has the key invariant. -/
def Good (C : Finset V) (p : Sym2 V) : Prop :=
  ((∀ x ⊆ dl G C p, Pr G C p x) ∧ (dl G C p).card = 2 ∧ ins G C = ∅) ∨
    (H (dl G C p) (Pr G C p) ∧ 3 ≤ (dl G C p).card)

variable (G) in
/-- The state after the vertex `u` has been removed: `N` is a set of edges from `u` to `W`, one for
each component of `W`, and the pieces that arrive at `u` along `N` have been joined. -/
def St (u : V) (W : Finset V) (N : Finset (Sym2 V)) : Prop :=
  N.Nonempty ∧ N ⊆ bd G W ∧ (∀ e ∈ N, u ∈ e) ∧
  (((∀ x ⊆ bd G W \ N, UT G u (ins G W ∪ N ∪ x)) ∧ (bd G W \ N).card = 2 ∧
      (ins G W).card + N.card = 1) ∨
    (H (bd G W \ N) (fun x => UT G u (ins G W ∪ N ∪ x)) ∧ 3 ≤ (bd G W \ N).card))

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

/-- Joining the states of two parts of `W` without edges between them. -/
lemma St.join {u : V} {K W : Finset V} {N1 N2 : Finset (Sym2 V)} (hK : K ⊆ W)
    (no : ∀ a ∈ K, ∀ b ∈ W, b ∉ K → ¬ G.Adj a b) (h1 : St G u K N1) (h2 : St G u (W \ K) N2) :
    St G u W (N1 ∪ N2) := by
  obtain ⟨fi, fb, fd⟩ := union_facts hK no
  obtain ⟨ne1, sub1, u1, s1⟩ := h1
  obtain ⟨ne2, sub2, u2, s2⟩ := h2
  have fdb : Disjoint (bd G K) (bd G (W \ K)) :=
    fd.mono Finset.subset_union_right Finset.subset_union_right
  have hδ : bd G W \ (N1 ∪ N2) = (bd G K \ N1) ∪ (bd G (W \ K) \ N2) := by
    rw [fb]; ext e
    have a1 := @sub1 e; have a2 := @sub2 e
    have a3 : e ∈ bd G K → e ∉ bd G (W \ K) := fun h => Finset.disjoint_left.mp fdb h
    clear s1 s2 u1 u2 ne1 ne2 fi fb fd
    simp only [Finset.mem_sdiff, Finset.mem_union]; tauto
  have dd : Disjoint (bd G K \ N1) (bd G (W \ K) \ N2) :=
    fdb.mono Finset.sdiff_subset Finset.sdiff_subset
  have c1 : 2 ≤ (bd G K \ N1).card := by
    rcases s1 with ⟨-, s, -⟩ | ⟨-, s⟩
    · exact s.ge
    · exact (Nat.le_succ 2).trans s
  have c2 : 2 ≤ (bd G (W \ K) \ N2).card := by
    rcases s2 with ⟨-, s, -⟩ | ⟨-, s⟩
    · exact s.ge
    · exact (Nat.le_succ 2).trans s
  refine ⟨ne1.mono Finset.subset_union_left, ?_, ?_, Or.inr ⟨?_, ?_⟩⟩
  · rw [fb]; exact Finset.union_subset_union sub1 sub2
  · intro e he; rcases Finset.mem_union.mp he with h | h
    · exact u1 e h
    · exact u2 e h
  · have cc : ∀ (K' : Finset V) (N x : Finset (Sym2 V)), N ⊆ bd G K' → x ⊆ bd G K' \ N →
        (ins G K' ∪ N ∪ x).card = (ins G K').card + N.card + x.card := by
      intro K' N x hN hx
      rw [Finset.card_union_of_disjoint, Finset.card_union_of_disjoint (ins_disj hN)]
      rw [Finset.disjoint_union_left]
      refine ⟨ins_disj (hx.trans Finset.sdiff_subset), ?_⟩
      rw [Finset.disjoint_left]; intro a ha hb; exact (Finset.mem_sdiff.mp (hx hb)).2 ha
    refine H_branch (δ1 := bd G K \ N1) (δ2 := bd G (W \ K) \ N2)
      (A1 := fun x => UT G u (ins G K ∪ N1 ∪ x)) (A2 := fun x => UT G u (ins G (W \ K) ∪ N2 ∪ x))
      (c1 := (((ins G K).card + N1.card : ℕ) : ZMod 5))
      (c2 := (((ins G (W \ K)).card + N2.card : ℕ) : ZMod 5)) hδ dd ?_ ?_
    · intro x hx y hy a1 a2 l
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
      show UT G u _
      convert key using 1
      rw [fi]; exact union_shuffle _ _ _ _ _ _
    · intro T1 S1' S1 T2 S2' S2 i1 j1 k1 i2 j2 k2 m1 m2 m3 t s' s
      rcases s1 with ⟨g1, d1, e1⟩ | ⟨g1, d1⟩ <;> rcases s2 with ⟨g2, d2, e2⟩ | ⟨g2, d2⟩
      · rw [e1, e2]
        exact_mod_cast branch_ll g1 g2 d1 d2 i1 j1 k1 i2 j2 k2 t s' s dd m1 m2 m3
      · rw [e1]
        exact_mod_cast (branch_nl g2 g1 d2 d1 i2 j2 k2 i1 j1 k1 t s' s _ dd.symm (by omega)
          (by omega) (by omega)).symm
      · rw [e2]
        exact_mod_cast branch_nl g1 g2 d1 d2 i1 j1 k1 i2 j2 k2 t s' s _ dd m1 m2 m3
      · exact branch_nn g1 g2 d1 d2 i1 j1 k1 i2 j2 k2 t s' s _ _ dd m1 m2 m3
  · rw [hδ, Finset.card_union_of_disjoint dd]; omega

/-- If all connected parts of `W` are good, then all of `W` can be joined at `u`. -/
lemma exists_St {u : V} : ∀ (m : ℕ) (W : Finset V), W.card = m → W.Nonempty → u ∉ W →
    (∀ K ⊆ W, K.Nonempty → (∀ a ∈ K, ∀ b ∈ W, b ∉ K → ¬ G.Adj a b) → ∃ a ∈ K, G.Adj u a) →
    (∀ K ⊆ W, K.Nonempty → Cn G K → ∀ f ∈ bd G K, Good G K f) → ∃ N, St G u W N := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro W hm ne hu lk hg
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
      rcases hg W subset_rfl ne hW _ hb with ⟨h1, h2, h3⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨fun x hx => conv x (h1 x hx), h2, by simp [h3]⟩
      · refine Or.inr ⟨?_, h2⟩
        intro T S' S i1 i2 i3 c1 c2 c3 t s' s
        obtain ⟨x, hx, a, q⟩ := h1 T S' S i1 i2 i3 c1 c2 c3 t s' s
        exact ⟨x, hx, conv x a, q⟩
    · unfold Cn at hW
      push Not at hW
      obtain ⟨K, hK, neK, hne, no⟩ := hW
      have neD : (W \ K).Nonempty := by
        rw [Finset.sdiff_nonempty]; exact fun h => hne (Finset.Subset.antisymm hK h)
      obtain ⟨N1, h1⟩ := ih K.card (hm ▸ Finset.card_lt_card (hK.ssubset_of_ne hne)) K rfl neK
        (fun h => hu (hK h)) (fun J hJ neJ no' => lk J (hJ.trans hK) neJ (by
          intro a ha b hb hbJ
          by_cases hbK : b ∈ K
          · exact no' a ha b hbK hbJ
          · exact no a (hJ ha) b hb hbK)) (fun J hJ => hg J (hJ.trans hK))
      obtain ⟨N2, h2⟩ := ih (W \ K).card (hm ▸ Finset.card_lt_card (by
          refine Finset.sdiff_ssubset hK neK)) (W \ K) rfl neD
        (fun h => hu (Finset.mem_sdiff.mp h).1) (fun J hJ neJ no' =>
          lk J (hJ.trans Finset.sdiff_subset) neJ (by
          intro a ha b hb hbJ h
          by_cases hbK : b ∈ K
          · exact no b hbK a (Finset.mem_sdiff.mp (hJ ha)).1 (Finset.mem_sdiff.mp (hJ ha)).2 h.symm
          · exact no' a ha b (Finset.mem_sdiff.mpr ⟨hb, hbK⟩) hbJ h))
        (fun J hJ => hg J (hJ.trans Finset.sdiff_subset))
      exact ⟨N1 ∪ N2, h1.join hK no h2⟩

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
  obtain ⟨-, -, -, ⟨h1, -, -⟩ | ⟨h1, h2⟩⟩ := h
  · exact ⟨∅, by simp, h1 _ (by simp)⟩
  · exact H_nonempty h1 h2

lemma St.good {u : V} {W : Finset V} {N : Finset (Sym2 V)} (h : St G u W N) (hu : u ∉ W)
    {p : Sym2 V} (hp : p ∈ bd G (insert u W)) (up : u ∈ p) :
    H (dl G (insert u W) p) (Pr G (insert u W) p) := by
  obtain ⟨d, e, key⟩ := h.lift hu hp up
  obtain ⟨-, -, -, ⟨h1, -, -⟩ | ⟨h1, h2⟩⟩ := h
  · refine H_full fun y hy => ?_
    rw [e] at hy
    have k := key (y ∩ (bd G W \ N)) Finset.inter_subset_right (h1 _ Finset.inter_subset_right)
      (y ∩ (dl G (insert u W) p).filter fun e => u ∈ e) Finset.inter_subset_right
    convert k using 1
    ext a
    have := @hy a
    simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_inter] at this ⊢
    tauto
  · rw [e]
    exact H_closes (H_ups h1 h2 _
      (fun x => Pr G (insert u W) p (x \ (bd G W \ N).filter fun e => u ∈ e)) d key)
      fun x _ hx => hx

lemma St.exists_pr {u : V} {W : Finset V} {N : Finset (Sym2 V)} (h : St G u W N) (hu : u ∉ W)
    {p : Sym2 V} (hp : p ∈ bd G (insert u W)) (up : u ∈ p) :
    ∃ x ⊆ dl G (insert u W) p, Pr G (insert u W) p x := by
  obtain ⟨-, e, key⟩ := h.lift hu hp up
  obtain ⟨x, hx, a⟩ := h.exists
  refine ⟨_, ?_, key x hx a ∅ (by simp)⟩
  rw [e, Finset.union_empty]
  exact Finset.sdiff_subset_sdiff (hx.trans Finset.subset_union_left) subset_rfl

lemma two_compl {K : Finset V} {a b : V} (h : a ≠ b) (ha : a ∉ K) (hb : b ∉ K) :
    2 ≤ Kᶜ.card := by
  rw [← Finset.card_pair h]
  apply Finset.card_le_card
  intro c hc
  simp only [Finset.mem_insert, Finset.mem_singleton] at hc
  rcases hc with rfl | rfl <;> simpa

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

lemma good_gen (hdeg : ∀ v, 3 ≤ G.degree v) (h4 : Cut4 G) : ∀ (m : ℕ) (C : Finset V)
    (p : Sym2 V), C.card = m → Cn G C → p ∈ bd G C → 2 ≤ Cᶜ.card → Good G C p := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro C p hm hC hp co
    obtain ⟨u, v, rfl, hu, hv, huv⟩ : ∃ u v, p = s(u, v) ∧ u ∈ C ∧ v ∉ C ∧ G.Adj u v := by
      induction p with
      | _ a b =>
        rw [mem_bd] at hp
        rcases hp with ⟨h, ⟨ha, hb⟩ | ⟨ha, hb⟩⟩
        · exact ⟨a, b, rfl, ha, hb, h⟩
        · exact ⟨b, a, Sym2.eq_swap, hb, ha, h.symm⟩
    rcases Finset.eq_empty_or_nonempty (C.erase u) with h0 | ne
    · obtain rfl : C = {u} := by
        rw [← Finset.insert_erase hu, h0]; rfl
      have full : ∀ x ⊆ dl G {u} s(u, v), Pr G {u} s(u, v) x := by
        intro x hx
        have hx' : ∀ e ∈ insert s(u, v) x, u ∈ e ∧ e ∈ G.edgeSet := by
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
        · exact ⟨{s(u, v)}, ∅, by simp, by simp, by simp, by simp, Conn.single huv, Tiled.nil⟩
        · exact (UT.of_star (fun e he => hx' e (Finset.mem_insert_of_mem he)) nx).root (by simp)
            huv (fun h => by have := hx h; simp [dl] at this)
      have cd : (dl G {u} s(u, v)).card = G.degree u - 1 := by
        rw [dl, Finset.card_erase_of_mem hp, bd_single, SimpleGraph.card_incidenceFinset_eq_degree]
      have := hdeg u
      by_cases h3 : G.degree u = 3
      · exact Or.inl ⟨full, by omega, ins_single u⟩
      · exact Or.inr ⟨H_full full, by omega⟩
    · have huW : u ∉ C.erase u := by simp
      have hvW : v ∉ C.erase u := fun h => hv (Finset.mem_of_mem_erase h)
      obtain ⟨N, hN⟩ := exists_St (G := G) (u := u) _ (C.erase u) rfl ne huW (cn_link hC hu)
        (fun K hK _ cK f hf => ih K.card
          (hm ▸ (Finset.card_le_card hK).trans_lt (Finset.card_erase_lt_of_mem hu)) K f rfl cK hf
          (two_compl huv.ne (fun h => huW (hK h)) (fun h => hvW (hK h))))
      have eC : insert u (C.erase u) = C := Finset.insert_erase hu
      have g := hN.good huW (p := s(u, v)) (by rwa [eC]) (by simp)
      rw [eC] at g
      refine Or.inr ⟨g, ?_⟩
      have c2 : 2 ≤ C.card := by
        have := ne.card_pos
        rw [Finset.card_erase_of_mem hu] at this; omega
      have := h4 C c2 co
      rw [dl, Finset.card_erase_of_mem hp]; omega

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

/-- **General theorem.** If every vertex has degree at least 3 and every edge cut with at least two
vertices on both sides has at least four edges, then the graph has a 5-partition. -/
theorem five_partition_of_cut4 (hdeg : ∀ v, 3 ≤ G.degree v) (h4 : Cut4 G) :
    HasSPartition G 5 := by
  rcases isEmpty_or_nonempty V with hV | ⟨⟨v⟩⟩
  · exact hasSPartition_of_subsingleton G 5
  have nb : ∀ w : V, 3 ≤ (G.neighborFinset w).card := fun w => by
    rw [G.card_neighborFinset_eq_degree]; exact hdeg w
  have mW : ∀ a, a ∈ Finset.univ.erase v ↔ a ≠ v := fun a => by simp
  obtain ⟨w, hw⟩ := Finset.card_pos.mp ((nb v).trans' (by norm_num))
  rw [SimpleGraph.mem_neighborFinset] at hw
  have neW : (Finset.univ.erase v).Nonempty := ⟨w, by simp [hw.ne.symm]⟩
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
    obtain ⟨a, ha⟩ := ne
    have c1 : 3 ≤ K.card := (nb a).trans (Finset.card_le_card fun b hb =>
      cl a ha b ((G.mem_neighborFinset a b).mp hb))
    have c2 : 3 ≤ Kᶜ.card := (nb v).trans (Finset.card_le_card fun b hb => by
      rw [Finset.mem_compl]; exact fun h => hcon b h ((G.mem_neighborFinset v b).mp hb))
    have := h4 K (by omega) (by omega)
    rw [b0] at this; simp at this
  have good : ∀ K, Cn G K → 2 ≤ Kᶜ.card → ∀ f ∈ bd G K, Good G K f := fun K cK co f hf =>
    good_gen hdeg h4 _ K f rfl cK hf co
  have insub : ∀ K : Finset V, ins G K ⊆ G.edgeFinset := fun K => Finset.filter_subset _ _
  have bdsub : ∀ K : Finset V, bd G K ⊆ G.edgeFinset := fun K => Finset.filter_subset _ _
  have cover : ∀ e ∈ G.edgeFinset, v ∉ e → e ∈ ins G (Finset.univ.erase v) := by
    intro e
    induction e with
    | _ a b =>
      rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, mem_ins, mW, mW, Sym2.mem_iff]
      intro h h'
      exact ⟨h, fun e => h' (Or.inl e.symm), fun e => h' (Or.inr e.symm)⟩
  by_cases hW : Cn G (Finset.univ.erase v)
  · have hwW : w ∈ Finset.univ.erase v := by simp [hw.ne.symm]
    have hp : s(v, w) ∈ bd G (Finset.univ.erase v) := by
      rw [mem_bd]; exact ⟨hw, Or.inr ⟨hvW, hwW⟩⟩
    have ne' : ((Finset.univ.erase v).erase w).Nonempty := by
      rw [← Finset.card_pos, Finset.card_erase_of_mem hwW, Finset.card_erase_of_mem (by simp)]
      have : (G.neighborFinset v).card < Finset.univ.card :=
        Finset.card_lt_card ((Finset.ssubset_univ_iff).mpr fun h => by
          have : v ∈ G.neighborFinset v := h ▸ Finset.mem_univ v
          simp at this)
      have := nb v
      omega
    have hw' : w ∉ (Finset.univ.erase v).erase w := by simp
    obtain ⟨N, hN⟩ := exists_St (G := G) (u := w) _ _ rfl ne' hw' (cn_link hW hwW)
      (fun K hK _ cK => good K cK (two_compl hw.ne
        (fun h => hvW (Finset.mem_of_mem_erase (hK h))) (fun h => hw' (hK h))))
    have eC : insert w ((Finset.univ.erase v).erase w) = Finset.univ.erase v :=
      Finset.insert_erase hwW
    obtain ⟨x, hx, h⟩ := hN.exists_pr hw' (p := s(v, w)) (by rwa [eC]) (by simp)
    rw [eC] at hx h
    refine UT.partition (v := v) ⟨s(v, w), by simp, h⟩ ?_ fun e he hve =>
      Finset.mem_insert_of_mem (Finset.mem_union_left _ (cover e he hve))
    intro e he
    rcases Finset.mem_insert.mp he with rfl | he
    · exact bdsub _ hp
    rcases Finset.mem_union.mp he with he | he
    · exact insub _ he
    · exact bdsub _ (Finset.mem_of_mem_erase (hx he))
  · obtain ⟨N, hN⟩ := exists_St (G := G) (u := v) _ _ rfl neW hvW lk (fun K hK _ cK => by
      have hne : K ≠ Finset.univ.erase v := fun h => hW (h ▸ cK)
      obtain ⟨b, hb, hbK⟩ := Finset.exists_of_ssubset (hK.ssubset_of_ne hne)
      exact good K cK (two_compl ((mW b).mp hb) hbK (fun h => hvW (hK h))))
    obtain ⟨x, hx, h⟩ := hN.exists
    refine h.partition ?_ fun e he hve =>
      Finset.mem_union_left _ (Finset.mem_union_left _ (cover e he hve))
    refine Finset.union_subset (Finset.union_subset (insub _) (hN.2.1.trans (bdsub _))) ?_
    exact (hx.trans Finset.sdiff_subset).trans (bdsub _)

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

/-- **Main theorem.** Let `G` be a finite simple 3-edge-connected graph in which every edge cut with
exactly three edges separates a single vertex from the rest. Then `G` has a 5-partition: its edges
can be divided into connected subgraphs with exactly five edges each, except that one last part
may have between one and five edges. -/
theorem three_edge_connected_has_five_partition (G : SimpleGraph V) [DecidableRel G.Adj]
    (h3 : G.IsEdgeConnected 3)
    (h : ∀ C : Finset V, (bd G C).card = 3 → C.card = 1 ∨ Cᶜ.card = 1) : HasSPartition G 5 := by
  rcases subsingleton_or_nontrivial V with hV | hV
  · exact hasSPartition_of_subsingleton G 5
  refine five_partition_of_cut4 (fun v => ?_) fun C c c' => ?_
  · obtain ⟨w, hw⟩ := exists_ne v
    have := three_le_bd h3 (C := {v}) (by simp) ⟨w, by simpa using hw⟩
    rwa [bd_single, SimpleGraph.card_incidenceFinset_eq_degree] at this
  · have h1 := three_le_bd h3 (C := C) (Finset.card_pos.mp (by omega))
      (Finset.card_pos.mp (by omega))
    have h2 := h C
    omega

end Top
section Cubic
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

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

/-- **Cubic case.** Every cyclically 4-edge-connected cubic graph has a 5-partition. -/
theorem cyclically_four_edge_connected_cubic_has_five_partition
    (G : SimpleGraph V) [DecidableRel G.Adj] (h3 : G.IsRegularOfDegree 3)
    (h : IsCyclicallyFourEdgeConnected G) : HasSPartition G 5 :=
  five_partition_of_cut4 (fun v => (h3 v).ge) (cut4_of_cyclic h3 h)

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
end NightN04a

#print axioms NightN04a.three_edge_connected_has_five_partition

#print axioms NightN04a.cyclically_four_edge_connected_cubic_has_five_partition

#print axioms NightN04a.five_partition_of_cut4

#print axioms NightN04a.control_two_disjoint_edges

#print axioms NightN04a.control_complete_five
