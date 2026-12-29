import Mathlib.Combinatorics.SimpleGraph.Connectivity.EdgeConnectivity
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# Cubic counterexamples to the Jünger–Reinelt–Pulleyblank conjecture on `s`-partitions

An `s`-partition of a graph divides its edges among connected subgraphs which all have `s` edges, except
that the last one may be smaller. Jünger, Reinelt and Pulleyblank (1985) conjectured that every
3-edge-connected graph has an `s`-partition for every `s`. This was refuted on 27 December 2026 for
`s ≥ 53868` (Claude and Cinna Davis, `1337isnot1337/solved-conjectures`, `connected-edge-partitions`).
The file `NightN04b.lean` lowered this to `s ≥ 46`, and for graphs in which every vertex has degree three
to `s ≥ 82`, `s ≥ 64` with `s % 3 = 1`, and `s ≥ 47` with `s % 3 = 2`.

This file closes the gap for `s % 3 = 1`.

* `exists_cubic_counterexample_one`: for every `s ≥ 46` with `s % 3 = 1` there is a finite simple
  3-edge-connected graph in which every vertex has degree three, with `8235 * s` edges and no
  `s`-partition.
* `exists_cubic_counterexample`: such a graph exists for every `s ≥ 46` that is not a multiple of three,
  and for every `s ≥ 82`.

Outline of the new case. The skeleton of `NightN04b.lean` consists of `92` copies of the Petersen graph
minus a vertex. Here each of its vertices is replaced by the complete bipartite graph with parts of sizes
`2` and `3` (`Skel.blow`), and each vertex of the result by three ports and two hubs with together
`2 * s - 2` edges. Now two parts can lie inside one skeleton vertex, but then none of its ports is used.
So a skeleton vertex that is not wasteful has `0` or `2` used ports (`Frame.odd_defects`), and in one copy
this holds everywhere. By parity every blown-up vertex has `0` or `2` used outer edges (`outer_card`).
It cannot be `0`, and there is no closed cycle of blown-up vertices, because the edges there do not add up
to a multiple of `s` (`no_closed`). This contradicts the fact that the Petersen graph has no Hamiltonian
cycle (`closed_cycle`).
-/

namespace PmP04bFix
open Finset
open scoped Classical

/-- Edge bookkeeping for a graph in which every vertex `c` of a cubic skeleton is replaced by two
hubs and three ports. `side c b` are the edges at hub `b` of `c`, including the three edges
`ph (c, i) b` from that hub to the ports of `c`. `ext p` is the skeleton edge at port `p`; it joins
the ports `p` and `mate p`. `Touch` says that two edges have a common end. -/
structure Frame (C E : Type*) where
  mate : C × Fin 3 → C × Fin 3
  mate_mate : ∀ p, mate (mate p) = p
  mate_ne : ∀ p, (mate p).1 ≠ p.1
  ph : C × Fin 3 → Bool → E
  ext : C × Fin 3 → E
  side : C → Bool → Finset E
  Touch : E → E → Prop
  ph_mem : ∀ p b, ph p b ∈ side p.1 b
  ext_mate : ∀ p, ext (mate p) = ext p
  ext_inj : ∀ p q, ext p = ext q → p = q ∨ p = mate q
  side_disj : ∀ c b c' b' e, e ∈ side c b → e ∈ side c' b' → c = c' ∧ b = b'
  ext_side : ∀ p c b, ext p ∉ side c b
  cover : ∀ e, (∃ c b, e ∈ side c b) ∨ ∃ p, e = ext p
  touch_side : ∀ e e' c b, Touch e e' → e ∈ side c b →
    e' ∈ side c b ∨ ∃ i, e = ph (c, i) b ∧ (e' = ph (c, i) (!b) ∨ e' = ext (c, i))
  touch_ext : ∀ p e', Touch (ext p) e' → e' = ext p ∨ (∃ b, e' = ph p b) ∨ ∃ b, e' = ph (mate p) b

namespace Frame
variable {C E K : Type*} (F : Frame C E) (col : E → K)

/-- Every colour class is connected: it is never split into two parts that do not touch. -/
def Linked : Prop := ∀ (a : K) (A : E → Prop), (∃ e, col e = a ∧ A e) → (∃ e, col e = a ∧ ¬ A e) →
  ∃ e e', col e = a ∧ col e' = a ∧ A e ∧ ¬ A e' ∧ F.Touch e e'

/-- The skeleton edge at `p` is active: its part continues into the hubs at both ends. -/
def Act (p : C × Fin 3) : Prop :=
  (∃ b, col (F.ph p b) = col (F.ext p)) ∧ ∃ b, col (F.ph (F.mate p) b) = col (F.ext p)

def Inside (a : K) (c : C) : Prop :=
  (∃ e b, col e = a ∧ e ∈ F.side c b) ∧ ∀ c' b e, col e = a → e ∈ F.side c' b → c' = c

def Cross (a : K) : Prop :=
  ∃ c c' b b' e e', c ≠ c' ∧ col e = a ∧ e ∈ F.side c b ∧ col e' = a ∧ e' ∈ F.side c' b'

variable {F col}

lemma Act.mate {p : C × Fin 3} (h : F.Act col p) : F.Act col (F.mate p) := by
  unfold Act at *
  rw [F.mate_mate, F.ext_mate]
  exact ⟨h.2, h.1⟩

lemma escape (hl : F.Linked col) (S : C → Prop) {a : K}
    (h1 : ∃ e c b, col e = a ∧ S c ∧ e ∈ F.side c b)
    (h2 : ∃ e c b, col e = a ∧ ¬ S c ∧ e ∈ F.side c b) :
    ∃ p : C × Fin 3, S p.1 ∧ ¬ S (F.mate p).1 ∧ F.Act col p ∧ col (F.ext p) = a := by
  obtain ⟨e1, c1, b1, he1, hc1, hm1⟩ := h1
  obtain ⟨e2, c2, b2, he2, hc2, hm2⟩ := h2
  obtain ⟨e, e', he, he', hA, hA', ht⟩ := hl a
    (fun e => (∃ c b, S c ∧ e ∈ F.side c b) ∨
      ∃ p : C × Fin 3, S p.1 ∧ e = F.ext p ∧ ∃ b, col (F.ph p b) = a)
    ⟨e1, he1, Or.inl ⟨c1, b1, hc1, hm1⟩⟩
    ⟨e2, he2, by
      rintro (⟨c, b, hc, hm⟩ | ⟨p, _, hp, _⟩)
      · exact hc2 ((F.side_disj _ _ _ _ _ hm hm2).1 ▸ hc)
      · exact F.ext_side p c2 b2 (hp ▸ hm2)⟩
  rcases hA with ⟨c, b, hc, hm⟩ | ⟨p, hp, rfl, b, hb⟩
  · exfalso
    apply hA'
    rcases F.touch_side e e' c b ht hm with h | ⟨i, rfl, rfl | rfl⟩
    · exact Or.inl ⟨c, b, hc, h⟩
    · exact Or.inl ⟨c, !b, hc, F.ph_mem (c, i) _⟩
    · exact Or.inr ⟨(c, i), hc, rfl, b, he⟩
  · rcases F.touch_ext p e' ht with rfl | ⟨b', rfl⟩ | ⟨b', rfl⟩
    · exact absurd (Or.inr ⟨p, hp, rfl, b, hb⟩) hA'
    · exact absurd (Or.inl ⟨p.1, b', hp, F.ph_mem p b'⟩) hA'
    · refine ⟨p, hp, fun h => hA' (Or.inl ⟨_, b', h, F.ph_mem _ b'⟩), ⟨⟨b, by rw [hb, he]⟩,
        ⟨b', by rw [he', he]⟩⟩, he⟩

variable [Fintype E]

/-- A colour class with at least two edges contains an edge at a hub. -/
lemma exists_side (hl : F.Linked col) {a : K} (h2 : 2 ≤ #{e | col e = a}) :
    ∃ e c b, col e = a ∧ e ∈ F.side c b := by
  by_contra! hno
  have hx : ∀ e, col e = a → ∃ p, e = F.ext p := fun e he =>
    (F.cover e).resolve_left fun ⟨c, b, h⟩ => hno e c b he h
  obtain ⟨e1, h1, e2, h2', hne⟩ := Finset.one_lt_card.1 h2
  rw [mem_filter_univ] at h1 h2'
  obtain ⟨e, e', he, he', rfl, hn, ht⟩ := hl a (fun e => e = e1) ⟨e1, h1, rfl⟩ ⟨e2, h2', hne.symm⟩
  obtain ⟨p, rfl⟩ := hx e he
  rcases F.touch_ext p e' ht with rfl | ⟨b', rfl⟩ | ⟨b', rfl⟩
  · exact hn rfl
  · exact hno _ _ _ he' (F.ph_mem p b')
  · exact hno _ _ _ he' (F.ph_mem _ b')

lemma inside_or_cross (hl : F.Linked col) {a : K} (h2 : 2 ≤ #{e | col e = a}) :
    (∃ c, F.Inside col a c) ∨ F.Cross col a := by
  obtain ⟨e, c, b, he, hm⟩ := exists_side hl h2
  by_cases h : ∀ c' b e, col e = a → e ∈ F.side c' b → c' = c
  · exact Or.inl ⟨c, ⟨e, b, he, hm⟩, h⟩
  · push Not at h
    obtain ⟨c', b', e', he', hm', hne⟩ := h
    exact Or.inr ⟨c', c, b', b, e', e, hne, he', hm', he, hm⟩

omit [Fintype E] in
lemma Cross.exists_act (hl : F.Linked col) {a : K} (h : F.Cross col a) :
    ∃ p, F.Act col p ∧ col (F.ext p) = a := by
  obtain ⟨c, c', b, b', e, e', hne, he, hm, he', hm'⟩ := h
  obtain ⟨p, _, _, h⟩ := escape hl (fun x => x = c) ⟨e, c, b, he, rfl, hm⟩ ⟨e', c', b', he', hne.symm, hm'⟩
  exact ⟨p, h⟩

omit [Fintype E] in
lemma Inside.ext_at (hl : F.Linked col) {a : K} {c : C} (h : F.Inside col a c) {e : E}
    (he : col e = a) : (∃ b, e ∈ F.side c b) ∨ ∃ i, e = F.ext (c, i) := by
  by_contra hno
  obtain ⟨⟨e1, b1, he1, hm1⟩, hall⟩ := h
  obtain ⟨x, y, hx, hy, hA, hA', ht⟩ := hl a
    (fun e => (∃ b, e ∈ F.side c b) ∨ ∃ i, e = F.ext (c, i)) ⟨e1, he1, Or.inl ⟨b1, hm1⟩⟩ ⟨e, he, hno⟩
  rcases hA with ⟨b, hm⟩ | ⟨i, rfl⟩
  · rcases F.touch_side x y c b ht hm with h | ⟨i, rfl, rfl | rfl⟩
    · exact hA' (Or.inl ⟨b, h⟩)
    · exact hA' (Or.inl ⟨_, F.ph_mem (c, i) _⟩)
    · exact hA' (Or.inr ⟨i, rfl⟩)
  · rcases F.touch_ext _ y ht with rfl | ⟨b', rfl⟩ | ⟨b', rfl⟩
    · exact hA' (Or.inr ⟨i, rfl⟩)
    · exact hA' (Or.inl ⟨b', F.ph_mem (c, i) b'⟩)
    · exact F.mate_ne (c, i) (hall _ b' _ hy (F.ph_mem _ b'))

/-- A part inside `c` blocks one of the three ports of `c`. -/
lemma Inside.blocks (hl : F.Linked col) {a : K} {c : C} (h : F.Inside col a c)
    (hw : ∀ b, #(F.side c b) < #{e | col e = a}) : ∃ i, ¬ F.Act col (c, i) := by
  by_contra! hact
  have hx : ∀ i, col (F.ext (c, i)) ≠ a := by
    intro i hi
    obtain ⟨b, hb⟩ := (hact i).2
    exact F.mate_ne (c, i) (h.2 _ b _ (hb.trans hi) (F.ph_mem _ b))
  have hboth : ∀ i b, col (F.ph (c, i) b) = a → col (F.ph (c, i) (!b)) ≠ a := by
    intro i b h1 h2
    obtain ⟨b', hb'⟩ := (hact i).1
    apply hx i
    rw [← hb']
    cases b <;> cases b' <;> simp_all
  obtain ⟨e, b, he, hm⟩ := h.1
  apply absurd (card_le_card (s := {e | col e = a}) (t := F.side c b) ?_) (not_le.2 (hw b))
  intro e' he'
  rw [mem_filter_univ] at he'
  by_contra hn
  obtain ⟨x, y, hx', hy, hA, hA', ht⟩ := hl a (fun e => e ∈ F.side c b) ⟨e, he, hm⟩ ⟨e', he', hn⟩
  rcases F.touch_side x y c b ht hA with h | ⟨i, rfl, rfl | rfl⟩
  · exact hA' h
  · exact hboth i b hx' hy
  · exact hx i hy

lemma Inside.unique (hl : F.Linked col) {a a' : K} {c : C} (h : F.Inside col a c)
    (h' : F.Inside col a' c)
    (hw : #(F.side c false) + #(F.side c true) + 3 < #{e | col e = a} + #{e | col e = a'}) :
    a = a' := by
  by_contra hne
  have hd : Disjoint ({e | col e = a} : Finset E) ({e | col e = a'} : Finset E) := by
    rw [Finset.disjoint_left]
    intro e h1 h2
    rw [mem_filter_univ] at h1 h2
    exact hne (h1.symm.trans h2)
  rw [← card_union_of_disjoint hd] at hw
  apply absurd (card_le_card (t := F.side c false ∪ F.side c true ∪
    (univ : Finset (Fin 3)).image fun i => F.ext (c, i)) ?_) (not_le.2 (lt_of_le_of_lt ?_ hw))
  · intro e he
    have : (∃ b, e ∈ F.side c b) ∨ ∃ i, e = F.ext (c, i) := by
      rcases mem_union.1 he with he | he <;> rw [mem_filter_univ] at he
      · exact h.ext_at hl he
      · exact h'.ext_at hl he
    rcases this with ⟨b, hb⟩ | ⟨i, rfl⟩
    · cases b <;> simp [hb]
    · simp
  · refine (card_union_le _ _).trans (add_le_add (card_union_le _ _) ?_)
    exact card_image_le.trans (by simp)

variable [Fintype C] [Fintype K]

noncomputable def deg (F : Frame C E) (col : E → K) (c : C) : ℕ := #{i | F.Act col (c, i)}

/-- **The counting step.** Twice the number of parts plus the number of vertices whose degree in the
active subgraph is not two is at most four times the number of skeleton vertices. -/
theorem defects (hl : F.Linked col) {s : ℕ} (hs : 2 ≤ s) (hcol : ∀ a, #{e | col e = a} = s)
    (hw : ∀ c b, #(F.side c b) < s)
    (hW : ∀ c, #(F.side c false) + #(F.side c true) + 3 < 2 * s) :
    2 * Fintype.card K + #{c | F.deg col c ≠ 2} ≤ 4 * Fintype.card C := by
  set X : C → Finset K := fun c => {a | F.Inside col a c} with hX
  have hX1 : ∀ c, #(X c) ≤ 1 := by
    intro c
    rw [Finset.card_le_one]
    intro a ha a' ha'
    rw [hX, mem_filter_univ] at ha ha'
    exact ha.unique hl ha' (by rw [hcol, hcol]; have := hW c; omega)
  have hvert : ∀ c, 2 * #(X c) + F.deg col c + (if F.deg col c ≠ 2 then 1 else 0) ≤ 4 := by
    intro c
    have h3 : F.deg col c ≤ 3 := (card_filter_le _ _).trans (by simp)
    rcases Nat.lt_or_ge 0 #(X c) with h | h
    · obtain ⟨a, ha⟩ := card_pos.1 h
      rw [hX, mem_filter_univ] at ha
      obtain ⟨i, hi⟩ := ha.blocks hl (by intro b; rw [hcol]; exact hw c b)
      have : F.deg col c < #(univ : Finset (Fin 3)) :=
        card_lt_card ((filter_ssubset).2 ⟨i, mem_univ _, hi⟩)
      have h1 := hX1 c
      simp only [card_univ, Fintype.card_fin] at this
      split_ifs <;> omega
    · split_ifs <;> omega
  have hsum := Finset.sum_le_sum (s := univ) fun c _ => hvert c
  simp only [sum_add_distrib, ← mul_sum, sum_const, card_univ, smul_eq_mul] at hsum
  have hdef : #{c | F.deg col c ≠ 2} = ∑ c, (if F.deg col c ≠ 2 then 1 else 0) := by
    rw [card_filter]
  have hdeg : ∑ c, F.deg col c = #{p : C × Fin 3 | F.Act col p} := by
    simp only [deg, card_filter, Fintype.sum_prod_type]
  -- crossing parts
  have hcross : 2 * #{a | F.Cross col a} ≤ #{p : C × Fin 3 | F.Act col p} := by
    rcases isEmpty_or_nonempty (C × Fin 3) with hem | hne
    · rw [card_eq_zero.2 (filter_eq_empty_iff.2 fun a _ h => hem.elim (h.exists_act hl).choose)]
      omega
    choose! f hf using fun a (h : F.Cross col a) => h.exists_act hl
    have : #(({a | F.Cross col a} : Finset K) ×ˢ (univ : Finset Bool)) ≤
        #{p : C × Fin 3 | F.Act col p} := by
      apply card_le_card_of_injOn (fun x => if x.2 then f x.1 else F.mate (f x.1))
      · rintro ⟨a, b⟩ h
        have ha : F.Cross col a := by simpa using h
        cases b
        · simpa using (hf a ha).1.mate
        · simpa using (hf a ha).1
      · rintro ⟨a, b⟩ h ⟨a', b'⟩ h' heq
        have ha : F.Cross col a := by simpa using h
        have ha' : F.Cross col a' := by simpa using h'
        have hc : ∀ a b, F.Cross col a →
            col (F.ext (if b = true then f a else F.mate (f a))) = a := by
          intro a b h
          cases b
          · simpa [F.ext_mate] using (hf a h).2
          · simpa using (hf a h).2
        have haa : a = a' := by
          rw [← hc a b ha, ← hc a' b' ha']
          exact congrArg (fun p => col (F.ext p)) heq
        subst haa
        have hm : F.mate (f a) ≠ f a := fun h => F.mate_ne (f a) (congrArg Prod.fst h)
        cases b <;> cases b'
        · rfl
        · exact absurd (by simpa using heq) hm
        · exact absurd (by simpa using heq.symm) hm
        · rfl
    simpa [mul_comm] using this
  have hall : Fintype.card K ≤ ∑ c, #(X c) + #{a | F.Cross col a} := by
    rw [← card_univ]
    refine (card_le_card (t := univ.biUnion X ∪ ({a | F.Cross col a} : Finset K)) ?_).trans
      ((card_union_le _ _).trans (Nat.add_le_add_right card_biUnion_le _))
    intro a _
    rcases inside_or_cross hl (a := a) (by rw [hcol]; exact hs) with ⟨c, h⟩ | h
    · exact mem_union_left _ (mem_biUnion.2 ⟨c, mem_univ _, by rw [hX, mem_filter_univ]; exact h⟩)
    · exact mem_union_right _ (by rw [mem_filter_univ]; exact h)
  omega

omit [Fintype C] [Fintype K] in
/-- **The closed-set step.** A set of skeleton vertices that no active edge leaves carries a multiple
of `s` edges, up to at most three skeleton edges for each vertex. -/
theorem closed_dvd (hl : F.Linked col) {s : ℕ} (hcol : ∀ a, #{e | col e = a} = s) (S : Finset C)
    (hS : ∀ c ∈ S, ∀ i, F.Act col (c, i) → (F.mate (c, i)).1 ∈ S) :
    ∃ t ≤ 3 * #S, s ∣ ∑ c ∈ S, (#(F.side c false) + #(F.side c true)) + t := by
  set R : Finset E := S.biUnion fun c => F.side c false ∪ F.side c true with hR
  set Q : Finset K := R.image col with hQ
  set U : Finset E := {e | col e ∈ Q} with hU
  have hmR : ∀ e, e ∈ R ↔ ∃ c ∈ S, ∃ b, e ∈ F.side c b := by
    intro e
    simp [hR]
  have hRU : R ⊆ U := fun e he => by
    rw [hU, mem_filter_univ]
    exact mem_image_of_mem _ he
  have hUR : U \ R ⊆ (S ×ˢ (univ : Finset (Fin 3))).image F.ext := by
    intro e he
    obtain ⟨heU, heR⟩ := mem_sdiff.1 he
    rw [hU, mem_filter_univ, hQ, mem_image] at heU
    obtain ⟨e0, he0, hc0⟩ := heU
    obtain ⟨c0, hc0S, b0, hb0⟩ := (hmR _).1 he0
    have hin : ∀ e', col e' = col e → ∀ c b, e' ∈ F.side c b → c ∈ S := by
      intro e' he' c b hm
      by_contra hcS
      obtain ⟨p, h1, h2, h3, _⟩ := escape hl (fun x => x ∈ S) ⟨e0, c0, b0, hc0, hc0S, hb0⟩
        ⟨e', c, b, he', hcS, hm⟩
      exact h2 (hS p.1 h1 p.2 h3)
    by_contra hno
    obtain ⟨x, y, hx, hy, hA, hA', ht⟩ := hl (col e)
      (fun e => e ∈ R ∨ e ∈ (S ×ˢ (univ : Finset (Fin 3))).image F.ext)
      ⟨e0, hc0, Or.inl he0⟩ ⟨e, rfl, by tauto⟩
    rcases hA with hA | hA
    · obtain ⟨c, hc, b, hm⟩ := (hmR _).1 hA
      rcases F.touch_side x y c b ht hm with h | ⟨i, rfl, rfl | rfl⟩
      · exact hA' (Or.inl ((hmR _).2 ⟨c, hc, b, h⟩))
      · exact hA' (Or.inl ((hmR _).2 ⟨c, hc, _, F.ph_mem (c, i) _⟩))
      · exact hA' (Or.inr (mem_image_of_mem _ (by simp [hc])))
    · obtain ⟨p, hp, rfl⟩ := mem_image.1 hA
      have hp1 : p.1 ∈ S := (mem_product.1 hp).1
      rcases F.touch_ext p y ht with rfl | ⟨b', rfl⟩ | ⟨b', rfl⟩
      · exact hA' (Or.inr hA)
      · exact hA' (Or.inl ((hmR _).2 ⟨_, hp1, b', F.ph_mem p b'⟩))
      · exact hA' (Or.inl ((hmR _).2 ⟨_, hin _ hy _ _ (F.ph_mem _ b'), b', F.ph_mem _ b'⟩))
  have hcR : #R = ∑ c ∈ S, (#(F.side c false) + #(F.side c true)) := by
    rw [hR, card_biUnion]
    · refine sum_congr rfl fun c _ => card_union_of_disjoint ?_
      rw [Finset.disjoint_left]
      intro e h1 h2
      exact absurd (F.side_disj _ _ _ _ _ h1 h2).2 (by simp)
    · intro c _ c' _ hne
      refine Finset.disjoint_left.2 fun e h1 h2 => ?_
      simp only [mem_union] at h1 h2
      rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> exact hne (F.side_disj _ _ _ _ _ h1 h2).1
  refine ⟨#(U \ R), ?_, ?_⟩
  · refine (card_le_card hUR).trans (card_image_le.trans ?_)
    simp [mul_comm]
  · rw [← hcR, add_comm, card_sdiff_add_card_eq_card hRU, hU, card_eq_sum_card_fiberwise (f := col)
      (t := Q) (by intro e he; simpa using he)]
    refine Finset.dvd_sum fun a ha => ?_
    have : #{e ∈ ({e | col e ∈ Q} : Finset E) | col e = a} = s := by
      rw [← hcol a, filter_filter]
      congr 1
      ext e
      simp only [mem_filter_univ]
      constructor
      · exact fun h => h.2
      · rintro rfl
        exact ⟨ha, rfl⟩
    rw [this]

/-- Twice the number of edges. -/
theorem card_edges (F : Frame C E) : 2 * Fintype.card E =
    2 * ∑ c, (#(F.side c false) + #(F.side c true)) + 3 * Fintype.card C := by
  have h1 : (univ : Finset E) =
      (univ.biUnion fun c => F.side c false ∪ F.side c true) ∪ univ.image F.ext := by
    symm
    rw [eq_univ_iff_forall]
    intro e
    rcases F.cover e with ⟨c, b, h⟩ | ⟨p, rfl⟩
    · refine mem_union_left _ (mem_biUnion.2 ⟨c, mem_univ _, ?_⟩)
      cases b
      · exact mem_union_left _ h
      · exact mem_union_right _ h
    · exact mem_union_right _ (mem_image_of_mem _ (mem_univ _))
  have h2 : 2 * #(univ.image F.ext) = 3 * Fintype.card C := by
    have h := card_eq_sum_card_image F.ext univ
    rw [card_univ, Fintype.card_prod, Fintype.card_fin] at h
    rw [mul_comm 3, h, sum_const_nat (m := 2), mul_comm]
    intro e he
    obtain ⟨p, _, rfl⟩ := mem_image.1 he
    have : ({a | F.ext a = F.ext p} : Finset (C × Fin 3)) = {p, F.mate p} := by
      ext q
      rw [mem_filter_univ, mem_insert, mem_singleton]
      constructor
      · exact F.ext_inj q p
      · rintro (rfl | rfl)
        · rfl
        · exact F.ext_mate _
    rw [this, card_pair]
    exact fun h => F.mate_ne p (congrArg Prod.fst h).symm
  have h3 : #(univ : Finset E) =
      ∑ c, (#(F.side c false) + #(F.side c true)) + #(univ.image F.ext) := by
    conv_lhs => rw [h1]
    rw [card_union_of_disjoint, card_biUnion]
    · congr 1
      refine sum_congr rfl fun c _ => card_union_of_disjoint ?_
      exact Finset.disjoint_left.2 fun e h h' =>
        absurd (F.side_disj _ _ _ _ _ h h').2 (by simp)
    · intro c _ c' _ hne
      refine Finset.disjoint_left.2 fun e h1 h2 => ?_
      simp only [mem_union] at h1 h2
      rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;>
        exact hne (F.side_disj _ _ _ _ _ h1 h2).1
    · refine Finset.disjoint_left.2 fun e h1 h2 => ?_
      obtain ⟨p, _, rfl⟩ := mem_image.1 h2
      obtain ⟨c, _, h⟩ := mem_biUnion.1 h1
      rcases mem_union.1 h with h | h <;> exact F.ext_side _ _ _ h
  rw [← card_univ, h3, mul_add, h2]

end Frame
end PmP04bFix

namespace PmP04bFix
open Finset
open scoped Classical

namespace Frame
variable {C E K : Type*} {F : Frame C E} {col : E → K}

/-- If the hubs of `c` have fewer than `2 * s - 1` edges, at most one part lies inside `c` as soon as
one port of `c` is active, and at most two parts lie inside `c` in any case. -/
lemma inside_card [Fintype E] [Fintype K] (hl : F.Linked col) {s : ℕ}
    (hcol : ∀ a, #{e | col e = a} = s) (c : C) :
    #{a | F.Inside col a c} * s ≤ #(F.side c false) + #(F.side c true) + 3 ∧
    ((∃ i, F.Act col (c, i)) →
      #{a | F.Inside col a c} * s + 2 ≤ #(F.side c false) + #(F.side c true) + 3) := by
  set X : Finset K := {a | F.Inside col a c} with hX
  set T : Finset E := F.side c false ∪ F.side c true ∪
    (univ : Finset (Fin 3)).image fun i => F.ext (c, i) with hT
  have hTc : #T ≤ #(F.side c false) + #(F.side c true) + 3 := by
    refine (card_union_le _ _).trans (add_le_add (card_union_le _ _) ?_)
    exact card_image_le.trans (by simp)
  set U : Finset E := {e | col e ∈ X} with hU
  have hUc : #U = #X * s := by
    rw [hU, card_eq_sum_card_fiberwise (f := col) (t := X) (by intro e he; simpa using he)]
    rw [← smul_eq_mul, ← sum_const]
    refine sum_congr rfl fun a ha => ?_
    rw [← hcol a, filter_filter]
    congr 1
    ext e
    simp only [mem_filter_univ]
    constructor
    · exact fun h => h.2
    · rintro rfl
      exact ⟨ha, rfl⟩
  have hUT : U ⊆ T := by
    intro e he
    rw [hU, mem_filter_univ, hX, mem_filter_univ] at he
    rcases he.ext_at hl rfl with ⟨b, hb⟩ | ⟨i, rfl⟩
    · cases b <;> simp [hT, hb]
    · simp [hT]
  constructor
  · rw [← hUc]
    exact (card_le_card hUT).trans hTc
  · rintro ⟨i, ⟨b, hb⟩, b', hb'⟩
    have hx : col (F.ext (c, i)) ∉ X := by
      intro h
      rw [hX, mem_filter_univ] at h
      exact F.mate_ne (c, i) (h.2 _ b' _ hb' (F.ph_mem _ b'))
    have hne : F.ph (c, i) b ≠ F.ext (c, i) := by
      intro h
      exact F.ext_side (c, i) c b (h ▸ F.ph_mem (c, i) b)
    have hd : Disjoint U {F.ph (c, i) b, F.ext (c, i)} := by
      rw [Finset.disjoint_right]
      intro e he hU'
      rw [hU, mem_filter_univ] at hU'
      rw [mem_insert, mem_singleton] at he
      rcases he with rfl | rfl
      · exact hx (hb ▸ hU')
      · exact hx hU'
    have hsub : U ∪ {F.ph (c, i) b, F.ext (c, i)} ⊆ T := by
      refine union_subset hUT ?_
      intro e he
      rw [mem_insert, mem_singleton] at he
      rcases he with rfl | rfl
      · have := F.ph_mem (c, i) b
        cases b <;> simp [hT, this]
      · simp [hT]
    have := (card_le_card hsub).trans hTc
    rwa [card_union_of_disjoint hd, card_pair hne, hUc] at this

/-- **The counting step.** Twice the number of parts plus the number of vertices whose degree in the
active subgraph is odd is at most four times the number of skeleton vertices. -/
theorem odd_defects [Fintype E] [Fintype C] [Fintype K] (hl : F.Linked col) {s : ℕ} (hs : 2 ≤ s)
    (hcol : ∀ a, #{e | col e = a} = s) (hw : ∀ c b, #(F.side c b) < s) :
    2 * Fintype.card K + #{c | F.deg col c = 1 ∨ F.deg col c = 3} ≤ 4 * Fintype.card C := by
  set X : C → Finset K := fun c => {a | F.Inside col a c} with hX
  have hvert : ∀ c, 2 * #(X c) + F.deg col c +
      (if F.deg col c = 1 ∨ F.deg col c = 3 then 1 else 0) ≤ 4 := by
    intro c
    have h3 : F.deg col c ≤ 3 := (card_filter_le _ _).trans (by simp)
    have h0 := hw c false
    have h1 := hw c true
    obtain ⟨hc1, hc2⟩ := inside_card hl hcol c
    have hx2 : #(X c) ≤ 2 := by
      by_contra! h
      have : 3 * s ≤ #(X c) * s := Nat.mul_le_mul_right s h
      have : #(X c) * s ≤ _ := hc1
      omega
    rcases Nat.eq_zero_or_pos (F.deg col c) with hd | hd
    · rw [hd]
      simp only [Nat.zero_ne_one, OfNat.zero_ne_ofNat, or_self, ite_false]
      omega
    · obtain ⟨i, hi⟩ := card_pos.1 hd
      rw [mem_filter_univ] at hi
      have hx1 : #(X c) ≤ 1 := by
        by_contra! h
        have : 2 * s ≤ #(X c) * s := Nat.mul_le_mul_right s h
        have : #(X c) * s + 2 ≤ _ := hc2 ⟨i, hi⟩
        omega
      rcases Nat.lt_or_ge 0 #(X c) with h | h
      · obtain ⟨a, ha⟩ := card_pos.1 h
        rw [hX, mem_filter_univ] at ha
        obtain ⟨i, hi⟩ := ha.blocks hl (by intro b; rw [hcol]; exact hw c b)
        have : F.deg col c < #(univ : Finset (Fin 3)) :=
          card_lt_card ((filter_ssubset).2 ⟨i, mem_univ _, hi⟩)
        simp only [card_univ, Fintype.card_fin] at this
        split_ifs <;> omega
      · split_ifs <;> omega
  have hsum := Finset.sum_le_sum (s := univ) fun c _ => hvert c
  simp only [sum_add_distrib, ← mul_sum, sum_const, card_univ, smul_eq_mul] at hsum
  have hdef : #{c | F.deg col c = 1 ∨ F.deg col c = 3} =
      ∑ c, (if F.deg col c = 1 ∨ F.deg col c = 3 then 1 else 0) := by
    rw [card_filter]
  have hdeg : ∑ c, F.deg col c = #{p : C × Fin 3 | F.Act col p} := by
    simp only [deg, card_filter, Fintype.sum_prod_type]
  -- crossing parts
  have hcross : 2 * #{a | F.Cross col a} ≤ #{p : C × Fin 3 | F.Act col p} := by
    rcases isEmpty_or_nonempty (C × Fin 3) with hem | hne
    · rw [card_eq_zero.2 (filter_eq_empty_iff.2 fun a _ h => hem.elim (h.exists_act hl).choose)]
      omega
    choose! f hf using fun a (h : F.Cross col a) => h.exists_act hl
    have : #(({a | F.Cross col a} : Finset K) ×ˢ (univ : Finset Bool)) ≤
        #{p : C × Fin 3 | F.Act col p} := by
      apply card_le_card_of_injOn (fun x => if x.2 then f x.1 else F.mate (f x.1))
      · rintro ⟨a, b⟩ h
        have ha : F.Cross col a := by simpa using h
        cases b
        · simpa using (hf a ha).1.mate
        · simpa using (hf a ha).1
      · rintro ⟨a, b⟩ h ⟨a', b'⟩ h' heq
        have ha : F.Cross col a := by simpa using h
        have ha' : F.Cross col a' := by simpa using h'
        have hc : ∀ a b, F.Cross col a →
            col (F.ext (if b = true then f a else F.mate (f a))) = a := by
          intro a b h
          cases b
          · simpa [F.ext_mate] using (hf a h).2
          · simpa using (hf a h).2
        have haa : a = a' := by
          rw [← hc a b ha, ← hc a' b' ha']
          exact congrArg (fun p => col (F.ext p)) heq
        subst haa
        have hm : F.mate (f a) ≠ f a := fun h => F.mate_ne (f a) (congrArg Prod.fst h)
        cases b <;> cases b'
        · rfl
        · exact absurd (by simpa using heq) hm
        · exact absurd (by simpa using heq.symm) hm
        · rfl
    simpa [mul_comm] using this
  have hall : Fintype.card K ≤ ∑ c, #(X c) + #{a | F.Cross col a} := by
    rw [← card_univ]
    refine (card_le_card (t := univ.biUnion X ∪ ({a | F.Cross col a} : Finset K)) ?_).trans
      ((card_union_le _ _).trans (Nat.add_le_add_right card_biUnion_le _))
    intro a _
    rcases inside_or_cross hl (a := a) (by rw [hcol]; exact hs) with ⟨c, h⟩ | h
    · exact mem_union_left _ (mem_biUnion.2 ⟨c, mem_univ _, by rw [hX, mem_filter_univ]; exact h⟩)
    · exact mem_union_right _ (by rw [mem_filter_univ]; exact h)
  omega

/-- **The closed-set step.** For a set `S` of skeleton vertices that no active edge leaves, the edges
at the hubs of `S` together with a set `T` of skeleton edges at `S` are divided into whole parts, and
`T` contains every skeleton edge with both ends in `S`. -/
theorem closed_dvd' [Fintype E] (hl : F.Linked col) {s : ℕ} (hs : 2 ≤ s)
    (hcol : ∀ a, #{e | col e = a} = s) (S : Finset C)
    (hS : ∀ c ∈ S, ∀ i, F.Act col (c, i) → (F.mate (c, i)).1 ∈ S) :
    ∃ T : Finset E, (∀ e ∈ T, ∃ p : C × Fin 3, p.1 ∈ S ∧ F.ext p = e) ∧
      (∀ p : C × Fin 3, p.1 ∈ S → (F.mate p).1 ∈ S → F.ext p ∈ T) ∧
      s ∣ ∑ c ∈ S, (#(F.side c false) + #(F.side c true)) + #T := by
  set R : Finset E := S.biUnion fun c => F.side c false ∪ F.side c true with hR
  set Q : Finset K := R.image col with hQ
  set U : Finset E := {e | col e ∈ Q} with hU
  have hmR : ∀ e, e ∈ R ↔ ∃ c ∈ S, ∃ b, e ∈ F.side c b := by
    intro e
    simp [hR]
  have hRU : R ⊆ U := fun e he => by
    rw [hU, mem_filter_univ]
    exact mem_image_of_mem _ he
  have hUR : U \ R ⊆ (S ×ˢ (univ : Finset (Fin 3))).image F.ext := by
    intro e he
    obtain ⟨heU, heR⟩ := mem_sdiff.1 he
    rw [hU, mem_filter_univ, hQ, mem_image] at heU
    obtain ⟨e0, he0, hc0⟩ := heU
    obtain ⟨c0, hc0S, b0, hb0⟩ := (hmR _).1 he0
    have hin : ∀ e', col e' = col e → ∀ c b, e' ∈ F.side c b → c ∈ S := by
      intro e' he' c b hm
      by_contra hcS
      obtain ⟨p, h1, h2, h3, _⟩ := escape hl (fun x => x ∈ S) ⟨e0, c0, b0, hc0, hc0S, hb0⟩
        ⟨e', c, b, he', hcS, hm⟩
      exact h2 (hS p.1 h1 p.2 h3)
    by_contra hno
    obtain ⟨x, y, hx, hy, hA, hA', ht⟩ := hl (col e)
      (fun e => e ∈ R ∨ e ∈ (S ×ˢ (univ : Finset (Fin 3))).image F.ext)
      ⟨e0, hc0, Or.inl he0⟩ ⟨e, rfl, by tauto⟩
    rcases hA with hA | hA
    · obtain ⟨c, hc, b, hm⟩ := (hmR _).1 hA
      rcases F.touch_side x y c b ht hm with h | ⟨i, rfl, rfl | rfl⟩
      · exact hA' (Or.inl ((hmR _).2 ⟨c, hc, b, h⟩))
      · exact hA' (Or.inl ((hmR _).2 ⟨c, hc, _, F.ph_mem (c, i) _⟩))
      · exact hA' (Or.inr (mem_image_of_mem _ (by simp [hc])))
    · obtain ⟨p, hp, rfl⟩ := mem_image.1 hA
      have hp1 : p.1 ∈ S := (mem_product.1 hp).1
      rcases F.touch_ext p y ht with rfl | ⟨b', rfl⟩ | ⟨b', rfl⟩
      · exact hA' (Or.inr hA)
      · exact hA' (Or.inl ((hmR _).2 ⟨_, hp1, b', F.ph_mem p b'⟩))
      · exact hA' (Or.inl ((hmR _).2 ⟨_, hin _ hy _ _ (F.ph_mem _ b'), b', F.ph_mem _ b'⟩))
  have hcR : #R = ∑ c ∈ S, (#(F.side c false) + #(F.side c true)) := by
    rw [hR, card_biUnion]
    · refine sum_congr rfl fun c _ => card_union_of_disjoint ?_
      rw [Finset.disjoint_left]
      intro e h1 h2
      exact absurd (F.side_disj _ _ _ _ _ h1 h2).2 (by simp)
    · intro c _ c' _ hne
      refine Finset.disjoint_left.2 fun e h1 h2 => ?_
      simp only [mem_union] at h1 h2
      rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> exact hne (F.side_disj _ _ _ _ _ h1 h2).1
  refine ⟨U \ R, fun e he => ?_, ?_, ?_⟩
  · obtain ⟨p, hp, h⟩ := mem_image.1 (hUR he)
    exact ⟨p, (mem_product.1 hp).1, h⟩
  · intro p hp hp'
    rw [mem_sdiff]
    refine ⟨?_, fun h => ?_⟩
    · rw [hU, mem_filter_univ, hQ, mem_image]
      have h2 : 1 < #{e | col e = col (F.ext p)} := by rw [hcol]; omega
      obtain ⟨e1, h1, hne⟩ := Finset.exists_mem_ne h2 (F.ext p)
      rw [mem_filter_univ] at h1
      obtain ⟨x, y, hx, hy, rfl, hA', ht⟩ := hl (col (F.ext p)) (fun e => e = F.ext p)
        ⟨_, rfl, rfl⟩ ⟨e1, h1, hne⟩
      rcases F.touch_ext p y ht with rfl | ⟨b', rfl⟩ | ⟨b', rfl⟩
      · exact absurd rfl hA'
      · exact ⟨_, (hmR _).2 ⟨_, hp, b', F.ph_mem p b'⟩, hy⟩
      · exact ⟨_, (hmR _).2 ⟨_, hp', b', F.ph_mem _ b'⟩, hy⟩
    · obtain ⟨c, _, b, h⟩ := (hmR _).1 h
      exact F.ext_side p c b h
  · rw [← hcR, add_comm, card_sdiff_add_card_eq_card hRU, hU, card_eq_sum_card_fiberwise (f := col)
      (t := Q) (by intro e he; simpa using he)]
    refine Finset.dvd_sum fun a ha => ?_
    have : #{e ∈ ({e | col e ∈ Q} : Finset E) | col e = a} = s := by
      rw [← hcol a, filter_filter]
      congr 1
      ext e
      simp only [mem_filter_univ]
      constructor
      · exact fun h => h.2
      · rintro rfl
        exact ⟨ha, rfl⟩
    rw [this]

end Frame
end PmP04bFix


namespace PmP04bFix
open Finset

/-- The Petersen graph with the vertex `9` removed. Its vertices are `0, …, 8`, and `inn v q` is the
other end of the edge at port `q` of `v`. The three dangling ports are sent to themselves. -/
def inn (v : Fin 9) (q : Fin 3) : Fin 9 × Fin 3 :=
  ![![(1, 0), (4, 1), (5, 0)], ![(0, 0), (2, 0), (6, 0)], ![(1, 1), (3, 0), (7, 0)],
    ![(2, 1), (4, 0), (8, 0)], ![(3, 1), (0, 1), (4, 2)], ![(0, 2), (7, 1), (8, 1)],
    ![(1, 2), (8, 2), (6, 2)], ![(2, 2), (5, 1), (7, 2)], ![(3, 2), (5, 2), (6, 1)]] v q

/-- The dangling ports, at the three neighbours of the removed vertex. -/
def Dang (v : Fin 9) (q : Fin 3) : Prop := q = 2 ∧ (v = 4 ∨ v = 6 ∨ v = 7)

instance (v : Fin 9) (q : Fin 3) : Decidable (Dang v q) := by unfold Dang; infer_instance

lemma inn_facts : ∀ v q, ¬ Dang v q →
    inn (inn v q).1 (inn v q).2 = (v, q) ∧ ¬ Dang (inn v q).1 (inn v q).2 ∧ (inn v q).1 ≠ v := by
  decide +kernel

/-- The six five-cycles of the Petersen graph that avoid the removed vertex, and the set of all nine
vertices. -/
def cycles : List (Finset (Fin 9)) :=
  [{0, 1, 2, 3, 4}, {0, 1, 2, 7, 5}, {0, 1, 6, 8, 5}, {1, 2, 3, 8, 6}, {2, 3, 8, 5, 7}, {0, 4, 3, 8, 5},
    univ]

lemma cycles_card : ∀ S ∈ cycles, #S = 5 ∨ #S = 9 := by decide +kernel

/-- If the port `x v` is unused at every `v`, some five-cycle has no used port leaving it. -/
def HasClosed (x : Fin 9 → Fin 3) : Prop :=
  ∃ S ∈ cycles, ∀ v ∈ S, ∀ q, q ≠ x v → ¬ Dang v q ∧ (inn v q).1 ∈ S

instance (x : Fin 9 → Fin 3) : Decidable (HasClosed x) := by unfold HasClosed; infer_instance

/-- The last three choices in the search below. -/
def Tail (x0 x1 x4 x5 x2 x6 : Fin 3) : Prop :=
  ∀ x3 : Fin 3, (x2 = 1 ↔ x3 = 0) → (x3 = 1 ↔ x4 = 0) →
    ∀ x7 : Fin 3, (x2 = 2 ↔ x7 = 0) → (x5 = 1 ↔ x7 = 1) →
    ∀ x8 : Fin 3, (x3 = 2 ↔ x8 = 0) → (x5 = 2 ↔ x8 = 1) → (x6 = 1 ↔ x8 = 2) →
    HasClosed ![x0, x1, x2, x3, x4, x5, x6, x7, x8]

instance (x0 x1 x4 x5 x2 x6 : Fin 3) : Decidable (Tail x0 x1 x4 x5 x2 x6) := by
  unfold Tail; infer_instance

/-- The last five choices in the search below. -/
def Mid (x0 x1 x4 x5 : Fin 3) : Prop :=
  ∀ x2 : Fin 3, (x1 = 1 ↔ x2 = 0) → ∀ x6 : Fin 3, (x1 = 2 ↔ x6 = 0) → Tail x0 x1 x4 x5 x2 x6

instance (x0 x1 x4 x5 : Fin 3) : Decidable (Mid x0 x1 x4 x5) := by unfold Mid; infer_instance

lemma closed_aux : ∀ x0 x1 : Fin 3, (x0 = 0 ↔ x1 = 0) → ∀ x4 : Fin 3, (x0 = 1 ↔ x4 = 1) →
    ∀ x5 : Fin 3, (x0 = 2 ↔ x5 = 0) → Mid x0 x1 x4 x5 := by
  decide +kernel

/-- If exactly one port is unused at every vertex, consistently along edges, then a five-cycle or the
whole copy is closed. This expresses that the Petersen graph has no Hamiltonian cycle. -/
lemma closed_cycle (o : Fin 9 → Fin 3)
    (h : ∀ v q, ¬ Dang v q → (o v = q ↔ o (inn v q).1 = (inn v q).2)) :
    ∃ S ∈ cycles, ∀ v ∈ S, ∀ q, q ≠ o v → ¬ Dang v q ∧ (inn v q).1 ∈ S := by
  obtain ⟨S, hS, hh⟩ := closed_aux (o 0) (o 1) (h 0 0 (by decide)) (o 4) (h 0 1 (by decide))
    (o 5) (h 0 2 (by decide)) (o 2) (h 1 1 (by decide)) (o 6) (h 1 2 (by decide))
    (o 3) (h 2 1 (by decide)) (h 3 1 (by decide)) (o 7) (h 2 2 (by decide)) (h 5 1 (by decide))
    (o 8) (h 3 2 (by decide)) (h 5 2 (by decide)) (h 6 1 (by decide))
  refine ⟨S, hS, fun v hv q hq => hh v hv q ?_⟩
  fin_cases v <;> exact hq

/-- Skeleton vertices: `2 * k` copies of the nine-vertex graph. -/
abbrev C (k : ℕ) := ZMod (2 * k) × Fin 9

variable {k : ℕ}

instance neZero_two_mul [hk : Fact (3 ≤ k)] : NeZero (2 * k) := ⟨by have := hk.1; omega⟩

/-- The skeleton. The copies are joined along a cycle of length `2 * k` and its long diagonals. -/
def mate (p : C k × Fin 3) : C k × Fin 3 :=
  if Dang p.1.2 p.2 then
    if p.1.2 = 4 then ((p.1.1 + 1, 6), 2) else if p.1.2 = 6 then ((p.1.1 - 1, 4), 2)
    else ((p.1.1 + k, 7), 2)
  else ((p.1.1, (inn p.1.2 p.2).1), (inn p.1.2 p.2).2)

lemma two_k : (k : ZMod (2 * k)) + k = 0 := by
  have := ZMod.natCast_self (2 * k)
  push_cast at this
  linear_combination this

lemma cast_ne [Fact (3 ≤ k)] {m n : ℕ} (hm : m < 2 * k) (hn : n < 2 * k) (h : m ≠ n) :
    (m : ZMod (2 * k)) ≠ n := by
  intro hh
  rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt hm, Nat.mod_eq_of_lt hn] at hh
  exact h hh

lemma one_ne [hk : Fact (3 ≤ k)] : (1 : ZMod (2 * k)) ≠ 0 := by
  have := cast_ne (k := k) (m := 1) (n := 0) (by have := hk.1; omega) (by have := hk.1; omega) (by omega)
  simpa using this

lemma k_ne [hk : Fact (3 ≤ k)] : (k : ZMod (2 * k)) ≠ 0 := by
  have := cast_ne (k := k) (m := k) (n := 0) (by have := hk.1; omega) (by have := hk.1; omega)
    (by have := hk.1; omega)
  simpa using this

lemma mate4 (i : ZMod (2 * k)) : mate ((i, 4), 2) = ((i + 1, 6), 2) := by simp [mate, Dang]
lemma mate6 (i : ZMod (2 * k)) : mate ((i, 6), 2) = ((i - 1, 4), 2) := by simp [mate, Dang]
lemma mate7 (i : ZMod (2 * k)) : mate ((i, 7), 2) = ((i + k, 7), 2) := by simp [mate, Dang]
lemma mate_inn (i : ZMod (2 * k)) {v : Fin 9} {q : Fin 3} (h : ¬ Dang v q) :
    mate ((i, v), q) = ((i, (inn v q).1), (inn v q).2) := by simp [mate, h]

lemma mate_mate (p : C k × Fin 3) : mate (mate p) = p := by
  obtain ⟨⟨i, v⟩, q⟩ := p
  by_cases h : Dang v q
  · obtain ⟨rfl, rfl | rfl | rfl⟩ := h
    · rw [mate4, mate6, add_sub_cancel_right]
    · rw [mate6, mate4, sub_add_cancel]
    · rw [mate7, mate7, add_assoc, two_k, add_zero]
  · obtain ⟨h1, h2, _⟩ := inn_facts v q h
    rw [mate_inn i h, mate_inn i h2, h1]

lemma mate_ne [Fact (3 ≤ k)] (p : C k × Fin 3) : (mate p).1 ≠ p.1 := by
  obtain ⟨⟨i, v⟩, q⟩ := p
  by_cases h : Dang v q
  · obtain ⟨rfl, rfl | rfl | rfl⟩ := h
    · rw [mate4]
      simp
    · rw [mate6]
      simp
    · rw [mate7]
      intro hh
      exact k_ne (by simpa using congrArg Prod.fst hh)
  · rw [mate_inn i h]
    intro hh
    exact (inn_facts v q h).2.2 (congrArg Prod.snd hh)

/-! ### The skeleton is 3-edge-connected -/

/-- One port for each of the twelve edges inside a copy. -/
def edg (a : Fin 12) : Fin 9 × Fin 3 :=
  ![(0, 0), (0, 1), (0, 2), (1, 1), (1, 2), (2, 1), (2, 2), (3, 1), (3, 2), (5, 1), (5, 2), (6, 1)] a

lemma edg_ok : ∀ a, ¬ Dang (edg a).1 (edg a).2 := by decide +kernel

lemma edg_ne : ∀ a b, a ≠ b → edg a ≠ edg b ∧ edg a ≠ inn (edg b).1 (edg b).2 := by
  decide +kernel

/-- The side function `g` changes along the edge `a`. -/
def Cut (g : Fin 9 → Bool) (a : Fin 12) : Prop := g (edg a).1 ≠ g (inn (edg a).1 (edg a).2).1

instance (g : Fin 9 → Bool) (a : Fin 12) : Decidable (Cut g a) := by unfold Cut; infer_instance

lemma split_two : ∀ g : Fin 9 → Bool, (∃ v, g v ≠ g 0) → ∃ a b, a ≠ b ∧ Cut g a ∧ Cut g b := by
  decide +kernel

lemma split_three : ∀ g : Fin 9 → Bool, (∃ v, g v ≠ g 0) → g 4 = g 6 → g 4 = g 7 →
    ∃ a b, a ≠ b ∧ Cut g a ∧ Cut g b ∧ ∃ c, a ≠ c ∧ b ≠ c ∧ Cut g c := by
  decide +kernel

/-- The skeleton edge at `p` joins vertices on different sides. -/
def Cr (g : C k → Bool) (p : C k × Fin 3) : Prop := g p.1 ≠ g (mate p).1

lemma cr_edg {g : C k → Bool} {i : ZMod (2 * k)} {a : Fin 12} (h : Cut (fun v => g (i, v)) a) :
    Cr g ((i, (edg a).1), (edg a).2) := by
  unfold Cr
  rw [mate_inn i (edg_ok a)]
  exact h

/-- Two ports lie on different skeleton edges. -/
def Df (p q : C k × Fin 3) : Prop := p ≠ q ∧ p ≠ mate q

lemma df_edg (i : ZMod (2 * k)) {a b : Fin 12} (h : a ≠ b) :
    Df ((i, (edg a).1), (edg a).2) ((i, (edg b).1), (edg b).2) := by
  obtain ⟨h1, h2⟩ := edg_ne a b h
  refine ⟨fun hh => h1 ?_, fun hh => h2 ?_⟩
  · simp only [Prod.mk.injEq] at hh
    exact Prod.ext hh.1.2 hh.2
  · rw [mate_inn i (edg_ok b)] at hh
    simp only [Prod.mk.injEq] at hh
    exact Prod.ext hh.1.2 hh.2

lemma walk (G : ZMod (2 * k) → Bool) (a : ZMod (2 * k)) (n : ℕ) (h : G a ≠ G (a + n)) :
    ∃ t < n, G (a + t) ≠ G (a + t + 1) := by
  induction n with
  | zero => simp at h
  | succ n ih =>
    by_cases hn : G a = G (a + n)
    · refine ⟨n, by omega, ?_⟩
      rw [← hn]
      rw [Nat.cast_succ, ← add_assoc] at h
      exact h
    · obtain ⟨t, ht, h'⟩ := ih hn
      exact ⟨t, by omega, h'⟩

/-- **The skeleton is 3-edge-connected**: every partition of its vertices into two nonempty sides
is crossed by three different edges. -/
theorem three_cross [hk : Fact (3 ≤ k)] (g : C k → Bool) (h : ∃ c c', g c ≠ g c') :
    ∃ p q r, Cr g p ∧ Cr g q ∧ Cr g r ∧ Df p q ∧ Df p r ∧ Df q r := by
  have hk3 := hk.1
  by_cases hs : ∃ i v, g (i, v) ≠ g (i, 0)
  · obtain ⟨i, hi⟩ := hs
    obtain ⟨a, b, hab, ha, hb⟩ := split_two (fun v => g (i, v)) hi
    by_contra hno
    have key : ∀ p, Df ((i, (edg a).1), (edg a).2) p → Df ((i, (edg b).1), (edg b).2) p → ¬ Cr g p :=
      fun p h1 h2 h3 => hno ⟨_, _, _, cr_edg ha, cr_edg hb, h3, df_edg i hab, h1, h2⟩
    have hd : ∀ (c : Fin 12) (j : ZMod (2 * k)) (v : Fin 9), Dang v 2 →
        Df ((i, (edg c).1), (edg c).2) ((j, v), 2) := by
      intro c j v hv
      have h1 := edg_ok c
      constructor
      · intro hh
        simp only [Prod.mk.injEq] at hh
        rw [hh.1.2, hh.2] at h1
        exact h1 hv
      · intro hh
        obtain ⟨_, rfl | rfl | rfl⟩ := hv
        · rw [mate4] at hh
          simp only [Prod.mk.injEq] at hh
          rw [hh.1.2, hh.2] at h1
          exact h1 (by decide)
        · rw [mate6] at hh
          simp only [Prod.mk.injEq] at hh
          rw [hh.1.2, hh.2] at h1
          exact h1 (by decide)
        · rw [mate7] at hh
          simp only [Prod.mk.injEq] at hh
          rw [hh.1.2, hh.2] at h1
          exact h1 (by decide)
    have hD : ∀ j v, Dang v 2 → g (j, v) = g (mate ((j, v), 2)).1 := fun j v hv =>
      not_not.1 (key ((j, v), 2) (hd a j v hv) (hd b j v hv))
    have hmono : ∀ j, j ≠ i → ∀ v, g (j, v) = g (j, 0) := by
      intro j hj
      by_contra! hv
      obtain ⟨c, _, _, hc, _⟩ := split_two (fun v => g (j, v)) hv
      have hdf : ∀ e : Fin 12, Df ((i, (edg e).1), (edg e).2) ((j, (edg c).1), (edg c).2) := by
        intro e
        constructor
        · intro hh
          exact hj (congrArg (fun x : C k × Fin 3 => x.1.1) hh).symm
        · intro hh
          rw [mate_inn j (edg_ok c)] at hh
          exact hj (congrArg (fun x : C k × Fin 3 => x.1.1) hh).symm
      exact key _ (hdf a) (hdf b) (cr_edg hc)
    have hstep : ∀ j, j ≠ i → j + 1 ≠ i → g (j, 0) = g (j + 1, 0) := by
      intro j h1 h2
      have := hD j 4 (by decide)
      rw [mate4] at this
      rwa [hmono j h1, hmono _ h2] at this
    have hall : ∀ n : ℕ, n < 2 * k - 1 → g (i + 1 + n, 0) = g (i + 1, 0) := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        intro hn
        rw [← ih (by omega), Nat.cast_succ, ← add_assoc]
        refine (hstep _ ?_ ?_).symm
        · intro hh
          have : ((n + 1 : ℕ) : ZMod (2 * k)) = (0 : ℕ) := by
            push_cast
            linear_combination hh
          exact cast_ne (by omega) (by omega) (by omega) this
        · intro hh
          have : ((n + 2 : ℕ) : ZMod (2 * k)) = (0 : ℕ) := by
            push_cast
            linear_combination hh
          exact cast_ne (by omega) (by omega) (by omega) this
    have h4 : g (i, 4) = g (i + 1, 0) := by
      have := hD i 4 (by decide)
      rw [mate4] at this
      rw [this, hmono]
      simpa using one_ne
    have h6 : g (i, 6) = g (i + 1, 0) := by
      have := hD i 6 (by decide)
      rw [mate6] at this
      rw [this, hmono _ (by simpa using one_ne), ← hall (2 * k - 2) (by omega)]
      congr 2
      have h2 : ((2 * k - 2 : ℕ) : ZMod (2 * k)) + 2 = 0 := by
        rw [Nat.cast_sub (by omega)]
        push_cast
        linear_combination two_k (k := k)
      linear_combination -h2
    have h7 : g (i, 7) = g (i + 1, 0) := by
      have := hD i 7 (by decide)
      rw [mate7] at this
      rw [this, hmono, ← hall (k - 1) (by omega)]
      · congr 2
        rw [Nat.cast_sub (by omega)]
        push_cast
        ring
      · intro hh
        exact k_ne (by simpa using hh)
    obtain ⟨a', b', h1, h2, h3, c', h4', h5, h6'⟩ := split_three (fun v => g (i, v)) hi
      (h4.trans h6.symm) (h4.trans h7.symm)
    exact hno ⟨_, _, _, cr_edg h2, cr_edg h3, cr_edg h6', df_edg i h1, df_edg i h4', df_edg i h5⟩
  · push Not at hs
    set G : ZMod (2 * k) → Bool := fun i => g (i, 0) with hG
    have hg : ∀ i v, g (i, v) = G i := hs
    obtain ⟨⟨i0, v0⟩, ⟨i1, v1⟩, hne⟩ := h
    rw [hg, hg] at hne
    obtain ⟨t, _, ht⟩ := walk G i0 (i1 - i0).val (by
      rw [ZMod.natCast_zmod_val]
      simpa using hne)
    generalize i0 + (t : ZMod (2 * k)) = i at ht
    have c4 : ∀ j, G j ≠ G (j + 1) → Cr g ((j, 4), 2) := by
      intro j hj
      unfold Cr
      rw [mate4, hg, hg]
      exact hj
    have c7 : ∀ j, G j ≠ G (j + k) → Cr g ((j, 7), 2) := by
      intro j hj
      unfold Cr
      rw [mate7, hg, hg]
      exact hj
    have d44 : ∀ j k : ZMod (2 * k), j ≠ k → Df ((j, 4), 2) ((k, 4), 2) := by
      intro j k hjk
      refine ⟨by simpa using hjk, ?_⟩
      rw [mate4]
      simp
    have d47 : ∀ j k : ZMod (2 * k), Df ((j, 4), 2) ((k, 7), 2) := by
      intro j k
      refine ⟨by simp, ?_⟩
      rw [mate7]
      simp
    have d74 : ∀ j k : ZMod (2 * k), Df ((k, 7), 2) ((j, 4), 2) := by
      intro j k
      refine ⟨by simp, ?_⟩
      rw [mate4]
      simp
    have hA : (∃ n : ℕ, n < k - 1 ∧ G (i + 1 + n) ≠ G (i + 1 + n + 1)) ∨ G i ≠ G (i + k) := by
      by_cases hh : G (i + 1) = G (i + 1 + (k - 1 : ℕ))
      · refine Or.inr ?_
        rw [show i + k = i + 1 + (k - 1 : ℕ) by rw [Nat.cast_sub (by omega)]; push_cast; ring, ← hh]
        exact ht
      · exact Or.inl (walk G _ (k - 1) hh)
    have hB : (∃ n : ℕ, n < k - 1 ∧ G (i + 1 + k + n) ≠ G (i + 1 + k + n + 1)) ∨ G (i + 1) ≠ G (i + 1 + k) := by
      by_cases hh : G (i + 1) = G (i + 1 + k)
      · refine Or.inl (walk G _ (k - 1) ?_)
        rw [show i + 1 + k + (k - 1 : ℕ) = i by
          rw [Nat.cast_sub (by omega)]
          push_cast
          linear_combination two_k (k := k), ← hh]
        exact ht.symm
      · exact Or.inr hh
    have e1 : ∀ n : ℕ, n < k - 1 → i ≠ i + 1 + n := by
      intro n hn hh
      have : ((n + 1 : ℕ) : ZMod (2 * k)) = (0 : ℕ) := by
        push_cast
        linear_combination -hh
      exact cast_ne (by omega) (by omega) (by omega) this
    have e2 : ∀ n : ℕ, n < k - 1 → i ≠ i + 1 + k + n := by
      intro n hn hh
      have : ((n + 1 + k : ℕ) : ZMod (2 * k)) = (0 : ℕ) := by
        push_cast
        linear_combination -hh
      exact cast_ne (by omega) (by omega) (by omega) this
    rcases hA with ⟨n, hn, hA⟩ | hA <;> rcases hB with ⟨m, hm, hB⟩ | hB
    · refine ⟨_, _, _, c4 _ ht, c4 _ hA, c4 _ hB, d44 _ _ (e1 n hn), d44 _ _ (e2 m hm), d44 _ _ ?_⟩
      intro hh
      have : ((n + 1 : ℕ) : ZMod (2 * k)) = (m + 1 + k : ℕ) := by
        push_cast
        linear_combination hh
      exact cast_ne (by omega) (by omega) (by omega) this
    · exact ⟨_, _, _, c4 _ ht, c4 _ hA, c7 _ hB, d44 _ _ (e1 n hn), d47 _ _, d47 _ _⟩
    · exact ⟨_, _, _, c4 _ ht, c7 _ hA, c4 _ hB, d47 _ _, d44 _ _ (e2 m hm), d74 _ _⟩
    · refine ⟨_, _, _, c4 _ ht, c7 _ hA, c7 _ hB, d47 _ _, d47 _ _, ?_, ?_⟩
      · simpa using one_ne
      · rw [mate7]
        intro hh
        have : ((k + 1 : ℕ) : ZMod (2 * k)) = (0 : ℕ) := by
          have := congrArg (fun x : C k × Fin 3 => x.1.1) hh
          simp only at this
          push_cast
          linear_combination -this
        exact cast_ne (by omega) (by omega) (by omega) this

end PmP04bFix

namespace PmP04bFix
open Finset

/-! ### Cubic skeletons -/

/-- A finite cubic graph given by its ports: vertex `c` has the ports `(c, 0), (c, 1), (c, 2)` and the
edge at port `p` ends at port `mate p`. The last field says that it is 3-edge-connected: every
partition of the vertices into two nonempty sides is crossed by three different edges. -/
structure Skel where
  Q : Type
  fQ : Fintype Q
  q0 : Q
  mate : Q × Fin 3 → Q × Fin 3
  mate_mate : ∀ p, mate (mate p) = p
  mate_ne : ∀ p, (mate p).1 ≠ p.1
  three : ∀ g : Q → Bool, (∃ c c', g c ≠ g c') → ∃ p q r,
    g p.1 ≠ g (mate p).1 ∧ g q.1 ≠ g (mate q).1 ∧ g r.1 ≠ g (mate r).1 ∧
    (p ≠ q ∧ p ≠ mate q) ∧ (p ≠ r ∧ p ≠ mate r) ∧ (q ≠ r ∧ q ≠ mate r)

attribute [instance] Skel.fQ

namespace Skel
variable (K : Skel)

/-- The skeleton edge at `p` joins vertices on different sides. -/
def Cr (g : K.Q → Bool) (p : K.Q × Fin 3) : Prop := g p.1 ≠ g (K.mate p).1

/-- Two ports lie on different skeleton edges. -/
def Df (p q : K.Q × Fin 3) : Prop := p ≠ q ∧ p ≠ K.mate q

/-- Every vertex is replaced by the complete bipartite graph with parts `{3, 4}` and `{0, 1, 2}`; the
vertices `0, 1, 2` take over the three edges. -/
def bmate (p : (K.Q × Fin 5) × Fin 3) : (K.Q × Fin 5) × Fin 3 :=
  if p.1.2 = 3 then ((p.1.1, p.2.castLE (by omega)), 0)
  else if p.1.2 = 4 then ((p.1.1, p.2.castLE (by omega)), 1)
  else if p.2 = 2 then (((K.mate (p.1.1, Fin.ofNat 3 p.1.2.1)).1,
    (K.mate (p.1.1, Fin.ofNat 3 p.1.2.1)).2.castLE (by omega)), 2)
  else ((p.1.1, if p.2 = 0 then 3 else 4), Fin.ofNat 3 p.1.2.1)

/-- The vertex of the bipartite graph that carries the old port `i`. -/
def pv (i : Fin 3) : Fin 5 := i.castLE (by omega)

variable {K}

lemma bmate3 (c : K.Q) (i : Fin 3) : K.bmate ((c, 3), i) = ((c, pv i), 0) := by simp [bmate, pv]
lemma bmate4 (c : K.Q) (i : Fin 3) : K.bmate ((c, 4), i) = ((c, pv i), 1) := by simp [bmate, pv]

lemma pv_facts : ∀ i : Fin 3, pv i ≠ 3 ∧ pv i ≠ 4 ∧ Fin.ofNat 3 (pv i).1 = i := by decide

lemma pv_inj : ∀ i j : Fin 3, pv i = pv j → i = j := by decide

lemma bmate0 (c : K.Q) (i : Fin 3) : K.bmate ((c, pv i), 0) = ((c, 3), i) := by
  obtain ⟨h1, h2, h3⟩ := pv_facts i
  simp only [bmate, h1, h2, h3, ite_false, ite_true]
  simp
lemma bmate1 (c : K.Q) (i : Fin 3) : K.bmate ((c, pv i), 1) = ((c, 4), i) := by
  obtain ⟨h1, h2, h3⟩ := pv_facts i
  simp only [bmate, h1, h2, h3, ite_false]
  simp
lemma bmate2 (c : K.Q) (i : Fin 3) : K.bmate ((c, pv i), 2) =
    (((K.mate (c, i)).1, pv (K.mate (c, i)).2), 2) := by
  obtain ⟨h1, h2, h3⟩ := pv_facts i
  simp only [bmate, h1, h2, h3, ite_false]
  simp [pv]

lemma fin5 : ∀ v : Fin 5, v = 3 ∨ v = 4 ∨ ∃ i, v = pv i := by decide
lemma fin3 : ∀ q : Fin 3, q = 0 ∨ q = 1 ∨ q = 2 := by decide

/-- Every port of the new graph, listed. -/
lemma port_cases (p : (K.Q × Fin 5) × Fin 3) : (∃ c i, p = ((c, 3), i)) ∨ (∃ c i, p = ((c, 4), i)) ∨
    (∃ c i, p = ((c, pv i), 0)) ∨ (∃ c i, p = ((c, pv i), 1)) ∨ ∃ c i, p = ((c, pv i), 2) := by
  obtain ⟨⟨c, v⟩, q⟩ := p
  rcases fin5 v with rfl | rfl | ⟨i, rfl⟩
  · exact Or.inl ⟨c, q, rfl⟩
  · exact Or.inr (Or.inl ⟨c, q, rfl⟩)
  · rcases fin3 q with rfl | rfl | rfl
    · exact Or.inr (Or.inr (Or.inl ⟨c, i, rfl⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨c, i, rfl⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨c, i, rfl⟩)))

lemma bmate_bmate (p : (K.Q × Fin 5) × Fin 3) : K.bmate (K.bmate p) = p := by
  rcases port_cases p with ⟨c, i, rfl⟩ | ⟨c, i, rfl⟩ | ⟨c, i, rfl⟩ | ⟨c, i, rfl⟩ | ⟨c, i, rfl⟩
  · rw [bmate3, bmate0]
  · rw [bmate4, bmate1]
  · rw [bmate0, bmate3]
  · rw [bmate1, bmate4]
  · rw [bmate2, bmate2, Prod.mk.eta, K.mate_mate]

lemma bmate_ne (p : (K.Q × Fin 5) × Fin 3) : (K.bmate p).1 ≠ p.1 := by
  rcases port_cases p with ⟨c, i, rfl⟩ | ⟨c, i, rfl⟩ | ⟨c, i, rfl⟩ | ⟨c, i, rfl⟩ | ⟨c, i, rfl⟩
  · rw [bmate3]
    exact fun h => (pv_facts i).1 (congrArg Prod.snd h)
  · rw [bmate4]
    exact fun h => (pv_facts i).2.1 (congrArg Prod.snd h)
  · rw [bmate0]
    exact fun h => (pv_facts i).1 (congrArg Prod.snd h).symm
  · rw [bmate1]
    exact fun h => (pv_facts i).2.1 (congrArg Prod.snd h).symm
  · rw [bmate2]
    exact fun h => K.mate_ne (c, i) (Prod.mk.inj h).1

/-- The six inner edges, named by their port at `3` or `4`. -/
def iv (b : Bool) : Fin 5 := if b then 4 else 3

/-- A partition of the bipartite graph into two sides is crossed by three inner edges, or it cuts off
one of the vertices `0, 1, 2` and is crossed by its two inner edges. -/
lemma inner_cut : ∀ g : Fin 5 → Bool, (∃ v, g v ≠ g 3) →
    (∃ a b c : Bool × Fin 3, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ g (iv a.1) ≠ g (pv a.2) ∧
      g (iv b.1) ≠ g (pv b.2) ∧ g (iv c.1) ≠ g (pv c.2)) ∨
    ∃ i, g (pv i) ≠ g 3 ∧ g 4 = g 3 ∧ ∀ j, j ≠ i → g (pv j) = g 3 := by
  decide +kernel

lemma bmate_iv (c : K.Q) (b : Bool) (i : Fin 3) :
    K.bmate ((c, iv b), i) = ((c, pv i), if b then 1 else 0) := by
  cases b
  · exact bmate3 c i
  · exact bmate4 c i

lemma iv_facts : ∀ (b b' : Bool) (i j : Fin 3), iv b ≠ pv i ∧ (iv b = iv b' → b = b') ∧
    (if b then (1 : Fin 3) else 0) ≠ 2 ∧ (pv i = pv j → i = j) := by decide

/-- Two different inner edges, or inner edges of different copies. -/
lemma df_inner {c c' : K.Q} {a b : Bool × Fin 3} (h : (c, a) ≠ (c', b)) :
    ((c, iv a.1), a.2) ≠ ((c', iv b.1), b.2) ∧ ((c, iv a.1), a.2) ≠ K.bmate ((c', iv b.1), b.2) := by
  constructor
  · intro hh
    simp only [Prod.mk.injEq] at hh
    exact h (Prod.ext hh.1.1 (Prod.ext ((iv_facts a.1 b.1 0 0).2.1 hh.1.2) hh.2))
  · rw [bmate_iv]
    intro hh
    simp only [Prod.mk.injEq] at hh
    exact (iv_facts a.1 b.1 b.2 0).1 hh.1.2

lemma df_outer (c c' : K.Q) (a : Bool × Fin 3) (i : Fin 3) :
    ((c, iv a.1), a.2) ≠ ((c', pv i), 2) ∧ ((c, iv a.1), a.2) ≠ K.bmate ((c', pv i), 2) := by
  constructor
  · intro hh
    simp only [Prod.mk.injEq] at hh
    exact (iv_facts a.1 a.1 i 0).1 hh.1.2
  · rw [bmate2]
    intro hh
    simp only [Prod.mk.injEq] at hh
    exact (iv_facts a.1 a.1 _ 0).1 hh.1.2

lemma df_outer2 {p q : K.Q × Fin 3} (h : p ≠ q ∧ p ≠ K.mate q) :
    ((p.1, pv p.2), (2 : Fin 3)) ≠ ((q.1, pv q.2), 2) ∧
      ((p.1, pv p.2), (2 : Fin 3)) ≠ K.bmate ((q.1, pv q.2), 2) := by
  constructor
  · intro hh
    simp only [Prod.mk.injEq, and_true] at hh
    exact h.1 (Prod.ext hh.1 (pv_inj _ _ hh.2))
  · rw [bmate2]
    intro hh
    simp only [Prod.mk.injEq, and_true] at hh
    exact h.2 (Prod.ext hh.1 (pv_inj _ _ hh.2))

/-- The blown-up graph is again 3-edge-connected. -/
theorem bthree (g : K.Q × Fin 5 → Bool) (h : ∃ c c', g c ≠ g c') : ∃ p q r : (K.Q × Fin 5) × Fin 3,
    g p.1 ≠ g (K.bmate p).1 ∧ g q.1 ≠ g (K.bmate q).1 ∧ g r.1 ≠ g (K.bmate r).1 ∧
    (p ≠ q ∧ p ≠ K.bmate q) ∧ (p ≠ r ∧ p ≠ K.bmate r) ∧ (q ≠ r ∧ q ≠ K.bmate r) := by
  classical
  have hin : ∀ c (a : Bool × Fin 3), g (c, iv a.1) ≠ g (c, pv a.2) →
      g ((c, iv a.1), a.2).1 ≠ g (K.bmate ((c, iv a.1), a.2)).1 := by
    intro c a h
    rw [bmate_iv]
    exact h
  by_contra hno
  -- at most one vertex is cut off from its copy
  have hone : ∀ c i, g (c, pv i) ≠ g (c, 3) → g (c, 4) = g (c, 3) →
      ∀ p, ((c, iv false), i) ≠ p ∧ ((c, iv false), i) ≠ K.bmate p →
        ((c, iv true), i) ≠ p ∧ ((c, iv true), i) ≠ K.bmate p → g p.1 = g (K.bmate p).1 := by
    intro c i h1 h2 p h3 h4
    by_contra h5
    exact hno ⟨_, _, p, hin c (false, i) (Ne.symm h1), hin c (true, i) (by
      change g (c, 4) ≠ _
      rw [h2]
      exact Ne.symm h1), h5, df_inner (by simp), h3, h4⟩
  have hshape : ∀ c, (∃ v, g (c, v) ≠ g (c, 3)) → ∃ i, g (c, pv i) ≠ g (c, 3) ∧ g (c, 4) = g (c, 3) ∧
      ∀ j, j ≠ i → g (c, pv j) = g (c, 3) := by
    intro c hc
    rcases inner_cut (fun v => g (c, v)) hc with ⟨a, b, d, h1, h2, h3, h4, h5, h6⟩ | h
    · exact absurd ⟨_, _, _, hin c a h4, hin c b h5, hin c d h6, df_inner (by simpa using h1),
        df_inner (by simpa using h2), df_inner (by simpa using h3)⟩ hno
    · exact h
  -- the value of a copy
  by_cases hg : ∃ c c', g (c, 3) ≠ g (c', 3)
  · obtain ⟨p, q, r, hp, hq, hr, h1, h2, h3⟩ := K.three (fun c => g (c, 3)) hg
    by_cases hc : ∃ c v, g (c, v) ≠ g (c, 3)
    · obtain ⟨c, hc⟩ := hc
      obtain ⟨i, hi1, hi2, hi3⟩ := hshape c hc
      have hflat : ∀ c', c' ≠ c → ∀ v, g (c', v) = g (c', 3) := by
        intro c' hne
        by_contra! hv
        obtain ⟨j, hj1, hj2, _⟩ := hshape c' hv
        have := hone c i hi1 hi2 ((c', iv false), j) (df_inner (a := (false, i)) (b := (false, j))
          (by simp [Ne.symm hne])) (df_inner (a := (true, i)) (b := (false, j)) (by simp))
        exact hin c' (false, j) (Ne.symm hj1) this
      have hout : ∀ p : K.Q × Fin 3, g (p.1, pv p.2) = g ((K.mate p).1, pv (K.mate p).2) := by
        intro p
        have := hone c i hi1 hi2 ((p.1, pv p.2), 2) (df_outer c p.1 (false, i) p.2)
          (df_outer c p.1 (true, i) p.2)
        rw [bmate2] at this
        exact this
      have key : ∀ p : K.Q × Fin 3, g (p.1, 3) ≠ g ((K.mate p).1, 3) → p = (c, i) ∨ K.mate p = (c, i) := by
        intro p hp
        by_contra! hh
        have e : ∀ p : K.Q × Fin 3, p ≠ (c, i) → g (p.1, pv p.2) = g (p.1, 3) := by
          intro p hp
          by_cases hpc : p.1 = c
          · rw [hpc]
            exact hi3 _ fun h => hp (Prod.ext hpc h)
          · exact hflat _ hpc _
        exact hp (by rw [← e p hh.1, ← e _ hh.2]; exact hout p)
      rcases key p hp with a | a <;> rcases key q hq with b | b
      · exact h1.1 (a.trans b.symm)
      · exact h1.2 (a.trans b.symm)
      · exact h1.2 (by rw [← K.mate_mate p, a, ← b])
      · exact h1.1 (by rw [← K.mate_mate p, a, ← b, K.mate_mate])
    · push Not at hc
      have hE : ∀ p : K.Q × Fin 3, g (p.1, 3) ≠ g ((K.mate p).1, 3) →
          g ((p.1, pv p.2), (2 : Fin 3)).1 ≠ g (K.bmate ((p.1, pv p.2), 2)).1 := by
        intro p hp
        rw [bmate2]
        change g (p.1, pv p.2) ≠ g ((K.mate p).1, pv (K.mate p).2)
        rw [hc p.1 (pv p.2), hc (K.mate p).1]
        exact hp
      exact hno ⟨_, _, _, hE p hp, hE q hq, hE r hr, df_outer2 h1, df_outer2 h2, df_outer2 h3⟩
  · push Not at hg
    have hc : ∃ c v, g (c, v) ≠ g (c, 3) := by
      by_contra! hc
      obtain ⟨⟨c, v⟩, ⟨c', v'⟩, h⟩ := h
      exact h (by rw [hc, hc c' v']; exact hg _ _)
    obtain ⟨c, hc⟩ := hc
    obtain ⟨i, hi1, hi2, hi3⟩ := hshape c hc
    have h1 := hone c i hi1 hi2 ((c, pv i), 2) (df_outer c c (false, i) i) (df_outer c c (true, i) i)
    rw [bmate2] at h1
    have hne : (K.mate (c, i)).1 ≠ c := K.mate_ne (c, i)
    have hv : g ((K.mate (c, i)).1, pv (K.mate (c, i)).2) ≠ g ((K.mate (c, i)).1, 3) := by
      rw [← show g (c, pv i) = _ from h1, hg _ c]
      exact hi1
    have := hone c i hi1 hi2 (((K.mate (c, i)).1, iv false), (K.mate (c, i)).2)
      (df_inner (a := (false, i)) (b := (false, _)) (by simp [Ne.symm hne]))
      (df_inner (a := (true, i)) (b := (false, _)) (by simp))
    exact hin _ (false, (K.mate (c, i)).2) (Ne.symm hv) this

/-- Neither one nor three of the three values are true. -/
def evn (a : Fin 3 → Bool) : Bool := decide (#{j | a j = true} ≠ 1) && decide (#{j | a j = true} ≠ 3)

lemma evn_iff (a : Fin 3 → Bool) : evn a = true ↔ #{j | a j = true} ≠ 1 ∧ #{j | a j = true} ≠ 3 := by
  simp [evn]

/-- If none of the five vertices has odd degree, no or exactly two outer edges are used. -/
lemma inner_parity : ∀ a a' o : Fin 3 → Bool, evn a = true → evn a' = true →
    (∀ j, evn ![a j, a' j, o j] = true) → #{j | o j = true} = 0 ∨ #{j | o j = true} = 2 := by
  decide +kernel

/-- The blown-up skeleton. -/
abbrev blow (K : Skel) : Skel where
  Q := K.Q × Fin 5
  fQ := inferInstance
  q0 := (K.q0, 0)
  mate := K.bmate
  mate_mate := bmate_bmate
  mate_ne := bmate_ne
  three := bthree

end Skel

/-- The skeleton made of `2 * k` copies of the Petersen graph minus a vertex. -/
abbrev pet (k : ℕ) [Fact (3 ≤ k)] : Skel where
  Q := C k
  fQ := inferInstance
  q0 := (0, 0)
  mate := mate
  mate_mate := mate_mate
  mate_ne := mate_ne
  three := three_cross

end PmP04bFix


namespace PmP04bFix
open Finset
open scoped Classical

/-! ### Hubs -/

/-- A hub: a finite graph with vertices `T` and edges `A` (the edge `a` joins `e1 a` and `e2 a`), and
three attachment vertices `att 0, att 1, att 2`, not necessarily different. The last two fields say
that attaching three edges there and contracting the rest of the graph gives a 3-edge-connected
graph. -/
structure Hub where
  T : Type
  A : Type
  fT : Fintype T
  fA : Fintype A
  e1 : A → T
  e2 : A → T
  att : Fin 3 → T
  ne : ∀ a, e1 a ≠ e2 a
  inj : ∀ a b, s(e1 a, e2 a) = s(e1 b, e2 b) → a = b
  two : ∀ f : T → Bool, (∃ x y, f x ≠ f y) → ∃ a b, a ≠ b ∧ f (e1 a) ≠ f (e2 a) ∧ f (e1 b) ≠ f (e2 b)
  three : ∀ f : T → Bool, (∃ x y, f x ≠ f y) → (∀ i j, f (att i) = f (att j)) →
    ∃ a b c, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ f (e1 a) ≠ f (e2 a) ∧ f (e1 b) ≠ f (e2 b) ∧ f (e1 c) ≠ f (e2 c)

attribute [instance] Hub.fT Hub.fA

/-! ### The graph -/

section graph
variable {K : Skel} (B : K.Q → Bool → Hub)

/-- Vertices: three ports for each skeleton vertex `c`, and the vertices of two hubs for each `c`. -/
abbrev V := (K.Q × Fin 3) ⊕ (Σ x : K.Q × Bool, (B x.1 x.2).T)

abbrev port (p : K.Q × Fin 3) : V B := Sum.inl p
abbrev hub (c : K.Q) (b : Bool) (z : (B c b).T) : V B := Sum.inr ⟨(c, b), z⟩

/-- Names for the edges: port to hub, skeleton edges, and the edges inside the hubs. -/
abbrev Ed := ((K.Q × Fin 3) × Bool) ⊕ (K.Q × Fin 3) ⊕ (Σ x : K.Q × Bool, (B x.1 x.2).A)

/-- The two ends of an edge. Port `i` of `c` is joined to the attachment vertex `i` of both hubs of
`c`, and the skeleton edges join `port p` and `port (K.mate p)`. -/
def ends : Ed B → Sym2 (V B)
  | .inl (p, b) => s(port B p, hub B p.1 b ((B p.1 b).att p.2))
  | .inr (.inl p) => s(port B p, port B (K.mate p))
  | .inr (.inr ⟨x, a⟩) => s(hub B x.1 x.2 ((B x.1 x.2).e1 a), hub B x.1 x.2 ((B x.1 x.2).e2 a))

/-- The graph with these edges. -/
def Gr : SimpleGraph (V B) := SimpleGraph.fromEdgeSet (Set.range (ends B))


lemma edgeSet_Gr : (Gr B).edgeSet = Set.range (ends B) := by
  rw [Gr, SimpleGraph.edgeSet_fromEdgeSet, sdiff_eq_left, Set.disjoint_left]
  rintro _ ⟨x, rfl⟩ h
  rcases x with ⟨p, b⟩ | p | ⟨x, a⟩
  · simp [ends] at h
  · have h : p = K.mate p := by simpa [ends] using h
    exact K.mate_ne p (congrArg Prod.fst h).symm
  · exact (B x.1 x.2).ne a (by simpa [ends] using h)

variable {B}

lemma ends_mem (x : Ed B) : ends B x ∈ (Gr B).edgeSet := by
  rw [edgeSet_Gr]
  exact ⟨x, rfl⟩

noncomputable instance : Fintype (Gr B).edgeSet := Fintype.ofFinite _

def eph (p : K.Q × Fin 3) (b : Bool) : (Gr B).edgeSet := ⟨_, ends_mem (.inl (p, b))⟩
def eext (p : K.Q × Fin 3) : (Gr B).edgeSet := ⟨_, ends_mem (.inr (.inl p))⟩
def ein (c : K.Q) (b : Bool) (a : (B c b).A) : (Gr B).edgeSet := ⟨_, ends_mem (.inr (.inr ⟨(c, b), a⟩))⟩

lemma edge_cases (e : (Gr B).edgeSet) :
    (∃ p b, e = eph p b) ∨ (∃ p, e = eext p) ∨ ∃ c b a, e = ein c b a := by
  obtain ⟨e, he⟩ := e
  have he' := he
  rw [edgeSet_Gr] at he'
  obtain ⟨x, rfl⟩ := he'
  rcases x with ⟨p, b⟩ | p | ⟨⟨c, b⟩, a⟩
  · exact Or.inl ⟨p, b, rfl⟩
  · exact Or.inr (Or.inl ⟨p, rfl⟩)
  · exact Or.inr (Or.inr ⟨c, b, a, rfl⟩)

lemma eext_mate (p : K.Q × Fin 3) : (eext (K.mate p) : (Gr B).edgeSet) = eext p := by
  apply Subtype.ext
  simp only [eext, ends, K.mate_mate]
  exact Sym2.eq_swap

lemma port_eph {p q : K.Q × Fin 3} {b : Bool} (h : port B p ∈ (eph q b : (Gr B).edgeSet).1) : p = q := by
  simpa [eph, ends] using h

lemma port_ein {p : K.Q × Fin 3} {c : K.Q} {b : Bool} {a : (B c b).A} :
    port B p ∉ (ein c b a : (Gr B).edgeSet).1 := by
  simp [ein, ends]

lemma port_eext {p q : K.Q × Fin 3} (h : port B p ∈ (eext q : (Gr B).edgeSet).1) :
    p = q ∨ p = K.mate q := by
  simpa [eext, ends] using h

lemma hub_eph {c : K.Q} {b : Bool} {z : (B c b).T} {q : K.Q × Fin 3} {b' : Bool}
    (h : hub B c b z ∈ (eph q b' : (Gr B).edgeSet).1) : c = q.1 ∧ b = b' := by
  simp only [eph, ends, Sym2.mem_iff, reduceCtorEq, Sum.inr.injEq, false_or, Sigma.mk.injEq,
    Prod.mk.injEq] at h
  exact h.1

lemma hub_eext {c : K.Q} {b : Bool} {z : (B c b).T} {q : K.Q × Fin 3} :
    hub B c b z ∉ (eext q : (Gr B).edgeSet).1 := by
  simp [eext, ends]

lemma hub_ein {c : K.Q} {b : Bool} {z : (B c b).T} {c' : K.Q} {b' : Bool} {a : (B c' b').A}
    (h : hub B c b z ∈ (ein c' b' a : (Gr B).edgeSet).1) : c = c' ∧ b = b' := by
  simp only [ein, ends, Sym2.mem_iff, Sum.inr.injEq, Sigma.mk.injEq, Prod.mk.injEq] at h
  exact h.elim (fun h => h.1) (fun h => h.1)

lemma port_edge (e : (Gr B).edgeSet) (p : K.Q × Fin 3) (h : port B p ∈ e.1) :
    (∃ b, e = eph p b) ∨ e = eext p := by
  rcases edge_cases e with ⟨q, b, rfl⟩ | ⟨q, rfl⟩ | ⟨c, b, a, rfl⟩
  · obtain rfl := port_eph h
    exact Or.inl ⟨b, rfl⟩
  · rcases port_eext h with rfl | rfl
    · exact Or.inr rfl
    · exact Or.inr (eext_mate q).symm
  · exact absurd h port_ein

/-- The edges at hub `b` of `c`. -/
noncomputable def sd (c : K.Q) (b : Bool) : Finset (Gr B).edgeSet := {e | ∃ z, hub B c b z ∈ e.1}

lemma mem_sd {c : K.Q} {b : Bool} {e : (Gr B).edgeSet} : e ∈ sd c b ↔ ∃ z, hub B c b z ∈ e.1 := by
  rw [sd, mem_filter_univ]

lemma eph_mem_sd {p : K.Q × Fin 3} {b : Bool} {c : K.Q} {b' : Bool}
    (h : (eph p b : (Gr B).edgeSet) ∈ sd c b') : c = p.1 ∧ b' = b := by
  obtain ⟨z, hz⟩ := mem_sd.1 h
  exact hub_eph hz

lemma eext_not_sd (p : K.Q × Fin 3) (c : K.Q) (b : Bool) : (eext p : (Gr B).edgeSet) ∉ sd c b := by
  intro h
  obtain ⟨z, hz⟩ := mem_sd.1 h
  exact hub_eext hz

/-- The two hubs met by an edge are the same. -/
lemma hub_unique {e : (Gr B).edgeSet} {c c' : K.Q} {b b' : Bool} {z : (B c b).T} {z' : (B c' b').T}
    (h : hub B c b z ∈ e.1) (h' : hub B c' b' z' ∈ e.1) : c = c' ∧ b = b' := by
  rcases edge_cases e with ⟨q, b0, rfl⟩ | ⟨q, rfl⟩ | ⟨c0, b0, a, rfl⟩
  · exact ⟨(hub_eph h).1.trans (hub_eph h').1.symm, (hub_eph h).2.trans (hub_eph h').2.symm⟩
  · exact absurd h hub_eext
  · exact ⟨(hub_ein h).1.trans (hub_ein h').1.symm, (hub_ein h).2.trans (hub_ein h').2.symm⟩

/-- The edge bookkeeping of the graph. -/
noncomputable def frame (B : K.Q → Bool → Hub) : Frame (K.Q) (Gr B).edgeSet where
  mate := K.mate
  mate_mate := K.mate_mate
  mate_ne := K.mate_ne
  ph := eph
  ext := eext
  side := sd
  Touch e e' := ∃ v, v ∈ e.1 ∧ v ∈ e'.1
  ph_mem p b := mem_sd.2 ⟨_, Sym2.mem_mk_right _ _⟩
  ext_mate := eext_mate
  ext_inj p q h := port_eext (h ▸ Sym2.mem_mk_left _ _ : port B p ∈ (eext q : (Gr B).edgeSet).1)
  side_disj c b c' b' e h1 h2 := by
    obtain ⟨z1, h1⟩ := mem_sd.1 h1
    obtain ⟨z2, h2⟩ := mem_sd.1 h2
    exact hub_unique h1 h2
  ext_side := eext_not_sd
  cover e := by
    rcases edge_cases e with ⟨p, b, rfl⟩ | ⟨p, rfl⟩ | ⟨c, b, a, rfl⟩
    · exact Or.inl ⟨p.1, b, mem_sd.2 ⟨_, Sym2.mem_mk_right _ _⟩⟩
    · exact Or.inr ⟨p, rfl⟩
    · exact Or.inl ⟨c, b, mem_sd.2 ⟨_, Sym2.mem_mk_right _ _⟩⟩
  touch_side e e' c b := by
    rintro ⟨v, hv, hv'⟩ he
    rcases v with p | ⟨⟨c1, b1⟩, z⟩
    · rcases port_edge e p hv with ⟨b1, rfl⟩ | rfl
      · obtain ⟨rfl, rfl⟩ := eph_mem_sd he
        rcases port_edge e' p hv' with ⟨b2, rfl⟩ | rfl
        · by_cases hb : b2 = b
          · exact Or.inl (hb ▸ he)
          · refine Or.inr ⟨p.2, rfl, Or.inl ?_⟩
            have : b2 = !b := by cases b <;> cases b2 <;> simp_all
            rw [this]
        · exact Or.inr ⟨p.2, rfl, Or.inr rfl⟩
      · exact absurd he (eext_not_sd _ _ _)
    · obtain ⟨z2, h2⟩ := mem_sd.1 he
      obtain ⟨rfl, rfl⟩ := hub_unique h2 hv
      exact Or.inl (mem_sd.2 ⟨z, hv'⟩)
  touch_ext p e' := by
    rintro ⟨v, hv, hv'⟩
    simp only [eext, ends, Sym2.mem_iff] at hv
    rcases hv with rfl | rfl
    · rcases port_edge e' p hv' with h | h
      · exact Or.inr (Or.inl h)
      · exact Or.inl h
    · rcases port_edge e' _ hv' with h | h
      · exact Or.inr (Or.inr h)
      · exact Or.inl (h.trans (eext_mate p))

lemma card_sd (c : K.Q) (b : Bool) :
    #(sd c b : Finset (Gr B).edgeSet) = Fintype.card (B c b).A + 3 := by
  let f : Fin 3 ⊕ (B c b).A → (Gr B).edgeSet := fun y => y.elim (fun i => eph (c, i) b) (ein c b)
  have hf : Function.Injective f := by
    rintro (i | a) (i' | a') h
    · have := port_eph (show port B (c, i) ∈ (eph (c, i') b : (Gr B).edgeSet).1 from
        (show eph (c, i) b = eph (c, i') b from h) ▸ Sym2.mem_mk_left _ _)
      simp only [Prod.mk.injEq, true_and] at this
      rw [this]
    · exact absurd ((show eph (c, i) b = ein c b a' from h) ▸ Sym2.mem_mk_left _ _ :
        port B (c, i) ∈ (ein c b a' : (Gr B).edgeSet).1) port_ein
    · exact absurd ((show eph (c, i') b = ein c b a from h.symm) ▸ Sym2.mem_mk_left _ _ :
        port B (c, i') ∈ (ein c b a : (Gr B).edgeSet).1) port_ein
    · have h := congrArg Subtype.val h
      simp only [f, Sum.elim_inr, ein, ends, Sym2.eq_iff, Sum.inr.injEq, Sigma.mk.injEq, heq_eq_eq,
        true_and] at h
      rw [(B c b).inj a a' (Sym2.eq_iff.2 h)]
  have : (sd c b : Finset (Gr B).edgeSet) = univ.image f := by
    ext e
    rw [mem_sd, mem_image]
    constructor
    · rintro ⟨z, hz⟩
      rcases edge_cases e with ⟨⟨c0, i⟩, b0, rfl⟩ | ⟨p, rfl⟩ | ⟨c0, b0, a, rfl⟩
      · obtain ⟨rfl, rfl⟩ := hub_eph hz
        exact ⟨.inl i, mem_univ _, rfl⟩
      · exact absurd hz hub_eext
      · obtain ⟨rfl, rfl⟩ := hub_ein hz
        exact ⟨.inr a, mem_univ _, rfl⟩
    · rintro ⟨i | a, _, rfl⟩
      · exact ⟨_, Sym2.mem_mk_right _ _⟩
      · exact ⟨_, Sym2.mem_mk_right _ _⟩
  rw [this, card_image_of_injective _ hf, card_univ, Fintype.card_sum, Fintype.card_fin, add_comm]

end graph
end PmP04bFix

namespace PmP04bFix
open Finset
open scoped Classical

/-! ### Connectivity -/

/-- If every partition of the vertices into two nonempty sides is crossed by three different edges,
then the graph is 3-edge-connected. -/
lemma edgeConn_of_cut {W : Type*} (G : SimpleGraph W)
    (h : ∀ f : W → Bool, (∃ x y, f x ≠ f y) → ∃ a b c a' b' c', G.Adj a a' ∧ G.Adj b b' ∧ G.Adj c c' ∧
      f a ≠ f a' ∧ f b ≠ f b' ∧ f c ≠ f c' ∧ s(a, a') ≠ s(b, b') ∧ s(a, a') ≠ s(c, c') ∧
      s(b, b') ≠ s(c, c')) : G.IsEdgeConnected 3 := by
  intro u v S hS
  by_contra hn
  obtain ⟨a, b, c, a', b', c', ha, hb, hc, fa, fb, fc, h1, h2, h3⟩ :=
    h (fun x => decide ((G.deleteEdges S).Reachable u x)) ⟨u, v, by simp [hn]⟩
  have key : ∀ x y, G.Adj x y → decide ((G.deleteEdges S).Reachable u x) ≠
      decide ((G.deleteEdges S).Reachable u y) → s(x, y) ∈ S := by
    intro x y hxy hne
    by_contra hS
    have had : (G.deleteEdges S).Adj x y := (SimpleGraph.deleteEdges_adj).2 ⟨hxy, hS⟩
    apply hne
    rw [decide_eq_decide]
    exact ⟨fun h => h.trans had.reachable, fun h => h.trans had.symm.reachable⟩
  have hsub : ({s(a, a'), s(b, b'), s(c, c')} : Set (Sym2 W)) ⊆ S := by
    rintro e (rfl | rfl | rfl)
    · exact key _ _ ha fa
    · exact key _ _ hb fb
    · exact key _ _ hc fc
  have h3' : ({s(a, a'), s(b, b'), s(c, c')} : Set (Sym2 W)).encard = 3 :=
    Set.encard_eq_three.2 ⟨_, _, _, h1, h2, h3, rfl⟩
  exact absurd (h3' ▸ Set.encard_le_encard hsub) (not_le.2 hS)

section conn
variable {K : Skel} {B : K.Q → Bool → Hub}

lemma adj_iff {x y : V B} : (Gr B).Adj x y ↔ s(x, y) ∈ Set.range (ends B) := by
  rw [← SimpleGraph.mem_edgeSet, edgeSet_Gr]

lemma adj_ph (p : K.Q × Fin 3) (b : Bool) : (Gr B).Adj (port B p) (hub B p.1 b ((B p.1 b).att p.2)) :=
  adj_iff.2 ⟨.inl (p, b), rfl⟩

lemma adj_ext (p : K.Q × Fin 3) : (Gr B).Adj (port B p) (port B (K.mate p)) :=
  adj_iff.2 ⟨.inr (.inl p), rfl⟩

lemma adj_hub (c : K.Q) (b : Bool) (a : (B c b).A) :
    (Gr B).Adj (hub B c b ((B c b).e1 a)) (hub B c b ((B c b).e2 a)) :=
  adj_iff.2 ⟨.inr (.inr ⟨(c, b), a⟩), rfl⟩

lemma hub_ne {c : K.Q} {b : Bool} {a a' : (B c b).A} (h : a ≠ a') :
    s(hub B c b ((B c b).e1 a), hub B c b ((B c b).e2 a)) ≠
      s(hub B c b ((B c b).e1 a'), hub B c b ((B c b).e2 a')) := by
  intro hh
  simp only [Sym2.eq_iff, Sum.inr.injEq, Sigma.mk.injEq, heq_eq_eq, true_and] at hh
  exact h ((B c b).inj a a' (Sym2.eq_iff.2 hh))

/-- **The graph is 3-edge-connected.** -/
theorem edgeConnected : (Gr B).IsEdgeConnected 3 := by
  apply edgeConn_of_cut
  intro f hf
  by_contra hno
  have three : ∀ a b c a' b' c', (Gr B).Adj a a' → (Gr B).Adj b b' → (Gr B).Adj c c' →
      f a ≠ f a' → f b ≠ f b' → f c ≠ f c' → s(a, a') ≠ s(b, b') → s(a, a') ≠ s(c, c') →
      s(b, b') ≠ s(c, c') → False := fun a b c a' b' c' h1 h2 h3 h4 h5 h6 h7 h8 h9 =>
    hno ⟨a, b, c, a', b', c', h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
  have hm : ∀ p : K.Q × Fin 3, K.mate p ≠ p := fun p h => K.mate_ne p (congrArg Prod.fst h)
  -- every hub lies on one side
  have mono : ∀ c b, ∀ x y : (B c b).T, f (hub B c b x) = f (hub B c b y) := by
    intro c b
    by_contra! hsplit
    obtain ⟨a1, a2, ha, h1, h2⟩ := (B c b).two (fun z => f (hub B c b z)) hsplit
    -- all other edges are not crossed
    have rest : ∀ x y, (Gr B).Adj x y → (∀ a, s(x, y) ≠ s(hub B c b ((B c b).e1 a),
        hub B c b ((B c b).e2 a))) → f x = f y := by
      intro x y hxy hne
      by_contra hf'
      exact three _ _ _ _ _ _ (adj_hub c b a1) (adj_hub c b a2) hxy h1 h2 hf' (hub_ne ha)
        (hne a1).symm (hne a2).symm
    have mono' : ∀ c' b', (c', b') ≠ (c, b) → ∀ x y : (B c' b').T,
        f (hub B c' b' x) = f (hub B c' b' y) := by
      intro c' b' hne
      by_contra! hs
      obtain ⟨a, _, _, h, _⟩ := (B c' b').two (fun z => f (hub B c' b' z)) hs
      refine h (rest _ _ (adj_hub c' b' a) fun a' hh => hne ?_)
      have : hub B c' b' ((B c' b').e1 a) ∈ s(hub B c b ((B c b).e1 a'), hub B c b ((B c b).e2 a')) :=
        hh ▸ Sym2.mem_mk_left _ _
      simp only [Sym2.mem_iff, Sum.inr.injEq, Sigma.mk.injEq] at this
      exact this.elim (fun h => h.1) (fun h => h.1)
    have hph : ∀ p b', f (port B p) = f (hub B p.1 b' ((B p.1 b').att p.2)) := fun p b' =>
      rest _ _ (adj_ph p b') fun a => by simp
    have hext : ∀ p, f (port B p) = f (port B (K.mate p)) := fun p =>
      rest _ _ (adj_ext p) fun a => by simp
    set b0 : K.Q → Bool := fun c' => if c' = c then !b else false with hb0
    have hb0' : ∀ c', (c', b0 c') ≠ (c, b) := by
      intro c' h
      simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, h⟩ := h
      simp [hb0] at h
    set g : K.Q → Bool := fun c' => f (port B (c', 0)) with hg
    have hgp : ∀ p, f (port B p) = g p.1 := by
      intro p
      change _ = f (port B (p.1, 0))
      rw [hph p (b0 p.1), hph (p.1, 0) (b0 p.1)]
      exact mono' _ _ (hb0' p.1) _ _
    have hgc : ∀ x y, g x = g y := by
      by_contra! h
      obtain ⟨p, _, _, hp, _⟩ := K.three g h
      exact hp (by rw [← hgp, ← hgp]; exact hext p)
    obtain ⟨a, b', c', h12, h13, h23, k1, k2, k3⟩ := (B c b).three (fun z => f (hub B c b z)) hsplit
      (fun i j => by rw [← hph (c, i) b, ← hph (c, j) b, hgp, hgp])
    exact three _ _ _ _ _ _ (adj_hub c b a) (adj_hub c b b') (adj_hub c b c') k1 k2 k3 (hub_ne h12)
      (hub_ne h13) (hub_ne h23)
  -- both hubs of `c` lie on the same side
  have hC : ∀ c (x : (B c true).T) (y : (B c false).T), f (hub B c true x) = f (hub B c false y) := by
    intro c x y
    by_contra hf'
    have h : ∀ i, ∃ b, f (port B (c, i)) ≠ f (hub B c b ((B c b).att i)) := by
      intro i
      by_cases h : f (port B (c, i)) = f (hub B c true ((B c true).att i))
      · exact ⟨false, fun h' => hf' ((mono _ _ _ _).trans ((h.symm.trans h').trans (mono _ _ _ _)))⟩
      · exact ⟨true, h⟩
    choose b hb using h
    have hd : ∀ i j, i ≠ j → s(port B (c, i), hub B c (b i) ((B c (b i)).att i)) ≠
        s(port B (c, j), hub B c (b j) ((B c (b j)).att j)) := by
      intro i j hij h
      simp [hij] at h
    exact three _ _ _ _ _ _ (adj_ph (c, 0) (b 0)) (adj_ph (c, 1) (b 1)) (adj_ph (c, 2) (b 2))
      (hb 0) (hb 1) (hb 2) (hd 0 1 (by decide)) (hd 0 2 (by decide)) (hd 1 2 (by decide))
  set g : K.Q → Bool := fun c => f (hub B c false ((B c false).att 0)) with hg
  have hD : ∀ c b z, f (hub B c b z) = g c := by
    intro c b z
    cases b
    · exact mono _ _ _ _
    · exact hC c _ _
  -- a crossed skeleton edge gives a crossed edge of the graph
  have hE : ∀ p, K.Cr g p → ∃ q r x, (q = p ∨ q = K.mate p) ∧ x = port B q ∧ (Gr B).Adj x r ∧
      f x ≠ f r ∧ ∀ t, r = port B t → t = p ∨ t = K.mate p := by
    intro p hp
    by_cases h1 : f (port B p) = g p.1
    · by_cases h2 : f (port B (K.mate p)) = g (K.mate p).1
      · refine ⟨p, port B (K.mate p), _, Or.inl rfl, rfl, adj_ext p, ?_, ?_⟩
        · rw [h1, h2]
          exact hp
        · intro t ht
          exact Or.inr (Sum.inl.inj ht).symm
      · refine ⟨K.mate p, _, _, Or.inr rfl, rfl, adj_ph (K.mate p) false, ?_, ?_⟩
        · rw [hD]
          exact h2
        · intro t ht
          simp at ht
    · refine ⟨p, _, _, Or.inl rfl, rfl, adj_ph p false, ?_, ?_⟩
      · rw [hD]
        exact h1
      · intro t ht
        simp at ht
  have hF : ∀ c c', g c = g c' := by
    by_contra! h
    obtain ⟨p1, p2, p3, h1, h2, h3, h12, h13, h23⟩ := K.three g h
    obtain ⟨q1, r1, x1, hq1, rfl, ha1, hf1, ht1⟩ := hE p1 h1
    obtain ⟨q2, r2, x2, hq2, rfl, ha2, hf2, ht2⟩ := hE p2 h2
    obtain ⟨q3, r3, x3, hq3, rfl, ha3, hf3, ht3⟩ := hE p3 h3
    have hd : ∀ p p' q : K.Q × Fin 3, K.Df p p' → (q = p ∨ q = K.mate p) → (q = p' ∨ q = K.mate p') →
        False := by
      rintro p p' q ⟨h, h'⟩ (rfl | rfl) (h2 | h2)
      · exact h h2
      · exact h' h2
      · exact h' (by rw [← h2, K.mate_mate])
      · exact h (by rw [← K.mate_mate p, h2, K.mate_mate])
    have hs : ∀ p p' q q' r r', K.Df p p' → (q = p ∨ q = K.mate p) → (q' = p' ∨ q' = K.mate p') →
        (∀ t, r' = port B t → t = p' ∨ t = K.mate p') → s(port B q, r) ≠ s(port B q', r') := by
      intro p p' q q' r r' hpp hq hq' ht' h
      rcases Sym2.eq_iff.1 h with ⟨h, _⟩ | ⟨h, _⟩
      · exact hd p p' q hpp hq (Sum.inl.inj h ▸ hq')
      · exact hd p p' q hpp hq (ht' q h.symm)
    exact three _ _ _ _ _ _ ha1 ha2 ha3 hf1 hf2 hf3 (hs _ _ _ _ _ _ h12 hq1 hq2 ht2)
      (hs _ _ _ _ _ _ h13 hq1 hq3 ht3) (hs _ _ _ _ _ _ h23 hq2 hq3 ht3)
  have hG : ∀ p, f (port B p) = g p.1 := by
    intro p
    by_contra h
    have h0 : ∀ b, f (port B p) ≠ f (hub B p.1 b ((B p.1 b).att p.2)) := fun b => by
      rw [hD]
      exact h
    by_cases h2 : f (port B p) = f (port B (K.mate p))
    · refine three _ _ _ _ _ _ (adj_ph p false) (adj_ph p true) (adj_ph (K.mate p) false) (h0 _) (h0 _) ?_
        (by simp) (by simp [(hm p).symm]) (by simp [(hm p).symm])
      rw [hD, ← h2, hF (K.mate p).1 p.1]
      exact h
    · exact three _ _ _ _ _ _ (adj_ph p false) (adj_ph p true) (adj_ext p) (h0 _) (h0 _) h2
        (by simp) (by simp) (by simp)
  obtain ⟨x, y, hxy⟩ := hf
  have hall : ∀ x, f x = g K.q0 := by
    rintro (p | ⟨⟨c, b⟩, z⟩)
    · rw [show f (Sum.inl p) = _ from hG p]
      exact hF _ _
    · rw [show f (Sum.inr ⟨(c, b), z⟩) = _ from hD c b z]
      exact hF _ _
  exact hxy ((hall x).trans (hall y).symm)

end conn
end PmP04bFix

namespace PmP04bFix
open Finset

/-! ### A family of hubs -/

/-- The vertex before `(i, b)` on rail `b` of a ladder; both rails start at `none`. -/
def prv {r : ℕ} (x : Fin r × Bool) : Option (Fin r × Bool) :=
  if x.1.1 = 0 then none else some (⟨x.1.1 - 1, by have := x.1.2; omega⟩, x.2)

lemma rail_up {r : ℕ} (f : Option (Fin r × Bool) → Bool) (b : Bool) : ∀ (n : ℕ) (hn : n < r),
    f (some (⟨n, hn⟩, b)) ≠ f none →
      ∃ j : Fin r, j.1 ≤ n ∧ f (prv (j, b)) ≠ f (some (j, b)) := by
  intro n
  induction n with
  | zero => exact fun hn h => ⟨⟨0, hn⟩, le_rfl, h.symm⟩
  | succ n ih =>
    intro hn h
    by_cases h1 : f (some (⟨n, by omega⟩, b)) = f none
    · refine ⟨⟨n + 1, hn⟩, le_rfl, ?_⟩
      have : prv ((⟨n + 1, hn⟩ : Fin r), b) = some (⟨n, by omega⟩, b) := by simp [prv]
      rw [this, h1]
      exact h.symm
    · obtain ⟨j, h2, h3⟩ := ih (by omega) h1
      exact ⟨j, by omega, h3⟩

lemma rail_down {r : ℕ} (f : Option (Fin r × Bool) → Bool) (b : Bool) (i : Fin r) : ∀ (n : ℕ)
    (hn : n < r), i.1 ≤ n → f (some (⟨n, hn⟩, b)) ≠ f (some (i, b)) →
      ∃ j : Fin r, i.1 < j.1 ∧ f (prv (j, b)) ≠ f (some (j, b)) := by
  intro n
  induction n with
  | zero =>
    intro hn h h1
    exact absurd (by rw [show (⟨0, hn⟩ : Fin r) = i from Fin.ext (Nat.le_zero.1 h).symm]) h1
  | succ n ih =>
    intro hn h h1
    have h0 : i.1 ≤ n := by
      by_contra h0
      exact h1 (by rw [show (⟨n + 1, hn⟩ : Fin r) = i from Fin.ext (by simp; omega)])
    by_cases h2 : f (some (⟨n, by omega⟩, b)) = f (some (i, b))
    · refine ⟨⟨n + 1, hn⟩, by simp; omega, ?_⟩
      have : prv ((⟨n + 1, hn⟩ : Fin r), b) = some (⟨n, by omega⟩, b) := by simp [prv]
      rw [this, h2]
      exact h1.symm
    · exact ih (by omega) h0 h2

/-- A hub with `3 * r` edges, `r ≥ 1`, in which every vertex has degree three when the three
attached edges are counted: a ladder with `r` rungs and one more vertex joined to the first rung.
The attachments are that vertex and the two ends of the last rung. -/
def ladHub (r : ℕ) (hr : 1 ≤ r) : Hub :=
  have hex : ∀ f : Option (Fin r × Bool) → Bool, (∃ x y, f x ≠ f y) →
      ∃ i b, f (some (i, b)) ≠ f none := by
    intro f hf
    by_contra! hn
    obtain ⟨x, y, hxy⟩ := hf
    have hall : ∀ x, f x = f none := fun x => x.casesOn rfl fun x => hn x.1 x.2
    exact hxy ((hall x).trans (hall y).symm)
  -- a second crossed edge, not on rail `b`
  have hoth : ∀ f : Option (Fin r × Bool) → Bool, ∀ i b, f (some (i, b)) ≠ f none →
      f (some (i, false)) ≠ f (some (i, true)) ∨
        ∃ j : Fin r, f (prv (j, !b)) ≠ f (some (j, !b)) := by
    intro f i b h
    by_cases h1 : f (some (i, false)) = f (some (i, true))
    · obtain ⟨j, _, h2⟩ := rail_up f (!b) i.1 i.2 (by
        cases b
        · exact h1 ▸ h
        · exact h1.symm ▸ h)
      exact Or.inr ⟨j, h2⟩
    · exact Or.inl h1
  { T := Option (Fin r × Bool)
    A := Fin r ⊕ (Fin r × Bool)
    fT := inferInstance
    fA := inferInstance
    e1 := Sum.elim (fun i => some (i, false)) prv
    e2 := Sum.elim (fun i => some (i, true)) some
    att := ![none, some (⟨r - 1, by omega⟩, false), some (⟨r - 1, by omega⟩, true)]
    ne := by
      rintro (i | ⟨i, b⟩)
      · simp
      · simp only [Sum.elim_inr, prv]
        split_ifs with h
        · simp
        · simp only [ne_eq, Option.some.injEq, Prod.mk.injEq, and_true, Fin.ext_iff]
          omega
    inj := by
      rintro (i | ⟨i, b⟩) (j | ⟨j, b'⟩) h
      · simpa using h
      · exfalso
        simp only [Sum.elim_inl, Sum.elim_inr, prv] at h
        split_ifs at h with h0
        · simp at h
        · simp only [Sym2.eq_iff, Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact absurd (h1.2.trans h2.2.symm) (by simp)
          · exact absurd (h1.2.trans h2.2.symm) (by simp)
      · exfalso
        simp only [Sum.elim_inl, Sum.elim_inr, prv] at h
        split_ifs at h with h0
        · simp at h
        · simp only [Sym2.eq_iff, Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact absurd (h1.2.symm.trans h2.2) (by simp)
          · exact absurd (h1.2.symm.trans h2.2) (by simp)
      · simp only [Sum.elim_inr, prv] at h
        split_ifs at h with h1 h2 h2
        · simpa using h
        · simp at h
        · simp at h
        · simp only [Sym2.eq_iff, Option.some.injEq, Prod.mk.injEq, Fin.ext_iff] at h
          rcases h with ⟨_, h⟩ | ⟨h3, h4⟩
          · rw [Sum.inr.injEq, Prod.mk.injEq, Fin.ext_iff]
            exact h
          · omega
    two := by
      intro f hf
      obtain ⟨i, b, h⟩ := hex f hf
      obtain ⟨j, _, h1⟩ := rail_up f b i.1 i.2 h
      rcases hoth f i b h with h2 | ⟨j', h2⟩
      · exact ⟨.inr (j, b), .inl i, by simp, h1, h2⟩
      · exact ⟨.inr (j, b), .inr (j', !b), by simp, h1, h2⟩
    three := by
      intro f hf hat
      obtain ⟨i, b, h⟩ := hex f hf
      obtain ⟨j, hj, h1⟩ := rail_up f b i.1 i.2 h
      have hlast : f (some (⟨r - 1, by omega⟩, b)) = f none := by
        cases b
        · exact hat 1 0
        · exact hat 2 0
      obtain ⟨j2, hj2, h3⟩ := rail_down f b i (r - 1) (by omega) (by have := i.2; omega) (by
        rw [hlast]
        exact h.symm)
      have hne : j ≠ j2 := fun h => by rw [h] at hj; omega
      rcases hoth f i b h with h2 | ⟨j', h2⟩
      · exact ⟨.inr (j, b), .inr (j2, b), .inl i, by simpa using hne, by simp, by simp, h1, h3, h2⟩
      · exact ⟨.inr (j, b), .inr (j2, b), .inr (j', !b), by simpa using hne, by simp, by simp, h1, h3,
          h2⟩ }

lemma card_ladHub (r : ℕ) (hr : 1 ≤ r) : Fintype.card (ladHub r hr).A = 3 * r ∧
    Fintype.card (ladHub r hr).T = 2 * r + 1 := by
  constructor
  · change Fintype.card (Fin r ⊕ (Fin r × Bool)) = _
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
    omega
  · change Fintype.card (Option (Fin r × Bool)) = _
    simp only [Fintype.card_option, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
    omega

end PmP04bFix

namespace PmP04bFix
open Finset
open scoped Classical

/-! ### Partitions into connected subgraphs -/

/-- An *`s`-partition* of `G`: the edges of `G` are divided among connected subgraphs
`P 0, …, P (k - 1)`; all of them have exactly `s` edges, except that the last one may have any number
of edges between `1` and `s`. This is the notion of Jünger, Reinelt and Pulleyblank. -/
def HasSPartition {W : Type*} (G : SimpleGraph W) (s : ℕ) : Prop :=
  ∃ (k : ℕ) (P : Fin k → G.Subgraph), (∀ i, (P i).Connected) ∧
    (∀ i j, i ≠ j → Disjoint (P i).edgeSet (P j).edgeSet) ∧ (⋃ i, (P i).edgeSet) = G.edgeSet ∧
    (∀ i : Fin k, i.1 + 1 < k → (P i).edgeSet.ncard = s) ∧
    ∀ i : Fin k, i.1 + 1 = k → 1 ≤ (P i).edgeSet.ncard ∧ (P i).edgeSet.ncard ≤ s

/-- The edges of a connected subgraph cannot be divided into two parts without a common vertex. -/
lemma connected_touch {W : Type*} {G : SimpleGraph W} {P : G.Subgraph} (hP : P.Connected)
    (A : Sym2 W → Prop) {e1 e2 : Sym2 W} (h1 : e1 ∈ P.edgeSet) (h2 : e2 ∈ P.edgeSet) (hA : A e1)
    (hA' : ¬ A e2) : ∃ e ∈ P.edgeSet, ∃ e' ∈ P.edgeSet, A e ∧ ¬ A e' ∧ ∃ v, v ∈ e ∧ v ∈ e' := by
  by_contra! hno
  have step : ∀ x y : P.verts, P.coe.Walk x y → (∃ e ∈ P.edgeSet, A e ∧ x.1 ∈ e) →
      ∃ e ∈ P.edgeSet, A e ∧ y.1 ∈ e := by
    intro x y w
    induction w with
    | nil => exact id
    | @cons x y z hxy _ ih =>
      rintro ⟨e, he, hAe, hx⟩
      have hxy' : P.Adj x.1 y.1 := hxy
      apply ih
      refine ⟨s(x.1, y.1), hxy', ?_, Sym2.mem_mk_right _ _⟩
      by_contra hn
      exact hno e he _ hxy' hAe hn x.1 hx (Sym2.mem_mk_left _ _)
  induction e1 with | _ x x' =>
  induction e2 with | _ y y' =>
  have hx : P.Adj x x' := h1
  have hy : P.Adj y y' := h2
  obtain ⟨w⟩ := hP.preconnected ⟨x, P.edge_vert hx⟩ ⟨y, P.edge_vert hy⟩
  obtain ⟨e, he, hAe, hye⟩ := step _ _ w ⟨_, h1, hA, Sym2.mem_mk_left _ _⟩
  exact hno e he _ h2 hAe hA' y hye (Sym2.mem_mk_left _ _)

/-- An `s`-partition of a graph with `m * s` edges is a colouring of the edges by `m` colours in which
every colour class has `s` edges and is connected. -/
lemma HasSPartition.coloring {W : Type*} {G : SimpleGraph W} [Fintype G.edgeSet] {s m : ℕ}
    (hs : 1 ≤ s) (h : HasSPartition G s) (hm : Fintype.card G.edgeSet = m * s) :
    ∃ col : G.edgeSet → Fin m, (∀ a, #{e | col e = a} = s) ∧
      ∀ (a : Fin m) (A : G.edgeSet → Prop), (∃ e, col e = a ∧ A e) → (∃ e, col e = a ∧ ¬ A e) →
        ∃ e e', col e = a ∧ col e' = a ∧ A e ∧ ¬ A e' ∧ ∃ v, v ∈ e.1 ∧ v ∈ e'.1 := by
  obtain ⟨k, P, hc, hd, hU, hfull, hlast⟩ := h
  have hex : ∀ e : G.edgeSet, ∃ i, e.1 ∈ (P i).edgeSet := fun e => by
    have : e.1 ∈ ⋃ i, (P i).edgeSet := by
      rw [hU]
      exact e.2
    exact Set.mem_iUnion.1 this
  choose col hcol using hex
  have hiff : ∀ e i, col e = i ↔ e.1 ∈ (P i).edgeSet := by
    intro e i
    constructor
    · rintro rfl
      exact hcol e
    · intro h
      by_contra hne
      exact Set.disjoint_left.1 (hd _ _ hne) (hcol e) h
  have hcard : ∀ i, #{e | col e = i} = (P i).edgeSet.ncard := by
    intro i
    rw [← Set.ncard_coe_finset, ← Set.ncard_image_of_injective _ Subtype.val_injective]
    congr 1
    ext e
    simp only [coe_filter, mem_univ, true_and, Set.mem_image, Set.mem_ofPred_eq, hiff]
    constructor
    · rintro ⟨e, he, rfl⟩
      exact he
    · intro he
      exact ⟨⟨e, (P i).edgeSet_subset he⟩, he, rfl⟩
  have hsum : ∑ i, #{e | col e = i} = m * s := by
    rw [← hm, ← card_univ]
    exact (card_eq_sum_card_fiberwise fun _ _ => mem_univ _).symm
  have hall : ∀ i, #{e | col e = i} = s := by
    rcases k with _ | k
    · exact fun i => i.elim0
    · rw [Fin.sum_univ_castSucc] at hsum
      have h1 : ∀ i : Fin k, #{e | col e = i.castSucc} = s := fun i => by
        rw [hcard]
        exact hfull _ (by simp)
      have h2 := hlast (Fin.last k) (by simp)
      rw [← hcard] at h2
      simp only [h1, sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at hsum
      have h3 : s ∣ #{e | col e = Fin.last k} :=
        (Nat.dvd_add_right (Dvd.intro_left k rfl)).1 (hsum ▸ Dvd.intro_left m rfl)
      intro i
      refine Fin.lastCases ?_ h1 i
      exact le_antisymm h2.2 (Nat.le_of_dvd (by omega) h3)
  have hkm : k = m := by
    simp only [hall, sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at hsum
    exact Nat.eq_of_mul_eq_mul_right hs hsum
  subst hkm
  refine ⟨col, hall, ?_⟩
  rintro a A ⟨e1, h1, hA⟩ ⟨e2, h2, hA'⟩
  obtain ⟨e, he, e', he', h3, h4, h5⟩ := connected_touch (hc a)
    (fun e => ∃ h : e ∈ G.edgeSet, A ⟨e, h⟩) ((hiff _ _).1 h1) ((hiff _ _).1 h2) ⟨e1.2, hA⟩
    (fun ⟨_, h⟩ => hA' h)
  obtain ⟨h, h3⟩ := h3
  have hG : e' ∈ G.edgeSet := (P a).edgeSet_subset he'
  exact ⟨⟨e, h⟩, ⟨e', hG⟩, (hiff _ _).2 he, (hiff _ _).2 he', h3, fun h => h4 ⟨hG, h⟩, h5⟩

/-! ### The final count -/

section count

lemma deg_two {P : Fin 3 → Prop} (h : #{i | P i} = 2) : ∃ o, ∀ q, P q ↔ q ≠ o := by
  have h1 : #{i | ¬ P i} = 1 := by
    have := card_filter_add_card_filter_not (s := (univ : Finset (Fin 3))) P
    rw [card_univ, Fintype.card_fin, h] at this
    exact Nat.add_left_cancel (this.trans (by rfl : 3 = 2 + 1))
  obtain ⟨o, ho⟩ := card_eq_one.1 h1
  refine ⟨o, fun q => ?_⟩
  have := Finset.ext_iff.1 ho q
  rw [mem_filter_univ, mem_singleton] at this
  tauto


lemma degree_sum {W : Type*} [Fintype W] (G : SimpleGraph W) [∀ v, Fintype (G.neighborSet v)]
    [Fintype G.edgeSet] : ∑ v, G.degree v = 2 * Fintype.card G.edgeSet := by
  rw [← SimpleGraph.edgeFinset_card]
  convert G.sum_degrees_eq_twice_card_edges

variable {K : Skel} {B : K.Q → Bool → Hub}

/-- If every hub has `(2 / 3) * (its number of edges) + 1` vertices, the graph is cubic. -/
theorem cubic (h : ∀ c b, 2 * Fintype.card (B c b).A + 3 = 3 * Fintype.card (B c b).T) (v : V B) :
    ((Gr B).neighborSet v).ncard = 3 := by
  have hnt : Nontrivial (V B) := ⟨port B (K.q0, 0), port B (K.q0, 1), by simp⟩
  have h1 : ∀ v, 3 ≤ (Gr B).degree v := fun v => by
    have := (edgeConnected (B := B)).le_degree (u := v)
    exact_mod_cast this
  have h2 : ∑ v, (Gr B).degree v = 2 * Fintype.card (Gr B).edgeSet :=
    degree_sum _
  have h0 := (frame B).card_edges
  have h3 : ∑ c, (#((frame B).side c false) + #((frame B).side c true)) =
      ∑ c, (Fintype.card (B c false).A + Fintype.card (B c true).A + 6) := by
    refine sum_congr rfl fun c _ => ?_
    have e1 : #((frame B).side c false) = _ := card_sd c false
    have e2 : #((frame B).side c true) = _ := card_sd c true
    rw [e1, e2]
    ring
  have h4 : Fintype.card (V B) = Fintype.card K.Q * 3 +
      ∑ c, (Fintype.card (B c true).T + Fintype.card (B c false).T) := by
    rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_sigma,
      Fintype.sum_prod_type]
    simp only [Fintype.sum_bool]
  have h5 : 2 * ∑ c, (Fintype.card (B c false).A + Fintype.card (B c true).A + 6) =
      3 * ∑ c, (Fintype.card (B c true).T + Fintype.card (B c false).T) +
        6 * Fintype.card K.Q := by
    rw [mul_sum, mul_sum, mul_comm 6, ← smul_eq_mul (Fintype.card K.Q), ← card_univ,
      ← sum_const, ← sum_add_distrib]
    refine sum_congr rfl fun c _ => ?_
    have := h c false
    have := h c true
    omega
  have h7 : ∑ v, (Gr B).degree v = ∑ _v : V B, 3 := by
    rw [sum_const, card_univ, smul_eq_mul]
    omega
  have h8 := (sum_eq_sum_iff_of_le (s := univ) fun v _ => h1 v).1 h7.symm v (mem_univ v)
  rw [Set.ncard_eq_toFinset_card', Set.toFinset_card, (Gr B).card_neighborSet_eq_degree]
  exact h8.symm

/-! ### The hubs and their sizes -/

/-- A hub with `h` edges, for every positive multiple `h` of three; this one keeps the graph cubic. -/
def lad (h : ℕ) : Hub := ladHub (max (h / 3) 1) (le_max_right _ _)

lemma card_lad {h : ℕ} (h1 : 1 ≤ h) (h3 : 3 ∣ h) : Fintype.card (lad h).A = h := by
  rw [lad, (card_ladHub _ _).1]
  omega

lemma lad_cubic (h : ℕ) : 2 * Fintype.card (lad h).A + 3 = 3 * Fintype.card (lad h).T := by
  rw [lad, (card_ladHub _ _).1, (card_ladHub _ _).2]
  ring

instance hk46 : Fact (3 ≤ 46) := ⟨by omega⟩

/-- The skeleton: `92` copies of the Petersen graph minus a vertex, in which every vertex is replaced by
the complete bipartite graph with parts of sizes `2` and `3`. -/
abbrev SK : Skel := (pet 46).blow

/-- The correction at one vertex in each of the first `45` copies. -/
def xs (s : ℕ) (c : C 46 × Fin 5) : ℕ :=
  if c.1.2 = 0 then if c.2 = 0 then if c.1.1.val < 45 then s - 46 else 0 else 0 else 0

/-- The hubs: `s - 4` edges each, minus the correction. -/
def HB (s : ℕ) (c : SK.Q) (b : Bool) : Hub := lad (if b = false then s - 4 else s - 4 - xs s c)

lemma xs_le (s : ℕ) (c : C 46 × Fin 5) : xs s c ≤ s - 46 := by
  unfold xs
  split_ifs <;> omega

lemma xs_dvd {s : ℕ} (h3 : s % 3 = 1) (c : C 46 × Fin 5) : 3 ∣ xs s c := by
  unfold xs
  split_ifs <;> omega

lemma card_HB {s : ℕ} (hs : 46 ≤ s) (h3 : s % 3 = 1) (c : SK.Q) (b : Bool) :
    Fintype.card (HB s c b).A = if b = false then s - 4 else s - 4 - xs s c := by
  have h1 := xs_le s c
  have h2 := xs_dvd h3 c
  unfold HB
  apply card_lad <;> split_ifs <;> omega

lemma sum_xs (s : ℕ) : ∑ c, xs s c = 45 * (s - 46) := by
  have h1 : ∀ i : ZMod (2 * 46), ∑ v : Fin 9, ∑ w : Fin 5, xs s ((i, v), w) =
      if i.val < 45 then s - 46 else 0 := by
    intro i
    simp [xs]
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  simp only [h1]
  have h2 : ∑ i : ZMod (2 * 46), (if i.val < 45 then s - 46 else 0) =
      ∑ i ∈ range (2 * 46), (if i < 45 then s - 46 else 0) :=
    Fin.sum_univ_eq_sum_range (fun i => if i < 45 then s - 46 else 0) (2 * 46)
  rw [h2, ← sum_filter, sum_const, smul_eq_mul]
  congr 1

lemma card_SK : Fintype.card SK.Q = 4140 := by
  change Fintype.card (C 46 × Fin 5) = 4140
  rw [Fintype.card_prod, Fintype.card_prod, ZMod.card, Fintype.card_fin, Fintype.card_fin]

section main
variable {s : ℕ}

lemma side_card (hs : 46 ≤ s) (h3 : s % 3 = 1) (c : SK.Q) (b : Bool) :
    #((frame (HB s)).side c b) + 1 + (if b = false then 0 else xs s c) = s := by
  have h : #((frame (HB s)).side c b) = _ := card_sd c b
  rw [h, card_HB hs h3]
  have := xs_le s c
  split_ifs <;> omega

lemma side_sum (hs : 46 ≤ s) (h3 : s % 3 = 1) (c : SK.Q) :
    #((frame (HB s)).side c false) + #((frame (HB s)).side c true) + 2 + xs s c = 2 * s := by
  have h1 := side_card hs h3 c false
  have h2 := side_card hs h3 c true
  simp only [ite_true, Bool.true_eq_false, ite_false] at h1 h2
  omega

/-- The number of edges is a multiple of `s`. -/
theorem card_Gr (hs : 46 ≤ s) (h3 : s % 3 = 1) : Fintype.card (Gr (HB s)).edgeSet = 8235 * s := by
  have h0 := (frame (HB s)).card_edges
  have h1 : ∑ c : SK.Q, (#((frame (HB s)).side c false) + #((frame (HB s)).side c true) + 2 + xs s c) =
      ∑ _c : SK.Q, 2 * s := sum_congr rfl fun c _ => side_sum hs h3 c
  have h2 : ∑ c : SK.Q, xs s c = 45 * (s - 46) := sum_xs s
  rw [sum_add_distrib, sum_add_distrib, h2, sum_const, sum_const, card_univ, card_SK, smul_eq_mul,
    smul_eq_mul] at h1
  rw [card_SK] at h0
  omega

lemma card_bool {P : Fin 3 → Prop} [DecidablePred P] (a : Fin 3 → Bool) (h : ∀ j, a j = true ↔ P j) :
    #(@Finset.filter _ (fun j => a j = true) (fun _ => instDecidableEqBool _ _) univ) =
      #{j | P j} := by
  congr 1
  ext j
  simp [h]

variable {A : Type} {col : (Gr (HB s)).edgeSet → A}

lemma act_mate (p : SK.Q × Fin 3) :
    (frame (HB s)).Act col p ↔ (frame (HB s)).Act col (SK.mate p) := by
  constructor
  · exact fun h => h.mate
  · intro h
    have h := h.mate
    change (frame (HB s)).Act col (SK.mate (SK.mate p)) at h
    rwa [SK.mate_mate] at h

lemma mate_iv (c : C 46) (b : Bool) (j : Fin 3) :
    SK.mate ((c, Skel.iv b), j) = ((c, Skel.pv j), if b then 1 else 0) :=
  Skel.bmate_iv (K := pet 46) c b j

lemma mate_out (c : C 46) (j : Fin 3) : SK.mate ((c, Skel.pv j), 2) =
    (((mate (c, j)).1, Skel.pv (mate (c, j)).2), 2) :=
  Skel.bmate2 (K := pet 46) c j

/-- In a copy without vertices of odd degree, every blown-up vertex has no or exactly two active outer
edges. -/
lemma outer_card (c : C 46) (h : ∀ w, (frame (HB s)).deg col (c, w) ≠ 1 ∧
    (frame (HB s)).deg col (c, w) ≠ 3) :
    #{j | (frame (HB s)).Act col ((c, Skel.pv j), 2)} = 0 ∨
      #{j | (frame (HB s)).Act col ((c, Skel.pv j), 2)} = 2 := by
  have h3 := h (Skel.iv false)
  have h4 := h (Skel.iv true)
  have key := Skel.inner_parity (fun j => decide ((frame (HB s)).Act col ((c, Skel.iv false), j)))
    (fun j => decide ((frame (HB s)).Act col ((c, Skel.iv true), j)))
    (fun j => decide ((frame (HB s)).Act col ((c, Skel.pv j), 2)))
  have e : ∀ j q : Fin 3, ((![decide ((frame (HB s)).Act col ((c, Skel.iv false), j)),
      decide ((frame (HB s)).Act col ((c, Skel.iv true), j)),
      decide ((frame (HB s)).Act col ((c, Skel.pv j), 2))] : Fin 3 → Bool) q = true) ↔
      (frame (HB s)).Act col ((c, Skel.pv j), q) := by
    intro j q
    rcases Skel.fin3 q with rfl | rfl | rfl
    · have := act_mate (col := col) ((c, Skel.iv false), j)
      rw [mate_iv] at this
      simpa using this
    · have := act_mate (col := col) ((c, Skel.iv true), j)
      rw [mate_iv] at this
      simpa using this
    · simp
  rw [Skel.evn_iff, Skel.evn_iff, card_bool _ fun j => decide_eq_true_iff, card_bool _ fun j => decide_eq_true_iff,
    card_bool _ fun j => decide_eq_true_iff] at key
  refine key h3 h4 fun j => ?_
  rw [Skel.evn_iff, card_bool _ (e j)]
  exact h (Skel.pv j)

/-- **No closed set of blown-up vertices.** -/
lemma no_closed (hs : 46 ≤ s) (h3 : s % 3 = 1) (hl : (frame (HB s)).Linked col)
    (hcol : ∀ a, #{e | col e = a} = s) (i : ZMod (2 * 46)) (S : Finset (Fin 9)) (hne : S.Nonempty)
    (hcl : ∀ v ∈ S, ∀ q, (frame (HB s)).Act col (((i, v), Skel.pv q), 2) →
      ∃ v' ∈ S, ∃ q', mate ((i, v), q) = ((i, v'), q')) : False := by
  set F := frame (HB s) with hF
  set n := #S with hn
  have hn1 : 1 ≤ n := card_pos.2 hne
  have hn9 : n ≤ 9 := (card_le_univ S).trans (by simp)
  let S' : Finset SK.Q := (S.map ⟨fun v => ((i, v) : C 46), Prod.mk_right_injective i⟩) ×ˢ
    (univ : Finset (Fin 5))
  have hS' : ∀ c : SK.Q, c ∈ S' ↔ ∃ v ∈ S, ∃ w, c = ((i, v), w) := by
    rintro ⟨⟨i', v⟩, w⟩
    simp only [S', mem_product, mem_map, Function.Embedding.coeFn_mk, mem_univ, and_true]
    constructor
    · rintro ⟨v', hv, h⟩
      exact ⟨v', hv, w, by rw [h]⟩
    · rintro ⟨v', hv, w', h⟩
      exact ⟨v', hv, (Prod.mk.inj h).1.symm⟩
  obtain ⟨T, hT1, hT2, hT3⟩ := Frame.closed_dvd' hl (by omega) hcol S' (by
    intro c hc q hact
    obtain ⟨v, hv, w, rfl⟩ := (hS' c).1 hc
    change (SK.mate (((i, v), w), q)).1 ∈ S'
    rcases Skel.port_cases (K := pet 46) (((i, v), w), q) with
      ⟨c, j, h⟩ | ⟨c, j, h⟩ | ⟨c, j, h⟩ | ⟨c, j, h⟩ | ⟨c, j, h⟩
    · rw [h] at hact ⊢
      obtain rfl : (i, v) = c := congrArg (fun x : (C 46 × Fin 5) × Fin 3 => x.1.1) h
      exact (hS' _).2 ⟨v, hv, _, congrArg Prod.fst (Skel.bmate3 (K := pet 46) (i, v) j)⟩
    · rw [h] at hact ⊢
      obtain rfl : (i, v) = c := congrArg (fun x : (C 46 × Fin 5) × Fin 3 => x.1.1) h
      exact (hS' _).2 ⟨v, hv, _, congrArg Prod.fst (Skel.bmate4 (K := pet 46) (i, v) j)⟩
    · rw [h] at hact ⊢
      obtain rfl : (i, v) = c := congrArg (fun x : (C 46 × Fin 5) × Fin 3 => x.1.1) h
      exact (hS' _).2 ⟨v, hv, _, congrArg Prod.fst (Skel.bmate0 (K := pet 46) (i, v) j)⟩
    · rw [h] at hact ⊢
      obtain rfl : (i, v) = c := congrArg (fun x : (C 46 × Fin 5) × Fin 3 => x.1.1) h
      exact (hS' _).2 ⟨v, hv, _, congrArg Prod.fst (Skel.bmate1 (K := pet 46) (i, v) j)⟩
    · rw [h] at hact ⊢
      obtain rfl : (i, v) = c := congrArg (fun x : (C 46 × Fin 5) × Fin 3 => x.1.1) h
      obtain ⟨v', hv', q', h'⟩ := hcl v hv j hact
      refine (hS' _).2 ⟨v', hv', Skel.pv q', ?_⟩
      rw [mate_out, h'])
  -- at least six skeleton edges for each vertex of `S`
  have hlow : 6 * n ≤ #T := by
    have : #(S ×ˢ (univ : Finset (Bool × Fin 3))) ≤ #T := by
      apply card_le_card_of_injOn fun x => F.ext (((i, x.1), Skel.iv x.2.1), x.2.2)
      · intro x hx
        have hx : x.1 ∈ S := (mem_product.1 hx).1
        apply hT2
        · exact (hS' _).2 ⟨_, hx, _, rfl⟩
        · refine (hS' _).2 ⟨x.1, hx, Skel.pv x.2.2, ?_⟩
          exact congrArg Prod.fst (mate_iv (i, x.1) x.2.1 x.2.2)
      · intro x _ y _ h
        by_contra hxy
        have := Skel.df_inner (K := pet 46) (c := (i, x.1)) (c' := (i, y.1)) (a := x.2) (b := y.2)
          (fun h => hxy (Prod.ext (Prod.mk.inj (Prod.mk.inj h).1).2 (Prod.mk.inj h).2))
        rcases F.ext_inj _ _ h with h | h
        · exact this.1 h
        · exact this.2 h
    simpa [card_product, mul_comm] using this
  -- at most nine
  have hup : #T ≤ 9 * n := by
    let f : Fin 9 × (Fin 3 × Fin 3) → (Gr (HB s)).edgeSet := fun x =>
      if x.2.1 = 0 then F.ext (((i, x.1), Skel.iv false), x.2.2)
      else if x.2.1 = 1 then F.ext (((i, x.1), Skel.iv true), x.2.2)
      else F.ext (((i, x.1), Skel.pv x.2.2), 2)
    have : ∀ e ∈ T, ∃ x ∈ S ×ˢ (univ : Finset (Fin 3 × Fin 3)), f x = e := by
      intro e he
      obtain ⟨⟨c, q⟩, hp, rfl⟩ := hT1 e he
      obtain ⟨v, hv, w, rfl⟩ := (hS' c).1 hp
      have hm : ∀ t j, (v, (t, j)) ∈ S ×ˢ (univ : Finset (Fin 3 × Fin 3)) := by simp [hv]
      rcases Skel.port_cases (K := pet 46) (((i, v), w), q) with
        ⟨c, j, h⟩ | ⟨c, j, h⟩ | ⟨c, j, h⟩ | ⟨c, j, h⟩ | ⟨c, j, h⟩
      · obtain rfl : (i, v) = c := congrArg (fun x : (C 46 × Fin 5) × Fin 3 => x.1.1) h
        rw [h]
        exact ⟨_, hm 0 j, rfl⟩
      · obtain rfl : (i, v) = c := congrArg (fun x : (C 46 × Fin 5) × Fin 3 => x.1.1) h
        rw [h]
        exact ⟨_, hm 1 j, rfl⟩
      · obtain rfl : (i, v) = c := congrArg (fun x : (C 46 × Fin 5) × Fin 3 => x.1.1) h
        rw [h, ← F.ext_mate]
        refine ⟨_, hm 0 j, ?_⟩
        exact congrArg F.ext (Skel.bmate0 (K := pet 46) (i, v) j).symm
      · obtain rfl : (i, v) = c := congrArg (fun x : (C 46 × Fin 5) × Fin 3 => x.1.1) h
        rw [h, ← F.ext_mate]
        refine ⟨_, hm 1 j, ?_⟩
        exact congrArg F.ext (Skel.bmate1 (K := pet 46) (i, v) j).symm
      · obtain rfl : (i, v) = c := congrArg (fun x : (C 46 × Fin 5) × Fin 3 => x.1.1) h
        rw [h]
        exact ⟨_, hm 2 j, rfl⟩
    refine (card_le_card_of_surjOn f fun e he => this e he).trans ?_
    simp [card_product, mul_comm, hn]
  -- the total
  have hcS : #S' = n * 5 := by
    simp only [S', card_product, card_map, card_univ, Fintype.card_fin]
    rfl
  have hx : ∑ c ∈ S', xs s c ≤ s - 46 := by
    have h1 : ∑ c ∈ S', xs s c = ∑ v ∈ S, ∑ w : Fin 5, xs s ((i, v), w) := by
      simp only [S']
      rw [sum_product, sum_map]
      rfl
    have h2 : ∀ v : Fin 9, ∑ w : Fin 5, xs s ((i, v), w) =
        if v = 0 then if i.val < 45 then s - 46 else 0 else 0 := by
      intro v
      simp [xs]
    rw [h1]
    simp only [h2]
    rw [sum_ite_eq']
    split_ifs <;> omega
  have hsum : ∑ c ∈ S', (#(F.side c false) + #(F.side c true)) + 2 * (n * 5) + ∑ c ∈ S', xs s c =
      n * 5 * (2 * s) := by
    rw [← hcS, mul_comm 2, ← smul_eq_mul, ← sum_const, ← smul_eq_mul, ← sum_const,
      ← sum_add_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun c _ => side_sum hs h3 c
  obtain ⟨m, hm⟩ := hT3
  have e : s * (n * 10) = n * 5 * (2 * s) := by ring
  have h1 : s * m < s * (n * 10) := by omega
  have h2 : s * (n * 10) < s * (m + 1) := by
    rw [mul_add]
    omega
  have := Nat.lt_of_mul_lt_mul_left h1
  have := Nat.lt_of_mul_lt_mul_left h2
  omega

/-- **No `s`-partition.** -/
theorem no_partition (hs : 46 ≤ s) (h3 : s % 3 = 1) : ¬ HasSPartition (Gr (HB s)) s := by
  intro hpart
  obtain ⟨col, hcol, hl⟩ := hpart.coloring (m := 8235) (by omega) (card_Gr hs h3)
  have hcol : ∀ a, #(@Finset.filter _ (fun e => col e = a) (fun _ => Classical.propDecidable _)
      univ) = s := fun a => by convert hcol a
  set F := frame (HB s) with hF
  have hl : F.Linked col := hl
  have hdef := Frame.odd_defects hl (s := s) (by omega) hcol
    (fun c b => by
      have := side_card hs h3 c b
      rw [← hF] at this
      omega)
  rw [Fintype.card_fin, card_SK] at hdef
  -- one of the copies has no vertex of odd degree
  obtain ⟨i, hi⟩ : ∃ i : ZMod (2 * 46), ∀ v w, F.deg col ((i, v), w) ≠ 1 ∧
      F.deg col ((i, v), w) ≠ 3 := by
    by_contra! hno
    choose v w hv using hno
    have hv' : ∀ i, F.deg col ((i, v i), w i) = 1 ∨ F.deg col ((i, v i), w i) = 3 := fun i => by
      by_cases h : F.deg col ((i, v i), w i) = 1
      · exact Or.inl h
      · exact Or.inr (hv i h)
    have : #(univ : Finset (ZMod (2 * 46))) ≤ #{c | F.deg col c = 1 ∨ F.deg col c = 3} :=
      card_le_card_of_injOn (fun i => (((i, v i), w i) : SK.Q)) (fun i _ => by simpa using hv' i)
        fun i _ j _ h => congrArg (fun x : C 46 × Fin 5 => x.1.1) h
    rw [card_univ, ZMod.card] at this
    omega
  have htwo : ∀ v, #{q | F.Act col (((i, v), Skel.pv q), 2)} = 2 := by
    intro v
    refine (outer_card (i, v) (hi v)).resolve_left fun h0 => ?_
    refine no_closed hs h3 hl hcol i {v} ⟨v, by simp⟩ fun v' hv' q hq => ?_
    rw [mem_singleton] at hv'
    subst hv'
    exact absurd ((mem_filter_univ (p := fun q => F.Act col (((i, v'), Skel.pv q), 2)) q).2 hq)
      (by rw [card_eq_zero.1 h0]; simp)
  choose o ho using fun v => deg_two (htwo v)
  obtain ⟨S, hS, hcl⟩ := closed_cycle o fun v q hd => by
    have h1 := ho v q
    have h2 := ho (inn v q).1 (inn v q).2
    have h4 : F.Act col (((i, v), Skel.pv q), 2) ↔
        F.Act col (((i, (inn v q).1), Skel.pv (inn v q).2), 2) := by
      rw [act_mate (((i, v), Skel.pv q), 2), mate_out, mate_inn i hd]
    rw [h1, h2] at h4
    constructor
    · intro h
      by_contra hne
      exact h4.2 (Ne.symm hne) h.symm
    · intro h
      by_contra hne
      exact h4.1 (Ne.symm hne) h.symm
  refine no_closed hs h3 hl hcol i S (card_pos.1 ?_) fun v hv q hq => ?_
  · rcases cycles_card S hS with h | h <;> omega
  · obtain ⟨hd, hm⟩ := hcl v hv q ((ho v q).1 hq)
    exact ⟨_, hm, _, mate_inn i hd⟩

end main

/-- For every `s ≥ 46` with `s % 3 = 1` there is a finite simple 3-edge-connected
graph in which every vertex has exactly three neighbours, which has `8235 * s` edges and no
`s`-partition. -/
theorem exists_cubic_counterexample_one (s : ℕ) (hs : 46 ≤ s) (h3 : s % 3 = 1) :
    ∃ (W : Type) (_ : Fintype W) (G : SimpleGraph W), G.IsEdgeConnected 3 ∧
      (∀ v, (G.neighborSet v).ncard = 3) ∧ G.edgeSet.ncard = 8235 * s ∧ ¬ HasSPartition G s := by
  refine ⟨V (HB s), inferInstance, Gr (HB s), edgeConnected, cubic fun c b => lad_cubic _, ?_,
    no_partition hs h3⟩
  rw [Set.ncard_eq_toFinset_card', Set.toFinset_card]
  convert card_Gr hs h3

end count
end PmP04bFix


namespace PmP04bFix
open Finset
open scoped Classical

/-! ## The other residues modulo three

This part repeats the construction of `NightN04b.lean`: the skeleton is not blown up, and every hub
pair misses at least four edges. -/

namespace Direct

section count
variable {s d N : ℕ} [hk : Fact (3 ≤ N + 1)] {ex : ℕ → ℕ} {B : (pet (N + 1)).Q → Bool → Hub}

/-- The conditions on the hub sizes. The skeleton vertex `c = (i, v)` has two hubs; together with the
six edges to the ports they have `2 * s - d` edges, or `2 * s - d - ex i` edges if `v = 0`. -/
structure Good (s d N : ℕ) [Fact (3 ≤ N + 1)] (ex : ℕ → ℕ) (B : (pet (N + 1)).Q → Bool → Hub) : Prop where
  hN : N + 27 = 18 * d
  hd : 4 ≤ d
  hex : ∀ i, 9 * d + ex i < s
  hsum : ∑ i ∈ range (2 * (N + 1)), ex i + N * (N + 1) = N * s
  hle : ∀ c b, Fintype.card (B c b).A + 4 ≤ s
  size : ∀ c, Fintype.card (B c false).A + Fintype.card (B c true).A + 6 + d +
    (if c.2 = 0 then ex c.1.val else 0) = 2 * s

lemma sum_val (f : ℕ → ℕ) (m : ℕ) [NeZero m] : ∑ i : ZMod m, f i.val = ∑ i ∈ range m, f i := by
  rcases m with _ | m
  · exact absurd rfl (NeZero.ne 0)
  · exact Fin.sum_univ_eq_sum_range f (m + 1)

lemma card_C (k : ℕ) [NeZero (2 * k)] : Fintype.card (C k) = 18 * k := by
  rw [Fintype.card_prod, ZMod.card, Fintype.card_fin]
  ring


/-- The number of edges is a multiple of `s`. -/
theorem card_Gr (h : Good s d N ex B) : Fintype.card (Gr B).edgeSet = (35 * (N + 1) + 1) * s := by
  have h0 := (frame B).card_edges
  have h1 : ∑ c, (#((frame B).side c false) + #((frame B).side c true)) +
      ∑ c : C (N + 1), (d + if c.2 = 0 then ex c.1.val else 0) = ∑ _c : C (N + 1), 2 * s := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun c _ => ?_
    have e1 : #((frame B).side c false) = _ := card_sd c false
    have e2 : #((frame B).side c true) = _ := card_sd c true
    rw [e1, e2, ← h.size c]
    ring
  have h2 : ∑ c : C (N + 1), (if c.2 = 0 then ex c.1.val else 0) =
      ∑ i ∈ range (2 * (N + 1)), ex i := by
    rw [Fintype.sum_prod_type, ← sum_val]
    refine sum_congr rfl fun i _ => ?_
    simp
  have h3 := h.hsum
  have h4 := h.hN
  rw [sum_add_distrib (f := fun _ => d), h2, sum_const, sum_const, card_univ, card_C, smul_eq_mul, smul_eq_mul] at h1
  rw [card_C] at h0
  obtain ⟨T, hT⟩ : ∃ T, T = ∑ c, (#((frame B).side c false) + #((frame B).side c true)) := ⟨_, rfl⟩
  rw [← hT] at h0 h1
  obtain ⟨n, hn⟩ : ∃ n, n = Fintype.card (Gr B).edgeSet := ⟨_, rfl⟩
  rw [← hn] at h0 ⊢
  refine Nat.eq_of_mul_eq_mul_left (show 0 < 2 by omega) ?_
  zify at *
  linear_combination h0 + 2 * h1 - 2 * h3 + 2 * (N + 1) * h4

theorem no_partition (h : Good s d N ex B) : ¬ HasSPartition (Gr B) s := by
  intro hpart
  have hd4 := h.hd
  have h36 := h.hex 0
  obtain ⟨col, hcol, hl⟩ := hpart.coloring (m := 35 * (N + 1) + 1) (by omega) (card_Gr h)
  have hcol : ∀ a, #(@Finset.filter _ (fun e => col e = a) (fun _ => Classical.propDecidable _)
      univ) = s := fun a => by convert hcol a
  set F := frame B with hF
  have hl : F.Linked col := hl
  have hside : ∀ c b, #(F.side c b) = Fintype.card (B c b).A + 3 := fun c b => card_sd c b
  have hdef := Frame.defects hl (s := s) (by omega) hcol
    (fun c b => by rw [hside]; have := h.hle c b; omega)
    (fun c => by rw [hside, hside]; have := h.size c; omega)
  rw [Fintype.card_fin, card_C] at hdef
  -- one of the copies has degree two everywhere
  obtain ⟨i, hi⟩ : ∃ i : ZMod (2 * (N + 1)), ∀ v, F.deg col (i, v) = 2 := by
    by_contra! hno
    choose v hv using hno
    have : #(univ : Finset (ZMod (2 * (N + 1)))) ≤ #{c | F.deg col c ≠ 2} :=
      card_le_card_of_injOn (fun i => (i, v i)) (fun i _ => by simpa using hv i)
        fun i _ j _ h => congrArg Prod.fst h
    rw [card_univ, ZMod.card] at this
    omega
  choose o ho using fun v => deg_two (hi v)
  -- so a five-cycle, or the whole copy, is closed
  obtain ⟨S, hS, hcl⟩ := closed_cycle o fun v q hd => by
    have h1 := ho v q
    have h2 := ho (inn v q).1 (inn v q).2
    have h3 : F.mate ((i, v), q) = ((i, (inn v q).1), (inn v q).2) := mate_inn i hd
    have h4 : F.Act col ((i, v), q) ↔ F.Act col ((i, (inn v q).1), (inn v q).2) := by
      rw [← h3]
      refine ⟨fun h => h.mate, fun h => ?_⟩
      have := h.mate
      rwa [F.mate_mate] at this
    rw [h1, h2] at h4
    constructor
    · intro h
      by_contra hne
      exact h4.2 (Ne.symm hne) h.symm
    · intro h
      by_contra hne
      exact h4.1 (Ne.symm hne) h.symm
  obtain ⟨t, ht, hdvd⟩ := Frame.closed_dvd hl hcol (S.map ⟨fun v => (i, v), Prod.mk_right_injective i⟩)
    (by
      intro c hc q hact
      obtain ⟨v, hv, rfl⟩ := mem_map.1 hc
      obtain ⟨hd, hm⟩ := hcl v hv q ((ho v q).1 hact)
      have h3 : F.mate ((i, v), q) = ((i, (inn v q).1), (inn v q).2) := mate_inn i hd
      exact mem_map.2 ⟨_, hm, by simp [h3]⟩)
  rw [card_map] at ht
  rw [sum_map] at hdvd
  simp only [Function.Embedding.coeFn_mk, hside] at hdvd
  have hsum : ∑ v ∈ S, (Fintype.card (B (i, v) false).A + 3 + (Fintype.card (B (i, v) true).A + 3)) +
      (#S * d + if (0 : Fin 9) ∈ S then ex i.val else 0) = #S * (2 * s) := by
    have h2 : (if (0 : Fin 9) ∈ S then ex i.val else 0) = ∑ v ∈ S, if v = 0 then ex i.val else 0 := by
      simp
    have h3 : #S * d = ∑ _v ∈ S, d := by rw [sum_const, smul_eq_mul]
    have h4 : #S * (2 * s) = ∑ _v ∈ S, 2 * s := by rw [sum_const, smul_eq_mul]
    rw [h2, h3, h4, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun v _ => ?_
    rw [← h.size (i, v)]
    ring
  obtain ⟨q, hq⟩ := hdvd
  have hex : (if (0 : Fin 9) ∈ S then ex i.val else 0) ≤ ex i.val := by
    split_ifs <;> omega
  have hlt := h.hex i.val
  rcases cycles_card S hS with h5 | h9
  · rw [h5] at hsum ht
    have h1 : s * 9 < s * q := by omega
    have h2 : s * q < s * 10 := by omega
    have := Nat.lt_of_mul_lt_mul_left h1
    have := Nat.lt_of_mul_lt_mul_left h2
    omega
  · rw [h9] at hsum ht
    have h1 : s * 17 < s * q := by omega
    have h2 : s * q < s * 18 := by omega
    have := Nat.lt_of_mul_lt_mul_left h1
    have := Nat.lt_of_mul_lt_mul_left h2
    omega

end count

/-- The sizes of the two hubs of `c`: one size `h`, reduced for some second hubs with `v = 0`. -/
def sz (N h h' : ℕ) [Fact (3 ≤ N + 1)] (ex : ℕ → ℕ) (c : (pet (N + 1)).Q) (b : Bool) : ℕ :=
  if b = false then h else h' - if c.2 = 0 then ex c.1.val else 0

/-- One statement for the three residues of `s` modulo three. -/
lemma cubic_of (s d N h h' : ℕ) (ex : ℕ → ℕ) (hf : Fact (3 ≤ N + 1)) (hN : N + 27 = 18 * d)
    (hd : 4 ≤ d) (hex : ∀ i, 9 * d + ex i < s)
    (hsum : ∑ i ∈ range (2 * (N + 1)), ex i + N * (N + 1) = N * s) (h1 : 3 ≤ h ∧ 3 ∣ h ∧ h + 4 ≤ s)
    (h2 : ∀ i, ex i + 3 ≤ h' ∧ 3 ∣ h' - ex i) (h3 : 3 ∣ h') (h4 : h' + 4 ≤ s)
    (h5 : h + h' + 6 + d = 2 * s) :
    ∃ (W : Type) (_ : Fintype W) (G : SimpleGraph W), G.IsEdgeConnected 3 ∧
      (∀ v, (G.neighborSet v).ncard = 3) ∧ s ∣ G.edgeSet.ncard ∧ ¬ HasSPartition G s := by
  have hsz : ∀ c b, 1 ≤ sz N h h' ex c b ∧ 3 ∣ sz N h h' ex c b ∧ sz N h h' ex c b + 4 ≤ s := by
    intro c b
    have := h2 c.1.val
    unfold sz
    split_ifs <;> omega
  have hg : Good s d N ex fun c b => lad (sz N h h' ex c b) := by
    refine ⟨hN, hd, hex, hsum, fun c b => ?_, fun c => ?_⟩
    · rw [card_lad (hsz c b).1 (hsz c b).2.1]
      exact (hsz c b).2.2
    · rw [card_lad (hsz c _).1 (hsz c _).2.1, card_lad (hsz c _).1 (hsz c _).2.1]
      have := h2 c.1.val
      simp only [sz, reduceCtorEq, ite_true, ite_false]
      split_ifs <;> omega
  refine ⟨V fun c b => lad (sz N h h' ex c b), inferInstance, Gr _, edgeConnected,
    cubic fun c b => lad_cubic _, ⟨35 * (N + 1) + 1, ?_⟩, no_partition hg⟩
  rw [Set.ncard_eq_toFinset_card', Set.toFinset_card, mul_comm s]
  convert card_Gr hg

lemma sum_pattern (N x y : ℕ) (hN : N % 3 = 0) : ∑ i ∈ range (2 * (N + 1)),
    (if i < N then if i % 3 = 0 then x else y else 0) = N / 3 * (x + 2 * y) := by
  obtain ⟨m, rfl⟩ : ∃ m, N = 3 * m := ⟨N / 3, by omega⟩
  rw [← sum_filter, show ({i ∈ range (2 * (3 * m + 1)) | i < 3 * m} : Finset ℕ) = range (3 * m) by
    ext i
    simp only [mem_filter, mem_range]
    omega]
  rw [Nat.mul_div_cancel_left m (by omega)]
  clear hN
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 3 * (m + 1) = 3 * m + 1 + 1 + 1 by ring, sum_range_succ, sum_range_succ, sum_range_succ,
      ih, ite_eq_left (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
    ring

/-- **Cubic counterexamples.** For every `s ≥ 82`, and also for `s ≥ 64` with `s % 3 = 1` and for
`s ≥ 47` with `s % 3 = 2`, there is a finite simple 3-edge-connected graph in which every vertex has
exactly three neighbours, whose number of edges is a multiple of `s`, and which has no
`s`-partition. -/
theorem exists_cubic (s : ℕ)
    (hs : 82 ≤ s ∨ (s % 3 = 1 ∧ 64 ≤ s) ∨ (s % 3 = 2 ∧ 47 ≤ s)) :
    ∃ (W : Type) (_ : Fintype W) (G : SimpleGraph W), G.IsEdgeConnected 3 ∧
      (∀ v, (G.neighborSet v).ncard = 3) ∧ s ∣ G.edgeSet.ncard ∧ ¬ HasSPartition G s := by
  have h3 : s % 3 = 0 ∨ s % 3 = 1 ∨ s % 3 = 2 := by omega
  rcases h3 with h3 | h3 | h3
  · refine cubic_of s 6 81 (s - 6) (s - 6)
      (fun i => if i < 81 then if i % 3 = 0 then s - 84 else s - 81 else 0) ⟨by omega⟩ (by omega)
      (by omega) (fun i => ?_) ?_ (by omega) (fun i => ?_) (by omega) (by omega) (by omega)
    · split_ifs <;> omega
    · rw [sum_pattern _ _ _ (by omega)]
      omega
    · split_ifs <;> omega
  · refine cubic_of s 5 63 (s - 4) (s - 7)
      (fun i => if i < 63 then if i % 3 = 0 then s - 64 else s - 64 else 0) ⟨by omega⟩ (by omega)
      (by omega) (fun i => ?_) ?_ (by omega) (fun i => ?_) (by omega) (by omega) (by omega)
    · split_ifs <;> omega
    · rw [sum_pattern _ _ _ (by omega)]
      omega
    · split_ifs <;> omega
  · refine cubic_of s 4 45 (s - 5) (s - 5)
      (fun i => if i < 45 then if i % 3 = 0 then s - 44 else s - 47 else 0) ⟨by omega⟩ (by omega)
      (by omega) (fun i => ?_) ?_ (by omega) (fun i => ?_) (by omega) (by omega) (by omega)
    · split_ifs <;> omega
    · rw [sum_pattern _ _ _ (by omega)]
      omega
    · split_ifs <;> omega

end Direct

/-- **Main theorem.** For every `s ≥ 46` that is not a multiple of three, and for every `s ≥ 82`, there
is a finite simple 3-edge-connected graph in which every vertex has exactly three neighbours, whose
number of edges is a multiple of `s`, and which has no `s`-partition. -/
theorem exists_cubic_counterexample (s : ℕ) (hs : 46 ≤ s) (h3 : s % 3 ≠ 0 ∨ 82 ≤ s) :
    ∃ (W : Type) (_ : Fintype W) (G : SimpleGraph W), G.IsEdgeConnected 3 ∧
      (∀ v, (G.neighborSet v).ncard = 3) ∧ s ∣ G.edgeSet.ncard ∧ ¬ HasSPartition G s := by
  by_cases h1 : s % 3 = 1
  · obtain ⟨W, i, G, h, hc, he, hn⟩ := exists_cubic_counterexample_one s hs h1
    exact ⟨W, i, G, h, hc, ⟨8235, by rw [he, mul_comm]⟩, hn⟩
  · exact Direct.exists_cubic s (by omega)

/-- For every `s ≥ 46` that is not a multiple of three, the Jünger–Reinelt–Pulleyblank conjecture fails
even for cubic graphs. -/
theorem cubic_conjecture_false (s : ℕ) (hs : 46 ≤ s) (h3 : s % 3 ≠ 0) :
    ¬ ∀ (W : Type) (_ : Fintype W) (G : SimpleGraph W), G.IsEdgeConnected 3 →
      (∀ v, (G.neighborSet v).ncard = 3) → HasSPartition G s := by
  intro h
  obtain ⟨W, i, G, hG, hc, _, hn⟩ := exists_cubic_counterexample s hs (Or.inl h3)
  exact hn (h W i G hG hc)

/-- A sanity check of the definition: a connected graph with between `1` and `s` edges has an
`s`-partition, with one part. -/
theorem hasSPartition_of_connected {W : Type*} (G : SimpleGraph W) {s : ℕ} (hG : G.Connected)
    (h1 : 1 ≤ G.edgeSet.ncard) (hs : G.edgeSet.ncard ≤ s) : HasSPartition G s := by
  refine ⟨1, fun _ => ⊤, fun _ => ?_, fun i j h => absurd (Subsingleton.elim i j) h, ?_, ?_, ?_⟩
  · exact (SimpleGraph.Subgraph.connected_iff').2 (SimpleGraph.Subgraph.topIso.connected_iff.2 hG)
  · rw [Set.iUnion_const, SimpleGraph.Subgraph.edgeSet_top]
  · intro i hi
    omega
  · intro i _
    simpa using ⟨h1, hs⟩

end PmP04bFix

#print axioms PmP04bFix.exists_cubic_counterexample_one
#print axioms PmP04bFix.exists_cubic_counterexample
#print axioms PmP04bFix.cubic_conjecture_false
#print axioms PmP04bFix.hasSPartition_of_connected
