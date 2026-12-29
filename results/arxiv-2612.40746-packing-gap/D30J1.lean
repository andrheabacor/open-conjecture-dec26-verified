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
# A cubic counterexample for connected 81-edge partitions

Conjecture 1.1 in arXiv:2612.40746. The two-hub idea is due to Claude and Cinna Davis.
This file adapts the project's NightN04b.lean, including its Petersen case analysis,
hub construction and counting lemmas. A new layer of single cubic junctions connects the
27 Petersen fragments. The junctions allow enough additional edges to reach size 81.
-/

namespace D30J1
open Finset
open scoped Classical

/-- Edge bookkeeping for a graph in which every non-junction vertex `c` of the skeleton is replaced by two
hubs and three ports. `side c b` are the edges at hub `b` of `c`, including the three edges
`ph (c, i) b` from that hub to the ports of `c`. `ext p` is the skeleton edge at port `p`; it joins
the ports p and mate p, or a single junction if mate p = p. The box at c contains its
external edges and any other external edges reachable at the same junction. -/
structure Frame (C E : Type*) where
  mate : C × Fin 3 → C × Fin 3
  mate_mate : ∀ p, mate (mate p) = p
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
  touch_ext : ∀ p e', mate p ≠ p → Touch (ext p) e' → e' = ext p ∨ (∃ b, e' = ph p b) ∨ ∃ b, e' = ph (mate p) b
  box : C → Finset E
  small : ∀ c, #(box c) ≤ 5
  has : ∀ c i, ext (c,i) ∈ box c
  near : ∀ c x y, x ∈ box c → Touch x y → y ∈ box c ∨ ∃ d b, y ∈ side d b

namespace Frame
variable {C E K : Type*} (F : Frame C E) (col : E → K)

/-- Every colour class is connected: it is never split into two parts that do not touch. -/
def Linked : Prop := ∀ (a : K) (A : E → Prop), (∃ e, col e = a ∧ A e) → (∃ e, col e = a ∧ ¬ A e) →
  ∃ e e', col e = a ∧ col e' = a ∧ A e ∧ ¬ A e' ∧ F.Touch e e'

/-- Inside colours touch one gadget only, ignoring external edges. -/
def Inside (a : K) (c : C) : Prop :=
  (∃ e b, col e = a ∧ e ∈ F.side c b) ∧ ∀ c' b e, col e = a → e ∈ F.side c' b → c' = c

/-- Crossing colours meet the sides of two different gadgets. -/
def Cross (a : K) : Prop :=
  ∃ c c' b b' e e', c ≠ c' ∧ col e = a ∧ e ∈ F.side c b ∧ col e' = a ∧ e' ∈ F.side c' b'

/-- A crossing colour continues into the local gadget and, on an internal
edge, the gadget at the opposite end. At a junction only local continuation is required. -/
def Act (p : C × Fin 3) : Prop :=
  F.Cross col (col (F.ext p)) ∧ (∃ b, col (F.ph p b) = col (F.ext p)) ∧
    ∃ b, col (F.ph (F.mate p) b) = col (F.ext p)

variable {F col}

lemma Act.mate {p : C × Fin 3} (h : F.Act col p) : F.Act col (F.mate p) := by
  unfold Act at *
  rw [F.mate_mate, F.ext_mate]
  exact ⟨h.1,h.2.2,h.2.1⟩
lemma escape (hl : F.Linked col) (S : C → Prop) {a : K}
    (h1 : ∃ e c b, col e = a ∧ S c ∧ e ∈ F.side c b)
    (h2 : ∃ e c b, col e = a ∧ ¬ S c ∧ e ∈ F.side c b) :
    ∃ p : C × Fin 3, S p.1 ∧ (F.mate p = p ∨ ¬ S (F.mate p).1) ∧ F.Act col p ∧ col (F.ext p) = a := by
  obtain ⟨e1, c1, b1, he1, hc1, hm1⟩ := h1
  obtain ⟨e2, c2, b2, he2, hc2, hm2⟩ := h2
  have cr : F.Cross col a :=
    ⟨c1,c2,b1,b2,e1,e2,fun h => hc2 (h ▸ hc1),he1,hm1,he2,hm2⟩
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
  · have hc : F.Cross col (col (F.ext p)) := he.symm ▸ cr
    by_cases hm : F.mate p = p
    · exact ⟨p,hp,Or.inl hm,⟨hc,⟨b,hb.trans he.symm⟩,by rw [hm]; exact ⟨b,hb.trans he.symm⟩⟩,he⟩
    rcases F.touch_ext p e' hm ht with rfl | ⟨b', rfl⟩ | ⟨b', rfl⟩
    · exact absurd (Or.inr ⟨p, hp, rfl, b, hb⟩) hA'
    · exact absurd (Or.inl ⟨p.1, b', hp, F.ph_mem p b'⟩) hA'
    · refine ⟨p, hp, Or.inr (fun h => hA' (Or.inl ⟨_, b', h, F.ph_mem _ b'⟩)), ⟨hc,⟨b, by rw [hb, he]⟩,
        ⟨b', by rw [he', he]⟩⟩, he⟩

variable [Fintype E]

/-- A colour class with at least six edges contains an edge at a hub. -/
lemma exists_side (hl : F.Linked col) {a : K} (h2 : 6 ≤ #{e | col e = a}) :
    ∃ e c b, col e = a ∧ e ∈ F.side c b := by
  by_contra! hno
  have hx : ∀ e, col e = a → ∃ p, e = F.ext p := fun e he =>
    (F.cover e).resolve_left fun ⟨c, b, h⟩ => hno e c b he h
  obtain ⟨e, he⟩ := card_pos.1 (show 0 < #{e | col e = a} by omega)
  rw [mem_filter_univ] at he
  obtain ⟨p,rfl⟩ := hx e he
  have hsub : ({e | col e = a} : Finset E) ⊆ F.box p.1 := by
    intro e h
    rw [mem_filter_univ] at h
    by_contra hn
    obtain ⟨x,y,_,hy,hx,hy',ht⟩ := hl a (fun e => e ∈ F.box p.1)
      ⟨_,he,F.has p.1 p.2⟩ ⟨e,h,hn⟩
    obtain ⟨d,b,hm⟩ := (F.near _ _ _ hx ht).resolve_left hy'
    exact hno _ _ _ hy hm
  exact absurd ((card_le_card hsub).trans (F.small _)) (by omega)
lemma inside_or_cross (hl : F.Linked col) {a : K} (h2 : 6 ≤ #{e | col e = a}) :
    (∃ c, F.Inside col a c) ∨ F.Cross col a := by
  obtain ⟨e, c, b, he, hm⟩ := exists_side hl h2
  by_cases h : ∀ c' b e, col e = a → e ∈ F.side c' b → c' = c
  · exact Or.inl ⟨c, ⟨e, b, he, hm⟩, h⟩
  · push Not at h
    obtain ⟨c', b', e', he', hm', hne⟩ := h
    exact Or.inr ⟨c', c, b', b, e', e, hne, he', hm', he, hm⟩

omit [Fintype E] in
lemma Cross.exists_act (hl : F.Linked col) {a : K} (h : F.Cross col a) :
    ∃ f : Bool → C × Fin 3, Function.Injective f ∧ ∀ i, F.Act col (f i) ∧ col (F.ext (f i)) = a := by
  obtain ⟨c, c', b, b', e, e', hne, he, hm, he', hm'⟩ := h
  obtain ⟨p, hp, _, h1⟩ := escape hl (fun x => x = c) ⟨e,c,b,he,rfl,hm⟩ ⟨e',c',b',he',hne.symm,hm'⟩
  obtain ⟨q, hq, _, h2⟩ := escape hl (fun x => x = c') ⟨e',c',b',he',rfl,hm'⟩ ⟨e,c,b,he,hne,hm⟩
  have hn : p ≠ q := fun h => hne (hp.symm.trans ((congrArg Prod.fst h).trans hq))
  refine ⟨fun i => if i then p else q, ?_, ?_⟩
  · intro i j
    cases i <;> cases j <;> simp [hn, Ne.symm hn]
  · intro i
    cases i
    · exact h2
    · exact h1

omit [Fintype E] in
lemma Inside.ext_at (hl : F.Linked col) {a : K} {c : C} (h : F.Inside col a c) {e : E}
    (he : col e = a) : (∃ b, e ∈ F.side c b) ∨ e ∈ F.box c := by
  by_contra hno
  obtain ⟨⟨e1, b1, he1, hm1⟩, hall⟩ := h
  obtain ⟨x, y, hx, hy, hA, hA', ht⟩ := hl a
    (fun e => (∃ b, e ∈ F.side c b) ∨ e ∈ F.box c) ⟨e1, he1, Or.inl ⟨b1, hm1⟩⟩ ⟨e, he, hno⟩
  rcases hA with ⟨b, hm⟩ | hbox
  · rcases F.touch_side x y c b ht hm with h | ⟨i, rfl, rfl | rfl⟩
    · exact hA' (Or.inl ⟨b, h⟩)
    · exact hA' (Or.inl ⟨_, F.ph_mem (c, i) _⟩)
    · exact hA' (Or.inr (F.has c i))
  · rcases F.near c x y hbox ht with h | ⟨d,b,h⟩
    · exact hA' (Or.inr h)
    · have := hall _ _ _ hy h
      subst d
      exact hA' (Or.inl ⟨b,h⟩)

/-- A part inside `c` blocks one of the three ports of `c`. -/
lemma Inside.blocks (hl : F.Linked col) {a : K} {c : C} (h : F.Inside col a c)
    (hw : ∀ b, #(F.side c b) < #{e | col e = a}) : ∃ i, ¬ F.Act col (c, i) := by
  by_contra! hact
  have hx : ∀ i, col (F.ext (c, i)) ≠ a := by
    intro i hi
    have hc := (hact i).1
    rw [hi] at hc
    obtain ⟨d,d',b,b',e,e',hn,he,hm,he',hm'⟩ := hc
    exact hn ((h.2 d b e he hm).trans (h.2 d' b' e' he' hm').symm)
  have hboth : ∀ i b, col (F.ph (c, i) b) = a → col (F.ph (c, i) (!b)) ≠ a := by
    intro i b h1 h2
    obtain ⟨b', hb'⟩ := (hact i).2.1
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
    (hw : #(F.side c false) + #(F.side c true) + 5 < #{e | col e = a} + #{e | col e = a'}) :
    a = a' := by
  by_contra hne
  have hd : Disjoint ({e | col e = a} : Finset E) ({e | col e = a'} : Finset E) := by
    rw [Finset.disjoint_left]
    intro e h1 h2
    rw [mem_filter_univ] at h1 h2
    exact hne (h1.symm.trans h2)
  rw [← card_union_of_disjoint hd] at hw
  apply absurd (card_le_card (t := F.side c false ∪ F.side c true ∪
    F.box c) ?_) (not_le.2 (lt_of_le_of_lt ?_ hw))
  · intro e he
    have : (∃ b, e ∈ F.side c b) ∨ e ∈ F.box c := by
      rcases mem_union.1 he with he | he <;> rw [mem_filter_univ] at he
      · exact h.ext_at hl he
      · exact h'.ext_at hl he
    rcases this with ⟨b, hb⟩ | hext
    · cases b <;> simp [hb]
    · exact mem_union_right _ hext
  · exact (card_union_le _ _).trans (add_le_add (card_union_le _ _) (F.small c))

variable [Fintype C] [Fintype K]

/-- Number of active ports at a gadget. -/
noncomputable def deg (F : Frame C E) (col : E → K) (c : C) : ℕ := #{i | F.Act col (c, i)}

/-- **The counting step.** Twice the number of parts plus the number of vertices whose degree in the
active subgraph is not two is at most four times the number of skeleton vertices. -/
theorem defects (hl : F.Linked col) {s : ℕ} (hs : 6 ≤ s) (hcol : ∀ a, #{e | col e = a} = s)
    (hw : ∀ c b, #(F.side c b) < s)
    (hW : ∀ c, #(F.side c false) + #(F.side c true) + 5 < 2 * s) :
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
    · rw [card_eq_zero.2 (filter_eq_empty_iff.2 fun a _ h => hem.elim ((h.exists_act hl).choose true))]
      omega
    choose! f hf using fun a (h : F.Cross col a) => h.exists_act hl
    have : #(({a | F.Cross col a} : Finset K) ×ˢ (univ : Finset Bool)) ≤
        #{p : C × Fin 3 | F.Act col p} := by
      apply card_le_card_of_injOn (fun x => f x.1 x.2)
      · rintro ⟨a,b⟩ h
        have ha : F.Cross col a := by simpa using h
        exact (mem_filter_univ _).2 ((hf a ha).2 b).1
      · rintro ⟨a,b⟩ h ⟨a',b'⟩ h' heq
        have ha : F.Cross col a := by simpa using h
        have ha' : F.Cross col a' := by simpa using h'
        have hh : a = a' := ((hf a ha).2 b).2.symm.trans
          ((congrArg (fun p => col (F.ext p)) heq).trans ((hf a' ha').2 b').2)
        subst a'
        exact Prod.ext rfl ((hf a ha).1 heq)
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
of `s` edges, up to at most five external edges for each vertex. -/
theorem closed_dvd (hl : F.Linked col) {s : ℕ} (hcol : ∀ a, #{e | col e = a} = s) (S : Finset C)
    (hS : ∀ c ∈ S, ∀ i, F.Act col (c, i) → F.mate (c,i) ≠ (c,i) ∧ (F.mate (c, i)).1 ∈ S) :
    ∃ t ≤ 5 * #S, s ∣ ∑ c ∈ S, (#(F.side c false) + #(F.side c true)) + t := by
  set R : Finset E := S.biUnion fun c => F.side c false ∪ F.side c true with hR
  set Q : Finset K := R.image col with hQ
  set U : Finset E := {e | col e ∈ Q} with hU
  have hmR : ∀ e, e ∈ R ↔ ∃ c ∈ S, ∃ b, e ∈ F.side c b := by
    intro e
    simp [hR]
  have hRU : R ⊆ U := fun e he => by
    rw [hU, mem_filter_univ]
    exact mem_image_of_mem _ he
  have hUR : U \ R ⊆ S.biUnion F.box := by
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
      have H := hS p.1 h1 p.2 h3
      exact h2.elim H.1 (fun hn => hn H.2)
    by_contra hno
    obtain ⟨x,y,hx,hy,hA,hA',ht⟩ := hl (col e)
      (fun z => z ∈ R ∨ z ∈ S.biUnion F.box) ⟨e0,hc0,Or.inl he0⟩ ⟨e,rfl,by tauto⟩
    rcases hA with hA | hA
    · obtain ⟨c,hc,b,hm⟩ := (hmR _).1 hA
      rcases F.touch_side x y c b ht hm with h | ⟨i, rfl, rfl | rfl⟩
      · exact hA' (Or.inl ((hmR _).2 ⟨c,hc,b,h⟩))
      · exact hA' (Or.inl ((hmR _).2 ⟨c,hc,_,F.ph_mem (c,i) _⟩))
      · exact hA' (Or.inr (mem_biUnion.2 ⟨c,hc,F.has c i⟩))
    · obtain ⟨c,hc,hb⟩ := mem_biUnion.1 hA
      rcases F.near c x y hb ht with h | ⟨d,b,hm⟩
      · exact hA' (Or.inr (mem_biUnion.2 ⟨c,hc,h⟩))
      · exact hA' (Or.inl ((hmR _).2 ⟨d,hin _ hy d b hm,b,hm⟩))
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
  · refine (card_le_card hUR).trans (card_biUnion_le.trans ?_)
    rw [mul_comm, ← smul_eq_mul, ← sum_const]
    exact sum_le_sum fun c _ => F.small c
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
theorem card_edges (F : Frame C E) (n : ℕ) (hn : #{p | F.mate p = p} = n) : 2 * Fintype.card E =
    2 * ∑ c, (#(F.side c false) + #(F.side c true)) + (3 * Fintype.card C + n) := by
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
  have h2 : 2 * #(univ.image F.ext) = 3 * Fintype.card C + #{p | F.mate p = p} := by
    have h := card_eq_sum_card_image F.ext univ
    rw [card_univ, Fintype.card_prod, Fintype.card_fin] at h
    have h' := card_eq_sum_card_fiberwise (s := {p | F.mate p = p}) (f := F.ext)
      (t := univ.image F.ext) (fun x _ => mem_image_of_mem _ (mem_univ _))
    rw [mul_comm 3, h, h', ← sum_add_distrib, sum_const_nat (m := 2),mul_comm]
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
    have eq : ({a ∈ {q | F.mate q = q} | F.ext a = F.ext p} : Finset (C × Fin 3)) =
        ({a ∈ {q | F.ext q = F.ext p} | F.mate a = a} : Finset (C × Fin 3)) := by
      ext a
      simp [and_comm]
    rw [eq, this]
    by_cases hp : F.mate p = p
    · simp [hp, filter_singleton]
    · have hne : F.mate (F.mate p) ≠ F.mate p := by rw [F.mate_mate]; exact Ne.symm hp
      rw [card_pair (Ne.symm hp)]
      simp [hp,hne]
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
  rw [← card_univ, h3, mul_add, h2, hn]

end Frame
end D30J1
namespace D30J1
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

/-- If the port `x v` is unused at every `v`, some five-cycle or the whole copy has no used port leaving it. -/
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

/-- Each of the 27 copies has nine gadgets. -/
abbrev I := ZMod 27
/-- Gadgets indexed by copy and position. -/
abbrev C := I × Fin 9
/-- A gadget and its local port number. -/
abbrev Port := C × Fin 3

/-- The opposite port on an internal edge. The three junction ports are fixed. -/
def mate (p : Port) : Port :=
  if Dang p.1.2 p.2 then p else ((p.1.1,(inn p.1.2 p.2).1),(inn p.1.2 p.2).2)

/-- Port number 2 of vertices 4,6,7 goes to the next, previous, or current junction. -/
def shift (v : Fin 9) : I := if v = 4 then 1 else if v = 6 then -1 else 0
/-- Index of the junction for a gadget with a dangling port. -/
def dest (c : C) : I := c.1 + shift c.2

lemma mate_inn (i : I) {v : Fin 9} {q : Fin 3} (h : ¬ Dang v q) :
    mate ((i,v),q) = ((i,(inn v q).1),(inn v q).2) := by simp [mate,h]

lemma mate_mate (p : Port) : mate (mate p) = p := by
  obtain ⟨⟨i,v⟩,q⟩ := p
  by_cases h : Dang v q
  · simp [mate,h]
  · obtain ⟨h1,h2,_⟩ := inn_facts v q h
    rw [mate_inn i h, mate_inn i h2, h1]

lemma fixed (p : Port) : mate p = p ↔ Dang p.1.2 p.2 := by
  obtain ⟨⟨i,v⟩,q⟩ := p
  by_cases h : Dang v q
  · simp [mate,h]
  · rw [mate_inn i h]
    exact iff_of_false (fun hh => (inn_facts v q h).2.2 (congrArg (fun z : Port => z.1.2) hh)) h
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

def Cr (g : C → Bool) (z : I → Bool) (p : Port) : Prop :=
  g p.1 ≠ if mate p = p then z (dest p.1) else g (mate p).1

lemma cr_edg {g : C → Bool} {z : I → Bool} {i : I} {a : Fin 12} (h : Cut (fun v => g (i,v)) a) :
    Cr g z ((i,(edg a).1),(edg a).2) := by
  unfold Cr
  rw [ite_eq_right (mt (fixed _).mp (edg_ok a)), mate_inn i (edg_ok a)]
  exact h

lemma cr_out {g : C → Bool} {z : I → Bool} {i : I} {v : Fin 9} (h : Dang v 2) :
    Cr g z ((i,v),2) ↔ g (i,v) ≠ z (i + shift v) := by
  unfold Cr
  rw [ite_eq_left ((fixed _).2 h)]
  rfl
/-- Two ports lie on different skeleton edges. -/
def Df (p q : C × Fin 3) : Prop := p ≠ q ∧ p ≠ mate q

lemma df_edg (i : I) {a b : Fin 12} (h : a ≠ b) :
    Df ((i, (edg a).1), (edg a).2) ((i, (edg b).1), (edg b).2) := by
  obtain ⟨h1, h2⟩ := edg_ne a b h
  refine ⟨fun hh => h1 ?_, fun hh => h2 ?_⟩
  · simp only [Prod.mk.injEq] at hh
    exact Prod.ext hh.1.2 hh.2
  · rw [mate_inn i (edg_ok b)] at hh
    simp only [Prod.mk.injEq] at hh
    exact Prod.ext hh.1.2 hh.2

/-- In any nonconstant cyclic labelling, comparison with a generator translate
changes the label at least twice. -/
lemma changes (G : I → Bool) (h : ∃ i j, G i ≠ G j) (d : I)
    (hd : ∃ t : I, t * d = 1) :
    ∃ i j, i ≠ j ∧ G i ≠ G (i + d) ∧ G j ≠ G (j + d) := by
  have step : ∀ i j, G i ≠ G j → ∃ x, G x = G i ∧ G x ≠ G (x + d) := by
    intro i j hij
    by_contra! hno
    have hall : ∀ n : ℕ, G (i + n * d) = G i := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        rw [Nat.cast_succ, add_mul, one_mul, ← add_assoc, ← hno _ ih]
        exact ih
    obtain ⟨t,ht⟩ := hd
    have he := hall ((j-i)*t).val
    rw [ZMod.natCast_zmod_val, mul_assoc, ht, mul_one, add_sub_cancel] at he
    exact hij he.symm
  obtain ⟨i,j,hij⟩ := h
  obtain ⟨x,hx,ax⟩ := step i j hij
  obtain ⟨y,hy,ay⟩ := step j i hij.symm
  exact ⟨x,y,fun e => hij (hx.symm.trans ((congrArg G e).trans hy)),ax,ay⟩

lemma inv_shift : ∀ v w : Fin 9, Dang v 2 → Dang w 2 → v ≠ w →
    ∃ t : I, t * (shift v - shift w) = 1 := by decide +kernel

/-- A cut of the expanded skeleton crosses at least three different external edges. -/
theorem three_cross (g : C → Bool) (z : I → Bool) (h : ∃ c c', g c ≠ g c') :
    ∃ p q r, Cr g z p ∧ Cr g z q ∧ Cr g z r ∧ Df p q ∧ Df p r ∧ Df q r := by
  by_cases hs : ∃ i v, g (i, v) ≠ g (i, 0)
  · obtain ⟨i, hi⟩ := hs
    obtain ⟨a, b, hab, ha, hb⟩ := split_two (fun v => g (i, v)) hi
    by_contra hno
    have key : ∀ p, Df ((i, (edg a).1), (edg a).2) p → Df ((i, (edg b).1), (edg b).2) p → ¬ Cr g z p :=
      fun p h1 h2 h3 => hno ⟨_, _, _, cr_edg ha, cr_edg hb, h3, df_edg i hab, h1, h2⟩
    have hd : ∀ (c : Fin 12) (j : I) (v : Fin 9), Dang v 2 →
        Df ((i, (edg c).1), (edg c).2) ((j, v), 2) := by
      intro c j v hv
      have h1 := edg_ok c
      constructor
      · intro hh
        simp only [Prod.mk.injEq] at hh
        rw [hh.1.2, hh.2] at h1
        exact h1 hv
      · rw [(fixed _).2 hv]
        intro hh
        simp only [Prod.mk.injEq] at hh
        rw [hh.1.2,hh.2] at h1
        exact h1 hv
    have hD : ∀ j v, Dang v 2 → g (j,v) = z (j + shift v) := fun j v hv =>
      not_not.1 (fun hc => key ((j,v),2) (hd a j v hv) (hd b j v hv) ((cr_out hv).2 hc))
    have hmono : ∀ j, j ≠ i → ∀ v, g (j, v) = g (j, 0) := by
      intro j hj
      by_contra! hv
      obtain ⟨c, _, _, hc, _⟩ := split_two (fun v => g (j, v)) hv
      have hdf : ∀ e : Fin 12, Df ((i, (edg e).1), (edg e).2) ((j, (edg c).1), (edg c).2) := by
        intro e
        constructor
        · intro hh
          exact hj (congrArg (fun x : C × Fin 3 => x.1.1) hh).symm
        · intro hh
          rw [mate_inn j (edg_ok c)] at hh
          exact hj (congrArg (fun x : C × Fin 3 => x.1.1) hh).symm
      exact key _ (hdf a) (hdf b) (cr_edg hc)

    have h4 : g (i,4) = g (i,7) := by
      have h1 := hD i 4 (by decide)
      have h2 := hD i 7 (by decide)
      have h3 := hD (i+1) 7 (by decide)
      have h4 := hD (i+1) 6 (by decide)
      simp only [shift, show (4:Fin 9) ≠ 6 by decide, show (6:Fin 9) ≠ 4 by decide,
        show (7:Fin 9) ≠ 4 by decide, show (7:Fin 9) ≠ 6 by decide, ite_true, ite_false,
        add_zero, add_neg_cancel_right] at h1 h2 h3 h4
      have hi1 : i+1 ≠ i := by simpa using (show (1:I) ≠ 0 by decide)
      rw [hmono _ hi1] at h3 h4
      exact h1.trans (h3.symm.trans (h4.trans h2.symm))
    have h6 : g (i,6) = g (i,7) := by
      have h1 := hD i 6 (by decide)
      have h2 := hD i 7 (by decide)
      have h3 := hD (i-1) 7 (by decide)
      have h4 := hD (i-1) 4 (by decide)
      simp [shift, ← sub_eq_add_neg] at h1 h2 h3 h4
      have hi1 : i-1 ≠ i := by simpa using (show (1:I) ≠ 0 by decide)
      rw [hmono _ hi1] at h3 h4
      exact h1.trans (h3.symm.trans (h4.trans h2.symm))
    obtain ⟨a',b',h1,h2,h3,c',h4',h5,h6'⟩ := split_three (fun v => g (i,v)) hi
      (h4.trans h6.symm) h4
    exact hno ⟨_,_,_,cr_edg h2,cr_edg h3,cr_edg h6',df_edg i h1,df_edg i h4',df_edg i h5⟩
  · push Not at hs
    let G : I → Bool := fun i => g (i,0)
    have hg : ∀ i v, g (i,v) = G i := hs
    have hn : ∃ i j, G i ≠ G j := by
      obtain ⟨⟨i,v⟩,⟨j,w⟩,hh⟩ := h
      rw [hg,hg] at hh
      exact ⟨i,j,hh⟩
    have diff : ∀ i j v w, Dang w 2 → (i ≠ j ∨ v ≠ w) → Df ((i,v),2) ((j,w),2) := by
      intro i j v w hw hn
      unfold Df
      rw [(fixed _).2 hw]
      simp only [ne_eq, Prod.mk.injEq, and_true]
      tauto
    by_cases hh : ∃ w, Dang w 2 ∧ ∀ j, G j = z (j + shift w)
    · obtain ⟨w,hw,he⟩ := hh
      obtain ⟨v,u,hv,hu,hvw,huw,hvu⟩ : ∃ v u, Dang v 2 ∧ Dang u 2 ∧ v ≠ w ∧ u ≠ w ∧ v ≠ u := by
        clear he
        revert hw w
        decide +kernel
      have aux : ∀ v, Dang v 2 → v ≠ w → ∃ i j, i ≠ j ∧ Cr g z ((i,v),2) ∧ Cr g z ((j,v),2) := by
        intro v hv hne
        obtain ⟨i,j,hij,h1,h2⟩ := changes G hn _ (inv_shift v w hv hw hne)
        rw [he (i + _)] at h1
        rw [he (j + _)] at h2
        refine ⟨i,j,hij,?_,?_⟩
        · rw [cr_out hv, hg]
          simpa only [← add_sub_assoc, sub_add_cancel] using h1
        · rw [cr_out hv, hg]
          simpa only [← add_sub_assoc, sub_add_cancel] using h2
      obtain ⟨i,j,hij,h1,h2⟩ := aux v hv hvw
      obtain ⟨k,_,_,h3,_⟩ := aux u hu huw
      exact ⟨_,_,_,h1,h2,h3,diff _ _ _ _ hv (.inl hij),diff _ _ _ _ hu (.inr hvu),
        diff _ _ _ _ hu (.inr hvu)⟩
    · push Not at hh
      have aux : ∀ v, Dang v 2 → ∃ i, Cr g z ((i,v),2) := by
        intro v hv
        obtain ⟨i,hi⟩ := hh v hv
        exact ⟨i,(cr_out hv).2 (by rw [hg]; exact hi)⟩
      obtain ⟨i,h1⟩ := aux 4 (by decide)
      obtain ⟨j,h2⟩ := aux 6 (by decide)
      obtain ⟨k,h3⟩ := aux 7 (by decide)
      exact ⟨_,_,_,h1,h2,h3,diff _ _ _ _ (by decide) (.inr (by decide)),
        diff _ _ _ _ (by decide) (.inr (by decide)),diff _ _ _ _ (by decide) (.inr (by decide))⟩

end D30J1
namespace D30J1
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
variable (B : C → Bool → Hub)

/-- Vertices include three ports and two hubs per gadget, and a single vertex per junction. -/
abbrev V := (Port ⊕ I) ⊕ (Σ x : C × Bool, (B x.1 x.2).T)

/-- The vertex for a port. -/
abbrev port (p : C × Fin 3) : V B := Sum.inl (.inl p)
/-- A vertex inside a hub. -/
abbrev hub (c : C) (b : Bool) (z : (B c b).T) : V B := Sum.inr ⟨(c, b), z⟩

/-- A single cubic junction between three different copies. -/
abbrev jun (i : I) : V B := Sum.inl (.inr i)

/-- The far end of a port edge is a second port or a cubic junction. -/
def far (p : Port) : V B :=
  if mate p = p then jun B (dest p.1) else port B (mate p)

/-- Names for the edges: port to hub, skeleton edges, and the edges inside the hubs. -/
abbrev Ed := ((C × Fin 3) × Bool) ⊕ (C × Fin 3) ⊕ (Σ x : C × Bool, (B x.1 x.2).A)

/-- The two ends of an edge. Port `i` of `c` is joined to the attachment vertex `i` of both hubs of
`c`, and the external edges lead to the far ends. -/
def ends : Ed B → Sym2 (V B)
  | .inl (p, b) => s(port B p, hub B p.1 b ((B p.1 b).att p.2))
  | .inr (.inl p) => s(port B p, far B p)
  | .inr (.inr ⟨x, a⟩) => s(hub B x.1 x.2 ((B x.1 x.2).e1 a), hub B x.1 x.2 ((B x.1 x.2).e2 a))

/-- The graph with these edges. -/
def Gr : SimpleGraph (V B) := SimpleGraph.fromEdgeSet (Set.range (ends B))

lemma edgeSet_Gr : (Gr B).edgeSet = Set.range (ends B) := by
  rw [Gr, SimpleGraph.edgeSet_fromEdgeSet, sdiff_eq_left, Set.disjoint_left]
  rintro _ ⟨x, rfl⟩ h
  rcases x with ⟨p, b⟩ | p | ⟨x, a⟩
  · simp [ends] at h
  · by_cases hp : mate p = p
    · simp [ends, far, hp] at h
    · simp [ends, far, hp, Ne.symm hp] at h
  · exact (B x.1 x.2).ne a (by simpa [ends] using h)

variable {B}

lemma ends_mem (x : Ed B) : ends B x ∈ (Gr B).edgeSet := by
  rw [edgeSet_Gr]
  exact ⟨x, rfl⟩

noncomputable instance : Fintype (Gr B).edgeSet := Fintype.ofFinite _

/-- A spoke connects a port to one hub. -/
def eph (p : C × Fin 3) (b : Bool) : (Gr B).edgeSet := ⟨_, ends_mem (.inl (p, b))⟩
/-- The external edge at this port. -/
def eext (p : C × Fin 3) : (Gr B).edgeSet := ⟨_, ends_mem (.inr (.inl p))⟩
/-- A copy of an internal edge in the specified hub. -/
def ein (c : C) (b : Bool) (a : (B c b).A) : (Gr B).edgeSet := ⟨_, ends_mem (.inr (.inr ⟨(c, b), a⟩))⟩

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

lemma eext_mate (p : C × Fin 3) : (eext (mate p) : (Gr B).edgeSet) = eext p := by
  by_cases h : mate p = p
  · rw [h]
  apply Subtype.ext
  simp only [eext,ends,far,ite_eq_right (Ne.symm h),ite_eq_right h,mate_mate]
  exact Sym2.eq_swap
lemma port_eph {p q : C × Fin 3} {b : Bool} (h : port B p ∈ (eph q b : (Gr B).edgeSet).1) : p = q := by
  simpa [eph, ends] using h

lemma port_ein {p : C × Fin 3} {c : C} {b : Bool} {a : (B c b).A} :
    port B p ∉ (ein c b a : (Gr B).edgeSet).1 := by
  simp [ein, ends]

lemma port_eext {p q : C × Fin 3} (h : port B p ∈ (eext q : (Gr B).edgeSet).1) :
    p = q ∨ p = mate q := by
  by_cases hq : mate q = q
  · exact Or.inl (by simpa [eext,ends,far,hq] using h)
  · simpa [eext,ends,far,hq] using h
lemma hub_eph {c : C} {b : Bool} {z : (B c b).T} {q : C × Fin 3} {b' : Bool}
    (h : hub B c b z ∈ (eph q b' : (Gr B).edgeSet).1) : c = q.1 ∧ b = b' := by
  simp only [eph, ends, Sym2.mem_iff, reduceCtorEq, Sum.inr.injEq, false_or, Sigma.mk.injEq,
    Prod.mk.injEq] at h
  exact h.1

lemma hub_eext {c : C} {b : Bool} {z : (B c b).T} {q : C × Fin 3} :
    hub B c b z ∉ (eext q : (Gr B).edgeSet).1 := by
  by_cases h : mate q = q <;> simp [eext,ends,far,h]

lemma hub_ein {c : C} {b : Bool} {z : (B c b).T} {c' : C} {b' : Bool} {a : (B c' b').A}
    (h : hub B c b z ∈ (ein c' b' a : (Gr B).edgeSet).1) : c = c' ∧ b = b' := by
  simp only [ein, ends, Sym2.mem_iff, Sum.inr.injEq, Sigma.mk.injEq, Prod.mk.injEq] at h
  exact h.elim (fun h => h.1) (fun h => h.1)

lemma port_edge (e : (Gr B).edgeSet) (p : C × Fin 3) (h : port B p ∈ e.1) :
    (∃ b, e = eph p b) ∨ e = eext p := by
  rcases edge_cases e with ⟨q, b, rfl⟩ | ⟨q, rfl⟩ | ⟨c, b, a, rfl⟩
  · obtain rfl := port_eph h
    exact Or.inl ⟨b, rfl⟩
  · rcases port_eext h with rfl | rfl
    · exact Or.inr rfl
    · exact Or.inr (eext_mate q).symm
  · exact absurd h port_ein

/-- The edges at hub `b` of `c`. -/
noncomputable def sd (c : C) (b : Bool) : Finset (Gr B).edgeSet := {e | ∃ z, hub B c b z ∈ e.1}

lemma mem_sd {c : C} {b : Bool} {e : (Gr B).edgeSet} : e ∈ sd c b ↔ ∃ z, hub B c b z ∈ e.1 := by
  rw [sd, mem_filter_univ]

lemma eph_mem_sd {p : C × Fin 3} {b : Bool} {c : C} {b' : Bool}
    (h : (eph p b : (Gr B).edgeSet) ∈ sd c b') : c = p.1 ∧ b' = b := by
  obtain ⟨z, hz⟩ := mem_sd.1 h
  exact hub_eph hz

lemma eext_not_sd (p : C × Fin 3) (c : C) (b : Bool) : (eext p : (Gr B).edgeSet) ∉ sd c b := by
  intro h
  obtain ⟨z, hz⟩ := mem_sd.1 h
  exact hub_eext hz

/-- The two hubs met by an edge are the same. -/
lemma hub_unique {e : (Gr B).edgeSet} {c c' : C} {b b' : Bool} {z : (B c b).T} {z' : (B c' b').T}
    (h : hub B c b z ∈ e.1) (h' : hub B c' b' z' ∈ e.1) : c = c' ∧ b = b' := by
  rcases edge_cases e with ⟨q, b0, rfl⟩ | ⟨q, rfl⟩ | ⟨c0, b0, a, rfl⟩
  · exact ⟨(hub_eph h).1.trans (hub_eph h').1.symm, (hub_eph h).2.trans (hub_eph h').2.symm⟩
  · exact absurd h hub_eext
  · exact ⟨(hub_ein h).1.trans (hub_ein h').1.symm, (hub_ein h).2.trans (hub_ein h').2.symm⟩

/-- External edges incident to a gadget, together with the two possible
additional edges of its junction. -/
noncomputable def box (c : C) : Finset (Gr B).edgeSet :=
  {e | ∃ p : Port, e = eext p ∧
    (p.1 = c ∨ (Dang c.2 2 ∧ mate p = p ∧ dest p.1 = dest c))}

lemma box_has (c : C) (i : Fin 3) : (eext (c,i) : (Gr B).edgeSet) ∈ box c :=
  (mem_filter_univ _).2 ⟨(c,i),rfl,Or.inl rfl⟩

lemma box_small (c : C) : #(box c : Finset (Gr B).edgeSet) ≤ 5 := by
  by_cases h : Dang c.2 2
  · let f := fun v : Fin 9 => (eext ((dest c - shift v,v),2) : (Gr B).edgeSet)
    have sub : (box c : Finset (Gr B).edgeSet) ⊆
        {eext (c,0),eext (c,1)} ∪ ({4,6,7} : Finset (Fin 9)).image f := by
      intro e he
      rw [box,mem_filter_univ] at he
      obtain ⟨⟨⟨i,v⟩,q⟩,rfl,hp⟩ := he
      have aux : Dang v q → dest (i,v) = dest c →
          (eext ((i,v),q) : (Gr B).edgeSet) ∈ ({4,6,7} : Finset (Fin 9)).image f := by
        rintro ⟨rfl,hv⟩ hd
        refine mem_image.2 ⟨v,by simpa using hv,?_⟩
        unfold f
        rw [← hd]
        simp [dest]
      rcases hp with hp | ⟨_,hm,hd⟩
      · change (i,v) = c at hp
        subst c
        fin_cases q
        · simp
        · simp
        · exact mem_union_right _ (aux h rfl)
      · exact mem_union_right _ (aux ((fixed _).1 hm) hd)
    refine (card_le_card sub).trans ((card_union_le _ _).trans ?_)
    exact (Nat.add_le_add (card_insert_le _ _) card_image_le).trans (by simp)
  · have sub : (box c : Finset (Gr B).edgeSet) ⊆
        (univ : Finset (Fin 3)).image (fun i => eext (c,i)) := by
      intro e he
      rw [box,mem_filter_univ] at he
      obtain ⟨⟨d,q⟩,rfl,hp⟩ := he
      have hh : d = c := hp.resolve_right fun hh => h hh.1
      subst d
      exact mem_image.2 ⟨q,mem_univ _,rfl⟩
    exact (card_le_card sub).trans (card_image_le.trans (by simp))

lemma at_jun {p : Port} {j : I} (h : jun B j ∈ (eext p : (Gr B).edgeSet).1) :
    mate p = p ∧ j = dest p.1 := by
  by_cases hp : mate p = p
  · exact ⟨hp,by simpa [eext,ends,far,hp] using h⟩
  · simp [eext,ends,far,hp] at h

lemma box_near (c : C) (x y : (Gr B).edgeSet) (hx : x ∈ box c)
    (ht : ∃ v, v ∈ x.1 ∧ v ∈ y.1) : y ∈ box c ∨ ∃ d b, y ∈ sd d b := by
  rcases edge_cases y with ⟨q,b,rfl⟩ | ⟨q,rfl⟩ | ⟨d,b,a,rfl⟩
  · exact Or.inr ⟨_,_,mem_sd.2 ⟨_,Sym2.mem_mk_right _ _⟩⟩
  · rw [box,mem_filter_univ] at hx
    obtain ⟨p,rfl,hp⟩ := hx
    left
    have hx : (eext p : (Gr B).edgeSet) ∈ box c := (mem_filter_univ _).2 ⟨p,rfl,hp⟩
    obtain ⟨v,hv,hq⟩ := ht
    rcases v with (r|j) | ⟨⟨d,b⟩,z⟩
    · have hr : ∀ t, port B r ∈ (eext t : (Gr B).edgeSet).1 → (eext t : (Gr B).edgeSet) = eext r := by
        intro t ht
        rcases port_eext ht with rfl | rfl
        · rfl
        · exact (eext_mate t).symm
      rw [hr q hq, ← hr p hv]
      exact hx
    · obtain ⟨hm,hj⟩ := at_jun hv
      obtain ⟨hn,hj'⟩ := at_jun hq
      rw [box,mem_filter_univ]
      refine ⟨q,rfl,Or.inr ?_⟩
      rcases hp with hp | ⟨hd,_,he⟩
      · rw [← hp]
        have hh := (fixed p).1 hm
        exact ⟨⟨rfl,hh.2⟩,hn,hj'.symm.trans hj⟩
      · exact ⟨hd,hn,hj'.symm.trans (hj.trans he)⟩
    · exact absurd hv hub_eext
  · exact Or.inr ⟨d,b,mem_sd.2 ⟨_,Sym2.mem_mk_right _ _⟩⟩

/-- The edge bookkeeping of the graph. -/
noncomputable def frame (B : C → Bool → Hub) : Frame C (Gr B).edgeSet where
  mate := mate
  mate_mate := mate_mate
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
    rcases v with (p|j) | ⟨⟨c1, b1⟩, z⟩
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
    · rcases edge_cases e with ⟨q,b,rfl⟩ | ⟨q,rfl⟩ | ⟨d,b,a,rfl⟩
      · simp [eph,ends] at hv
      · exact absurd he (eext_not_sd _ _ _)
      · simp [ein,ends] at hv
    · obtain ⟨z2, h2⟩ := mem_sd.1 he
      obtain ⟨rfl, rfl⟩ := hub_unique h2 hv
      exact Or.inl (mem_sd.2 ⟨z, hv'⟩)
  touch_ext p e' hn := by
    rintro ⟨v, hv, hv'⟩
    simp only [eext, ends, far, ite_eq_right hn, Sym2.mem_iff] at hv
    rcases hv with rfl | rfl
    · rcases port_edge e' p hv' with h | h
      · exact Or.inr (Or.inl h)
      · exact Or.inl h
    · rcases port_edge e' _ hv' with h | h
      · exact Or.inr (Or.inr h)
      · exact Or.inl (h.trans (eext_mate p))

  box := box
  small := box_small
  has := box_has
  near := box_near

lemma card_sd (c : C) (b : Bool) :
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
end D30J1
namespace D30J1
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
variable {B : C → Bool → Hub}

lemma adj_iff {x y : V B} : (Gr B).Adj x y ↔ s(x, y) ∈ Set.range (ends B) := by
  rw [← SimpleGraph.mem_edgeSet, edgeSet_Gr]

lemma adj_ph (p : C × Fin 3) (b : Bool) : (Gr B).Adj (port B p) (hub B p.1 b ((B p.1 b).att p.2)) :=
  adj_iff.2 ⟨.inl (p, b), rfl⟩

lemma adj_ext (p : C × Fin 3) : (Gr B).Adj (port B p) (far B p) :=
  adj_iff.2 ⟨.inr (.inl p), rfl⟩

lemma adj_hub (c : C) (b : Bool) (a : (B c b).A) :
    (Gr B).Adj (hub B c b ((B c b).e1 a)) (hub B c b ((B c b).e2 a)) :=
  adj_iff.2 ⟨.inr (.inr ⟨(c, b), a⟩), rfl⟩

lemma hub_ne {c : C} {b : Bool} {a a' : (B c b).A} (h : a ≠ a') :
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
    set b0 : C → Bool := fun c' => if c' = c then !b else false with hb0
    have hb0' : ∀ c', (c', b0 c') ≠ (c, b) := by
      intro c' h
      simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, h⟩ := h
      simp [hb0] at h
    set g : C → Bool := fun c' => f (port B (c', 0)) with hg
    have hgp : ∀ p, f (port B p) = g p.1 := by
      intro p
      change _ = f (port B (p.1, 0))
      rw [hph p (b0 p.1), hph (p.1, 0) (b0 p.1)]
      exact mono' _ _ (hb0' p.1) _ _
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
  set g : C → Bool := fun c => f (hub B c false ((B c false).att 0)) with hg
  have hD : ∀ c b z, f (hub B c b z) = g c := by
    intro c b z
    cases b
    · exact mono _ _ _ _
    · exact hC c _ _
  -- a crossed skeleton edge gives a crossed edge of the graph

  let z := fun i => f (jun B i)
  have hE : ∀ p, Cr g z p → ∃ q r x, (q = p ∨ q = mate p) ∧ x = port B q ∧ (Gr B).Adj x r ∧
      f x ≠ f r ∧ ∀ t, r = port B t → t = p ∨ t = mate p := by
    intro p hp
    by_cases h1 : f (port B p) = g p.1
    · by_cases hm : mate p = p
      · refine ⟨p,far B p,_,Or.inl rfl,rfl,adj_ext p,?_,?_⟩
        · rw [h1,far,ite_eq_left hm]
          unfold Cr at hp
          rw [ite_eq_left hm] at hp
          exact hp
        · intro t ht
          simp [far,hm] at ht
      unfold Cr at hp
      rw [ite_eq_right hm] at hp
      by_cases h2 : f (port B (mate p)) = g (mate p).1
      · refine ⟨p,far B p,_,Or.inl rfl,rfl,adj_ext p,?_,?_⟩
        · rw [h1,far,ite_eq_right hm,h2]
          exact hp
        · intro t ht
          rw [far,ite_eq_right hm] at ht
          exact Or.inr (Sum.inl.inj (Sum.inl.inj ht)).symm
      · refine ⟨mate p, _, _, Or.inr rfl, rfl, adj_ph (mate p) false, ?_, ?_⟩
        · rw [hD]
          exact h2
        · intro t ht
          simp at ht
    · refine ⟨p, _, _, Or.inl rfl, rfl, adj_ph p false, ?_, ?_⟩
      · rw [hD]
        exact h1
      · intro t ht
        simp at ht
  have hbad : ¬ ∃ p q r, Cr g z p ∧ Cr g z q ∧ Cr g z r ∧ Df p q ∧ Df p r ∧ Df q r := by
    rintro ⟨p1,p2,p3,h1,h2,h3,h12,h13,h23⟩
    obtain ⟨q1, r1, x1, hq1, rfl, ha1, hf1, ht1⟩ := hE p1 h1
    obtain ⟨q2, r2, x2, hq2, rfl, ha2, hf2, ht2⟩ := hE p2 h2
    obtain ⟨q3, r3, x3, hq3, rfl, ha3, hf3, ht3⟩ := hE p3 h3
    have hd : ∀ p p' q : C × Fin 3, Df p p' → (q = p ∨ q = mate p) → (q = p' ∨ q = mate p') →
        False := by
      rintro p p' q ⟨h, h'⟩ (rfl | rfl) (h2 | h2)
      · exact h h2
      · exact h' h2
      · exact h' (by rw [← h2, mate_mate])
      · exact h (by rw [← mate_mate p, h2, mate_mate])
    have hs : ∀ p p' q q' r r', Df p p' → (q = p ∨ q = mate p) → (q' = p' ∨ q' = mate p') →
        (∀ t, r' = port B t → t = p' ∨ t = mate p') → s(port B q, r) ≠ s(port B q', r') := by
      intro p p' q q' r r' hpp hq hq' ht' h
      rcases Sym2.eq_iff.1 h with ⟨h, _⟩ | ⟨h, _⟩
      · exact hd p p' q hpp hq (Sum.inl.inj (Sum.inl.inj h) ▸ hq')
      · exact hd p p' q hpp hq (ht' q h.symm)
    exact three _ _ _ _ _ _ ha1 ha2 ha3 hf1 hf2 hf3 (hs _ _ _ _ _ _ h12 hq1 hq2 ht2)
      (hs _ _ _ _ _ _ h13 hq1 hq3 ht3) (hs _ _ _ _ _ _ h23 hq2 hq3 ht3)

  have hF : ∀ c c', g c = g c' := by
    by_contra! h
    exact hbad (three_cross g z h)
  have hJ : ∀ j c, z j = g c := by
    intro j c
    by_contra hn
    let p := fun v => ((j - shift v,v), (2 : Fin 3))
    have he : ∀ v, Dang v 2 → Cr g z (p v) := by
      intro v h
      unfold p
      rw [cr_out h, sub_add_cancel, hF _ c]
      exact Ne.symm hn
    have hd : ∀ v w, Dang w 2 → v ≠ w → Df (p v) (p w) := by
      intro v w hw hw'
      unfold Df
      rw [show mate (p w) = p w from (fixed _).2 hw]
      simp [p,hw']
    exact hbad ⟨_,_,_,he 4 (by decide),he 6 (by decide),he 7 (by decide),
      hd _ _ (by decide) (by decide),hd _ _ (by decide) (by decide),hd _ _ (by decide) (by decide)⟩
  have hG : ∀ p, f (port B p) = g p.1 := by
    intro p
    by_contra h
    have h0 : ∀ b, f (port B p) ≠ f (hub B p.1 b ((B p.1 b).att p.2)) := fun b => by
      rw [hD]
      exact h
    have he : f (port B p) = f (far B p) := by
      by_contra hn
      refine three _ _ _ _ _ _ (adj_ph p false) (adj_ph p true) (adj_ext p) (h0 _) (h0 _) hn
        (by simp) ?_ ?_ <;> unfold far <;> split_ifs <;> simp
    unfold far at he
    split_ifs at he with hm
    · exact h (he.trans (hJ _ _))
    · refine three _ _ _ _ _ _ (adj_ph p false) (adj_ph p true) (adj_ph (mate p) false) (h0 _) (h0 _) ?_
        (by simp) (by simp [Ne.symm hm]) (by simp [Ne.symm hm])
      rw [hD, ← he, hF (mate p).1 p.1]
      exact h
  obtain ⟨x,y,hxy⟩ := hf
  have hall : ∀ x, f x = g (0,0) := by
    rintro ((p|i) | ⟨⟨c,b⟩,t⟩)
    · exact (hG p).trans (hF _ _)
    · exact hJ _ _
    · exact (hD c b t).trans (hF _ _)
  exact hxy ((hall x).trans (hall y).symm)

end conn
end D30J1
namespace D30J1
open Finset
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

end D30J1

namespace D30J1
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

lemma card_C : Fintype.card C = 243 := by
  rw [Fintype.card_prod, ZMod.card, Fintype.card_fin]

lemma card_fixed : #{p : Port | mate p = p} = 81 := by
  have hm : ∑ v : Fin 9, ∑ q : Fin 3, (if Dang v q then 1 else 0 : ℕ) = 3 := by
    decide +kernel
  simp only [card_filter, Fintype.sum_prod_type, fixed]
  rw [sum_const_nat (m := 3),card_univ,ZMod.card]
  intro i _
  convert hm

/-- All gadgets use two identical cubic ladder hubs with 75 internal edges each. -/
def hubs (_ : C) (_ : Bool) : Hub := ladHub 25 (by decide)

lemma hub_counts (c : C) (b : Bool) :
    Fintype.card (hubs c b).A = 75 ∧ Fintype.card (hubs c b).T = 51 :=
  card_ladHub 25 (by decide)

lemma const_degree {W : Type*} [Fintype W] (f : W → ℕ) (h : ∀ v, 3 ≤ f v)
    (he : ∑ v, f v = ∑ _v : W, 3) (v : W) : f v = 3 :=
  ((sum_eq_sum_iff_of_le (s := univ) fun v _ => h v).1 he.symm v (mem_univ v)).symm

section count
variable (B : C → Bool → Hub)
variable (hh : ∀ c b, Fintype.card (B c b).A = 75 ∧ Fintype.card (B c b).T = 51)
include hh
lemma side_count (c : C) (b : Bool) : #((frame B).side c b) = 78 := by
  have he : #((frame B).side c b) = Fintype.card (B c b).A + 3 := card_sd c b
  rw [he, (hh _ _).1]

lemma card_Gr : Fintype.card (Gr B).edgeSet = 473 * 81 := by
  have h := (frame B).card_edges 81 (by convert card_fixed; rfl)
  simp only [side_count B hh, sum_const, card_univ, smul_eq_mul, card_C] at h
  omega

lemma card_V : Fintype.card (V B) = 25542 := by
  rw [Fintype.card_sum,Fintype.card_sum,Fintype.card_prod,card_C,Fintype.card_fin,
    ZMod.card,Fintype.card_sigma,Fintype.sum_prod_type]
  simp only [(hh _ _).2, sum_const,card_univ,smul_eq_mul,card_C]
  decide

/-- The graph is cubic by the degree sum and 3-edge-connectivity. -/
theorem cubic (v : V B) : ((Gr B).neighborSet v).ncard = 3 := by
  have hnt : Nontrivial (V B) := ⟨port B (0, 0), port B (0, 1), by simp⟩
  have h1 : ∀ v, 3 ≤ (Gr B).degree v := fun v => by
    have := (edgeConnected (B := B)).le_degree (u := v)
    exact_mod_cast this
  have h2 : ∑ v, (Gr B).degree v = 2 * Fintype.card (Gr B).edgeSet :=
    degree_sum _
  have h7 : ∑ v, (Gr B).degree v = ∑ _v : V B, 3 := by
    rw [h2, sum_const, card_univ, smul_eq_mul]
    have he := card_Gr B hh
    have hv := card_V B hh
    omega
  rw [Set.ncard_eq_toFinset_card', Set.toFinset_card, (Gr B).card_neighborSet_eq_degree]
  exact const_degree _ h1 h7 v

/-- Despite divisibility, there is no partition into connected 81-edge pieces. -/
theorem no_partition : ¬ HasSPartition (Gr B) 81 := by
  intro hpart
  obtain ⟨col,hcol,hl⟩ := hpart.coloring (m := 473) (by decide) (card_Gr B hh)
  have hcol : ∀ a, #(@Finset.filter _ (fun e => col e = a) (fun _ => Classical.propDecidable _)
      univ) = 81 := fun a => by convert hcol a
  set F := frame B with hF
  have hl : F.Linked col := hl
  have hside : ∀ c b, #(F.side c b) = 78 := side_count B hh
  have hdef := Frame.defects hl (s := 81) (by decide) hcol
    (fun c b => by rw [hside]; decide)
    (fun c => by rw [hside,hside]; decide)
  rw [Fintype.card_fin, card_C] at hdef
  -- one of the copies has degree two everywhere
  obtain ⟨i, hi⟩ : ∃ i : I, ∀ v, F.deg col (i, v) = 2 := by
    by_contra! hno
    choose v hv using hno
    have : #(univ : Finset (I)) ≤ #{c | F.deg col c ≠ 2} :=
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
      exact ⟨mt (fixed _).mp hd,mem_map.2 ⟨_,hm,by simp [h3]⟩⟩)
  rw [card_map] at ht
  rw [sum_map] at hdvd
  simp only [hside,sum_const,smul_eq_mul] at hdvd
  rcases cycles_card S hS with h | h <;> omega

end count
/-- A finite simple cubic 3-edge-connected graph on 25,542 vertices with
38,313 edges, divisible by 81, and no connected 81-partition. -/
theorem exists_cubic_counterexample_81 :
    ∃ (W : Type) (_ : Fintype W) (G : SimpleGraph W), G.IsEdgeConnected 3 ∧
      (∀ v, (G.neighborSet v).ncard = 3) ∧ Fintype.card W = 25542 ∧
      G.edgeSet.ncard = 473 * 81 ∧ ¬ HasSPartition G 81 := by
  refine ⟨V hubs,inferInstance,Gr hubs,edgeConnected,cubic hubs hub_counts,card_V hubs hub_counts,?_,no_partition hubs hub_counts⟩
  rw [Set.ncard_eq_toFinset_card',Set.toFinset_card]
  convert card_Gr hubs hub_counts

#print axioms exists_cubic_counterexample_81
#print axioms no_partition
#print axioms cubic
#print axioms edgeConnected

end D30J1
