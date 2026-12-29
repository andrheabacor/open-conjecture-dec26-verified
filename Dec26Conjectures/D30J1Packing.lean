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
# Packing connected s-edge pieces

For each s ≥ 46 and every sufficiently large edge count there is a simple 3-edge-connected
graph on which every edge-disjoint packing by connected s-edge subgraphs leaves a linear
number of edges uncovered. This is a strengthening in a different direction from lowering s.

Based on the graph, cut proofs and Petersen case analysis of the project file NightN04b.lean,
which adapted the double hubs of Claude and Cinna Davis. The new idea is to charge two units
per packed piece, including crossing pieces with more than two active ports. A closed set of
fully charged gadgets would have more charges than the covered edges there can support.
-/
namespace D30J1Packing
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

/-- A piece touching hub edges at only one gadget. -/
def Inside (a : K) (c : C) : Prop :=
  (∃ e b, col e = a ∧ e ∈ F.side c b) ∧ ∀ c' b e, col e = a → e ∈ F.side c' b → c' = c

/-- A piece touching hub edges at two or more gadgets. -/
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

/-- The number of active ports. -/
noncomputable def deg (F : Frame C E) (col : E → K) (c : C) : ℕ := #{i | F.Act col (c, i)}

/-- There are two charges per full piece. Both go to its home gadget for an
inside piece, or to the two ends of one active link for a crossing piece. -/
def Charges (F : Frame C E) (col : E → K) (a : K) (f : Bool → C) : Prop :=
  (∃ c, F.Inside col a c ∧ ∀ i, f i = c) ∨
    (Function.Injective f ∧ ∀ i, ∃ j, F.Act col (f i,j) ∧ col (F.ext (f i,j)) = a)

omit [Fintype C] [Fintype K] in
lemma charges_exist (hl : F.Linked col) (a : K) (ha : 2 ≤ #{e | col e = a}) :
    ∃ f : Bool → C, F.Charges col a f := by
  rcases inside_or_cross hl ha with ⟨c,h⟩ | h
  · exact ⟨fun _ => c,Or.inl ⟨c,h,fun _ => rfl⟩⟩
  obtain ⟨p,hp,hc⟩ := h.exists_act hl
  have hn := F.mate_ne p
  refine ⟨fun b => if b then p.1 else (F.mate p).1,Or.inr ⟨?_,?_⟩⟩
  · intro i j
    cases i <;> cases j <;> simp [hn,Ne.symm hn]
  · intro i
    cases i
    · exact ⟨(F.mate p).2,hp.mate,by simp [F.ext_mate,hc]⟩
    · exact ⟨p.2,hp,hc⟩

/-- All charges at a specified set of gadgets. -/
noncomputable def load (A : Finset K) (f : K → Bool → C) (S : Finset C) : Finset (K × Bool) :=
  {x ∈ A ×ˢ (univ : Finset Bool) | f x.1 x.2 ∈ S}

/-- Charges at a single gadget. -/
noncomputable def count (A : Finset K) (f : K → Bool → C) (c : C) : ℕ :=
  #{x ∈ A ×ˢ (univ : Finset Bool) | f x.1 x.2 = c}

omit [Fintype K] [Fintype C] [Fintype E] in
lemma load_sum (A : Finset K) (f : K → Bool → C) (S : Finset C) :
    ∑ c ∈ S, count A f c = #(load A f S) := by
  symm
  rw [card_eq_sum_card_fiberwise (s := load A f S) (f := fun x : K × Bool => f x.1 x.2) (t := S)
    (fun _ h => (mem_filter.1 h).2)]
  refine sum_congr rfl fun c hc => ?_
  unfold count load
  rw [filter_filter]
  congr 1
  ext x
  simp only [mem_filter]
  exact and_congr_right fun _ => ⟨fun h => h.2, fun h => ⟨h.symm ▸ hc,h⟩⟩

omit [Fintype K] [Fintype C] in
lemma local_bound (hl : F.Linked col) {s : ℕ} (A : Finset K) (hcol : ∀ a ∈ A, #{e | col e = a} = s)
    (f : K → Bool → C) (hf : ∀ a ∈ A, F.Charges col a (f a))
    (c : C) (hw : ∀ b, #(F.side c b) < s)
    (hW : #(F.side c false) + #(F.side c true) + 3 < 2 * s) :
    count A f c ≤ 4 ∧ (count A f c = 4 → F.deg col c = 2) := by
  let X := {a ∈ A | F.Inside col a c}
  have hx : #X ≤ 1 := by
    rw [card_le_one]
    intro a ha b hb
    obtain ⟨ha,hi⟩ := mem_filter.1 ha
    obtain ⟨hb,hj⟩ := mem_filter.1 hb
    exact hi.unique hl hj (by rw [hcol a ha,hcol b hb]; omega)
  let Y := ({x ∈ A ×ˢ (univ : Finset Bool) | f x.1 x.2 = c ∧ Function.Injective (f x.1)})
  have hy : #Y ≤ F.deg col c := by
    have su : ∀ x ∈ Y, ∃ j, F.Act col (c,j) ∧ col (F.ext (c,j)) = x.1 := by
      intro x h
      obtain ⟨hm,he,hi⟩ := mem_filter.1 h
      rw [← he]
      rcases hf x.1 (mem_product.1 hm).1 with ⟨_,_,hh⟩ | ⟨_,hh⟩
      · exact absurd (hi ((hh true).trans (hh false).symm)) (by decide)
      · exact hh x.2
    choose! j hj using su
    refine card_le_card_of_injOn j (fun x h => (mem_filter_univ _).2 (hj x h).1) ?_
    rintro ⟨a,i⟩ h ⟨b,k⟩ h' heq
    have ha : a = b := (hj _ h).2.symm.trans
      ((congrArg (fun r => col (F.ext (c,r))) heq).trans (hj _ h').2)
    subst b
    obtain ⟨_,hi,hinj⟩ := mem_filter.1 h
    exact Prod.ext rfl (hinj (hi.trans (mem_filter.1 h').2.1.symm))
  have hb : count A f c ≤ 2 * #X + F.deg col c := by
    have hu : count A f c ≤ #((X ×ˢ (univ : Finset Bool)) ∪ Y) := by
      unfold count
      apply card_le_card
      intro x h
      obtain ⟨hm,he⟩ := mem_filter.1 h
      have ha := (mem_product.1 hm).1
      rcases hf x.1 ha with ⟨d,hd,hf'⟩ | ⟨hi,_⟩
      · have hh := (hf' x.2).symm.trans he
        subst d
        exact mem_union_left _ (mem_product.2 ⟨mem_filter.2 ⟨ha,hd⟩,mem_univ _⟩)
      · exact mem_union_right _ (mem_filter.2 ⟨hm,he,hi⟩)
    refine hu.trans ((card_union_le _ _).trans (Nat.add_le_add ?_ hy))
    simp [mul_comm]
  rcases Nat.eq_zero_or_pos #X with h | h
  · have h3 : F.deg col c ≤ 3 := (card_filter_le _ _).trans (by simp)
    omega
  obtain ⟨a,ha⟩ := card_pos.1 h
  obtain ⟨hm,hi⟩ := mem_filter.1 ha
  obtain ⟨i,hn⟩ := hi.blocks hl (by intro b; rw [hcol a hm]; exact hw b)
  have h2 : F.deg col c < #(univ : Finset (Fin 3)) :=
    card_lt_card ((filter_ssubset).2 ⟨i,mem_univ _,hn⟩)
  rw [card_univ,Fintype.card_fin] at h2
  omega

omit [Fintype C] [Fintype K] in
lemma no_saturation (hl : F.Linked col) {s : ℕ} (A : Finset K) (hcol : ∀ a ∈ A, #{e | col e = a} = s)
    (f : K → Bool → C) (hf : ∀ a ∈ A, F.Charges col a (f a))
    (S : Finset C) (hne : 0 < #S) (hsat : ∀ c ∈ S, count A f c = 4)
    (hw : ∀ c ∈ S, #(F.side c false) + #(F.side c true) + 3 < 2*s)
    (hS : ∀ c ∈ S, ∀ i, F.Act col (c, i) → (F.mate (c, i)).1 ∈ S) : False := by

  set R : Finset E := S.biUnion fun c => F.side c false ∪ F.side c true with hR
  set Q : Finset K := R.image col ∩ A with hQ
  set U : Finset E := {e | col e ∈ Q} with hU
  have hmR : ∀ e, e ∈ R ↔ ∃ c ∈ S, ∃ b, e ∈ F.side c b := by
    intro e
    simp [hR]
  have hUR : U \ R ⊆ (S ×ˢ (univ : Finset (Fin 3))).image F.ext := by
    intro e he
    obtain ⟨heU, heR⟩ := mem_sdiff.1 he
    rw [hU, mem_filter_univ, hQ, mem_inter, mem_image] at heU
    obtain ⟨e0, he0, hc0⟩ := heU.1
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
  have hcov : #U = #Q * s := by
    rw [hU, card_eq_sum_card_fiberwise (f := col) (t := Q) (by intro e he; simpa using he)]
    rw [sum_const_nat (m := s)]
    intro a ha
    rw [← hcol a (mem_inter.1 ha).2, filter_filter]
    congr 1
    ext e
    simp only [mem_filter_univ]
    constructor
    · exact fun h => h.2
    · rintro rfl
      exact ⟨ha,rfl⟩
  have hsize : #U ≤ #R + 3 * #S := by
    have hu : U ⊆ R ∪ (S ×ˢ (univ : Finset (Fin 3))).image F.ext := by
      intro x hx
      by_cases h : x ∈ R
      · exact mem_union_left _ h
      · exact mem_union_right _ (hUR (mem_sdiff.2 ⟨hx,h⟩))
    exact (card_le_card hu).trans ((card_union_le _ _).trans
      (Nat.add_le_add_left (card_image_le.trans (by simp [mul_comm])) _))
  have hload : load A f S ⊆ Q ×ˢ (univ : Finset Bool) := by
    intro x hx
    obtain ⟨hm,he⟩ := mem_filter.1 hx
    have ha := (mem_product.1 hm).1
    refine mem_product.2 ⟨mem_inter.2 ⟨?_,ha⟩,mem_univ _⟩
    rcases hf x.1 ha with ⟨c,⟨⟨e,b,hec,hme⟩,_⟩,hc⟩ | ⟨_,hh⟩
    · rw [hc] at he
      exact mem_image.2 ⟨e,(hmR e).2 ⟨_,he,b,hme⟩,hec⟩
    · obtain ⟨j,hj,hc⟩ := hh x.2
      obtain ⟨b,hb⟩ := hj.1
      exact mem_image.2 ⟨_,(hmR _).2 ⟨_,he,b,F.ph_mem (_,j) b⟩,hb.trans hc⟩
  have hcard := card_le_card hload
  rw [← load_sum, sum_const_nat hsat, card_product, card_univ, Fintype.card_bool] at hcard
  have hq : 2 * #S ≤ #Q := by omega
  have hlt : #R + 3 * #S < #S * (2*s) := by
    rw [hcR, mul_comm 3, ← smul_eq_mul, ← smul_eq_mul, ← sum_const, ← sum_const,
      ← sum_add_distrib]
    exact sum_lt_sum_of_nonempty (card_pos.1 hne) hw
  rw [← mul_assoc, mul_comm #S] at hlt
  exact (not_le_of_gt hlt) ((Nat.mul_le_mul_right s hq).trans (hcov ▸ hsize))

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
end D30J1Packing

namespace D30J1Packing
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

end D30J1Packing

namespace D30J1Packing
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
variable {k : ℕ} (B : C k → Bool → Hub)

/-- Vertices: three ports for each skeleton vertex `c`, and the vertices of two hubs for each `c`. -/
abbrev V := (C k × Fin 3) ⊕ (Σ x : C k × Bool, (B x.1 x.2).T)

/-- The vertex representing a port. -/
abbrev port (p : C k × Fin 3) : V B := Sum.inl p
/-- A vertex inside a gadget hub. -/
abbrev hub (c : C k) (b : Bool) (z : (B c b).T) : V B := Sum.inr ⟨(c, b), z⟩

/-- Names for the edges: port to hub, skeleton edges, and the edges inside the hubs. -/
abbrev Ed := ((C k × Fin 3) × Bool) ⊕ (C k × Fin 3) ⊕ (Σ x : C k × Bool, (B x.1 x.2).A)

/-- The two ends of an edge. Port `i` of `c` is joined to the attachment vertex `i` of both hubs of
`c`, and the skeleton edges join `port p` and `port (mate p)`. -/
def ends : Ed B → Sym2 (V B)
  | .inl (p, b) => s(port B p, hub B p.1 b ((B p.1 b).att p.2))
  | .inr (.inl p) => s(port B p, port B (mate p))
  | .inr (.inr ⟨x, a⟩) => s(hub B x.1 x.2 ((B x.1 x.2).e1 a), hub B x.1 x.2 ((B x.1 x.2).e2 a))

/-- The graph with these edges. -/
def Gr : SimpleGraph (V B) := SimpleGraph.fromEdgeSet (Set.range (ends B))

variable [hk : Fact (3 ≤ k)]

lemma edgeSet_Gr : (Gr B).edgeSet = Set.range (ends B) := by
  rw [Gr, SimpleGraph.edgeSet_fromEdgeSet, sdiff_eq_left, Set.disjoint_left]
  rintro _ ⟨x, rfl⟩ h
  rcases x with ⟨p, b⟩ | p | ⟨x, a⟩
  · simp [ends] at h
  · have h : p = mate p := by simpa [ends] using h
    exact mate_ne p (congrArg Prod.fst h).symm
  · exact (B x.1 x.2).ne a (by simpa [ends] using h)

variable {B}

lemma ends_mem (x : Ed B) : ends B x ∈ (Gr B).edgeSet := by
  rw [edgeSet_Gr]
  exact ⟨x, rfl⟩

noncomputable instance : Fintype (Gr B).edgeSet := Fintype.ofFinite _

/-- A spoke connecting a port to one hub. -/
def eph (p : C k × Fin 3) (b : Bool) : (Gr B).edgeSet := ⟨_, ends_mem (.inl (p, b))⟩
/-- The external edge incident to this port. -/
def eext (p : C k × Fin 3) : (Gr B).edgeSet := ⟨_, ends_mem (.inr (.inl p))⟩
/-- An edge of the indicated hub. -/
def ein (c : C k) (b : Bool) (a : (B c b).A) : (Gr B).edgeSet := ⟨_, ends_mem (.inr (.inr ⟨(c, b), a⟩))⟩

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

lemma eext_mate (p : C k × Fin 3) : (eext (mate p) : (Gr B).edgeSet) = eext p := by
  apply Subtype.ext
  simp only [eext, ends, mate_mate]
  exact Sym2.eq_swap

lemma port_eph {p q : C k × Fin 3} {b : Bool} (h : port B p ∈ (eph q b : (Gr B).edgeSet).1) : p = q := by
  simpa [eph, ends] using h

lemma port_ein {p : C k × Fin 3} {c : C k} {b : Bool} {a : (B c b).A} :
    port B p ∉ (ein c b a : (Gr B).edgeSet).1 := by
  simp [ein, ends]

lemma port_eext {p q : C k × Fin 3} (h : port B p ∈ (eext q : (Gr B).edgeSet).1) :
    p = q ∨ p = mate q := by
  simpa [eext, ends] using h

lemma hub_eph {c : C k} {b : Bool} {z : (B c b).T} {q : C k × Fin 3} {b' : Bool}
    (h : hub B c b z ∈ (eph q b' : (Gr B).edgeSet).1) : c = q.1 ∧ b = b' := by
  simp only [eph, ends, Sym2.mem_iff, reduceCtorEq, Sum.inr.injEq, false_or, Sigma.mk.injEq,
    Prod.mk.injEq] at h
  exact h.1

lemma hub_eext {c : C k} {b : Bool} {z : (B c b).T} {q : C k × Fin 3} :
    hub B c b z ∉ (eext q : (Gr B).edgeSet).1 := by
  simp [eext, ends]

lemma hub_ein {c : C k} {b : Bool} {z : (B c b).T} {c' : C k} {b' : Bool} {a : (B c' b').A}
    (h : hub B c b z ∈ (ein c' b' a : (Gr B).edgeSet).1) : c = c' ∧ b = b' := by
  simp only [ein, ends, Sym2.mem_iff, Sum.inr.injEq, Sigma.mk.injEq, Prod.mk.injEq] at h
  exact h.elim (fun h => h.1) (fun h => h.1)

lemma port_edge (e : (Gr B).edgeSet) (p : C k × Fin 3) (h : port B p ∈ e.1) :
    (∃ b, e = eph p b) ∨ e = eext p := by
  rcases edge_cases e with ⟨q, b, rfl⟩ | ⟨q, rfl⟩ | ⟨c, b, a, rfl⟩
  · obtain rfl := port_eph h
    exact Or.inl ⟨b, rfl⟩
  · rcases port_eext h with rfl | rfl
    · exact Or.inr rfl
    · exact Or.inr (eext_mate q).symm
  · exact absurd h port_ein

/-- The edges at hub `b` of `c`. -/
noncomputable def sd (c : C k) (b : Bool) : Finset (Gr B).edgeSet := {e | ∃ z, hub B c b z ∈ e.1}

lemma mem_sd {c : C k} {b : Bool} {e : (Gr B).edgeSet} : e ∈ sd c b ↔ ∃ z, hub B c b z ∈ e.1 := by
  rw [sd, mem_filter_univ]

lemma eph_mem_sd {p : C k × Fin 3} {b : Bool} {c : C k} {b' : Bool}
    (h : (eph p b : (Gr B).edgeSet) ∈ sd c b') : c = p.1 ∧ b' = b := by
  obtain ⟨z, hz⟩ := mem_sd.1 h
  exact hub_eph hz

lemma eext_not_sd (p : C k × Fin 3) (c : C k) (b : Bool) : (eext p : (Gr B).edgeSet) ∉ sd c b := by
  intro h
  obtain ⟨z, hz⟩ := mem_sd.1 h
  exact hub_eext hz

/-- The two hubs met by an edge are the same. -/
lemma hub_unique {e : (Gr B).edgeSet} {c c' : C k} {b b' : Bool} {z : (B c b).T} {z' : (B c' b').T}
    (h : hub B c b z ∈ e.1) (h' : hub B c' b' z' ∈ e.1) : c = c' ∧ b = b' := by
  rcases edge_cases e with ⟨q, b0, rfl⟩ | ⟨q, rfl⟩ | ⟨c0, b0, a, rfl⟩
  · exact ⟨(hub_eph h).1.trans (hub_eph h').1.symm, (hub_eph h).2.trans (hub_eph h').2.symm⟩
  · exact absurd h hub_eext
  · exact ⟨(hub_ein h).1.trans (hub_ein h').1.symm, (hub_ein h).2.trans (hub_ein h').2.symm⟩

/-- The edge bookkeeping of the graph. -/
noncomputable def frame (B : C k → Bool → Hub) : Frame (C k) (Gr B).edgeSet where
  mate := mate
  mate_mate := mate_mate
  mate_ne := mate_ne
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

lemma card_sd (c : C k) (b : Bool) :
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
end D30J1Packing

namespace D30J1Packing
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
variable {k : ℕ} [hk : Fact (3 ≤ k)] {B : C k → Bool → Hub}

lemma adj_iff {x y : V B} : (Gr B).Adj x y ↔ s(x, y) ∈ Set.range (ends B) := by
  rw [← SimpleGraph.mem_edgeSet, edgeSet_Gr]

lemma adj_ph (p : C k × Fin 3) (b : Bool) : (Gr B).Adj (port B p) (hub B p.1 b ((B p.1 b).att p.2)) :=
  adj_iff.2 ⟨.inl (p, b), rfl⟩

lemma adj_ext (p : C k × Fin 3) : (Gr B).Adj (port B p) (port B (mate p)) :=
  adj_iff.2 ⟨.inr (.inl p), rfl⟩

lemma adj_hub (c : C k) (b : Bool) (a : (B c b).A) :
    (Gr B).Adj (hub B c b ((B c b).e1 a)) (hub B c b ((B c b).e2 a)) :=
  adj_iff.2 ⟨.inr (.inr ⟨(c, b), a⟩), rfl⟩

omit hk in
lemma hub_ne {c : C k} {b : Bool} {a a' : (B c b).A} (h : a ≠ a') :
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
  have hm : ∀ p : C k × Fin 3, mate p ≠ p := fun p h => mate_ne p (congrArg Prod.fst h)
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
    have hext : ∀ p, f (port B p) = f (port B (mate p)) := fun p =>
      rest _ _ (adj_ext p) fun a => by simp
    set b0 : C k → Bool := fun c' => if c' = c then !b else false with hb0
    have hb0' : ∀ c', (c', b0 c') ≠ (c, b) := by
      intro c' h
      simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, h⟩ := h
      simp [hb0] at h
    set g : C k → Bool := fun c' => f (port B (c', 0)) with hg
    have hgp : ∀ p, f (port B p) = g p.1 := by
      intro p
      change _ = f (port B (p.1, 0))
      rw [hph p (b0 p.1), hph (p.1, 0) (b0 p.1)]
      exact mono' _ _ (hb0' p.1) _ _
    have hgc : ∀ x y, g x = g y := by
      by_contra! h
      obtain ⟨p, _, _, hp, _⟩ := three_cross g h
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
  set g : C k → Bool := fun c => f (hub B c false ((B c false).att 0)) with hg
  have hD : ∀ c b z, f (hub B c b z) = g c := by
    intro c b z
    cases b
    · exact mono _ _ _ _
    · exact hC c _ _
  -- a crossed skeleton edge gives a crossed edge of the graph
  have hE : ∀ p, Cr g p → ∃ q r x, (q = p ∨ q = mate p) ∧ x = port B q ∧ (Gr B).Adj x r ∧
      f x ≠ f r ∧ ∀ t, r = port B t → t = p ∨ t = mate p := by
    intro p hp
    by_cases h1 : f (port B p) = g p.1
    · by_cases h2 : f (port B (mate p)) = g (mate p).1
      · refine ⟨p, port B (mate p), _, Or.inl rfl, rfl, adj_ext p, ?_, ?_⟩
        · rw [h1, h2]
          exact hp
        · intro t ht
          exact Or.inr (Sum.inl.inj ht).symm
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
  have hF : ∀ c c', g c = g c' := by
    by_contra! h
    obtain ⟨p1, p2, p3, h1, h2, h3, h12, h13, h23⟩ := three_cross g h
    obtain ⟨q1, r1, x1, hq1, rfl, ha1, hf1, ht1⟩ := hE p1 h1
    obtain ⟨q2, r2, x2, hq2, rfl, ha2, hf2, ht2⟩ := hE p2 h2
    obtain ⟨q3, r3, x3, hq3, rfl, ha3, hf3, ht3⟩ := hE p3 h3
    have hd : ∀ p p' q : C k × Fin 3, Df p p' → (q = p ∨ q = mate p) → (q = p' ∨ q = mate p') →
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
    by_cases h2 : f (port B p) = f (port B (mate p))
    · refine three _ _ _ _ _ _ (adj_ph p false) (adj_ph p true) (adj_ph (mate p) false) (h0 _) (h0 _) ?_
        (by simp) (by simp [(hm p).symm]) (by simp [(hm p).symm])
      rw [hD, ← h2, hF (mate p).1 p.1]
      exact h
    · exact three _ _ _ _ _ _ (adj_ph p false) (adj_ph p true) (adj_ext p) (h0 _) (h0 _) h2
        (by simp) (by simp) (by simp)
  obtain ⟨x, y, hxy⟩ := hf
  have hall : ∀ x, f x = g (0, 0) := by
    rintro (p | ⟨⟨c, b⟩, z⟩)
    · rw [show f (Sum.inl p) = _ from hG p]
      exact hF _ _
    · rw [show f (Sum.inr ⟨(c, b), z⟩) = _ from hD c b z]
      exact hF _ _
  exact hxy ((hall x).trans (hall y).symm)

end conn
end D30J1Packing

namespace D30J1Packing
open Finset

/-! ### Two families of hubs -/

/-- A hub with any number `h ≥ 9` of edges: the complete bipartite graph with parts of sizes `3` and
`h / 3`, plus `h % 3` edges inside the part of size `3`. All attachments are at one vertex. -/
def bipHub (h : ℕ) (hh : 9 ≤ h) : Hub :=
  have hthree : ∀ f : Fin 3 ⊕ Fin (h / 3) → Bool, (∃ x y, f x ≠ f y) →
      ∃ a b c : Fin 3 × Fin (h / 3), a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ f (.inl a.1) ≠ f (.inr a.2) ∧
        f (.inl b.1) ≠ f (.inr b.2) ∧ f (.inl c.1) ≠ f (.inr c.2) := by
    intro f hf
    by_cases hl : ∀ i, f (.inl i) = f (.inl 0)
    · have : ∃ j, f (.inr j) ≠ f (.inl 0) := by
        by_contra! hu
        obtain ⟨x, y, hxy⟩ := hf
        have hall : ∀ x, f x = f (.inl 0) := fun x => x.casesOn hl hu
        exact hxy ((hall x).trans (hall y).symm)
      obtain ⟨j, hj⟩ := this
      exact ⟨(0, j), (1, j), (2, j), by simp, by simp, by simp, by rw [hl]; exact hj.symm,
        by rw [hl]; exact hj.symm, by rw [hl]; exact hj.symm⟩
    · push Not at hl
      obtain ⟨i, hi⟩ := hl
      have h1 : ∀ j : Fin (h / 3), ∃ i, f (.inl i) ≠ f (.inr j) := by
        intro j
        by_contra! hn
        exact hi ((hn i).trans (hn 0).symm)
      choose g hg using h1
      have hm : 3 ≤ h / 3 := by omega
      exact ⟨(g ⟨0, by omega⟩, ⟨0, by omega⟩), (g ⟨1, by omega⟩, ⟨1, by omega⟩),
        (g ⟨2, by omega⟩, ⟨2, by omega⟩), by simp, by simp, by simp, hg _, hg _, hg _⟩
  { T := Fin 3 ⊕ Fin (h / 3)
    A := (Fin 3 × Fin (h / 3)) ⊕ Fin (h % 3)
    fT := inferInstance
    fA := inferInstance
    e1 := Sum.elim (fun a => .inl a.1) (fun _ => .inl 0)
    e2 := Sum.elim (fun a => .inr a.2) (fun r => .inl ⟨r.1 + 1, by have := r.2; omega⟩)
    att := fun _ => .inl 0
    ne := by
      rintro (a | r)
      · exact Sum.inl_ne_inr
      · simp [Fin.ext_iff]
    inj := by
      rintro (⟨a, j⟩ | r) (⟨a', j'⟩ | r') h
      · simpa using h
      · simp at h
      · simp at h
      · simpa [Fin.ext_iff] using h
    two := by
      intro f hf
      obtain ⟨a, b, _, h1, _, _, h2, h3, _⟩ := hthree f hf
      exact ⟨.inl a, .inl b, by simpa using h1, h2, h3⟩
    three := by
      intro f hf _
      obtain ⟨a, b, c, h1, h2, h3, h4⟩ := hthree f hf
      exact ⟨.inl a, .inl b, .inl c, by simpa using h1, by simpa using h2, by simpa using h3, h4⟩ }

lemma card_bipHub (h : ℕ) (hh : 9 ≤ h) : Fintype.card (bipHub h hh).A = h := by
  change Fintype.card ((Fin 3 × Fin (h / 3)) ⊕ Fin (h % 3)) = h
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  omega

end D30J1Packing
namespace D30J1Packing
open Finset
open scoped Classical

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

/-- A packing has p connected s-edge subgraphs with no shared edges.
There is no condition on the uncovered edges. -/
def HasPacking {W : Type*} (G : SimpleGraph W) (s p : ℕ) : Prop :=
  ∃ P : Fin p → G.Subgraph, (∀ i, (P i).Connected) ∧
    (∀ i j, i ≠ j → Disjoint (P i).edgeSet (P j).edgeSet) ∧
    ∀ i, (P i).edgeSet.ncard = s

/-- Give each uncovered edge its own colour. The p designated colours are the packed pieces. -/
lemma HasPacking.coloring {W : Type*} {G : SimpleGraph W} [Fintype G.edgeSet] {s p : ℕ}
    (h : HasPacking G s p) :
    ∃ (col : G.edgeSet → Fin p ⊕ G.edgeSet) (A : Finset (Fin p ⊕ G.edgeSet)), #A = p ∧
      (∀ a ∈ A, #{e | col e = a} = s) ∧
      ∀ a (T : G.edgeSet → Prop), (∃ e, col e = a ∧ T e) → (∃ e, col e = a ∧ ¬ T e) →
        ∃ e e', col e = a ∧ col e' = a ∧ T e ∧ ¬ T e' ∧ ∃ v, v ∈ e.1 ∧ v ∈ e'.1 := by
  obtain ⟨P,hc,hd,hf⟩ := h
  let col : G.edgeSet → Fin p ⊕ G.edgeSet := fun e =>
    if he : ∃ i, e.1 ∈ (P i).edgeSet then .inl he.choose else .inr e
  let A := (univ : Finset (Fin p)).image (Sum.inl : Fin p → Fin p ⊕ G.edgeSet)
  have hA : #A = p := by
    unfold A
    rw [card_image_of_injective _ Sum.inl_injective, card_univ, Fintype.card_fin]
  have hiff : ∀ e i, col e = .inl i ↔ e.1 ∈ (P i).edgeSet := by
    intro e i
    unfold col
    split_ifs with he
    · rw [Sum.inl.injEq]
      constructor
      · rintro rfl
        exact he.choose_spec
      · intro h
        by_contra hne
        exact Set.disjoint_left.1 (hd _ _ hne) he.choose_spec h
    · exact iff_of_false (by simp) fun hi => he ⟨i,hi⟩
  have hcard : ∀ a ∈ A, #{e | col e = a} = s := by

    intro a ha
    obtain ⟨i,_,rfl⟩ := mem_image.1 ha
    rw [← hf i, ← Set.ncard_coe_finset, ← Set.ncard_image_of_injective _ Subtype.val_injective]
    congr 1
    ext e
    simp only [coe_filter, mem_univ, true_and, Set.mem_image, Set.mem_ofPred_eq, hiff]
    constructor
    · rintro ⟨e, he, rfl⟩
      exact he
    · intro he
      exact ⟨⟨e, (P i).edgeSet_subset he⟩, he, rfl⟩
  refine ⟨col,A,hA,hcard,?_⟩
  rintro (a|x) T ⟨e1,h1,hT⟩ ⟨e2,h2,hT'⟩
  · obtain ⟨e,he,e',he',h3,h4,h5⟩ := connected_touch (hc a)
      (fun e => ∃ h : e ∈ G.edgeSet, T ⟨e,h⟩) ((hiff _ _).1 h1) ((hiff _ _).1 h2) ⟨e1.2,hT⟩
      (fun ⟨_,h⟩ => hT' h)
    obtain ⟨h,h3⟩ := h3
    have hG := (P a).edgeSet_subset he'
    exact ⟨⟨e,h⟩,⟨e',hG⟩,(hiff _ _).2 he,(hiff _ _).2 he',h3,fun h => h4 ⟨hG,h⟩,h5⟩
  · have hx : ∀ e, col e = .inr x → e = x := by
      intro e
      unfold col
      split_ifs <;> simp
    rw [hx _ h1] at hT
    rw [hx _ h2] at hT'
    exact (hT' hT).elim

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

/-- A bound for *any* packing, with no demand that the uncovered edges are connected.
The two local size conditions do not impose divisibility. -/
theorem packing_bound {s k p : ℕ} [hk : Fact (3 ≤ k)] {B : C k → Bool → Hub}
    (hs : 2 ≤ s)
    (hsmall : ∀ c b, Fintype.card (B c b).A + 3 < s)
    (htot : ∀ c, Fintype.card (B c false).A + 3 + (Fintype.card (B c true).A + 3) + 3 < 2 * s)
    (hp : HasPacking (Gr B) s p) : p ≤ 35 * k := by
  obtain ⟨col,A,hA,hcol,hl⟩ := hp.coloring
  have hcol : ∀ a ∈ A, #(@Finset.filter _ (fun e => col e = a) (fun _ => Classical.propDecidable _)
      univ) = s := fun a ha => by convert hcol a ha
  set F := frame B with hF
  have hl : F.Linked col := hl
  have hside : ∀ c b, #(F.side c b) = Fintype.card (B c b).A + 3 := fun c b => card_sd c b
  have hw : ∀ c, #(F.side c false) + #(F.side c true) + 3 < 2*s :=
    fun c => by rw [hside,hside]; exact htot c
  choose! f hf using fun a (ha : a ∈ A) => Frame.charges_exist hl a (by rw [hcol a ha]; exact hs)
  have hc := fun c => Frame.local_bound hl A hcol f hf c
    (fun b => by rw [hside]; exact hsmall c b) (hw c)
  have block : ∀ i : ZMod (2*k), ∑ v : Fin 9, Frame.count A f (i,v) ≤ 35 := by
    intro i
    by_contra! hno
    have hall : ∀ v, Frame.count A f (i,v) = 4 := by
      have h1 := sum_le_sum (s := (univ : Finset (Fin 9))) fun v _ => (hc (i,v)).1
      have eq : ∑ v : Fin 9, Frame.count A f (i,v) = ∑ _ : Fin 9, 4 := by
        simp only [sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at h1 ⊢
        omega
      exact fun v => (sum_eq_sum_iff_of_le (s := univ) fun v _ => (hc (i,v)).1).1 eq v (mem_univ _)
    have hi : ∀ v, F.deg col (i,v) = 2 := fun v => (hc _).2 (hall v)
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

    let T := S.map ⟨fun v => (i,v),Prod.mk_right_injective i⟩
    refine Frame.no_saturation hl A hcol f hf T ?_ ?_ (fun c _ => hw c) ?_
    · rw [show #T = #S from card_map _]
      rcases cycles_card S hS with h|h <;> omega
    · intro c hc
      obtain ⟨v,_,rfl⟩ := mem_map.1 hc
      exact hall v
    · intro c hc q hact
      obtain ⟨v, hv, rfl⟩ := mem_map.1 hc
      obtain ⟨hd, hm⟩ := hcl v hv q ((ho v q).1 hact)
      have h3 : F.mate ((i, v), q) = ((i, (inn v q).1), (inn v q).2) := mate_inn i hd
      exact mem_map.2 ⟨_, hm, by simp [h3]⟩

  have sumle := sum_le_sum (s := univ) fun i _ => block i
  rw [← Fintype.sum_prod_type (f := fun x : C k => Frame.count A f x), Frame.load_sum] at sumle
  have hu : Frame.load A f univ = A ×ˢ (univ : Finset Bool) := by simp [Frame.load]
  rw [hu,card_product,card_univ,Fintype.card_bool,hA,sum_const,card_univ,ZMod.card,smul_eq_mul] at sumle
  omega

lemma sum_val (f : ℕ → ℕ) (m : ℕ) [NeZero m] : ∑ i : ZMod m, f i.val = ∑ i ∈ range m, f i := by
  rcases m with _ | m
  · exact absurd rfl (NeZero.ne 0)
  · exact Fin.sum_univ_eq_sum_range f (m + 1)

lemma card_C (k : ℕ) [NeZero (2 * k)] : Fintype.card (C k) = 18 * k := by
  rw [Fintype.card_prod, ZMod.card, Fintype.card_fin]
  ring

/-- A hub with `h` edges, for every `h ≥ 9`. -/
def bip (h : ℕ) : Hub := if hh : 9 ≤ h then bipHub h hh else bipHub 9 le_rfl

lemma card_bip {h : ℕ} (hh : 9 ≤ h) : Fintype.card (bip h).A = h := by
  rw [bip, dite_eq_left hh, card_bipHub]

/-- The number of edges after shortening one hub in each of the first r copies. -/
lemma edge_count (k s r : ℕ) [hk : Fact (3 ≤ k)] (hr : r ≤ 2*k) (B : C k → Bool → Hub)
    (ex : ℕ → ℕ) (he : ∀ i, ex i = if i < r then 1 else 0)
    (hsz : ∀ c, Fintype.card (B c false).A + Fintype.card (B c true).A + 6 + 4 +
        (if c.2 = 0 then ex c.1.val else 0) = 2 * s) :
    Fintype.card (Gr B).edgeSet + 45*k + r = 36*k*s := by
  have h0 := (frame B).card_edges
  have h1 : ∑ c, (#((frame B).side c false) + #((frame B).side c true)) +
      ∑ c : C k, (4 + if c.2 = 0 then ex c.1.val else 0) = ∑ _c : C k, 2 * s := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun c _ => ?_
    have e1 : #((frame B).side c false) = _ := card_sd c false
    have e2 : #((frame B).side c true) = _ := card_sd c true
    rw [e1, e2, ← hsz c]
    ring
  have h2 : ∑ c : C k, (if c.2 = 0 then ex c.1.val else 0) =
      ∑ i ∈ range (2 * k), ex i := by
    rw [Fintype.sum_prod_type, ← sum_val]
    refine sum_congr rfl fun i _ => ?_
    simp

  have hs : ∑ i ∈ range (2 * k), ex i = r := by
    simp only [he]
    rw [← sum_filter, show ({i ∈ range (2*k) | i < r} : Finset ℕ) = range r by
      ext i
      simp only [mem_filter,mem_range]
      omega]
    simp
  rw [sum_add_distrib (f := fun _ => 4), h2, hs, sum_const, sum_const, card_univ, card_C, smul_eq_mul, smul_eq_mul] at h1
  rw [card_C] at h0
  obtain ⟨T, hT⟩ : ∃ T, T = ∑ c, (#((frame B).side c false) + #((frame B).side c true)) := ⟨_, rfl⟩
  rw [← hT] at h0 h1
  obtain ⟨n, hn⟩ : ∃ n, n = Fintype.card (Gr B).edgeSet := ⟨_, rfl⟩
  rw [← hn] at h0 ⊢
  refine Nat.eq_of_mul_eq_mul_left (show 0 < 2 by omega) ?_
  zify at *
  linear_combination h0 + 2*h1

/-- For each permitted k and r the graph has (36s−45)k−r edges yet
admits at most 35k pairwise edge-disjoint connected s-edge pieces. -/
theorem examples (k s r : ℕ) (hk : 3 ≤ k) (hs : 46 ≤ s) (hr : r ≤ 2*k) :
    ∃ (W : Type) (_ : Fintype W) (G : SimpleGraph W), G.IsEdgeConnected 3 ∧
      G.edgeSet.ncard + 45*k + r = 36*k*s ∧ ∀ p, HasPacking G s p → p ≤ 35*k := by
  let _ : Fact (3 ≤ k) := ⟨hk⟩
  let ex : ℕ → ℕ := fun i => if i < r then 1 else 0
  let len : C k → Bool → ℕ := fun c b =>
    if b then s - 5 else s - 5 - (if c.2 = 0 then ex c.1.val else 0)
  let B : C k → Bool → Hub := fun c b => bip (len c b)
  have hc : ∀ c b, Fintype.card (B c b).A = len c b := by
    intro c b
    apply card_bip
    unfold len ex
    split_ifs <;> omega
  refine ⟨V B,inferInstance,Gr B,edgeConnected,?_,?_⟩
  · rw [Set.ncard_eq_toFinset_card',Set.toFinset_card]
    refine edge_count k s r hr B ex (fun _ => rfl) ?_
    intro c
    rw [hc,hc]
    simp only [len,ex, Bool.false_eq_true, ite_true,ite_false]
    split_ifs <;> omega
  · intro p hp
    refine packing_bound (by omega) ?_ ?_ hp
    · intro c b
      rw [hc]
      unfold len
      split_ifs <;> omega
    · intro c
      rw [hc,hc]
      simp only [len,Bool.false_eq_true,ite_false,ite_true]
      omega

/-- At every sufficiently large edge count, a positive fraction of the edges
cannot be covered even by an arbitrary packing. Equivalently the covered fraction
is at most 3311 / 3312. -/
theorem packing_gap (s m : ℕ) (hs : 46 ≤ s) (hm : 2 * (36*s) * (36*s) ≤ m) :
    ∃ (W : Type) (_ : Fintype W) (G : SimpleGraph W), G.IsEdgeConnected 3 ∧
      G.edgeSet.ncard = m ∧ ∀ p, HasPacking G s p → 3312*(p*s) ≤ 3311*m := by
  let d := 36*s-45
  have hd : 0 < d := by unfold d; omega
  let k := m/d+1
  let r := d-m%d
  have hm' := Nat.mod_add_div m d
  have hmod := Nat.mod_lt m hd
  have hk : 2*(36*s) ≤ k := by
    have h : 2*(36*s) ≤ m/d := (Nat.le_div_iff_mul_le hd).2
      ((Nat.mul_le_mul_left _ (show d ≤ 36*s by unfold d; omega)).trans hm)
    unfold k
    omega
  have hr : 2*r ≤ k := by unfold r d; omega
  have hb : m + 45*k + r = 36*k*s := by
    have he : d+45 = 36*s := by unfold d; omega
    have he' : d*k + 45*k = 36*k*s := by rw [← add_mul, he]; ring
    have hdk : d*k = d*(m/d) + d := by unfold k; ring
    unfold r
    omega
  obtain ⟨W,hW,G,hg,he,hp⟩ := examples k s r (by omega) hs (by omega)
  refine ⟨W,hW,G,hg,by omega,fun p h => ?_⟩
  have hle := Nat.mul_le_mul_right s (hp p h)
  have hlo := Nat.mul_le_mul_left k hs
  rw [mul_assoc] at hle hb
  rw [mul_comm k 46] at hlo
  omega

#print axioms packing_gap
#print axioms examples
#print axioms packing_bound
end D30J1Packing
