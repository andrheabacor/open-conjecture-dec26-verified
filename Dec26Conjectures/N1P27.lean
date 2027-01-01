module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Finite
import Batteries.Data.Nat.Lemmas
import Mathlib.Order.PiLex
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Algebra.CharP.Two
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-!
# Acyclic edge colouring from lists of size ⌊16(Δ−1)/5⌋ for Δ ≥ 2

This strengthens D30A7List. The new weighted filling argument charges a
choice its maximum weight minus its full conflict count. At a minimum
conflict choice we prefer a repeat edge, so only one repeat column is charged.
The total conflict estimate and the column capacity give the two needed
weight bounds. The old colouring remains fixed throughout.
We adapt the star reduction and the topological Hall proof from
F2bAcyclicGeneralClaude, originally based on F2AcyclicEdgeClaude. The
second-edge argument is adapted from D30A5Local. The reference definitions
follow Google DeepMind formal-conjectures d3dbc6f0a6e87ee69238d653b045db30ca5a6c63
(The Formal Conjectures Authors, 2026, Apache 2.0, https://www.apache.org/licenses/LICENSE-2.0).

For a fixed neighbour and a fixed colour already there, the proposed colours
in conflicts must all appear at the far endpoint of that same old edge. This
bounds their number by d when the maximum degree is at most d+1. In the
topological argument this bounds the conflict load on each complementary
row by d instead of k-d. No change of old edge colours is needed.
-/

open SimpleGraph

namespace SimpleGraph

/-- The reference edge partition predicate. -/
private def IsEdgeColouring {V ι : Type*} (H : SimpleGraph V) (c : ι → SimpleGraph V) : Prop :=
  H = ⨆ i, c i ∧ ∀ i j, i ≠ j → Disjoint (c i) (c j)

/-- Each reference colour class is a matching. -/
private def IsProperEdgeColouring {V ι : Type*} (c : ι → SimpleGraph V) : Prop :=
  ∀ (i : ι) (v u w : V), (c i).Adj v u → (c i).Adj v w → u = w

/-- The reference properness and two-class forest condition. -/
private def IsAcyclicEdgeColouring {V ι : Type*} (c : ι → SimpleGraph V) : Prop :=
  IsProperEdgeColouring c ∧ ∀ a b : ι, (c a ⊔ c b).IsAcyclic

/-- Existence of a reference acyclic edge colouring. -/
private def AcyclicEdgeColourable {V : Type*} (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∃ c : Fin k → SimpleGraph V, IsEdgeColouring G c ∧ IsAcyclicEdgeColouring c

end SimpleGraph

namespace AcyclicEdgeColoringConjecture

/-- The reference maximum degree plus two assertion. -/
private def AcyclicEdgeColoringConjectureFor {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : Prop :=
  G.AcyclicEdgeColourable (G.maxDegree + 2)

end AcyclicEdgeColoringConjecture

namespace N1P27

@[expose] public section Definitions

/-- `c` partitions the edges of `H` into colour classes. -/
def IsEdgeColouring {V ι : Type*} (H : SimpleGraph V) (c : ι → SimpleGraph V) : Prop :=
  H = ⨆ i, c i ∧ ∀ i j, i ≠ j → Disjoint (c i) (c j)

/-- No two adjacent edges have the same colour. -/
def IsProperEdgeColouring {V ι : Type*} (c : ι → SimpleGraph V) : Prop :=
  ∀ (i : ι) (v u w : V), (c i).Adj v u → (c i).Adj v w → u = w

/-- The colouring is proper, and the union of any two colour classes has no cycle. -/
def IsAcyclicEdgeColouring {V ι : Type*} (c : ι → SimpleGraph V) : Prop :=
  IsProperEdgeColouring c ∧ ∀ a b : ι, (c a ⊔ c b).IsAcyclic

/-- `G` has an acyclic edge colouring with at most `k` colours. -/
def AcyclicEdgeColourable {V : Type*} (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∃ c : Fin k → SimpleGraph V, IsEdgeColouring G c ∧ IsAcyclicEdgeColouring c

/-- The acyclic edge colouring conjecture for `G`. -/
def AcyclicEdgeColoringConjectureFor {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : Prop :=
  AcyclicEdgeColourable G (G.maxDegree + 2)

end Definitions

section Comparison

variable {V ι : Type*} (G : SimpleGraph V) (c : ι → SimpleGraph V)

example : IsEdgeColouring G c ↔ SimpleGraph.IsEdgeColouring G c := Iff.rfl

example : IsProperEdgeColouring c ↔ SimpleGraph.IsProperEdgeColouring c := Iff.rfl

example : IsAcyclicEdgeColouring c ↔ SimpleGraph.IsAcyclicEdgeColouring c := Iff.rfl

example (k : ℕ) : AcyclicEdgeColourable G k ↔ SimpleGraph.AcyclicEdgeColourable G k := Iff.rfl

example [Fintype V] [DecidableRel G.Adj] :
    AcyclicEdgeColoringConjectureFor G ↔
      AcyclicEdgeColoringConjecture.AcyclicEdgeColoringConjectureFor G := Iff.rfl

end Comparison

set_option Elab.async false

section Star

/-- The local data at a deleted vertex: `M i x` says that colour `x` occurs at the `i`-th neighbour,
and `conf i x j y` that using `x` at the `i`-th and `y` at the `j`-th neighbour closes a two-coloured
cycle. -/
structure Sys (r d k : ℕ) where
  M : ℕ → ℕ → Prop
  conf : ℕ → ℕ → ℕ → ℕ → Prop
  card : ∀ i < r, ∀ s : Finset ℕ, (∀ x ∈ s, x < k ∧ M i x) → s.card ≤ d
  /-- Fix a row and a colour already present. At most d proposed colours
  can participate in conflicts through that old colour. -/
  capacity : ∀ i y, ∀ X : Finset ℕ, (∀ x ∈ X, ∃ j, conf i x j y) → X.card ≤ d
  symm : ∀ i j x y, conf i x j y → conf j y i x
  mem : ∀ i j x y, conf i x j y → M i y
  uniq : ∀ i j j' x y, conf i x j y → conf i x j' y → j = j'

/-- The star has a solution within the prescribed lists, with no repeats or conflicts. -/
def Sys.Sol {r d k : ℕ} (S : Sys r d k) (L : ℕ → Finset (Fin k)) : Prop :=
  ∃ f : ℕ → ℕ, (∀ i < r, f i < k ∧ ¬ S.M i (f i)) ∧
    (∀ i < r, ∀ a : Fin k, f i = a.val → a ∈ L i) ∧
    ∀ i < r, ∀ j < r, i ≠ j → f i ≠ f j ∧ ¬ S.conf i (f i) j (f j)

/-- Any lists of size at least d+D suffice for the bounded conflict problem. -/
def StarExt (r d k D : ℕ) : Prop :=
  ∀ (S : Sys r d k) (L : ℕ → Finset (Fin k)), (∀ i, d+D ≤ (L i).card) → S.Sol L

variable {V : Type*}

/-- `q` is missed by one of the graphs `A` and `B`. -/
def IsEnd (A B : SimpleGraph V) (q : V) : Prop := ∀ u w, A.Adj q u → B.Adj q w → False

lemma walks_from_end {A B : SimpleGraph V}
    (hA : ∀ v u w, A.Adj v u → A.Adj v w → u = w) (hB : ∀ v u w, B.Adj v u → B.Adj v w → u = w)
    {p q : V} (P : (A ⊔ B).Walk p q) :
    ∀ {r o : V} (P2 : (A ⊔ B).Walk p r), (A ⊔ B).Adj p o → P.IsPath → P2.IsPath →
      o ∉ P.support → o ∉ P2.support → IsEnd A B q → IsEnd A B r → q = r := by
  induction P with
  | nil =>
    intro r o P2 ho _ _ _ ho2 hq _
    cases P2 with
    | nil => rfl
    | @cons _ p2 _ h2 P2 =>
      exfalso
      have hne : o ≠ p2 := by rintro rfl; apply ho2; simp
      rcases ho with ho | ho <;> rcases h2 with h2 | h2
      · exact hne (hA _ _ _ ho h2)
      · exact hq _ _ ho h2
      · exact hq _ _ h2 ho
      · exact hne (hB _ _ _ ho h2)
  | @cons p p1 q h1 P ih =>
    intro r o P2 ho hP hP2 ho1 ho2 hq hr
    have hne1 : o ≠ p1 := by rintro rfl; apply ho1; simp
    cases P2 with
    | nil =>
      exfalso
      rcases ho with ho | ho <;> rcases h1 with h1 | h1
      · exact hne1 (hA _ _ _ ho h1)
      · exact hr _ _ ho h1
      · exact hr _ _ h1 ho
      · exact hne1 (hB _ _ _ ho h1)
    | @cons _ p2 _ h2 P2 =>
      have hne2 : o ≠ p2 := by rintro rfl; apply ho2; simp
      have h12 : p1 = p2 := by
        rcases ho with ho | ho <;> rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
        · exact absurd (hA _ _ _ ho h1) hne1
        · exact absurd (hA _ _ _ ho h1) hne1
        · exact absurd (hA _ _ _ ho h2) hne2
        · exact hB _ _ _ h1 h2
        · exact hA _ _ _ h1 h2
        · exact absurd (hB _ _ _ ho h2) hne2
        · exact absurd (hB _ _ _ ho h1) hne1
        · exact absurd (hB _ _ _ ho h1) hne1
      subst h12
      rw [Walk.cons_isPath_iff] at hP hP2
      exact ih P2 h1.symm hP.1 hP2.1 hP.2 hP2.2 hq hr

/-- In the union of two matchings, a vertex missed by one of them is joined to at most one other
such vertex. -/
lemma end_unique {A B : SimpleGraph V}
    (hA : ∀ v u w, A.Adj v u → A.Adj v w → u = w) (hB : ∀ v u w, B.Adj v u → B.Adj v w → u = w)
    {p q r : V} (hp : IsEnd A B p) (hq : IsEnd A B q) (hr : IsEnd A B r) (hpq : p ≠ q)
    (hpr : p ≠ r) (h1 : (A ⊔ B).Reachable p q) (h2 : (A ⊔ B).Reachable p r) : q = r := by
  classical
  obtain ⟨P, hP⟩ := h1.exists_isPath
  obtain ⟨P2, hP2⟩ := h2.exists_isPath
  cases P with
  | nil => exact absurd rfl hpq
  | @cons _ p1 _ a1 P =>
    cases P2 with
    | nil => exact absurd rfl hpr
    | @cons _ p2 _ a2 P2 =>
      have h12 : p1 = p2 := by
        rcases a1 with h1 | h1 <;> rcases a2 with h2 | h2
        · exact hA _ _ _ h1 h2
        · exact absurd h2 (fun h => hp _ _ h1 h)
        · exact absurd h1 (fun h => hp _ _ h2 h)
        · exact hB _ _ _ h1 h2
      subst h12
      rw [Walk.cons_isPath_iff] at hP hP2
      exact walks_from_end hA hB P P2 a1.symm hP.1 hP2.1 hP.2 hP2.2 hq hr

/-- `G` restricted to edges with both ends in `S`, on the same vertex type. -/
@[expose] public def restr (G : SimpleGraph V) (S : Finset V) : SimpleGraph V where
  Adj a b := G.Adj a b ∧ a ∈ S ∧ b ∈ S
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun _ h => G.loopless.irrefl _ h.1⟩

/-- The new edges of colour `a` in the star at `u`. -/
def star (u : V) (N : Finset V) (hu : u ∉ N) (g : V → ℕ) (a : ℕ) : SimpleGraph V where
  Adj x y := (x = u ∧ y ∈ N ∧ g y = a) ∨ (y = u ∧ x ∈ N ∧ g x = a)
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun x h => by
    rcases h with ⟨rfl, h, _⟩ | ⟨rfl, h, _⟩ <;> exact hu h⟩

lemma star_eq (u : V) (N : Finset V) (hu : u ∉ N) (g : V → ℕ)
    (hg : ∀ x ∈ N, ∀ y ∈ N, g x = g y → x = y) (a : ℕ) :
    star u N hu g a = ⊥ ∨ ∃ w ∈ N, g w = a ∧ star u N hu g a = edge u w := by
  by_cases h : ∃ w ∈ N, g w = a
  · right
    obtain ⟨w, hw, hwa⟩ := h
    refine ⟨w, hw, hwa, ?_⟩
    have huw : u ≠ w := by rintro rfl; exact hu hw
    ext x y
    rw [edge_adj]
    constructor
    · rintro (⟨rfl, hy, hya⟩ | ⟨rfl, hy, hya⟩)
      · have := hg _ hy _ hw (hya.trans hwa.symm); subst this
        exact ⟨Or.inl ⟨rfl, rfl⟩, huw⟩
      · have := hg _ hy _ hw (hya.trans hwa.symm); subst this
        exact ⟨Or.inr ⟨rfl, rfl⟩, huw.symm⟩
    · rintro ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, _⟩
      · exact Or.inl ⟨rfl, hw, hwa⟩
      · exact Or.inr ⟨rfl, hw, hwa⟩
  · left
    push Not at h
    ext x y
    simp only [bot_adj, iff_false]
    rintro (⟨_, hy, hya⟩ | ⟨_, hy, hya⟩) <;> exact h _ hy hya

lemma not_reachable_isolated {H : SimpleGraph V} {u w : V} (hu : ∀ z, ¬ H.Adj u z) (hne : u ≠ w) :
    ¬ H.Reachable u w := by
  rintro ⟨P⟩
  cases P with
  | nil => exact hne rfl
  | cons h _ => exact hu _ h

lemma reachable_add_edge {H : SimpleGraph V} {u w : V} (hu : ∀ z, ¬ H.Adj u z)
    {x z : V} (P : (H ⊔ edge u w).Walk x z) :
    (x = u ∨ H.Reachable w x) → z = u ∨ H.Reachable w z := by
  induction P with
  | nil => exact id
  | @cons x y z h P ih =>
    intro hx
    apply ih
    rcases h with h | h
    · rcases hx with rfl | hx
      · exact absurd h (hu _)
      · exact Or.inr (hx.trans h.reachable)
    · rw [edge_adj] at h
      rcases h with ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, _⟩
      · exact Or.inr (Reachable.refl _)
      · exact Or.inl rfl

lemma acyclic_star {H : SimpleGraph V} (hH : H.IsAcyclic) {u : V} (hu : ∀ z, ¬ H.Adj u z)
    (N : Finset V) (huN : u ∉ N) (g : V → ℕ) (hg : ∀ x ∈ N, ∀ y ∈ N, g x = g y → x = y) (a b : ℕ)
    (hr : ∀ x ∈ N, ∀ y ∈ N, x ≠ y → g x = a → g y = b → ¬ H.Reachable x y) :
    (H ⊔ star u N huN g a ⊔ star u N huN g b).IsAcyclic := by
  have key : ∀ w ∈ N, (H ⊔ edge u w).IsAcyclic := fun w hw =>
    IsAcyclic.sup_edge_of_not_reachable
      (not_reachable_isolated hu (by rintro rfl; exact huN hw)) hH
  rcases star_eq u N huN g hg a with ha | ⟨x, hx, hxa, ha⟩ <;>
    rcases star_eq u N huN g hg b with hb | ⟨y, hy, hyb, hb⟩
  · rw [ha, hb]; simpa using hH
  · rw [ha, hb]; simpa using key y hy
  · rw [ha, hb]; simpa using key x hx
  · rw [ha, hb]
    by_cases hxy : x = y
    · subst hxy; rw [sup_assoc, sup_idem]; exact key x hx
    · refine IsAcyclic.sup_edge_of_not_reachable ?_ (key x hx)
      rintro ⟨P⟩
      rcases reachable_add_edge hu P (Or.inl rfl) with h | h
      · subst h; exact huN hy
      · exact hr x hx y hy hxy hxa hyb h

lemma color_bound {k : ℕ} {H : SimpleGraph V} {c : Fin k → SimpleGraph V}
    (hc : IsEdgeColouring H c) (w : V) (B : Finset V) (hb : ∀ v, H.Adj w v → v ∈ B)
    (X : Finset ℕ) (hx : ∀ x ∈ X, ∃ a : Fin k, a.val = x ∧ ∃ v, (c a).Adj w v) :
    X.card ≤ B.card := by
  classical
  have : Nonempty V := ⟨w⟩
  have h : ∀ x ∈ X, ∃ v, ∃ a : Fin k, a.val = x ∧ (c a).Adj w v := by
    intro x hx'
    obtain ⟨a,ha,v,hv⟩ := hx x hx'
    exact ⟨v,a,ha,hv⟩
  choose! g hg using h
  refine Finset.card_le_card_of_injOn g ?_ ?_
  · intro x hx'
    obtain ⟨a,_,ha⟩ := hg _ hx'
    exact hb _ ((show c a ≤ H from hc.1 ▸ le_iSup c a) ha)
  · intro x hx' y hy' he
    obtain ⟨a,rfl,ha⟩ := hg _ hx'
    obtain ⟨b,rfl,hb'⟩ := hg _ hy'
    by_contra hne
    rw [← he] at hb'
    have hu : (c a ⊓ c b).Adj w (g a.val) := ⟨ha,hb'⟩
    rw [disjoint_iff.1 (hc.2 _ _ (fun e => hne (congrArg Fin.val e)))] at hu
    exact hu

/-- Extending an acyclic colouring over one new vertex, preserving every old colour. -/
lemma extend {r k D : ℕ} (hr : StarExt r (r - 1) k D) [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hG : ∀ v, G.degree v ≤ r) (S : Finset V) (u : V) (hu : u ∉ S)
    (L : V → V → Finset (Fin k)) (hL : ∀ x y, L x y = L y x)
    (hk : r-1+D ≤ k) (hsize : ∀ y, G.Adj u y → r-1+D ≤ (L u y).card)
    (c : Fin k → SimpleGraph V) (hc : IsEdgeColouring (restr G S) c)
    (ha : IsAcyclicEdgeColouring c) (hold : ∀ a x y, (c a).Adj x y → a ∈ L x y) :
    ∃ c' : Fin k → SimpleGraph V, IsEdgeColouring (restr G (insert u S)) c' ∧
      IsAcyclicEdgeColouring c' ∧ (∀ a x y, (c' a).Adj x y → a ∈ L x y) ∧ ∀ a, c a ≤ c' a := by
  classical
  obtain ⟨hcov, hdis⟩ := hc
  obtain ⟨hprop,hac⟩ := ha
  have hle : ∀ a, c a ≤ restr G S := fun a => hcov ▸ le_iSup c a
  set N : Finset V := S.filter (fun w => G.Adj u w) with hN
  have huN : u ∉ N := fun h => hu (Finset.mem_filter.1 h).1
  have hNcard : N.card ≤ r := by
    refine le_trans (Finset.card_le_card ?_) (hG u)
    intro w hw
    rw [mem_neighborFinset]
    exact (Finset.mem_filter.1 hw).2
  have hiso : ∀ a z, ¬ (c a).Adj u z := fun a z h => hu (hle a h).2.1
  -- index the neighbours
  obtain ⟨e, he, hinj⟩ : ∃ e : V → ℕ, (∀ w ∈ N, e w < r) ∧ ∀ x ∈ N, ∀ y ∈ N, e x = e y → x = y := by
    refine ⟨fun w => if h : w ∈ N then (N.equivFin ⟨w, h⟩ : ℕ) else 0, ?_, ?_⟩
    · intro w hw
      simp only [hw, dite_true]
      exact lt_of_lt_of_le (N.equivFin ⟨w, hw⟩).2 hNcard
    · intro x hx y hy hxy
      simp only [hx, hy, dite_true] at hxy
      have := N.equivFin.injective (Fin.ext hxy)
      exact congrArg Subtype.val this
  let Mm : ℕ → ℕ → Prop := fun i x => ∃ w ∈ N, e w = i ∧ ∃ h : x < k, ∃ z, (c ⟨x, h⟩).Adj w z
  let cf : ℕ → ℕ → ℕ → ℕ → Prop := fun i x j y =>
    ∃ w ∈ N, ∃ w' ∈ N, e w = i ∧ e w' = j ∧ ∃ (hx : x < k) (hy : y < k),
      w ≠ w' ∧ ¬ Mm i x ∧ ¬ Mm j y ∧ (c ⟨x, hx⟩ ⊔ c ⟨y, hy⟩).Reachable w w'
  let T : Sys r (r - 1) k :=
    { M := Mm
      conf := cf
      card := by
        intro i _ s hs
        by_cases hw : ∃ w ∈ N, e w = i
        · obtain ⟨w, hw, rfl⟩ := hw
          have hk : ∀ x ∈ s, x < k := fun x hx => (hs x hx).1
          have h1 : ∀ x (hx : x ∈ s), ∃ z, (c ⟨x, hk x hx⟩).Adj w z := by
            intro x hx
            obtain ⟨_, w', hw', hee, _, h⟩ := hs x hx
            rwa [hinj _ hw' _ hw hee] at h
          have : Nonempty V := ⟨u⟩
          choose! z hz using h1
          have h2 : s.card ≤ ((G.neighborFinset w).erase u).card := by
            refine Finset.card_le_card_of_injOn z ?_ ?_
            · intro x hx
              have := hle _ (hz x hx)
              simp only [Finset.coe_erase, coe_neighborFinset, Set.mem_sdiff, mem_neighborSet,
                Set.mem_singleton_iff]
              exact ⟨this.1, fun h => hu (h ▸ this.2.2)⟩
            · intro x hx y hy hxy
              by_contra hne
              have hd := hdis ⟨x, hk x hx⟩ ⟨y, hk y hy⟩ (by simpa using hne)
              have hb : (⊥ : SimpleGraph V).Adj w (z x) := by
                rw [← disjoint_iff.1 hd]
                refine ⟨hz x hx, ?_⟩
                have h3 := hz y hy
                have h4 : z x = z y := hxy
                rwa [← h4] at h3
              exact hb
          have h3 : u ∈ G.neighborFinset w := by
            rw [mem_neighborFinset]; exact (Finset.mem_filter.1 hw).2.symm
          rw [Finset.card_erase_of_mem h3, card_neighborFinset_eq_degree] at h2
          have := hG w
          omega
        · have : s = ∅ := by
            apply Finset.eq_empty_of_forall_notMem
            intro x hx
            obtain ⟨_, w, hw', hee, _⟩ := hs x hx
            exact hw ⟨w, hw', hee⟩
          simp [this]
      capacity := by
        intro i y X ht
        rcases X.eq_empty_or_nonempty with h | ⟨x0,hx0⟩
        · simp [h]
        obtain ⟨_,w,hw,v,_,hew,_,hk0,hy,hne,hm0,_,hr0⟩ := ht _ hx0
        have missing (a : Fin k) (hm : ¬ Mm i a.val) (t : V) (h : (c a).Adj w t) : False :=
          hm ⟨w,hw,hew,a.2,t,h⟩
        have hyw : ∃ p, (c ⟨y,hy⟩).Adj w p := by
          by_contra! h
          exact not_reachable_isolated (H := c ⟨x0,hk0⟩ ⊔ c ⟨y,hy⟩) (u := w) (fun t h' => h'.elim
            (missing ⟨x0,hk0⟩ hm0 t) (h t)) hne hr0
        obtain ⟨p,hwp⟩ := hyw
        have force (x : ℕ) (hx : x ∈ X) :
            ¬ Mm i x ∧ ∃ a : Fin k, a.val = x ∧ ∃ t, (c a).Adj p t := by
          obtain ⟨j,w',hw',v',hv',hew',hev',hxk,_,hne',hm,hm',hp⟩ := ht _ hx
          have ew : w' = w := hinj _ hw' _ hw (hew'.trans hew.symm)
          subst w'
          refine ⟨hm,⟨x,hxk⟩,rfl,?_⟩
          by_contra! hp0
          have eq : p = v' := end_unique (hprop ⟨x,hxk⟩) (hprop ⟨y,hy⟩)
            (fun t _ h _ => missing _ hm t h) (fun t _ h _ => hp0 t h)
            (fun _ t _ h => hm' ⟨v',hv',hev',hy,t,h⟩) hwp.ne hne'
            ((show (c ⟨x,hxk⟩ ⊔ c ⟨y,hy⟩).Adj w p from Or.inr hwp).reachable) hp
          subst v'
          exact hm' ⟨p,hv',hev',hy,w,hwp.symm⟩
        have hyX : y ∉ X := fun h => (force y h).1 ⟨w,hw,hew,hy,p,hwp⟩
        have hcard := color_bound (H := restr G S) (c := c) ⟨hcov,hdis⟩ p (G.neighborFinset p)
          (fun t ht => (mem_neighborFinset _ _ _).2 ht.1) (insert y X) (by
            intro x hx
            rcases Finset.mem_insert.1 hx with rfl | hx
            · exact ⟨⟨_,hy⟩,rfl,w,hwp.symm⟩
            · exact (force _ hx).2)
        rw [Finset.card_insert_of_notMem hyX, card_neighborFinset_eq_degree] at hcard
        have := hG p
        omega
      symm := by
        rintro i j x y ⟨w, hw, w', hw', h1, h2, hx, hy, h3, h4, h5, h6⟩
        exact ⟨w', hw', w, hw, h2, h1, hy, hx, h3.symm, h5, h4, by rw [sup_comm]; exact h6.symm⟩
      mem := by
        rintro i j x y ⟨w, hw, w', hw', h1, h2, hx, hy, h3, h4, h5, ⟨P⟩⟩
        refine ⟨w, hw, h1, hy, ?_⟩
        cases P with
        | nil => exact absurd rfl h3
        | @cons _ z _ h _ =>
          rcases h with h | h
          · exact absurd ⟨w, hw, h1, hx, z, h⟩ h4
          · exact ⟨z, h⟩
      uniq := by
        rintro i j j' x y ⟨w, hw, v, hv, h1, h2, hx, hy, h3, h4, h5, h6⟩
          ⟨w', hw', v', hv', h1', h2', _, _, h3', _, h5', h6'⟩
        have : w' = w := hinj _ hw' _ hw (h1'.trans h1.symm)
        subst this
        have := end_unique (hprop ⟨x, hx⟩) (hprop ⟨y, hy⟩) (p := w') (q := v) (r := v')
          (fun z _ h _ => h4 ⟨w', hw, h1, hx, z, h⟩) (fun _ z _ h => h5 ⟨v, hv, h2, hy, z, h⟩)
          (fun _ z _ h => h5' ⟨v', hv', h2', hy, z, h⟩) h3 h3' h6 h6'
        rw [← h2, ← h2', this] }
  have row : ∀ i : ℕ, ∃ R : Finset (Fin k), r-1+D ≤ R.card ∧ ∀ w ∈ N, e w = i → R = L u w := by
    intro i
    by_cases hw : ∃ w ∈ N, e w = i
    · obtain ⟨w,hw,rfl⟩ := hw
      refine ⟨L u w,hsize w (Finset.mem_filter.1 hw).2,?_⟩
      intro v hv h
      rw [hinj v hv w hw h]
    · exact ⟨Finset.univ, by simpa using hk, fun w hw' h => (hw ⟨w,hw',h⟩).elim⟩
  choose R hR using row
  obtain ⟨f, hf1, hfL, hf2⟩ := hr T R fun i => (hR i).1
  let g : V → ℕ := fun w => f (e w)
  have hgk : ∀ w ∈ N, g w < k := fun w hw => (hf1 _ (he w hw)).1
  have hglist (w : V) (hw : w ∈ N) (a : Fin k) (heq : g w = a.val) : a ∈ L u w := by
    rw [← (hR (e w)).2 w hw rfl]
    exact hfL _ (he w hw) a heq
  have hginj : ∀ x ∈ N, ∀ y ∈ N, g x = g y → x = y := by
    intro x hx y hy hxy
    by_contra hne
    exact (hf2 _ (he x hx) _ (he y hy) (fun h => hne (hinj x hx y hy h))).1 hxy
  have hfree : ∀ (a : Fin k), ∀ w ∈ N, g w = a → ∀ z, ¬ (c a).Adj w z := by
    rintro a w hw hga z hz
    refine (hf1 _ (he w hw)).2 ⟨w, hw, rfl, hgk w hw, z, ?_⟩
    have : (⟨f (e w), hgk w hw⟩ : Fin k) = a := Fin.ext hga
    rwa [this]
  have hstar_c : ∀ (a : Fin k) (x y z : V), (star u N huN g a).Adj x y → ¬ (c a).Adj x z := by
    rintro a x y z (⟨rfl, _, _⟩ | ⟨rfl, hx, hxa⟩) h
    · exact hiso _ _ h
    · exact hfree a x hx hxa z h
  refine ⟨fun a => c a ⊔ star u N huN g a, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, fun _ => le_sup_left⟩
  · -- cover
    ext x y
    rw [iSup_adj]
    constructor
    · rintro ⟨hxy, hx, hy⟩
      rw [Finset.mem_insert] at hx hy
      rcases hx with rfl | hx
      · rcases hy with rfl | hy
        · exact absurd hxy (G.loopless.irrefl _)
        · have hyN : y ∈ N := Finset.mem_filter.2 ⟨hy, hxy⟩
          exact ⟨⟨g y, hgk y hyN⟩, Or.inr (Or.inl ⟨rfl, hyN, rfl⟩)⟩
      · rcases hy with rfl | hy
        · have hxN : x ∈ N := Finset.mem_filter.2 ⟨hx, hxy.symm⟩
          exact ⟨⟨g x, hgk x hxN⟩, Or.inr (Or.inr ⟨rfl, hxN, rfl⟩)⟩
        · have : (⨆ i, c i).Adj x y := by rw [← hcov]; exact ⟨hxy, hx, hy⟩
          rw [iSup_adj] at this
          obtain ⟨a, ha⟩ := this
          exact ⟨a, Or.inl ha⟩
    · rintro ⟨a, h | ⟨rfl, hy, _⟩ | ⟨rfl, hx, _⟩⟩
      · have := hle a h
        exact ⟨this.1, Finset.mem_insert_of_mem this.2.1, Finset.mem_insert_of_mem this.2.2⟩
      · have := Finset.mem_filter.1 hy
        exact ⟨this.2, Finset.mem_insert_self _ _, Finset.mem_insert_of_mem this.1⟩
      · have := Finset.mem_filter.1 hx
        exact ⟨this.2.symm, Finset.mem_insert_of_mem this.1, Finset.mem_insert_self _ _⟩
  · -- disjoint
    intro a b hab
    rw [disjoint_iff]
    ext x y
    simp only [bot_adj, iff_false]
    have hcN : ∀ (a : Fin k) (b : ℕ), (c a).Adj x y → ¬ (star u N huN g b).Adj x y := by
      rintro a b h (⟨rfl, _⟩ | ⟨rfl, _⟩)
      · exact hiso _ _ h
      · exact hiso _ _ h.symm
    rintro ⟨h | h, h' | h'⟩
    · have : (c a ⊓ c b).Adj x y := ⟨h, h'⟩
      rw [disjoint_iff.1 (hdis a b hab)] at this
      exact this
    · exact hcN _ _ h h'
    · exact hcN _ _ h' h
    · apply hab
      apply Fin.ext
      rcases h with ⟨rfl, h1, h2⟩ | ⟨rfl, h1, h2⟩ <;> rcases h' with ⟨h3, h4, h5⟩ | ⟨h3, h4, h5⟩
      · exact h2.symm.trans h5
      · exact absurd h4 huN
      · exact absurd h4 huN
      · exact h2.symm.trans h5
  · -- proper
    rintro a x y z (h | h) (h' | h')
    · exact hprop a x y z h h'
    · exact absurd h (hstar_c a x z y h')
    · exact absurd h' (hstar_c a x y z h)
    · rcases h with ⟨rfl, h1, h2⟩ | ⟨rfl, h1, h2⟩ <;> rcases h' with ⟨h3, h4, h5⟩ | ⟨h3, h4, h5⟩
      · exact hginj _ h1 _ h4 (h2.trans h5.symm)
      · exact absurd h4 huN
      · subst h3; exact absurd h1 huN
      · exact h3.symm
  · -- acyclic
    intro a b
    have h0 : c a ⊔ star u N huN g a ⊔ (c b ⊔ star u N huN g b) =
        c a ⊔ c b ⊔ star u N huN g a ⊔ star u N huN g b := by
      ac_rfl
    rw [h0]
    refine acyclic_star (hac a b) (fun z h => h.elim (hiso a z) (hiso b z)) N huN g hginj a b ?_
    intro x hx y hy hxy hxa hyb hreach
    refine (hf2 _ (he x hx) _ (he y hy) (fun h => hxy (hinj x hx y hy h))).2 ?_
    refine ⟨x, hx, y, hy, rfl, rfl, hgk x hx, hgk y hy, hxy, (hf1 _ (he x hx)).2,
      (hf1 _ (he y hy)).2, ?_⟩
    have e1 : (⟨f (e x), hgk x hx⟩ : Fin k) = a := Fin.ext hxa
    have e2 : (⟨f (e y), hgk y hy⟩ : Fin k) = b := Fin.ext hyb
    rw [e1, e2]; exact hreach

  · -- lists
    rintro a x y (h | ⟨rfl, hy, h⟩ | ⟨rfl, hx, h⟩)
    · exact hold _ _ _ h
    · exact hglist y hy a h
    · rw [hL]
      exact hglist x hx a h

end Star
section Topology

/-! ### Independent transversals from fillings of cycles

Chains with coefficients in `ZMod 2` are functions `Finset α → ZMod 2`. -/

open Classical in
/-- The boundary of a chain. -/
noncomputable def bd {α : Type*} [Fintype α] (z : Finset α → ZMod 2) (τ : Finset α) : ZMod 2 :=
  ∑ v ∈ τᶜ, z (insert v τ)

open Classical in
/-- The cone over a chain with apex `a`. -/
noncomputable def cone {α : Type*} (a : α) (z : Finset α → ZMod 2) (σ : Finset α) : ZMod 2 :=
  if a ∈ σ then z (σ.erase a) else 0

variable {α : Type*} [Fintype α]

lemma two_self (x : ZMod 2) : x + x = 0 := CharTwo.add_self_eq_zero x

lemma bd_add (z w : Finset α → ZMod 2) : bd (z + w) = bd z + bd w := by
  funext τ; simp [bd, Finset.sum_add_distrib]

omit [Fintype α] in
lemma cone_add (a : α) (z w : Finset α → ZMod 2) : cone a (z + w) = cone a z + cone a w := by
  funext σ; simp only [cone, Pi.add_apply]; split_ifs <;> simp

lemma bd_cone (a : α) (z : Finset α → ZMod 2) (hz : ∀ σ, a ∈ σ → z σ = 0) :
    bd (cone a z) = z + cone a (bd z) := by
  classical
  funext τ
  by_cases ha : a ∈ τ
  · have h1 : (τ.erase a)ᶜ = insert a τᶜ := by
      ext v; simp only [Finset.mem_compl, Finset.mem_erase, Finset.mem_insert]; tauto
    rw [Pi.add_apply, hz τ ha, zero_add, cone, ite_eq_left ha, bd, bd, h1, Finset.sum_insert (by simpa),
      Finset.insert_erase ha, hz τ ha, zero_add]
    refine Finset.sum_congr rfl fun v hv => ?_
    have hv' : a ≠ v := by rintro rfl; exact (Finset.mem_compl.1 hv) ha
    rw [cone, ite_eq_left (Finset.mem_insert_of_mem ha), Finset.erase_insert_of_ne hv'.symm]
  · rw [Pi.add_apply, cone, ite_eq_right ha, add_zero, bd,
      Finset.sum_eq_single a (fun v _ hv => ?_) (fun h => absurd (Finset.mem_compl.2 ha) h), cone,
      ite_eq_left (Finset.mem_insert_self _ _), Finset.erase_insert ha]
    rw [cone, ite_eq_right]
    rw [Finset.mem_insert]
    rintro (h | h)
    · exact hv h.symm
    · exact ha h

/-- `σ` is an independent set of the graph `E` on the vertex set `X`. -/
def Indp (E : α → α → Prop) (X σ : Finset α) : Prop :=
  σ ⊆ X ∧ ∀ u ∈ σ, ∀ v ∈ σ, u ≠ v → ¬ E u v

/-- `z` is a chain of independent sets with `q` elements. -/
def Chn (E : α → α → Prop) (X : Finset α) (q : ℕ) (z : Finset α → ZMod 2) : Prop :=
  ∀ σ, z σ ≠ 0 → Indp E X σ ∧ σ.card = q

/-- Every cycle of independent sets with fewer than `m` elements is a boundary. -/
def Fil (E : α → α → Prop) (X : Finset α) (m : ℕ) : Prop :=
  ∀ q < m, ∀ z, Chn E X q z → bd z = 0 → ∃ w, Chn E X (q + 1) w ∧ bd w = z

variable {E : α → α → Prop} {X : Finset α} {m : ℕ}

omit [Fintype α] in
lemma Chn.add {q : ℕ} {z w : Finset α → ZMod 2} (hz : Chn E X q z) (hw : Chn E X q w) :
    Chn E X q (z + w) := by
  intro σ h
  by_cases h1 : z σ = 0
  · exact hw σ fun h2 => h (by simp [h1, h2])
  · exact hz σ h1

lemma fil_of_isolated {u : α} (hu : u ∈ X) (h : ∀ v ∈ X, ¬ E u v ∧ ¬ E v u) : Fil E X m := by
  classical
  intro q _ z hz hb
  let z0 : Finset α → ZMod 2 := fun σ => if u ∈ σ then 0 else z σ
  refine ⟨cone u z0, ?_, ?_⟩
  · intro σ hσ
    simp only [cone, z0, Finset.notMem_erase, ite_false] at hσ
    have hu' : u ∈ σ := by by_contra h'; simp [h'] at hσ
    rw [ite_eq_left hu'] at hσ
    obtain ⟨⟨h1, h2⟩, h3⟩ := hz _ hσ
    have hX : σ ⊆ X := by
      intro v hv
      by_cases hvu : v = u
      · rwa [hvu]
      · exact h1 (Finset.mem_erase.2 ⟨hvu, hv⟩)
    refine ⟨⟨hX, fun v hv w hw hvw => ?_⟩, ?_⟩
    · by_cases hvu : v = u
      · rw [hvu]; exact (h w (hX hw)).1
      · by_cases hwu : w = u
        · rw [hwu]; exact (h v (hX hv)).2
        · exact h2 v (Finset.mem_erase.2 ⟨hvu, hv⟩) w (Finset.mem_erase.2 ⟨hwu, hw⟩) hvw
    · rw [← h3, Finset.card_erase_add_one hu']
  · rw [bd_cone u z0 fun σ hσ => by simp [z0, hσ]]
    funext τ
    by_cases hτ : u ∈ τ
    · have h1 : (τ.erase u)ᶜ = insert u τᶜ := by
        ext v; simp only [Finset.mem_compl, Finset.mem_erase, Finset.mem_insert]; tauto
      have h2 := congrFun hb (τ.erase u)
      rw [bd, h1, Finset.sum_insert (by simpa), Finset.insert_erase hτ] at h2
      have h3 : ∀ v ∈ τᶜ, z0 (insert v (τ.erase u)) = z (insert v (τ.erase u)) := by
        intro v hv
        have : u ≠ v := by rintro rfl; exact (Finset.mem_compl.1 hv) hτ
        simp [z0, this]
      simp only [Pi.add_apply, cone, ite_eq_left hτ, bd, h1]
      rw [Finset.sum_insert (by simpa), Finset.insert_erase hτ, Finset.sum_congr rfl h3]
      simp only [z0, ite_eq_left hτ, zero_add]
      rw [← sub_eq_zero, CharTwo.sub_eq_add, add_comm]
      exact h2
    · simp [cone, z0, hτ]

/-- Meshulam's inequality: remove the edge `a b`, or all neighbours of `a` and `b`. -/
lemma fil_of_edge {a b : α} (hsymm : ∀ u v, E u v → E v u) (haX : a ∈ X) (hbX : b ∈ X)
    (hab : a ≠ b) (hE : E a b) {X' : Finset α} (hX' : ∀ v, v ∈ X' ↔ v ∈ X ∧ ¬ E a v ∧ ¬ E b v)
    (h1 : Fil (fun u v => E u v ∧ ¬ (u = a ∧ v = b ∨ u = b ∧ v = a)) X (m + 1))
    (h2 : Fil E X' m) : Fil E X (m + 1) := by
  classical
  intro q hq z hz hb
  obtain ⟨w, hw, hwz⟩ := h1 q hq z
    (fun σ hσ => ⟨⟨(hz σ hσ).1.1, fun u hu v hv huv h => (hz σ hσ).1.2 u hu v hv huv h.1⟩,
      (hz σ hσ).2⟩) hb
  let t : Finset α → ZMod 2 := fun ρ => if a ∈ ρ ∨ b ∈ ρ then 0 else w (insert a (insert b ρ))
  have hta : ∀ ρ, a ∈ ρ → t ρ = 0 := fun ρ h => by simp [t, h]
  have htb : ∀ ρ, b ∈ ρ → t ρ = 0 := fun ρ h => by simp [t, h]
  have haX' : a ∉ X' := fun h => ((hX' a).1 h).2.2 (hsymm _ _ hE)
  have hbX' : b ∉ X' := fun h => ((hX' b).1 h).2.1 hE
  -- `t` is a cycle of independent sets avoiding the neighbours of `a` and `b`
  have htc : ∀ ρ, t ρ ≠ 0 → Indp E X' ρ ∧ ρ.card + 1 = q := by
    intro ρ hρ
    have hρ' : ¬ (a ∈ ρ ∨ b ∈ ρ) := fun h => hρ (by simp [t, h])
    have h3 : t ρ = w (insert a (insert b ρ)) := by simp only [t, ite_eq_right hρ']
    rw [h3] at hρ
    push Not at hρ'
    obtain ⟨⟨h4, h5⟩, h6⟩ := hw _ hρ
    have hmem : ∀ v ∈ ρ, v ∈ insert a (insert b ρ) := fun v hv => by simp [hv]
    refine ⟨⟨fun v hv => (hX' v).2 ⟨h4 (hmem v hv), ?_, ?_⟩, ?_⟩, ?_⟩
    · intro h
      refine h5 a (by simp) v (hmem v hv) (by rintro rfl; exact hρ'.1 hv) ⟨h, ?_⟩
      rintro (h7 | h7)
      · exact hρ'.2 (h7.2 ▸ hv)
      · exact hab h7.1
    · intro h
      refine h5 b (by simp) v (hmem v hv) (by rintro rfl; exact hρ'.2 hv) ⟨h, ?_⟩
      rintro (h7 | h7)
      · exact hab h7.1.symm
      · exact hρ'.1 (h7.2 ▸ hv)
    · intro u hu v hv huv h
      refine h5 u (hmem u hu) v (hmem v hv) huv ⟨h, ?_⟩
      rintro (h7 | h7)
      · exact hρ'.1 (h7.1 ▸ hu)
      · exact hρ'.2 (h7.1 ▸ hu)
    · rw [Finset.card_insert_of_notMem (by simp [hab, hρ'.1]),
        Finset.card_insert_of_notMem hρ'.2] at h6
      omega
  have hbt : bd t = 0 := by
    funext ρ
    by_cases hρ : a ∈ ρ ∨ b ∈ ρ
    · refine Finset.sum_eq_zero fun v _ => ?_
      rcases hρ with h | h
      · exact hta _ (Finset.mem_insert_of_mem h)
      · exact htb _ (Finset.mem_insert_of_mem h)
    have h3 := congrFun hwz (insert a (insert b ρ))
    have h4 : z (insert a (insert b ρ)) = 0 := by
      by_contra h
      exact (hz _ h).1.2 a (by simp) b (by simp) hab hE
    rw [h4] at h3
    push Not at hρ
    have h5 : ρᶜ = insert a (insert b (insert a (insert b ρ))ᶜ) := by
      ext v
      simp only [Finset.mem_compl, Finset.mem_insert]
      by_cases hva : v = a
      · simp [hva, hρ.1]
      · by_cases hvb : v = b
        · simp [hvb, hρ.2]
        · simp [hva, hvb]
    rw [bd, h5, Finset.sum_insert (by simp [hab]), Finset.sum_insert (by simp),
      hta _ (Finset.mem_insert_self _ _), htb _ (Finset.mem_insert_self _ _), zero_add, zero_add]
    refine Eq.trans (Finset.sum_congr rfl fun v hv => ?_) h3
    simp only [Finset.mem_compl, Finset.mem_insert, not_or] at hv
    have h6 : ¬ (a ∈ insert v ρ ∨ b ∈ insert v ρ) := by
      simp only [Finset.mem_insert, not_or]
      exact ⟨⟨fun h => hv.1 h.symm, hρ.1⟩, ⟨fun h => hv.2.1 h.symm, hρ.2⟩⟩
    simp only [t, ite_eq_right h6]
    congr 1
    ext y; simp only [Finset.mem_insert]; tauto
  -- fill it
  obtain ⟨s, hs, hst⟩ : ∃ s, Chn E X' q s ∧ bd s = t := by
    cases q with
    | zero =>
      refine ⟨0, fun σ h => absurd rfl h, ?_⟩
      funext ρ
      have h3 : t ρ = 0 := by
        by_contra h
        have := (htc ρ h).2
        omega
      rw [h3]; simp [bd]
    | succ q => exact h2 q (by omega) t (fun ρ h => ⟨(htc ρ h).1, by have := (htc ρ h).2; omega⟩) hbt
  have hs0 : ∀ v, v ∉ X' → ∀ σ, v ∈ σ → s σ = 0 := by
    intro v hv σ hσ
    by_contra h
    exact hv ((hs σ h).1.1 hσ)
  have hcs : ∀ v ∈ X, v ∉ X' → (∀ y ∈ X', ¬ E v y) → Chn E X (q + 1) (cone v s) := by
    intro v hvX hv hvy σ hσ
    have hvσ : v ∈ σ := by by_contra h; simp [cone, h] at hσ
    rw [cone, ite_eq_left hvσ] at hσ
    obtain ⟨⟨h3, h4⟩, h5⟩ := hs _ hσ
    have h6 : ∀ y ∈ σ, y ≠ v → y ∈ X' := fun y hy hyv => h3 (Finset.mem_erase.2 ⟨hyv, hy⟩)
    refine ⟨⟨fun y hy => ?_, fun y hy y' hy' hyy => ?_⟩, ?_⟩
    · by_cases hyv : y = v
      · rwa [hyv]
      · exact ((hX' y).1 (h6 y hy hyv)).1
    · by_cases hyv : y = v
      · rw [hyv]; exact hvy _ (h6 y' hy' (by rw [← hyv]; exact hyy.symm))
      · by_cases hyv' : y' = v
        · rw [hyv']; exact fun h => hvy _ (h6 y hy hyv) (hsymm _ _ h)
        · exact h4 y (Finset.mem_erase.2 ⟨hyv, hy⟩) y' (Finset.mem_erase.2 ⟨hyv', hy'⟩) hyy
    · rw [← h5, Finset.card_erase_add_one hvσ]
  let w0 : Finset α → ZMod 2 := fun σ => if a ∈ σ ∧ b ∈ σ then 0 else w σ
  have hw0 : w = w0 + cone a (cone b t) := by
    funext σ
    by_cases h : a ∈ σ ∧ b ∈ σ
    · have hb' : b ∈ σ.erase a := Finset.mem_erase.2 ⟨hab.symm, h.2⟩
      have h3 : ¬ (a ∈ (σ.erase a).erase b ∨ b ∈ (σ.erase a).erase b) := by simp
      simp only [Pi.add_apply, w0, ite_eq_left h, cone, ite_eq_left h.1, ite_eq_left hb', t, ite_eq_right h3, zero_add,
        Finset.insert_erase hb', Finset.insert_erase h.1]
    · have : cone a (cone b t) σ = 0 := by
        by_cases ha : a ∈ σ
        · have hb' : b ∉ σ.erase a := fun h' => h ⟨ha, Finset.mem_of_mem_erase h'⟩
          simp only [cone, ite_eq_left ha, ite_eq_right hb']
        · simp only [cone, ite_eq_right ha]
      simp only [Pi.add_apply, w0, ite_eq_right h, this, add_zero]
  have hw0c : Chn E X (q + 1) w0 := by
    intro σ hσ
    have h : ¬ (a ∈ σ ∧ b ∈ σ) := fun h => hσ (by simp [w0, h])
    simp only [w0, ite_eq_right h] at hσ
    obtain ⟨⟨h3, h4⟩, h5⟩ := hw σ hσ
    refine ⟨⟨h3, fun u hu v hv huv hE' => h4 u hu v hv huv ⟨hE', ?_⟩⟩, h5⟩
    rintro (h6 | h6)
    · exact h ⟨h6.1 ▸ hu, h6.2 ▸ hv⟩
    · exact h ⟨h6.2 ▸ hv, h6.1 ▸ hu⟩
  refine ⟨w0 + cone a s + cone b s, (hw0c.add (hcs a haX haX' fun y hy => ((hX' y).1 hy).2.1)).add
    (hcs b hbX hbX' fun y hy => ((hX' y).1 hy).2.2), ?_⟩
  have e1 : bd (cone b t) = t := by
    rw [bd_cone b t htb, hbt]; funext σ; simp [cone]
  have e2 : bd (cone a (cone b t)) = cone b t + cone a t := by
    rw [bd_cone a _ fun σ hσ => ?_, e1]
    by_cases hbσ : b ∈ σ
    · rw [cone, ite_eq_left hbσ]; exact hta _ (Finset.mem_erase.2 ⟨hab, hσ⟩)
    · rw [cone, ite_eq_right hbσ]
  rw [hw0, bd_add, e2] at hwz
  rw [bd_add, bd_add, bd_cone a s (hs0 a haX'), bd_cone b s (hs0 b hbX'), hst, ← hwz]
  funext σ
  simp only [Pi.add_apply]
  have := two_self (s σ)
  linear_combination this

/-- The topological Hall theorem for independent transversals. -/
theorem exists_transversal (p : α → ℕ) (R : Finset ℕ)
    (h : ∀ T ⊆ R, T.Nonempty → ∀ Y : Finset α, (∀ v, v ∈ Y ↔ v ∈ X ∧ p v ∈ T) → Fil E Y T.card) :
    ∃ σ, Indp E X σ ∧ (∀ i ∈ R, ∃ v ∈ σ, p v = i) ∧ σ.card = R.card := by
  classical
  let Y : Finset ℕ → Finset α := fun T => X.filter fun v => p v ∈ T
  have hY : ∀ T v, v ∈ Y T ↔ v ∈ X ∧ p v ∈ T := fun T v => by simp [Y]
  -- compatible chains
  have hc : ∀ n, ∃ c : Finset ℕ → Finset α → ZMod 2, (∀ σ, c ∅ σ = if σ = ∅ then 1 else 0) ∧
      ∀ T ⊆ R, T.card ≤ n → Chn E (Y T) T.card (c T) ∧
        (T.Nonempty → bd (c T) = ∑ i ∈ T, c (T.erase i)) := by
    intro n
    induction n with
    | zero =>
      refine ⟨fun _ σ => if σ = ∅ then 1 else 0, fun σ => rfl, fun T _ hT => ?_⟩
      obtain rfl := Finset.card_eq_zero.1 (Nat.le_zero.1 hT)
      refine ⟨fun σ hσ => ?_, fun h => absurd h (by simp)⟩
      have : σ = ∅ := by by_contra h; simp [h] at hσ
      subst this
      exact ⟨⟨by simp, by simp⟩, rfl⟩
    | succ n ih =>
      obtain ⟨c, h0, hc⟩ := ih
      have key : ∀ T, ∃ w : Finset α → ZMod 2, T ⊆ R → T.card = n + 1 →
          Chn E (Y T) T.card w ∧ bd w = ∑ i ∈ T, c (T.erase i) := by
        intro T
        by_cases hT : T ⊆ R ∧ T.card = n + 1
        swap
        · exact ⟨0, fun h1 h2 => absurd ⟨h1, h2⟩ hT⟩
        have hne : T.Nonempty := Finset.card_pos.1 (by omega)
        have hsub : ∀ i ∈ T, T.erase i ⊆ R ∧ (T.erase i).card = n := fun i hi =>
          ⟨(Finset.erase_subset _ _).trans hT.1, by rw [Finset.card_erase_of_mem hi]; omega⟩
        obtain ⟨w, h1, h2⟩ := h T hT.1 hne (Y T) (hY T) n (by omega)
          (∑ i ∈ T, c (T.erase i)) (by
            intro σ hσ
            rw [Finset.sum_apply] at hσ
            obtain ⟨i, hi, h3⟩ := Finset.exists_ne_zero_of_sum_ne_zero hσ
            obtain ⟨⟨h4, h5⟩, h6⟩ := (hc _ (hsub i hi).1 (hsub i hi).2.le).1 σ h3
            refine ⟨⟨fun v hv => ?_, h5⟩, by rw [h6]; exact (hsub i hi).2⟩
            have := (hY _ v).1 (h4 hv)
            exact (hY _ v).2 ⟨this.1, Finset.mem_of_mem_erase this.2⟩) (by
            have hlin : ∀ A : Finset ℕ, bd (∑ i ∈ A, c (T.erase i)) =
                ∑ i ∈ A, bd (c (T.erase i)) := by
              intro A
              induction A using Finset.induction_on with
              | empty => funext τ; simp [bd]
              | insert i A hi ihA => rw [Finset.sum_insert hi, Finset.sum_insert hi, bd_add, ihA]
            rw [hlin]
            cases n with
            | zero =>
              obtain ⟨i, rfl⟩ := Finset.card_eq_one.1 hT.2
              rw [Finset.sum_singleton]
              have : ({i} : Finset ℕ).erase i = ∅ := by simp
              rw [this]
              funext τ
              refine Finset.sum_eq_zero fun v _ => ?_
              rw [h0, ite_eq_right (Finset.insert_nonempty v τ).ne_empty]
            | succ n =>
              have h3 : ∀ i ∈ T, bd (c (T.erase i)) =
                  ∑ j ∈ T, if i = j then 0 else c ((T.erase i).erase j) := by
                intro i hi
                rw [(hc _ (hsub i hi).1 (hsub i hi).2.le).2
                  (Finset.card_pos.1 (by rw [(hsub i hi).2]; omega)), ← Finset.add_sum_erase T _ hi,
                  ite_eq_left rfl, zero_add]
                refine Finset.sum_congr rfl fun j hj => ?_
                rw [ite_eq_right (Finset.ne_of_mem_erase hj).symm]
              rw [Finset.sum_congr rfl h3]
              funext τ
              simp only [Finset.sum_apply, Pi.zero_apply, ← Finset.sum_product']
              refine Finset.sum_involution (fun q _ => (q.2, q.1)) ?_ ?_ ?_ ?_
              · intro q _
                by_cases hq : q.1 = q.2
                · simp [hq]
                · rw [ite_eq_right hq, ite_eq_right fun h => hq h.symm, Finset.erase_right_comm]
                  exact two_self _
              · intro q _ hq hq'
                apply hq
                have : q.1 = q.2 := (congrArg Prod.fst hq').symm
                simp [this]
              · intro q hq
                rw [Finset.mem_product] at hq ⊢
                exact ⟨hq.2, hq.1⟩
              · intro q _; rfl)
        exact ⟨w, fun _ _ => ⟨by rw [hT.2]; exact h1, h2⟩⟩
      choose w hw using key
      refine ⟨fun T => if T.card = n + 1 then w T else c T, fun σ => by simp [h0], ?_⟩
      intro T hT hTn
      have hers : ∀ i ∈ T, (if (T.erase i).card = n + 1 then w (T.erase i) else c (T.erase i)) =
          c (T.erase i) := fun i hi => by
        rw [ite_eq_right]; rw [Finset.card_erase_of_mem hi]
        have := Finset.card_pos.2 ⟨i, hi⟩
        omega
      by_cases hTc : T.card = n + 1
      · simp only [ite_eq_left hTc]
        obtain ⟨h1, h2⟩ := hw T hT hTc
        exact ⟨h1, fun _ => by rw [h2, Finset.sum_congr rfl hers]⟩
      · simp only [ite_eq_right hTc]
        obtain ⟨h1, h2⟩ := hc T hT (by omega)
        exact ⟨h1, fun h3 => by rw [h2 h3, Finset.sum_congr rfl hers]⟩
  obtain ⟨c, h0, hc⟩ := hc R.card
  -- the number of transversals in the chain is odd
  have hodd : ∀ n, ∀ T ⊆ R, T.card = n →
      ∑ σ : Finset α, (if σ.image p = T then c T σ else 0) = 1 := by
    intro n
    induction n with
    | zero =>
      intro T _ hT
      obtain rfl := Finset.card_eq_zero.1 hT
      rw [Finset.sum_eq_single ∅ (fun σ _ hσ => ?_) (fun h => absurd (Finset.mem_univ _) h)]
      · simp [h0]
      · simp [hσ]
    | succ n ih =>
      intro T hTR hT
      obtain ⟨i, hi⟩ : T.Nonempty := Finset.card_pos.1 (by omega)
      have hersc : (T.erase i).card = n := by rw [Finset.card_erase_of_mem hi]; omega
      have h1 := ih (T.erase i) ((Finset.erase_subset _ _).trans hTR) hersc
      obtain ⟨hch, hbd⟩ := hc T hTR (Finset.card_le_card hTR)
      have hbd := hbd ⟨i, hi⟩
      -- count the faces of the boundary with colour set `T.erase i`
      have h2 : ∑ τ : Finset α, (if τ.image p = T.erase i then bd (c T) τ else 0) = 1 := by
        rw [← h1]
        refine Finset.sum_congr rfl fun τ _ => ?_
        by_cases hτ : τ.image p = T.erase i
        swap
        · rw [ite_eq_right hτ, ite_eq_right hτ]
        rw [ite_eq_left hτ, ite_eq_left hτ, hbd, Finset.sum_apply]
        refine Finset.sum_eq_single i (fun j hj hji => ?_) (fun h => absurd hi h)
        by_contra hne
        obtain ⟨⟨h3, _⟩, _⟩ := (hc (T.erase j) ((Finset.erase_subset _ _).trans hTR)
          (Finset.card_le_card ((Finset.erase_subset _ _).trans hTR))).1 τ hne
        have h4 : j ∈ τ.image p := by rw [hτ]; exact Finset.mem_erase.2 ⟨hji, hj⟩
        obtain ⟨v, hv, h5⟩ := Finset.mem_image.1 h4
        have := ((hY _ v).1 (h3 hv)).2
        rw [h5] at this
        exact absurd this (by simp)
      have h3 : ∑ τ : Finset α, (if τ.image p = T.erase i then bd (c T) τ else 0) =
          ∑ σ : Finset α, ∑ v ∈ σ, if (σ.erase v).image p = T.erase i then c T σ else 0 := by
        have h4 : ∀ τ : Finset α, (if τ.image p = T.erase i then bd (c T) τ else 0) =
            ∑ v ∈ τᶜ, if τ.image p = T.erase i then c T (insert v τ) else 0 := by
          intro τ; split_ifs <;> simp [bd]
        rw [Finset.sum_congr rfl fun τ _ => h4 τ, Finset.sum_sigma', Finset.sum_sigma']
        refine Finset.sum_bij' (fun q _ => ⟨insert q.2 q.1, q.2⟩) (fun q _ => ⟨q.1.erase q.2, q.2⟩)
          ?_ ?_ ?_ ?_ ?_
        · intro q _; simp
        · intro q _; simp
        · intro q hq
          simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_compl, true_and] at hq
          simp [Finset.erase_insert hq]
        · intro q hq
          simp only [Finset.mem_sigma, Finset.mem_univ, true_and] at hq
          simp [Finset.insert_erase hq]
        · intro q hq
          simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_compl, true_and] at hq
          simp [Finset.erase_insert hq]
      rw [← h2, h3]
      refine Finset.sum_congr rfl fun σ _ => ?_
      by_cases hσ : c T σ = 0
      · simp [hσ]
      obtain ⟨⟨h4, _⟩, h5⟩ := hch σ hσ
      have himg : ∀ v ∈ σ, p v ∈ T := fun v hv => ((hY _ v).1 (h4 hv)).2
      have hinj : ∀ v ∈ σ, (σ.erase v).image p = T.erase i → ∀ y ∈ σ, ∀ y' ∈ σ, y ≠ v → y' ≠ v →
          p y = p y' → y = y' := by
        intro v hv h6 y hy y' hy' hyv hyv' hyy
        have h7 : ((σ.erase v).image p).card = (σ.erase v).card := by
          rw [h6, hersc, Finset.card_erase_of_mem hv, h5, hT]; rfl
        exact Finset.card_image_iff.1 h7 (by simpa using ⟨hy, hyv⟩) (by simpa using ⟨hy', hyv'⟩) hyy
      by_cases hr : σ.image p = T
      · rw [ite_eq_left hr]
        have hinj' : ∀ y ∈ σ, ∀ y' ∈ σ, p y = p y' → y = y' := by
          have h7 : (σ.image p).card = σ.card := by rw [hr, h5]
          intro y hy y' hy' hyy
          exact Finset.card_image_iff.1 h7 (by simpa using hy) (by simpa using hy') hyy
        obtain ⟨v, hv, hvi⟩ := Finset.mem_image.1 (by rw [hr]; exact hi : i ∈ σ.image p)
        symm
        rw [Finset.sum_eq_single v (fun y hy hyv => ?_) (fun h => absurd hv h), ite_eq_left]
        · ext j
          simp only [Finset.mem_image, Finset.mem_erase, ← hr]
          constructor
          · rintro ⟨y, ⟨hyv, hy⟩, rfl⟩
            exact ⟨fun h => hyv (hinj' y hy v hv (h.trans hvi.symm)), y, hy, rfl⟩
          · rintro ⟨hji, y, hy, rfl⟩
            exact ⟨y, ⟨by rintro rfl; exact hji hvi, hy⟩, rfl⟩
        · rw [ite_eq_right]
          intro h6
          have : i ∈ (σ.erase y).image p :=
            Finset.mem_image.2 ⟨v, Finset.mem_erase.2 ⟨fun h => hyv h.symm, hv⟩, hvi⟩
          rw [h6] at this
          exact absurd this (by simp)
      · rw [ite_eq_right hr]
        symm
        by_cases hex : ∃ v ∈ σ, (σ.erase v).image p = T.erase i
        swap
        · push Not at hex
          exact Finset.sum_eq_zero fun v hv => ite_eq_right (hex v hv)
        obtain ⟨v, hv, h6⟩ := hex
        have hvi : p v ≠ i := by
          intro hvi
          apply hr
          rw [← Finset.insert_erase hv, Finset.image_insert, h6, hvi, Finset.insert_erase hi]
        obtain ⟨y, hy, hyv⟩ := Finset.mem_image.1
          (by rw [h6]; exact Finset.mem_erase.2 ⟨hvi, himg v hv⟩ : p v ∈ (σ.erase v).image p)
        obtain ⟨hyne, hyσ⟩ := Finset.mem_erase.1 hy
        have h7 : (σ.erase y).image p = T.erase i := by
          rw [← h6]
          ext j
          simp only [Finset.mem_image, Finset.mem_erase]
          constructor
          · rintro ⟨u, ⟨huy, hu⟩, rfl⟩
            by_cases huv : u = v
            · exact ⟨y, ⟨hyne, hyσ⟩, by rw [huv, hyv]⟩
            · exact ⟨u, ⟨huv, hu⟩, rfl⟩
          · rintro ⟨u, ⟨huv, hu⟩, rfl⟩
            by_cases huy : u = y
            · exact ⟨v, ⟨hyne.symm, hv⟩, by rw [huy, hyv]⟩
            · exact ⟨u, ⟨huy, hu⟩, rfl⟩
        rw [← Finset.add_sum_erase σ _ hv, ite_eq_left h6, ← Finset.add_sum_erase _ _ hy, ite_eq_left h7,
          Finset.sum_eq_zero, add_zero, two_self]
        intro u hu
        rw [Finset.mem_erase, Finset.mem_erase] at hu
        rw [ite_eq_right]
        intro h8
        exact hyne (hinj u hu.2.2 h8 y hyσ v hv hu.1.symm hu.2.1.symm hyv)
  have h1 := hodd R.card R subset_rfl rfl
  obtain ⟨σ, _, h2⟩ := Finset.exists_ne_zero_of_sum_ne_zero (h1.trans_ne one_ne_zero)
  have hσ : σ.image p = R := by by_contra h; simp [h] at h2
  rw [ite_eq_left hσ] at h2
  obtain ⟨⟨h3, h4⟩, h5⟩ := (hc R subset_rfl le_rfl).1 σ h2
  refine ⟨σ, ⟨fun v hv => ((hY _ v).1 (h3 hv)).1, h4⟩, fun i hi => ?_, h5⟩
  rw [← hσ] at hi
  exact Finset.mem_image.1 hi

end Topology

section General

/-! ### A linear bound for every maximum degree -/

/-- In each nonempty subgraph without isolated vertices, require an edge whose
combined neighbourhood has weight at most B. Total weight greater than (m−1)B then
suffices for the filling property at level m. -/
lemma fil_of_count {α : Type*} [Fintype α] (E : α → α → Prop) (hne : ∀ u v, E u v → u ≠ v)
    (Y : Finset α) (B : ℕ) (wt : α → ℕ)
    (H : ∀ (E' : α → α → Prop) (X : Finset α), (∀ u v, E' u v → E u v) →
      (∀ u v, E' u v → E' v u) → X ⊆ Y → X.Nonempty → (∀ a ∈ X, ∃ b ∈ X, E' a b) →
      ∃ a ∈ X, ∃ b ∈ X, E' a b ∧
        ∀ s ⊆ X, (∀ v ∈ s, E' a v ∨ E' b v) → (∑ v ∈ s, wt v) ≤ B) :
    ∀ (m n : ℕ) (E' : α → α → Prop) (X : Finset α), (∀ u v, E' u v → E u v) →
      (∀ u v, E' u v → E' v u) → X ⊆ Y → (m - 1) * B < ∑ v ∈ X, wt v →
      (∃ s : Finset (α × α), s.card ≤ n ∧ ∀ u ∈ X, ∀ v ∈ X, E' u v → (u, v) ∈ s) → Fil E' X m := by
  classical
  intro m
  induction m with
  | zero => intro n E' X _ _ _ _ _ q hq; exact absurd hq (Nat.not_lt_zero q)
  | succ m ihm =>
    intro n
    induction n with
    | zero =>
      intro E' X _ _ _ hX ⟨s, hs, hsE⟩
      have hneX : X.Nonempty := by
        by_contra! h
        simp [h] at hX
      obtain ⟨u, hu⟩ := hneX
      have hs : s = ∅ := Finset.card_eq_zero.1 (Nat.le_zero.1 hs)
      refine fil_of_isolated hu fun v hv => ⟨fun h => ?_, fun h => ?_⟩
      · have := hsE u hu v hv h; simp [hs] at this
      · have := hsE v hv u hu h; simp [hs] at this
    | succ n ihn =>
      intro E' X hE' hsy hXY hX ⟨s, hs, hsE⟩
      have hneX : X.Nonempty := by
        by_contra! h
        simp [h] at hX
      by_cases hex : ∀ u ∈ X, ∃ v ∈ X, E' u v
      swap
      · push Not at hex
        obtain ⟨u, hu, hi⟩ := hex
        exact fil_of_isolated hu fun v hv => ⟨hi v hv, fun h => hi v hv (hsy _ _ h)⟩
      obtain ⟨a, ha, b, hb, hab, hB⟩ := H E' X hE' hsy hXY hneX hex
      refine fil_of_edge hsy ha hb (hne _ _ (hE' _ _ hab)) hab
        (X' := X.filter fun v => ¬ E' a v ∧ ¬ E' b v) (fun v => by simp) ?_ ?_
      · -- the edge is deleted
        refine ihn _ X (fun u v h => hE' _ _ h.1) (fun u v h => ⟨hsy _ _ h.1, fun h' => h.2 ?_⟩) hXY
          hX ⟨s.erase (a, b), ?_, ?_⟩
        · rcases h' with h' | h'
          · exact Or.inr ⟨h'.2, h'.1⟩
          · exact Or.inl ⟨h'.2, h'.1⟩
        · rw [Finset.card_erase_of_mem (hsE a ha b hb hab)]; omega
        · intro u hu v hv h
          refine Finset.mem_erase.2 ⟨fun h' => h.2 (Or.inl ?_), hsE u hu v hv h.1⟩
          exact ⟨congrArg Prod.fst h', congrArg Prod.snd h'⟩
      · -- the edge is exploded
        cases m with
        | zero => intro q hq; exact absurd hq (Nat.not_lt_zero q)
        | succ m =>
          refine ihm s.card E' _ hE' hsy ((Finset.filter_subset _ _).trans hXY) ?_
            ⟨s, le_rfl, fun u hu v hv h => hsE u (Finset.mem_of_mem_filter u hu) v
              (Finset.mem_of_mem_filter v hv) h⟩
          have h2 := Finset.sum_filter_add_sum_filter_not X (fun v => ¬ E' a v ∧ ¬ E' b v) wt
          have h3 := hB (X.filter fun v => ¬ (¬ E' a v ∧ ¬ E' b v)) (Finset.filter_subset _ _) (by
              intro w hw
              have := (Finset.mem_filter.1 hw).2
              rwa [not_and_or, not_not, not_not] at this)
          simp only [Nat.add_sub_cancel] at hX ⊢
          rw [Nat.succ_mul] at hX
          omega

open scoped Classical in
/-- The total number of directed conflicts is at most d² per selected row.
Group them first by starting row, then by the colour at the other end. -/
lemma total_conf {d k : ℕ} (S : Sys (d+1) d k) (T : Finset ℕ)
    (Y : Finset (Fin (d+1) × Fin k)) (hYT : ∀ v ∈ Y, (v.1 : ℕ) ∈ T) :
    (∑ u ∈ Y, (Y.filter (fun v => S.conf u.1 u.2 v.1 v.2)).card) ≤ T.card * (d*d) := by
  classical
  let α := Fin (d+1) × Fin k
  let β := Σ _ : α, α
  let P : Finset β := Y.sigma fun u => Y.filter (fun v => S.conf u.1 u.2 v.1 v.2)
  have hP : ∀ p ∈ P, p.1 ∈ Y ∧ S.conf p.1.1 p.1.2 p.2.1 p.2.2 := by
    intro p hp
    exact ⟨(Finset.mem_sigma.1 hp).1, (Finset.mem_filter.1 (Finset.mem_sigma.1 hp).2).2⟩
  rw [← Finset.card_sigma]
  change P.card ≤ _
  rw [Finset.card_eq_sum_card_fiberwise (f := fun p : β => (p.1.1 : ℕ)) (t := T)
    (fun p hp => hYT _ (hP _ hp).1), ← smul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_le_sum fun i _ => ?_
  let R := P.filter fun p => (p.1.1 : ℕ) = i
  let Q := R.image fun p => (p.2.2 : ℕ)
  have hQ : Q.card ≤ d := by
    by_cases h : i < d+1
    · apply S.card i h
      intro y hy
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hy
      obtain ⟨hp, hi⟩ := Finset.mem_filter.1 hp
      exact ⟨p.2.2.2, hi ▸ S.mem _ _ _ _ (hP _ hp).2⟩
    · have hr : R = ∅ := Finset.eq_empty_iff_forall_notMem.2 fun p hp =>
        h (((Finset.mem_filter.1 hp).2 : (p.1.1 : ℕ) = i) ▸ p.1.1.2)
      simp [Q, hr]
  refine le_trans ?_ (Nat.mul_le_mul_right d hQ)
  change R.card ≤ Q.card * d
  rw [Finset.card_eq_sum_card_fiberwise (f := fun p : β => (p.2.2 : ℕ)) (t := Q)
    (fun p hp => Finset.mem_image_of_mem _ hp), ← smul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_le_sum fun y _ => ?_
  let F := R.filter fun p => (p.2.2 : ℕ) = y
  have hF : ∀ p ∈ F, (p.1.1 : ℕ) = i ∧ (p.2.2 : ℕ) = y ∧ S.conf i p.1.2 p.2.1 y := by
    intro p hp
    obtain ⟨hp, hy⟩ := Finset.mem_filter.1 hp
    obtain ⟨hp, hi⟩ := Finset.mem_filter.1 hp
    exact ⟨hi, hy, hi ▸ hy ▸ (hP _ hp).2⟩
  have hinj : Set.InjOn (fun p : β => (p.1.2 : ℕ)) F := by
    rintro ⟨u,v⟩ hp ⟨w,z⟩ hq hx
    obtain ⟨hi,hy,h⟩ := hF _ hp
    obtain ⟨hi',hy',h'⟩ := hF _ hq
    have hu : u = w := Prod.ext (Fin.ext (hi.trans hi'.symm)) (Fin.ext hx)
    subst w
    have hv : v = z := Prod.ext (Fin.ext (S.uniq _ _ _ _ _ h h')) (Fin.ext (hy.trans hy'.symm))
    subst z
    rfl
  change F.card ≤ d
  rw [← Finset.card_image_of_injOn hinj]
  apply S.capacity i y
  intro x hx
  obtain ⟨p,hp,rfl⟩ := Finset.mem_image.1 hx
  exact ⟨p.2.1,(hF _ hp).2.2⟩

/-- The neighbourhood removed by a single edge costs at most W(2d+1),
where W = 5(d+1). The worst column width z is constrained by the
minimum conflict count a over the remaining vertices. -/
lemma removal_bound {a z d : ℕ} (hd : 0 < d) (ha : a ≤ d)
    (hz : z * (a + d) ≤ (d + 1) * d) :
    (5 * (d + 1) - a) * (z + a + d) ≤ 5 * (d + 1) * (2 * d + 1) := by
  apply Nat.le_of_mul_le_mul_right _ (show 0 < a+d by omega)
  rw [Nat.mul_assoc]
  have hb : (z + a + d) * (a+d) ≤ (d+1)*d + (a+d)*(a+d) := by
    rw [Nat.add_assoc, Nat.add_mul z]
    exact Nat.add_le_add_right hz _
  apply (Nat.mul_le_mul_left _ hb).trans
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le ha
  rw [show 5 * (a + t + 1) - a = 4*a + 5*t + 5 by omega]
  exact le_trans (Nat.le_add_right _ (a*t*(a+2*t) + a*(a+6*t+5))) (le_of_eq (by ring))

/-- Each selected row contributes enough weight, even after charging d²
for all its possible conflicts. -/
lemma budget {d n D : ℕ} (hd : 0 < d) (hn : 0 < n) (ht : n ≤ d + 1)
    (hD : D = 11*d / 5) :
    (n-1) * (5 * (d+1) * (2*d+1)) + n * (d*d) < n * D * (5 * (d+1)) := by
  have h : 11*d+1 ≤ 5*D+5 := by omega
  obtain ⟨t,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  rw [Nat.succ_sub_one]
  by_cases hsmall : d ≤ 2
  · interval_cases d <;> norm_num at hD <;> subst D <;> simp only [Nat.succ_eq_add_one] at * <;> omega
  have hl := Nat.mul_le_mul_left ((t+1)*(d+1)) h
  have ht' := Nat.mul_le_mul_right (8*d+9) (show t+1 ≤ d+1 from ht)
  have hp : 2*d+4 < 2*d*d := by nlinarith
  simp only [Nat.succ_eq_add_one]
  nlinarith only [hl, ht', hp]


/-- Lists of d + ⌊11d/5⌋ colours suffice for the bounded conflict system. -/
theorem starExt_weighted {d k : ℕ} (hd : 0 < d) :
    StarExt (d + 1) d k (11*d / 5) := by
  let D := 11*d / 5
  classical
  intro S L hsize
  have hA : ∀ i : Fin (d + 1), ∃ A : Finset (Fin k), A.card = D ∧
      (∀ x ∈ A, ¬ S.M i x) ∧ A ⊆ L i := by
    intro i
    have h1 := S.card i i.2 (((L i).filter fun x : Fin k => S.M i x).map Fin.valEmbedding)
      (by
        intro x hx
        obtain ⟨y, hy, rfl⟩ := Finset.mem_map.1 hx
        exact ⟨y.2, (Finset.mem_filter.1 hy).2⟩)
    rw [Finset.card_map] at h1
    have h2 := Finset.card_filter_add_card_filter_not (s := L i) (p := fun x : Fin k => S.M i x)
    have h3 := hsize i
    obtain ⟨A, hA1, hA2⟩ := Finset.exists_subset_card_eq
      (s := (L i).filter fun x : Fin k => ¬ S.M i x) (n := D) (by omega)
    exact ⟨A, hA2, fun x hx => (Finset.mem_filter.1 (hA1 hx)).2,
      hA1.trans (Finset.filter_subset _ _)⟩
  choose A hA1 hA2 hA3 using hA
  let α := Fin (d + 1) × Fin k
  let X : Finset α := Finset.univ.filter fun v => v.2 ∈ A v.1
  have hX : ∀ v : α, v ∈ X ↔ v.2 ∈ A v.1 := fun v => by simp [X]
  let C : α → α → Prop := fun u v => S.conf u.1 u.2 v.1 v.2
  let E : α → α → Prop := fun u v => u ≠ v ∧ (u.2 = v.2 ∨ C u v)
  have hCs : ∀ u v, C u v → C v u := fun u v h => S.symm _ _ _ _ h
  have key := exists_transversal (E := E) (X := X) (fun v => (v.1 : ℕ)) (Finset.range (d + 1)) ?_
  · -- a transversal is a colouring
    obtain ⟨σ, ⟨h1, h2⟩, h3, h4⟩ := key
    have h3' : ∀ i : Fin (d + 1), ∃ x : Fin k, (i, x) ∈ σ := by
      intro i
      obtain ⟨v, hv, hvi⟩ := h3 i (Finset.mem_range.2 i.2)
      have : v = (i, v.2) := Prod.ext (Fin.ext hvi) rfl
      exact ⟨v.2, this ▸ hv⟩
    choose f hf using h3'
    have hf' : ∀ i (hi : i < d + 1), (fun i => if hi : i < d + 1 then (f ⟨i, hi⟩ : ℕ) else 0) i =
        f ⟨i, hi⟩ := fun i hi => by simp [hi]
    refine ⟨fun i => if hi : i < d + 1 then (f ⟨i, hi⟩ : ℕ) else 0, fun i hi => ?_,
      ?_, fun i hi j hj hij => ?_⟩
    · rw [hf' i hi]
      exact ⟨(f ⟨i, hi⟩).2, hA2 _ _ ((hX _).1 (h1 (hf ⟨i, hi⟩)))⟩
    · intro i hi a heq
      rw [hf' i hi] at heq
      rw [← (show f ⟨i,hi⟩ = a from Fin.ext heq)]
      exact hA3 _ ((hX _).1 (h1 (hf ⟨i,hi⟩)))
    · rw [hf' i hi, hf' j hj]
      have hne : ((⟨i, hi⟩, f ⟨i, hi⟩) : α) ≠ (⟨j, hj⟩, f ⟨j, hj⟩) := fun h =>
        hij (congrArg Fin.val (congrArg Prod.fst h))
      have h5 := h2 _ (hf ⟨i, hi⟩) _ (hf ⟨j, hj⟩) hne
      exact ⟨fun h => h5 ⟨hne, Or.inl (Fin.ext h)⟩, fun h => h5 ⟨hne, Or.inr h⟩⟩
  -- the counting argument
  intro T hT hTne Y hY
  have hT0 : 0 < T.card := Finset.card_pos.2 hTne
  have hTd : T.card ≤ d + 1 := by simpa using Finset.card_le_card hT
  have hY' : ∀ v : α, v ∈ Y ↔ v.2 ∈ A v.1 ∧ (v.1 : ℕ) ∈ T := fun v => by rw [hY, hX]
  have hTfin : ∀ i ∈ T, i < d + 1 := fun i hi => Finset.mem_range.1 (hT hi)
  -- a set of rows contains `D` vertices per row
  have hrow : ∀ (U : Finset ℕ) (s : Finset α), U ⊆ T → (∀ v, v ∈ s ↔ v ∈ Y ∧ (v.1 : ℕ) ∈ U) →
      s.card = U.card * D := by
    intro U s hU hs
    rw [Finset.card_eq_sum_card_fiberwise (f := fun v : α => (v.1 : ℕ)) (t := U)
      (fun v hv => ((hs v).1 hv).2), Finset.sum_const_nat (m := D)]
    intro i hi
    have hi' := hTfin i (hU hi)
    have : (s.filter fun v => (v.1 : ℕ) = i) = (A ⟨i, hi'⟩).map
        ⟨fun x => ((⟨i, hi'⟩, x) : α), fun x y h => congrArg Prod.snd h⟩ := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_map, hs, hY']
      constructor
      · rintro ⟨⟨⟨h1, _⟩, _⟩, h2⟩
        have h3 : v.1 = ⟨i, hi'⟩ := Fin.ext h2
        exact ⟨v.2, h3 ▸ h1, Prod.ext h3.symm rfl⟩
      · rintro ⟨x, hx, rfl⟩
        exact ⟨⟨⟨hx, hU hi⟩, hi⟩, rfl⟩
    rw [this, Finset.card_map, hA1]
  have hYc : Y.card = T.card * D := hrow T Y subset_rfl fun v => by
    rw [hY']; tauto
  -- conflicts of one vertex
  have hC1 : ∀ u : α, ∀ s ⊆ Y, (∀ v ∈ s, C u v) → s.card ≤ d := by
    intro u s _ hs
    have hinj : Set.InjOn (fun v : α => (v.2 : ℕ)) s := by
      intro v hv w hw hvw
      have h1 := hs v hv
      have h2 := hs w hw
      have h3 : v.2 = w.2 := Fin.ext hvw
      simp only [C, ← h3] at h1 h2
      exact Prod.ext (Fin.ext (S.uniq _ _ _ _ _ h1 h2)) h3
    rw [← Finset.card_image_of_injOn hinj]
    refine S.card u.1 u.1.2 _ fun x hx => ?_
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hx
    exact ⟨v.2.2, S.mem _ _ _ _ (hs v hv)⟩
  let c : α → ℕ := fun u => (Y.filter fun v => C u v).card
  let W := 5 * (d+1)
  let wt : α → ℕ := fun u => W - c u
  let B := W * (2*d+1)
  have hc : ∀ u, c u ≤ d := fun u =>
    hC1 u _ (Finset.filter_subset _ _) fun v hv => (Finset.mem_filter.1 hv).2
  refine fil_of_count E (fun _ _ h => h.1) Y B wt ?_ T.card (Finset.univ.card) E Y
    (fun _ _ h => h) (fun _ _ h => ⟨h.1.symm, h.2.imp Eq.symm (hCs _ _)⟩) subset_rfl ?_
    ⟨Finset.univ, le_rfl, fun _ _ _ _ _ => Finset.mem_univ _⟩
  · intro E' X' hE' _hsy hXY hneX hex
    -- Take a minimum of the original conflict counts on the remaining vertices.
    obtain ⟨a, ha, hamin⟩ := Finset.exists_min_image X' c hneX
    -- If possible, take a repeat at a. Then all repeat neighbours of
    -- either endpoint are in the single column of b.
    have pick : ∃ b ∈ X', E' a b ∧ ∀ v ∈ X', E' a v → a.2 = v.2 → v.2 = b.2 := by
      by_cases h : ∃ b ∈ X', E' a b ∧ a.2 = b.2
      · obtain ⟨b,hb,hab,e⟩ := h
        exact ⟨b,hb,hab,fun _ _ _ e' => e'.symm.trans e⟩
      · obtain ⟨b,hb,hab⟩ := hex a ha
        exact ⟨b,hb,hab,fun v hv h' e => False.elim (h ⟨v,hv,h',e⟩)⟩
    obtain ⟨b,hb,hab,hpick⟩ := pick
    refine ⟨a,ha,b,hb,hab,fun s hs hsE => ?_⟩
    let x := b.2
    let Z : Finset α := X'.filter fun v => v.2 = x
    have hZ : ∀ v, v ∈ Z ↔ v ∈ X' ∧ v.2 = x := fun v => Finset.mem_filter
    have h1 : s ⊆ Z ∪ (Y.filter fun v => C a v) ∪ Y.filter fun v => C b v := by
      intro v hv
      have hvY := hXY (hs hv)
      rcases hsE v hv with h2 | h2
      · rcases (hE' _ _ h2).2 with h3 | h3
        · exact Finset.mem_union_left _ (Finset.mem_union_left _
            ((hZ v).2 ⟨hs hv, hpick v (hs hv) h2 h3⟩))
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hvY, h3⟩))
      · rcases (hE' _ _ h2).2 with h3 | h3
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ ((hZ v).2 ⟨hs hv,h3.symm⟩))
        · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hvY, h3⟩)
    have h2 := (Finset.card_le_card h1).trans (Finset.card_union_le _ _)
    have h3 := Finset.card_union_le Z (Y.filter fun v => C a v)

    -- the selected rows not represented in Z
    let U : Finset ℕ := T.filter fun i => ∀ v ∈ Z, (v.1 : ℕ) ≠ i
    have hZinj : Set.InjOn (fun v : α => (v.1 : ℕ)) Z := fun v hv w hw h =>
      Prod.ext (Fin.ext h) (((hZ v).1 hv).2.trans ((hZ w).1 hw).2.symm)
    have hZU : Z.card + U.card = T.card := by
      rw [← Finset.card_image_of_injOn hZinj, ← Finset.card_union_of_disjoint]
      · congr 1
        ext i
        simp only [U, Finset.mem_union, Finset.mem_image, Finset.mem_filter]
        constructor
        · rintro (⟨v, hv, rfl⟩ | h)
          · exact ((hY' v).1 (hXY ((hZ v).1 hv).1)).2
          · exact h.1
        · intro hi
          by_cases h : ∃ v ∈ Z, (v.1 : ℕ) = i
          · exact Or.inl h
          · push Not at h; exact Or.inr ⟨hi, h⟩
      · rw [Finset.disjoint_left]
        intro i hi hi'
        obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hi
        exact (Finset.mem_filter.1 hi').2 v hv rfl
    -- The conflict neighbourhoods in Y of members of Z are disjoint and lie in U.
    let L := Z.biUnion fun u => Y.filter fun v => C u v
    have h4 : Z.card * c a ≤ U.card * d := by
      calc Z.card * c a = ∑ _v ∈ Z, c a := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ ∑ v ∈ Z, c v := Finset.sum_le_sum fun v hv => hamin v ((hZ _).1 hv).1
        _ = (Z.biUnion fun u => Y.filter fun v => C u v).card := by
            rw [Finset.card_biUnion]
            intro u hu u' hu' hne
            rw [Function.onFun, Finset.disjoint_left]
            intro v hv hv'
            have e1 := hCs _ _ (Finset.mem_filter.1 hv).2
            have e2 := hCs _ _ (Finset.mem_filter.1 hv').2
            have e3 : u.2 = u'.2 := ((hZ u).1 hu).2.trans ((hZ u').1 hu').2.symm
            simp only [C, ← e3] at e1 e2
            exact hne (Prod.ext (Fin.ext (S.uniq _ _ _ _ _ e1 e2)) e3)
        _ ≤ U.card * d := by
            change L.card ≤ _
            have outside : ∀ v ∈ L, (v.1 : ℕ) ∈ U := by
              intro v hv
              obtain ⟨u, hu, hv⟩ := Finset.mem_biUnion.1 hv
              obtain ⟨hvY, hv⟩ := Finset.mem_filter.1 hv
              refine Finset.mem_filter.2 ⟨((hY' v).1 hvY).2, ?_⟩
              intro w hw hwv
              have e1 := S.mem _ _ _ _ (hCs _ _ hv)
              have e2 := ((hY' w).1 (hXY ((hZ w).1 hw).1)).1
              have e3 : u.2 = w.2 := ((hZ u).1 hu).2.trans ((hZ w).1 hw).2.symm
              have e4 : w.1 = v.1 := Fin.ext hwv
              exact hA2 _ _ (e4 ▸ e2) (e3 ▸ e1)
            rw [Finset.card_eq_sum_card_fiberwise (f := fun v : α => (v.1 : ℕ)) (t := U) outside,
              ← smul_eq_mul, ← Finset.sum_const]
            refine Finset.sum_le_sum fun i _ => ?_
            let F := L.filter fun v => (v.1 : ℕ) = i
            have hinj : Set.InjOn (fun v : α => (v.2 : ℕ)) F := by
              intro v hv w hw e
              exact Prod.ext (Fin.ext (((Finset.mem_filter.1 hv).2).trans
                (Finset.mem_filter.1 hw).2.symm)) (Fin.ext e)
            change F.card ≤ d
            rw [← Finset.card_image_of_injOn hinj]
            apply S.capacity i x
            intro y hy
            obtain ⟨v,hv,rfl⟩ := Finset.mem_image.1 hy
            obtain ⟨hL,hi⟩ := Finset.mem_filter.1 hv
            obtain ⟨u,hu,hv⟩ := Finset.mem_biUnion.1 hL
            have hcf := hCs _ _ (Finset.mem_filter.1 hv).2
            refine ⟨u.1, ?_⟩
            unfold C at hcf
            rw [hi, ((hZ u).1 hu).2] at hcf
            exact hcf
    have h5 : s.card ≤ Z.card + c a + d := by
      have h6 : (Y.filter fun v => C b v).card ≤ d := hc b
      change s.card ≤ Z.card + (Y.filter fun v => C a v).card + d
      omega
    have hz : Z.card * (c a + d) ≤ (d+1)*d := by
      rw [Nat.mul_add]
      calc
        _ ≤ U.card*d + Z.card*d := Nat.add_le_add_right h4 _
        _ = T.card*d := by rw [← Nat.add_mul, Nat.add_comm U.card, hZU]
        _ ≤ _ := Nat.mul_le_mul_right _ hTd
    calc
      (∑ v ∈ s, wt v) ≤ ∑ _v ∈ s, (W - c a) :=
        Finset.sum_le_sum fun v hv => Nat.sub_le_sub_left (hamin v (hs hv)) _
      _ = (W - c a) * s.card := by rw [Finset.sum_const, smul_eq_mul, Nat.mul_comm]
      _ ≤ (W - c a) * (Z.card + c a + d) := Nat.mul_le_mul_left _ h5
      _ ≤ B := removal_bound hd (hc a) hz
  · have htotal : ∑ u ∈ Y, c u ≤ T.card * (d*d) :=
      total_conf S T Y fun v hv => ((hY' v).1 hv).2
    have hsum : (∑ u ∈ Y, wt u) + ∑ u ∈ Y, c u = T.card * D * W := by
      rw [← Finset.sum_add_distrib, ← hYc, ← smul_eq_mul, ← Finset.sum_const]
      refine Finset.sum_congr rfl fun u _ => Nat.sub_add_cancel ?_
      exact (hc u).trans (by unfold W; omega)
    have hbudget : (T.card-1) * B + T.card * (d*d) < T.card * D * W :=
      budget hd hT0 hTd rfl
    omega


end General


section Main

variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]


/-- The uniform list size ⌊16d/5⌋ for a degree cap of d+1. -/
@[expose] public def listBound (d : ℕ) : ℕ := d + 11*d / 5

/-- The list bound written as a single floor. -/
public theorem listBound_eq (d : ℕ) : listBound d = 16*d / 5 := by
  unfold listBound
  omega

/-- Extend any prescribed acyclic list edge colouring of G−u to G with all
old colours fixed. Only the new edges need lists of the stated size. -/
public theorem extend_lists [DecidableEq V] (u : V) {d k : ℕ}
    (h : G.maxDegree ≤ d + 1) (hd : 0 < d)
    (L : V → V → Finset (Fin k)) (hL : ∀ x y, L x y = L y x)
    (hk : listBound d ≤ k) (hsize : ∀ y, G.Adj u y → listBound d ≤ (L u y).card)
    (c : Fin k → SimpleGraph V) (hc : IsEdgeColouring (restr G (Finset.univ.erase u)) c)
    (ha : IsAcyclicEdgeColouring c) (hold : ∀ a x y, (c a).Adj x y → a ∈ L x y) :
    ∃ c' : Fin k → SimpleGraph V, IsEdgeColouring G c' ∧
      IsAcyclicEdgeColouring c' ∧ (∀ a x y, (c' a).Adj x y → a ∈ L x y) ∧ ∀ a, c a ≤ c' a := by
  have he := extend (starExt_weighted hd) G (fun v => (G.degree_le_maxDegree v).trans h)
    (Finset.univ.erase u) u (Finset.notMem_erase _ _) L hL hk hsize c hc ha hold
  have hs : insert u (Finset.univ.erase u) = Finset.univ :=
    Finset.insert_erase (Finset.mem_univ _)
  have hg : restr G (Finset.univ : Finset V) = G := by
    ext x y
    simp [restr]
  rwa [hs,hg] at he

/-- Acyclic list edge colouring for graphs of maximum degree at most d+1.
Each edge may have its own list and must receive a colour from it. -/
public theorem acyclicListEdgeColourable_uniform {d k : ℕ}
    (h : G.maxDegree ≤ d + 1) (hd : 0 < d)
    (L : V → V → Finset (Fin k)) (hL : ∀ x y, L x y = L y x)
    (hsize : ∀ x y, G.Adj x y → listBound d ≤ (L x y).card) :
    ∃ c : Fin k → SimpleGraph V, IsEdgeColouring G c ∧
      IsAcyclicEdgeColouring c ∧ ∀ a x y, (c a).Adj x y → a ∈ L x y := by
  classical
  have key : ∀ S : Finset V, ∃ c : Fin k → SimpleGraph V, IsEdgeColouring (restr G S) c ∧
      IsAcyclicEdgeColouring c ∧ ∀ a x y, (c a).Adj x y → a ∈ L x y := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      have h0 : restr G (∅ : Finset V) = ⊥ := by
        ext x y; simp [restr]
      refine ⟨fun _ => ⊥, ⟨by simp [h0], fun _ _ _ => disjoint_bot_left⟩, ⟨?_, ?_⟩, ?_⟩
      · intro _ _ _ _ h; exact absurd h (by simp)
      · intro _ _; simp
      · intro _ _ _ h; exact absurd h (by simp)
    | insert u S hu ih =>
      obtain ⟨c,hc,ha,hold⟩ := ih
      by_cases hab : ∃ v, G.Adj u v
      · obtain ⟨v,hv⟩ := hab
        have hk : listBound d ≤ k := by
          have hh := Finset.card_le_univ (L u v)
          rw [Fintype.card_fin] at hh
          exact (hsize u v hv).trans hh
        obtain ⟨c',hc',ha',hL',_⟩ := extend (starExt_weighted hd) G
          (fun w => (G.degree_le_maxDegree w).trans h) S u hu L hL hk (hsize u) c hc ha hold
        exact ⟨c',hc',ha',hL'⟩
      · have eq : restr G (insert u S) = restr G S := by
          ext x y
          simp only [restr, Finset.mem_insert]
          constructor
          · rintro ⟨hxy,hx,hy⟩
            exact ⟨hxy,hx.resolve_left (fun e => hab ⟨y,e ▸ hxy⟩),
              hy.resolve_left (fun e => hab ⟨x,e ▸ hxy.symm⟩)⟩
          · exact fun h' => ⟨h'.1,Or.inr h'.2.1,Or.inr h'.2.2⟩
        rw [eq]
        exact ⟨c,hc,ha,hold⟩
  have h1 : restr G (Finset.univ : Finset V) = G := by
    ext x y; simp [restr]
  simpa only [h1] using key Finset.univ

/-- Ordinary acyclic edge colouring with one common palette. -/
public theorem acyclicEdgeColourable_uniform {d : ℕ} (h : G.maxDegree ≤ d+1) (hd : 0 < d) :
    AcyclicEdgeColourable G (16*d / 5) := by
  rw [← listBound_eq]
  obtain ⟨c,hc,ha,_⟩ := acyclicListEdgeColourable_uniform G h hd
    (fun _ _ => (Finset.univ : Finset (Fin (listBound d)))) (fun _ _ => rfl)
    (fun _ _ _ => by simp)
  exact ⟨c,hc,ha⟩

/-- Comparison with the uniform list threshold in D30A7List. The new
threshold never increases and is strictly smaller except at d = 1,2,5,6. -/
public theorem compare_previous {d : ℕ} (hd : 0 < d) :
    let old := d + (d * (2*d + (d+1)/2) / (d+1) + 1)
    listBound d ≤ old ∧ (listBound d < old ↔ d = 3 ∨ d = 4 ∨ 7 ≤ d) := by
  dsimp only [listBound]
  by_cases hs : d ≤ 7
  · interval_cases d <;> norm_num
  have h1 : 5 * (11*d / 5) ≤ 11*d := by omega
  have h2 : d ≤ 2*((d+1)/2) := by omega
  have h3 : 11*d / 5 ≤ d * (2*d + (d+1)/2) / (d+1) := by
    apply (Nat.le_div_iff_mul_le (by omega : 0 < d+1)).2
    have h4 := Nat.mul_le_mul_right (d+1) h1
    have h5 := Nat.mul_le_mul_left d h2
    have h6 := Nat.mul_le_mul_left d (show 22 ≤ 3*d by omega)
    nlinarith only [h4,h5,h6]
  omega

#print axioms compare_previous
#print axioms acyclicEdgeColourable_uniform
#print axioms listBound_eq
#print axioms extend_lists
#print axioms acyclicListEdgeColourable_uniform

end Main

end N1P27
