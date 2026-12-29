/-
The four definitions below are from FormalConjectures/Mathoverflow/210811.lean
at d3dbc6f0a6e87ee69238d653b045db30ca5a6c63.
Copyright 2026 The Formal Conjectures Authors. Licensed under Apache 2.0.
https://www.apache.org/licenses/LICENSE-2.0

Adapted from the local M7Kriesell proof (27 Dec 2026). The frame, activation
criterion, degree and connectivity arguments and line geometry are from that
file. The hub cut and activation idea originate with Luo and Wu, arXiv:2612.38255.
For their first question in section 6 we reduce the order by overlaying
compatible logical blocks and using different schedules for three test types.
See Frame.Grid.number, Frame.Grid.station, Frame.Grid.coassigned and smaller_example.
-/
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Order.Preorder.Finite
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.NormNum

open SimpleGraph
namespace D30X1
variable {V : Type*}

/-- Count components in the induced graph after deleting the vertices of S. -/
noncomputable def numComponents (G : SimpleGraph V) (S : Set V) : ℕ :=
  Nat.card (G.induce Sᶜ).ConnectedComponent

/-- Every vertex deletion leaving multiple components costs at least t times their number. -/
def IsTough (G : SimpleGraph V) (t : ℝ) : Prop :=
  ∀ S : Set V, 1 < numComponents G S → t * numComponents G S ≤ S.ncard

/-- The graph is t-tough and fails at every strictly larger threshold. -/
def HasToughness (G : SimpleGraph V) (t : ℝ) : Prop :=
  IsTough G t ∧ ∀ t' > t, ¬ IsTough G t'

/-- The graph has toughness exactly t and deleting any edge destroys t-toughness. -/
def IsMinimallyTough (G : SimpleGraph V) (t : ℝ) : Prop :=
  HasToughness G t ∧ ∀ e ∈ G.edgeSet, ¬ IsTough (G.deleteEdges {e}) t

namespace Frame
open Finset Function
open scoped Classical
noncomputable section

/-! Component counts through colorings. -/
/-- A colouring constant along edges that survive deletion of D. -/
def Respects {C : Type*} (G : SimpleGraph V) (D : Finset V) (f : V → C) : Prop :=
  ∀ ⦃v w⦄, v ∉ D → w ∉ D → G.Adj v w → f v = f w

lemma unit_iff [Fintype V] (G : SimpleGraph V) :
    IsTough G 1 ↔ ∀ D : Finset V, 1 < numComponents G D → numComponents G D ≤ D.card := by
  constructor
  · intro h D hd
    have hh := h (D : Set V) hd
    rw [one_mul, Set.ncard_coe_finset] at hh
    exact_mod_cast hh
  · intro h S hs
    have hh := h S.toFinset (by simpa using hs)
    rw [Set.coe_toFinset] at hh
    rw [one_mul, Set.ncard_eq_toFinset_card']
    exact_mod_cast hh

lemma respects_walk {C : Type*} {G : SimpleGraph V} {D : Finset V} {f : V → C}
    (hf : Respects G D f) {v w : ↥((D : Set V)ᶜ)}
    (p : (G.induce (D : Set V)ᶜ).Walk v w) : f v = f w := by
  induction p with
  | nil => rfl
  | @cons x y z h _ ih => exact (hf x.property y.property (induce_adj.mp h)).trans ih

lemma count_lower [Fintype V] {G : SimpleGraph V} {D : Finset V}
    {C : Type*} {f : V → C} (hf : Respects G D f) (B : Finset C)
    (hit : ∀ c ∈ B, ∃ v ∉ D, f v = c) :
    B.card ≤ numComponents G D := by
  let H := G.induce (D : Set V)ᶜ
  have h : ∀ b : B, ∃ v : ↥((D : Set V)ᶜ), f v = b.val := by
    intro b
    obtain ⟨v, hv, hv'⟩ := hit b b.property
    exact ⟨⟨v, hv⟩, hv'⟩
  choose g hg using h
  have hi : Injective (fun b => H.connectedComponentMk (g b)) := by
    intro b d he
    obtain ⟨p⟩ := ConnectedComponent.exact he
    exact Subtype.ext ((hg b).symm.trans ((respects_walk hf p).trans (hg d)))
  have hcard := Nat.card_le_card_of_injective _ hi
  rw [Nat.card_eq_fintype_card (α := ↥B), Fintype.card_coe] at hcard
  exact hcard

lemma count_upper {V : Type} [Fintype V] {G : SimpleGraph V} {D : Finset V} {b : ℕ}
    (bound : ∀ {C : Type} (f : V → C), Respects G D f →
      ∃ B : Finset C, B.card ≤ b ∧ ∀ v ∉ D, f v ∈ B) :
    numComponents G D ≤ b := by
  let H := G.induce (D : Set V)ᶜ
  let f : V → Option H.ConnectedComponent :=
    fun v => if h : v ∈ D then none else some (H.connectedComponentMk ⟨v, h⟩)
  have hf : Respects G D f := by
    intro v w hv hw ha
    have a : H.Adj ⟨v, hv⟩ ⟨w, hw⟩ := ha
    simp [f, hv, hw, ConnectedComponent.sound a.reachable]
  obtain ⟨B, hb, hB⟩ := bound f hf
  have hmem : ∀ c : H.ConnectedComponent, some c ∈ B := by
    intro c
    induction c using ConnectedComponent.ind with
    | _ v =>
      have hv : v.val ∉ D := v.property
      simpa [f, hv] using hB v hv
  let g : H.ConnectedComponent → ↥B := fun c => ⟨some c, hmem c⟩
  have hi : Injective g := fun _ _ h => Option.some.inj (congrArg Subtype.val h)
  have hcard := Nat.card_le_card_of_injective g hi
  rw [Nat.card_eq_fintype_card (α := ↥B), Fintype.card_coe] at hcard
  exact hcard.trans hb

/-! Paths with neighbors in a common clique. A pivot is a gap whose
adjacent positions, on the sides where they exist, are both marked. -/

/-- Positions of a path of length n, including both endpoints. -/
abbrev PathPos (n : ℕ) := Fin (n + 1)
variable {n : ℕ}

/-- A marked endpoint or two consecutive marks activate a path. -/
def Active (m : PathPos n → Prop) : Prop :=
  m 0 ∨ m (Fin.last n) ∨ ∃ p q, p.val + 1 = q.val ∧ m p ∧ m q

lemma Active.pivot {m : PathPos n → Prop} (h : Active m) :
    ∃ k : ℕ, k ≤ n + 1 ∧ ∀ p : PathPos n, p.val + 1 = k ∨ p.val = k → m p := by
  rcases h with h | h | ⟨p, q, hpq, hp, hq⟩
  · refine ⟨0, Nat.zero_le _, fun p h' => ?_⟩
    have : p = 0 := Fin.ext (by simp only [Fin.val_zero]; omega)
    exact this ▸ h
  · refine ⟨n+1, le_rfl, fun p h' => ?_⟩
    have : p = Fin.last n := Fin.ext (by simp only [Fin.val_last]; omega)
    exact this ▸ h
  · refine ⟨q.val, by omega, fun r hr => ?_⟩
    rcases hr with h' | h'
    · have : r = p := Fin.ext (by omega)
      exact this ▸ hp
    · exact (Fin.ext h' : r = q) ▸ hq

/-- One color is available at a deleted index, on its side away from the pivot. -/
def away {C : Type} (f : PathPos n → C) (k : ℕ) (p : PathPos n) : C :=
  if p.val < k then f ⟨p.val - 1, by omega⟩ else f ⟨min n (p.val + 1), by omega⟩

lemma path_bound {C : Type} (f : PathPos n → C) (D : Finset (PathPos n))
    (m : PathPos n → Prop) (home : Finset C)
    (hm : ∀ p ∉ D, m p → f p ∈ home)
    (step : ∀ p q : PathPos n, p ∉ D → q ∉ D → p.val + 1 = q.val → f p = f q) :
    ∃ B : Finset C, B.card ≤ D.card + (if Active m then 0 else 1) ∧
      ∀ p ∉ D, f p ∉ home → f p ∈ B := by
  have pick : ∃ k : ℕ, k ≤ n + 1 ∧
      (Active m → ∀ p : PathPos n, p.val + 1 = k ∨ p.val = k → m p) ∧
      (¬ Active m → k = 0) := by
    by_cases h : Active m
    · obtain ⟨k, hk, h'⟩ := h.pivot
      exact ⟨k, hk, fun _ => h', fun hn => (hn h).elim⟩
    · exact ⟨0, Nat.zero_le _, fun ha => (h ha).elim, fun _ => rfl⟩
  obtain ⟨k, hk, mark, zero⟩ := pick
  let A := D.image (away f k)
  let E : Finset C := if Active m then ∅ else {f 0}
  refine ⟨A ∪ E, (card_union_le A E).trans (Nat.add_le_add card_image_le ?_), ?_⟩
  · by_cases h : Active m <;> simp [E, h]
  intro p hp hc
  by_cases hpk : p.val < k
  · let s := univ.filter fun j : PathPos n => j ∉ D ∧ f j = f p ∧ j.val < k
    have sp : p ∈ s := mem_filter.mpr ⟨mem_univ _, hp, rfl, hpk⟩
    obtain ⟨i, hi, hmax⟩ := exists_max_image s Fin.val ⟨p, sp⟩
    obtain ⟨hiD, he, hik⟩ := (mem_filter.mp hi).2
    have hgap : i.val + 1 < k := by
      by_contra! h
      have ha : Active m := by by_contra hn; have := zero hn; omega
      exact hc (he ▸ hm i hiD (mark ha i (Or.inl (by omega))))
    let j : PathPos n := ⟨i.val + 1, by omega⟩
    have hj : j ∈ D := by
      by_contra h
      have hs : j ∈ s :=
        mem_filter.mpr ⟨mem_univ _, h, (step i j hiD h rfl).symm.trans he, hgap⟩
      have := hmax j hs
      simp [j] at this
    apply mem_union_left
    refine mem_image.mpr ⟨j, hj, ?_⟩
    have hjk : j.val < k := hgap
    simpa [away, hjk, show j.val - 1 = i.val by simp [j]] using he
  · let s := univ.filter fun j : PathPos n => j ∉ D ∧ f j = f p ∧ k ≤ j.val
    have sp : p ∈ s := mem_filter.mpr ⟨mem_univ _, hp, rfl, by omega⟩
    obtain ⟨i, hi, hmin⟩ := exists_min_image s Fin.val ⟨p, sp⟩
    obtain ⟨hiD, he, hik⟩ := (mem_filter.mp hi).2
    by_cases hgap : k < i.val
    · let j : PathPos n := ⟨i.val - 1, by omega⟩
      have hji : j.val + 1 = i.val := by dsimp [j]; omega
      have hkj : k ≤ j.val := by omega
      have hj : j ∈ D := by
        by_contra h
        have hs : j ∈ s :=
          mem_filter.mpr ⟨mem_univ _, h, (step j i h hiD hji).trans he, hkj⟩
        have := hmin j hs
        omega
      apply mem_union_left
      refine mem_image.mpr ⟨j, hj, ?_⟩
      have hval : min n (j.val + 1) = i.val := by omega
      simp only [away, not_lt.mpr hkj, ↓reduceIte]
      exact (congrArg f (Fin.ext hval)).trans he
    · have hn : ¬ Active m := fun ha => hc (he ▸ hm i hiD (mark ha i (Or.inr (by omega))))
      have hi0 : i = 0 := Fin.ext (by have := zero hn; simp only [Fin.val_zero]; omega)
      apply mem_union_right
      simp [E, hn, ← he, hi0]

variable {T R : Type}
/-- The vertex set consists of hubs and positions on disjoint paths. -/
abbrev Vert (T R : Type) (n : ℕ) := T ⊕ R × PathPos n
/-- Incidence of a path position with a hub. -/
abbrev Inc (T R : Type) (n : ℕ) := R → PathPos n → T → Prop

/-- A position is marked when one of its hub neighbours belongs to U. -/
def hit (F : Inc T R n) (U : Finset T) (r : R) (p : PathPos n) :=
  ∃ t ∈ U, F r p t

/-- The paths activated by the surviving hubs U. -/
def lit [Fintype R] (F : Inc T R n) (U : Finset T) :=
  univ.filter fun r => Active (hit F U r)

@[simp] lemma mem_lit [Fintype R] {F : Inc T R n} {U : Finset T} {r : R} :
    r ∈ lit F U ↔ Active (hit F U r) := by simp [lit]

/-- Each nonempty proper set of hubs activates more paths than its size. -/
def Expands [Fintype T] [Fintype R] (F : Inc T R n) : Prop :=
  ∀ U : Finset T, U.Nonempty → U ≠ univ → U.card < (lit F U).card

/-- Adjacency consists of clique edges, path edges and spokes. -/
def rowAdj (F : Inc T R n) : Vert T R n → Vert T R n → Prop
  | .inl x, .inl y => x ≠ y
  | .inl x, .inr (r, p) => F r p x
  | .inr (r, p), .inl x => F r p x
  | .inr (r, p), .inr (s, q) =>
      r = s ∧ (p.val + 1 = q.val ∨ q.val + 1 = p.val)

/-- The simple graph on the hub clique and attached paths before minimisation. -/
def frame (F : Inc T R n) : SimpleGraph (Vert T R n) where
  Adj := rowAdj F
  symm := by
    constructor
    rintro (x | ⟨r,p⟩) (y | ⟨s,q⟩) h
    · exact Ne.symm h
    · exact h
    · exact h
    · exact ⟨h.1.symm, h.2.symm⟩
  loopless := by
    constructor
    rintro (x | ⟨r,p⟩) h
    · exact h rfl
    · simp [rowAdj] at h

/-- Positions of path r deleted by the cut D. -/
def rowD (D : Finset (Vert T R n)) (r : R) :=
  univ.filter fun p : PathPos n => Sum.inr (r, p) ∈ D

/-- The hubs that survive the cut. -/
def hubs [Fintype T] (D : Finset (Vert T R n)) :=
  univ.filter fun t : T => Sum.inl t ∉ D

@[simp] lemma mem_rowD {D : Finset (Vert T R n)} {r : R} {p : PathPos n} :
    p ∈ rowD D r ↔ Sum.inr (r, p) ∈ D := by simp [rowD]

@[simp] lemma mem_hubs [Fintype T] {D : Finset (Vert T R n)} {t : T} :
    t ∈ hubs D ↔ Sum.inl t ∉ D := by simp [hubs]

lemma sum_split {A B : Type} [Fintype A] [Fintype B] (D : Finset (A ⊕ B)) :
    D.card = (univ.filter fun a => Sum.inl a ∈ D).card +
      (univ.filter fun b => Sum.inr b ∈ D).card := by
  have h : D = univ.filter fun x => x ∈ D := by ext; simp
  conv => lhs; rw [h]
  simp only [card_filter, Fintype.sum_sum_type]

lemma cut_size [Fintype T] [Fintype R] (D : Finset (Vert T R n)) :
    D.card + (hubs D).card = Fintype.card T + ∑ r, (rowD D r).card := by
  rw [sum_split D, Nat.add_right_comm, hubs,
    card_filter_add_card_filter_not, card_univ]
  simp only [rowD, card_filter, Fintype.sum_prod_type]
  congr 1
  apply sum_congr rfl
  intro r _
  apply sum_congr rfl
  intro p _
  by_cases h : Sum.inr (r, p) ∈ D <;> simp [h]

lemma lit_mono [Fintype R] {F G : Inc T R n} (h : ∀ r p t, F r p t → G r p t)
    (U : Finset T) : lit F U ⊆ lit G U := by
  intro r hr
  have hm : ∀ p, hit F U r p → hit G U r p := by
    rintro p ⟨t, ht, ha⟩
    exact ⟨t, ht, h r p t ha⟩
  rw [mem_lit] at hr ⊢
  rcases hr with h0 | hl | ⟨p, q, hpq, hp, hq⟩
  · exact Or.inl (hm _ h0)
  · exact Or.inr (Or.inl (hm _ hl))
  · exact Or.inr (Or.inr ⟨p, q, hpq, hm _ hp, hm _ hq⟩)

lemma home_bound [Fintype T] {C : Type} (F : Inc T R n) (D : Finset (Vert T R n))
    (f : Vert T R n → C) (hf : Respects (frame F) D f) :
    ((hubs D).image fun t => f (.inl t)).card ≤ 1 := by
  apply card_le_one.mpr
  intro a ha b hb
  obtain ⟨x, hx, rfl⟩ := mem_image.mp ha
  obtain ⟨y, hy, rfl⟩ := mem_image.mp hb
  by_cases he : x = y
  · rw [he]
  · exact hf (mem_hubs.mp hx) (mem_hubs.mp hy) he

/-- The expansion condition on the rows suffices for unit toughness. -/
theorem frame_tough [Fintype T] [Fintype R] {F : Inc T R n}
    (balance : Fintype.card T = Fintype.card R)
    (covered : ∀ r p, ∃ t, F r p t) (expand : Expands F) : IsTough (frame F) 1 := by
  rw [unit_iff]
  intro D hD
  let U := hubs D
  by_cases hall : U = univ
  · suffices numComponents (frame F) D ≤ 1 by omega
    apply count_upper
    intro C f hf
    refine ⟨_, home_bound F D f hf, ?_⟩
    rintro (x | ⟨r, p⟩) hx
    · exact mem_image.mpr ⟨x, mem_hubs.mpr hx, rfl⟩
    · obtain ⟨t, ht⟩ := covered r p
      have hu : t ∈ U := hall.symm ▸ mem_univ t
      exact mem_image.mpr ⟨t, hu, hf (mem_hubs.mp hu) hx ht⟩
  apply count_upper
  intro C f hf
  let home := U.image fun t => f (.inl t)
  have bounds : ∀ r : R, ∃ B : Finset C,
      B.card ≤ (rowD D r).card + (if Active (hit F U r) then 0 else 1) ∧
      ∀ p, Sum.inr (r, p) ∉ D → f (.inr (r,p)) ∉ home → f (.inr (r,p)) ∈ B := by
    intro r
    have hm : ∀ p ∉ rowD D r, hit F U r p → f (.inr (r,p)) ∈ home := by
      rintro p hp ⟨t, ht, ha⟩
      exact mem_image.mpr ⟨t, ht, hf (mem_hubs.mp ht) (mt mem_rowD.mpr hp) ha⟩
    have hstep : ∀ p q : PathPos n, p ∉ rowD D r → q ∉ rowD D r →
        p.val + 1 = q.val → f (.inr (r,p)) = f (.inr (r,q)) := by
      intro p q hp hq hpq
      exact hf (mt mem_rowD.mpr hp) (mt mem_rowD.mpr hq) ⟨rfl, Or.inl hpq⟩
    simpa only [mem_rowD] using
      path_bound (fun p => f (.inr (r,p))) (rowD D r) (hit F U r) home hm hstep
  choose B hB hB' using bounds
  refine ⟨home ∪ univ.biUnion B, ?_, ?_⟩
  · have hsum := sum_le_sum (s := univ) (fun r _ => hB r)
    rw [sum_add_distrib] at hsum
    have extra : (∑ r, if Active (hit F U r) then 0 else 1) + (lit F U).card =
        Fintype.card R := by
      rw [lit, card_filter, ← sum_add_distrib]
      calc
        _ = ∑ _r : R, 1 := by
          apply sum_congr rfl
          intro r _
          by_cases h : Active (hit F U r) <;> simp [h]
        _ = _ := by simp
    have hsize : D.card + U.card = Fintype.card T + ∑ r, (rowD D r).card := cut_size D
    have hhh : home.card ≤ 1 := home_bound F D f hf
    have hadj : home.card + U.card ≤ (lit F U).card := by
      by_cases hn : U.Nonempty
      · have := expand U hn hall
        omega
      · have := not_nonempty_iff_eq_empty.mp hn
        simp [home, this]
    exact (card_union_le _ _).trans ((Nat.add_le_add_left card_biUnion_le _).trans (by omega))
  · rintro (t | ⟨r,p⟩) hv
    · exact mem_union_left _ (mem_image.mpr ⟨t, mem_hubs.mpr hv, rfl⟩)
    · by_cases hh : f (.inr (r,p)) ∈ home
      · exact mem_union_left _ hh
      · exact mem_union_right _ (mem_biUnion.mpr ⟨r, mem_univ _, hB' r p hv hh⟩)

/-- Reading just the spokes of a possible spanning subgraph. -/
def spokes (H : SimpleGraph (Vert T R n)) : Inc T R n :=
  fun r p t => H.Adj (.inl t) (.inr (r,p))

lemma use_reps {W C K : Type} [Fintype W] [Fintype K] {H : SimpleGraph W}
    {D : Finset W} {f : W → C} (hf : Respects H D f) (g : K → W)
    (live : ∀ i, g i ∉ D) (distinct : Injective fun i => f (g i)) :
    Fintype.card K ≤ numComponents H D := by
  have h := count_lower hf (univ.image fun i => f (g i)) (by
    intro c hc
    obtain ⟨i, _, rfl⟩ := mem_image.mp hc
    exact ⟨g i, live i, rfl⟩)
  rwa [card_image_of_injective _ distinct, card_univ] at h

section Pressure

/-- Label surviving pieces of inactive paths by row and preceding deletions. -/
def splitColor (A : Finset R) (M : Finset (R × PathPos n)) :
    Vert T R n → Unit ⊕ R × (PathPos n → Prop)
  | .inl _ => .inl ()
  | .inr (r,p) => if r ∈ A then .inl () else .inr (r,fun i => (r,i) ∈ M ∧ i.val < p.val)

lemma split_step {A : Finset R} {M : Finset (R × PathPos n)}
    {r : R} {p q : PathPos n} (hp : (r,p) ∉ M) (hpq : p.val + 1 = q.val) :
    splitColor (T := T) A M (.inr (r,p)) = splitColor (T := T) A M (.inr (r,q)) := by
  by_cases ha : r ∈ A
  · simp [splitColor, ha]
  have h : (fun i : PathPos n => (r,i) ∈ M ∧ i.val < p.val) =
      (fun i : PathPos n => (r,i) ∈ M ∧ i.val < q.val) := by
    funext i
    apply propext
    constructor
    · exact fun hi => ⟨hi.1, by have := hi.2; omega⟩
    · rintro ⟨hi, hq⟩
      have hn : i.val ≠ p.val := fun e => hp ((Fin.ext e : i = p) ▸ hi)
      exact ⟨hi, by omega⟩
  simp only [splitColor, ha, ↓reduceIte, h]

variable [Fintype T] [Fintype R]

omit [Fintype R] in
lemma split_respects {F : Inc T R n} {H : SimpleGraph (Vert T R n)}
    (sub : H ≤ frame F) (U : Finset T) (A : Finset R) (M : Finset (R × PathPos n))
    (hM : ∀ r p, r ∉ A → hit (spokes H) U r p → (r,p) ∈ M) :
    Respects H (Uᶜ.disjSum M) (splitColor A M) := by
  have hl : ∀ t r p, Sum.inl t ∉ Uᶜ.disjSum M → Sum.inr (r,p) ∉ Uᶜ.disjSum M →
      H.Adj (.inl t) (.inr (r,p)) →
      splitColor (T := T) A M (.inl t) = splitColor (T := T) A M (.inr (r,p)) := by
    intro t r p ht hp ha
    have ht' : t ∈ U := by simpa using ht
    have hp' : (r,p) ∉ M := by simpa using hp
    have hr : r ∈ A := by
      by_contra h
      exact hp' (hM _ _ h ⟨t, ht', ha⟩)
    simp [splitColor, hr]
  rintro (x | ⟨r,p⟩) (y | ⟨s,q⟩) hx hy ha
  · rfl
  · exact hl _ _ _ hx hy ha
  · exact (hl _ _ _ hy hx ha.symm).symm
  · obtain ⟨rfl, hpq | hqp⟩ :
        r = s ∧ (p.val+1 = q.val ∨ q.val+1 = p.val) := sub ha
    · exact split_step (by simpa using hx) hpq
    · exact (split_step (by simpa using hy) hqp).symm

/-- The next position, capped at the final endpoint. -/
def after (p : PathPos n) : PathPos n := ⟨min n (p.val + 1), by omega⟩

lemma split_count {F : Inc T R n} {H : SimpleGraph (Vert T R n)}
    (sub : H ≤ frame F) (U : Finset T) (hu : U.Nonempty) (A : Finset R)
    (M : Finset (R × PathPos n))
    (hM : ∀ r p, (r,p) ∈ M ↔ r ∉ A ∧ hit (spokes H) U r p)
    (hA : lit (spokes H) U ⊆ A) :
    1 + (Aᶜ.card + M.card) ≤ numComponents H (Uᶜ.disjSum M) := by
  obtain ⟨t, ht⟩ := hu
  let K := Unit ⊕ (↥(Aᶜ) ⊕ ↥M)
  let g : K → Vert T R n
    | .inl _ => .inl t
    | .inr (.inl r) => .inr (r.val, 0)
    | .inr (.inr d) => .inr (d.val.1, after d.val.2)
  have h0 : ∀ r, (r,0) ∉ M := by
    intro r hh
    obtain ⟨hn, ha⟩ := (hM _ _).mp hh
    exact hn (hA (mem_lit.mpr (Or.inl ha)))
  have ha : ∀ d : M, d.val.2.val + 1 = (after d.val.2).val := by
    rintro ⟨⟨r,p⟩,hd⟩
    obtain ⟨hn, hh⟩ := (hM _ _).mp hd
    have hne : p ≠ Fin.last n := by
      intro h
      exact hn (hA (mem_lit.mpr (Or.inr (Or.inl (h ▸ hh)))))
    have hlt : p.val ≠ n := fun e => hne (Fin.ext e)
    dsimp [after]
    omega
  have hn : ∀ d : M, d.val.1 ∉ A := fun d => ((hM _ _).mp d.property).1
  have live : ∀ i, g i ∉ Uᶜ.disjSum M := by
    rintro (u | r | d)
    · simp [g, ht]
    · simp [g, h0]
    · simp only [g, inr_mem_disjSum]
      intro h
      have h1 := ((hM _ _).mp d.property).2
      have h2 := ((hM _ _).mp h).2
      exact hn d (hA (mem_lit.mpr (Or.inr (Or.inr ⟨_, _, ha d, h1, h2⟩))))
  have dist : Injective (fun i => splitColor A M (g i)) := by
    have hneg : ∀ r : ↥(Aᶜ), r.val ∉ A := fun r => mem_compl.mp r.property
    have ne : ∀ r : ↥(Aᶜ), ∀ d : M, splitColor A M (g (.inr (.inl r))) ≠
        splitColor A M (g (.inr (.inr d))) := by
      intro r d h
      simp only [g, splitColor, hneg r, hn d, ↓reduceIte, Sum.inr.injEq, Prod.mk.injEq] at h
      have he := congrFun h.2 d.val.2
      have hh : (d.val.1, d.val.2) ∈ M ∧ d.val.2.val < (after d.val.2).val :=
        ⟨d.property, by have := ha d; omega⟩
      exact (Nat.not_lt_zero _) (he.mpr hh).2
    rintro (u | r | d) (v | s | e) he
    · rfl
    · simp [g, splitColor, hneg s] at he
    · simp [g, splitColor, hn e] at he
    · simp [g, splitColor, hneg r] at he
    · simp only [g, splitColor, hneg r, hneg s, ↓reduceIte, Sum.inr.injEq, Prod.mk.injEq] at he
      rw [show r = s from Subtype.ext he.1]
    · exact (ne r e he).elim
    · simp [g, splitColor, hn d] at he
    · exact (ne s d he.symm).elim
    · simp only [g, splitColor, hn d, hn e, ↓reduceIte, Sum.inr.injEq, Prod.mk.injEq] at he
      have hd : d.val.2.val < (after e.val.2).val :=
        ((congrFun he.2 d.val.2).mp ⟨d.property, by have := ha d; omega⟩).2
      have he' : e.val.2.val < (after d.val.2).val :=
        ((congrFun he.2 e.val.2).mpr ⟨e.property, by have := ha e; omega⟩).2
      have heq : d.val.2 = e.val.2 := Fin.ext (by have := ha d; have := ha e; omega)
      rw [show d = e from Subtype.ext (Prod.ext he.1 heq)]
  have hf := split_respects sub U A M (fun r p hr hp => (hM r p).mpr ⟨hr, hp⟩)
  simpa only [K, Fintype.card_sum, Fintype.card_unit, Fintype.card_coe] using use_reps hf g live dist

/-- Every unit-tough spanning subgraph still has the strict expansion property. -/
theorem pressure {F : Inc T R n} {H : SimpleGraph (Vert T R n)}
    (balance : Fintype.card T = Fintype.card R)
    (sub : H ≤ frame F) (tough : IsTough H 1) : Expands (spokes H) := by
  intro U hu hprop
  let A := lit (spokes H) U
  let M := univ.filter fun rp : R × PathPos n => rp.1 ∉ A ∧ hit (spokes H) U rp.1 rp.2
  let D := Uᶜ.disjSum M
  have hc : 1 + (Aᶜ.card + M.card) ≤ numComponents H D :=
    split_count sub U hu A M (by simp [M]) (Subset.refl _)
  have hU : U.card < Fintype.card T := (card_lt_iff_ne_univ U).mpr hprop
  have ha := card_le_univ A
  have hcc := card_compl A
  have hd : D.card = Fintype.card T - U.card + M.card := by
    rw [show D = _ from rfl, card_disjSum, card_compl]
  change U.card < A.card
  by_contra! bad
  have hn : 1 < numComponents H D := by omega
  have ht := (unit_iff H).mp tough D hn
  omega

/-- The set of all hubs. -/
def hubCut (T R : Type) (n : ℕ) [Fintype T] : Finset (Vert T R n) :=
  univ.disjSum ∅

omit [Fintype R] in
@[simp] lemma hubCut_card : (hubCut T R n).card = Fintype.card T := by
  simp [hubCut]

lemma row_count {F : Inc T R n} {H : SimpleGraph (Vert T R n)}
    (sub : H ≤ frame F) (r₀ : R) :
    Fintype.card R ≤ numComponents H (hubCut T R n) := by
  let f : Vert T R n → R := Sum.elim (fun _ => r₀) Prod.fst
  have hf : Respects H (hubCut T R n) f := by
    rintro (x | ⟨r,p⟩) (y | ⟨s,q⟩) hx hy ha
    · simp [hubCut] at hx
    · simp [hubCut] at hx
    · simp [hubCut] at hy
    · exact (show r = s ∧ _ from sub ha).1
  exact use_reps hf (fun r : R => .inr (r,0)) (by simp [hubCut]) (fun _ _ h => h)

lemma exact_one {F : Inc T R n} {H : SimpleGraph (Vert T R n)}
    (balance : Fintype.card T = Fintype.card R) (many : 1 < Fintype.card R)
    (sub : H ≤ frame F) (tough : IsTough H 1) : HasToughness H 1 := by
  refine ⟨tough, ?_⟩
  intro s hs ht
  obtain ⟨r⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card R by omega)
  have hc := row_count sub r
  have eq : numComponents H (hubCut T R n) = Fintype.card R := by
    have h := (unit_iff H).mp tough (hubCut T R n) (many.trans_le hc)
    rw [hubCut_card, balance] at h
    exact le_antisymm h hc
  have bad := ht (hubCut T R n) (many.trans_le hc)
  rw [eq, Set.ncard_coe_finset, hubCut_card, balance] at bad
  have hp : (0 : ℝ) < Fintype.card R := by exact_mod_cast (show 0 < Fintype.card R by omega)
  exact (not_lt_of_ge bad) (by simpa using mul_lt_mul_of_pos_right hs hp)

/-- All path edges are compulsory, since deleting the hubs already gives
one component per path. -/
lemma path_edge {F : Inc T R n} {H : SimpleGraph (Vert T R n)}
    (balance : Fintype.card T = Fintype.card R)
    (sub : H ≤ frame F) (tough : IsTough H 1)
    (r : R) (p q : PathPos n) (hpq : p.val + 1 = q.val) :
    H.Adj (.inr (r,p)) (.inr (r,q)) := by
  by_contra h
  let f : Vert T R n → R × Prop
    | .inl _ => (r,False)
    | .inr (s,i) => (s,s = r ∧ p.val < i.val)
  have step : ∀ (s : R) (i j : PathPos n), i.val + 1 = j.val →
      H.Adj (.inr (s,i)) (.inr (s,j)) → f (.inr (s,i)) = f (.inr (s,j)) := by
    intro s i j hij ha
    have he : (s = r ∧ p.val < i.val) ↔ (s = r ∧ p.val < j.val) := by
      constructor
      · rintro ⟨h', h''⟩; exact ⟨h', by omega⟩
      · rintro ⟨rfl, h'⟩
        refine ⟨rfl, ?_⟩
        by_contra! hn
        have hi : i = p := Fin.ext (by omega)
        have hj : j = q := Fin.ext (by omega)
        exact h (hi ▸ hj ▸ ha)
    exact Prod.ext rfl (propext he)
  have hf : Respects H (hubCut T R n) f := by
    rintro (x | ⟨s,i⟩) (y | ⟨t,j⟩) hx hy ha
    · simp [hubCut] at hx
    · simp [hubCut] at hx
    · simp [hubCut] at hy
    · obtain ⟨rfl, hij | hji⟩ :
          s = t ∧ (i.val+1 = j.val ∨ j.val+1 = i.val) := sub ha
      · exact step _ _ _ hij ha
      · exact (step _ _ _ hji ha.symm).symm
  let g : R ⊕ Unit → Vert T R n
    | .inl s => .inr (s,0)
    | .inr _ => .inr (r,q)
  have hi : Injective (fun i => f (g i)) := by
    have hlt : p < q := by change p.val < q.val; omega
    rintro (s | u) (t | v) he
    · exact congrArg Sum.inl (congrArg Prod.fst he)
    · simp [g, f, hlt] at he
    · simp [g, f, hlt] at he
    · rfl
  have hv : ∀ i, g i ∉ hubCut T R n := by rintro (i | u) <;> simp [g, hubCut]
  have hlo := use_reps hf g hv hi
  rw [Fintype.card_sum, Fintype.card_unit] at hlo
  have hpos : 0 < Fintype.card R := Fintype.card_pos_iff.mpr ⟨r⟩
  have hhi := (unit_iff H).mp tough (hubCut T R n) (by omega)
  rw [hubCut_card, balance] at hhi
  omega

end Pressure

/-- Vertex v has three distinct neighbours. -/
def Triple {W : Type} (H : SimpleGraph W) (v : W) : Prop :=
  ∃ a b c, H.Adj v a ∧ H.Adj v b ∧ H.Adj v c ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c

lemma Triple.degree {W : Type} [Fintype W] {H : SimpleGraph W} [DecidableRel H.Adj]
    {v : W} (h : Triple H v) : 3 ≤ H.degree v := by
  obtain ⟨a,b,c,ha,hb,hc,hab,hac,hbc⟩ := h
  have hs : ({a,b,c} : Finset W) ⊆ H.neighborFinset v := by
    intro x hx
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · simpa using ha
    · simpa using hb
    · simpa using hc
  rw [← card_neighborFinset_eq_degree]
  have hcard : ({a,b,c} : Finset W).card = 3 := by simp [hab,hac,hbc]
  exact hcard ▸ card_le_card hs

/-- Every position has a spoke and every endpoint has two distinct spokes. -/
def RowSafe (F : Inc T R n) : Prop :=
  (∀ r p, ∃ t, F r p t) ∧
  (∀ r p, p = 0 ∨ p = Fin.last n → ∃ t u, F r p t ∧ F r p u ∧ t ≠ u)

/-- Every hub meets at least three distinct path positions. -/
def HubSafe (F : Inc T R n) : Prop :=
  ∀ t, ∃ a b c : R × PathPos n, F a.1 a.2 t ∧ F b.1 b.2 t ∧ F c.1 c.2 t ∧
    a ≠ b ∧ a ≠ c ∧ b ≠ c

lemma all_triples [Fintype T] [Fintype R] {F : Inc T R n} {H : SimpleGraph (Vert T R n)}
    (balance : Fintype.card T = Fintype.card R) (npos : 0 < n)
    (sub : H ≤ frame F) (tough : IsTough H 1)
    (hs : HubSafe (spokes H)) (rs : RowSafe (spokes H)) :
    ∀ v, Triple H v := by
  rintro (t | ⟨r,p⟩)
  · obtain ⟨a,b,c,ha,hb,hc,hab,hac,hbc⟩ := hs t
    exact ⟨.inr a, .inr b, .inr c, ha, hb, hc, mt Sum.inr.inj hab,
      mt Sum.inr.inj hac, mt Sum.inr.inj hbc⟩
  by_cases hend : p = 0 ∨ p = Fin.last n
  · obtain ⟨t,u,ht,hu,htu⟩ := rs.2 r p hend
    obtain ⟨q, hq⟩ : ∃ q, H.Adj (.inr (r,p)) (.inr (r,q)) := by
      rcases hend with rfl | rfl
      · exact ⟨⟨1, by omega⟩,path_edge balance sub tough r _ _ rfl⟩
      · exact ⟨⟨n-1, by omega⟩, (path_edge balance sub tough r _ _ (by
          simp only [Fin.val_last]; omega)).symm⟩
    exact ⟨.inl t, .inl u, .inr (r,q), Adj.symm ht, Adj.symm hu, hq, mt Sum.inl.inj htu,
      by simp, by simp⟩
  · obtain ⟨t,ht⟩ := rs.1 r p
    have h0 : p.val ≠ 0 := fun h => hend (Or.inl (Fin.ext h))
    have hn : p.val ≠ n := fun h => hend (Or.inr (Fin.ext h))
    let a : PathPos n := ⟨p.val-1, by omega⟩
    let b : PathPos n := ⟨p.val+1, by omega⟩
    have ha := path_edge balance sub tough r a p (by dsimp [a]; omega)
    have hb := path_edge balance sub tough r p b rfl
    have hne : a ≠ b := by intro h; have := congrArg Fin.val h; dsimp [a,b] at this; omega
    exact ⟨.inl t, .inr (r,a), .inr (r,b), Adj.symm ht, ha.symm, hb,
      by simp, by simp, by simp [hne]⟩

theorem minimal_subgraph [Fintype T] [Fintype R] {F : Inc T R n}
    (balance : Fintype.card T = Fintype.card R) (many : 1 < Fintype.card R)
    (npos : 0 < n) (covered : ∀ r p, ∃ t, F r p t) (expand : Expands F)
    (safe : ∀ A : Inc T R n, (∀ r p t, A r p t → F r p t) → Expands A →
      HubSafe A ∧ RowSafe A) :
    ∃ H : SimpleGraph (Vert T R n), H ≤ frame F ∧ IsMinimallyTough H 1 ∧ ∀ v, Triple H v := by
  let S := {G : SimpleGraph (Vert T R n) | G ≤ frame F ∧ IsTough G 1}
  have hn : S.Nonempty := ⟨frame F, le_rfl, frame_tough balance covered expand⟩
  obtain ⟨H, ⟨sub,ht⟩, hmin⟩ := S.toFinite.exists_minimal hn
  have hsafe := safe (spokes H) (fun _ _ _ h => sub h) (pressure balance sub ht)
  refine ⟨H, sub, ⟨exact_one balance many sub ht, ?_⟩, all_triples balance npos sub ht hsafe.1 hsafe.2⟩
  intro e
  induction e using Sym2.ind with
  | _ x y =>
    intro he he'
    have hl := H.deleteEdges_le ({s(x,y)} : Set (Sym2 (Vert T R n)))
    have hh : H ≤ H.deleteEdges {s(x,y)} := hmin ⟨hl.trans sub, he'⟩ hl
    exact (deleteEdges_adj.mp (hh (show H.Adj x y from he))).2 (Set.mem_singleton _)

/-! Vertex cuts of size at most two. Work with arbitrary colorings that
are constant along surviving edges, using the same component-count lemmas. -/

lemma no_three {W : Type} {D : Finset W} (hd : D.card ≤ 2) {u v w : W}
    (hu : u ∈ D) (hv : v ∈ D) (hw : w ∈ D)
    (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w) : False := by
  have h : 2 < D.card := two_lt_card_iff.mpr ⟨u,v,w,hu,hv,hw,huv,huw,hvw⟩
  exact (not_lt_of_ge hd) h

/-- Path r has no deleted vertices. -/
def Intact (D : Finset (Vert T R n)) (r : R) : Prop :=
  ∀ p : PathPos n, Sum.inr (r,p) ∉ D

lemma intact_of_three {D : Finset (Vert T R n)} (hd : D.card ≤ 2) (a b c : R)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    Intact D a ∨ Intact D b ∨ Intact D c := by
  by_contra! h
  obtain ⟨ha,hb,hc⟩ := h
  unfold Intact at ha hb hc
  push Not at ha hb hc
  obtain ⟨p,hp⟩ := ha
  obtain ⟨q,hq⟩ := hb
  obtain ⟨s,hs⟩ := hc
  exact no_three hd hp hq hs (by simp [hab]) (by simp [hac]) (by simp [hbc])

/-- Every consecutive pair on each path is adjacent. -/
def Steps (H : SimpleGraph (Vert T R n)) : Prop :=
  ∀ (r : R) (p q : PathPos n), p.val + 1 = q.val →
    H.Adj (.inr (r,p)) (.inr (r,q))

section Colors
variable {D : Finset (Vert T R n)} {H : SimpleGraph (Vert T R n)}
    {C : Type} {f : Vert T R n → C}

lemma along (adj : Steps H) (hf : Respects H D f) (r : R) (p q : PathPos n)
    (hle : p.val ≤ q.val)
    (clear : ∀ a : PathPos n, p.val ≤ a.val → a.val ≤ q.val → Sum.inr (r,a) ∉ D) :
    f (.inr (r,p)) = f (.inr (r,q)) := by
  induction q using Fin.induction with
  | zero =>
    have he : p = 0 := Fin.ext (Nat.eq_zero_of_le_zero hle)
    rw [he]
  | succ q ih =>
    by_cases he : p = q.succ
    · rw [he]
    have hv : p.val ≠ q.succ.val := fun h => he (Fin.ext h)
    have hs : q.castSucc.val + 1 = q.succ.val := rfl
    have hq : p.val ≤ q.castSucc.val := by omega
    exact (ih hq (fun a ha hb => clear a ha (by omega))).trans
      (hf (clear q.castSucc hq (by omega)) (clear q.succ hle le_rfl) (adj _ _ _ hs))

lemma intact_eq (adj : Steps H) (hf : Respects H D f) {r : R} (h : Intact D r)
    (p q : PathPos n) : f (.inr (r,p)) = f (.inr (r,q)) := by
  rcases le_total p.val q.val with hp | hq
  · exact along adj hf r p q hp (fun a _ _ => h a)
  · exact (along adj hf r q p hq (fun a _ _ => h a)).symm

/-- A remaining piece of a damaged row can always reach a surviving hub.
If its own spoke hits a deletion, only one position could have been deleted,
so it can reach an endpoint, where two different spokes were forced. -/
lemma damaged_eq (adj : Steps H) (hf : Respects H D f) (hd : D.card ≤ 2)
    (safe : RowSafe (spokes H)) {c : C}
    (hc : ∀ t, Sum.inl t ∉ D → f (.inl t) = c)
    {r : R} (damaged : ¬ Intact D r) (p : PathPos n) (hp : Sum.inr (r,p) ∉ D) :
    f (.inr (r,p)) = c := by
  obtain ⟨t,ht⟩ := safe.1 r p
  by_cases h : Sum.inl t ∈ D
  · unfold Intact at damaged
    push Not at damaged
    obtain ⟨q,hq⟩ := damaged
    have clear (a : PathPos n) (ha : a.val ≠ q.val) : Sum.inr (r,a) ∉ D := by
      intro he
      exact no_three hd h hq he (by simp) (by simp) (by
        intro hi
        exact ha (congrArg Fin.val (congrArg Prod.snd (Sum.inr.inj hi)).symm))
    have endcolor (a : PathPos n) (ha : a = 0 ∨ a = Fin.last n)
        (live : Sum.inr (r,a) ∉ D) : f (.inr (r,a)) = c := by
      obtain ⟨x,y,hx,hy,hxy⟩ := safe.2 r a ha
      by_cases hxd : Sum.inl x ∈ D
      · have hyd : Sum.inl y ∉ D :=
          fun hy' => no_three hd hq hxd hy' (by simp) (by simp) (mt Sum.inl.inj hxy)
        exact (hf hyd live hy).symm.trans (hc y hyd)
      · exact (hf hxd live hx).symm.trans (hc x hxd)
    have hne : p.val ≠ q.val := by
      intro he
      exact hp (Fin.ext he ▸ hq)
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h0 : (0 : PathPos n).val = 0 := rfl
      exact (along adj hf r 0 p (Nat.zero_le _) (fun a _ ha => clear a (by omega))).symm.trans
        (endcolor 0 (Or.inl rfl) (clear 0 (by omega)))
    · have hlast : (Fin.last n).val = n := rfl
      have hp' : p.val ≤ n := Nat.le_of_lt_succ p.isLt
      exact (along adj hf r p (Fin.last n) hp' (fun a ha _ => clear a (by omega))).trans
        (endcolor _ (Or.inr rfl) (clear _ (by omega)))
  · exact (hf h hp ht).symm.trans (hc t h)

end Colors

lemma cut_at_three {W : Type} [Fintype W] {H : SimpleGraph W} [DecidableRel H.Adj]
    (many : 4 < Fintype.card W) (v : W) (hdeg : H.degree v = 3) :
    ∃ S : Set W, S.ncard = 3 ∧ 1 < numComponents H S := by
  let D := H.neighborFinset v
  have hd : D.card = 3 := (card_neighborFinset_eq_degree H v).trans hdeg
  have hv : v ∉ D := by simp [D]
  have small : (insert v D).card < (univ : Finset W).card := by
    rw [card_insert_of_notMem hv,hd,card_univ]
    exact many
  obtain ⟨w,_,hw⟩ := exists_mem_notMem_of_card_lt_card small
  rw [mem_insert,not_or] at hw
  have hf : Respects H D (fun x => decide (x = v)) := by
    intro x y hx hy a
    have h1 : x ≠ v := fun he => hy ((mem_neighborFinset H _ _).mpr (he ▸ a))
    have h2 : y ≠ v := fun he => hx ((mem_neighborFinset H _ _).mpr (he ▸ a.symm))
    simp [h1,h2]
  have hl := count_lower hf (univ : Finset Bool) (by
    rintro (_ | _) _
    · exact ⟨w,hw.2,by simp [hw.1]⟩
    · exact ⟨v,hv,by simp⟩)
  refine ⟨D,by rw [Set.ncard_coe_finset,hd],?_⟩
  simpa [Nat.succ_le_iff] using hl

/-! Sufficient conditions for a system of rows. Two special rows serve all
letter hubs. The other rows have endpoint hubs and paired internal positions. -/

section Board
variable {X Y I : Type} {k : ℕ}

/-- A path with k two-position cells between its endpoints. -/
abbrev Pos (k : ℕ) := PathPos (2*k+1)
/-- The four endpoint incidences, two for each end. -/
abbrev Side := Bool × Bool

/-- The left or right endpoint of a path. -/
def tip (k : ℕ) : Bool → Pos k
  | false => 0
  | true => Fin.last (2*k+1)

/-- The left or right position of cell s. -/
def slot (s : Fin k) (b : Bool) : Pos k :=
  ⟨2*s.val + (if b then 2 else 1), by split <;> omega⟩

lemma slot_step (s : Fin k) : (slot s false).val + 1 = (slot s true).val := by
  simp [slot]

lemma slot_ne_tip (s : Fin k) (b e : Bool) : slot s b ≠ tip k e := by
  intro he
  have hv := congrArg Fin.val he
  cases b <;> cases e <;> simp [slot, tip] at hv <;> omega

lemma slot_inj {s t : Fin k} {a b : Bool} (h : slot s a = slot t b) : s = t ∧ a = b := by
  have hv := congrArg Fin.val h
  cases a <;> cases b <;> simp [slot] at hv <;> first | omega | exact ⟨Fin.ext (by omega),rfl⟩

lemma tip_inj (k : ℕ) : Injective (tip k) := by
  rintro (a | a) (b | b) h
  all_goals first | rfl | have hv := congrArg Fin.val h; simp [tip] at hv

lemma pos_cases (p : Pos k) : (∃ e, p = tip k e) ∨ ∃ s b, p = slot s b := by
  by_cases h0 : p.val = 0
  · exact .inl ⟨false, Fin.ext h0⟩
  by_cases he : p.val = 2*k+1
  · exact .inl ⟨true, Fin.ext he⟩
  let s : Fin k := ⟨(p.val-1)/2, by omega⟩
  by_cases hs : p.val = 2*s.val + 1
  · exact .inr ⟨s,false, Fin.ext (by simpa [slot] using hs)⟩
  · exact .inr ⟨s,true, Fin.ext (by simp [slot,s]; dsimp [s] at hs; omega)⟩

/-- Classify a position by its endpoint or its internal cell. -/
def place (p : Pos k) : Bool ⊕ Fin k :=
  if h : p.val = 0 then .inl false else
  if he : p.val = 2*k+1 then .inl true else .inr ⟨(p.val-1)/2, by omega⟩

@[simp] lemma place_tip (e : Bool) : place (tip k e) = .inl e := by
  cases e <;> simp [place, tip]

@[simp] lemma place_slot (s : Fin k) (b : Bool) : place (slot s b) = .inr s := by
  have h0 : (slot s b).val ≠ 0 := fun h => slot_ne_tip s b false (Fin.ext h)
  have he : (slot s b).val ≠ 2*k+1 := fun h => slot_ne_tip s b true (Fin.ext h)
  simp only [place, h0, he, ↓reduceDIte, Sum.inr.injEq]
  apply Fin.ext
  cases b <;> simp [slot]; omega

lemma place_all {m : Pos k → Prop} {j : Bool ⊕ Fin k}
    (h : Active m) (same : ∀ p, m p → place p = j) : ∀ p, place p = j → m p := by
  intro p hp
  have uniqueTip : ∀ e, m (tip k e) → m p := by
    intro e he
    have hj := (same _ he).symm
    rw [place_tip] at hj
    rcases pos_cases p with ⟨b,rfl⟩ | ⟨s,b,rfl⟩
    · rw [place_tip, hj] at hp
      exact (Sum.inl.inj hp) ▸ he
    · rw [place_slot, hj] at hp
      contradiction
  rcases h with h | h | ⟨a,b,hab,ha,hb⟩
  · exact uniqueTip false h
  · exact uniqueTip true h
  rcases pos_cases a with ⟨e,rfl⟩ | ⟨s,c,rfl⟩
  · exact uniqueTip e ha
  rcases pos_cases b with ⟨e,rfl⟩ | ⟨t,d,rfl⟩
  · exact uniqueTip e hb
  have hs := same _ ha
  have ht := same _ hb
  rw [place_slot] at hs ht
  obtain rfl : s = t := Sum.inr.inj (hs.trans ht.symm)
  rcases pos_cases p with ⟨e,rfl⟩ | ⟨u,v,rfl⟩
  · rw [place_tip, ← hs] at hp
    contradiction
  rw [place_slot] at hp
  obtain rfl : u = s := Sum.inr.inj (hp.trans hs.symm)
  cases c <;> cases d <;> cases v <;> first | exact ha | exact hb | simp [slot] at hab

/-- Incidence data for ordinary and special rows of the construction. -/
structure Board (X Y I : Type) (k : ℕ) where
  edge : I → Side → X
  ink : I → Pos k → Y → Prop
  group : Y → Bool ⊕ Fin k

namespace Board
variable (B : Board X Y I k)

/-- Read all hub incidences from the board. -/
def attach : Inc (X ⊕ Y) (Bool ⊕ I) (2*k+1)
  | .inl _, _, .inl _ => False
  | .inl _, p, .inr y => place p = B.group y
  | .inr i, p, .inl x => ∃ a : Side, p = tip k a.1 ∧ B.edge i a = x
  | .inr i, p, .inr y => B.ink i p y

/-- Ordinary rows with at least one endpoint incidence in Z. -/
def ends [Fintype I] (Z : Finset X) : Finset I :=
  univ.filter fun i => ∃ a, B.edge i a ∈ Z

/-- Ordinary rows with two consecutive positions marked by letters of L. -/
def colors [Fintype I] (L : Finset Y) : Finset I :=
  univ.filter fun i => ∃ p q : Pos k, p.val + 1 = q.val ∧
    (∃ y ∈ L, B.ink i p y) ∧ (∃ z ∈ L, B.ink i q z)

@[simp] lemma mem_ends [Fintype I] {Z : Finset X} {i : I} :
    i ∈ B.ends Z ↔ ∃ a, B.edge i a ∈ Z := by simp [ends]

@[simp] lemma mem_colors [Fintype I] {L : Finset Y} {i : I} :
    i ∈ B.colors L ↔ ∃ p q : Pos k, p.val + 1 = q.val ∧
      (∃ y ∈ L, B.ink i p y) ∧ (∃ z ∈ L, B.ink i q z) := by simp [colors]

/-- A pair of letters that can only hit a single designated pair of positions,
including when the letters are selected in the opposite order or repeated. -/
def Private (i : I) (s : Fin k) (y z : Y) : Prop :=
  y ≠ z ∧ B.ink i (slot s false) y ∧ B.ink i (slot s true) z ∧
  ∀ (j : I) (p q : Pos k) (u v : Y), p.val + 1 = q.val →
    (u = y ∨ u = z) → (v = y ∨ v = z) →
    B.ink j p u → B.ink j q v →
    j = i ∧ p = slot s false ∧ q = slot s true ∧ u = y ∧ v = z

/-- Sufficient incidence, counting and private-pair conditions for the construction. -/
structure Good [Fintype X] [Fintype Y] [Fintype I] : Prop where
  balance : Fintype.card (X ⊕ Y) = Fintype.card (Bool ⊕ I)
  many : 9 < Fintype.card (X ⊕ Y)
  groups : ∀ j, ∃ y z, B.group y = j ∧ B.group z = j ∧ y ≠ z
  edge_inj : ∀ i, Injective (B.edge i)
  no_tip : ∀ i e y, ¬ B.ink i (tip k e) y
  cell : ∀ i s, ∃ y z, B.Private i s y z
  letter : ∀ y, ∃ i s z, B.Private i s y z ∨ B.Private i s z y
  spread : ∀ Z : Finset X, Z.Nonempty → Z.card + 7 ≤ (B.ends Z).card
  paint : ∀ L : Finset Y, L.Nonempty →
    (L.card ≤ 8 ∧ L.card ≤ (B.colors L).card + 1) ∨ B.colors L = univ
  line : ∀ i a, ∃ L : Finset Y, L.card = 8 ∧ (B.ends {B.edge i a}).card = 8 ∧
    ∀ j ∈ B.colors L, j ≠ i ∧ j ∈ B.ends {B.edge i a}

lemma active_tip {m : Pos k → Prop} {e : Bool} (h : m (tip k e)) : Active m := by
  cases e
  · exact Or.inl h
  · exact Or.inr (Or.inl h)

lemma active_group {m : Pos k → Prop} (j : Bool ⊕ Fin k)
    (h : ∀ p, place p = j → m p) : Active m := by
  rcases j with e | s
  · exact active_tip (h _ (place_tip e))
  · exact Or.inr (Or.inr ⟨_,_,slot_step s,h _ (place_slot s false),h _ (place_slot s true)⟩)

variable {B} [Fintype I]
variable {A : Inc (X ⊕ Y) (Bool ⊕ I) (2*k+1)}

lemma special (B : Board X Y I k) (Z : Finset X) {L : Finset Y} (hl : L.Nonempty) (b : Bool) :
    Sum.inl b ∈ lit B.attach (Z.disjSum L) := by
  obtain ⟨y, hy⟩ := hl
  apply mem_lit.mpr
  apply active_group (B.group y)
  exact fun _ he => ⟨.inr y, inr_mem_disjSum.mpr hy, he⟩

lemma end_lit (B : Board X Y I k) {Z : Finset X} (L : Finset Y) {i : I}
    (hi : i ∈ B.ends Z) : Sum.inr i ∈ lit B.attach (Z.disjSum L) := by
  obtain ⟨a, ha⟩ := B.mem_ends.mp hi
  exact mem_lit.mpr (active_tip (e := a.1)
    ⟨.inl (B.edge i a), inl_mem_disjSum.mpr ha, a, rfl, rfl⟩)

lemma color_lit (B : Board X Y I k) (Z : Finset X) {L : Finset Y} {i : I}
    (hi : i ∈ B.colors L) : Sum.inr i ∈ lit B.attach (Z.disjSum L) := by
  obtain ⟨p,q,hpq,⟨y,hy,hm⟩,z,hz,hn⟩ := B.mem_colors.mp hi
  exact mem_lit.mpr (Or.inr (Or.inr ⟨p,q,hpq,
    ⟨.inr y, inr_mem_disjSum.mpr hy, hm⟩, .inr z, inr_mem_disjSum.mpr hz, hn⟩))

variable [Fintype X] [Fintype Y]

lemma Good.expand (h : B.Good) : Expands B.attach := by
  intro U hU hn
  let Z := U.toLeft
  let L := U.toRight
  have hu : Z.disjSum L = U := toLeft_disjSum_toRight
  have hcard : Z.card + L.card = U.card := by rw [← card_disjSum, hu]
  have pos := card_pos.mpr hU
  have hlt := (card_lt_iff_ne_univ U).mpr hn
  by_cases hl : L.Nonempty
  · have sub : (univ : Finset Bool).disjSum (B.ends Z ∪ B.colors L) ⊆ lit B.attach U := by
      rw [← hu]
      rintro (b | i) hi
      · exact B.special Z hl b
      · rcases mem_union.mp (inr_mem_disjSum.mp hi) with he | hc
        · exact B.end_lit L he
        · exact B.color_lit Z hc
    apply lt_of_lt_of_le _ (card_le_card sub)
    rw [card_disjSum, card_univ, Fintype.card_bool]
    have a : (B.ends Z).card ≤ (B.ends Z ∪ B.colors L).card := card_le_card subset_union_left
    have b : (B.colors L).card ≤ (B.ends Z ∪ B.colors L).card := card_le_card subset_union_right
    rcases h.paint L hl with hsmall | hall
    · by_cases hz : Z.Nonempty
      · have := h.spread Z hz
        omega
      · have := not_nonempty_iff_eq_empty.mp hz
        have hz0 := card_eq_zero.mpr this
        omega
    · rw [hall] at b ⊢
      rw [card_univ] at b
      rw [h.balance, Fintype.card_sum, Fintype.card_bool] at hlt
      omega
  · have he : L.card = 0 := card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp hl)
    have hs := h.spread Z (card_pos.mp (by omega))
    have sub : (∅ : Finset Bool).disjSum (B.ends Z) ⊆ lit B.attach U := by
      rw [← hu]
      rintro (b | i) hi
      · simp at hi
      · exact B.end_lit L (inr_mem_disjSum.mp hi)
    apply lt_of_lt_of_le _ (card_le_card sub)
    rw [card_disjSum, card_empty]
    omega

lemma Good.ordinary (h : B.Good) (sub : A ≤ B.attach)
    {Z : Finset X} {L : Finset Y} {i : I}
    (hi : Sum.inr i ∈ lit A (Z.disjSum L)) :
    (∃ a, B.edge i a ∈ Z ∧ A (.inr i) (tip k a.1) (.inl (B.edge i a))) ∨
    ∃ (p q : Pos k) (u v : Y), p.val + 1 = q.val ∧ u ∈ L ∧ v ∈ L ∧
      A (.inr i) p (.inr u) ∧ A (.inr i) q (.inr v) := by
  let P := ∃ a, B.edge i a ∈ Z ∧ A (.inr i) (tip k a.1) (.inl (B.edge i a))
  by_cases hp : P
  · exact Or.inl hp
  have letter : ∀ p, hit A (Z.disjSum L) (.inr i) p → ∃ u ∈ L, A (.inr i) p (.inr u) := by
    rintro p ⟨x | u, ht, ha⟩
    · obtain ⟨a, rfl, rfl⟩ : ∃ a : Side, p = tip k a.1 ∧ B.edge i a = x := sub _ _ _ ha
      exact (hp ⟨a, inl_mem_disjSum.mp ht, ha⟩).elim
    · exact ⟨u, inr_mem_disjSum.mp ht, ha⟩
  have no : ∀ e, ¬ hit A (Z.disjSum L) (.inr i) (tip k e) := by
    intro e he
    obtain ⟨u,_,hm⟩ := letter _ he
    exact h.no_tip _ _ _ (sub _ _ _ hm)
  rcases mem_lit.mp hi with h0 | hl | ⟨p,q,hpq,ha,hb⟩
  · exact (no false h0).elim
  · exact (no true hl).elim
  · obtain ⟨u,hu,hua⟩ := letter _ ha
    obtain ⟨v,hv,hva⟩ := letter _ hb
    exact Or.inr ⟨p,q,u,v,hpq,hu,hv,hua,hva⟩

lemma Good.force (h : B.Good) (expand : Expands A)
    (U : Finset (X ⊕ Y)) (K : Finset (Bool ⊕ I)) (pos : 0 < U.card)
    (small : U.card ≤ 9) (bound : K.card ≤ U.card) {P : Prop}
    (imply : ∀ r ∈ lit A U, r ∈ K ∨ P) : P := by
  by_contra hn
  have ne := (card_lt_iff_ne_univ U).mp (lt_of_le_of_lt small h.many)
  have sub : lit A U ⊆ K := fun r hr => (imply r hr).resolve_right hn
  exact (not_lt_of_ge ((card_le_card sub).trans bound)) (expand U (card_pos.mp pos) ne)

lemma Good.no_repeat (h : B.Good) (i : I) (p q : Pos k) (y : Y)
    (hpq : p.val + 1 = q.val) (hp : B.ink i p y) (hq : B.ink i q y) : False := by
  obtain ⟨j,s,z,ht | ht⟩ := h.letter y
  · have hem := ht.2.2.2 i p q y y hpq (Or.inl rfl) (Or.inl rfl) hp hq
    exact ht.1 hem.2.2.2.2
  · have hem := ht.2.2.2 i p q y y hpq (Or.inr rfl) (Or.inr rfl) hp hq
    exact ht.1 hem.2.2.2.1.symm

/-- A singleton surviving letter forces all its spokes on both special rows. -/
lemma Good.force_special (h : B.Good) (sub : A ≤ B.attach) (expand : Expands A)
    (b : Bool) (p : Pos k) (y : Y) (hp : place p = B.group y) :
    A (.inl b) p (.inr y) := by
  let U := (∅ : Finset X).disjSum ({y} : Finset Y)
  apply h.force expand U {Sum.inl (!b)} (by simp [U]) (by simp [U]) (by simp [U])
  rintro (c | i) hi
  · by_cases he : c = b
    · subst c
      right
      have only : ∀ q, hit A U (.inl b) q → A (.inl b) q (.inr y) := by
        rintro q ⟨x | z, hz, hq⟩
        · simp [U] at hz
        · have hz' : z = y := by simpa [U] using hz
          exact hz' ▸ hq
      have same : ∀ q, hit A U (.inl b) q → place q = B.group y :=
        fun q hq => sub _ _ _ (only q hq)
      exact only p (place_all (mem_lit.mp hi) same p hp)
    · left
      have e : c = !b := by cases c <;> cases b <;> simp_all
      simp [e]
  · rcases h.ordinary sub hi with ⟨a,ha,_⟩ | ⟨u,v,z,w,huv,hz,hw,hu,hv⟩
    · simp at ha
    · obtain rfl := mem_singleton.mp hz
      obtain rfl := mem_singleton.mp hw
      exact (h.no_repeat i u v _ huv (sub _ _ _ hu) (sub _ _ _ hv)).elim

lemma Good.force_pair (h : B.Good) (sub : A ≤ B.attach) (expand : Expands A)
    {i : I} {s : Fin k} {y z : Y} (priv : B.Private i s y z) :
    A (.inr i) (slot s false) (.inr y) ∧ A (.inr i) (slot s true) (.inr z) := by
  let U := (∅ : Finset X).disjSum ({y,z} : Finset Y)
  have card : U.card = 2 := by simp only [U,card_disjSum,card_empty,card_pair priv.1,zero_add]
  apply h.force expand U ((univ : Finset Bool).disjSum ∅) (by omega) (by omega) (by simp [card])
  rintro (b | j) hj
  · exact Or.inl (by simp)
  · rcases h.ordinary sub hj with ⟨a,ha,_⟩ | ⟨p,q,u,v,hpq,hu,hv,ha,hb⟩
    · simp at ha
    · have hu' : u = y ∨ u = z := by simpa using hu
      have hv' : v = y ∨ v = z := by simpa using hv
      obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ :=
        priv.2.2.2 j p q u v hpq hu' hv' (sub _ _ _ ha) (sub _ _ _ hb)
      exact Or.inr ⟨ha,hb⟩

lemma Good.force_edge (h : B.Good) (sub : A ≤ B.attach) (expand : Expands A)
    (i : I) (a : Side) :
    A (.inr i) (tip k a.1) (.inl (B.edge i a)) := by
  obtain ⟨L,hL,he,hc⟩ := h.line i a
  let Z : Finset X := {B.edge i a}
  have hi : i ∈ B.ends Z := B.mem_ends.mpr ⟨a, mem_singleton_self _⟩
  let U := Z.disjSum L
  let K := (univ : Finset Bool).disjSum ((B.ends Z).erase i)
  have card : U.card = 9 := by simp [U,Z,hL]
  have bound : K.card ≤ U.card := by
    rw [card, show K = _ from rfl, card_disjSum, card_univ, Fintype.card_bool,
      card_erase_of_mem hi]
    change (B.ends Z).card = 8 at he
    omega
  apply h.force expand U K (by omega) (by omega) bound
  rintro (b | j) hj
  · exact Or.inl (by simp [K])
  · rcases h.ordinary sub hj with ⟨a',ha',hm⟩ | ⟨p,q,u,v,hpq,hu,hv,ha,hb⟩
    · by_cases hji : j = i
      · subst j
        obtain rfl : a' = a := h.edge_inj i (mem_singleton.mp ha')
        exact Or.inr hm
      · exact Or.inl (inr_mem_disjSum.mpr (mem_erase.mpr ⟨hji,B.mem_ends.mpr ⟨a',ha'⟩⟩))
    · have hcol := (B.mem_colors (i := j) (L := L)).mpr
        ⟨p,q,hpq,⟨u,hu,sub _ _ _ ha⟩,v,hv,sub _ _ _ hb⟩
      exact Or.inl (inr_mem_disjSum.mpr (mem_erase.mpr (hc j hcol)))

lemma Good.rows (h : B.Good) (sub : A ≤ B.attach) (expand : Expands A) :
    RowSafe A := by
  have tips : ∀ r e, ∃ t u, A r (tip k e) t ∧ A r (tip k e) u ∧ t ≠ u := by
    rintro (b | i) e
    · obtain ⟨y,z,hy,hz,hyz⟩ := h.groups (.inl e)
      exact ⟨.inr y,.inr z,h.force_special sub expand b _ _ ((place_tip e).trans hy.symm),
        h.force_special sub expand b _ _ ((place_tip e).trans hz.symm), mt Sum.inr.inj hyz⟩
    · exact ⟨_,_,h.force_edge sub expand i (e,false),h.force_edge sub expand i (e,true),
        fun he => (by have := h.edge_inj i (Sum.inl.inj he); simp at this)⟩
  constructor
  · intro r p
    rcases pos_cases p with ⟨e,rfl⟩ | ⟨s,b,rfl⟩
    · obtain ⟨t,_,ht,_⟩ := tips r e
      exact ⟨t,ht⟩
    rcases r with c | i
    · obtain ⟨y,_,hy,_⟩ := h.groups (.inr s)
      exact ⟨.inr y,h.force_special sub expand c _ _ ((place_slot s b).trans hy.symm)⟩
    · obtain ⟨y,z,pr⟩ := h.cell i s
      obtain ⟨hy,hz⟩ := h.force_pair sub expand pr
      cases b
      · exact ⟨_,hy⟩
      · exact ⟨_,hz⟩
  · rintro r p (rfl | rfl)
    · exact tips r false
    · exact tips r true

lemma Good.hubs (h : B.Good) (sub : A ≤ B.attach) (expand : Expands A) :
    HubSafe A := by
  rintro (x | y)
  · have large := h.spread {x} (singleton_nonempty x)
    have ht : 2 < (B.ends {x}).card := by omega
    obtain ⟨i,j,l,hi,hj,hl,hij,hil,hjl⟩ := two_lt_card_iff.mp ht
    have f : ∀ u ∈ B.ends {x}, ∃ p, A (.inr u) p (.inl x) := by
      intro u hu
      obtain ⟨a,ha⟩ := B.mem_ends.mp hu
      exact ⟨tip k a.1, (mem_singleton.mp ha) ▸ h.force_edge sub expand u a⟩
    obtain ⟨p,hp⟩ := f _ hi
    obtain ⟨q,hq⟩ := f _ hj
    obtain ⟨r,hr⟩ := f _ hl
    exact ⟨(.inr i,p),(.inr j,q),(.inr l,r),hp,hq,hr,
      by simp [hij],by simp [hil],by simp [hjl]⟩
  · obtain ⟨p,hp⟩ : ∃ p : Pos k, place p = B.group y := by
      cases B.group y with
      | inl e => exact ⟨_,place_tip e⟩
      | inr s => exact ⟨_,place_slot s false⟩
    obtain ⟨i,s,z,pr⟩ := h.letter y
    obtain ⟨q,hq⟩ : ∃ q, A (.inr i) q (.inr y) := by
      rcases pr with pr | pr
      · exact ⟨_, (h.force_pair sub expand pr).1⟩
      · exact ⟨_, (h.force_pair sub expand pr).2⟩
    exact ⟨(.inl false,p),(.inl true,p),(.inr i,q),h.force_special sub expand false p y hp,
      h.force_special sub expand true p y hp,hq,by simp,by simp,by simp⟩

/-- At an ordinary left endpoint the only possible neighbours are the two
endpoint hubs and the next position of the same path. -/
lemma Good.tip_upper (h : B.Good)
    {H : SimpleGraph (Vert (X ⊕ Y) (Bool ⊕ I) (2*k+1))} [DecidableRel H.Adj]
    (sub : H ≤ frame B.attach) (i : I) :
    H.degree (.inr (.inr i, tip k false)) ≤ 3 := by
  let q : Pos k := ⟨1,by omega⟩
  let v : Vert (X ⊕ Y) (Bool ⊕ I) (2*k+1) := .inr (.inr i, tip k false)
  let N : Finset (Vert (X ⊕ Y) (Bool ⊕ I) (2*k+1)) :=
    {.inl (.inl (B.edge i (false,false))), .inl (.inl (B.edge i (false,true))),
      .inr (.inr i, q)}
  have hs : H.neighborFinset v ⊆ N := by
    rintro (x | ⟨r,p⟩) hx
    · have ha := sub ((mem_neighborFinset H _ _).mp hx)
      cases x with
      | inl x =>
        obtain ⟨⟨a,b⟩,he,rfl⟩ := ha
        have hh : false = a := tip_inj k he
        subst a
        cases b <;> simp [N]
      | inr y => exact (h.no_tip i false y ha).elim
    · have ha := sub ((mem_neighborFinset H _ _).mp hx)
      change Sum.inr i = r ∧ (0 + 1 = p.val ∨ p.val + 1 = 0) at ha
      obtain ⟨rfl,hp⟩ := ha
      have he : p = q := Fin.ext (show p.val = 1 by omega)
      simp [N, he]
  have hne : B.edge i (false,false) ≠ B.edge i (false,true) :=
    (h.edge_inj i).ne (by decide)
  have hn : N.card = 3 := by simp [N,hne]
  rw [← card_neighborFinset_eq_degree]
  exact (card_le_card hs).trans hn.le

/-- A finite set of incidence conditions giving a counterexample. -/
theorem Good.counterexample (h : B.Good) :
    ∃ H : SimpleGraph (Vert (X ⊕ Y) (Bool ⊕ I) (2*k+1)),
      H ≤ frame B.attach ∧ IsMinimallyTough H 1 ∧ ∀ v, Triple H v := by
  have ht : 1 < Fintype.card (Bool ⊕ I) := by rw [← h.balance]; have := h.many; omega
  have cover := (h.rows (A := B.attach) le_rfl h.expand).1
  exact minimal_subgraph h.balance ht (by omega) cover h.expand
    (fun _ sub expand => ⟨h.hubs sub expand, h.rows sub expand⟩)

/-- Two ordinary rows share a letter if their forced incidences meet a
common letter hub. -/
def Share (A : Inc (X ⊕ Y) (Bool ⊕ I) (2*k+1)) (i j : I) : Prop :=
  ∃ (y : Y) (p q : Pos k), A (.inr i) p (.inr y) ∧ A (.inr j) q (.inr y)

/-- Each ordinary row meets three letters and any two rows link through another row. -/
structure Mesh (A : Inc (X ⊕ Y) (Bool ⊕ I) (2*k+1)) : Prop where
  supply : ∀ i, ∃ g : Fin 3 → Y, Injective g ∧ ∀ u, ∃ p, A (.inr i) p (.inr (g u))
  links : ∀ i j, ∃ m, Share A i m ∧ Share A m j

/-- A surviving special row connects all surviving letter hubs. If both
special rows lose a position then all other vertices survive, and the
shared letters suffice to connect the ordinary rows to one another. -/
lemma Good.survives (h : B.Good) (base : I)
    {H : SimpleGraph (Vert (X ⊕ Y) (Bool ⊕ I) (2*k+1))}
    (sub : H ≤ frame B.attach) (ht : IsTough H 1) (mesh : Mesh (spokes H))
    (S : Set (Vert (X ⊕ Y) (Bool ⊕ I) (2*k+1))) (hs : S.ncard ≤ 2) :
    numComponents H S ≤ 1 := by
  let D := S.toFinset
  have hd : D.card ≤ 2 := by simpa [D,Set.ncard_eq_toFinset_card'] using hs
  have adj : Steps H := path_edge h.balance sub ht
  have inc : spokes H ≤ B.attach := fun _ _ _ hx => sub hx
  have ex := pressure h.balance sub ht
  have specialSpoke (b : Bool) (y : Y) : ∃ p, spokes H (.inl b) p (.inr y) := by
    have hp : ∃ p : Pos k, place p = B.group y := by
      cases B.group y with
      | inl e => exact ⟨_,place_tip e⟩
      | inr s => exact ⟨_,place_slot s false⟩
    obtain ⟨p,hp⟩ := hp
    exact ⟨p,h.force_special inc ex b p y hp⟩
  have spare (i : I) : ∃ y p, Sum.inl (Sum.inr y) ∉ D ∧ spokes H (.inr i) p (.inr y) := by
    obtain ⟨g,inj,hg⟩ := mesh.supply i
    have hy : ∃ u, Sum.inl (Sum.inr (g u)) ∉ D := by
      by_contra! all
      exact no_three hd (all 0) (all 1) (all 2)
        (by simp [inj.eq_iff]) (by simp [inj.eq_iff]) (by simp [inj.eq_iff])
    obtain ⟨u,hu⟩ := hy
    obtain ⟨p,hp⟩ := hg u
    exact ⟨g u,p,hu,hp⟩
  rw [← Set.coe_toFinset S]
  apply count_upper
  intro C f hf
  have uniform : ∃ c : C,
      (∀ i, Intact D (.inr i) → ∀ p, f (.inr (.inr i,p)) = c) ∧
      (∀ b, Intact D (.inl b) → ∀ p, f (.inr (.inl b,p)) = c) ∧
      ∀ y, Sum.inl (Sum.inr y) ∉ D → f (.inl (.inr y)) = c := by
    by_cases good : ∃ b, Intact D (.inl b)
    · obtain ⟨b,hb⟩ := good
      let c := f (.inr (.inl b,0))
      have hy (y : Y) (live : Sum.inl (Sum.inr y) ∉ D) : f (.inl (.inr y)) = c := by
        obtain ⟨p,hp⟩ := specialSpoke b y
        exact (hf live (hb p) hp).trans (intact_eq adj hf hb p 0)
      refine ⟨c,?_,?_,hy⟩
      · intro i hi p
        obtain ⟨y,q,live,hq⟩ := spare i
        exact (intact_eq adj hf hi p q).trans ((hf live (hi q) hq).symm.trans (hy y live))
      · intro a ha p
        obtain ⟨y,_,live,_⟩ := spare base
        obtain ⟨q,hq⟩ := specialSpoke a y
        exact (intact_eq adj hf ha p q).trans ((hf live (ha q) hq).symm.trans (hy y live))
    · push Not at good
      have left := good false
      have right := good true
      unfold Intact at left right
      push Not at left right
      obtain ⟨p,hp⟩ := left
      obtain ⟨q,hq⟩ := right
      have live (y : Y) : Sum.inl (Sum.inr y) ∉ D :=
        fun hy => no_three hd hp hq hy (by simp) (by simp) (by simp)
      have hi (i : I) : Intact D (.inr i) :=
        fun _ hv => no_three hd hp hq hv (by simp) (by simp) (by simp)
      have link {i j : I} (a : Share (spokes H) i j) :
          f (.inr (.inr i,0)) = f (.inr (.inr j,0)) := by
        obtain ⟨y,u,v,hu,hv⟩ := a
        calc
          _ = f (.inr (.inr i,u)) := intact_eq adj hf (hi i) 0 u
          _ = f (.inl (.inr y)) := (hf (live y) (hi i u) hu).symm
          _ = f (.inr (.inr j,v)) := hf (live y) (hi j v) hv
          _ = _ := intact_eq adj hf (hi j) v 0
      let c := f (.inr (.inr base,0))
      have ho (i : I) (p : Pos k) : f (.inr (.inr i,p)) = c := by
        obtain ⟨m,him,hmb⟩ := mesh.links i base
        exact (intact_eq adj hf (hi i) p 0).trans ((link him).trans (link hmb))
      refine ⟨c,fun i _ => ho i,fun b hb => (good b hb).elim,?_⟩
      intro y hy
      obtain ⟨i,s,z,pr⟩ := h.letter y
      rcases pr with pr | pr
      · exact (hf hy (hi i _) (h.force_pair inc ex pr).1).trans (ho i _)
      · exact (hf hy (hi i _) (h.force_pair inc ex pr).2).trans (ho i _)
  obtain ⟨c,ho,hspec,hy⟩ := uniform
  have hubcolor (t : X ⊕ Y) (live : Sum.inl t ∉ D) : f (.inl t) = c := by
    rcases t with x | y
    · have large := h.spread {x} (singleton_nonempty x)
      have ht' : 2 < (B.ends {x}).card := by omega
      obtain ⟨i,j,l,hi,hj,hl,hij,hil,hjl⟩ := two_lt_card_iff.mp ht'
      have colored (r : I) (hr : r ∈ B.ends {x}) (ok : Intact D (.inr r)) :
          f (.inl (.inl x)) = c := by
        obtain ⟨a,ha⟩ := B.mem_ends.mp hr
        have hx : spokes H (.inr r) (tip k a.1) (.inl x) :=
          (mem_singleton.mp ha) ▸ h.force_edge inc ex r a
        exact (hf live (ok _) hx).trans (ho r ok _)
      rcases intact_of_three hd (.inr i) (.inr j) (.inr l) (mt Sum.inr.inj hij)
        (mt Sum.inr.inj hil) (mt Sum.inr.inj hjl) with ok | ok | ok
      · exact colored i hi ok
      · exact colored j hj ok
      · exact colored l hl ok
    · exact hy y live
  refine ⟨{c},by simp,?_⟩
  intro v hv
  apply mem_singleton.mpr
  rcases v with t | ⟨r,p⟩
  · exact hubcolor t hv
  by_cases hr : Intact D r
  · rcases r with b | i
    · exact hspec b hr p
    · exact ho i hr p
  · exact damaged_eq adj hf hd (h.rows inc ex) hubcolor hr p hv

end Board
end Board

/-! The concrete incidence geometry. A point of X lies in a 4 by 4 array.
Each row or column of an array labels four ordinary paths. -/
namespace Grid

-- Keep cardinality proofs symbolic, without unfolding enormous finite enumerations.
attribute [local irreducible] Board.colors Board.ends

/-- Indices of the four-by-four endpoint arrays. -/
abbrev Base := Fin (8^7)
/-- Endpoint hubs, indexed by array and two coordinates. -/
abbrev X := Base × Fin 4 × Fin 4
/-- Ordinary rows indexed by an endpoint hub and an orientation bit. -/
abbrev I := X × Bool
/-- Main letters with a layer and seven coordinates modulo eight. -/
abbrev M := Fin 8 × (Fin 7 → Fin 8)
/-- Directions specifying the coordinates that increase with the layer. -/
abbrev Dir := Fin 7 → Bool
/-- A direction and seven intercepts. -/
abbrev Line := Dir × (Fin 7 → Fin 8)
/-- Indices of reserved groups. -/
abbrev Gp := Fin (2^10)
/-- The data word of a reserved letter. -/
abbrev Bits := Fin 13 → Bool
/-- All letter hubs, split into main, reserved and two extra letters. -/
abbrev Y := M ⊕ (Gp × Bool × Bits) ⊕ Bool

/-- Include a main letter among the letter hubs. -/
def mainY (m : M) : Y := .inl m
/-- The reserved letter of group g, side b and data word v. -/
def res (g : Gp) (b : Bool) (v : Bits) : Y := .inr (.inl (g,b,v))
/-- One of two extra letter hubs. -/
def extY (b : Bool) : Y := .inr (.inr b)

lemma card_X : Fintype.card X = 2 * 8^8 := by
  simp only [X, Base, Fintype.card_prod, Fintype.card_fin]
  rfl

lemma card_I : Fintype.card I = 4 * 8^8 := by
  rw [Fintype.card_prod, card_X, Fintype.card_bool]
  rfl

lemma card_M : Fintype.card M = 8^8 := by
  simp only [M, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
  rfl

lemma card_sum_eq {A B : Type} [Fintype A] [Fintype B] {a b : ℕ}
    (ha : Fintype.card A = a) (hb : Fintype.card B = b) : Fintype.card (A ⊕ B) = a+b :=
  (Fintype.card_sum.trans (congrArg₂ Nat.add ha hb))

lemma card_prod_eq {A B : Type} [Fintype A] [Fintype B] {a b : ℕ}
    (ha : Fintype.card A = a) (hb : Fintype.card B = b) : Fintype.card (A × B) = a*b :=
  by rw [Fintype.card_prod, ha, hb]

lemma card_bits : Fintype.card Bits = 2^13 := by
  rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]

lemma card_Y : Fintype.card Y = 2 * 8^8 + 2 := by
  have h := card_sum_eq card_M (card_sum_eq
    (card_prod_eq (Fintype.card_fin (2^10)) (card_prod_eq Fintype.card_bool card_bits))
    Fintype.card_bool)
  exact h

lemma counts : Fintype.card (X ⊕ Y) = Fintype.card (Bool ⊕ I) :=
  (card_sum_eq card_X card_Y).trans (card_sum_eq Fintype.card_bool card_I).symm

/-- Number the four endpoint incidences. -/
def sideNum : Side ≃ Fin 4 :=
  Fintype.equivOfCardEq (by simp [Side])

/-- Index the eight incident rows by orientation and copy. -/
def tag : Fin 8 ≃ Bool × Fin 4 :=
  Fintype.equivOfCardEq (by simp)

/-- The endpoint hub at a specified incidence of an ordinary row. -/
def edge (i : I) (a : Side) : X :=
  if i.2 then (i.1.1,sideNum a,i.1.2.2) else (i.1.1,i.1.2.1,sideNum a)

/-- Row incident with x for a chosen orientation and copy. -/
def label (x : X) (c : Bool × Fin 4) : I :=
  if c.1 then ((x.1,c.2,x.2.2),true) else ((x.1,x.2.1,c.2),false)

/-- The row with local index a at endpoint hub x. -/
def incident (x : X) (a : Fin 8) : I := label x (tag a)

/-- The index of row i among the eight rows at each incident hub. -/
def index (i : I) : Fin 8 :=
  tag.symm (i.2, if i.2 then i.1.2.1 else i.1.2.2)

/-- The incidence of x on its row of local index a. -/
def sideAt (x : X) (a : Fin 8) : Side :=
  sideNum.symm (if (tag a).1 then x.2.1 else x.2.2)

lemma edge_inj (i : I) : Injective (edge i) := by
  intro a b h
  cases hi : i.2 <;> simp [edge, hi] at h <;> exact h

@[simp] lemma index_incident (x : X) (a : Fin 8) : index (incident x a) = a := by
  cases h : (tag a).1 <;> simp [incident, label, index, h] <;>
    apply tag.injective <;> simp [Prod.ext_iff, h]

@[simp] lemma edge_incident (x : X) (a : Fin 8) :
    edge (incident x a) (sideAt x a) = x := by
  cases h : (tag a).1 <;> simp [edge, incident, label, sideAt, h]

@[simp] lemma incident_edge (i : I) (a : Side) : incident (edge i a) (index i) = i := by
  rcases i with ⟨x, b⟩
  cases b <;> simp [incident, label, edge, index]

lemma incident_inj (x : X) : Injective (incident x) :=
  fun a b h => by simpa using congrArg index h

/-- The ordinary rows having an endpoint attached to a hub of Z. -/
def D (Z : Finset X) : Finset I := univ.filter fun i => ∃ a, edge i a ∈ Z

@[simp] lemma mem_D {Z : Finset X} {i : I} : i ∈ D Z ↔ ∃ a, edge i a ∈ Z := by
  simp [D]

lemma D_single (x : X) : D {x} = univ.image (incident x) := by
  apply Finset.ext
  intro i
  rw [mem_D, mem_image]
  simp only [mem_singleton, mem_univ, true_and]
  constructor
  · rintro ⟨a,rfl⟩
    exact ⟨index i,incident_edge i a⟩
  · rintro ⟨a,rfl⟩
    exact ⟨sideAt x a,edge_incident x a⟩

lemma D_card (x : X) : (D {x}).card = 8 := by
  rw [D_single,card_image_of_injective _ (incident_inj x),card_univ,Fintype.card_fin]

/-- Project a hub to its array row or column. -/
def pr (b : Bool) (x : X) : Base × Fin 4 := (x.1, if b then x.2.2 else x.2.1)

/-- The row label built from a projected hub and a copy index. -/
def joinLabel (b : Bool) (u : (Base × Fin 4) × Fin 4) : I :=
  if b then ((u.1.1,u.2,u.1.2),true) else ((u.1.1,u.1.2,u.2),false)

lemma join_inj (b : Bool) : Injective (joinLabel b) := by
  rintro ⟨⟨x,u⟩,v⟩ ⟨⟨y,w⟩,z⟩ he
  cases b <;> simp [joinLabel] at he <;> simp_all

/-- Labels in a fixed orientation meeting Z. -/
def projLabels (Z : Finset X) (b : Bool) : Finset I :=
  ((Z.image (pr b)) ×ˢ (univ : Finset (Fin 4))).image (joinLabel b)

lemma proj_card (Z : Finset X) (b : Bool) :
    (projLabels Z b).card = (Z.image (pr b)).card * 4 := by
  rw [projLabels,card_image_of_injective _ (join_inj b),card_product,card_univ,Fintype.card_fin]

lemma proj_sub (Z : Finset X) (b : Bool) : projLabels Z b ⊆ D Z := by
  rw [projLabels, Finset.image_subset_iff]
  rintro ⟨u,v⟩ h
  have h' : u ∈ Z.image (pr b) := (mem_product.mp h).1
  rw [mem_image] at h'
  let x := h'.choose
  have hx : x ∈ Z := h'.choose_spec.1
  have heq : pr b x = u := h'.choose_spec.2
  rw [← heq]
  have he : edge (joinLabel b (pr b x,v)) (sideNum.symm (if b then x.2.1 else x.2.2)) = x := by
    cases b <;> simp [joinLabel, edge, pr]
  rw [mem_D]
  exact ⟨sideNum.symm (if b then x.2.1 else x.2.2), by rw [he]; exact hx⟩

lemma D_spread (Z : Finset X) (hz : Z.Nonempty) : Z.card + 7 ≤ (D Z).card := by
  have both : Z ×ˢ (univ : Finset Bool) ⊆ D Z := by
    rintro ⟨x,b⟩ h
    have hx := (mem_product.mp h).1
    have he : edge (x,b) (sideNum.symm (if b then x.2.1 else x.2.2)) = x := by
      cases b <;> simp [edge]
    rw [mem_D]
    exact ⟨sideNum.symm (if b then x.2.1 else x.2.2), by rw [he]; exact hx⟩
  have h2 := card_le_card both
  rw [card_product, card_univ, Fintype.card_bool] at h2
  have hd : Disjoint (projLabels Z false) (projLabels Z true) := by
    apply Finset.disjoint_left.mpr
    intro i hi hj
    rw [projLabels, mem_image] at hi hj
    obtain ⟨u,_,rfl⟩ := hi
    obtain ⟨v,_,he⟩ := hj
    simp [joinLabel] at he
  have h4 := card_le_card (union_subset (proj_sub Z false) (proj_sub Z true))
  rw [card_union_of_disjoint hd, proj_card, proj_card] at h4
  let a := (Z.image (pr false)).card
  let b := (Z.image (pr true)).card
  have ha : 0 < a := card_pos.mpr (hz.image _)
  have hb : 0 < b := card_pos.mpr (hz.image _)
  have hp : Z.card ≤ a*b := by
    let f := fun x => (pr false x, pr true x)
    have hi : Injective f := by
      rintro ⟨u,v,w⟩ ⟨u',v',w'⟩ h
      simp [f,pr] at h
      simp_all
    rw [← card_product, ← card_image_of_injective Z hi]
    apply card_le_card
    intro p h
    obtain ⟨x,hx,rfl⟩ := mem_image.mp h
    exact mem_product.mpr ⟨mem_image_of_mem _ hx,mem_image_of_mem _ hx⟩
  change a*4+b*4 ≤ (D Z).card at h4
  by_cases h : a+b ≥ 4
  · omega
  by_cases he : a = 1
  · rw [he,one_mul] at hp; omega
  have he' : b = 1 := by omega
  rw [he',mul_one] at hp
  omega

/-- Each of the seven coordinates is either constant or increases with the
first coordinate, giving 128 directions on just 8^8 points. For each direction
there are 8^7 lines. Their total number is exactly 8 times the size of X. -/
def lineCode : (X × Fin 8) ≃ Line :=
  Fintype.equivOfCardEq (by
    have left := card_prod_eq card_X (Fintype.card_fin 8)
    have hd : Fintype.card Dir = 2^7 := by
      rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    have h7 : Fintype.card (Fin 7 → Fin 8) = 8 ^ 7 := by
      rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
    exact left.trans (card_prod_eq hd h7).symm)

/-- The point in layer a of a specified line. -/
def point (l : Line) (a : Fin 8) : M :=
  (a,fun j => if l.1 j then l.2 j + a else l.2 j)

lemma point_inj (l : Line) : Injective (point l) :=
  fun _ _ h => congrArg Prod.fst h

lemma same_line {l l' : Line} {a b c d : Fin 8}
    (hab : a ≠ b) (h : point l a = point l' c) (h' : point l b = point l' d) :
    l = l' ∧ a = c ∧ b = d := by
  have hac : a = c := congrArg Prod.fst h
  have hbd : b = d := congrArg Prod.fst h'
  subst c d
  have aux (j : Fin 7) : l.1 j = l'.1 j ∧ l.2 j = l'.2 j := by
    have x := congrFun (congrArg Prod.snd h) j
    have y := congrFun (congrArg Prod.snd h') j
    cases hl : l.1 j <;> cases hr : l'.1 j <;> simp [point,hl,hr] at x y ⊢
    · exact x
    · exact hab (add_left_cancel (x.symm.trans y))
    · exact hab (add_left_cancel (x.trans y.symm))
    · exact x
  exact ⟨Prod.ext (funext fun j => (aux j).1) (funext fun j => (aux j).2),rfl,rfl⟩

/-- Per coordinate the two points agree in the constant or the translated projection. -/
def NearM (f g : M) : Prop :=
  ∀ j, f.2 j = g.2 j ∨ f.2 j - f.1 = g.2 j - g.1

lemma NearM.symm {f g : M} (h : NearM f g) : NearM g f :=
  fun j => (h j).imp Eq.symm Eq.symm

lemma NearM.first_ne {f g : M} (h : NearM f g) (he : f ≠ g) : f.1 ≠ g.1 := by
  intro ha
  apply he
  refine Prod.ext ha (funext fun j => ?_)
  rcases h j with hj | hj
  · exact hj
  · rw [ha] at hj
    exact sub_left_inj.mp hj

/-- Two compatible letters, including the possibility of equality. -/
def Near : Y → Y → Prop
  | .inl f, .inl g => NearM f g
  | .inr (.inl (g,a,v)), .inr (.inl (h,b,w)) => g = h ∧ (a ≠ b ∨ v = w)
  | .inr (.inr _), .inr (.inr _) => True
  | _, _ => False

lemma near_self (y : Y) : Near y y := by
  rcases y with m | ⟨g,b,v⟩ | e
  · exact fun _ => Or.inl rfl
  · exact ⟨rfl,Or.inr rfl⟩
  · trivial

lemma Near.symm {u v : Y} (h : Near u v) : Near v u := by
  rcases u with f | ⟨g,b,x⟩ | e <;> rcases v with m | ⟨k,c,y⟩ | d <;>
    simp only [Near] at h ⊢
  · exact NearM.symm h
  · exact ⟨h.1.symm,h.2.imp Ne.symm Eq.symm⟩

lemma near_line (l : Line) (a b : Fin 8) : Near (mainY (point l a)) (mainY (point l b)) := by
  change NearM _ _
  intro j
  cases h : l.1 j <;> simp [point,h]

/-- Any point compatible with both members of a distinct compatible pair
lies on the same line. A coordinate where the pair differ fixes slope one.
When they agree, their translated coordinates differ, forcing slope zero. -/
lemma line_through (f g : M) (hd : f.1 ≠ g.1) (fg : NearM f g) :
    ∃ l : Line, ∀ m : M, NearM f m → NearM g m → point l m.1 = m := by
  let l : Line := (fun j => decide (f.2 j ≠ g.2 j),
    fun j => if f.2 j = g.2 j then f.2 j else f.2 j - f.1)
  refine ⟨l,?_⟩
  intro m fm gm
  refine Prod.ext rfl (funext fun j => ?_)
  by_cases he : f.2 j = g.2 j
  · simp only [point,l,he,ne_eq,not_true_eq_false,decide_false,Bool.false_eq_true,↓reduceIte]
    by_contra hne
    have h1 := (fm j).resolve_left (he.symm ▸ hne)
    have h2 := (gm j).resolve_left hne
    rw [he] at h1
    exact hd (sub_right_inj.mp (h1.trans h2.symm))
  · have hs := (fg j).resolve_left he
    have hm : f.2 j - f.1 = m.2 j - m.1 := by
      rcases fm j with h | h
      · exact hs.trans ((gm j).resolve_left (fun hy => he (h.trans hy.symm)))
      · exact h
    simp [point,l,he,hm]

/-- An increasing pair of layer indices. -/
abbrev Pair8 := {p : Fin 8 × Fin 8 // p.1 < p.2}
/-- A logical grid pair specified by an endpoint incidence and two layers. -/
abbrev Spec := Side × Pair8


/-- Ordinary row responsible for pairs of line l starting at layer a. -/
def owner (l : Line) (a : Fin 8) : I :=
  incident (lineCode.symm l).1 ((lineCode.symm l).2 + (a + 1))

lemma owner_inj (l : Line) : Injective (owner l) := by
  intro a b h
  exact add_right_cancel (add_left_cancel (incident_inj _ h))

/-- The line used by logical grid pair s on row i. -/
def source (i : I) (s : Spec) : Line :=
  lineCode (edge i s.1, index i - (s.2.val.1 + 1))

/-- Left main letter of a grid pair. -/
def fstM (i : I) (s : Spec) : M := point (source i s) s.2.val.1
/-- Right main letter of a grid pair. -/
def sndM (i : I) (s : Spec) : M := point (source i s) s.2.val.2

lemma owner_source (i : I) (s : Spec) : owner (source i s) s.2.val.1 = i := by
  simp only [owner, source, Equiv.symm_apply_apply, sub_add_cancel, incident_edge]

lemma source_unique {i j : I} {s t : Spec}
    (hf : fstM i s = fstM j t) (hg : sndM i s = sndM j t) : i = j ∧ s = t := by
  obtain ⟨hl,ha,hb⟩ := same_line (ne_of_lt s.2.property) hf hg
  have hij : i = j := by
    calc
      i = owner (source i s) s.2.val.1 := (owner_source _ _).symm
      _ = owner (source j t) t.2.val.1 := by rw [hl,ha]
      _ = j := owner_source _ _
  subst j
  have hex : edge i s.1 = edge i t.1 := congrArg Prod.fst (lineCode.injective hl)
  exact ⟨rfl,Prod.ext (edge_inj i hex) (Subtype.ext (Prod.ext ha hb))⟩

lemma no_reverse {i j : I} {s t : Spec}
    (hf : fstM i s = sndM j t) (hg : sndM i s = fstM j t) : False := by
  obtain ⟨_,ha,hb⟩ := same_line (ne_of_lt s.2.property) hf hg
  have h := s.2.property
  rw [ha,hb] at h
  exact (not_lt_of_ge (le_of_lt t.2.property)) h

lemma assigned (l : Line) {a b : Fin 8} (hab : a < b) :
    ∃ s : Spec, fstM (owner l a) s = point l a ∧ sndM (owner l a) s = point l b := by
  let x := (lineCode.symm l).1
  let c := (lineCode.symm l).2
  let j := c + (a + 1)
  let s : Spec := (sideAt x j,⟨(a,b),hab⟩)
  have he : source (owner l a) s = l := by
    change lineCode (edge (incident x j) (sideAt x j),index (incident x j) - (a+1)) = l
    rw [edge_incident,index_incident,show j - (a+1) = c by exact add_sub_cancel_right _ _]
    exact lineCode.apply_symm_apply _
  exact ⟨s,by rw [fstM,he],by rw [sndM,he]⟩

lemma owner_mem {i : I} {s : Spec} {x : X} {c a b : Fin 8} (hab : a ≠ b)
    (ha : fstM i s = point (lineCode (x,c)) a)
    (hb : sndM i s = point (lineCode (x,c)) b) :
    i ∈ (D {x}).erase (incident x c) := by
  have hl : lineCode (x,c) = source i s :=
    (same_line (l := lineCode (x,c)) (l' := source i s)
      (c := s.2.val.1) (d := s.2.val.2) hab ha.symm hb.symm).1
  have h₁ := lineCode.injective hl
  have hx : x = edge i s.1 := congrArg Prod.fst h₁
  have hc : c = index i - (s.2.val.1 + 1) := congrArg Prod.snd h₁
  have hne : s.2.val.1 + 1 ≠ 0 := by
    have h := s.2.property
    intro hz
    have := congrArg Fin.val hz
    simp only [Fin.add_def, Fin.val_one, Fin.val_zero] at this
    omega
  have hi : i ≠ incident x c := by
    intro hi
    have hix : index i = c := by rw [hi,index_incident]
    rw [hix] at hc
    exact hne (by
      have hh := (eq_sub_iff_add_eq.mp hc)
      exact add_left_cancel (show c + (s.2.val.1 + 1) = c + 0 by rw [hh,add_zero]))
  rw [mem_erase,mem_D]
  exact ⟨hi,s.1,mem_singleton.mpr hx.symm⟩

/-! Multiple logical pairs can use the same two consecutive positions.
For main pairs, a fixed endpoint side and first layer fix the entire left
letter. Their various right letters can therefore be superimposed. -/
/-- An individual grid pair or reserved group before sharing cells. -/
abbrev Block := Spec ⊕ Gp
/-- Number of physical two-position cells on a path. -/
def K : ℕ := 281

/-- Group the grid pairs by endpoint side and the smaller layer. -/
def gridIndex (s : Spec) : ℕ := 7*(sideNum s.1).val + s.2.val.1.val

lemma gridIndex_lt (s : Spec) : gridIndex s < 28 := by
  have h : s.2.val.1.val < s.2.val.2.val := s.2.property
  unfold gridIndex
  omega

lemma grid_left (i : I) (s t : Spec) (h : gridIndex s = gridIndex t) :
    fstM i s = fstM i t := by
  have hs : s.2.val.1.val < s.2.val.2.val := s.2.property
  have ht : t.2.val.1.val < t.2.val.2.val := t.2.property
  unfold gridIndex at h
  have ha : s.1 = t.1 := sideNum.injective (Fin.ext (by omega))
  have hb : s.2.val.1 = t.2.val.1 := Fin.ext (by omega)
  simp only [fstM, source, ha, hb]

/-- Each even index through 54 carries a collection of main pairs with
one common left letter. Reserved groups are distributed cyclically. -/
def number : Block → Fin K
  | .inl s => ⟨2 * gridIndex s, by have := gridIndex_lt s; unfold K; omega⟩
  | .inr g => ⟨g.val % 281, Nat.mod_lt _ (by decide)⟩

lemma number_surj : Surjective number := by
  intro p
  have h : p.val < 281 := p.isLt
  refine ⟨.inr ⟨p.val, by omega⟩, Fin.ext ?_⟩
  exact Nat.mod_eq_of_lt h

/-- The physical position for a side of a logical block. -/
def site (d : Block) (b : Bool) : Pos K := slot (number d) b

/-- The second block occupies the next physical cell. -/
def Next (d e : Block) : Prop := (number d).val + 1 = (number e).val

/-- The physical cells coincide or are consecutive. -/
def Close (d e : Block) : Prop :=
  (number d).val ≤ (number e).val + 1 ∧ (number e).val ≤ (number d).val + 1

lemma Close.symm {d e : Block} (h : Close d e) : Close e d := And.symm h

lemma site_step {d e : Block} {a b : Bool} (h : (site d a).val + 1 = (site e b).val) :
    (number d = number e ∧ a = false ∧ b = true) ∨ (Next d e ∧ a = true ∧ b = false) := by
  cases a <;> cases b <;> simp only [site,slot,Bool.false_eq_true,↓reduceIte] at h
  · omega
  · exact Or.inl ⟨Fin.ext (by omega),rfl,rfl⟩
  · exact Or.inr ⟨by unfold Next; omega, rfl, rfl⟩
  · omega

lemma no_next_main (s t : Spec) : ¬ Next (.inl s) (.inl t) := by
  simp only [Next,number]
  omega

/-- Bijection between ordinary rows and ordered pairs of data words. -/
def zipCode : I ≃ (Bits × Bits) :=
  Fintype.equivOfCardEq (card_I.trans (card_prod_eq card_bits card_bits).symm)

/-- Group carrying the extra pair. Cell 280 is away from every test. -/
def lastG : Gp := ⟨280,by decide⟩
/-- Row hosting the two extra letters. -/
def firstI : I := ((0,0,0),false)

/-! Binary tests separate every incompatible pair. Only tests involving reserved letters
need three copies. A main-only test needs no protection from reserved pairs. -/
/-- The kind tests, main coordinate tests and reserved group and data tests. -/
abbrev Test := Bool ⊕ (Fin 7 × Fin 3 × Fin 5) ⊕ Fin 10 ⊕ (Bool × Fin 13)

/-- Encode a layer residue as a three-bit word. -/
def code3 : Fin 8 ≃ (Fin 3 → Bool) :=
  Fintype.equivOfCardEq (by
    rw [Fintype.card_fun,Fintype.card_bool,Fintype.card_fin,Fintype.card_fin]
    decide)

/-- Eight distinct two-element subsets of a five-element set give a code
that can distinguish two values in either prescribed order. -/
def code5 (a : Fin 8) (j : Fin 5) : Bool :=
  let pair : ℕ × ℕ := match a.val with
    | 0 => (0,1)
    | 1 => (0,2)
    | 2 => (0,3)
    | 3 => (0,4)
    | 4 => (1,2)
    | 5 => (1,3)
    | 6 => (1,4)
    | _ => (2,3)
  decide (j.val = pair.1 ∨ j.val = pair.2)

lemma code5_split (a b : Fin 8) (c d : Bool) (hab : a ≠ b) (hcd : c ≠ d) :
    ∃ j, code5 a j = c ∧ code5 b j = d := by
  have h : ∀ x y : Fin 8, x ≠ y → ∃ j, code5 x j = false ∧ code5 y j = true := by decide
  cases c <;> cases d
  · exact (hcd rfl).elim
  · exact h _ _ hab
  · obtain ⟨j,hj⟩ := h _ _ hab.symm
    exact ⟨j,hj.2,hj.1⟩
  · exact (hcd rfl).elim

/-- Encode a reserved group as a ten-bit word. -/
def groupCode : Gp ≃ (Fin 10 → Bool) :=
  Fintype.equivOfCardEq (by
    have hc : Fintype.card (Fin 10 → Bool) = 2^10 := by
      rw [Fintype.card_fun,Fintype.card_bool,Fintype.card_fin]
    exact (Fintype.card_fin _).trans hc.symm)

/-- The letter belongs to side b of the indicated separating test. -/
def passes : Test → Bool → Y → Prop
  | .inl false, b, .inl _ => b = false
  | .inl false, b, .inr _ => b = true
  | .inl true, b, .inr (.inl _) => b = false
  | .inl true, b, _ => b = true
  | .inr (.inl (j,u,v)), b, .inl f =>
      code3 (f.2 j) u = b ∧ code5 (f.2 j - f.1) v = b
  | .inr (.inr (.inl d)), b, .inr (.inl (g,_,_)) => groupCode g d = b
  | .inr (.inr (.inr (c,d))), b, .inr (.inl (_,j,w)) => c = j ∧ w d = b
  | _, _, _ => False

lemma disjoint_test {t : Test} {y z : Y}
    (hy : passes t false y) (hz : passes t true z) (h : Near y z) : False := by
  rcases y with f | ⟨g,b,x⟩ | e <;> rcases z with m | ⟨k,c,w⟩ | j <;>
    simp only [Near] at h
  · rcases t with (_ | _) | ⟨u,v,a⟩ | l | p <;> simp [passes] at hy hz
    rcases h u with he | he
    · have hh := hy.1
      rw [he,hz.1] at hh
      contradiction
    · have hh := hy.2
      rw [he,hz.2] at hh
      contradiction
  · rcases t with (_ | _) | ⟨u,v,a⟩ | l | ⟨s,l⟩ <;> simp [passes] at hy hz
    · have he := h.1
      rw [he, hz] at hy
      contradiction
    · have be := hy.1.symm.trans hz.1
      have he := h.2.resolve_left (not_not.mpr be)
      have hx := hy.2
      rw [he, hz.2] at hx
      contradiction
  · rcases t with (_ | _) | ⟨u,v,a⟩ | l | ⟨s,l⟩ <;> simp [passes] at hy hz

/-- Some test puts these letters on opposite sides. -/
def Separated (y z : Y) : Prop :=
  ∃ t, (passes t false y ∧ passes t true z) ∨ (passes t false z ∧ passes t true y)

lemma split_bool {f : Bool → Y → Prop} {y z : Y} (a b : Bool)
    (ne : a ≠ b) (hy : f a y) (hz : f b z) :
    (f false y ∧ f true z) ∨ (f false z ∧ f true y) := by
  cases a <;> cases b <;> first | exact (ne rfl).elim | exact Or.inl ⟨hy,hz⟩ | exact Or.inr ⟨hz,hy⟩

lemma separate (y z : Y) (h : ¬ Near y z) : Separated y z := by
  rcases y with f | ⟨g,b,x⟩ | e <;> rcases z with m | ⟨k,c,w⟩ | j
  · have hn : ¬ NearM f m := h
    unfold NearM at hn
    push Not at hn
    obtain ⟨j,hj,hk⟩ := hn
    have h3 : code3 (f.2 j) ≠ code3 (m.2 j) := code3.injective.ne hj
    obtain ⟨u,hu⟩ := Function.ne_iff.mp h3
    obtain ⟨v,hv,hw⟩ := code5_split _ _ _ _ hk hu
    refine ⟨.inr (.inl (j,u,v)),?_⟩
    exact split_bool (f := passes (.inr (.inl (j,u,v)))) _ _ hu ⟨rfl,hv⟩ ⟨rfl,hw⟩
  · exact ⟨.inl false,Or.inl ⟨rfl,rfl⟩⟩
  · exact ⟨.inl false,Or.inl ⟨rfl,rfl⟩⟩
  · exact ⟨.inl false,Or.inr ⟨rfl,rfl⟩⟩
  · by_cases he : g = k
    · subst k
      have hb : b = c := by by_contra hbc; exact h ⟨rfl,Or.inl hbc⟩
      subst c
      have hw : x ≠ w := fun he => h ⟨rfl,Or.inr he⟩
      obtain ⟨d,hd⟩ := Function.ne_iff.mp hw
      refine ⟨.inr (.inr (.inr (b,d))), ?_⟩
      exact split_bool (f := passes (.inr (.inr (.inr (b,d))))) _ _ hd ⟨rfl,rfl⟩ ⟨rfl,rfl⟩
    · have hh : groupCode g ≠ groupCode k := fun h' => he (groupCode.injective h')
      obtain ⟨d,hd⟩ := Function.ne_iff.mp hh
      exact ⟨.inr (.inr (.inl d)), split_bool (f := passes (.inr (.inr (.inl d)))) _ _ hd rfl rfl⟩
  · exact ⟨.inl true,Or.inl ⟨rfl,rfl⟩⟩
  · exact ⟨.inl false,Or.inr ⟨rfl,rfl⟩⟩
  · exact ⟨.inl true,Or.inr ⟨rfl,rfl⟩⟩
  · exact (h trivial).elim

/-- A main coordinate and one bit position in each projection. -/
abbrev MainTest := Fin 7 × Fin 3 × Fin 5
/-- A reserved group bit or a side and a data bit. -/
abbrev ResTest := Fin 10 ⊕ (Bool × Fin 13)

/-- Number the main-only tests. -/
def rankMain : MainTest ≃ Fin 105 :=
  Fintype.equivOfCardEq (by simp [MainTest])
/-- Number the reserved-only tests. -/
def rankRes : ResTest ≃ Fin 36 :=
  Fintype.equivOfCardEq (by simp [ResTest])

/-- Reserved-only tests can run alongside the main geometry. The two mixed
tests are next. All copies of a main-only test coincide at the same centre. -/
def station : Test → Fin 3 → ℕ
  | .inl b, c => 268 + 2*b.toNat + 4*c.val
  | .inr (.inl m), _ => 57 + 2*(rankMain m).val
  | .inr (.inr r), c => 2*(rankRes r).val + 72*c.val

lemma station_lt (t : Test) (c : Fin 3) : station t c < 281 := by
  rcases t with b | m | r
  · cases b <;> simp [station,Bool.toNat] <;> omega
  · simp only [station]; omega
  · simp only [station]; omega

/-- The logical reserved block used to locate a test copy. -/
def center (t : Test) (c : Fin 3) : Block :=
  .inr ⟨station t c, by have := station_lt t c; omega⟩

lemma center_val (t : Test) (c : Fin 3) :
    (number (center t c)).val = station t c :=
  Nat.mod_eq_of_lt (station_lt t c)

lemma tests_apart {x y : Y} {m : MainTest} {r : ResTest} {a b : Bool}
    (h : passes (.inr (.inl m)) a x) (h' : passes (.inr (.inr r)) b y)
    (n : Near x y) : False := by
  rcases x with f | ⟨g,c,z⟩ | e <;> rcases y with l | ⟨j,d,w⟩ | k <;>
    cases r <;> simp [passes, Near] at h h' n

lemma centers_close {t u : Test} {c d : Fin 3} {x y : Y}
    (hx : passes t false x) (hy : passes u true y) (hn : Near x y)
    (h : Close (center t c) (center u d)) : t = u := by
  rw [Close,center_val,center_val] at h
  rcases t with a | m | r <;> rcases u with b | n | s <;> simp only [station] at h
  · cases a <;> cases b <;> simp [Bool.toNat] at h ⊢ <;> omega
  · cases a <;> simp [Bool.toNat] at h <;> omega
  · omega
  · cases b <;> simp [Bool.toNat] at h <;> omega
  · exact congrArg (fun x : MainTest => Sum.inr (Sum.inl x)) (rankMain.injective (Fin.ext (by omega)))
  · exact (tests_apart hx hy hn).elim
  · omega
  · exact (tests_apart hy hx hn.symm).elim
  · exact congrArg (fun x : ResTest => Sum.inr (Sum.inr x)) (rankRes.injective (Fin.ext (by omega)))

lemma center_away_main {t : Test} {c : Fin 3} {s : Spec} {b : Bool} {y : Y} {m : M}
    (hh : Close (center t c) (.inl s)) (hy : passes t b y) (hn : Near y (mainY m)) : False := by
  rw [Close,center_val] at hh
  simp only [number] at hh
  have := gridIndex_lt s
  rcases t with a | f | r
  · simp only [station] at hh; omega
  · simp only [station] at hh; omega
  · rcases y with p | ⟨g,j,x⟩ | e
    · cases r <;> simp [passes] at hy
    · exact hn
    · exact hn

lemma center_away_last (t : Test) (c : Fin 3) :
    ¬ Close (center t c) (.inr lastG) := by
  rw [Close,center_val]
  change ¬ (station t c ≤ 280+1 ∧ 280 ≤ station t c + 1)
  rcases t with b | m | r
  · cases b <;> simp [station,Bool.toNat] <;> omega
  · simp only [station]; omega
  · simp only [station]; omega

/-- Exclude reserved letters assigned within one cell of a test. -/
def Guard (d : Block) : Y → Prop
  | .inr (.inl (g,_,_)) => ¬ Close d (.inr g)
  | _ => True

lemma one_blocked {t : Test} {c d : Fin 3} (y : Y) (hy : ∃ b, passes t b y)
    (hc : ¬ Guard (center t c) y) (hd : ¬ Guard (center t d) y) : c = d := by
  rcases y with m | ⟨g,b,x⟩ | j
  · exact (hc trivial).elim
  · have h1 : Close (center t c) (.inr g) := not_not.mp hc
    have h2 : Close (center t d) (.inr g) := not_not.mp hd
    rw [Close,center_val] at h1 h2
    obtain ⟨b,hb⟩ := hy
    rcases t with j | m | r
    · simp only [station] at h1 h2; exact Fin.ext (by omega)
    · simp [passes] at hb
    · simp only [station] at h1 h2; exact Fin.ext (by omega)
  · exact (hc trivial).elim

lemma guard_pair (t : Test) (y z : Y)
    (ht : (passes t false y ∧ passes t true z) ∨ (passes t false z ∧ passes t true y)) :
    ∃ c : Fin 3, Guard (center t c) y ∧ Guard (center t c) z := by
  have hy : ∃ b, passes t b y := ht.elim (fun a => ⟨_, a.1⟩) (fun a => ⟨_, a.2⟩)
  have hz : ∃ b, passes t b z := ht.elim (fun a => ⟨_, a.2⟩) (fun a => ⟨_, a.1⟩)
  by_contra! h
  let f := fun c : Fin 3 => decide (Guard (center t c) y)
  have hf : Injective f := by
    intro c d he
    by_cases hc : Guard (center t c) y
    · have hd : Guard (center t d) y := by simpa [f,hc] using he
      exact one_blocked z hz (h c hc) (h d hd)
    · have hd : ¬ Guard (center t d) y := by simpa [f,hc] using he
      exact one_blocked y hy hc hd
  have := Fintype.card_le_of_injective _ hf
  simp at this

/-- A letter added on this side by a guarded test. -/
def Wild (d : Block) (b : Bool) (y : Y) : Prop :=
  ∃ t c, d = center t c ∧ Guard d y ∧ passes t b y

lemma wild_near {d e : Block} {u v : Y} (h : Close d e)
    (hu : Wild d false u) (hv : Wild e true v) (hn : Near u v) : False := by
  obtain ⟨t,c,rfl,_,hy⟩ := hu
  obtain ⟨j,b,rfl,_,hz⟩ := hv
  obtain rfl := centers_close hy hz hn h
  exact disjoint_test hy hz hn

lemma wild_both {y z : Y} (hn : ¬ Near y z) :
    ∃ d, (Wild d false y ∧ Wild d true z) ∨ (Wild d false z ∧ Wild d true y) := by
  obtain ⟨t,ht⟩ := separate y z hn
  obtain ⟨c,hy,hz⟩ := guard_pair t y z ht
  refine ⟨center t c,?_⟩
  rcases ht with ⟨ha,hb⟩ | ⟨ha,hb⟩
  · exact Or.inl ⟨⟨t,c,rfl,hy,ha⟩,t,c,rfl,hz,hb⟩
  · exact Or.inr ⟨⟨t,c,rfl,hz,ha⟩,t,c,rfl,hy,hb⟩

/-! The ordinary rows. Each cell has at least one distinguished ordered
pair of letters. One cell additionally carries the two extra letters. -/
/-- The assigned letter of a logical pair on row i and side b. -/
def pick (i : I) : Block → Bool → Y
  | .inl s, false => mainY (fstM i s)
  | .inl s, true => mainY (sndM i s)
  | .inr g, false => res g false (zipCode i).1
  | .inr g, true => res g true (zipCode i).2

/-- A distinguished letter, including the two extra letters on one row. -/
def Own (i : I) (d : Block) (b : Bool) (y : Y) : Prop :=
  y = pick i d b ∨ (i = firstI ∧ d = .inr lastG ∧ y = extY b)

/-- A distinguished logical pair, including the extra pair. -/
def Assigned (i : I) (d : Block) (y z : Y) : Prop :=
  (y = pick i d false ∧ z = pick i d true) ∨
    (i = firstI ∧ d = .inr lastG ∧ y = extY false ∧ z = extY true)

/-- A letter is incident with a position by a logical pair or a separating test. -/
def ink (i : I) (p : Pos K) (y : Y) : Prop :=
  ∃ d b, p = site d b ∧ (Own i d b y ∨ Wild d b y)

lemma pick_ne (i : I) (d : Block) : pick i d false ≠ pick i d true := by
  rcases d with s | g
  · intro he
    have h : fstM i s = sndM i s := Sum.inl.inj he
    exact (ne_of_lt s.2.property) (point_inj _ h)
  · simp [pick,res]

lemma pick_near (i : I) (d : Block) : Near (pick i d false) (pick i d true) := by
  rcases d with s | g
  · exact near_line _ _ _
  · exact ⟨rfl,Or.inl (by decide)⟩

lemma pick_not_extra (i : I) (d : Block) (a b : Bool) : ¬ Near (pick i d a) (extY b) := by
  rcases d with s | g <;> cases a <;> simp [Near,pick,mainY,extY,res]

lemma pick_not_eq_extra (i : I) (d : Block) (a b : Bool) : pick i d a ≠ extY b :=
  fun he => pick_not_extra i d a b (he ▸ near_self (pick i d a))

lemma Assigned.ne {i : I} {d : Block} {y z : Y} (h : Assigned i d y z) : y ≠ z := by
  rcases h with ⟨rfl,rfl⟩ | ⟨_,_,rfl,rfl⟩
  · exact pick_ne _ _
  · simp [extY]

lemma Assigned.near {i : I} {d : Block} {y z : Y} (h : Assigned i d y z) : Near y z := by
  rcases h with ⟨rfl,rfl⟩ | ⟨_,_,rfl,rfl⟩
  · exact pick_near _ _
  · trivial

lemma Assigned.inks {i : I} {d : Block} {y z : Y} (h : Assigned i d y z) :
    ink i (site d false) y ∧ ink i (site d true) z := by
  refine ⟨⟨d,false,rfl,Or.inl ?_⟩,d,true,rfl,Or.inl ?_⟩
  · exact h.imp And.left (fun he => ⟨he.1,he.2.1,he.2.2.1⟩)
  · exact h.imp And.right (fun he => ⟨he.1,he.2.1,he.2.2.2⟩)

lemma pick_unique {i j : I} {d e : Block} (hf : pick i d false = pick j e false)
    (hg : pick i d true = pick j e true) : i = j ∧ d = e := by
  rcases d with s | g <;> rcases e with t | h
  · obtain ⟨hi,hs⟩ := source_unique (i := i) (j := j) (s := s) (t := t)
      (Sum.inl.inj hf) (Sum.inl.inj hg)
    exact ⟨hi,congrArg Sum.inl hs⟩
  · simp [pick,mainY,res] at hf
  · simp [pick,mainY,res] at hf
  · simp only [pick,res,Sum.inr.injEq,Sum.inl.injEq,Prod.mk.injEq] at hf hg
    exact ⟨zipCode.injective (Prod.ext hf.2.2 hg.2.2),congrArg Sum.inr hf.1⟩

lemma pick_no_rev {i j : I} {d e : Block} (hf : pick i d false = pick j e true)
    (hg : pick i d true = pick j e false) : False := by
  rcases d with s | g <;> rcases e with t | h
  · exact no_reverse (i := i) (j := j) (s := s) (t := t) (Sum.inl.inj hf) (Sum.inl.inj hg)
  · simp [pick,mainY,res] at hf
  · simp [pick,mainY,res] at hf
  · simp [pick,res] at hf

lemma Assigned.unique {i j : I} {d e : Block} {y z : Y} (hi : Assigned i d y z)
    (hj : Assigned j e y z) : i = j ∧ d = e := by
  rcases hi with ⟨rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩
  · rcases hj with ⟨hf,hg⟩ | ⟨_,_,hf,_⟩
    · exact pick_unique hf hg
    · exact (pick_not_eq_extra _ _ _ _ hf).elim
  · rcases hj with ⟨hf,_⟩ | ⟨rfl,rfl,_,_⟩
    · exact (pick_not_eq_extra _ _ _ _ hf.symm).elim
    · exact ⟨rfl,rfl⟩

lemma Assigned.no_rev {i j : I} {d e : Block} {y z : Y} (hi : Assigned i d y z)
    (hj : Assigned j e z y) : False := by
  rcases hi with ⟨rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩
  · rcases hj with ⟨hg,hf⟩ | ⟨_,_,hf,_⟩
    · exact pick_no_rev hf hg
    · exact pick_not_eq_extra _ _ _ _ hf
  · rcases hj with ⟨hf,_⟩ | ⟨_,_,hf,_⟩
    · exact pick_not_eq_extra _ _ _ _ hf.symm
    · simp [extY] at hf

lemma wild_res {d : Block} {b : Bool} {y : Y} {g : Gp} {v : Bits}
    (hh : Close d (.inr g)) (hg : Guard d y) (hn : Near y (res g b v)) : False := by
  rcases y with m | ⟨u,c,w⟩ | e
  · exact hn
  · have hu : u = g := hn.1
    subst u
    exact hg hh
  · exact hn

lemma wild_own {i : I} {d e : Block} {a b : Bool} {y z : Y}
    (hh : Close d e) (hy : Wild d a y) (hz : Own i e b z) (hn : Near y z) : False := by
  obtain ⟨t,c,rfl,hg,hp⟩ := hy
  rcases hz with rfl | ⟨_,rfl,_⟩
  · rcases e with s | g
    · cases b
      · exact center_away_main (m := fstM i s) hh hp hn
      · exact center_away_main (m := sndM i s) hh hp hn
    · cases b
      · exact wild_res (b := false) (v := (zipCode i).1) hh hg hn
      · exact wild_res (b := true) (v := (zipCode i).2) hh hg hn
  · exact center_away_last _ _ hh

lemma own_across {i : I} {d e : Block} {y z : Y} (he : Next d e)
    (hy : Own i d true y) (hz : Own i e false z) (hn : Near y z) : False := by
  rcases hy with rfl | ⟨_,rfl,rfl⟩ <;> rcases hz with rfl | ⟨_,rfl,rfl⟩
  · rcases d with s | g <;> rcases e with t | h
    · exact no_next_main s t he
    · exact hn
    · exact hn
    · have eq : g = h := hn.1
      subst h
      exact (Nat.succ_ne_self _) he
  · exact pick_not_extra _ _ _ _ hn
  · exact pick_not_extra _ _ _ _ hn.symm
  · exact (Nat.succ_ne_self _) he

lemma own_within {i : I} {d : Block} {y z : Y}
    (hy : Own i d false y) (hz : Own i d true z) (hn : Near y z) : Assigned i d y z := by
  rcases hy with rfl | ⟨hi,hd,rfl⟩ <;> rcases hz with rfl | ⟨_,_,rfl⟩
  · exact Or.inl ⟨rfl,rfl⟩
  · exact (pick_not_extra _ _ _ _ hn).elim
  · exact (pick_not_extra _ _ _ _ hn.symm).elim
  · exact Or.inr ⟨hi,hd,rfl,rfl⟩

/-- A compatible owned pair sharing a physical cell is assigned to the
logical block supplying the right letter. In a main cell all left letters
are identical. In a reserved pair the group determines the block. -/
lemma coassigned {i : I} {d e : Block} {y z : Y} (he : number d = number e)
    (hy : Own i d false y) (hz : Own i e true z) (hn : Near y z) : Assigned i e y z := by
  refine own_within ?_ hz hn
  rcases hy with rfl | ⟨hi,rfl,rfl⟩ <;> rcases hz with rfl | ⟨_,rfl,rfl⟩
  · rcases d with s | g <;> rcases e with t | h
    · have hv := congrArg Fin.val he
      simp only [number] at hv
      exact Or.inl (congrArg mainY (grid_left i s t (by omega)))
    · exact hn.elim
    · exact hn.elim
    · have eq : g = h := hn.1
      subst h
      exact Or.inl rfl
  · exact (pick_not_extra _ _ _ _ hn).elim
  · exact (pick_not_extra _ _ _ _ hn.symm).elim
  · exact Or.inr ⟨hi,rfl,rfl⟩

/-- No test or transition creates an unintended compatible hit. -/
lemma intended {i : I} {p q : Pos K} {y z : Y} (hpq : p.val + 1 = q.val)
    (hy : ink i p y) (hz : ink i q z) (hn : Near y z) :
    ∃ d, p = site d false ∧ q = site d true ∧ Assigned i d y z := by
  obtain ⟨d,a,rfl,ha⟩ := hy
  obtain ⟨e,b,rfl,hb⟩ := hz
  rcases site_step hpq with ⟨he,rfl,rfl⟩ | ⟨hnext,rfl,rfl⟩
  · have hh : Close d e := by unfold Close; rw [he]; exact ⟨Nat.le_succ _,Nat.le_succ _⟩
    rcases ha with ho | hw <;> rcases hb with ho' | hw'
    · exact ⟨e,congrArg (fun s => slot s false) he,rfl,coassigned he ho ho' hn⟩
    · exact (wild_own hh.symm hw' ho hn.symm).elim
    · exact (wild_own hh hw ho' hn).elim
    · exact (wild_near hh hw hw' hn).elim
  · have hh : Close d e := by unfold Close; unfold Next at hnext; omega
    rcases ha with ho | hw <;> rcases hb with ho' | hw'
    · exact (own_across hnext ho ho' hn).elim
    · exact (wild_own hh.symm hw' ho hn.symm).elim
    · exact (wild_own hh hw ho' hn).elim
    · exact (wild_near hh.symm hw' hw hn.symm).elim

/-- Reserve two different letter hubs for each endpoint and cell of a special path. -/
def groupEmbedding : ((Bool ⊕ Fin K) × Bool) ↪ Y :=
  Classical.choice (Embedding.nonempty_of_card_le (by
    have h := card_prod_eq (card_sum_eq Fintype.card_bool (Fintype.card_fin K)) Fintype.card_bool
    rw [h, card_Y]
    exact (by decide : (2 + K) * 2 ≤ 2 * 8^8 + 2)))

/-- The class of a letter on both special paths. -/
def group (y : Y) : Bool ⊕ Fin K := (invFun groupEmbedding y).1

lemma group_full (j : Bool ⊕ Fin K) : ∃ y z, group y = j ∧ group z = j ∧ y ≠ z := by
  refine ⟨groupEmbedding (j,false),groupEmbedding (j,true),?_,?_,?_⟩
  · exact congrArg Prod.fst (leftInverse_invFun groupEmbedding.injective (j,false))
  · exact congrArg Prod.fst (leftInverse_invFun groupEmbedding.injective (j,true))
  · intro h
    have := groupEmbedding.injective h
    simp at this

/-- The complete finite incidence data used for the example. -/
def board : Board X Y I K := ⟨edge,ink,group⟩

lemma assigned_private {i : I} {d : Block} {y z : Y} (h : Assigned i d y z) :
    board.Private i (number d) y z := by
  refine ⟨h.ne,h.inks.1,h.inks.2,?_⟩
  intro j p q u v hpq hu hv hp hq
  have hn : Near u v := by
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
    · exact near_self _
    · exact h.near
    · exact h.near.symm
    · exact near_self _
  obtain ⟨e,he,he',h'⟩ := intended hpq hp hq hn
  rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
  · exact (h'.ne rfl).elim
  · obtain ⟨rfl,rfl⟩ := h.unique h'
    exact ⟨rfl,he,he',rfl,rfl⟩
  · exact (h.no_rev h').elim
  · exact (h'.ne rfl).elim

lemma board_cell (i : I) (s : Fin K) : ∃ y z, board.Private i s y z := by
  obtain ⟨d,rfl⟩ := number_surj s
  exact ⟨pick i d false,pick i d true,assigned_private (Or.inl ⟨rfl,rfl⟩)⟩

lemma board_no_tip (i : I) (e : Bool) (y : Y) : ¬ board.ink i (tip K e) y := by
  rintro ⟨d,b,hp,_⟩
  exact slot_ne_tip (number d) b e hp.symm

lemma grid_assigned (l : Line) {a b : Fin 8} (h : a < b) :
    ∃ d, Assigned (owner l a) d (mainY (point l a)) (mainY (point l b)) := by
  obtain ⟨s,hs,ht⟩ := assigned l h
  exact ⟨.inl s, Or.inl ⟨congrArg mainY hs.symm,congrArg mainY ht.symm⟩⟩

lemma res_assigned (g : Gp) (v w : Bits) :
    Assigned (zipCode.symm (v,w)) (.inr g) (res g false v) (res g true w) := by
  left
  simp only [pick,Equiv.apply_symm_apply,and_self]

lemma extra_assigned : Assigned firstI (.inr lastG) (extY false) (extY true) :=
  Or.inr ⟨rfl,rfl,rfl,rfl⟩

lemma near_assigned {y z : Y} (hn : Near y z) (hne : y ≠ z) :
    ∃ i d, Assigned i d y z ∨ Assigned i d z y := by
  rcases y with f | ⟨g,b,x⟩ | e <;> rcases z with m | ⟨u,c,w⟩ | j <;>
    simp only [Near] at hn
  · have hd' := NearM.first_ne hn (fun h => hne (congrArg mainY h))
    obtain ⟨l,hl⟩ := line_through f m hd' hn
    have hf := hl f (fun _ => Or.inl rfl) (NearM.symm hn)
    have hm := hl m hn (fun _ => Or.inl rfl)
    rcases lt_or_gt_of_ne hd' with hlt | hgt
    · obtain ⟨d,h⟩ := grid_assigned l hlt
      rw [hf,hm] at h
      exact ⟨_,_,Or.inl h⟩
    · obtain ⟨d,h⟩ := grid_assigned l hgt
      rw [hf,hm] at h
      exact ⟨_,_,Or.inr h⟩
  · obtain ⟨rfl,h⟩ := hn
    have hbc : b ≠ c := by
      intro he
      have hv := h.resolve_left (not_not.mpr he)
      exact hne (by rw [he,hv])
    cases b <;> cases c
    · exact (hbc rfl).elim
    · exact ⟨_,_,Or.inl (res_assigned g x w)⟩
    · exact ⟨_,_,Or.inr (res_assigned g w x)⟩
    · exact (hbc rfl).elim
  · cases e <;> cases j
    · exact (hne rfl).elim
    · exact ⟨_,_,Or.inl extra_assigned⟩
    · exact ⟨_,_,Or.inr extra_assigned⟩
    · exact (hne rfl).elim

lemma has_partner (y : Y) : ∃ z, Near y z ∧ y ≠ z := by
  rcases y with m | ⟨g,b,x⟩ | e
  · let l : Line := (fun _ => false,m.2)
    have hm : point l m.1 = m := rfl
    obtain ⟨a,ha⟩ : ∃ a : Fin 8, m.1 ≠ a := by
      by_cases h : m.1 = 0
      · exact ⟨1, by rw [h]; decide⟩
      · exact ⟨0,h⟩
    have hn := near_line l m.1 a
    have hne : mainY (point l m.1) ≠ mainY (point l a) :=
      fun he => ha (point_inj l (Sum.inl.inj he))
    rw [hm] at hn hne
    exact ⟨_,hn,hne⟩
  · exact ⟨res g (!b) x, ⟨rfl,Or.inr rfl⟩, by cases b <;> simp [res]⟩
  · exact ⟨extY (!e), trivial, by cases e <;> simp [extY]⟩

lemma board_letter (y : Y) : ∃ i s z, board.Private i s y z ∨ board.Private i s z y := by
  obtain ⟨z,hn,he⟩ := has_partner y
  obtain ⟨i,d,ha⟩ := near_assigned hn he
  exact ⟨i,number d,z,ha.imp assigned_private assigned_private⟩

lemma pair_color {i : I} {d : Block} {y z : Y} {L : Finset Y}
    (h : Assigned i d y z) (hy : y ∈ L) (hz : z ∈ L) : i ∈ board.colors L := by
  rw [Board.mem_colors]
  exact ⟨_,_,slot_step (number d),⟨y,hy,h.inks.1⟩,z,hz,h.inks.2⟩

lemma far_all {y z : Y} {L : Finset Y} (hn : ¬ Near y z) (hy : y ∈ L) (hz : z ∈ L) :
    board.colors L = univ := by
  obtain ⟨d,hd⟩ := wild_both hn
  apply eq_univ_of_forall
  intro i
  rw [Board.mem_colors]
  refine ⟨_,_,slot_step (number d),?_⟩
  rcases hd with ⟨hu,hv⟩ | ⟨hu,hv⟩
  · exact ⟨⟨y,hy,d,false,rfl,Or.inr hu⟩,z,hz,d,true,rfl,Or.inr hv⟩
  · exact ⟨⟨z,hz,d,false,rfl,Or.inr hu⟩,y,hy,d,true,rfl,Or.inr hv⟩

/-- The letter hub corresponding to a point of a line. -/
def lineY (l : Line) (a : Fin 8) : Y := mainY (point l a)

/-- The eight hubs corresponding to a line. -/
def lineSet (l : Line) : Finset Y := univ.image (lineY l)

lemma line_inj (l : Line) : Injective (lineY l) :=
  fun _ _ h => point_inj _ (Sum.inl.inj h)

lemma line_card (l : Line) : (lineSet l).card = 8 := by
  rw [lineSet,card_image_of_injective _ (line_inj l),card_univ,Fintype.card_fin]

lemma line_bound {L : Finset Y} {l : Line} (sub : L ⊆ lineSet l)
    (hn : L.Nonempty) : L.card ≤ 8 ∧ L.card ≤ (board.colors L).card + 1 := by
  have h8 := (card_le_card sub).trans_eq (line_card l)
  let A := univ.filter fun a : Fin 8 => lineY l a ∈ L
  have ha : A.image (lineY l) = L := by
    apply Finset.ext
    intro y
    constructor
    · intro h
      obtain ⟨a,hm,rfl⟩ := mem_image.mp h
      exact (mem_filter.mp hm).2
    · intro h
      have hs := sub h
      rw [lineSet,mem_image] at hs
      obtain ⟨a,_,rfl⟩ := hs
      exact mem_image.mpr ⟨a,mem_filter.mpr ⟨mem_univ _,h⟩,rfl⟩
  have he : A.card = L.card := by rw [← ha,card_image_of_injective _ (line_inj l)]
  have hA : A.Nonempty := card_pos.mp (he.symm ▸ card_pos.mpr hn)
  obtain ⟨b,hb,hmax⟩ := exists_max_image A id hA
  have hlow : (A.erase b).image (owner l) ⊆ board.colors L := by
    rw [Finset.image_subset_iff]
    intro a h
    have hmem : a ∈ A := (mem_erase.mp h).2
    have hab : a < b := lt_of_le_of_ne (hmax a hmem) (mem_erase.mp h).1
    obtain ⟨d,hd⟩ := grid_assigned l hab
    exact pair_color hd (mem_filter.mp hmem).2 (mem_filter.mp hb).2
  have hc := card_le_card hlow
  rw [card_image_of_injective _ (owner_inj l),card_erase_of_mem hb] at hc
  exact ⟨h8,by omega⟩

lemma main_subset {L : Finset Y} (near : ∀ u ∈ L, ∀ v ∈ L, Near u v)
    {f : M} (hf : mainY f ∈ L) (big : 1 < L.card) : ∃ l, L ⊆ lineSet l := by
  obtain ⟨y,hy,hne⟩ := exists_mem_ne big (mainY f)
  obtain ⟨g,hg,hdiff⟩ : ∃ g : M, mainY g ∈ L ∧ f ≠ g := by
    rcases y with g | r
    · exact ⟨g,hy,fun e => hne (congrArg mainY e.symm)⟩
    · exact (show False from near _ hf _ hy).elim
  have hfg : NearM f g := near _ hf _ hg
  obtain ⟨l,hl⟩ := line_through f g (hfg.first_ne hdiff) hfg
  refine ⟨l,?_⟩
  rintro (m | r) hm
  · rw [lineSet,mem_image]
    exact ⟨m.1,mem_univ _,congrArg mainY (hl m (near _ hf _ hm) (near _ hg _ hm))⟩
  · exact (show False from near _ hf _ hm).elim

/-- Distinguish the two sides outside the main letters. -/
def sideBit : Y → Bool
  | .inl _ => false
  | .inr (.inl (_,b,_)) => b
  | .inr (.inr b) => b

lemma other_small {L : Finset Y} (near : ∀ u ∈ L, ∀ v ∈ L, Near u v)
    (no : ¬ ∃ f, mainY f ∈ L) : L.card ≤ 2 := by
  have hi : Set.InjOn sideBit ↑L := by
    rintro (f | ⟨g,b,x⟩ | e) hu (m | ⟨j,c,w⟩ | a) hv he
    · exact (no ⟨f,hu⟩).elim
    · exact (no ⟨f,hu⟩).elim
    · exact (no ⟨f,hu⟩).elim
    · exact (no ⟨m,hv⟩).elim
    · have h : g = j ∧ (b ≠ c ∨ x = w) := near _ hu _ hv
      have he' : b = c := he
      have hw := h.2.resolve_left (not_not.mpr he')
      rw [h.1,he',hw]
    · exact (show False from near _ hu _ hv).elim
    · exact (no ⟨m,hv⟩).elim
    · exact (show False from near _ hu _ hv).elim
    · exact congrArg extY he
  have hcard := card_le_univ (L.image sideBit)
  rwa [card_image_of_injOn hi,Fintype.card_bool] at hcard

lemma board_paint (L : Finset Y) (hn : L.Nonempty) :
    (L.card ≤ 8 ∧ L.card ≤ (board.colors L).card + 1) ∨ board.colors L = univ := by
  by_cases near : ∀ u ∈ L, ∀ v ∈ L, Near u v
  · left
    by_cases big : 1 < L.card
    · by_cases main : ∃ f, mainY f ∈ L
      · obtain ⟨f,hf⟩ := main
        obtain ⟨l,hl⟩ := main_subset near hf big
        exact line_bound hl hn
      · have hsmall := other_small near main
        obtain ⟨u,v,hu,hv,hne⟩ := one_lt_card_iff.mp big
        obtain ⟨i,d,ha⟩ := near_assigned (near u hu v hv) hne
        have hi : i ∈ board.colors L := by
          rcases ha with h | h
          · exact pair_color (i := i) (y := u) (z := v) (L := L) h hu hv
          · exact pair_color (i := i) (y := v) (z := u) (L := L) h hv hu
        have hc := card_pos.mpr (show (board.colors L).Nonempty from ⟨i,hi⟩)
        omega
    · omega
  · push Not at near
    obtain ⟨u,hu,v,hv,hne⟩ := near
    exact Or.inr (far_all hne hu hv)

lemma colors_subset {X Y I : Type} [Fintype I] {k : ℕ} (B : Board X Y I k)
    (L : Finset Y) (S : Finset I)
    (h : ∀ (i : I) (p q : Pos k) (y z : Y), p.val + 1 = q.val →
      y ∈ L → z ∈ L → B.ink i p y → B.ink i q z → i ∈ S) :
    B.colors L ⊆ S := by
  intro i hi
  obtain ⟨p,q,hpq,⟨y,hy,hpy⟩,z,hz,hqz⟩ := B.mem_colors.mp hi
  exact h i p q y z hpq hy hz hpy hqz

attribute [local irreducible] D lineSet lineCode

lemma line_owner (x : X) (c : Fin 8) :
    board.colors (lineSet (lineCode (x,c))) ⊆ (D {x}).erase (incident x c) := by
  refine colors_subset board _ _ ?_
  intro i p q y z hpq hy hz hpy hqz
  rw [lineSet,mem_image] at hy hz
  let a := hy.choose
  let b := hz.choose
  have he : lineY (lineCode (x,c)) a = y := hy.choose_spec.2
  have he' : lineY (lineCode (x,c)) b = z := hz.choose_spec.2
  rw [← he] at hpy
  rw [← he'] at hqz
  have hh := intended (i := i) (y := lineY (lineCode (x,c)) a)
    (z := lineY (lineCode (x,c)) b) hpq hpy hqz (near_line _ a b)
  let d := hh.choose
  have hd : Assigned i d (lineY (lineCode (x,c)) a) (lineY (lineCode (x,c)) b) :=
    hh.choose_spec.2.2
  have hab : a ≠ b := fun he => hd.ne (congrArg (lineY _) he)
  rcases hd with ⟨hf,hg⟩ | ⟨_,_,hf,_⟩
  · rcases d with s | g
    · exact owner_mem (s := s) hab (Sum.inl.inj hf.symm) (Sum.inl.inj hg.symm)
    · exact (show False by simp [lineY,mainY,pick,res] at hf).elim
  · exact (show False by simp [lineY,mainY,extY] at hf).elim

lemma ends_eq (Z : Finset X) : board.ends Z = D Z := by
  apply Finset.ext
  intro i
  rw [Board.mem_ends,mem_D]
  rfl

lemma board_line (i : I) (a : Side) : ∃ L : Finset Y, L.card = 8 ∧
    (board.ends {board.edge i a}).card = 8 ∧
    board.colors L ⊆ (board.ends {board.edge i a}).erase i := by
  have ho := line_owner (edge i a) (index i)
  rw [incident_edge] at ho
  refine ⟨lineSet (lineCode (edge i a,index i)),line_card _,?_,?_⟩
  · rw [ends_eq, D_card]
  · rw [ends_eq]
    exact ho

theorem board_good : board.Good where
  balance := counts
  many := by
    rw [counts, Fintype.card_sum, Fintype.card_bool, card_I]
    decide
  groups := group_full
  edge_inj := edge_inj
  no_tip := board_no_tip
  cell := board_cell
  letter := board_letter
  spread := by
    intro Z hz
    rw [ends_eq]
    exact D_spread Z hz
  paint := board_paint
  line := by
    intro i a
    obtain ⟨L,hL,h8,hsub⟩ := board_line i a
    exact ⟨L,hL,h8,fun _ hj => mem_erase.mp (hsub hj)⟩

/-- An ordinary row indexed by (v,w) has a forced spoke to the left
letter v and right letter w of every reserved group. Two rows can be linked
through the row indexed by the first coordinate of one and second of the other. -/
lemma reserved_mesh {A : Inc (X ⊕ Y) (Bool ⊕ I) (2*K+1)} (sub : A ≤ board.attach)
    (ex : Expands A) : Board.Mesh A := by
  have fixed (i : I) (g : Gp) :
      A (.inr i) (site (.inr g) false) (.inr (res g false (zipCode i).1)) ∧
      A (.inr i) (site (.inr g) true) (.inr (res g true (zipCode i).2)) :=
    board_good.force_pair sub ex (assigned_private
      (show Assigned i (.inr g) (pick i (.inr g) false) (pick i (.inr g) true) from
        Or.inl ⟨rfl,rfl⟩))
  constructor
  · intro i
    let g : Fin 3 → Gp := fun u => ⟨u.val,by omega⟩
    refine ⟨fun u => res (g u) false (zipCode i).1,?_,fun u => ⟨_,(fixed i (g u)).1⟩⟩
    intro a b hab
    have he : g a = g b := congrArg Prod.fst (Sum.inl.inj (Sum.inr.inj hab))
    exact Fin.ext (congrArg (fun z : Gp => z.val) he)
  · intro i j
    let m := zipCode.symm ((zipCode i).1,(zipCode j).2)
    have hm : zipCode m = ((zipCode i).1,(zipCode j).2) := zipCode.apply_symm_apply _
    have hl := (fixed m 0).1
    have hr := (fixed m 0).2
    rw [hm] at hl hr
    exact ⟨m,⟨_,_,_,(fixed i 0).1,hl⟩,⟨_,_,_,hr,(fixed j 0).2⟩⟩

/-- Vertex set of the smaller graph, including hubs and all path positions. -/
abbrev W := Vert (X ⊕ Y) (Bool ⊕ I) (2*K+1)

lemma vertex_count : Fintype.card W = 37916509290 := by
  have rows := card_sum_eq Fintype.card_bool card_I
  have points := card_prod_eq rows (Fintype.card_fin (2*K+1+1))
  have h := card_sum_eq (counts.trans rows) points
  exact h

end Grid
end
end Frame

open scoped Classical

/-- Exact order, minimum degree and vertex connectivity. Connectivity is
expressed directly using the pinned count of components after vertex cuts. -/
theorem kriesell_counterexample_three_connected :
    ∃ G : SimpleGraph Frame.Grid.W, IsMinimallyTough G 1 ∧ G.minDegree = 3 ∧
      (∀ S : Set Frame.Grid.W, S.ncard ≤ 2 → numComponents G S ≤ 1) ∧
      ∃ S : Set Frame.Grid.W, S.ncard = 3 ∧ 1 < numComponents G S := by
  obtain ⟨G,sub,ht,hv⟩ := Frame.Grid.board_good.counterexample
  have hle := Frame.Grid.board_good.tip_upper sub Frame.Grid.firstI
  have hmin : G.minDegree = 3 :=
    le_antisymm ((G.minDegree_le_degree _).trans hle)
      (G.le_minDegree_of_forall_le_degree 3 (fun v => (hv v).degree))
  have inc : Frame.spokes G ≤ Frame.Grid.board.attach := fun _ _ _ hx => sub hx
  have ex := Frame.pressure Frame.Grid.board_good.balance sub ht.1.1
  refine ⟨G,ht,hmin,Frame.Grid.board_good.survives Frame.Grid.firstI sub ht.1.1
    (Frame.Grid.reserved_mesh inc ex),?_⟩
  obtain ⟨v,hv'⟩ := G.exists_minimal_degree_vertex
  exact Frame.cut_at_three (by rw [Frame.Grid.vertex_count]; decide) v (hv'.symm.trans hmin)

/-- Luo and Wu, §6, smaller construction. The graph has fewer vertices
than the prior local order 152672670150 and also than the hub count alone
of any example in the paper's stated range. -/
theorem smaller_example :
    ∃ (V : Type) (_inst : Fintype V) (G : SimpleGraph V),
      Fintype.card V = 37916509290 ∧ Fintype.card V < 152672670150 ∧
      (∀ q : ℕ, 10^36 < q → Fintype.card V < q + 2) ∧
      IsMinimallyTough G 1 ∧ G.minDegree = 3 ∧
      (∀ S : Set V, S.ncard ≤ 2 → numComponents G S ≤ 1) ∧
      ∃ S : Set V, S.ncard = 3 ∧ 1 < numComponents G S := by
  obtain ⟨G,h⟩ := kriesell_counterexample_three_connected
  refine ⟨Frame.Grid.W,inferInstance,G,Frame.Grid.vertex_count,?_,?_,h⟩
  · rw [Frame.Grid.vertex_count]; decide
  · rw [Frame.Grid.vertex_count]; intro q hq; omega

#print axioms Frame.Grid.coassigned
#print axioms Frame.Grid.intended
#print axioms Frame.Grid.board_good
#print axioms Frame.Grid.vertex_count
#print axioms kriesell_counterexample_three_connected
#print axioms smaller_example

end D30X1
