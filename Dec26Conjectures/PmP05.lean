import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Set.Card
import Mathlib.Data.Fin.VecNotation
import Mathlib.Order.Interval.Set.OrdConnected
import Mathlib.Tactic.IntervalCases

/-!
# The black spectrum of subcubic graphs without a `K₄` minor is an interval

A 2-colouring of a graph is *valid* if every monochromatic component has at most two vertices. The
*black spectrum* of a graph is the set of sizes of the black class of valid colourings. Hao, Luo and
Macajova (arXiv:2612.10042) proved that consecutive members of the black spectrum of a graph of
maximum degree at most three differ by at most two.

**Background, not ours.** Their Conjecture 4.1 (for connected cubic graphs the spectrum is an
interval, possibly with the middle value deleted) is false: single 20-vertex counterexamples were
found by Matthew-Eucaristo/math-problems and the-omega-institute/trureturing (issue 41972), and an
infinite family of counterexamples was found and formalised by octopus-sios/math-killer
(December 2026).

**This file.** `k4MinorFree_interval`: if a finite graph of maximum degree at most three has no `K₄`
minor, then its black spectrum is an interval, with no exception. This covers forests
(`forest_interval`), cacti, outerplanar and series-parallel graphs. `k4MinorFree_balanced`: such a
graph has a valid colouring with exactly `⌊n/2⌋` black vertices.

**Not proved here.** Every simple graph of this kind has a vertex of degree at most two. Whether the
black spectrum of *every* connected subcubic graph that is not cubic is an interval stays open; the
theorem settles the case without a `K₄` minor only.

**Method.** A *link* is a connected set `S` of vertices with two marked vertices `a`, `b` that have
one further neighbour each outside `S`. The colours of the two outer neighbours and whether each of
them has a neighbour of its own colour in `S` give sixteen sets of possible numbers of black
vertices. The induction carries that all sixteen sets are intervals together with a table of
bounds for (minimum of one set) - (maximum of another). Nine tables suffice; that they are
closed under joining two links by an edge and under putting two links in parallel is a finite
computation (`star_0` to `para_8`, `chk_base`, `chk_close`, `chk_arms`), checked by the kernel, and
`check_sound` shows that such a computation proves the statement about sets. `decomp` shows that in
a subcubic graph without a `K₄` minor every link arises in this way.
-/

namespace PmP05

open Finset

section Defs
variable {V : Type*}

/-- The graph of monochromatic edges: `u` and `v` are adjacent in `G` and have the same colour. -/
def monoGraph (G : SimpleGraph V) (c : V → Bool) : SimpleGraph V where
  Adj u v := G.Adj u v ∧ c u = c v
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => G.irrefl h.1⟩

/-- A 2-colouring (`true` = black) is valid if every monochromatic component has at most two
vertices. -/
def Valid (G : SimpleGraph V) (c : V → Bool) : Prop :=
  ∀ C : (monoGraph G c).ConnectedComponent, C.supp.ncard ≤ 2

/-- The black spectrum: all numbers of black vertices of valid colourings. -/
def blackSpectrum [Fintype V] (G : SimpleGraph V) : Set ℕ :=
  {b | ∃ c : V → Bool, Valid G c ∧ (univ.filter (fun v => c v = true)).card = b}

/-- Every vertex has at most three neighbours. -/
def Subcubic (G : SimpleGraph V) : Prop := ∀ v, (G.neighborSet v).ncard ≤ 3

end Defs

/-! ### Intervals of natural numbers -/

section Numbers

/-- All sums `d + a + b` with `a ∈ A` and `b ∈ B`. -/
def sm (d : ℕ) (A B : Set ℕ) : Set ℕ := {n | ∃ a ∈ A, ∃ b ∈ B, n = d + a + b}

theorem sm_mem {d : ℕ} {A B : Set ℕ} {a b : ℕ} (ha : a ∈ A) (hb : b ∈ B) : d + a + b ∈ sm d A B :=
  ⟨a, ha, b, hb, rfl⟩

theorem sm_union_left (d : ℕ) (A A' B : Set ℕ) : sm d (A ∪ A') B = sm d A B ∪ sm d A' B := by
  ext n
  constructor
  · rintro ⟨a, ha | ha, b, hb, rfl⟩
    · exact Or.inl (sm_mem ha hb)
    · exact Or.inr (sm_mem ha hb)
  · rintro (⟨a, ha, b, hb, rfl⟩ | ⟨a, ha, b, hb, rfl⟩)
    · exact sm_mem (Or.inl ha) hb
    · exact sm_mem (Or.inr ha) hb

theorem sm_union_right (d : ℕ) (A B B' : Set ℕ) : sm d A (B ∪ B') = sm d A B ∪ sm d A B' := by
  ext n
  constructor
  · rintro ⟨a, ha, b, hb | hb, rfl⟩
    · exact Or.inl (sm_mem ha hb)
    · exact Or.inr (sm_mem ha hb)
  · rintro (⟨a, ha, b, hb, rfl⟩ | ⟨a, ha, b, hb, rfl⟩)
    · exact sm_mem ha (Or.inl hb)
    · exact sm_mem ha (Or.inr hb)

/-- The sum of two intervals is an interval. -/
theorem oc_sm {d : ℕ} {A B : Set ℕ} (hA : A.OrdConnected) (hB : B.OrdConnected) :
    (sm d A B).OrdConnected := by
  refine ⟨?_⟩
  rintro _ ⟨a, ha, b, hb, rfl⟩ _ ⟨a', ha', b', hb', rfl⟩ z ⟨h1, h2⟩
  have hu : ∀ t, min a a' ≤ t → t ≤ max a a' → t ∈ A := by
    intro t h3 h4
    rcases le_total a a' with h | h
    · exact hA.out ha ha' ⟨by omega, by omega⟩
    · exact hA.out ha' ha ⟨by omega, by omega⟩
  have hv : ∀ t, min b b' ≤ t → t ≤ max b b' → t ∈ B := by
    intro t h3 h4
    rcases le_total b b' with h | h
    · exact hB.out hb hb' ⟨by omega, by omega⟩
    · exact hB.out hb' hb ⟨by omega, by omega⟩
  by_cases h : z ≤ d + max a a' + min b b'
  · by_cases h' : d + min a a' + min b b' ≤ z
    · exact ⟨z - d - min b b', hu _ (by omega) (by omega), min b b', hv _ le_rfl (by omega),
        by omega⟩
    · omega
  · exact ⟨max a a', hu _ (by omega) le_rfl, z - d - max a a', hv _ (by omega) (by omega),
      by omega⟩

/-- Two intervals that overlap or are adjacent have an interval as their union. -/
theorem oc_union {A B : Set ℕ} (hA : A.OrdConnected) (hB : B.OrdConnected)
    (h1 : ∃ a ∈ A, ∃ b ∈ B, a ≤ b + 1) (h2 : ∃ a ∈ A, ∃ b ∈ B, b ≤ a + 1) :
    (A ∪ B).OrdConnected := by
  obtain ⟨a, ha, b, hb, hab⟩ := h1
  obtain ⟨a', ha', b', hb', hab'⟩ := h2
  have key : ∀ x ∈ A, ∀ y ∈ B, ∀ z, (x ≤ z ∧ z ≤ y) ∨ (y ≤ z ∧ z ≤ x) → z ∈ A ∪ B := by
    rintro x hx y hy z (⟨h3, h4⟩ | ⟨h3, h4⟩)
    · -- `z` lies above an element of `A` and below an element of `B`
      by_cases h5 : z ≤ a'
      · exact Or.inl (hA.out hx ha' ⟨h3, h5⟩)
      · exact Or.inr (hB.out hb' hy ⟨by omega, h4⟩)
    · by_cases h5 : a ≤ z
      · exact Or.inl (hA.out ha hx ⟨h5, h4⟩)
      · exact Or.inr (hB.out hy hb ⟨h3, by omega⟩)
  refine ⟨?_⟩
  rintro x (hx | hx) y (hy | hy) z ⟨h3, h4⟩
  · exact Or.inl (hA.out hx hy ⟨h3, h4⟩)
  · exact key x hx y hy z (Or.inl ⟨h3, h4⟩)
  · exact key y hy x hx z (Or.inr ⟨h3, h4⟩)
  · exact Or.inr (hB.out hx hy ⟨h3, h4⟩)

theorem oc_union_of_mem {A B : Set ℕ} (hA : A.OrdConnected) (hB : B.OrdConnected) {x : ℕ}
    (h1 : x ∈ A) (h2 : x ∈ B) : (A ∪ B).OrdConnected :=
  oc_union hA hB ⟨x, h1, x, h2, by omega⟩ ⟨x, h1, x, h2, by omega⟩

/-- The value one for black and zero for white. -/
def dl (k : Bool) : ℕ := if k then 1 else 0

end Numbers

/-! ### Tables of distances

All sets of counts in the proof are intervals `R 0, …, R 15`. A *table* `A` records which of them are
non-empty (the bits of `A.1`) and, for each pair `x, y`, a number `bd A.2 x y` (a three-bit digit of
`A.2`) such that `min (R x) + 2 ≤ max (R y) + bd A.2 x y`; the digit `7` means "no information". -/

section Tables

/-- Digit of a table. -/
def bd (M x y : ℕ) : ℕ := M / 8 ^ (16 * x + y) % 8

/-- The smallest element of `X` exceeds the largest element of `Y` by at most `c - 2`. -/
def Near (c : ℕ) (X Y : Set ℕ) : Prop := ∃ a ∈ X, ∃ b ∈ Y, a + 2 ≤ b + c

/-- The sets `R 0, …, R 15` are intervals and obey the table `A`. -/
structure Sat (A : ℕ × ℕ) (R : ℕ → Set ℕ) : Prop where
  ne : ∀ x < 16, A.1.testBit x = true → (R x).Nonempty
  emp : ∀ x < 16, A.1.testBit x = false → R x = ∅
  oc : ∀ x < 16, (R x).OrdConnected
  near : ∀ x < 16, ∀ y < 16, A.1.testBit x = true → A.1.testBit y = true → bd A.2 x y ≠ 7 →
    Near (bd A.2 x y) (R x) (R y)

/-- A term `(d, y, z)` stands for the set `d + R₁ y + R₂ z`. -/
abbrev Term := ℕ × ℕ × ℕ

/-- The union of the sets given by a list of terms. -/
def un (R₁ R₂ : ℕ → Set ℕ) (L : List Term) : Set ℕ :=
  {n | ∃ p ∈ L, n ∈ sm p.1 (R₁ p.2.1) (R₂ p.2.2)}

/-- The bound for two terms that follows from the tables. -/
def pb (A₁ A₂ : ℕ × ℕ) (c : ℕ) (p q : Term) : Bool :=
  bd A₁.2 p.2.1 q.2.1 != 7 && bd A₂.2 p.2.2 q.2.2 != 7 &&
    Nat.ble (p.1 + bd A₁.2 p.2.1 q.2.1 + bd A₂.2 p.2.2 q.2.2) (c + 2 + q.1)

/-- Every term touches the union of the earlier ones. -/
def conn (A₁ A₂ : ℕ × ℕ) : List Term → List Term → Bool
  | _, [] => true
  | acc, r :: rs => acc.any (fun p => pb A₁ A₂ 3 r p) && acc.any (fun p => pb A₁ A₂ 3 p r) &&
      conn A₁ A₂ (r :: acc) rs

/-- The term is non-empty. -/
def av (A₁ A₂ : ℕ × ℕ) (p : Term) : Bool := A₁.1.testBit p.2.1 && A₂.1.testBit p.2.2

/-- The table `A` is a consequence of the tables `A₁`, `A₂` when `R x` is the union of `L x`. -/
def check (L : ℕ → List Term) (A₁ A₂ A : ℕ × ℕ) : Bool :=
  (List.range 16).all fun x =>
    (match (L x).filter (av A₁ A₂) with
      | [] => !A.1.testBit x
      | p :: rs => A.1.testBit x && conn A₁ A₂ [p] rs &&
        (List.range 16).all fun y => !A.1.testBit y || bd A.2 x y == 7 ||
          (p :: rs).any fun p => ((L y).filter (av A₁ A₂)).any fun q => pb A₁ A₂ (bd A.2 x y) p q)

/-- All terms refer to sets with index below 16. -/
def small (L : ℕ → List Term) : Prop := ∀ x < 16, ∀ p ∈ L x, p.2.1 < 16 ∧ p.2.2 < 16

variable {A₁ A₂ A : ℕ × ℕ} {R₁ R₂ R : ℕ → Set ℕ}

theorem pb_near (h₁ : Sat A₁ R₁) (h₂ : Sat A₂ R₂) {c : ℕ} {p q : Term}
    (hp : p.2.1 < 16 ∧ p.2.2 < 16) (hq : q.2.1 < 16 ∧ q.2.2 < 16)
    (ap : av A₁ A₂ p = true) (aq : av A₁ A₂ q = true) (h : pb A₁ A₂ c p q = true) :
    Near c (sm p.1 (R₁ p.2.1) (R₂ p.2.2)) (sm q.1 (R₁ q.2.1) (R₂ q.2.2)) := by
  simp only [av, Bool.and_eq_true] at ap aq
  simp only [pb, Bool.and_eq_true, bne_iff_ne, ne_eq, Nat.ble_eq] at h
  obtain ⟨a, ha, b, hb, e⟩ := h₁.near _ hp.1 _ hq.1 ap.1 aq.1 h.1.1
  obtain ⟨a', ha', b', hb', e'⟩ := h₂.near _ hp.2 _ hq.2 ap.2 aq.2 h.1.2
  exact ⟨_, sm_mem ha ha', _, sm_mem hb hb', by omega⟩

theorem conn_oc (h₁ : Sat A₁ R₁) (h₂ : Sat A₂ R₂) :
    ∀ (rs acc : List Term), (∀ p ∈ acc, (p.2.1 < 16 ∧ p.2.2 < 16) ∧ av A₁ A₂ p = true) →
      (∀ p ∈ rs, (p.2.1 < 16 ∧ p.2.2 < 16) ∧ av A₁ A₂ p = true) →
      (un R₁ R₂ acc).OrdConnected → conn A₁ A₂ acc rs = true →
      (un R₁ R₂ (acc ++ rs)).OrdConnected := by
  intro rs
  induction rs with
  | nil => intro acc _ _ h _; simpa using h
  | cons r rs ih =>
    intro acc h3 h4 h5 h6
    simp only [conn, Bool.and_eq_true, List.any_eq_true] at h6
    obtain ⟨⟨⟨p, hp, e1⟩, ⟨q, hq, e2⟩⟩, h7⟩ := h6
    have hr := h4 r (by simp)
    obtain ⟨a, ha, b, hb, e3⟩ := pb_near h₁ h₂ hr.1 (h3 p hp).1 hr.2 (h3 p hp).2 e1
    obtain ⟨a', ha', b', hb', e4⟩ := pb_near h₁ h₂ (h3 q hq).1 hr.1 (h3 q hq).2 hr.2 e2
    have h8 : (un R₁ R₂ (r :: acc)).OrdConnected := by
      have := oc_union (oc_sm (d := r.1) (h₁.oc _ hr.1.1) (h₂.oc _ hr.1.2)) h5
        ⟨a, ha, b, ⟨p, hp, hb⟩, by omega⟩ ⟨b', hb', a', ⟨q, hq, ha'⟩, by omega⟩
      convert this using 1
      ext n
      simp only [un, List.mem_cons, exists_eq_or_imp, Set.mem_union, Set.mem_ofPred_eq]
    have h9 := ih (r :: acc) (by
      intro p hp
      rcases List.mem_cons.1 hp with rfl | hp
      · exact hr
      · exact h3 p hp) (fun p hp => h4 p (List.mem_cons_of_mem _ hp)) h8 h7
    convert h9 using 1
    ext n
    simp only [un, List.mem_append, List.mem_cons, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨p, h, hn⟩; exact ⟨p, by tauto, hn⟩
    · rintro ⟨p, h, hn⟩; exact ⟨p, by tauto, hn⟩

/-- Soundness of the table computation. -/
theorem check_sound (L : ℕ → List Term) (hL : small L) (h₁ : Sat A₁ R₁) (h₂ : Sat A₂ R₂)
    (hR : ∀ x < 16, R x = un R₁ R₂ (L x)) (h : check L A₁ A₂ A = true) : Sat A R := by
  have mem : ∀ x < 16, ∀ p ∈ (L x).filter (av A₁ A₂),
      (p.2.1 < 16 ∧ p.2.2 < 16) ∧ av A₁ A₂ p = true := fun x hx p hp =>
    ⟨hL x hx p (List.mem_filter.1 hp).1, (List.mem_filter.1 hp).2⟩
  have hR' : ∀ x < 16, R x = un R₁ R₂ ((L x).filter (av A₁ A₂)) := by
    intro x hx
    rw [hR x hx]
    ext n
    constructor
    · rintro ⟨p, hp, hn⟩
      refine ⟨p, List.mem_filter.2 ⟨hp, ?_⟩, hn⟩
      obtain ⟨a, ha, b, hb, -⟩ := hn
      have hs := hL x hx p hp
      simp only [av, Bool.and_eq_true]
      constructor
      · by_contra hc
        rw [h₁.emp _ hs.1 (by simpa using hc)] at ha
        exact ha
      · by_contra hc
        rw [h₂.emp _ hs.2 (by simpa using hc)] at hb
        exact hb
    · rintro ⟨p, hp, hn⟩
      exact ⟨p, (List.mem_filter.1 hp).1, hn⟩
  have nonem : ∀ x < 16, ∀ p ∈ (L x).filter (av A₁ A₂),
      (sm p.1 (R₁ p.2.1) (R₂ p.2.2)).Nonempty := by
    intro x hx p hp
    obtain ⟨hs, ha⟩ := mem x hx p hp
    simp only [av, Bool.and_eq_true] at ha
    obtain ⟨a, ha'⟩ := h₁.ne _ hs.1 ha.1
    obtain ⟨b, hb'⟩ := h₂.ne _ hs.2 ha.2
    exact ⟨_, sm_mem ha' hb'⟩
  simp only [check, List.all_eq_true, List.mem_range] at h
  have key : ∀ x < 16, (A.1.testBit x = false ∧ (L x).filter (av A₁ A₂) = []) ∨
      (A.1.testBit x = true ∧ ∃ p rs, (L x).filter (av A₁ A₂) = p :: rs ∧
        conn A₁ A₂ [p] rs = true ∧ ∀ y < 16, A.1.testBit y = true → bd A.2 x y ≠ 7 →
          ∃ p ∈ (L x).filter (av A₁ A₂), ∃ q ∈ (L y).filter (av A₁ A₂),
            pb A₁ A₂ (bd A.2 x y) p q = true) := by
    intro x hx
    have := h x hx
    split at this
    · next e => exact Or.inl ⟨by simpa using this, e⟩
    · next p rs e =>
      simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, Bool.or_eq_true,
        List.any_eq_true, beq_iff_eq, Bool.not_eq_true'] at this
      refine Or.inr ⟨this.1.1, p, rs, e, this.1.2, fun y hy h1 h2 => ?_⟩
      rcases this.2 y hy with (h3 | h3) | ⟨p', hp', q, hq, h3⟩
      · rw [h1] at h3; exact absurd h3 (by simp)
      · exact absurd h3 h2
      · exact ⟨p', e ▸ hp', q, hq, h3⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x hx hb
    rcases key x hx with ⟨h1, _⟩ | ⟨_, p, rs, e, _⟩
    · rw [hb] at h1; exact absurd h1 (by simp)
    · have hp : p ∈ (L x).filter (av A₁ A₂) := by rw [e]; simp
      obtain ⟨n, hn⟩ := nonem x hx p hp
      rw [hR' x hx]
      exact ⟨n, p, hp, hn⟩
  · intro x hx hb
    rcases key x hx with ⟨_, e⟩ | ⟨h1, _⟩
    · rw [hR' x hx, e]
      ext n; simp [un]
    · rw [hb] at h1; exact absurd h1 (by simp)
  · intro x hx
    rcases key x hx with ⟨_, e⟩ | ⟨_, p, rs, e, hc, _⟩
    · rw [hR' x hx, e]
      have : un R₁ R₂ [] = ∅ := by ext n; simp [un]
      rw [this]; exact Set.ordConnected_empty
    · have hm := mem x hx
      rw [e] at hm
      rw [hR' x hx, e]
      refine conn_oc h₁ h₂ rs [p] (fun q hq => hm q (by simp at hq; simp [hq]))
        (fun q hq => hm q (by simp [hq])) ?_ hc
      have hp := hm p (by simp)
      have := oc_sm (d := p.1) (h₁.oc _ hp.1.1) (h₂.oc _ hp.1.2)
      convert this using 1
      ext n; simp [un]
  · intro x hx y hy hb hb' h7
    rcases key x hx with ⟨h1, _⟩ | ⟨_, _, _, _, _, hc⟩
    · rw [hb] at h1; exact absurd h1 (by simp)
    · obtain ⟨p, hp, q, hq, h3⟩ := hc y hy hb' h7
      obtain ⟨a, ha, b, hb, e⟩ := pb_near h₁ h₂ (mem x hx p hp).1 (mem y hy q hq).1
        (mem x hx p hp).2 (mem y hy q hq).2 h3
      rw [hR' x hx, hR' y hy]
      exact ⟨a, ⟨p, hp, ha⟩, b, ⟨q, hq, hb⟩, e⟩

/-! ### The tables that occur -/

/-- Index of the set with colours `k, l` of the two outer ends and `i, j` like neighbours. -/
def ix (k l i j : Bool) : ℕ := 8 * dl k + 4 * dl l + 2 * dl i + dl j

/-- Index of the set of an arm: `c` like neighbours for an outer vertex of colour `m`. -/
def ia (c m : Bool) : ℕ := 2 * dl c + dl m

/-- Trivial table: all sets equal to `{0}`. -/
def unitT : ℕ × ℕ := (65535,
  0x492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492)

/-- Table of an arm attached by one edge. -/
def attT : ℕ × ℕ := (15,
  0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff5dafffffffffe92fffffffff492fffffffff4da)

/-- Table of an arm that is not attached. -/
def looseT : ℕ × ℕ := (3,
  0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffd2ffffffffffd2)

/-- Table of a single edge. -/
def edgeT : ℕ × ℕ := (33048,
  0x5ffffaffa5ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff5ffffaffa5ffffffffffffffffffffffffffffffffffffff5ffffaffa5ff5ffffaffa5ffffffffffffffffffffffffffffffffffffff)

/-- Table of a link that consists of one vertex with an arm. -/
def baseT : ℕ × ℕ := (5729,
  0xffffffffffffffffffffffffffffffffffffffae57e8fff9ffffffffffffffbe9fed7ffaffae97e97ff9ffffffffffffffffffffffffffae97e97ff9ffbe9fed7ffaffffffffffffffffffffffffffffffffffffffffffffffffffbe9fed7ffa)

/-- Tables of all other links. -/
def linkT : List (ℕ × ℕ) := [
  (31127,
  0xffffffffffffe935fa5fae92e935fa5fae92e925fa5fae92e9b5fa7fae92ffffffffffffffffffffffffe935fa5fae92ed37fa5fae92ffffffffffffffffffffffffe935fa5fae92ffffffffffffed37fa5fae92e9b5fa7fae92edc7fb7fbeda),
  (38777,
  0x5fae92e925faffffffffffffffffffffffff5fae92e925faffffffffffff5fae92e925fa5fae92e925fa5fae92e925faffffffffffff5fae92e925fa5fae92e925fa5fae92e925fa5fae92e925faffffffffffffffffffffffff5fae92e925fa),
  (28951,
  0xffffffffffffe92ffaffae91e92ffaffae91e92ff9ff9e49ffffffffffffffffffffffffffffffffffffe92ffaffae91ffffffffffffffffffffffffffffffffffffe92ffaffae91ffffffffffffedbffaffae92edbffaffae92edbffaffae92),
  (63359,
  0x4dbe9bed36da49be9bed26d24d3e9aed369a492e92e92492ffffffffffff4dbe9bed36da6dae92e9a4924d3e9aed369affffffffffff6daed2e924924dbe9bed36da49be9bed26d26daed2e9a49271bedaedb69a6e3edbeda6d24dbe9bed36da),
  (32759,
  0xffffffffffffe9b49b6d2ed2ed369a4d3e9ae92492492e91e9b49b6daed2edb69b71bedae9a4926dae92ed369a4d3e9aed36da4d3e9aed26da492e92edb6e36d3edae9b49b6d2ed2ffffffffffffed36da4d3e9ae9b49b6daed2edb69b6d3eda),
  (55165,
  0x4bbe9aed26ba4bae52e924b9ffffffffffff27ae51e89479ffffffffffff4bbe9aed26ba4bae52e924b94bae52e924b9ffffffffffff4bae91e894794bbe9aed26ba4bae52e924b96fae92e924b96fae92e924b9ffffffffffff4bbe9aed26ba),
  (65535,
  0x4dc6a37138da69b49b6d26d26d369a4d369a4924924924926a349b8da6d24dc6a37138da69a49269a4926d369a4d369a7138da4d369a6d26d24924924dc6a37138da69b49b6d26d28da6d369b4da7138da4d369a6a349b8da6d24dc6a37138da),
  (46971,
  0x5d3e9aed27d2ffffffffffff5d2e92e8a5d13cae51e895c9ffffffffffff5d3e9aed27d25d2e51e915c95d2e92e8a5d1ffffffffffff5d2e92e8a5d15d3e9aed27d25d2e92e8a5d17dae92e925d1ffffffffffff7dae92e925d15d3e9aed27d2)]

/-- Terms for a vertex with an arm. -/
def Lbase (x : ℕ) : List Term :=
  let k := x.testBit 3; let l := x.testBit 2; let i := x.testBit 1; let j := x.testBit 0
  ([(false, false), (false, true), (true, false), (true, true)].filter fun mc =>
    i == (mc.1 == k) && j == (mc.1 == l) && Nat.ble (dl i + dl j + dl mc.2) 1).map
      fun mc => (dl mc.1, ia mc.2 mc.1, 3)

/-- Terms for two links joined by an edge. -/
def Lstar (x : ℕ) : List Term :=
  let k := x.testBit 3; let l := x.testBit 2; let i := x.testBit 1; let j := x.testBit 0
  [(false, false), (false, true), (true, false), (true, true)].map fun rt =>
    (0, ix k rt.1 i rt.2, ix (if rt.2 then rt.1 else !rt.1) l rt.2 j)

/-- Ways to distribute at most one like neighbour. -/
def ways (i : Bool) : List (Bool × Bool) :=
  if i then [(false, false)] else [(false, false), (true, false), (false, true)]

/-- Terms for two vertices joined by two links. -/
def Lpara (x : ℕ) : List Term :=
  let k := x.testBit 3; let l := x.testBit 2; let i := x.testBit 1; let j := x.testBit 0
  let m := if i then k else !k; let n := if j then l else !l
  (ways i).flatMap fun b => (ways j).map fun c =>
    (dl m + dl n, ix m n b.1 c.1, ix m n b.2 c.2)

/-- Terms for a vertex whose two neighbours are the ends of a link. -/
def Lclose (x : ℕ) : List Term :=
  if 4 ≤ x then [] else
  let k := x.testBit 0
  if x.testBit 1 then [(dl k, ix k k false false, 3)] else
    [(dl !k, ix (!k) (!k) false false, 3), (dl !k, ix (!k) (!k) true false, 3),
      (dl !k, ix (!k) (!k) false true, 3)]

/-- Terms for a vertex with two arms. -/
def Larms (x : ℕ) : List Term :=
  if 4 ≤ x then [] else
  let k := x.testBit 0
  if x.testBit 1 then [(dl k, ia false k, ia false k)] else
    [(dl !k, ia false (!k), ia false (!k)), (dl !k, ia true (!k), ia false (!k)),
      (dl !k, ia false (!k), ia true (!k))]

/-- All tables of links. -/
def linkA : List (ℕ × ℕ) := baseT :: linkT

/-- The tables number `n` and `m` can be joined by an edge. -/
def rowS (n m : ℕ) : Bool :=
  linkT.any fun c => check Lstar (linkA.getD n baseT) (linkA.getD m baseT) c

/-- The tables number `n` and `m` can be put in parallel; number `0` for the second one is an
edge. -/
def rowP (n m : ℕ) : Bool :=
  linkT.any fun c => check Lpara (linkA.getD n baseT) ((edgeT :: linkA).getD m baseT) c

theorem star_0 : (List.range 9).all (rowS 0) = true := by decide +kernel
theorem star_1 : (List.range 9).all (rowS 1) = true := by decide +kernel
theorem star_2 : (List.range 9).all (rowS 2) = true := by decide +kernel
theorem star_3 : (List.range 9).all (rowS 3) = true := by decide +kernel
theorem star_4 : (List.range 9).all (rowS 4) = true := by decide +kernel
theorem star_5 : (List.range 9).all (rowS 5) = true := by decide +kernel
theorem star_6 : (List.range 9).all (rowS 6) = true := by decide +kernel
theorem star_7 : (List.range 9).all (rowS 7) = true := by decide +kernel
theorem star_8 : (List.range 9).all (rowS 8) = true := by decide +kernel
theorem para_0 : (List.range 10).all (rowP 0) = true := by decide +kernel
theorem para_1 : (List.range 10).all (rowP 1) = true := by decide +kernel
theorem para_2 : (List.range 10).all (rowP 2) = true := by decide +kernel
theorem para_3 : (List.range 10).all (rowP 3) = true := by decide +kernel
theorem para_4 : (List.range 10).all (rowP 4) = true := by decide +kernel
theorem para_5 : (List.range 10).all (rowP 5) = true := by decide +kernel
theorem para_6 : (List.range 10).all (rowP 6) = true := by decide +kernel
theorem para_7 : (List.range 10).all (rowP 7) = true := by decide +kernel
theorem para_8 : (List.range 10).all (rowP 8) = true := by decide +kernel

theorem chk_star {a b : ℕ × ℕ} (ha : a ∈ linkA) (hb : b ∈ linkA) :
    ∃ c ∈ linkT, check Lstar a b c = true := by
  obtain ⟨n, hn, rfl⟩ := List.mem_iff_getElem.1 ha
  obtain ⟨m, hm, rfl⟩ := List.mem_iff_getElem.1 hb
  have l : linkA.length = 9 := rfl
  have all : ∀ n < 9, (List.range 9).all (rowS n) = true := by
    intro n hn
    interval_cases n
    exacts [star_0, star_1, star_2, star_3, star_4, star_5, star_6, star_7, star_8]
  have h := List.all_eq_true.1 (all n (l ▸ hn)) m (List.mem_range.2 (l ▸ hm))
  unfold rowS at h
  rw [List.any_eq_true] at h
  obtain ⟨c, hc, h⟩ := h
  refine ⟨c, hc, ?_⟩
  rwa [← List.getElem_eq_getD (h := hn), ← List.getElem_eq_getD (h := hm)] at h

theorem chk_para {a b : ℕ × ℕ} (ha : a ∈ linkA) (hb : b ∈ edgeT :: linkA) :
    ∃ c ∈ linkT, check Lpara a b c = true := by
  obtain ⟨n, hn, rfl⟩ := List.mem_iff_getElem.1 ha
  obtain ⟨m, hm, rfl⟩ := List.mem_iff_getElem.1 hb
  have l : linkA.length = 9 := rfl
  have l' : (edgeT :: linkA).length = 10 := rfl
  have all : ∀ n < 9, (List.range 10).all (rowP n) = true := by
    intro n hn
    interval_cases n
    exacts [para_0, para_1, para_2, para_3, para_4, para_5, para_6, para_7, para_8]
  have h := List.all_eq_true.1 (all n (l ▸ hn)) m (List.mem_range.2 (l' ▸ hm))
  unfold rowP at h
  rw [List.any_eq_true] at h
  obtain ⟨c, hc, h⟩ := h
  refine ⟨c, hc, ?_⟩
  rwa [← List.getElem_eq_getD (h := hn), ← List.getElem_eq_getD (h := hm)] at h

theorem chk_base {a : ℕ × ℕ} (ha : a = attT ∨ a = looseT) : check Lbase a unitT baseT = true := by
  rcases ha with rfl | rfl <;> decide +kernel

theorem chk_close : linkT.all (fun a => check Lclose a unitT attT) = true := by
  decide +kernel

theorem chk_arms {a b : ℕ × ℕ} (ha : a = attT ∨ a = looseT) (hb : b = attT ∨ b = looseT) :
    check Larms a b attT = true := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> decide +kernel

theorem small_base : small Lbase := by unfold small; decide +kernel
theorem small_star : small Lstar := by unfold small; decide +kernel
theorem small_para : small Lpara := by unfold small; decide +kernel
theorem small_close : small Lclose := by unfold small; decide +kernel
theorem small_arms : small Larms := by unfold small; decide +kernel

end Tables

/-! ### Valid colourings, locally -/

section Local
variable {V : Type*}

/-- No vertex of `S` has two neighbours in `S` of its own colour. -/
def LV (G : SimpleGraph V) (S : Finset V) (c : V → Bool) : Prop :=
  ∀ v ∈ S, ∀ a ∈ S, ∀ b ∈ S, G.Adj v a → G.Adj v b → c a = c v → c b = c v → a = b

/-- A colouring is valid if and only if no vertex has two neighbours of its own colour. -/
theorem valid_iff [Fintype V] (G : SimpleGraph V) (c : V → Bool) :
    Valid G c ↔ LV G univ c := by
  constructor
  · intro h v _ a _ b _ ha hb hca hcb
    by_contra hab
    have hs : ({v, a, b} : Set V) ⊆ ((monoGraph G c).connectedComponentMk v).supp := by
      intro x hx
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rw [SimpleGraph.ConnectedComponent.mem_supp_iff, SimpleGraph.ConnectedComponent.eq]
      rcases hx with rfl | rfl | rfl
      · exact SimpleGraph.Reachable.refl _
      · exact (SimpleGraph.Adj.reachable (G := monoGraph G c) ⟨ha, hca.symm⟩).symm
      · exact (SimpleGraph.Adj.reachable (G := monoGraph G c) ⟨hb, hcb.symm⟩).symm
    have h3 : ({v, a, b} : Set V).ncard = 3 := by
      rw [Set.ncard_eq_three]
      exact ⟨v, a, b, ha.ne, hb.ne, hab, rfl⟩
    have := Set.ncard_le_ncard hs (Set.toFinite _)
    have := h ((monoGraph G c).connectedComponentMk v)
    omega
  · intro h' C
    have h : ∀ v a b, G.Adj v a → G.Adj v b → c a = c v → c b = c v → a = b :=
      fun v a b => h' v (mem_univ _) a (mem_univ _) b (mem_univ _)
    induction C using SimpleGraph.ConnectedComponent.ind with
    | h v =>
    have key : ∀ x, (monoGraph G c).Reachable v x → x = v ∨ (monoGraph G c).Adj v x := by
      rintro x ⟨w⟩
      induction w with
      | nil => exact Or.inl rfl
      | @cons u y z huy _ ih =>
        rcases ih with rfl | hyz
        · exact Or.inr huy
        · exact Or.inl (h y z u hyz.1 huy.1.symm hyz.2.symm huy.2)
    by_cases hw : ∃ w, (monoGraph G c).Adj v w
    · obtain ⟨w, hw⟩ := hw
      have hs : ((monoGraph G c).connectedComponentMk v).supp ⊆ {v, w} := by
        intro x hx
        rw [SimpleGraph.ConnectedComponent.mem_supp_iff, SimpleGraph.ConnectedComponent.eq] at hx
        rcases key x hx.symm with rfl | hx
        · simp
        · exact Or.inr (h v x w hx.1 hw.1 hx.2.symm hw.2.symm)
      exact (Set.ncard_le_ncard hs (Set.toFinite _)).trans (Set.ncard_pair hw.ne).le
    · have hs : ((monoGraph G c).connectedComponentMk v).supp ⊆ {v} := by
        intro x hx
        rw [SimpleGraph.ConnectedComponent.mem_supp_iff, SimpleGraph.ConnectedComponent.eq] at hx
        rcases key x hx.symm with rfl | hx
        · simp
        · exact absurd ⟨x, hx⟩ hw
      have := Set.ncard_le_ncard hs (Set.toFinite _)
      rw [Set.ncard_singleton] at this
      omega

end Local

/-! ### Links and arms -/

section Links
open Classical
variable {V : Type*} {G : SimpleGraph V}

/-- `1` if `p` holds and `0` otherwise. -/
noncomputable def one (p : Prop) : ℕ := if p then 1 else 0

theorem one_pos {p : Prop} (h : p) : one p = 1 := by simp [one, h]
theorem one_neg {p : Prop} (h : ¬ p) : one p = 0 := by simp [one, h]
theorem one_false (p : Prop) : one (False ∧ p) = 0 := one_neg (by simp)
theorem one_congr {p q : Prop} (h : p ↔ q) : one p = one q := by simp [one, h]

/-- Number of vertices of `S` with property `α` and colour `k`. -/
noncomputable def hit (S : Finset V) (α : V → Prop) (c : V → Bool) (k : Bool) : ℕ :=
  (S.filter (fun v => α v ∧ c v = k)).card

/-- Number of neighbours of `v` in `S` that have the colour of `v`. -/
noncomputable def like (G : SimpleGraph V) (S : Finset V) (c : V → Bool) (v : V) : ℕ :=
  hit S (G.Adj v) c (c v)

/-- Number of black vertices in `S`. -/
def cnt (S : Finset V) (c : V → Bool) : ℕ := (S.filter (fun x => c x = true)).card

theorem hit_congr {S : Finset V} {α α' : V → Prop} {c c' : V → Bool} {k : Bool}
    (h : ∀ v ∈ S, (α v ↔ α' v)) (hc : ∀ v ∈ S, c' v = c v) : hit S α' c' k = hit S α c k := by
  unfold hit
  congr 1
  apply filter_congr
  intro x hx
  rw [hc x hx, h x hx]

theorem hit_zero {S : Finset V} {α : V → Prop} {c : V → Bool} {k : Bool} (h : ∀ v ∈ S, ¬ α v) :
    hit S α c k = 0 := by
  unfold hit
  rw [card_eq_zero, filter_eq_empty_iff]
  exact fun x hx h' => h x hx h'.1

theorem hit_union {S S' : Finset V} (h : Disjoint S S') (α : V → Prop) (c : V → Bool) (k : Bool) :
    hit (S ∪ S') α c k = hit S α c k + hit S' α c k := by
  unfold hit
  rw [filter_union, card_union_of_disjoint]
  exact disjoint_filter_filter h

theorem hit_insert {S : Finset V} {y : V} (h : y ∉ S) (α : V → Prop) (c : V → Bool) (k : Bool) :
    hit (insert y S) α c k = one (α y ∧ c y = k) + hit S α c k := by
  unfold hit one
  rw [filter_insert]
  split_ifs with h1
  · rw [card_insert_of_notMem (fun h2 => h (mem_filter.1 h2).1), add_comm]
  · rw [zero_add]

theorem hit_eq {S : Finset V} {a : V} (ha : a ∈ S) (c : V → Bool) (k : Bool) :
    hit S (· = a) c k = one (c a = k) := by
  unfold hit one
  split_ifs with h
  · rw [card_eq_one]
    refine ⟨a, ?_⟩
    ext x
    simp only [mem_filter, mem_singleton]
    exact ⟨fun h => h.2.1, by rintro rfl; exact ⟨ha, rfl, h⟩⟩
  · rw [card_eq_zero, filter_eq_empty_iff]
    rintro x _ ⟨rfl, h'⟩
    exact h h'

theorem cnt_congr {S : Finset V} {c c' : V → Bool} (hs : ∀ x ∈ S, c' x = c x) :
    cnt S c' = cnt S c := by
  unfold cnt
  congr 1
  apply filter_congr
  intro x hx
  rw [hs x hx]

theorem cnt_union {S S' : Finset V} (h : Disjoint S S') (c : V → Bool) :
    cnt (S ∪ S') c = cnt S c + cnt S' c := by
  unfold cnt
  rw [filter_union, card_union_of_disjoint]
  exact disjoint_filter_filter h

theorem cnt_insert {S : Finset V} {y : V} (hy : y ∉ S) (c : V → Bool) :
    cnt (insert y S) c = dl (c y) + cnt S c := by
  unfold cnt dl
  rw [filter_insert]
  split_ifs
  · rw [card_insert_of_notMem (fun h => hy (mem_filter.1 h).1), add_comm]
  · rw [zero_add]

/-- `c` is a valid colouring of the set `S` whose vertices with property `α` have an additional
outer neighbour of colour `k`, those with property `β` one of colour `l`; the first outer neighbour
gets `i` neighbours of its own colour and the second gets `j`. If `d` holds, the two outer
neighbours are also adjacent to each other. -/
def LP (G : SimpleGraph V) (S : Finset V) (α β : V → Prop) (d : Prop) (k l i j : Bool)
    (c : V → Bool) : Prop :=
  (∀ v ∈ S, like G S c v + one (α v ∧ c v = k) + one (β v ∧ c v = l) ≤ 1) ∧
    hit S α c k + one (d ∧ k = l) = dl i ∧ hit S β c l + one (d ∧ k = l) = dl j

/-- Counts of the colourings in `LP`. -/
def Lset (G : SimpleGraph V) (S : Finset V) (α β : V → Prop) (d : Prop) (k l i j : Bool) : Set ℕ :=
  {n | ∃ c, LP G S α β d k l i j c ∧ cnt S c = n}

/-- The same with one kind of outer neighbour only. -/
def AP (G : SimpleGraph V) (S : Finset V) (α : V → Prop) (k i : Bool) (c : V → Bool) : Prop :=
  (∀ v ∈ S, like G S c v + one (α v ∧ c v = k) ≤ 1) ∧ hit S α c k = dl i

/-- Counts of the colourings in `AP`. -/
def Aset (G : SimpleGraph V) (S : Finset V) (α : V → Prop) (k i : Bool) : Set ℕ :=
  {n | ∃ c, AP G S α k i c ∧ cnt S c = n}

theorem LP.congr {S : Finset V} {α β α' β' : V → Prop} {d : Prop} {k l i j : Bool}
    {c c' : V → Bool} (h : LP G S α β d k l i j c) (hc : ∀ v ∈ S, c' v = c v)
    (hα : ∀ v ∈ S, (α v ↔ α' v)) (hβ : ∀ v ∈ S, (β v ↔ β' v)) : LP G S α' β' d k l i j c' := by
  refine ⟨fun v hv => ?_, ?_, ?_⟩
  · have := h.1 v hv
    have e : like G S c' v = like G S c v := by
      unfold like; rw [hc v hv]; exact hit_congr (fun _ _ => Iff.rfl) hc
    rw [e, hc v hv, ← one_congr (and_congr_left' (hα v hv)), ← one_congr (and_congr_left' (hβ v hv))]
    exact this
  · rw [hit_congr hα hc]; exact h.2.1
  · rw [hit_congr hβ hc]; exact h.2.2

theorem AP.congr {S : Finset V} {α α' : V → Prop} {k i : Bool}
    {c c' : V → Bool} (h : AP G S α k i c) (hc : ∀ v ∈ S, c' v = c v)
    (hα : ∀ v ∈ S, (α v ↔ α' v)) : AP G S α' k i c' := by
  refine ⟨fun v hv => ?_, ?_⟩
  · have := h.1 v hv
    have e : like G S c' v = like G S c v := by
      unfold like; rw [hc v hv]; exact hit_congr (fun _ _ => Iff.rfl) hc
    rw [e, hc v hv, ← one_congr (and_congr_left' (hα v hv))]
    exact this
  · rw [hit_congr hα hc]; exact h.2

theorem Lset_congr {S : Finset V} {α β α' β' : V → Prop} {d : Prop} {k l i j : Bool}
    (hα : ∀ v ∈ S, (α v ↔ α' v)) (hβ : ∀ v ∈ S, (β v ↔ β' v)) :
    Lset G S α β d k l i j = Lset G S α' β' d k l i j := by
  ext n
  constructor
  · rintro ⟨c, h, e⟩; exact ⟨c, h.congr (fun _ _ => rfl) hα hβ, e⟩
  · rintro ⟨c, h, e⟩
    exact ⟨c, h.congr (fun _ _ => rfl) (fun v hv => (hα v hv).symm) fun v hv => (hβ v hv).symm, e⟩

theorem Aset_congr {S : Finset V} {α α' : V → Prop} {k i : Bool}
    (hα : ∀ v ∈ S, (α v ↔ α' v)) : Aset G S α k i = Aset G S α' k i := by
  ext n
  constructor
  · rintro ⟨c, h, e⟩; exact ⟨c, h.congr (fun _ _ => rfl) hα, e⟩
  · rintro ⟨c, h, e⟩; exact ⟨c, h.congr (fun _ _ => rfl) fun v hv => (hα v hv).symm, e⟩

theorem dl_inj {a b : Bool} (h : dl a = dl b) : a = b := by
  revert h; cases a <;> cases b <;> simp [dl]

theorem one_decide (a b : Bool) : one (a = b) = dl (a == b) := by cases a <;> cases b <;> simp [one, dl]

theorem dl_le (a : Bool) : dl a ≤ 1 := by cases a <;> simp [dl]

/-! #### Two links joined by an edge -/

section Star
variable {S₁ S₂ : Finset V} {q z : V} {α β : V → Prop}

theorem star_iff (hd : Disjoint S₁ S₂) (hq : q ∈ S₁) (hz : z ∈ S₂) (hqz : G.Adj q z)
    (hu : ∀ x ∈ S₁, ∀ y ∈ S₂, G.Adj x y → x = q ∧ y = z) (hα : ∀ v ∈ S₂, ¬ α v)
    (hβ : ∀ v ∈ S₁, ¬ β v) (k l i j : Bool) (c : V → Bool) :
    LP G (S₁ ∪ S₂) α β False k l i j c ↔
      LP G S₁ α (· = q) False k (c z) i (c q == c z) c ∧
        LP G S₂ (· = z) β False (c q) l (c q == c z) j c := by
  have e1 : ∀ v ∈ S₁, like G (S₁ ∪ S₂) c v = like G S₁ c v + one (v = q ∧ c v = c z) := by
    intro v hv
    unfold like
    rw [hit_union hd]
    congr 1
    by_cases h : v = q
    · subst h
      rw [hit_congr (α := (· = z)) (c := c) (fun y hy => ⟨fun h => h ▸ hqz, fun h => (hu v hv y hy h).2⟩)
        (fun _ _ => rfl), hit_eq hz]
      exact one_congr ⟨fun h => ⟨rfl, h.symm⟩, fun h => h.2.symm⟩
    · rw [hit_zero (fun y hy h' => h (hu v hv y hy h').1), one_neg (fun h' => h h'.1)]
  have e2 : ∀ v ∈ S₂, like G (S₁ ∪ S₂) c v = like G S₂ c v + one (v = z ∧ c v = c q) := by
    intro v hv
    unfold like
    rw [hit_union hd, add_comm]
    congr 1
    by_cases h : v = z
    · subst h
      rw [hit_congr (α := (· = q)) (c := c)
        (fun y hy => ⟨fun h => h ▸ hqz.symm, fun h => (hu y hy v hv h.symm).1⟩)
        (fun _ _ => rfl), hit_eq hq]
      exact one_congr ⟨fun h => ⟨rfl, h.symm⟩, fun h => h.2.symm⟩
    · rw [hit_zero (fun y hy h' => h (hu y hy v hv h'.symm).2), one_neg (fun h' => h h'.1)]
  have e3 : hit (S₁ ∪ S₂) α c k = hit S₁ α c k := by rw [hit_union hd, hit_zero hα, add_zero]
  have e4 : hit (S₁ ∪ S₂) β c l = hit S₂ β c l := by rw [hit_union hd, hit_zero hβ, zero_add]
  have e5 : hit S₁ (· = q) c (c z) + one (False ∧ k = c z) = dl (c q == c z) := by
    rw [hit_eq hq, one_false, add_zero, one_decide]
  have e6 : hit S₂ (· = z) c (c q) + one (False ∧ c q = l) = dl (c q == c z) := by
    rw [hit_eq hz, one_false, add_zero, one_decide, Bool.beq_comm]
  have f := one_false
  unfold LP
  rw [e3, e4]
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨⟨fun v hv => ?_, by rw [f] at h2 ⊢; exact h2, e5⟩,
      ⟨fun v hv => ?_, e6, by rw [f] at h3 ⊢; exact h3⟩⟩
    · have := h1 v (mem_union_left _ hv)
      have o : one (β v ∧ c v = l) = 0 := one_neg fun h => hβ v hv h.1
      beta_reduce at *
      rw [e1 v hv] at this; omega
    · have := h1 v (mem_union_right _ hv)
      have o : one (α v ∧ c v = k) = 0 := one_neg fun h => hα v hv h.1
      beta_reduce at *
      rw [e2 v hv] at this; omega
  · rintro ⟨⟨h1, h2, _⟩, ⟨h3, _, h4⟩⟩
    refine ⟨fun v hv => ?_, by rw [f] at h2 ⊢; exact h2, by rw [f] at h4 ⊢; exact h4⟩
    rcases mem_union.1 hv with hv | hv
    · have := h1 v hv
      have o : one (β v ∧ c v = l) = 0 := one_neg fun h => hβ v hv h.1
      beta_reduce at *
      rw [e1 v hv]; omega
    · have := h3 v hv
      have o : one (α v ∧ c v = k) = 0 := one_neg fun h => hα v hv h.1
      beta_reduce at *
      rw [e2 v hv]; omega

theorem star_set (hd : Disjoint S₁ S₂) (hq : q ∈ S₁) (hz : z ∈ S₂) (hqz : G.Adj q z)
    (hu : ∀ x ∈ S₁, ∀ y ∈ S₂, G.Adj x y → x = q ∧ y = z) (hα : ∀ v ∈ S₂, ¬ α v)
    (hβ : ∀ v ∈ S₁, ¬ β v) (k l i j : Bool) (n : ℕ) :
    n ∈ Lset G (S₁ ∪ S₂) α β False k l i j ↔ ∃ r t : Bool,
      n ∈ sm 0 (Lset G S₁ α (· = q) False k r i t)
        (Lset G S₂ (· = z) β False (if t then r else !r) l t j) := by
  constructor
  · rintro ⟨c, h, rfl⟩
    obtain ⟨h1, h2⟩ := (star_iff hd hq hz hqz hu hα hβ k l i j c).1 h
    refine ⟨c z, c q == c z, cnt S₁ c, ⟨c, h1, rfl⟩, cnt S₂ c, ⟨c, ?_, rfl⟩, ?_⟩
    · convert h2 using 1
      by_cases e : c q = c z
      · simp [e]
      · revert e; cases c q <;> cases c z <;> simp
    · rw [cnt_union hd, zero_add]
  · rintro ⟨r, t, _, ⟨c, h1, rfl⟩, _, ⟨c', h2, rfl⟩, rfl⟩
    let e : V → Bool := fun x => if x ∈ S₁ then c x else c' x
    have g1 : ∀ x ∈ S₁, e x = c x := fun x hx => by simp [e, hx]
    have g2 : ∀ x ∈ S₂, e x = c' x := fun x hx => by
      have : x ∉ S₁ := fun h => (disjoint_left.1 hd) h hx
      simp [e, this]
    have h1' := h1.2.2
    have h2' := h2.2.1
    rw [hit_eq hq, one_false, add_zero, one_decide] at h1'
    rw [hit_eq hz, one_false, add_zero, one_decide] at h2'
    have h3 := dl_inj h1'
    have h4 := dl_inj h2'
    have cz : c' z = r ∧ c q = (if t then r else !r) := by
      revert h3 h4
      cases t <;> cases r <;> cases c q <;> cases c' z <;> simp
    have ht : (e q == e z) = t := by rw [g1 q hq, g2 z hz, cz.1]; exact h3
    refine ⟨e, (star_iff hd hq hz hqz hu hα hβ k l i j e).2 ⟨?_, ?_⟩, ?_⟩
    · rw [ht, g2 z hz, cz.1]
      exact h1.congr g1 (fun _ _ => Iff.rfl) fun _ _ => Iff.rfl
    · rw [ht, g1 q hq, cz.2]
      exact h2.congr g2 (fun _ _ => Iff.rfl) fun _ _ => Iff.rfl
    · rw [cnt_union hd, cnt_congr g1, cnt_congr g2, zero_add]

end Star

/-! #### Adding a vertex, and disjoint pieces -/

/-- No common vertices and no edges between the two sets. -/
def Apart (G : SimpleGraph V) (S₁ S₂ : Finset V) : Prop :=
  ∀ a ∈ S₁, ∀ b ∈ S₂, a ≠ b ∧ ¬ G.Adj a b

theorem Apart.disj {S₁ S₂ : Finset V} (h : Apart G S₁ S₂) : Disjoint S₁ S₂ :=
  disjoint_left.2 fun a ha hb => (h a ha a hb).1 rfl

theorem like_insert {R : Finset V} {y : V} (hy : y ∉ R) (c : V → Bool) (v : V) :
    like G (insert y R) c v = one (G.Adj y v ∧ c v = c y) + like G R c v := by
  unfold like
  rw [hit_insert hy, one_congr (p := G.Adj v y ∧ c y = c v) (q := G.Adj y v ∧ c v = c y)]
  rw [G.adj_comm, eq_comm (a := c y)]

theorem like_self {R : Finset V} {y : V} (hy : y ∉ R) (c : V → Bool) :
    like G (insert y R) c y = hit R (G.Adj y) c (c y) := by
  unfold like
  rw [hit_insert hy, one_neg (fun h => G.irrefl h.1), zero_add]

theorem like_left {S₁ S₂ : Finset V} (h : Apart G S₁ S₂) (c : V → Bool) {v : V} (hv : v ∈ S₁) :
    like G (S₁ ∪ S₂) c v = like G S₁ c v := by
  unfold like
  rw [hit_union h.disj, hit_zero (fun x hx => (h v hv x hx).2), add_zero]

theorem like_right {S₁ S₂ : Finset V} (h : Apart G S₁ S₂) (c : V → Bool) {v : V} (hv : v ∈ S₂) :
    like G (S₁ ∪ S₂) c v = like G S₂ c v := by
  unfold like
  rw [hit_union h.disj, hit_zero (fun x hx h' => (h x hx v hv).2 h'.symm), zero_add]

theorem one_self (v : V) (P : Prop) : one (v = v ∧ P) = one P := one_congr (by simp)

theorem ways_iff {a b : ℕ} {i m k : Bool} :
    (a + b + one (m = k) ≤ 1 ∧ one (m = k) = dl i) ↔
      (m = (if i then k else !k)) ∧ ∃ w ∈ ways i, a = dl w.1 ∧ b = dl w.2 := by
  have e : one (m = k) = dl (m == k) := one_decide m k
  rw [e]
  constructor
  · rintro ⟨h1, h2⟩
    have h3 := dl_inj h2
    subst h3
    revert h1
    cases m <;> cases k <;> simp [ways, dl] <;> omega
  · rintro ⟨rfl, w, hw, rfl, rfl⟩
    revert hw
    cases i <;> cases k <;> simp only [ways] <;> simp [dl] <;> rintro (rfl | rfl | rfl) <;> simp

section Base
variable {R : Finset V} {a : V}

theorem base_iff (ha : a ∉ R) (k l i j : Bool) (c : V → Bool) :
    LP G (insert a R) (· = a) (· = a) False k l i j c ↔
      ∃ t : Bool, i = (c a == k) ∧ j = (c a == l) ∧ dl i + dl j + dl t ≤ 1 ∧
        AP G R (G.Adj a) (c a) t c := by
  have e1 : ∀ v ∈ R, v ≠ a := fun v hv h => ha (h ▸ hv)
  have e2 := fun k => hit_eq (mem_insert_self a R) c k
  unfold LP AP
  rw [e2, e2, one_false, one_decide, one_decide, add_zero, add_zero]
  constructor
  · rintro ⟨h1, h2, h3⟩
    have h2 := dl_inj h2
    have h3 := dl_inj h3
    have h4 := h1 a (mem_insert_self _ _)
    rw [like_self ha, one_self, one_self, one_decide, one_decide, h2, h3] at h4
    have e : hit R (G.Adj a) c (c a) = dl (hit R (G.Adj a) c (c a) == 1) := by
      have : hit R (G.Adj a) c (c a) ≤ 1 := by omega
      interval_cases h : hit R (G.Adj a) c (c a) <;> simp [dl]
    refine ⟨hit R (G.Adj a) c (c a) == 1, h2.symm, h3.symm, by omega, fun v hv => ?_, e⟩
    have := h1 v (mem_insert_of_mem hv)
    rw [like_insert ha] at this; omega
  · rintro ⟨t, h1, h2, h3, h4, h5⟩
    refine ⟨fun v hv => ?_, by rw [h1], by rw [h2]⟩
    rcases mem_insert.1 hv with rfl | hv
    · rw [like_self ha, one_self, one_self, one_decide, one_decide, h5, ← h1, ← h2]
      omega
    · have := h4 v hv
      rw [like_insert ha, one_neg (p := v = a ∧ c v = k) (fun h => e1 v hv h.1),
        one_neg (p := v = a ∧ c v = l) (fun h => e1 v hv h.1)]; omega

theorem base_set (ha : a ∉ R) (k l i j : Bool) (n : ℕ) :
    n ∈ Lset G (insert a R) (· = a) (· = a) False k l i j ↔
      ∃ m t : Bool, i = (m == k) ∧ j = (m == l) ∧ dl i + dl j + dl t ≤ 1 ∧
        n ∈ sm (dl m) (Aset G R (G.Adj a) m t) {0} := by
  constructor
  · rintro ⟨c, h, rfl⟩
    obtain ⟨t, h1, h2, h3, h4⟩ := (base_iff ha k l i j c).1 h
    exact ⟨c a, t, h1, h2, h3, cnt R c, ⟨c, h4, rfl⟩, 0, rfl, by rw [cnt_insert ha, add_zero]⟩
  · rintro ⟨m, t, h1, h2, h3, _, ⟨c, h4, rfl⟩, _, rfl, rfl⟩
    let e : V → Bool := fun x => if x = a then m else c x
    have g0 : e a = m := by simp [e]
    have g1 : ∀ x ∈ R, e x = c x := fun x hx => by
      have : x ≠ a := fun h => ha (h ▸ hx)
      simp [e, this]
    refine ⟨e, (base_iff ha k l i j e).2 ⟨t, by rw [g0, h1], by rw [g0, h2], h3, ?_⟩, ?_⟩
    · rw [g0]; exact h4.congr g1 fun _ _ => Iff.rfl
    · rw [cnt_insert ha, g0, cnt_congr g1, add_zero]

end Base

section Close
variable {R : Finset V} {y a b : V}

theorem close_iff (hy : y ∉ R) (ha : a ∈ R) (hb : b ∈ R) (hab : a ≠ b)
    (hn : ∀ v ∈ R, (G.Adj y v ↔ v = a ∨ v = b)) (k i : Bool) (c : V → Bool) :
    AP G (insert y R) (· = y) k i c ↔ c y = (if i then k else !k) ∧ ∃ w ∈ ways i,
      LP G R (· = a) (· = b) False (c y) (c y) w.1 w.2 c := by
  have e1 : ∀ v ∈ R, v ≠ y := fun v hv h => hy (h ▸ hv)
  have e2 : hit R (G.Adj y) c (c y) = one (c a = c y) + one (c b = c y) := by
    rw [hit_congr (α := fun v => v = a ∨ v = b) (c := c) (fun v hv => (hn v hv).symm)
      (fun _ _ => rfl), ← hit_eq ha, ← hit_eq hb]
    unfold hit
    rw [← card_union_of_disjoint]
    · congr 1; ext x; simp only [mem_filter, mem_union]; tauto
    · rw [disjoint_left]
      intro x hx hx'
      exact hab ((mem_filter.1 hx).2.1.symm.trans (mem_filter.1 hx').2.1)
  have e3 : ∀ v ∈ R, like G (insert y R) c v =
      like G R c v + one (v = a ∧ c v = c y) + one (v = b ∧ c v = c y) := by
    intro v hv
    rw [like_insert hy, one_congr (and_congr_left' (hn v hv))]
    by_cases h1 : v = a
    · have h2 : v ≠ b := fun h => hab (h1.symm.trans h)
      rw [one_neg (p := v = b ∧ _) (fun h => h2 h.1),
        one_congr (q := v = a ∧ c v = c y) (by tauto)]
      omega
    · rw [one_neg (p := v = a ∧ _) (fun h => h1 h.1),
        one_congr (q := v = b ∧ c v = c y) (by tauto)]
      omega
  have e4 := ways_iff (a := one (c a = c y)) (b := one (c b = c y)) (i := i) (m := c y) (k := k)
  unfold AP LP
  rw [hit_eq (mem_insert_self y R), one_false]
  simp only [add_zero]
  rw [hit_eq ha, hit_eq hb]
  constructor
  · rintro ⟨h1, h2⟩
    have h3 := h1 y (mem_insert_self _ _)
    rw [like_self hy, e2, one_self] at h3
    obtain ⟨h4, w, hw, h5⟩ := e4.1 ⟨h3, h2⟩
    refine ⟨h4, w, hw, fun v hv => ?_, h5⟩
    have := h1 v (mem_insert_of_mem hv)
    rw [e3 v hv] at this; omega
  · rintro ⟨h1, w, hw, h2, h3⟩
    obtain ⟨h4, h5⟩ := e4.2 ⟨h1, w, hw, h3⟩
    refine ⟨fun v hv => ?_, h5⟩
    rcases mem_insert.1 hv with rfl | hv
    · rw [like_self hy, e2, one_self]; exact h4
    · rw [e3 v hv, one_neg (p := v = y ∧ _) (fun h => e1 v hv h.1)]; exact h2 v hv

theorem close_set (hy : y ∉ R) (ha : a ∈ R) (hb : b ∈ R) (hab : a ≠ b)
    (hn : ∀ v ∈ R, (G.Adj y v ↔ v = a ∨ v = b)) (k i : Bool) (n : ℕ) :
    n ∈ Aset G (insert y R) (· = y) k i ↔ ∃ w ∈ ways i,
      n ∈ sm (dl (if i then k else !k)) (Lset G R (· = a) (· = b) False (if i then k else !k)
        (if i then k else !k) w.1 w.2) {0} := by
  constructor
  · rintro ⟨c, h, rfl⟩
    obtain ⟨h1, w, hw, h2⟩ := (close_iff hy ha hb hab hn k i c).1 h
    rw [← h1]
    exact ⟨w, hw, cnt R c, ⟨c, h2, rfl⟩, 0, rfl, by rw [cnt_insert hy, add_zero]⟩
  · rintro ⟨w, hw, _, ⟨c, h1, rfl⟩, _, rfl, rfl⟩
    generalize hm : (if i then k else !k) = m at *
    let e : V → Bool := fun x => if x = y then m else c x
    have g0 : e y = m := by simp [e]
    have g1 : ∀ x ∈ R, e x = c x := fun x hx => by
      have : x ≠ y := fun h => hy (h ▸ hx)
      simp [e, this]
    refine ⟨e, (close_iff hy ha hb hab hn k i e).2 ⟨by rw [g0, hm], w, hw, ?_⟩, ?_⟩
    · rw [g0]; exact h1.congr g1 (fun _ _ => Iff.rfl) fun _ _ => Iff.rfl
    · rw [cnt_insert hy, g0, cnt_congr g1, add_zero]

end Close

section Arms
variable {S₁ S₂ : Finset V} {y : V}

theorem arms_iff (hy₁ : y ∉ S₁) (hy₂ : y ∉ S₂) (hs : Apart G S₁ S₂) (k i : Bool)
    (c : V → Bool) :
    AP G (insert y (S₁ ∪ S₂)) (· = y) k i c ↔ c y = (if i then k else !k) ∧ ∃ w ∈ ways i,
      AP G S₁ (G.Adj y) (c y) w.1 c ∧ AP G S₂ (G.Adj y) (c y) w.2 c := by
  have hy : y ∉ S₁ ∪ S₂ := by simp [hy₁, hy₂]
  have e1 : ∀ v ∈ S₁ ∪ S₂, v ≠ y := fun v hv h => hy (h ▸ hv)
  have e4 := ways_iff (a := hit S₁ (G.Adj y) c (c y)) (b := hit S₂ (G.Adj y) c (c y)) (i := i)
    (m := c y) (k := k)
  unfold AP
  rw [hit_eq (mem_insert_self y _)]
  constructor
  · rintro ⟨h1, h2⟩
    have h3 := h1 y (mem_insert_self _ _)
    rw [like_self hy, hit_union hs.disj, one_self] at h3
    obtain ⟨h4, w, hw, h5, h6⟩ := e4.1 ⟨h3, h2⟩
    refine ⟨h4, w, hw, ⟨fun v hv => ?_, h5⟩, ⟨fun v hv => ?_, h6⟩⟩
    · have := h1 v (mem_insert_of_mem (mem_union_left _ hv))
      rw [like_insert hy, like_left hs c hv] at this; omega
    · have := h1 v (mem_insert_of_mem (mem_union_right _ hv))
      rw [like_insert hy, like_right hs c hv] at this; omega
  · rintro ⟨h1, w, hw, ⟨h2, h3⟩, ⟨h4, h5⟩⟩
    obtain ⟨h6, h7⟩ := e4.2 ⟨h1, w, hw, h3, h5⟩
    refine ⟨fun v hv => ?_, h7⟩
    rcases mem_insert.1 hv with rfl | hv
    · rw [like_self hy, hit_union hs.disj, one_self]; exact h6
    · rw [like_insert hy, one_neg (p := v = y ∧ _) (fun h => e1 v hv h.1)]
      rcases mem_union.1 hv with hv | hv
      · rw [like_left hs c hv]; have := h2 v hv; omega
      · rw [like_right hs c hv]; have := h4 v hv; omega

theorem arms_set (hy₁ : y ∉ S₁) (hy₂ : y ∉ S₂) (hs : Apart G S₁ S₂) (k i : Bool) (n : ℕ) :
    n ∈ Aset G (insert y (S₁ ∪ S₂)) (· = y) k i ↔ ∃ w ∈ ways i,
      n ∈ sm (dl (if i then k else !k)) (Aset G S₁ (G.Adj y) (if i then k else !k) w.1)
        (Aset G S₂ (G.Adj y) (if i then k else !k) w.2) := by
  have hy : y ∉ S₁ ∪ S₂ := by simp [hy₁, hy₂]
  constructor
  · rintro ⟨c, h, rfl⟩
    obtain ⟨h1, w, hw, h2, h3⟩ := (arms_iff hy₁ hy₂ hs k i c).1 h
    rw [← h1]
    exact ⟨w, hw, cnt S₁ c, ⟨c, h2, rfl⟩, cnt S₂ c, ⟨c, h3, rfl⟩,
      by rw [cnt_insert hy, cnt_union hs.disj, add_assoc]⟩
  · rintro ⟨w, hw, _, ⟨c, h1, rfl⟩, _, ⟨c', h2, rfl⟩, rfl⟩
    generalize hm : (if i then k else !k) = m at *
    let e : V → Bool := fun x => if x = y then m else if x ∈ S₁ then c x else c' x
    have g0 : e y = m := by simp [e]
    have g1 : ∀ x ∈ S₁, e x = c x := fun x hx => by
      have : x ≠ y := fun h => hy₁ (h ▸ hx)
      simp [e, this, hx]
    have g2 : ∀ x ∈ S₂, e x = c' x := fun x hx => by
      have h1 : x ≠ y := fun h => hy₂ (h ▸ hx)
      have h2 : x ∉ S₁ := fun h => (hs x h x hx).1 rfl
      simp [e, h1, h2]
    refine ⟨e, (arms_iff hy₁ hy₂ hs k i e).2 ⟨by rw [g0, hm], w, hw, ?_⟩, ?_⟩
    · rw [g0]; exact ⟨h1.congr g1 fun _ _ => Iff.rfl, h2.congr g2 fun _ _ => Iff.rfl⟩
    · rw [cnt_insert hy, g0, cnt_union hs.disj, cnt_congr g1, cnt_congr g2, add_assoc]

end Arms

section Para
variable {S₁ S₂ : Finset V} {p q : V}

theorem para_iff (hpq : p ≠ q) (hp₁ : p ∉ S₁) (hp₂ : p ∉ S₂) (hq₁ : q ∉ S₁) (hq₂ : q ∉ S₂)
    (hs : Apart G S₁ S₂) (k l i j : Bool) (c : V → Bool) :
    LP G (insert p (insert q (S₁ ∪ S₂))) (· = p) (· = q) False k l i j c ↔
      c p = (if i then k else !k) ∧ c q = (if j then l else !l) ∧ ∃ w ∈ ways i, ∃ u ∈ ways j,
      LP G S₁ (G.Adj p) (G.Adj q) False (c p) (c q) w.1 u.1 c ∧
        LP G S₂ (G.Adj p) (G.Adj q) (G.Adj p q) (c p) (c q) w.2 u.2 c := by
  have hq : q ∉ S₁ ∪ S₂ := by simp [hq₁, hq₂]
  have hp : p ∉ insert q (S₁ ∪ S₂) := by simp [hp₁, hp₂, hpq]
  have nep : ∀ v ∈ S₁ ∪ S₂, v ≠ p := fun v hv h => hp (h ▸ mem_insert_of_mem hv)
  have neq : ∀ v ∈ S₁ ∪ S₂, v ≠ q := fun v hv h => hq (h ▸ hv)
  have lp : like G (insert p (insert q (S₁ ∪ S₂))) c p = hit S₁ (G.Adj p) c (c p) +
      (hit S₂ (G.Adj p) c (c p) + one (G.Adj p q ∧ c p = c q)) := by
    rw [like_self hp, hit_insert hq, hit_union hs.disj, eq_comm (a := c q)]; omega
  have lq : like G (insert p (insert q (S₁ ∪ S₂))) c q = hit S₁ (G.Adj q) c (c q) +
      (hit S₂ (G.Adj q) c (c q) + one (G.Adj p q ∧ c p = c q)) := by
    rw [like_insert hp, like_self hq, hit_union hs.disj, eq_comm (a := c q)]; omega
  have lv : ∀ v, like G (insert p (insert q (S₁ ∪ S₂))) c v = like G (S₁ ∪ S₂) c v +
      one (G.Adj p v ∧ c v = c p) + one (G.Adj q v ∧ c v = c q) := by
    intro v
    rw [like_insert hp, like_insert hq]; omega
  have e4 := ways_iff (a := hit S₁ (G.Adj p) c (c p))
    (b := hit S₂ (G.Adj p) c (c p) + one (G.Adj p q ∧ c p = c q)) (i := i) (m := c p) (k := k)
  have e5 := ways_iff (a := hit S₁ (G.Adj q) c (c q))
    (b := hit S₂ (G.Adj q) c (c q) + one (G.Adj p q ∧ c p = c q)) (i := j) (m := c q) (k := l)
  unfold LP
  rw [hit_eq (mem_insert_self p _), hit_eq (mem_insert_of_mem (mem_insert_self q _))]
  simp only [one_false, add_zero]
  constructor
  · rintro ⟨h1, h2, h3⟩
    have h4 := h1 p (mem_insert_self _ _)
    rw [lp, one_self, one_neg (p := p = q ∧ _) (fun h => hpq h.1),
      add_zero] at h4
    have h5 := h1 q (mem_insert_of_mem (mem_insert_self _ _))
    rw [lq, one_neg (p := q = p ∧ _) (fun h => hpq h.1.symm), one_self,
      add_zero] at h5
    obtain ⟨c1, w, hw, f1, f2⟩ := e4.1 ⟨h4, h2⟩
    obtain ⟨c2, u, hu, f3, f4⟩ := e5.1 ⟨h5, h3⟩
    refine ⟨c1, c2, w, hw, u, hu, ⟨fun v hv => ?_, f1, f3⟩, ⟨fun v hv => ?_, f2, f4⟩⟩
    · have := h1 v (mem_insert_of_mem (mem_insert_of_mem (mem_union_left _ hv)))
      rw [lv, like_left hs c hv] at this; omega
    · have := h1 v (mem_insert_of_mem (mem_insert_of_mem (mem_union_right _ hv)))
      rw [lv, like_right hs c hv] at this; omega
  · rintro ⟨c1, c2, w, hw, u, hu, ⟨g1, f1, f3⟩, ⟨g2, f2, f4⟩⟩
    obtain ⟨h4, h2⟩ := e4.2 ⟨c1, w, hw, f1, f2⟩
    obtain ⟨h5, h3⟩ := e5.2 ⟨c2, u, hu, f3, f4⟩
    refine ⟨fun v hv => ?_, h2, h3⟩
    rcases mem_insert.1 hv with rfl | hv
    · rw [lp, one_self, one_neg (p := v = q ∧ _) (fun h => hpq h.1),
        add_zero]
      exact h4
    rcases mem_insert.1 hv with rfl | hv
    · rw [lq, one_neg (p := v = p ∧ _) (fun h => hpq h.1.symm), one_self,
        add_zero]
      exact h5
    · rw [lv, one_neg (p := v = p ∧ _) (fun h => nep v hv h.1),
        one_neg (p := v = q ∧ _) (fun h => neq v hv h.1), add_zero, add_zero]
      rcases mem_union.1 hv with hv | hv
      · rw [like_left hs c hv]; exact g1 v hv
      · rw [like_right hs c hv]; exact g2 v hv

theorem para_set (hpq : p ≠ q) (hp₁ : p ∉ S₁) (hp₂ : p ∉ S₂) (hq₁ : q ∉ S₁) (hq₂ : q ∉ S₂)
    (hs : Apart G S₁ S₂) (k l i j : Bool) (n : ℕ) :
    n ∈ Lset G (insert p (insert q (S₁ ∪ S₂))) (· = p) (· = q) False k l i j ↔
      ∃ w ∈ ways i, ∃ u ∈ ways j,
      n ∈ sm (dl (if i then k else !k) + dl (if j then l else !l))
        (Lset G S₁ (G.Adj p) (G.Adj q) False (if i then k else !k) (if j then l else !l) w.1 u.1)
        (Lset G S₂ (G.Adj p) (G.Adj q) (G.Adj p q) (if i then k else !k) (if j then l else !l)
          w.2 u.2) := by
  have hq : q ∉ S₁ ∪ S₂ := by simp [hq₁, hq₂]
  have hp : p ∉ insert q (S₁ ∪ S₂) := by simp [hp₁, hp₂, hpq]
  constructor
  · rintro ⟨c, h, rfl⟩
    obtain ⟨h1, h2, w, hw, u, hu, h3, h4⟩ := (para_iff hpq hp₁ hp₂ hq₁ hq₂ hs k l i j c).1 h
    rw [← h1, ← h2]
    exact ⟨w, hw, u, hu, cnt S₁ c, ⟨c, h3, rfl⟩, cnt S₂ c, ⟨c, h4, rfl⟩,
      by rw [cnt_insert hp, cnt_insert hq, cnt_union hs.disj]; omega⟩
  · rintro ⟨w, hw, u, hu, _, ⟨c, h1, rfl⟩, _, ⟨c', h2, rfl⟩, rfl⟩
    generalize hm : (if i then k else !k) = m at *
    generalize hm' : (if j then l else !l) = m' at *
    let e : V → Bool := fun x => if x = p then m else if x = q then m' else
      if x ∈ S₁ then c x else c' x
    have g0 : e p = m := by simp [e]
    have g0' : e q = m' := by simp [e, hpq.symm]
    have g1 : ∀ x ∈ S₁, e x = c x := fun x hx => by
      have h1 : x ≠ p := fun h => hp₁ (h ▸ hx)
      have h2 : x ≠ q := fun h => hq₁ (h ▸ hx)
      simp [e, h1, h2, hx]
    have g2 : ∀ x ∈ S₂, e x = c' x := fun x hx => by
      have h1 : x ≠ p := fun h => hp₂ (h ▸ hx)
      have h2 : x ≠ q := fun h => hq₂ (h ▸ hx)
      have h3 : x ∉ S₁ := fun h => (hs x h x hx).1 rfl
      simp [e, h1, h2, h3]
    refine ⟨e, (para_iff hpq hp₁ hp₂ hq₁ hq₂ hs k l i j e).2
      ⟨by rw [g0, hm], by rw [g0', hm'], w, hw, u, hu, ?_⟩, ?_⟩
    · rw [g0, g0']
      exact ⟨h1.congr g1 (fun _ _ => Iff.rfl) fun _ _ => Iff.rfl,
        h2.congr g2 (fun _ _ => Iff.rfl) fun _ _ => Iff.rfl⟩
    · rw [cnt_insert hp, cnt_insert hq, g0, g0', cnt_union hs.disj, cnt_congr g1, cnt_congr g2]
      omega

end Para

/-! #### Tables of links and arms -/

/-- The sixteen count sets of a link. -/
def Lf (G : SimpleGraph V) (S : Finset V) (α β : V → Prop) (d : Prop) (x : ℕ) : Set ℕ :=
  Lset G S α β d (x.testBit 3) (x.testBit 2) (x.testBit 1) (x.testBit 0)

/-- The four count sets of an arm. -/
def Af (G : SimpleGraph V) (S : Finset V) (α : V → Prop) (x : ℕ) : Set ℕ :=
  if 4 ≤ x then ∅ else Aset G S α (x.testBit 0) (x.testBit 1)

theorem Lf_ix {S : Finset V} {α β : V → Prop} {d : Prop} (k l i j : Bool) :
    Lf G S α β d (ix k l i j) = Lset G S α β d k l i j := by
  cases k <;> cases l <;> cases i <;> cases j <;> rfl

theorem Af_ia {S : Finset V} {α : V → Prop} (m c : Bool) :
    Af G S α (ia c m) = Aset G S α m c := by
  cases m <;> cases c <;> rfl

theorem sat_unit : Sat unitT (fun _ => {0}) where
  ne _ _ _ := Set.singleton_nonempty _
  emp x hx h := by
    have : ∀ x < 16, unitT.1.testBit x = true := by decide +kernel
    rw [this x hx] at h; cases h
  oc _ _ := Set.ordConnected_singleton
  near x hx y hy _ _ _ := by
    have : ∀ x < 16, ∀ y < 16, 2 ≤ bd unitT.2 x y := by decide +kernel
    exact ⟨0, rfl, 0, rfl, by have := this x hx y hy; omega⟩

theorem sat_edge {α β : V → Prop} : Sat edgeT (Lf G ∅ α β True) := by
  have h : ∀ x < 16, Lf G ∅ α β True x = if edgeT.1.testBit x then {0} else ∅ := by
    have h1 : ∀ k l i j : Bool, Lset G ∅ α β True k l i j =
        if edgeT.1.testBit (ix k l i j) then {0} else ∅ := by
      intro k l i j
      have e : edgeT.1.testBit (ix k l i j) = (i == (k == l) && j == (k == l)) := by
        revert k l i j; decide +kernel
      ext n
      have : n ∈ Lset G ∅ α β True k l i j ↔ (one (k = l) = dl i ∧ one (k = l) = dl j) ∧ n = 0 := by
        simp only [Lset, LP, hit, cnt, filter_empty, card_empty, notMem_empty, false_implies,
          implies_true, true_and, zero_add, Set.mem_ofPred_eq, exists_and_left, exists_const]
        tauto
      rw [this, one_decide, e]
      cases k <;> cases l <;> cases i <;> cases j <;> simp [dl]
    intro x hx
    have h2 : x = ix (x.testBit 3) (x.testBit 2) (x.testBit 1) (x.testBit 0) := by
      revert x; decide +kernel
    conv_lhs => rw [h2]
    rw [Lf_ix, h1, ← h2]
  have h3 : ∀ x < 16, ∀ y < 16, edgeT.1.testBit x = true → edgeT.1.testBit y = true →
      2 ≤ bd edgeT.2 x y := by decide +kernel
  refine ⟨fun x hx e => ?_, fun x hx e => ?_, fun x hx => ?_, fun x hx y hy e f _ => ?_⟩
  · rw [h x hx, e]; exact Set.singleton_nonempty _
  · rw [h x hx, e]; simp
  · rw [h x hx]; split_ifs
    · exact Set.ordConnected_singleton
    · exact Set.ordConnected_empty
  · rw [h x hx, h y hy, e, f]
    exact ⟨0, rfl, 0, rfl, by have := h3 x hx y hy e f; omega⟩

theorem sat_base {R : Finset V} {a : V} (ha : a ∉ R) {A : ℕ × ℕ} (hA : A = attT ∨ A = looseT)
    (h : Sat A (Af G R (G.Adj a))) : Sat baseT (Lf G (insert a R) (· = a) (· = a) False) := by
  refine check_sound Lbase small_base h sat_unit (fun x _ => ?_) (chk_base hA)
  ext n
  rw [Lf]
  rw [base_set ha]
  simp only [un, Lbase]
  generalize x.testBit 3 = k
  generalize x.testBit 2 = l
  generalize x.testBit 1 = i
  generalize x.testBit 0 = j
  constructor
  · rintro ⟨m, t, h1, h2, h3, h4⟩
    refine ⟨(dl m, ia t m, 3), List.mem_map.2 ⟨(m, t), List.mem_filter.2 ⟨?_, ?_⟩, rfl⟩, ?_⟩
    · cases m <;> cases t <;> simp
    · simp only [← h1, ← h2, beq_self_eq_true, Bool.true_and]; exact Nat.ble_eq_true_of_le h3
    · simp only [Af_ia]; exact h4
  · rintro ⟨p, h1, h2⟩
    obtain ⟨⟨m, t⟩, h3, rfl⟩ := List.mem_map.1 h1
    have h4 := (List.mem_filter.1 h3).2
    simp only [Bool.and_eq_true, beq_iff_eq, Nat.ble_eq] at h4
    simp only [Af_ia] at h2
    exact ⟨m, t, h4.1.1, h4.1.2, h4.2, h2⟩

theorem sat_star {S₁ S₂ : Finset V} {q z : V} {α β : V → Prop}
    (hd : Disjoint S₁ S₂) (hq : q ∈ S₁) (hz : z ∈ S₂) (hqz : G.Adj q z)
    (hu : ∀ x ∈ S₁, ∀ y ∈ S₂, G.Adj x y → x = q ∧ y = z) (hα : ∀ v ∈ S₂, ¬ α v)
    (hβ : ∀ v ∈ S₁, ¬ β v) {A B : ℕ × ℕ} (hA : A ∈ linkA) (hB : B ∈ linkA)
    (h₁ : Sat A (Lf G S₁ α (· = q) False)) (h₂ : Sat B (Lf G S₂ (· = z) β False)) :
    ∃ C ∈ linkT, Sat C (Lf G (S₁ ∪ S₂) α β False) := by
  obtain ⟨C, hC, h⟩ := chk_star hA hB
  refine ⟨C, hC, check_sound Lstar small_star h₁ h₂ (fun x _ => ?_) h⟩
  ext n
  rw [Lf]
  rw [star_set hd hq hz hqz hu hα hβ]
  simp only [un, Lstar]
  generalize x.testBit 3 = k
  generalize x.testBit 2 = l
  generalize x.testBit 1 = i
  generalize x.testBit 0 = j
  constructor
  · rintro ⟨r, t, h1⟩
    refine ⟨_, List.mem_map.2 ⟨(r, t), ?_, rfl⟩, ?_⟩
    · cases r <;> cases t <;> simp
    · simp only [Lf_ix]
      exact h1
  · rintro ⟨p, h1, h2⟩
    obtain ⟨⟨r, t⟩, h3, rfl⟩ := List.mem_map.1 h1
    refine ⟨r, t, ?_⟩
    simp only [Lf_ix] at h2
    exact h2

theorem sat_para {S₁ S₂ : Finset V} {p q : V}
    (hpq : p ≠ q) (hp₁ : p ∉ S₁) (hp₂ : p ∉ S₂) (hq₁ : q ∉ S₁) (hq₂ : q ∉ S₂)
    (hs : Apart G S₁ S₂) {A B : ℕ × ℕ} (hA : A ∈ linkA) (hB : B ∈ edgeT :: linkA)
    (h₁ : Sat A (Lf G S₁ (G.Adj p) (G.Adj q) False))
    (h₂ : Sat B (Lf G S₂ (G.Adj p) (G.Adj q) (G.Adj p q))) :
    ∃ C ∈ linkT, Sat C (Lf G (insert p (insert q (S₁ ∪ S₂))) (· = p) (· = q) False) := by
  obtain ⟨C, hC, h⟩ := chk_para hA hB
  refine ⟨C, hC, check_sound Lpara small_para h₁ h₂ (fun x _ => ?_) h⟩
  ext n
  rw [Lf]
  rw [para_set hpq hp₁ hp₂ hq₁ hq₂ hs]
  simp only [un, Lpara]
  generalize x.testBit 3 = k
  generalize x.testBit 2 = l
  generalize x.testBit 1 = i
  generalize x.testBit 0 = j
  constructor
  · rintro ⟨w, hw, u, hu, h1⟩
    refine ⟨_, List.mem_flatMap.2 ⟨w, hw, List.mem_map.2 ⟨u, hu, rfl⟩⟩, ?_⟩
    simp only [Lf_ix]
    exact h1
  · rintro ⟨p, h1, h2⟩
    obtain ⟨w, hw, h3⟩ := List.mem_flatMap.1 h1
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 h3
    refine ⟨w, hw, u, hu, ?_⟩
    simp only [Lf_ix] at h2
    exact h2

theorem sat_close {R : Finset V} {y a b : V} (hy : y ∉ R) (ha : a ∈ R) (hb : b ∈ R) (hab : a ≠ b)
    (hn : ∀ v ∈ R, (G.Adj y v ↔ v = a ∨ v = b)) {A : ℕ × ℕ} (hA : A ∈ linkT)
    (h : Sat A (Lf G R (· = a) (· = b) False)) : Sat attT (Af G (insert y R) (· = y)) := by
  refine check_sound Lclose small_close h sat_unit (fun x _ => ?_)
    (List.all_eq_true.1 chk_close A hA)
  ext n
  unfold Lclose
  rw [Af]
  by_cases hx : 4 ≤ x
  · simp [un, hx]
  rw [ite_eq_right hx, ite_eq_right hx]
  rw [close_set hy ha hb hab hn]
  simp only [un]
  generalize x.testBit 1 = i
  generalize x.testBit 0 = k
  cases i <;> simp [ways, Lf_ix]

theorem sat_arms {S₁ S₂ : Finset V} {y : V} (hy₁ : y ∉ S₁) (hy₂ : y ∉ S₂) (hs : Apart G S₁ S₂)
    {A B : ℕ × ℕ} (hA : A = attT ∨ A = looseT) (hB : B = attT ∨ B = looseT)
    (h₁ : Sat A (Af G S₁ (G.Adj y))) (h₂ : Sat B (Af G S₂ (G.Adj y))) :
    Sat attT (Af G (insert y (S₁ ∪ S₂)) (· = y)) := by
  refine check_sound Larms small_arms h₁ h₂ (fun x _ => ?_) (chk_arms hA hB)
  ext n
  unfold Larms
  rw [Af]
  by_cases hx : 4 ≤ x
  · simp [un, hx]
  rw [ite_eq_right hx, ite_eq_right hx]
  rw [arms_set hy₁ hy₂ hs]
  simp only [un]
  generalize x.testBit 1 = i
  generalize x.testBit 0 = k
  cases i <;> simp [ways, Af_ia]

/-- Counts of all colourings of `S` in which every vertex has at most one like neighbour. -/
def T (G : SimpleGraph V) (S : Finset V) : Set ℕ :=
  {n | ∃ c, (∀ v ∈ S, like G S c v ≤ 1) ∧ cnt S c = n}

/-- `S` is good: its counts form a non-empty interval. -/
def Good (G : SimpleGraph V) (S : Finset V) : Prop := (T G S).Nonempty ∧ (T G S).OrdConnected

theorem T_eq {S : Finset V} {y : V} (hy : y ∈ S) :
    T G S = Aset G S (· = y) false false ∪ Aset G S (· = y) true false := by
  ext n
  constructor
  · rintro ⟨c, h, e⟩
    have : AP G S (· = y) (!c y) false c := by
      have e1 : ∀ v, one (v = y ∧ c v = !c y) = 0 := fun v => one_neg (by
        rintro ⟨rfl, h⟩; revert h; cases c v <;> simp)
      refine ⟨fun v hv => ?_, ?_⟩
      · have := h v hv
        rw [e1]; exact this
      · rw [hit_eq hy, one_neg (by cases c y <;> simp)]; rfl
    cases h1 : c y
    · right; rw [h1] at this; exact ⟨c, this, e⟩
    · left; rw [h1] at this; exact ⟨c, this, e⟩
  · rintro (⟨c, h, e⟩ | ⟨c, h, e⟩) <;>
      exact ⟨c, fun v hv => le_trans (by omega) (h.1 v hv), e⟩

theorem good_of_root {S : Finset V} {y : V} (hy : y ∈ S) (h : Sat attT (Af G S (· = y))) :
    Good G S := by
  have e : ∀ k, Aset G S (· = y) k false = Af G S (· = y) (ia false k) := fun k => (Af_ia k _).symm
  have t0 : attT.1.testBit (ia false false) = true := by decide +kernel
  have t1 : attT.1.testBit (ia false true) = true := by decide +kernel
  have b0 : bd attT.2 (ia false false) (ia false true) = 3 := by decide +kernel
  have b1 : bd attT.2 (ia false true) (ia false false) = 2 := by decide +kernel
  unfold Good
  rw [T_eq hy, e, e]
  obtain ⟨a, ha, b, hb, h1⟩ := h.near _ (by decide) _ (by decide) t0 t1 (by rw [b0]; decide)
  obtain ⟨a', ha', b', hb', h2⟩ := h.near _ (by decide) _ (by decide) t1 t0 (by rw [b1]; decide)
  rw [b0] at h1
  rw [b1] at h2
  exact ⟨⟨a, Or.inl ha⟩, oc_union (h.oc _ (by decide)) (h.oc _ (by decide)) ⟨a, ha, b, hb, by omega⟩
    ⟨b', hb', a', ha', by omega⟩⟩

theorem sat_loose {S : Finset V} {α : V → Prop} (hα : ∀ v ∈ S, ¬ α v) (h : Good G S) :
    Sat looseT (Af G S α) := by
  have e1 : ∀ k, Aset G S α k false = T G S := by
    intro k
    ext n
    have o : ∀ c : V → Bool, ∀ v ∈ S, one (α v ∧ c v = k) = 0 := fun c v hv =>
      one_neg fun h => hα v hv h.1
    constructor
    · rintro ⟨c, h, e⟩
      exact ⟨c, fun v hv => le_trans (by omega) (h.1 v hv), e⟩
    · rintro ⟨c, h, e⟩
      refine ⟨c, ⟨fun v hv => ?_, hit_zero hα⟩, e⟩
      rw [o c v hv]; exact h v hv
  have e2 : ∀ k, Aset G S α k true = ∅ := by
    intro k
    ext n
    refine ⟨?_, fun h => h.elim⟩
    rintro ⟨c, h, e⟩
    have := h.2
    rw [hit_zero hα] at this
    cases this
  have e3 : ∀ x < 16, Af G S α x = if looseT.1.testBit x then T G S else ∅ := by
    intro x hx
    unfold Af
    interval_cases x <;> simp [e1, e2, looseT, Nat.testBit]
  have h3 : ∀ x < 16, ∀ y < 16, looseT.1.testBit x = true → looseT.1.testBit y = true →
      2 ≤ bd looseT.2 x y := by decide +kernel
  obtain ⟨n, hn⟩ := h.1
  refine ⟨fun x hx e => ?_, fun x hx e => ?_, fun x hx => ?_, fun x hx y hy e f _ => ?_⟩
  · rw [e3 x hx, e]; exact h.1
  · rw [e3 x hx, e]; simp
  · rw [e3 x hx]; split_ifs
    · exact h.2
    · exact Set.ordConnected_empty
  · rw [e3 x hx, e3 y hy, e, f]
    exact ⟨n, hn, n, hn, by have := h3 x hx y hy e f; omega⟩

theorem good_empty : Good G ∅ := by
  have : T G ∅ = {0} := by
    ext n
    constructor
    · rintro ⟨c, _, rfl⟩; simp [cnt]
    · rintro rfl
      exact ⟨fun _ => true, by intro v hv; simp at hv, by simp [cnt]⟩
  unfold Good
  rw [this]
  exact ⟨Set.singleton_nonempty _, Set.ordConnected_singleton⟩

/-! ### Connected sets of vertices -/

/-- The edges of `G` inside `S`. -/
def inside (G : SimpleGraph V) (S : Finset V) : SimpleGraph V where
  Adj a b := G.Adj a b ∧ a ∈ S ∧ b ∈ S
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun _ h => G.irrefl h.1⟩

/-- `a` and `b` are joined by a walk inside `S`. -/
def Rch (G : SimpleGraph V) (S : Finset V) (a b : V) : Prop := (inside G S).Reachable a b

/-- `S` is non-empty and connected. -/
def Conn (G : SimpleGraph V) (S : Finset V) : Prop := S.Nonempty ∧ ∀ x ∈ S, ∀ y ∈ S, Rch G S x y

/-- Some edge joins `A` and `B`. -/
def Tch (G : SimpleGraph V) (A B : Finset V) : Prop := ∃ a ∈ A, ∃ b ∈ B, G.Adj a b

theorem Tch.symm {A B : Finset V} (h : Tch G A B) : Tch G B A := by
  obtain ⟨a, ha, b, hb, e⟩ := h; exact ⟨b, hb, a, ha, e.symm⟩

theorem Tch.mono {A B A' B' : Finset V} (h : Tch G A B) (hA : A ⊆ A') (hB : B ⊆ B') :
    Tch G A' B' := by
  obtain ⟨a, ha, b, hb, e⟩ := h; exact ⟨a, hA ha, b, hB hb, e⟩

theorem Rch.rfl' {S : Finset V} {a : V} : Rch G S a a := SimpleGraph.Reachable.refl _

theorem Rch.symm {S : Finset V} {a b : V} (h : Rch G S a b) : Rch G S b a :=
  SimpleGraph.Reachable.symm h

theorem Rch.trans {S : Finset V} {a b c : V} (h : Rch G S a b) (h' : Rch G S b c) : Rch G S a c :=
  SimpleGraph.Reachable.trans h h'

theorem Rch.mono {S S' : Finset V} {a b : V} (h : Rch G S a b) (hs : S ⊆ S') : Rch G S' a b :=
  SimpleGraph.Reachable.mono (G := inside G S) (G' := inside G S')
    (fun _ _ e => ⟨e.1, hs e.2.1, hs e.2.2⟩) h

theorem Rch.step {S : Finset V} {a b : V} (ha : a ∈ S) (hb : b ∈ S) (h : G.Adj a b) :
    Rch G S a b := SimpleGraph.Adj.reachable (G := inside G S) ⟨h, ha, hb⟩

/-- A walk that starts in `S'` stays in `S'` or leaves it at some first edge. -/
theorem Rch.exit {S S' : Finset V} {x b : V} (h : Rch G S x b) (hx : x ∈ S') :
    (b ∈ S' ∧ Rch G S' x b) ∨ ∃ u ∈ S', ∃ w ∈ S, w ∉ S' ∧ G.Adj u w ∧ Rch G S' x u := by
  obtain ⟨p⟩ := h
  induction p with
  | nil => exact Or.inl ⟨hx, .rfl'⟩
  | @cons u v w e p ih =>
    by_cases hv : v ∈ S'
    · have s : Rch G S' u v := .step hx hv e.1
      rcases ih hv with ⟨h1, h2⟩ | ⟨u', h1, w', h2, h3, h4, h5⟩
      · exact Or.inl ⟨h1, s.trans h2⟩
      · exact Or.inr ⟨u', h1, w', h2, h3, h4, s.trans h5⟩
    · exact Or.inr ⟨u, hx, v, e.2.2, hv, e.1, .rfl'⟩

theorem conn_root {S : Finset V} {r : V} (hr : r ∈ S) (h : ∀ x ∈ S, Rch G S x r) : Conn G S :=
  ⟨⟨r, hr⟩, fun x hx y hy => (h x hx).trans (h y hy).symm⟩

theorem conn_single (a : V) : Conn G {a} :=
  conn_root (mem_singleton_self a) (by intro x hx; rw [mem_singleton.1 hx]; exact .rfl')

theorem conn_union {A B : Finset V} (hA : Conn G A) (hB : Conn G B) (h : Tch G A B) :
    Conn G (A ∪ B) := by
  obtain ⟨a, ha, b, hb, e⟩ := h
  refine conn_root (mem_union_left _ ha) fun x hx => ?_
  rcases mem_union.1 hx with hx | hx
  · exact (hA.2 x hx a ha).mono subset_union_left
  · exact ((hB.2 x hx b hb).mono subset_union_right).trans
      (.step (mem_union_right _ hb) (mem_union_left _ ha) e.symm)

/-- The component of `x` in `R`. -/
noncomputable def comp (G : SimpleGraph V) (R : Finset V) (x : V) : Finset V :=
  R.filter (Rch G R x)

theorem mem_comp {R : Finset V} {x v : V} : v ∈ comp G R x ↔ v ∈ R ∧ Rch G R x v := by
  unfold comp; rw [mem_filter]

theorem comp_sub {R : Finset V} {x : V} : comp G R x ⊆ R := filter_subset _ _

theorem comp_closed {R : Finset V} {x v w : V} (hv : v ∈ comp G R x) (hw : w ∈ R)
    (h : G.Adj v w) : w ∈ comp G R x := by
  rw [mem_comp] at hv ⊢
  exact ⟨hw, hv.2.trans (.step hv.1 hw h)⟩

theorem conn_comp {R : Finset V} {x : V} (hx : x ∈ R) : Conn G (comp G R x) := by
  have h : x ∈ comp G R x := mem_comp.2 ⟨hx, .rfl'⟩
  refine conn_root h fun v hv => ?_
  rcases (mem_comp.1 hv).2.symm.exit (S' := comp G R x) hv with h1 | ⟨u, h1, w, h2, h3, h4, _⟩
  · exact h1.2
  · exact absurd (comp_closed h1 h2 h4) h3

/-- Cutting off a component of `K` minus a vertex leaves a connected set. -/
theorem conn_cut {K : Finset V} (hK : Conn G K) {x t : V} (hx : x ∈ K) :
    Conn G (K \ comp G (K.erase x) t) := by
  have hx' : x ∈ K \ comp G (K.erase x) t :=
    mem_sdiff.2 ⟨hx, fun h => notMem_erase x K (comp_sub h)⟩
  refine conn_root hx' fun v hv => ?_
  rcases (hK.2 v (mem_sdiff.1 hv).1 x hx).exit (S' := K \ comp G (K.erase x) t) hv with
    h1 | ⟨u, h1, w, h2, h3, h4, h5⟩
  · exact h1.2
  · have hw : w ∈ comp G (K.erase x) t := by
      by_contra h; exact h3 (mem_sdiff.2 ⟨h2, h⟩)
    by_cases hu : u = x
    · rwa [hu] at h5
    · exact absurd (comp_closed hw (mem_erase.2 ⟨hu, (mem_sdiff.1 h1).1⟩) h4.symm)
        (mem_sdiff.1 h1).2

/-- `G` has a `K₄` minor: there are four pairwise disjoint sets of vertices, each inducing a
connected subgraph, with an edge between any two of them. -/
def HasK4Minor (G : SimpleGraph V) : Prop :=
  ∃ B : Fin 4 → Set V, (∀ i, (G.induce (B i)).Connected) ∧
    ∀ i j, i ≠ j → Disjoint (B i) (B j) ∧ ∃ a ∈ B i, ∃ b ∈ B j, G.Adj a b

theorem Conn.induce {S : Finset V} (h : Conn G S) : (G.induce (S : Set V)).Connected := by
  obtain ⟨r, hr⟩ := h.1
  have key : ∀ x, ∀ hx : x ∈ S, (G.induce (S : Set V)).Reachable ⟨x, hx⟩ ⟨r, hr⟩ := by
    intro x hx
    obtain ⟨p⟩ := h.2 x hx r hr
    clear h
    induction p with
    | nil => exact SimpleGraph.Reachable.refl _
    | @cons u v w e p ih =>
      refine SimpleGraph.Reachable.trans (SimpleGraph.Adj.reachable ?_) (ih hr e.2.2)
      exact e.1
  exact { preconnected := fun x y => (key x.1 x.2).trans (key y.1 y.2).symm
          nonempty := ⟨⟨r, hr⟩⟩ }

theorem k4_of {A B C D : Finset V} (hA : Conn G A) (hB : Conn G B) (hC : Conn G C) (hD : Conn G D)
    (dAB : Disjoint A B) (dAC : Disjoint A C) (dAD : Disjoint A D) (dBC : Disjoint B C)
    (dBD : Disjoint B D) (dCD : Disjoint C D) (tAB : Tch G A B) (tAC : Tch G A C) (tAD : Tch G A D)
    (tBC : Tch G B C) (tBD : Tch G B D) (tCD : Tch G C D) : HasK4Minor G := by
  let F : Fin 4 → Finset V := ![A, B, C, D]
  have key : ∀ i j, i ≠ j → Disjoint (F i) (F j) ∧ Tch G (F i) (F j) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> first
      | exact absurd rfl hij
      | exact ⟨by assumption, by assumption⟩
      | exact ⟨Disjoint.symm (by assumption), Tch.symm (by assumption)⟩
  refine ⟨fun i => (F i : Set V), fun i => ?_, fun i j hij => ⟨?_, (key i j hij).2⟩⟩
  · fin_cases i
    exacts [hA.induce, hB.induce, hC.induce, hD.induce]
  · exact disjoint_coe.2 (key i j hij).1

/-! #### Degrees inside a set -/

/-- Number of neighbours of `v` in `S`. -/
noncomputable def nb (G : SimpleGraph V) (S : Finset V) (v : V) : ℕ := (S.filter (G.Adj v)).card

theorem nb_mono {S S' : Finset V} (h : S' ⊆ S) (v : V) : nb G S' v ≤ nb G S v :=
  card_le_card (filter_subset_filter _ h)

theorem nb_add {S S' : Finset V} (h : S' ⊆ S) {v z : V} (hz : z ∈ S) (hz' : z ∉ S')
    (hv : G.Adj v z) : nb G S' v + 1 ≤ nb G S v := by
  unfold nb
  rw [← card_insert_of_notMem (a := z) (s := S'.filter (G.Adj v))
    (fun h => hz' (mem_filter.1 h).1)]
  refine card_le_card fun x hx => ?_
  rcases mem_insert.1 hx with rfl | hx
  · exact mem_filter.2 ⟨hz, hv⟩
  · exact mem_filter.2 ⟨h (mem_filter.1 hx).1, (mem_filter.1 hx).2⟩

/-- All neighbours of `v` in `S` are in `S'`, apart from `z₁` if `v = q₁` and `z₂` if `v = q₂`. -/
theorem nb_le {S S' : Finset V} {v z₁ z₂ q₁ q₂ : V}
    (h : ∀ w ∈ S, G.Adj v w → w ∈ S' ∨ (w = z₁ ∧ v = q₁) ∨ (w = z₂ ∧ v = q₂)) :
    nb G S v ≤ nb G S' v + one (v = q₁) + one (v = q₂) := by
  have h1 : S.filter (G.Adj v) ⊆ (S'.filter (G.Adj v) ∪ (if v = q₁ then {z₁} else ∅)) ∪
      (if v = q₂ then {z₂} else ∅) := by
    intro w hw
    obtain ⟨h1, h2⟩ := mem_filter.1 hw
    rcases h w h1 h2 with h3 | ⟨rfl, h3⟩ | ⟨rfl, h3⟩
    · exact mem_union_left _ (mem_union_left _ (mem_filter.2 ⟨h3, h2⟩))
    · exact mem_union_left _ (mem_union_right _ (by simp [h3]))
    · exact mem_union_right _ (by simp [h3])
  have h2 : ∀ q z : V, (if v = q then ({z} : Finset V) else ∅).card = one (v = q) := by
    intro q z; unfold one; split_ifs <;> simp
  refine (card_le_card h1).trans ((card_union_le _ _).trans ?_)
  rw [h2]
  have := card_union_le (S'.filter (G.Adj v)) (if v = q₁ then {z₁} else ∅)
  rw [h2] at this
  exact Nat.add_le_add_right this _

/-- Three different neighbours. -/
theorem nb_three {S : Finset V} {v x y z : V} (hx : x ∈ S) (hy : y ∈ S) (hz : z ∈ S)
    (h1 : G.Adj v x) (h2 : G.Adj v y) (h3 : G.Adj v z) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    3 ≤ nb G S v := by
  have : ({x, y, z} : Finset V) ⊆ S.filter (G.Adj v) := by
    intro w hw
    simp only [mem_insert, mem_singleton] at hw
    rw [mem_filter]
    rcases hw with rfl | rfl | rfl <;> exact ⟨by assumption, by assumption⟩
  have h := card_le_card this
  rwa [card_eq_three.2 ⟨x, y, z, hxy, hxz, hyz, rfl⟩] at h

/-- With at most two neighbours, two different ones are all of them. -/
theorem nb_two {S : Finset V} {v x y : V} (h : nb G S v ≤ 2) (hx : x ∈ S) (hy : y ∈ S)
    (h1 : G.Adj v x) (h2 : G.Adj v y) (hxy : x ≠ y) : ∀ w ∈ S, G.Adj v w → w = x ∨ w = y := by
  intro w hw h3
  by_contra hn
  push Not at hn
  have := nb_three hx hy hw h1 h2 h3 hxy hn.1.symm hn.2.symm
  omega

/-! #### Two disjoint connected sets that separate two pairs -/

/-- Let `X`, `Y` be connected with an edge between them, `a ∈ X` and `b₁, b₂ ∈ X`. If no single
edge cuts `b₁, b₂` off, then `X` can be made smaller until the two sets separate `b₁` and `b₂`. -/
theorem shift {a b₁ b₂ : V} (hb : b₁ ≠ b₂) (n : ℕ) : ∀ X Y : Finset V, X.card = n → Conn G X →
    Conn G Y → Disjoint X Y → Tch G X Y → a ∈ X → b₁ ∈ X → b₂ ∈ X →
    (∀ v ∈ X, nb G (X ∪ Y) v + one (v = a) + one (v = b₁) + one (v = b₂) ≤ 3) →
    (∀ D ⊆ X, b₁ ∈ D → b₂ ∈ D → a ∉ D → ∀ x d,
      ¬ ∀ u ∈ D, ∀ w ∈ (X ∪ Y) \ D, G.Adj u w → u = d ∧ w = x) →
    ∃ X' Y', Conn G X' ∧ Conn G Y' ∧ Disjoint X' Y' ∧ X' ∪ Y' = X ∪ Y ∧ Y ⊆ Y' ∧ a ∈ X' ∧
      Tch G X' Y' ∧ ((b₁ ∈ X' ∧ b₂ ∈ Y') ∨ (b₂ ∈ X' ∧ b₁ ∈ Y')) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro X Y hn hX hY hd ht ha h1 h2 hdeg hbr
  let C : V → Finset V := fun x => comp G (X.erase x) a
  obtain ⟨x, hx, hmax⟩ := exists_max_image (X.filter fun x => Tch G {x} Y) (fun x => (C x).card)
    (by
      obtain ⟨u, hu, w, hw, e⟩ := ht
      exact ⟨u, mem_filter.2 ⟨hu, u, mem_singleton_self u, w, hw, e⟩⟩)
  obtain ⟨hxX, x', hx', y, hy, hxy⟩ := mem_filter.1 hx
  rw [mem_singleton] at hx'
  subst hx'
  have hCX : C x' ⊆ X.erase x' := comp_sub
  have hCX' : C x' ⊆ X := hCX.trans (erase_subset _ _)
  have hxC : x' ∉ C x' := fun h => notMem_erase x' X (hCX h)
  have hyX : y ∉ X := fun h => (disjoint_left.1 hd) h hy
  -- the new pair of sets, when `a ≠ x'`
  have new : a ≠ x' → Conn G (C x') ∧ Conn G (Y ∪ (X \ C x')) ∧ Disjoint (C x') (Y ∪ (X \ C x')) ∧
      C x' ∪ (Y ∪ (X \ C x')) = X ∪ Y ∧ a ∈ C x' ∧ Tch G (C x') (Y ∪ (X \ C x')) := by
    intro hax
    have ha' : a ∈ X.erase x' := mem_erase.2 ⟨hax, ha⟩
    have haC : a ∈ C x' := mem_comp.2 ⟨ha', .rfl'⟩
    refine ⟨conn_comp ha', conn_union hY (conn_cut hX hxX) ⟨y, hy, x', mem_sdiff.2 ⟨hxX, hxC⟩,
      hxy.symm⟩, ?_, ?_, haC, ?_⟩
    · rw [disjoint_left]
      intro v hv hv'
      rcases mem_union.1 hv' with h | h
      · exact (disjoint_left.1 hd) (hCX' hv) h
      · exact (mem_sdiff.1 h).2 hv
    · ext v
      simp only [mem_union, mem_sdiff]
      have := @hCX' v
      tauto
    · rcases (hX.2 a ha x' hxX).exit (S' := C x') haC with h | ⟨u, h1, w, h2, h3, h4, _⟩
      · exact absurd h.1 hxC
      · exact ⟨u, h1, w, mem_union_right _ (mem_sdiff.2 ⟨h2, h3⟩), h4⟩
  by_cases c1 : b₁ ∈ C x'
  · have hax : a ≠ x' := by
      rintro rfl
      obtain ⟨h3, h4⟩ := mem_comp.1 c1
      rcases h4.symm.exit (S' := X.erase a) h3 with h | ⟨u, _, w, h5, h6, _⟩
      · exact notMem_erase _ _ h.1
      · exact h6 h5
    obtain ⟨n1, n2, n3, n4, n5, n6⟩ := new hax
    by_cases c2 : b₂ ∈ C x'
    · have hc : (C x').card < n := by
        rw [← hn]; exact card_lt_card ((ssubset_iff_of_subset hCX').2 ⟨x', hxX, hxC⟩)
      obtain ⟨X', Y', m1, m2, m3, m4, m5, m6, m7, m8⟩ := ih _ hc (C x') (Y ∪ (X \ C x')) rfl n1 n2
        n3 n6 n5 c1 c2 (by rw [n4]; exact fun v hv => hdeg v (hCX' hv))
        (by rw [n4]; exact fun D hD => hbr D (hD.trans hCX'))
      exact ⟨X', Y', m1, m2, m3, m4.trans n4, subset_union_left.trans m5, m6, m7, m8⟩
    · exact ⟨_, _, n1, n2, n3, n4, subset_union_left, n5, n6,
        Or.inl ⟨c1, mem_union_right _ (mem_sdiff.2 ⟨h2, c2⟩)⟩⟩
  by_cases c2 : b₂ ∈ C x'
  · have hax : a ≠ x' := by
      rintro rfl
      obtain ⟨h3, h4⟩ := mem_comp.1 c2
      rcases h4.symm.exit (S' := X.erase a) h3 with h | ⟨u, _, w, h5, h6, _⟩
      · exact notMem_erase _ _ h.1
      · exact h6 h5
    obtain ⟨n1, n2, n3, n4, n5, n6⟩ := new hax
    exact ⟨_, _, n1, n2, n3, n4, subset_union_left, n5, n6,
      Or.inr ⟨c2, mem_union_right _ (mem_sdiff.2 ⟨h1, c1⟩)⟩⟩
  -- both are beyond `x'`: then one edge at `x'` cuts them off
  exfalso
  let D := X \ insert x' (C x')
  have hDX : D ⊆ X := sdiff_subset
  -- `D` has no neighbour in `Y`
  have dY : ∀ u ∈ D, ∀ w ∈ Y, ¬ G.Adj u w := by
    intro u hu w hw e
    obtain ⟨hu1, hu2⟩ := mem_sdiff.1 hu
    rw [mem_insert, not_or] at hu2
    have := hmax u (mem_filter.2 ⟨hu1, u, mem_singleton_self u, w, hw, e⟩)
    have hau : a ≠ u := by
      rintro rfl
      exact hu2.2 (mem_comp.2 ⟨mem_erase.2 ⟨hu2.1, hu1⟩, .rfl'⟩)
    have hs : insert x' (C x') ⊆ X.erase u := by
      intro v hv
      rcases mem_insert.1 hv with rfl | hv
      · exact mem_erase.2 ⟨fun h => hu2.1 h.symm, hxX⟩
      · exact mem_erase.2 ⟨fun h => hu2.2 (h ▸ hv), hCX' hv⟩
    have hcon : Conn G (insert x' (C x')) := by
      by_cases hax : a = x'
      · have : C x' = ∅ := by
          rw [← hax]
          refine eq_empty_of_forall_notMem fun v hv => ?_
          obtain ⟨h3, h4⟩ := mem_comp.1 hv
          rcases h4.symm.exit (S' := X.erase a) h3 with h | ⟨u, _, w, h5, h6, _⟩
          · exact notMem_erase _ _ h.1
          · exact h6 h5
        rw [this]; exact conn_single x'
      · obtain ⟨n1, _, _, _, n5, _⟩ := new hax
        rw [insert_eq]
        refine conn_union (conn_single x') n1 ?_
        rcases (hX.2 a ha x' hxX).exit (S' := C x') n5 with h | ⟨u, h1, w, h2, h3, h4, _⟩
        · exact absurd h.1 hxC
        · by_cases hw : w = x'
          · subst hw; exact ⟨w, mem_singleton_self w, u, h1, h4.symm⟩
          · exact absurd (comp_closed h1 (mem_erase.2 ⟨hw, h2⟩) h4) h3
    have haI : a ∈ insert x' (C x') := by
      by_cases hax : a = x'
      · rw [hax]; exact mem_insert_self _ _
      · exact mem_insert_of_mem (new hax).2.2.2.2.1
    have hs2 : insert x' (C x') ⊆ C u := fun v hv =>
      mem_comp.2 ⟨hs hv, (hcon.2 a haI v hv).mono hs⟩
    have := card_le_card hs2
    rw [card_insert_of_notMem hxC] at this
    omega
  -- `D` has no neighbour in `C x'`
  have dC : ∀ u ∈ D, ∀ w ∈ C x', ¬ G.Adj u w := by
    intro u hu w hw e
    obtain ⟨hu1, hu2⟩ := mem_sdiff.1 hu
    rw [mem_insert, not_or] at hu2
    exact hu2.2 (comp_closed hw (mem_erase.2 ⟨hu2.1, hu1⟩) e.symm)
  -- `x'` has a neighbour in `C x'` or is `a`
  have dx : nb G D x' + 1 + one (x' = b₁) + one (x' = b₂) ≤ 2 := by
    have h3 := hdeg x' hxX
    have hDx : ∀ v ∈ D, v ∈ X := fun v hv => hDX hv
    by_cases hax : a = x'
    · rw [one_pos (p := x' = a) hax.symm] at h3
      have := nb_add (G := G) (S := X ∪ Y) (S' := D) (hDX.trans subset_union_left)
        (mem_union_right _ hy) (fun h => hyX (hDX h)) hxy
      omega
    · have h4 : ∃ u ∈ C x', G.Adj x' u := by
        rcases (hX.2 a ha x' hxX).exit (S' := C x') (new hax).2.2.2.2.1 with
          h | ⟨u, h1, w, h2, h3, h4, _⟩
        · exact absurd h.1 hxC
        · by_cases hw : w = x'
          · subst hw; exact ⟨u, h1, h4.symm⟩
          · exact absurd (comp_closed h1 (mem_erase.2 ⟨hw, h2⟩) h4) h3
      obtain ⟨u, hu, e⟩ := h4
      have huD : u ∉ D := fun h => (mem_sdiff.1 h).2 (mem_insert_of_mem hu)
      have f1 := nb_add (G := G) (S := X) (S' := D) hDX (hCX' hu) huD e
      have f2 := nb_add (G := G) (S := X ∪ Y) (S' := X) subset_union_left
        (mem_union_right _ hy) hyX hxy
      omega
  -- hence `b₁, b₂ ∈ D`
  have hne : ∀ b ∈ X, b ∉ C x' → b ≠ x' → 1 ≤ nb G D x' := by
    intro b hbX hbC hbx
    have hbD : b ∈ D := mem_sdiff.2 ⟨hbX, by rw [mem_insert, not_or]; exact ⟨hbx, hbC⟩⟩
    rcases (hX.2 b hbX x' hxX).exit (S' := D) hbD with h | ⟨u, h1, w, h2, h3, h4, _⟩
    · exact absurd (mem_insert_self _ _) (mem_sdiff.1 h.1).2
    · have hw : w = x' := by
        by_contra hw
        have : w ∈ C x' := by
          by_contra hwC
          exact h3 (mem_sdiff.2 ⟨h2, by rw [mem_insert, not_or]; exact ⟨hw, hwC⟩⟩)
        exact dC u h1 w this h4
      subst hw
      exact card_pos.2 ⟨u, mem_filter.2 ⟨h1, h4.symm⟩⟩
  have hb1 : b₁ ≠ x' := by
    rintro rfl
    have := hne b₂ h2 c2 hb.symm
    rw [one_pos (p := b₁ = b₁) rfl] at dx
    omega
  have hb2 : b₂ ≠ x' := by
    rintro rfl
    have := hne b₁ h1 c1 hb
    rw [one_pos (p := b₂ = b₂) rfl] at dx
    omega
  have hD1 : b₁ ∈ D := mem_sdiff.2 ⟨h1, by rw [mem_insert, not_or]; exact ⟨hb1, c1⟩⟩
  have hD2 : b₂ ∈ D := mem_sdiff.2 ⟨h2, by rw [mem_insert, not_or]; exact ⟨hb2, c2⟩⟩
  have haD : a ∉ D := by
    intro h
    obtain ⟨_, h3⟩ := mem_sdiff.1 h
    rw [mem_insert, not_or] at h3
    exact h3.2 (new h3.1).2.2.2.2.1
  have one1 : nb G D x' = 1 := by have := hne b₁ h1 c1 hb1; omega
  obtain ⟨d, hd'⟩ := card_eq_one.1 one1
  refine hbr D hDX hD1 hD2 haD x' d fun u hu w hw e => ?_
  obtain ⟨hw1, hw2⟩ := mem_sdiff.1 hw
  have hwx : w = x' := by
    by_contra hwx
    rcases mem_union.1 hw1 with h | h
    · refine dC u hu w ?_ e
      by_contra hwC
      exact hw2 (mem_sdiff.2 ⟨h, by rw [mem_insert, not_or]; exact ⟨hwx, hwC⟩⟩)
    · exact dY u hu w h e
  subst hwx
  exact ⟨mem_singleton.1 (hd' ▸ mem_filter.2 ⟨hu, e.symm⟩), rfl⟩

/-! #### Links and their decomposition -/

/-- `S` is connected, contains `a` and `b`, there is a connected set outside `S` that touches both
`a` and `b`, and all vertices have room for these outer edges. -/
structure Lk (G : SimpleGraph V) (S : Finset V) (a b : V) : Prop where
  ha : a ∈ S
  hb : b ∈ S
  conn : Conn G S
  deg : ∀ v ∈ S, nb G S v + one (v = a) + one (v = b) ≤ 3
  out : ∃ O, Conn G O ∧ Disjoint O S ∧ (∃ o ∈ O, G.Adj o a) ∧ ∃ o ∈ O, G.Adj o b

/-- A side of a parallel composition. -/
def Side (G : SimpleGraph V) (a b : V) (S : Finset V) : Prop :=
  Conn G S ∧ ∃ x ∈ S, ∃ y ∈ S, (∀ v ∈ S, (G.Adj a v ↔ v = x)) ∧ ∀ v ∈ S, (G.Adj b v ↔ v = y)

/-- `S` consists of two pieces joined by one edge. -/
def Star (G : SimpleGraph V) (S : Finset V) (a b : V) : Prop :=
  ∃ S₁ S₂ : Finset V, ∃ q z : V, S = S₁ ∪ S₂ ∧ Disjoint S₁ S₂ ∧ a ∈ S₁ ∧ b ∈ S₂ ∧ q ∈ S₁ ∧ z ∈ S₂ ∧
    G.Adj q z ∧ (∀ x ∈ S₁, ∀ y ∈ S₂, G.Adj x y → x = q ∧ y = z) ∧ Conn G S₁ ∧ Conn G S₂

/-- `S` consists of `a`, `b` and two parallel pieces, the second of which may be an edge. -/
def Para (G : SimpleGraph V) (S : Finset V) (a b : V) : Prop :=
  ∃ S₁ S₂ : Finset V, S = insert a (insert b (S₁ ∪ S₂)) ∧ a ∉ S₁ ∧ a ∉ S₂ ∧ b ∉ S₁ ∧ b ∉ S₂ ∧
    Apart G S₁ S₂ ∧ Side G a b S₁ ∧ ((S₂ = ∅ ∧ G.Adj a b) ∨ (¬ G.Adj a b ∧ Side G a b S₂))

/-- A single edge that separates `a` from `b` gives a star. -/
theorem star_of_cut {S D : Finset V} {a b x d : V} (hS : Conn G S) (ha : a ∈ S) (hD : D ⊆ S)
    (hb : b ∈ D) (haD : a ∉ D) (h : ∀ u ∈ D, ∀ w ∈ S \ D, G.Adj u w → u = d ∧ w = x) :
    Star G S a b := by
  have ha' : a ∈ S \ D := mem_sdiff.2 ⟨ha, haD⟩
  have e1 : ∀ v ∈ S \ D, (x ∈ S \ D ∧ d ∈ D ∧ G.Adj x d) ∧ Rch G (S \ D) v x := by
    intro v hv
    rcases (hS.2 v (mem_sdiff.1 hv).1 b (hD hb)).exit hv with h1 | ⟨u, h1, w, h2, h3, h4, h5⟩
    · exact absurd hb (mem_sdiff.1 h1.1).2
    · have hw : w ∈ D := by by_contra hw; exact h3 (mem_sdiff.2 ⟨h2, hw⟩)
      obtain ⟨rfl, rfl⟩ := h w hw u h1 h4.symm
      exact ⟨⟨h1, hw, h4⟩, h5⟩
  have e2 : ∀ v ∈ D, Rch G D v d := by
    intro v hv
    rcases (hS.2 v (hD hv) a ha).exit hv with h1 | ⟨u, h1, w, h2, h3, h4, h5⟩
    · exact absurd h1.1 haD
    · obtain ⟨rfl, rfl⟩ := h u h1 w (mem_sdiff.2 ⟨h2, h3⟩) h4
      exact h5
  obtain ⟨⟨h1, h2, h3⟩, _⟩ := e1 a ha'
  exact ⟨S \ D, D, x, d, (sdiff_union_of_subset hD).symm, sdiff_disjoint, ha', hb, h1, h2, h3,
    fun u hu w hw e => (h w hw u hu e.symm).symm, conn_root h1 fun v hv => (e1 v hv).2,
    conn_root h2 e2⟩

/-- Every link with different ends in a graph without a `K₄` minor is a star or a parallel
composition. -/
theorem decomp (hK4 : ¬ HasK4Minor G) {S : Finset V} {a b : V} (h : Lk G S a b) (hab : a ≠ b) :
    Star G S a b ∨ Para G S a b := by
  by_cases hbr : ∃ D ⊆ S, b ∈ D ∧ a ∉ D ∧ ∃ x d, ∀ u ∈ D, ∀ w ∈ S \ D, G.Adj u w → u = d ∧ w = x
  · obtain ⟨D, hD, hb, ha, x, d, h1⟩ := hbr
    exact Or.inl (star_of_cut h.conn h.ha hD hb ha h1)
  right
  have hbr : ∀ D ⊆ S, b ∈ D → a ∉ D → ∀ x d,
      ¬ ∀ u ∈ D, ∀ w ∈ S \ D, G.Adj u w → u = d ∧ w = x := by
    intro D h1 h2 h3 x d h4; exact hbr ⟨D, h1, h2, h3, x, d, h4⟩
  obtain ⟨ha, hb, hS, hdeg, O, hO, hOS, ⟨oa, hoa, eoa⟩, ⟨ob, hob, eob⟩⟩ := h
  have da : nb G S a ≤ 2 := by
    have := hdeg a ha; rw [one_pos (p := a = a) rfl] at this; omega
  have db : nb G S b ≤ 2 := by
    have := hdeg b hb; rw [one_pos (p := b = b) rfl] at this; omega
  let W := (S.erase a).erase b
  have hW : ∀ v, v ∈ W ↔ v ∈ S ∧ v ≠ a ∧ v ≠ b := by
    intro v; simp only [W, mem_erase]; tauto
  have WS : W ⊆ S := fun v hv => ((hW v).1 hv).1
  have aW : a ∉ W := fun h => ((hW a).1 h).2.1 rfl
  have bW : b ∉ W := fun h => ((hW b).1 h).2.2 rfl
  have SW : S = insert a (insert b W) := by
    ext v; simp only [mem_insert, hW]
    constructor
    · intro h; tauto
    · rintro (rfl | rfl | h) <;> tauto
  -- two neighbours of `a` and of `b`
  have twoa : ∃ a₁ ∈ S, ∃ a₂ ∈ S, a₁ ≠ a₂ ∧ G.Adj a a₁ ∧ G.Adj a a₂ := by
    by_contra hn
    push Not at hn
    have h1 : ∃ x, ∀ w ∈ S, G.Adj a w → w = x := by
      by_cases h : ∃ x ∈ S, G.Adj a x
      · obtain ⟨x, hx, e⟩ := h
        exact ⟨x, fun w hw e' => by by_contra hne; exact hn w hw x hx hne e' e⟩
      · push Not at h
        exact ⟨a, fun w hw e => absurd e (h w hw)⟩
    obtain ⟨x, h1⟩ := h1
    refine hbr (S.erase a) (erase_subset _ _) (mem_erase.2 ⟨hab.symm, hb⟩) (notMem_erase _ _) a x
      fun u hu w hw e => ?_
    have hw' : w = a := by
      by_contra hne; exact (mem_sdiff.1 hw).2 (mem_erase.2 ⟨hne, (mem_sdiff.1 hw).1⟩)
    subst hw'
    exact ⟨h1 u (mem_erase.1 hu).2 e.symm, rfl⟩
  have twob : ∃ b₁ ∈ S, ∃ b₂ ∈ S, b₁ ≠ b₂ ∧ G.Adj b b₁ ∧ G.Adj b b₂ := by
    by_contra hn
    push Not at hn
    have h1 : ∃ x, ∀ w ∈ S, G.Adj b w → w = x := by
      by_cases h : ∃ x ∈ S, G.Adj b x
      · obtain ⟨x, hx, e⟩ := h
        exact ⟨x, fun w hw e' => by by_contra hne; exact hn w hw x hx hne e' e⟩
      · push Not at h
        exact ⟨b, fun w hw e => absurd e (h w hw)⟩
    obtain ⟨x, h1⟩ := h1
    refine hbr {b} (singleton_subset_iff.2 hb) (mem_singleton_self b)
      (fun h => hab (mem_singleton.1 h)) x b fun u hu w hw e => ?_
    rw [mem_singleton.1 hu] at e ⊢
    exact ⟨rfl, h1 w (mem_sdiff.1 hw).1 e⟩
  by_cases eab : G.Adj a b
  · -- `b` is one of the neighbours of `a`
    have oa' : ∃ x ∈ W, G.Adj a x ∧ ∀ w ∈ W, G.Adj a w → w = x := by
      obtain ⟨x, hx, x', hx', hne, e, e'⟩ := twoa
      have key : ∀ x ∈ S, G.Adj a x → x ≠ b → ∃ x ∈ W, G.Adj a x ∧ ∀ w ∈ W, G.Adj a w → w = x := by
        intro x hx e hxb
        refine ⟨x, (hW x).2 ⟨hx, e.ne', hxb⟩, e, fun w hw e' => ?_⟩
        rcases nb_two da hx hb e eab hxb w (WS hw) e' with h | h
        · exact h
        · exact absurd h ((hW w).1 hw).2.2
      by_cases hxb : x = b
      · exact key x' hx' e' fun h => hne (hxb.trans h.symm)
      · exact key x hx e hxb
    have ob' : ∃ x ∈ W, G.Adj b x ∧ ∀ w ∈ W, G.Adj b w → w = x := by
      obtain ⟨x, hx, x', hx', hne, e, e'⟩ := twob
      have key : ∀ x ∈ S, G.Adj b x → x ≠ a → ∃ x ∈ W, G.Adj b x ∧ ∀ w ∈ W, G.Adj b w → w = x := by
        intro x hx e hxb
        refine ⟨x, (hW x).2 ⟨hx, hxb, e.ne'⟩, e, fun w hw e' => ?_⟩
        rcases nb_two db hx ha e eab.symm hxb w (WS hw) e' with h | h
        · exact h
        · exact absurd h ((hW w).1 hw).2.1
      by_cases hxb : x = a
      · exact key x' hx' e' fun h => hne (hxb.trans h.symm)
      · exact key x hx e hxb
    obtain ⟨x, hx, ex, ux⟩ := oa'
    obtain ⟨y, hy, ey, uy⟩ := ob'
    -- the component of `x` contains `y`
    have hyx : y ∈ comp G W x := by
      by_contra hn
      have hK : comp G W x ⊆ W := comp_sub
      refine hbr (S \ insert a (comp G W x)) sdiff_subset
        (mem_sdiff.2 ⟨hb, ?_⟩) (fun h => (mem_sdiff.1 h).2 (mem_insert_self _ _)) a b
        fun u hu w hw e => ?_
      · rw [mem_insert, not_or]; exact ⟨hab.symm, fun h => bW (hK h)⟩
      · obtain ⟨hu1, hu2⟩ := mem_sdiff.1 hu
        rw [mem_insert, not_or] at hu2
        have hw' : w ∈ insert a (comp G W x) := by
          by_contra h; exact (mem_sdiff.1 hw).2 (mem_sdiff.2 ⟨(mem_sdiff.1 hw).1, h⟩)
        by_cases hub : u = b
        · subst hub
          rcases mem_insert.1 hw' with h | h
          · exact ⟨rfl, h⟩
          · exact absurd (uy w (hK h) e ▸ h) hn
        · have huW : u ∈ W := (hW u).2 ⟨hu1, hu2.1, hub⟩
          rcases mem_insert.1 hw' with h | h
          · subst h
            exact absurd (by rw [ux u huW e.symm]; exact mem_comp.2 ⟨hx, .rfl'⟩) hu2.2
          · exact absurd (comp_closed h huW e.symm) hu2.2
    have hWc : Conn G W := by
      refine conn_root hx fun v hv => ?_
      have hxy : Rch G W x y := (mem_comp.1 hyx).2
      rcases (hS.2 v (WS hv) a ha).exit hv with h1 | ⟨u, h1, w, h2, h3, h4, h5⟩
      · exact absurd h1.1 aW
      · by_cases hwa : w = a
        · subst hwa; rw [ux u h1 h4.symm] at h5; exact h5
        · by_cases hwb : w = b
          · subst hwb; rw [uy u h1 h4.symm] at h5; exact h5.trans hxy.symm
          · exact absurd ((hW w).2 ⟨h2, hwa, hwb⟩) h3
    exact ⟨W, ∅, by rw [union_empty]; exact SW, aW, notMem_empty _, bW, notMem_empty _,
      fun _ _ _ h => absurd h (notMem_empty _),
      ⟨hWc, x, hx, y, hy, fun v hv => ⟨ux v hv, fun h => h ▸ ex⟩,
        fun v hv => ⟨uy v hv, fun h => h ▸ ey⟩⟩, Or.inl ⟨rfl, eab⟩⟩
  -- `a` and `b` are not adjacent
  obtain ⟨a₁, ha₁, a₂, ha₂, na, ea₁, ea₂⟩ := twoa
  obtain ⟨b₁, hb₁, b₂, hb₂, nb', eb₁, eb₂⟩ := twob
  have ua := nb_two da ha₁ ha₂ ea₁ ea₂ na
  have ub := nb_two db hb₁ hb₂ eb₁ eb₂ nb'
  have wa : ∀ v ∈ S, G.Adj a v → v ∈ W := fun v hv e =>
    (hW v).2 ⟨hv, e.ne', fun h => eab (h ▸ e)⟩
  have wb : ∀ v ∈ S, G.Adj b v → v ∈ W := fun v hv e =>
    (hW v).2 ⟨hv, fun h => eab (h ▸ e).symm, e.ne'⟩
  -- a component of `W` with exactly one neighbour of `a` contains a neighbour of `b`
  have meet : ∀ x ∈ W, ∀ x', (∀ v ∈ S, G.Adj a v → v = x ∨ v = x') →
      b₁ ∈ comp G W x ∨ b₂ ∈ comp G W x := by
    intro x hx x' hxx
    by_contra hn
    rw [not_or] at hn
    have hK : comp G W x ⊆ W := comp_sub
    refine hbr (S \ insert a (comp G W x)) sdiff_subset
      (mem_sdiff.2 ⟨hb, ?_⟩) (fun h => (mem_sdiff.1 h).2 (mem_insert_self _ _)) a x'
      fun u hu w hw e => ?_
    · rw [mem_insert, not_or]; exact ⟨hab.symm, fun h => bW (hK h)⟩
    · obtain ⟨hu1, hu2⟩ := mem_sdiff.1 hu
      rw [mem_insert, not_or] at hu2
      have hw' : w ∈ insert a (comp G W x) := by
        by_contra h; exact (mem_sdiff.1 hw).2 (mem_sdiff.2 ⟨(mem_sdiff.1 hw).1, h⟩)
      rcases mem_insert.1 hw' with h | h
      · subst h
        rcases hxx u hu1 e.symm with h | h
        · exact absurd (by rw [h]; exact mem_comp.2 ⟨hx, .rfl'⟩) hu2.2
        · exact ⟨h, rfl⟩
      · by_cases hub : u = b
        · subst hub
          rcases ub w (WS (hK h)) e with h' | h'
          · exact absurd (h' ▸ h) hn.1
          · exact absurd (h' ▸ h) hn.2
        · exact absurd (comp_closed h ((hW u).2 ⟨hu1, hu2.1, hub⟩) e.symm) hu2.2
  have a₁W := wa a₁ ha₁ ea₁
  have a₂W := wa a₂ ha₂ ea₂
  have b₁W := wb b₁ hb₁ eb₁
  have b₂W := wb b₂ hb₂ eb₂
  have m1 := meet a₁ a₁W a₂ ua
  have m2 := meet a₂ a₂W a₁ fun v hv e => (ua v hv e).symm
  by_cases hc : a₂ ∈ comp G W a₁
  · -- everything in one component: a `K₄` minor
    exfalso
    apply hK4
    let K := comp G W a₁
    have hKW : K ⊆ W := comp_sub
    have hKS : K ⊆ S := hKW.trans WS
    have hKc : Conn G K := conn_comp a₁W
    have a₁K : a₁ ∈ K := mem_comp.2 ⟨a₁W, .rfl'⟩
    have aK : a ∉ K := fun h => aW (hKW h)
    have bK : b ∉ K := fun h => bW (hKW h)
    have both : ∀ x y, (∀ v ∈ S, G.Adj b v → v = x ∨ v = y) → x ∈ K → y ∈ W → y ∈ K := by
      intro x y hxy hx hy
      by_contra hn
      refine hbr (S \ insert a K ∪ (insert b (W \ K))) ?_ ?_ ?_ x b fun u hu w hw e => ?_
      · intro v hv
        rcases mem_union.1 hv with h | h
        · exact (mem_sdiff.1 h).1
        · rcases mem_insert.1 h with rfl | h
          · exact hb
          · exact WS (mem_sdiff.1 h).1
      · exact mem_union_right _ (mem_insert_self _ _)
      · intro h
        rcases mem_union.1 h with h | h
        · exact (mem_sdiff.1 h).2 (mem_insert_self _ _)
        · rcases mem_insert.1 h with h | h
          · exact hab h
          · exact aW (mem_sdiff.1 h).1
      · obtain ⟨hw1, hw2⟩ := mem_sdiff.1 hw
        rw [mem_union, not_or] at hw2
        have hw' : w ∈ insert a K := by
          by_contra h; exact hw2.1 (mem_sdiff.2 ⟨hw1, h⟩)
        have hu' : u = b ∨ (u ∈ W ∧ u ∉ K) := by
          rcases mem_union.1 hu with h | h
          · obtain ⟨h1, h2⟩ := mem_sdiff.1 h
            rw [mem_insert, not_or] at h2
            by_cases hub : u = b
            · exact Or.inl hub
            · exact Or.inr ⟨(hW u).2 ⟨h1, h2.1, hub⟩, h2.2⟩
          · rcases mem_insert.1 h with h | h
            · exact Or.inl h
            · exact Or.inr (mem_sdiff.1 h)
        rcases hu' with rfl | ⟨h1, h2⟩
        · rcases mem_insert.1 hw' with rfl | h
          · exact absurd e.symm eab
          · refine ⟨rfl, ?_⟩
            rcases hxy w hw1 e with h' | h'
            · exact h'
            · exact absurd (h' ▸ h) hn
        · rcases mem_insert.1 hw' with rfl | h
          · rcases ua u (WS h1) e.symm with rfl | rfl
            · exact absurd a₁K h2
            · exact absurd hc h2
          · exact absurd (comp_closed h h1 e.symm) h2
    have hb12 : b₁ ∈ K ∧ b₂ ∈ K := by
      rcases m1 with h | h
      · exact ⟨h, both b₁ b₂ ub h b₂W⟩
      · exact ⟨both b₂ b₁ (fun v hv e => (ub v hv e).symm) h b₁W, h⟩
    -- first partition of `K`
    let Y := comp G (K.erase a₁) a₂
    let X := K \ Y
    have a₂e : a₂ ∈ K.erase a₁ := mem_erase.2 ⟨na.symm, hc⟩
    have hYc : Conn G Y := conn_comp a₂e
    have hXc : Conn G X := conn_cut hKc a₁K
    have hYK : Y ⊆ K := comp_sub.trans (erase_subset _ _)
    have a₁Y : a₁ ∉ Y := fun h => notMem_erase _ _ (comp_sub h)
    have a₁X : a₁ ∈ X := mem_sdiff.2 ⟨a₁K, a₁Y⟩
    have a₂Y : a₂ ∈ Y := mem_comp.2 ⟨a₂e, .rfl'⟩
    have hXY : X ∪ Y = K := sdiff_union_of_subset hYK
    have hdXY : Disjoint X Y := sdiff_disjoint
    have htXY : Tch G X Y := by
      rcases (hKc.2 a₁ a₁K a₂ hc).exit (S' := X) a₁X with h | ⟨u, h1, w, h2, h3, h4, _⟩
      · exact absurd a₂Y (mem_sdiff.1 h.1).2
      · refine ⟨u, h1, w, ?_, h4⟩
        by_contra h; exact h3 (mem_sdiff.2 ⟨h2, h⟩)
    -- degrees and bridges in `K`
    have dK : ∀ v ∈ K, ∀ x ∈ K, G.Adj a x →
        nb G K v + one (v = x) + one (v = b₁) + one (v = b₂) ≤ 3 := by
      intro v hv x hx ex
      have h0 := hdeg v (hKS hv)
      have g1 : nb G K v + one (v = x) ≤ nb G (insert a K) v := by
        by_cases h : v = x
        · subst h; rw [one_pos (p := v = v) rfl]
          exact nb_add (subset_insert _ _) (mem_insert_self _ _) aK ex.symm
        · rw [one_neg h]; exact nb_mono (subset_insert _ _) v
      have haKS : insert a K ⊆ S := insert_subset ha hKS
      have hbK : b ∉ insert a K := by rw [mem_insert, not_or]; exact ⟨hab.symm, bK⟩
      have g2 : nb G (insert a K) v + one (v = b₁) + one (v = b₂) ≤ nb G S v := by
        by_cases h : v = b₁
        · have h' : v ≠ b₂ := fun h' => nb' (h.symm.trans h')
          rw [one_pos h, one_neg h']
          subst h
          exact nb_add haKS hb hbK eb₁.symm
        · by_cases h' : v = b₂
          · rw [one_neg h, one_pos h']
            subst h'
            exact nb_add haKS hb hbK eb₂.symm
          · rw [one_neg h, one_neg h']; exact nb_mono haKS v
      omega
    have brK : ∀ D ⊆ K, b₁ ∈ D → b₂ ∈ D → ∀ x', (∀ v ∈ K \ D, v ≠ x' → True) → a₁ ∉ D → a₂ ∉ D →
        ∀ x d, ¬ ∀ u ∈ D, ∀ w ∈ K \ D, G.Adj u w → u = d ∧ w = x := by
      intro D hD h1 h2 _ _ h3 h4 x d hcut
      refine hbr (insert b D) (insert_subset hb (hD.trans hKS)) (mem_insert_self _ _) ?_ x d
        fun u hu w hw e => ?_
      · rw [mem_insert, not_or]; exact ⟨hab, fun h => aK (hD h)⟩
      · obtain ⟨hw1, hw2⟩ := mem_sdiff.1 hw
        rw [mem_insert, not_or] at hw2
        rcases mem_insert.1 hu with rfl | hu
        · rcases ub w hw1 e with rfl | rfl
          · exact absurd h1 hw2.2
          · exact absurd h2 hw2.2
        · have hwa : w ≠ a := by
            rintro rfl
            rcases ua u (hKS (hD hu)) e.symm with rfl | rfl
            · exact h3 hu
            · exact h4 hu
          have hwK : w ∈ K := comp_closed (hD hu) ((hW w).2 ⟨hw1, hwa, hw2.1⟩) e
          exact hcut u hu w (mem_sdiff.2 ⟨hwK, hw2.2⟩) e
    -- the final partition
    have final : ∃ X' Y', Conn G X' ∧ Conn G Y' ∧ Disjoint X' Y' ∧ X' ∪ Y' = K ∧
        (∃ x ∈ X', G.Adj a x) ∧ (∃ y ∈ Y', G.Adj a y) ∧ Tch G X' Y' ∧
        (∃ x ∈ X', G.Adj b x) ∧ ∃ y ∈ Y', G.Adj b y := by
      by_cases c1 : b₁ ∈ X
      · by_cases c2 : b₂ ∈ X
        · obtain ⟨X', Y', n1, n2, n3, n4, n5, n6, n7, n8⟩ := shift nb' _ X Y rfl hXc hYc hdXY htXY
            a₁X c1 c2 (by rw [hXY]; exact fun v hv => dK v (mem_sdiff.1 hv).1 a₁ a₁K ea₁)
            (by
              rw [hXY]
              exact fun D hD h1 h2 h3 => brK D (hD.trans sdiff_subset) h1 h2 a (fun _ _ _ => trivial)
                h3 fun h => (mem_sdiff.1 (hD h)).2 a₂Y)
          refine ⟨X', Y', n1, n2, n3, n4.trans hXY, ⟨a₁, n6, ea₁⟩, ⟨a₂, n5 a₂Y, ea₂⟩, n7, ?_⟩
          rcases n8 with ⟨h, h'⟩ | ⟨h, h'⟩
          · exact ⟨⟨b₁, h, eb₁⟩, ⟨b₂, h', eb₂⟩⟩
          · exact ⟨⟨b₂, h, eb₂⟩, ⟨b₁, h', eb₁⟩⟩
        · have : b₂ ∈ Y := by by_contra h; exact c2 (mem_sdiff.2 ⟨hb12.2, h⟩)
          exact ⟨X, Y, hXc, hYc, hdXY, hXY, ⟨a₁, a₁X, ea₁⟩, ⟨a₂, a₂Y, ea₂⟩, htXY, ⟨b₁, c1, eb₁⟩,
            ⟨b₂, this, eb₂⟩⟩
      · have d1 : b₁ ∈ Y := by by_contra h; exact c1 (mem_sdiff.2 ⟨hb12.1, h⟩)
        by_cases c2 : b₂ ∈ X
        · exact ⟨X, Y, hXc, hYc, hdXY, hXY, ⟨a₁, a₁X, ea₁⟩, ⟨a₂, a₂Y, ea₂⟩, htXY, ⟨b₂, c2, eb₂⟩,
            ⟨b₁, d1, eb₁⟩⟩
        · have d2 : b₂ ∈ Y := by by_contra h; exact c2 (mem_sdiff.2 ⟨hb12.2, h⟩)
          have hYX : Y ∪ X = K := by rw [union_comm]; exact hXY
          obtain ⟨X', Y', n1, n2, n3, n4, n5, n6, n7, n8⟩ := shift nb' _ Y X rfl hYc hXc hdXY.symm
            htXY.symm a₂Y d1 d2 (by rw [hYX]; exact fun v hv => dK v (hYK hv) a₂ hc ea₂)
            (by
              rw [hYX]
              exact fun D hD h1 h2 h3 => brK D (hD.trans hYK) h1 h2 a (fun _ _ _ => trivial)
                (fun h => a₁Y (hD h)) h3)
          refine ⟨X', Y', n1, n2, n3, n4.trans hYX, ⟨a₂, n6, ea₂⟩, ⟨a₁, n5 a₁X, ea₁⟩, n7, ?_⟩
          rcases n8 with ⟨h, h'⟩ | ⟨h, h'⟩
          · exact ⟨⟨b₁, h, eb₁⟩, ⟨b₂, h', eb₂⟩⟩
          · exact ⟨⟨b₂, h, eb₂⟩, ⟨b₁, h', eb₁⟩⟩
    obtain ⟨X', Y', n1, n2, n3, n4, ⟨x, hx, ex⟩, ⟨y, hy, ey⟩, n5, ⟨x', hx', ex'⟩, ⟨y', hy', ey'⟩⟩ :=
      final
    have sX : X' ⊆ K := n4 ▸ subset_union_left
    have sY : Y' ⊆ K := n4 ▸ subset_union_right
    have outd : ∀ Z ⊆ K, Disjoint ({a} ∪ O) Z := by
      intro Z hZ
      rw [disjoint_left]
      intro v hv hv'
      rcases mem_union.1 hv with h | h
      · rw [mem_singleton.1 h] at hv'; exact aK (hZ hv')
      · exact (disjoint_left.1 hOS) h (hKS (hZ hv'))
    have ma : a ∈ {a} ∪ O := mem_union_left _ (mem_singleton_self a)
    have dbZ : ∀ Z ⊆ K, Disjoint {b} Z := fun Z hZ =>
      disjoint_singleton_left.2 fun h => bK (hZ h)
    refine k4_of (A := {a} ∪ O) (B := {b}) (C := X') (D := Y')
      (conn_union (conn_single a) hO ⟨a, mem_singleton_self a, oa, hoa, eoa.symm⟩) (conn_single b)
      n1 n2 ?_ (outd _ sX) (outd _ sY) (dbZ _ sX) (dbZ _ sY) n3
      ⟨ob, mem_union_right _ hob, b, mem_singleton_self b, eob⟩ ⟨a, ma, x, hx, ex⟩
      ⟨a, ma, y, hy, ey⟩ ⟨b, mem_singleton_self b, x', hx', ex'⟩
      ⟨b, mem_singleton_self b, y', hy', ey'⟩ n5
    rw [disjoint_singleton_right, mem_union, not_or, mem_singleton]
    exact ⟨hab.symm, fun h => (disjoint_left.1 hOS) h hb⟩
  -- two components, each with one neighbour of `a` and one of `b`
  have hc' : ∀ v, v ∈ comp G W a₁ → v ∈ comp G W a₂ → False := by
    intro v h1 h2
    exact hc (mem_comp.2 ⟨a₂W, (mem_comp.1 h1).2.trans (mem_comp.1 h2).2.symm⟩)
  have a₁2 : a₁ ∉ comp G W a₂ := hc' a₁ (mem_comp.2 ⟨a₁W, .rfl'⟩)
  -- choose names so that `x` lies in the first and `y` in the second component
  have names : ∃ x y, x ∈ comp G W a₁ ∧ y ∈ comp G W a₂ ∧ G.Adj b x ∧ G.Adj b y ∧
      ∀ v ∈ S, G.Adj b v → v = x ∨ v = y := by
    rcases m1 with h | h
    · rcases m2 with h' | h'
      · exact (hc' _ h h').elim
      · exact ⟨b₁, b₂, h, h', eb₁, eb₂, ub⟩
    · rcases m2 with h' | h'
      · exact ⟨b₂, b₁, h, h', eb₂, eb₁, fun v hv e => (ub v hv e).symm⟩
      · exact (hc' _ h h').elim
  obtain ⟨x, y, hx, hy, ex, ey, uxy⟩ := names
  have cover : W = comp G W a₁ ∪ comp G W a₂ := by
    ext v
    refine ⟨fun hv => ?_, fun hv => ?_⟩
    · rcases (hS.2 v (WS hv) a ha).exit hv with h1 | ⟨u, h1, w, h2, h3, h4, h5⟩
      · exact absurd h1.1 aW
      · have hu : u ∈ comp G W a₁ ∨ u ∈ comp G W a₂ := by
          by_cases hwa : w = a
          · subst hwa
            rcases ua u (WS h1) h4.symm with rfl | rfl
            · exact Or.inl (mem_comp.2 ⟨a₁W, .rfl'⟩)
            · exact Or.inr (mem_comp.2 ⟨a₂W, .rfl'⟩)
          · by_cases hwb : w = b
            · subst hwb
              rcases uxy u (WS h1) h4.symm with rfl | rfl
              · exact Or.inl hx
              · exact Or.inr hy
            · exact absurd ((hW w).2 ⟨h2, hwa, hwb⟩) h3
        rcases hu with hu | hu
        · exact mem_union_left _ (mem_comp.2 ⟨hv, (mem_comp.1 hu).2.trans h5.symm⟩)
        · exact mem_union_right _ (mem_comp.2 ⟨hv, (mem_comp.1 hu).2.trans h5.symm⟩)
    · rcases mem_union.1 hv with h | h <;> exact comp_sub h
  have s1 : comp G W a₁ ⊆ W := comp_sub
  have s2 : comp G W a₂ ⊆ W := comp_sub
  refine ⟨comp G W a₁, comp G W a₂, by rw [← cover]; exact SW, fun h => aW (s1 h),
    fun h => aW (s2 h), fun h => bW (s1 h), fun h => bW (s2 h), fun u hu w hw => ⟨?_, fun e => ?_⟩,
    ⟨conn_comp a₁W, a₁, mem_comp.2 ⟨a₁W, .rfl'⟩, x, hx, fun v hv => ⟨fun e => ?_, fun h => h ▸ ea₁⟩,
      fun v hv => ⟨fun e => ?_, fun h => h ▸ ex⟩⟩,
    Or.inr ⟨eab, conn_comp a₂W, a₂, mem_comp.2 ⟨a₂W, .rfl'⟩, y, hy,
      fun v hv => ⟨fun e => ?_, fun h => h ▸ ea₂⟩, fun v hv => ⟨fun e => ?_, fun h => h ▸ ey⟩⟩⟩
  · rintro rfl; exact hc' _ hu hw
  · exact hc' w (comp_closed hu (s2 hw) e) hw
  · rcases ua v (WS (s1 hv)) e with h | h
    · exact h
    · exact absurd (h ▸ hv) hc
  · rcases uxy v (WS (s1 hv)) e with h | h
    · exact h
    · exact (hc' y (h ▸ hv) hy).elim
  · rcases ua v (WS (s2 hv)) e with h | h
    · exact absurd (h ▸ hv) a₁2
    · exact h
  · rcases uxy v (WS (s2 hv)) e with h | h
    · exact (hc' x hx (h ▸ hv)).elim
    · exact h

/-! #### Pieces of links are links -/

theorem Apart.symm {S₁ S₂ : Finset V} (h : Apart G S₁ S₂) : Apart G S₂ S₁ :=
  fun a ha b hb => ⟨(h b hb a ha).1.symm, fun e => (h b hb a ha).2 e.symm⟩

theorem nb_in1 {S S' : Finset V} (h : S' ⊆ S) {z x : V} (hz : z ∈ S) (hz' : z ∉ S')
    (e : G.Adj z x) (v : V) : nb G S' v + one (v = x) ≤ nb G S v := by
  by_cases hv : v = x
  · subst hv; rw [one_pos (p := v = v) rfl]; exact nb_add h hz hz' e.symm
  · rw [one_neg hv]; exact nb_mono h v

theorem nb_in2 {S S' : Finset V} (h : S' ⊆ S) {z x y : V} (hz : z ∈ S) (hz' : z ∉ S')
    (e : G.Adj z x) (e' : G.Adj z y) (hxy : x ≠ y) (v : V) :
    nb G S' v + one (v = x) + one (v = y) ≤ nb G S v := by
  by_cases hv : v = x
  · rw [one_neg (p := v = y) (fun h => hxy (hv.symm.trans h))]; exact nb_in1 h hz hz' e v
  · rw [one_neg hv]; exact nb_in1 h hz hz' e' v

theorem lk_left {S₁ S₂ : Finset V} {a b q z : V} (h : Lk G (S₁ ∪ S₂) a b) (hd : Disjoint S₁ S₂)
    (ha : a ∈ S₁) (hb : b ∈ S₂) (hq : q ∈ S₁) (hz : z ∈ S₂) (e : G.Adj q z) (h₁ : Conn G S₁)
    (h₂ : Conn G S₂) : Lk G S₁ a q := by
  obtain ⟨O, hO, hOS, ⟨oa, hoa, eoa⟩, ⟨ob, hob, eob⟩⟩ := h.out
  refine ⟨ha, hq, h₁, fun v hv => ?_, O ∪ S₂, conn_union hO h₂ ⟨ob, hob, b, hb, eob⟩, ?_,
    ⟨oa, mem_union_left _ hoa, eoa⟩, ⟨z, mem_union_right _ hz, e.symm⟩⟩
  · have := h.deg v (mem_union_left _ hv)
    have := nb_in1 (S := S₁ ∪ S₂) subset_union_left (mem_union_right _ hz)
      (fun h => (disjoint_left.1 hd) h hz) e.symm v
    omega
  · rw [disjoint_union_left]
    exact ⟨hOS.mono_right subset_union_left, hd.symm⟩

theorem Lk.symm {S : Finset V} {a b : V} (h : Lk G S a b) : Lk G S b a := by
  obtain ⟨O, hO, hOS, h1, h2⟩ := h.out
  exact ⟨h.hb, h.ha, h.conn, fun v hv => by have := h.deg v hv; omega, O, hO, hOS, h2, h1⟩

theorem lk_right {S₁ S₂ : Finset V} {a b q z : V} (h : Lk G (S₁ ∪ S₂) a b) (hd : Disjoint S₁ S₂)
    (ha : a ∈ S₁) (hb : b ∈ S₂) (hq : q ∈ S₁) (hz : z ∈ S₂) (e : G.Adj q z) (h₁ : Conn G S₁)
    (h₂ : Conn G S₂) : Lk G S₂ z b := by
  rw [union_comm] at h
  exact (lk_left h.symm hd.symm hb ha hz hq e.symm h₂ h₁).symm

theorem lk_side {S T : Finset V} {a b x y : V} (h : Lk G S a b) (hab : a ≠ b) (hT : T ⊆ S)
    (ha : a ∉ T) (hb : b ∉ T) (hc : Conn G T) (hx : x ∈ T) (hy : y ∈ T) (ex : G.Adj a x)
    (ey : G.Adj b y) : Lk G T x y := by
  obtain ⟨O, hO, hOS, ⟨oa, hoa, eoa⟩, ⟨ob, hob, eob⟩⟩ := h.out
  refine ⟨hx, hy, hc, fun v hv => ?_, (O ∪ {a}) ∪ {b},
    conn_union (conn_union hO (conn_single a) ⟨oa, hoa, a, mem_singleton_self a, eoa⟩)
      (conn_single b) ⟨ob, mem_union_left _ hob, b, mem_singleton_self b, eob⟩, ?_,
    ⟨a, mem_union_left _ (mem_union_right _ (mem_singleton_self a)), ex⟩,
    ⟨b, mem_union_right _ (mem_singleton_self b), ey⟩⟩
  · have h0 := h.deg v (hT hv)
    have h1 := nb_in1 (S := insert a T) (subset_insert a T) (mem_insert_self _ _) ha ex v
    have h2 := nb_in1 (S := S) (insert_subset h.ha hT) h.hb
      (by rw [mem_insert, not_or]; exact ⟨hab.symm, hb⟩) ey v
    omega
  · rw [disjoint_union_left, disjoint_union_left]
    exact ⟨⟨hOS.mono_right hT, disjoint_singleton_left.2 ha⟩, disjoint_singleton_left.2 hb⟩

/-- An arm at `y`: nothing, or a connected piece joined to `y` by one edge. -/
def ArmS (G : SimpleGraph V) (y : V) (S : Finset V) : Prop :=
  S = ∅ ∨ Conn G S ∧ ∃ z ∈ S, ∀ v ∈ S, (G.Adj y v ↔ v = z)

theorem reachN {S : Finset V} {y v : V} (hS : Conn G S) (hy : y ∈ S) (hv : v ∈ S.erase y) :
    ∃ u ∈ S.erase y, G.Adj y u ∧ Rch G (S.erase y) v u := by
  rcases (hS.2 v (mem_erase.1 hv).2 y hy).exit hv with h1 | ⟨u, h1, w, h2, h3, h4, h5⟩
  · exact absurd h1.1 (notMem_erase _ _)
  · have : w = y := by by_contra h; exact h3 (mem_erase.2 ⟨h, h2⟩)
    subst this
    exact ⟨u, h1, h4.symm, h5⟩

theorem arm_one {S : Finset V} {y : V} (hS : Conn G S) (hy : y ∈ S)
    (h : ∀ u ∈ S, ∀ w ∈ S, G.Adj y u → G.Adj y w → u = w) : ArmS G y (S.erase y) := by
  rcases (S.erase y).eq_empty_or_nonempty with h1 | ⟨v, hv⟩
  · exact Or.inl h1
  · obtain ⟨u, hu, e, _⟩ := reachN hS hy hv
    refine Or.inr ⟨conn_root hu fun x hx => ?_, u, hu, fun x hx => ⟨fun e' => ?_, fun h => h ▸ e⟩⟩
    · obtain ⟨u', hu', e', r⟩ := reachN hS hy hx
      rwa [h u' (mem_erase.1 hu').2 u (mem_erase.1 hu).2 e' e] at r
    · exact h x (mem_erase.1 hx).2 u (mem_erase.1 hu).2 e' e

/-- A connected set with a root of degree at most two consists of the root and two arms, or of the
root and a link between its two neighbours. -/
theorem root_decomp {S : Finset V} {y : V} (hS : Conn G S) (hy : y ∈ S) (hd : nb G S y ≤ 2)
    (h3 : ∀ v ∈ S, nb G S v ≤ 3) :
    (∃ S₁ S₂, S = insert y (S₁ ∪ S₂) ∧ y ∉ S₁ ∧ y ∉ S₂ ∧ Apart G S₁ S₂ ∧ ArmS G y S₁ ∧
      ArmS G y S₂) ∨
    ∃ x x', x ≠ x' ∧ Lk G (S.erase y) x x' ∧ ∀ v ∈ S.erase y, (G.Adj y v ↔ v = x ∨ v = x') := by
  have hyR : y ∉ S.erase y := notMem_erase y S
  by_cases h : ∀ u ∈ S, ∀ w ∈ S, G.Adj y u → G.Adj y w → u = w
  · refine Or.inl ⟨S.erase y, ∅, by rw [union_empty, insert_erase hy], hyR, notMem_empty _,
      fun _ _ _ h => absurd h (notMem_empty _), arm_one hS hy h, Or.inl rfl⟩
  push Not at h
  obtain ⟨x, hx, x', hx', e, e', hne⟩ := h
  have u := nb_two hd hx hx' e e' hne
  have hxR : x ∈ S.erase y := mem_erase.2 ⟨e.ne', hx⟩
  have hxR' : x' ∈ S.erase y := mem_erase.2 ⟨e'.ne', hx'⟩
  by_cases hr : Rch G (S.erase y) x x'
  · refine Or.inr ⟨x, x', hne, ⟨hxR, hxR', conn_root hxR fun v hv => ?_, fun v hv => ?_, {y},
      conn_single y, disjoint_singleton_left.2 hyR, ⟨y, mem_singleton_self y, e⟩,
      ⟨y, mem_singleton_self y, e'⟩⟩, fun v hv => ⟨u v (mem_erase.1 hv).2, ?_⟩⟩
    · obtain ⟨w, hw, ew, r⟩ := reachN hS hy hv
      rcases u w (mem_erase.1 hw).2 ew with rfl | rfl
      · exact r
      · exact r.trans hr.symm
    · have := h3 v (mem_erase.1 hv).2
      have := nb_in2 (erase_subset y S) hy hyR e e' hne v
      omega
    · rintro (rfl | rfl) <;> assumption
  · have no : ∀ v, v ∈ comp G (S.erase y) x → v ∈ comp G (S.erase y) x' → False := fun v h1 h2 =>
      hr ((mem_comp.1 h1).2.trans (mem_comp.1 h2).2.symm)
    have mx : x ∈ comp G (S.erase y) x := mem_comp.2 ⟨hxR, .rfl'⟩
    have mx' : x' ∈ comp G (S.erase y) x' := mem_comp.2 ⟨hxR', .rfl'⟩
    have cover : S.erase y = comp G (S.erase y) x ∪ comp G (S.erase y) x' := by
      ext v
      refine ⟨fun hv => ?_, fun hv => ?_⟩
      · obtain ⟨w, hw, ew, r⟩ := reachN hS hy hv
        rcases u w (mem_erase.1 hw).2 ew with rfl | rfl
        · exact mem_union_left _ (mem_comp.2 ⟨hv, r.symm⟩)
        · exact mem_union_right _ (mem_comp.2 ⟨hv, r.symm⟩)
      · rcases mem_union.1 hv with h | h <;> exact comp_sub h
    refine Or.inl ⟨_, _, by rw [← cover, insert_erase hy], fun h => hyR (comp_sub h),
      fun h => hyR (comp_sub h), fun v hv w hw => ⟨?_, fun e => ?_⟩,
      Or.inr ⟨conn_comp hxR, x, mx, fun v hv => ⟨fun ev => ?_, fun h => h ▸ e⟩⟩,
      Or.inr ⟨conn_comp hxR', x', mx', fun v hv => ⟨fun ev => ?_, fun h => h ▸ e'⟩⟩⟩
    · rintro rfl; exact no _ hv hw
    · exact no w (comp_closed hv (comp_sub hw) e) hw
    · rcases u v (mem_erase.1 (comp_sub hv)).2 ev with h | h
      · exact h
      · exact (no x' (h ▸ hv) mx').elim
    · rcases u v (mem_erase.1 (comp_sub hv)).2 ev with h | h
      · exact (no x mx (h ▸ hv)).elim
      · exact h

/-! #### Vertices of small degree -/

theorem one_le (p : Prop) : one p ≤ 1 := by unfold one; split_ifs <;> omega

theorem low_aux (hK4 : ¬ HasK4Minor G) (n : ℕ) : ∀ S : Finset V, S.card = n →
    (Conn G S → (∀ v ∈ S, nb G S v ≤ 3) → ∀ y ∈ S, nb G S y ≤ 2 →
      ∃ v ∈ S, nb G S v + one (v = y) ≤ 2) ∧
    ∀ a b, Lk G S a b → ∃ v ∈ S, nb G S v + one (v = a) + one (v = b) ≤ 2 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro S hn
  have small : ∀ T ⊆ S, ∀ y ∈ S, y ∉ T → T.card < n := fun T hT y hy hyT =>
    hn ▸ card_lt_card ((ssubset_iff_of_subset hT).2 ⟨y, hy, hyT⟩)
  -- a non-empty arm contains a vertex of small degree
  have arm : (∀ v ∈ S, nb G S v ≤ 3) → ∀ y ∈ S, ∀ T ⊆ S, y ∉ T → Conn G T →
      ∀ z ∈ T, (∀ v ∈ T, (G.Adj y v ↔ v = z)) → (∀ v ∈ T, ∀ w ∈ S, G.Adj v w → w = y ∨ w ∈ T) →
      ∃ v ∈ T, nb G S v ≤ 2 := by
    intro h3 y hy T hT hyT hc z hz hzT hcl
    have e : G.Adj y z := (hzT z hz).2 rfl
    have h4 : nb G T z ≤ 2 := by
      have := nb_add hT hy hyT e.symm
      have := h3 z (hT hz)
      omega
    obtain ⟨v, hv, h5⟩ := (ih _ (small T hT y hy hyT) T rfl).1 hc
      (fun v hv => (nb_mono hT v).trans (h3 v (hT hv))) z hz h4
    refine ⟨v, hv, ?_⟩
    have h6 := nb_le (G := G) (S := S) (S' := T) (v := v) (z₁ := y) (z₂ := y) (q₁ := z) (q₂ := y)
      (fun w hw e' => by
        rcases hcl v hv w hw e' with h | h
        · exact Or.inr (Or.inl ⟨h, (hzT v hv).1 (h ▸ e'.symm)⟩)
        · exact Or.inl h)
    rw [one_neg (p := v = y) (fun h => hyT (h ▸ hv))] at h6
    omega
  constructor
  · intro hS h3 y hy hd
    rcases root_decomp hS hy hd h3 with ⟨S₁, S₂, hSe, hy1, hy2, hap, ha1, ha2⟩ | ⟨x, x', _, hl, hu⟩
    · have key : ∀ T T' : Finset V, S = insert y (T ∪ T') → y ∉ T → Apart G T T' → ArmS G y T →
          T = ∅ ∨ ∃ v ∈ S, nb G S v + one (v = y) ≤ 2 := by
        intro T T' hSe hyT hap ha
        rcases ha with h | ⟨hc, z, hz, hzT⟩
        · exact Or.inl h
        · have hT : T ⊆ S := by
            rw [hSe]; exact subset_union_left.trans (subset_insert _ _)
          obtain ⟨v, hv, h5⟩ := arm h3 y hy T hT hyT hc z hz hzT (fun v hv w hw e => by
            rw [hSe] at hw
            rcases mem_insert.1 hw with h | h
            · exact Or.inl h
            · rcases mem_union.1 h with h | h
              · exact Or.inr h
              · exact absurd e (hap v hv w h).2)
          exact Or.inr ⟨v, hT hv, by rw [one_neg (p := v = y) fun h => hyT (h ▸ hv)]; exact h5⟩
      rcases key S₁ S₂ hSe hy1 hap ha1 with h1 | h1
      · rcases key S₂ S₁ (by rw [union_comm]; exact hSe) hy2 hap.symm ha2 with h2 | h2
        · refine ⟨y, hy, ?_⟩
          have : nb G S y = 0 := by
            rw [hSe, h1, h2]
            unfold nb
            rw [card_eq_zero, filter_eq_empty_iff]
            intro x hx
            simp only [union_empty, mem_insert, notMem_empty, or_false] at hx
            rw [hx]; exact G.irrefl
          have := one_le (y = y)
          omega
        · exact h2
      · exact h1
    · obtain ⟨v, hv, h5⟩ :=
        (ih _ (small _ (erase_subset y S) y hy (notMem_erase _ _)) _ rfl).2 x x' hl
      refine ⟨v, (mem_erase.1 hv).2, ?_⟩
      have h6 := nb_le (G := G) (S := S) (S' := S.erase y) (v := v) (z₁ := y) (z₂ := y) (q₁ := x)
        (q₂ := x') (fun w hw e => by
          by_cases h : w = y
          · subst h
            rcases (hu v hv).1 e.symm with h | h
            · exact Or.inr (Or.inl ⟨rfl, h⟩)
            · exact Or.inr (Or.inr ⟨rfl, h⟩)
          · exact Or.inl (mem_erase.2 ⟨h, hw⟩))
      rw [one_neg (p := v = y) (mem_erase.1 hv).1]
      omega
  · intro a b hl
    have h3 : ∀ v ∈ S, nb G S v ≤ 3 := fun v hv => by have := hl.deg v hv; omega
    by_cases hab : a = b
    · subst hab
      have h1 := hl.deg a hl.ha
      rw [one_pos (p := a = a) rfl] at h1
      have h2 : ∀ u ∈ S, ∀ w ∈ S, G.Adj a u → G.Adj a w → u = w := by
        intro u hu w hw e e'
        exact card_le_one.1 (by unfold nb at h1; omega) u (mem_filter.2 ⟨hu, e⟩) w
          (mem_filter.2 ⟨hw, e'⟩)
      rcases arm_one hl.conn hl.ha h2 with h | ⟨hc, z, hz, hzT⟩
      · refine ⟨a, hl.ha, ?_⟩
        have : nb G S a = 0 := by
          unfold nb
          rw [card_eq_zero, filter_eq_empty_iff]
          intro x hx e
          have : x ∈ S.erase a := mem_erase.2 ⟨e.ne', hx⟩
          rw [h] at this
          exact notMem_empty _ this
        rw [one_pos (p := a = a) rfl]
        omega
      · obtain ⟨v, hv, h5⟩ := arm h3 a hl.ha _ (erase_subset a S) (notMem_erase _ _) hc z hz hzT
          (fun v hv w hw e => by
            by_cases h : w = a
            · exact Or.inl h
            · exact Or.inr (mem_erase.2 ⟨h, hw⟩))
        refine ⟨v, (mem_erase.1 hv).2, ?_⟩
        rw [one_neg (p := v = a) (mem_erase.1 hv).1]
        omega
    · rcases decomp hK4 hl hab with ⟨S₁, S₂, q, z, rfl, hd, ha, hb, hq, hz, e, hu, hc1, hc2⟩ |
        ⟨S₁, S₂, hSe, ha1, ha2, hb1, hb2, hap, ⟨hc1, x, hx, y, hy, hx', hy'⟩, _⟩
      · obtain ⟨v, hv, h5⟩ := (ih _ (small S₁ subset_union_left b hl.hb
          fun h => (disjoint_left.1 hd) h hb) _ rfl).2 a q (lk_left hl hd ha hb hq hz e hc1 hc2)
        refine ⟨v, mem_union_left _ hv, ?_⟩
        have h6 := nb_le (G := G) (S := S₁ ∪ S₂) (S' := S₁) (v := v) (z₁ := z) (z₂ := z) (q₁ := q)
          (q₂ := b) (fun w hw e => by
            rcases mem_union.1 hw with h | h
            · exact Or.inl h
            · obtain ⟨h1, h2⟩ := hu v hv w h e
              exact Or.inr (Or.inl ⟨h2, h1⟩))
        rw [one_neg (p := v = b) (fun h => (disjoint_left.1 hd) (h ▸ hv) hb)] at h6 ⊢
        omega
      · have hT : S₁ ⊆ S := by
          rw [hSe]
          exact subset_union_left.trans ((subset_insert _ _).trans (subset_insert _ _))
        obtain ⟨v, hv, h5⟩ := (ih _ (small S₁ hT a hl.ha ha1) _ rfl).2 x y
          (lk_side hl hab hT ha1 hb1 hc1 hx hy ((hx' x hx).2 rfl) ((hy' y hy).2 rfl))
        refine ⟨v, hT hv, ?_⟩
        have h6 := nb_le (G := G) (S := S) (S' := S₁) (v := v) (z₁ := a) (z₂ := b) (q₁ := x)
          (q₂ := y) (fun w hw e => by
            rw [hSe] at hw
            rcases mem_insert.1 hw with h | hw
            · exact Or.inr (Or.inl ⟨h, (hx' v hv).1 (h ▸ e.symm)⟩)
            rcases mem_insert.1 hw with h | hw
            · exact Or.inr (Or.inr ⟨h, (hy' v hv).1 (h ▸ e.symm)⟩)
            rcases mem_union.1 hw with h | h
            · exact Or.inl h
            · exact absurd e (hap v hv w h).2)
        rw [one_neg (p := v = a) (fun h => ha1 (h ▸ hv)),
          one_neg (p := v = b) (fun h => hb1 (h ▸ hv))]
        omega

/-- A connected set of a graph without a `K₄` minor contains a vertex with at most two neighbours
in the set, if no vertex has more than three. -/
theorem low (hK4 : ¬ HasK4Minor G) {S : Finset V} (hS : Conn G S) (h3 : ∀ v ∈ S, nb G S v ≤ 3) :
    ∃ v ∈ S, nb G S v ≤ 2 := by
  obtain ⟨y, hy⟩ := hS.1
  by_cases h2 : nb G S y ≤ 2
  · exact ⟨y, hy, h2⟩
  have hyR : y ∉ S.erase y := notMem_erase y S
  obtain ⟨y₁, y₂, y₃, n12, n13, n23, hset⟩ :=
    card_eq_three.1 (show (S.filter (G.Adj y)).card = 3 from le_antisymm (h3 y hy) (by
      unfold nb at h2; omega))
  have mem : ∀ v, (v ∈ S ∧ G.Adj y v) ↔ (v = y₁ ∨ v = y₂ ∨ v = y₃) := by
    intro v
    have : v ∈ S.filter (G.Adj y) ↔ v ∈ ({y₁, y₂, y₃} : Finset V) := by rw [← hset]
    simpa only [mem_filter, mem_insert, mem_singleton] using this
  obtain ⟨m1, e1⟩ := (mem y₁).2 (Or.inl rfl)
  obtain ⟨m2, e2⟩ := (mem y₂).2 (Or.inr (Or.inl rfl))
  obtain ⟨m3, e3⟩ := (mem y₃).2 (Or.inr (Or.inr rfl))
  have r1 : y₁ ∈ S.erase y := mem_erase.2 ⟨e1.ne', m1⟩
  have r2 : y₂ ∈ S.erase y := mem_erase.2 ⟨e2.ne', m2⟩
  have r3 : y₃ ∈ S.erase y := mem_erase.2 ⟨e3.ne', m3⟩
  -- a component with only one neighbour of `y`
  have single : ∀ u ∈ S.erase y, G.Adj y u → (∀ v ∈ comp G (S.erase y) u, G.Adj y v → v = u) →
      ∃ v ∈ S, nb G S v ≤ 2 := by
    intro u hu eu hun
    have hT : comp G (S.erase y) u ⊆ S := comp_sub.trans (erase_subset _ _)
    have huT : u ∈ comp G (S.erase y) u := mem_comp.2 ⟨hu, .rfl'⟩
    have h4 : nb G (comp G (S.erase y) u) u ≤ 2 := by
      have := nb_add hT hy (fun h => hyR (comp_sub h)) eu.symm
      have := h3 u (hT huT)
      omega
    obtain ⟨v, hv, h5⟩ := (low_aux hK4 _ _ rfl).1 (conn_comp hu)
      (fun v hv => (nb_mono hT v).trans (h3 v (hT hv))) u huT h4
    refine ⟨v, hT hv, ?_⟩
    have h6 := nb_le (G := G) (S := S) (S' := comp G (S.erase y) u) (v := v) (z₁ := y) (z₂ := y)
      (q₁ := u) (q₂ := y) (fun w hw e => by
        by_cases h : w = y
        · subst h; exact Or.inr (Or.inl ⟨rfl, hun v hv e.symm⟩)
        · exact Or.inl (comp_closed hv (mem_erase.2 ⟨h, hw⟩) e))
    rw [one_neg (p := v = y) (fun h => hyR (comp_sub (h ▸ hv)))] at h6
    omega
  by_cases r12 : Rch G (S.erase y) y₁ y₂
  swap
  · by_cases r13 : Rch G (S.erase y) y₁ y₃
    · refine single y₂ r2 e2 fun v hv e => ?_
      rcases (mem v).1 ⟨(mem_erase.1 (comp_sub hv)).2, e⟩ with rfl | rfl | rfl
      · exact absurd (mem_comp.1 hv).2.symm r12
      · rfl
      · exact absurd (r13.trans (mem_comp.1 hv).2.symm) r12
    · refine single y₁ r1 e1 fun v hv e => ?_
      rcases (mem v).1 ⟨(mem_erase.1 (comp_sub hv)).2, e⟩ with rfl | rfl | rfl
      · rfl
      · exact absurd (mem_comp.1 hv).2 r12
      · exact absurd (mem_comp.1 hv).2 r13
  by_cases r13 : Rch G (S.erase y) y₁ y₃
  swap
  · refine single y₃ r3 e3 fun v hv e => ?_
    rcases (mem v).1 ⟨(mem_erase.1 (comp_sub hv)).2, e⟩ with rfl | rfl | rfl
    · exact absurd (mem_comp.1 hv).2.symm r13
    · exact absurd (r12.trans (mem_comp.1 hv).2.symm) r13
    · rfl
  -- all three neighbours in one component
  have hl : Lk G (S.erase y) y₁ y₂ := by
    refine ⟨r1, r2, conn_root r1 fun v hv => ?_, fun v hv => ?_, {y},
      conn_single y, disjoint_singleton_left.2 hyR, ⟨y, mem_singleton_self y, e1⟩,
      ⟨y, mem_singleton_self y, e2⟩⟩
    · obtain ⟨w, hw, ew, r⟩ := reachN hS hy hv
      rcases (mem w).1 ⟨(mem_erase.1 hw).2, ew⟩ with rfl | rfl | rfl
      · exact r
      · exact r.trans r12.symm
      · exact r.trans r13.symm
    · have := h3 v (mem_erase.1 hv).2
      have := nb_in2 (erase_subset y S) hy hyR e1 e2 n12 v
      omega
  rcases decomp hK4 hl n12 with ⟨S₁, S₂, q, z, hR, hd, ha, hb, hq, hz, e, hu, hc1, hc2⟩ |
    ⟨S₁, S₂, hSe, ha1, ha2, hb1, hb2, hap, hs1, hs2⟩
  · have hSu : ∀ w ∈ S, w = y ∨ w ∈ S₁ ∨ w ∈ S₂ := by
      intro w hw
      by_cases h : w = y
      · exact Or.inl h
      · right; rw [← mem_union, ← hR]; exact mem_erase.2 ⟨h, hw⟩
    have s1 : S₁ ⊆ S := (hR ▸ subset_union_left : S₁ ⊆ S.erase y).trans (erase_subset _ _)
    have s2 : S₂ ⊆ S := (hR ▸ subset_union_right : S₂ ⊆ S.erase y).trans (erase_subset _ _)
    have hl' := hl
    rw [hR] at hl'
    have h3' : y₃ ∈ S₁ ∨ y₃ ∈ S₂ := by rw [← mem_union, ← hR]; exact r3
    rcases h3' with h | h
    · obtain ⟨v, hv, h5⟩ := (low_aux hK4 _ _ rfl).2 z y₂ (lk_right hl' hd ha hb hq hz e hc1 hc2)
      refine ⟨v, s2 hv, ?_⟩
      have h6 := nb_le (G := G) (S := S) (S' := S₂) (v := v) (z₁ := q) (z₂ := y)
        (q₁ := z) (q₂ := y₂) (fun w hw e => by
          rcases hSu w hw with rfl | h' | h'
          · rcases (mem v).1 ⟨s2 hv, e.symm⟩ with rfl | rfl | rfl
            · exact absurd hv (disjoint_left.1 hd ha)
            · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
            · exact absurd hv (disjoint_left.1 hd h)
          · exact Or.inr (Or.inl (hu w h' v hv e.symm))
          · exact Or.inl h')
      omega
    · obtain ⟨v, hv, h5⟩ := (low_aux hK4 _ _ rfl).2 y₁ q (lk_left hl' hd ha hb hq hz e hc1 hc2)
      refine ⟨v, s1 hv, ?_⟩
      have h6 := nb_le (G := G) (S := S) (S' := S₁) (v := v) (z₁ := y) (z₂ := z)
        (q₁ := y₁) (q₂ := q) (fun w hw e => by
          rcases hSu w hw with rfl | h' | h'
          · rcases (mem v).1 ⟨s1 hv, e.symm⟩ with rfl | rfl | rfl
            · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
            · exact absurd hb (disjoint_left.1 hd hv)
            · exact absurd h (disjoint_left.1 hd hv)
          · exact Or.inl h'
          · exact Or.inr (Or.inr (hu v hv w h' e).symm))
      omega
  · exfalso
    -- `y₃` lies in one of the two sides
    have key : ∀ T T' : Finset V, S.erase y = insert y₁ (insert y₂ (T ∪ T')) → y₁ ∉ T → y₁ ∉ T' →
        y₂ ∉ T → Apart G T T' → Side G y₁ y₂ T → (T' = ∅ ∧ G.Adj y₁ y₂ ∨ Side G y₁ y₂ T') →
        y₃ ∈ T → False := by
      intro T T' hR hT1 hT1' hT2 hap ⟨hc, x, hx, x', hx', ux, ux'⟩ hs h3
      have hyT : y ∉ T := fun h => hyR (by
        rw [hR]; exact mem_insert_of_mem (mem_insert_of_mem (mem_union_left _ h)))
      have hyT' : y ∉ T' := fun h => hyR (by
        rw [hR]; exact mem_insert_of_mem (mem_insert_of_mem (mem_union_right _ h)))
      have hD : Conn G ({y₂} ∪ T') ∧ Tch G {y₁} ({y₂} ∪ T') := by
        rcases hs with ⟨rfl, h⟩ | ⟨hc', w, hw, w', hw', uw, uw'⟩
        · rw [union_empty]
          exact ⟨conn_single _, y₁, mem_singleton_self _, y₂, mem_singleton_self _, h⟩
        · exact ⟨conn_union (conn_single _) hc'
              ⟨y₂, mem_singleton_self _, w', hw', (uw' w' hw').2 rfl⟩,
            y₁, mem_singleton_self _, w, mem_union_right _ hw, (uw w hw).2 rfl⟩
      have m22 : y₂ ∈ {y₂} ∪ T' := mem_union_left _ (mem_singleton_self _)
      refine hK4 (k4_of (A := {y}) (B := {y₁}) (C := T) (D := {y₂} ∪ T') (conn_single y)
        (conn_single y₁) hc hD.1 (disjoint_singleton.2 e1.ne) (disjoint_singleton_left.2 hyT)
        (disjoint_singleton_left.2 ?_) (disjoint_singleton_left.2 hT1)
        (disjoint_singleton_left.2 ?_) (disjoint_union_right.2 ⟨disjoint_singleton_right.2 hT2,
          hap.disj⟩) ⟨y, mem_singleton_self _, y₁, mem_singleton_self _, e1⟩
        ⟨y, mem_singleton_self _, y₃, h3, e3⟩ ⟨y, mem_singleton_self _, y₂, m22, e2⟩
        ⟨y₁, mem_singleton_self _, x, hx, (ux x hx).2 rfl⟩ hD.2
        ⟨x', hx', y₂, m22, ((ux' x' hx').2 rfl).symm⟩)
      · rw [mem_union, not_or, mem_singleton]; exact ⟨e2.ne, hyT'⟩
      · rw [mem_union, not_or, mem_singleton]; exact ⟨n12, hT1'⟩
    have h3' : y₃ ∈ S₁ ∨ y₃ ∈ S₂ := by
      have := r3
      rw [hSe] at this
      rcases mem_insert.1 this with h | h
      · exact absurd h n13.symm
      rcases mem_insert.1 h with h | h
      · exact absurd h n23.symm
      · exact mem_union.1 h
    rcases h3' with h | h
    · exact key S₁ S₂ hSe ha1 ha2 hb1 hap hs1 (hs2.imp id And.right) h
    · rcases hs2 with h' | h'
      · rw [h'.1] at h; exact notMem_empty _ h
      · exact key S₂ S₁ (by rw [union_comm S₂]; exact hSe) ha2 ha1 hb2 hap.symm h'.2 (Or.inr hs1) h

/-! ### The main induction -/

theorem Lf_congr {S : Finset V} {α β α' β' : V → Prop} {d d' : Prop}
    (hα : ∀ v ∈ S, (α v ↔ α' v)) (hβ : ∀ v ∈ S, (β v ↔ β' v)) (hd : d ↔ d') :
    Lf G S α β d = Lf G S α' β' d' := by
  funext x
  rw [propext hd]
  exact Lset_congr hα hβ

theorem Af_congr {S : Finset V} {α α' : V → Prop} (hα : ∀ v ∈ S, (α v ↔ α' v)) :
    Af G S α = Af G S α' := by
  funext x
  unfold Af
  rw [Aset_congr hα]

theorem main_aux (hK4 : ¬ HasK4Minor G) (n : ℕ) : ∀ S : Finset V, S.card = n →
    (Conn G S → (∀ v ∈ S, nb G S v ≤ 3) → ∀ y ∈ S, nb G S y ≤ 2 → Sat attT (Af G S (· = y))) ∧
    ∀ a b, Lk G S a b → ∃ A ∈ linkA, (a ≠ b → A ∈ linkT) ∧
      Sat A (Lf G S (· = a) (· = b) False) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro S hn
  have small : ∀ T ⊆ S, ∀ y ∈ S, y ∉ T → T.card < n := fun T hT y hy hyT =>
    hn ▸ card_lt_card ((ssubset_iff_of_subset hT).2 ⟨y, hy, hyT⟩)
  have arm : (∀ v ∈ S, nb G S v ≤ 3) → ∀ y ∈ S, ∀ T ⊆ S, y ∉ T → ArmS G y T →
      ∃ A, (A = attT ∨ A = looseT) ∧ Sat A (Af G T (G.Adj y)) := by
    intro h3 y hy T hT hyT ha
    rcases ha with rfl | ⟨hc, z, hz, hzT⟩
    · exact ⟨looseT, Or.inr rfl, sat_loose (fun v hv => absurd hv (notMem_empty _)) good_empty⟩
    · have e : G.Adj y z := (hzT z hz).2 rfl
      have h4 : nb G T z ≤ 2 := by
        have := nb_add hT hy hyT e.symm
        have := h3 z (hT hz)
        omega
      refine ⟨attT, Or.inl rfl, ?_⟩
      rw [Af_congr hzT]
      exact (ih _ (small T hT y hy hyT) T rfl).1 hc
        (fun v hv => (nb_mono hT v).trans (h3 v (hT hv))) z hz h4
  constructor
  · intro hS h3 y hy hd
    rcases root_decomp hS hy hd h3 with ⟨S₁, S₂, hSe, hy1, hy2, hap, ha1, ha2⟩ |
      ⟨x, x', hne, hl, hu⟩
    · have s1 : S₁ ⊆ S := by rw [hSe]; exact subset_union_left.trans (subset_insert _ _)
      have s2 : S₂ ⊆ S := by rw [hSe]; exact subset_union_right.trans (subset_insert _ _)
      obtain ⟨A, hA, h1⟩ := arm h3 y hy S₁ s1 hy1 ha1
      obtain ⟨B, hB, h2⟩ := arm h3 y hy S₂ s2 hy2 ha2
      rw [hSe]
      exact sat_arms hy1 hy2 hap hA hB h1 h2
    · obtain ⟨A, _, hA, h1⟩ :=
        (ih _ (small _ (erase_subset y S) y hy (notMem_erase _ _)) _ rfl).2 x x' hl
      have := sat_close (notMem_erase y S) hl.ha hl.hb hne hu (hA hne) h1
      rwa [insert_erase hy] at this
  · intro a b hl
    have h3 : ∀ v ∈ S, nb G S v ≤ 3 := fun v hv => by have := hl.deg v hv; omega
    by_cases hab : a = b
    · subst hab
      have h1 := hl.deg a hl.ha
      rw [one_pos (p := a = a) rfl] at h1
      have h2 : ∀ u ∈ S, ∀ w ∈ S, G.Adj a u → G.Adj a w → u = w := by
        intro u hu w hw e e'
        exact card_le_one.1 (by unfold nb at h1; omega) u (mem_filter.2 ⟨hu, e⟩) w
          (mem_filter.2 ⟨hw, e'⟩)
      obtain ⟨A, hA, h4⟩ := arm h3 a hl.ha _ (erase_subset a S) (notMem_erase _ _)
        (arm_one hl.conn hl.ha h2)
      have := sat_base (notMem_erase a S) hA h4
      rw [insert_erase hl.ha] at this
      exact ⟨baseT, List.mem_cons_self, fun h => absurd rfl h, this⟩
    · suffices h : ∃ C ∈ linkT, Sat C (Lf G S (· = a) (· = b) False) by
        obtain ⟨C, hC, h⟩ := h
        exact ⟨C, List.mem_cons_of_mem _ hC, fun _ => hC, h⟩
      rcases decomp hK4 hl hab with ⟨S₁, S₂, q, z, rfl, hd, ha, hb, hq, hz, e, hu, hc1, hc2⟩ |
        ⟨S₁, S₂, hSe, ha1, ha2, hb1, hb2, hap, ⟨hc1, x, hx, y, hy, hx', hy'⟩, hs2⟩
      · obtain ⟨A, hA, _, h1⟩ := (ih _ (small S₁ subset_union_left b hl.hb
          fun h => (disjoint_left.1 hd) h hb) _ rfl).2 a q (lk_left hl hd ha hb hq hz e hc1 hc2)
        obtain ⟨B, hB, _, h2⟩ := (ih _ (small S₂ subset_union_right a hl.ha
          fun h => (disjoint_left.1 hd) ha h) _ rfl).2 z b (lk_right hl hd ha hb hq hz e hc1 hc2)
        exact sat_star hd hq hz e hu (fun v hv h => (disjoint_left.1 hd) ha (h ▸ hv))
          (fun v hv h => (disjoint_left.1 hd) (h ▸ hv) hb) hA hB h1 h2
      · have s1 : S₁ ⊆ S := by
          rw [hSe]
          exact subset_union_left.trans ((subset_insert _ _).trans (subset_insert _ _))
        have s2 : S₂ ⊆ S := by
          rw [hSe]
          exact subset_union_right.trans ((subset_insert _ _).trans (subset_insert _ _))
        obtain ⟨A, hA, _, h1⟩ := (ih _ (small S₁ s1 a hl.ha ha1) _ rfl).2 x y
          (lk_side hl hab s1 ha1 hb1 hc1 hx hy ((hx' x hx).2 rfl) ((hy' y hy).2 rfl))
        rw [← Lf_congr hx' hy' Iff.rfl] at h1
        have h2 : ∃ B ∈ edgeT :: linkA, Sat B (Lf G S₂ (G.Adj a) (G.Adj b) (G.Adj a b)) := by
          rcases hs2 with ⟨rfl, e⟩ | ⟨e, hc2, x, hx, y, hy, hx', hy'⟩
          · refine ⟨edgeT, List.mem_cons_self, ?_⟩
            rw [eq_true e]; exact sat_edge
          · obtain ⟨B, hB, _, h2⟩ := (ih _ (small S₂ s2 a hl.ha ha2) _ rfl).2 x y
              (lk_side hl hab s2 ha2 hb2 hc2 hx hy ((hx' x hx).2 rfl) ((hy' y hy).2 rfl))
            refine ⟨B, List.mem_cons_of_mem _ hB, ?_⟩
            rw [Lf_congr hx' hy' (iff_false_intro e)]; exact h2
        obtain ⟨B, hB, h2⟩ := h2
        rw [hSe]
        exact sat_para hab ha1 ha2 hb1 hb2 hap hA hB h1 h2

theorem good_union {S₁ S₂ : Finset V} (hs : Apart G S₁ S₂) (h₁ : Good G S₁) (h₂ : Good G S₂) :
    Good G (S₁ ∪ S₂) := by
  have e : T G (S₁ ∪ S₂) = sm 0 (T G S₁) (T G S₂) := by
    have lc : ∀ S : Finset V, ∀ c c' : V → Bool, (∀ v ∈ S, c' v = c v) → ∀ v ∈ S,
        like G S c' v = like G S c v := by
      intro S c c' hc v hv
      unfold like; rw [hc v hv]; exact hit_congr (fun _ _ => Iff.rfl) hc
    ext n
    constructor
    · rintro ⟨c, h, rfl⟩
      refine ⟨cnt S₁ c, ⟨c, fun v hv => ?_, rfl⟩, cnt S₂ c, ⟨c, fun v hv => ?_, rfl⟩,
        by rw [cnt_union hs.disj, zero_add]⟩
      · rw [← like_left hs c hv]; exact h v (mem_union_left _ hv)
      · rw [← like_right hs c hv]; exact h v (mem_union_right _ hv)
    · rintro ⟨_, ⟨c, h1, rfl⟩, _, ⟨c', h2, rfl⟩, rfl⟩
      let e : V → Bool := fun x => if x ∈ S₁ then c x else c' x
      have g1 : ∀ x ∈ S₁, e x = c x := fun x hx => by simp [e, hx]
      have g2 : ∀ x ∈ S₂, e x = c' x := fun x hx => by
        have : x ∉ S₁ := fun h => (hs x h x hx).1 rfl
        simp [e, this]
      refine ⟨e, fun v hv => ?_, by rw [cnt_union hs.disj, cnt_congr g1, cnt_congr g2, zero_add]⟩
      rcases mem_union.1 hv with hv | hv
      · rw [like_left hs e hv, lc S₁ c e g1 v hv]; exact h1 v hv
      · rw [like_right hs e hv, lc S₂ c' e g2 v hv]; exact h2 v hv
  unfold Good
  rw [e]
  obtain ⟨⟨a, ha⟩, o1⟩ := h₁
  obtain ⟨⟨b, hb⟩, o2⟩ := h₂
  exact ⟨⟨_, sm_mem ha hb⟩, oc_sm o1 o2⟩

theorem good_all (hK4 : ¬ HasK4Minor G) (n : ℕ) : ∀ S : Finset V, S.card = n →
    (∀ v ∈ S, nb G S v ≤ 3) → Good G S := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro S hn h3
  rcases S.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
  · exact good_empty
  have hc : Conn G (comp G S x) := conn_comp hx
  have h3' : ∀ T ⊆ S, ∀ v ∈ T, nb G T v ≤ 3 := fun T hT v hv => (nb_mono hT v).trans (h3 v (hT hv))
  obtain ⟨y, hy, h2⟩ := low hK4 hc (h3' _ comp_sub)
  have g1 : Good G (comp G S x) :=
    good_of_root hy ((main_aux hK4 _ _ rfl).1 hc (h3' _ comp_sub) y hy h2)
  have g2 : Good G (S \ comp G S x) := by
    refine ih _ ?_ _ rfl (h3' _ sdiff_subset)
    rw [← hn]
    exact card_lt_card ((ssubset_iff_of_subset sdiff_subset).2
      ⟨x, hx, fun h => (mem_sdiff.1 h).2 (mem_comp.2 ⟨hx, .rfl'⟩)⟩)
  have := good_union (G := G) (S₁ := comp G S x) (S₂ := S \ comp G S x)
    (fun a ha b hb => ⟨fun h => (mem_sdiff.1 hb).2 (h ▸ ha), fun e =>
      (mem_sdiff.1 hb).2 (comp_closed ha (mem_sdiff.1 hb).1 e)⟩) g1 g2
  rwa [union_sdiff_of_subset comp_sub] at this

theorem valid_like [Fintype V] (c : V → Bool) : Valid G c ↔ ∀ v ∈ univ, like G univ c v ≤ 1 := by
  rw [valid_iff]
  constructor
  · intro h v hv
    refine card_le_one.2 fun a ha b hb => ?_
    obtain ⟨h1, h2, h3⟩ := mem_filter.1 ha
    obtain ⟨h4, h5, h6⟩ := mem_filter.1 hb
    exact h v hv a h1 b h4 h2 h5 h3 h6
  · intro h v hv a ha b hb h1 h2 h3 h4
    exact card_le_one.1 (h v hv) a (mem_filter.2 ⟨ha, h1, h3⟩) b (mem_filter.2 ⟨hb, h2, h4⟩)

theorem spectrum_good [Fintype V] (hG : Subcubic G) (hK4 : ¬ HasK4Minor G) :
    (blackSpectrum G).Nonempty ∧ (blackSpectrum G).OrdConnected := by
  have e : blackSpectrum G = T G univ := by
    ext n
    simp only [blackSpectrum, T, Set.mem_ofPred_eq, valid_like, cnt]
  rw [e]
  refine good_all hK4 _ univ rfl fun v _ => ?_
  have h4 : (G.neighborSet v).ncard = nb G univ v := by
    unfold nb; rw [← Set.ncard_coe_finset]; congr 1; ext x; simp
  rw [← h4]; exact hG v

/-- **Main theorem.** Let `G` be a finite graph of maximum degree at most three without a `K₄`
minor (that is, every block is series-parallel; forests, cacti and outerplanar graphs are examples;
`G` need not be connected). Then the black spectrum of `G` is an interval: if valid colourings with
`a` and with `b` black vertices exist, then so does one for every number between `a` and `b`. -/
theorem k4MinorFree_interval [Fintype V] (hG : Subcubic G) (hK4 : ¬ HasK4Minor G) :
    (blackSpectrum G).OrdConnected := (spectrum_good hG hK4).2

/-- Such a graph has a valid colouring in which the numbers of black and white vertices differ by
at most one. -/
theorem k4MinorFree_balanced [Fintype V] (hG : Subcubic G) (hK4 : ¬ HasK4Minor G) :
    Fintype.card V / 2 ∈ blackSpectrum G := by
  obtain ⟨⟨m, c, hc, hm⟩, h2⟩ := spectrum_good hG hK4
  have h3 : (univ.filter (fun v => (!c v) = true)).card = Fintype.card V - m := by
    have := card_filter_add_card_filter_not (s := (univ : Finset V)) (fun v => c v = true)
    rw [hm, card_univ] at this
    have e : univ.filter (fun v => (!c v) = true) = univ.filter (fun v => ¬ c v = true) := by
      ext v; simp
    rw [e]; omega
  have h4 : Valid G (fun v => !c v) := by
    have : monoGraph G (fun v => !c v) = monoGraph G c := by
      ext u v; simp [monoGraph]
    unfold Valid
    rw [this]; exact hc
  have h5 : m ≤ Fintype.card V := by rw [← hm]; exact card_le_univ _
  have a1 : m ∈ blackSpectrum G := ⟨c, hc, hm⟩
  have a2 : Fintype.card V - m ∈ blackSpectrum G := ⟨_, h4, h3⟩
  rcases le_total m (Fintype.card V - m) with h | h
  · exact h2.out a1 a2 ⟨by omega, by omega⟩
  · exact h2.out a2 a1 ⟨by omega, by omega⟩

/-! ### Forests -/

omit G in
/-- Connected sets of vertices, seen from the whole graph without one edge that does not lie in the
set. -/
theorem reach_del {G : SimpleGraph V} {B : Set V} (hB : (G.induce B).Connected) {a b x y : V}
    (hab : ¬ (a ∈ B ∧ b ∈ B)) (hx : x ∈ B) (hy : y ∈ B) :
    (G.deleteEdges {s(a, b)}).Reachable x y := by
  obtain ⟨p⟩ := hB.preconnected ⟨x, hx⟩ ⟨y, hy⟩
  have key : ∀ u v : B, (G.induce B).Walk u v → (G.deleteEdges {s(a, b)}).Reachable u.1 v.1 := by
    intro u v p
    induction p with
    | nil => exact SimpleGraph.Reachable.refl _
    | @cons u v w e p ih =>
      refine SimpleGraph.Reachable.trans (SimpleGraph.Adj.reachable ?_) ih
      rw [SimpleGraph.deleteEdges_adj]
      refine ⟨e, fun h => ?_⟩
      rw [Set.mem_singleton_iff, Sym2.eq_iff] at h
      rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact hab ⟨h1 ▸ u.2, h2 ▸ v.2⟩
      · exact hab ⟨h2 ▸ v.2, h1 ▸ u.2⟩
  exact key _ _ p

/-- A forest has no `K₄` minor. -/
theorem not_hasK4Minor_of_isAcyclic (hG : G.IsAcyclic) : ¬ HasK4Minor G := by
  rintro ⟨B, hB, h⟩
  obtain ⟨d01, a, ha, b, hb, e⟩ := h 0 1 (by decide)
  obtain ⟨d12, b', hb', c, hc, e'⟩ := h 1 2 (by decide)
  obtain ⟨d02, a', ha', c', hc', e''⟩ := h 0 2 (by decide)
  have hbr := (SimpleGraph.isAcyclic_iff_forall_adj_isBridge.1 hG) e
  rw [SimpleGraph.isBridge_iff] at hbr
  have a1 : a ∉ B 1 := Set.disjoint_left.1 d01 ha
  have a2 : a ∉ B 2 := Set.disjoint_left.1 d02 ha
  have b0 : b ∉ B 0 := fun h => Set.disjoint_left.1 d01 h hb
  have b2 : b ∉ B 2 := Set.disjoint_left.1 d12 hb
  have edge : ∀ {u v : V}, G.Adj u v → v ∈ B 2 → (G.deleteEdges {s(a, b)}).Reachable u v := by
    intro u v e hv
    refine SimpleGraph.Adj.reachable ?_
    rw [SimpleGraph.deleteEdges_adj]
    refine ⟨e, fun h => ?_⟩
    rw [Set.mem_singleton_iff, Sym2.eq_iff] at h
    rcases h with ⟨_, h2⟩ | ⟨_, h2⟩
    · exact b2 (h2 ▸ hv)
    · exact a2 (h2 ▸ hv)
  apply hbr
  exact (reach_del (hB 0) (fun h => b0 h.2) ha ha').trans ((edge e'' hc').trans
    ((reach_del (hB 2) (fun h => a2 h.1) hc' hc).trans ((edge e' hc).symm.trans
      (reach_del (hB 1) (fun h => a1 h.1) hb' hb))))

/-- **Forests have no gaps.** The black spectrum of every finite forest of maximum degree at most
three is an interval. -/
theorem forest_interval [Fintype V] (hG : Subcubic G) (hA : G.IsAcyclic) :
    (blackSpectrum G).OrdConnected :=
  k4MinorFree_interval hG (not_hasK4Minor_of_isAcyclic hA)

end Links

end PmP05

#print axioms PmP05.k4MinorFree_interval
#print axioms PmP05.k4MinorFree_balanced
#print axioms PmP05.forest_interval
