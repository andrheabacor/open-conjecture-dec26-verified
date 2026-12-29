module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.IntervalCases

/-!
# Acyclic edge colouring by star extension

The colouring predicates follow Google DeepMind's formal-conjectures, revision
`d3dbc6f0a6e87ee69238d653b045db30ca5a6c63` (The Formal Conjectures Authors, 2026,
Apache 2.0, https://www.apache.org/licenses/LICENSE-2.0). The five private comparison
definitions use the upstream namespaces and bodies. The exported copies have local names.

The graph reduction and basic list routines are adapted from F2AcyclicEdgeClaude.
The checker and certificate format adapt the higher-degree work of F2cAcyclicD7Codex.
Here we optimize the old colouring together with its padding, prove a local exchange
rule, and add terminal certificates for that rule and exact row sizes.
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

namespace D30A5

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

@[expose] public section StarDefinitions

/-- Number of rows whose padded forbidden list contains a given colour. -/
noncomputable def freq (r : ℕ) (M : ℕ → ℕ → Prop) (x : ℕ) : ℕ := by
  classical
  exact ((Finset.range r).filter fun i => M i x).card

/-- Padded lists have exactly d colours. Conflicts represent alternating paths.
A saturated row cannot improve the balance by exchanging y for z. -/
structure Sys (r d k : ℕ) where
  M : ℕ → ℕ → Prop
  conf : ℕ → ℕ → ℕ → ℕ → Prop
  card : ∀ i < r, ∀ s : Finset ℕ, (∀ x ∈ s, x < k ∧ M i x) → s.card ≤ d
  full : ∀ i < r, ∃ L : Finset ℕ, L.card = d ∧ ∀ x ∈ L, x < k ∧ M i x
  symm : ∀ i j x y, conf i x j y → conf j y i x
  mem : ∀ i j x y, conf i x j y → M i y
  uniq : ∀ i j j' x y, conf i x j y → conf i x j' y → j = j'
  bal : ∀ i < r, ∀ y < k, ∀ z < k, ¬ M i z → ∀ X : Finset ℕ, X.card = d →
    (∀ x ∈ X, x < k ∧ x ≠ z ∧ ∃ j, conf i x j y) → freq r M y ≤ freq r M z + 1


/-- The star can be coloured without repeated colours and without conflicts. -/
def Sys.Sol {r d k : ℕ} (S : Sys r d k) : Prop :=
  ∃ f : ℕ → ℕ, (∀ i < r, f i < k ∧ ¬ S.M i (f i)) ∧
    ∀ i < r, ∀ j < r, i ≠ j → f i ≠ f j ∧ ¬ S.conf i (f i) j (f j)

/-- Every balanced system of r rows of size d on k colours has a conflict-free transversal. -/
def BalancedExt (r d k : ℕ) : Prop := ∀ S : Sys r d k, S.Sol

end StarDefinitions

section Star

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
def restr (G : SimpleGraph V) (S : Finset V) : SimpleGraph V where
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

/-- The padded lists contain every colour used at the corresponding neighbours.
Unused row indices also receive a full list. -/
def Fits {k : ℕ} (r : ℕ) (N : Finset V) (e : V → ℕ)
    (c : Fin k → SimpleGraph V) (L : ℕ → Finset ℕ) : Prop :=
  (∀ i, L i ⊆ Finset.range k ∧ (L i).card = r-1) ∧
    ∀ w ∈ N, ∀ a : Fin k, ∀ v, (c a).Adj w v → a.val ∈ L (e w)

/-- Sum of squared frequencies of colours in the padded lists. -/
noncomputable def energy (r k : ℕ) (L : ℕ → Finset ℕ) : ℕ :=
  ∑ x ∈ Finset.range k, freq r (fun i y => y ∈ L i) x ^ 2

/-- Exchange y for z at exactly one row. -/
def changeRow (L : ℕ → Finset ℕ) (i y z j : ℕ) : Finset ℕ :=
  if j = i then insert z ((L j).erase y) else L j

lemma energy_drop {r k i y z : ℕ} {L : ℕ → Finset ℕ} (hi : i < r) (hy : y < k) (hz : z < k)
    (hyL : y ∈ L i) (hzL : z ∉ L i)
    (hgap : freq r (fun j a => a ∈ L j) z + 1 < freq r (fun j a => a ∈ L j) y) :
    energy r k (changeRow L i y z) < energy r k L := by
  classical
  have hne : y ≠ z := by rintro rfl; exact hzL hyL
  let L' := changeRow L i y z
  let A (M : ℕ → Finset ℕ) (x : ℕ) := (Finset.range r).filter fun j => x ∈ M j
  have ef (M : ℕ → Finset ℕ) (x : ℕ) :
      freq r (fun i a => a ∈ M i) x = (A M x).card := by
    unfold freq
    congr 1
    ext i
    simp [A]
  have eqy : A L' y = (A L y).erase i := by
    ext j
    by_cases h : j = i <;> simp only [A, Finset.mem_erase, Finset.mem_filter] <;> simp [L',changeRow,h,hne]
  have eqz : A L' z = insert i (A L z) := by
    ext j
    by_cases h : j = i <;> simp only [A, Finset.mem_insert, Finset.mem_filter] <;> simp [L',changeRow,h,hi]
  have ey : (A L y).card = (A L' y).card + 1 := by
    rw [eqy, Finset.card_erase_add_one (show i ∈ A L y from
      Finset.mem_filter.2 ⟨Finset.mem_range.2 hi,hyL⟩)]
  have ez : (A L' z).card = (A L z).card + 1 := by
    rw [eqz, Finset.card_insert_of_notMem (by simp [A,hzL])]
  let U := ((Finset.range k).erase y).erase z
  have rest : (∑ x ∈ U, (A L' x).card ^ 2) = ∑ x ∈ U, (A L x).card ^ 2 := by
    apply Finset.sum_congr rfl
    intro x hx
    obtain ⟨hxz,hxy⟩ := Finset.mem_erase.1 hx
    have hxy' := (Finset.mem_erase.1 hxy).1
    have : A L' x = A L x := by
      ext j
      by_cases h : j = i <;> simp only [A, Finset.mem_filter] <;> simp [L',changeRow,h,hxz,hxy']
    rw [this]
  have split (M : ℕ → Finset ℕ) : energy r k M =
      (∑ x ∈ U, (A M x).card ^ 2) + (A M z).card ^ 2 + (A M y).card ^ 2 := by
    unfold U
    rw [Finset.sum_erase_add _ _ (Finset.mem_erase.2 ⟨hne.symm,Finset.mem_range.2 hz⟩),
      Finset.sum_erase_add _ _ (Finset.mem_range.2 hy)]
    simp only [energy, ef]
  change energy r k L' < _
  rw [split L',split L,rest,ey,ez]
  rw [ef, ef] at hgap
  rw [ey] at hgap
  simp only [sq, Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]
  omega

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

lemma padding {k r : ℕ} (hk : r-1 ≤ k) {H : SimpleGraph V} {c : Fin k → SimpleGraph V}
    (hc : IsEdgeColouring H c) (N : Finset V) (e : V → ℕ)
    (hinj : ∀ x ∈ N, ∀ y ∈ N, e x = e y → x = y)
    (hd : ∀ w ∈ N, ∃ B : Finset V, (∀ v, H.Adj w v → v ∈ B) ∧ B.card ≤ r-1) :
    ∃ L, Fits r N e c L := by
  classical
  let P := fun i x => ∃ w ∈ N, e w = i ∧ ∃ a : Fin k, a.val = x ∧ ∃ v, (c a).Adj w v
  let F := fun i => (Finset.range k).filter (P i)
  have h : ∀ i, (F i).card ≤ r-1 := by
    intro i
    by_cases he : ∃ w ∈ N, e w = i
    · obtain ⟨w, hw, rfl⟩ := he
      obtain ⟨B,hb,hc'⟩ := hd w hw
      refine (color_bound hc w B hb _ ?_).trans hc'
      intro x hx
      obtain ⟨v,hv,he,h⟩ := (Finset.mem_filter.1 hx).2
      rwa [hinj v hv w hw he] at h
    · have : F i = ∅ := by
        apply Finset.eq_empty_of_forall_notMem
        intro x hx
        obtain ⟨v,hv,he',_⟩ := (Finset.mem_filter.1 hx).2
        exact he ⟨v,hv,he'⟩
      simp [this]
  have ha (i : ℕ) := Finset.exists_subsuperset_card_eq (Finset.filter_subset (P i) (Finset.range k))
      (h i) (show r-1 ≤ (Finset.range k).card by simpa using hk)
  choose L h1 h2 h3 using ha
  refine ⟨L,fun i => ⟨h2 i,h3 i⟩,?_⟩
  intro w hw a v hv
  exact h1 (e w) (Finset.mem_filter.2 ⟨Finset.mem_range.2 a.2,w,hw,rfl,a,rfl,v,hv⟩)


/-- Recolour an edge to a colour free at both ends when the endpoints share no
other colour. In the graph with the edge removed, at least one end is isolated
in each relevant pair of classes. -/
lemma recolour {k : ℕ} {H : SimpleGraph V} {c : Fin k → SimpleGraph V}
    (hc : IsEdgeColouring H c) (ha : IsAcyclicEdgeColouring c)
    {w p : V} {y z : Fin k} (hwp : (c y).Adj w p)
    (hw : ∀ v, ¬ (c z).Adj w v) (hp : ∀ v, ¬ (c z).Adj p v)
    (hsep : ∀ b, b ≠ y → ∀ v, (c b).Adj w v → ∀ t, ¬ (c b).Adj p t) :
    ∃ c' : Fin k → SimpleGraph V, IsEdgeColouring H c' ∧ IsAcyclicEdgeColouring c' ∧
      ∀ a v t, (c' a).Adj v t →
        ((c a).Adj v t ∧ ¬ (edge w p).Adj v t) ∨ (a = z ∧ (edge w p).Adj v t) := by
  classical
  let D := fun a => c a \ edge w p
  let C := fun a => D a ⊔ if a = z then edge w p else ⊥
  have eq (a : Fin k) (v t : V) : (C a).Adj v t ↔
      ((c a).Adj v t ∧ ¬ (edge w p).Adj v t) ∨ (a = z ∧ (edge w p).Adj v t) := by
    by_cases e : a = z <;> simp [C,D,e,sdiff_adj]
    tauto
  have hd (a) : D a ≤ c a := fun _ _ h => h.1
  have he : edge w p ≤ c y := (edge_le_iff _).2 (.inr hwp)
  have hmove (v t b : V) (h : (edge w p).Adj v t) : ¬ (c z).Adj v b := by
    rw [edge_adj] at h
    rcases h.1 with ⟨rfl,_⟩ | ⟨rfl,_⟩
    · exact hw _
    · exact hp _
  have hac (b : Fin k) : (D z ⊔ D b ⊔ edge w p).IsAcyclic := by
    refine IsAcyclic.sup_edge_of_not_reachable ?_
      (IsAcyclic.anti (sup_le_sup (hd z) (hd b)) (ha.2 z b))
    intro hr
    have h1 : ∃ v, (D z ⊔ D b).Adj w v := by
      by_contra! h
      exact not_reachable_isolated h hwp.ne hr
    have h2 : ∃ v, (D z ⊔ D b).Adj p v := by
      by_contra! h
      exact not_reachable_isolated h hwp.ne.symm hr.symm
    obtain ⟨v, hv | hv⟩ := h1
    · exact hw _ (hd _ hv)
    obtain ⟨t, ht | ht⟩ := h2
    · exact hp _ (hd _ ht)
    by_cases e : b = y
    · subst b
      have ev := ha.1 _ _ _ _ hv.1 hwp
      subst v
      exact hv.2 ((edge_adj _ _ _ _).2 ⟨.inl ⟨rfl,rfl⟩,hwp.ne⟩)
    · exact hsep b e _ hv.1 _ ht.1
  refine ⟨C, ⟨?_,?_⟩, ⟨?_,?_⟩,fun a v t => (eq a v t).1⟩
  · ext v t
    rw [hc.1, iSup_adj, iSup_adj]
    constructor
    · rintro ⟨a,h⟩
      by_cases h' : (edge w p).Adj v t
      · exact ⟨z,(eq _ _ _).2 (.inr ⟨rfl,h'⟩)⟩
      · exact ⟨a,(eq _ _ _).2 (.inl ⟨h,h'⟩)⟩
    · rintro ⟨a,h⟩
      rcases (eq _ _ _).1 h with h | h
      · exact ⟨a,h.1⟩
      · exact ⟨y,he h.2⟩
  · intro a b hab
    rw [disjoint_iff]
    ext v t
    rw [bot_adj, iff_false]
    rintro ⟨h,g⟩
    rcases (eq _ _ _).1 h with h | h <;> rcases (eq _ _ _).1 g with g | g
    · have h0 : (c a ⊓ c b).Adj v t := ⟨h.1,g.1⟩
      rw [disjoint_iff.1 (hc.2 _ _ hab)] at h0
      exact h0
    · exact h.2 g.2
    · exact g.2 h.2
    · exact hab (h.1.trans g.1.symm)
  · intro a v t b h1 g1
    rcases (eq _ _ _).1 h1 with h | ⟨rfl,h⟩ <;> rcases (eq _ _ _).1 g1 with g | ⟨e,g⟩
    · exact ha.1 _ _ _ _ h.1 g.1
    · subst a; exact absurd h.1 (hmove _ _ _ g)
    · exact absurd g.1 (hmove _ _ _ h)
    · exact ha.1 _ _ _ _ (he h) (he g)
  · intro a b
    by_cases ea : a = z <;> by_cases eb : b = z
    · subst a; subst b; simpa [C] using hac z
    · subst a; simpa [C,eb,sup_right_comm] using hac b
    · subst b; rw [sup_comm]; simpa [C,ea,sup_right_comm] using hac a
    · simpa [C,ea,eb] using IsAcyclic.anti (sup_le_sup (hd a) (hd b)) (ha.2 a b)

/-- A two-colour path in the old colouring would close up through the new centre.
The endpoints must each miss their own proposed colour even after padding. -/
def badPath {k : ℕ} (N : Finset V) (e : V → ℕ) (c : Fin k → SimpleGraph V)
    (L : ℕ → Finset ℕ) (i x j y : ℕ) : Prop :=
  ∃ w ∈ N, ∃ w' ∈ N, e w = i ∧ e w' = j ∧ ∃ (hx : x < k) (hy : y < k),
    w ≠ w' ∧ x ∉ L i ∧ y ∉ L j ∧ (c ⟨x, hx⟩ ⊔ c ⟨y, hy⟩).Reachable w w'

lemma exchange_bound {r k : ℕ} (hr : 2 ≤ r) {H : SimpleGraph V} {N : Finset V} {e : V → ℕ}
    (hinj : ∀ x ∈ N, ∀ y ∈ N, e x = e y → x = y)
    (hd : ∀ w ∈ N, ∃ B : Finset V, (∀ v, H.Adj w v → v ∈ B) ∧ B.card ≤ r-1)
    (hd' : ∀ w, ∃ B : Finset V, (∀ v, H.Adj w v → v ∈ B) ∧ B.card ≤ r)
    {c : Fin k → SimpleGraph V} {L : ℕ → Finset ℕ}
    (hc : IsEdgeColouring H c) (ha : IsAcyclicEdgeColouring c) (hl : Fits r N e c L)
    (hmin : ∀ c' L', IsEdgeColouring H c' → IsAcyclicEdgeColouring c' →
      Fits r N e (k := k) c' L' → energy r k L ≤ energy r k L')
    (i : ℕ) (hi : i < r) (y : ℕ) (hy : y < k) (z : ℕ) (hz : z < k) (hn : z ∉ L i)
    (X : Finset ℕ) (hcard : X.card = r-1)
    (ht : ∀ x ∈ X, x < k ∧ x ≠ z ∧ ∃ j, badPath N e c L i x j y) :
    freq r (fun j a => a ∈ L j) y ≤ freq r (fun j a => a ∈ L j) z + 1 := by
  classical
  by_contra! hgap
  obtain ⟨x0,hx0⟩ := Finset.card_pos.1 (show 0 < X.card by omega)
  obtain ⟨_,_,_,w,hw,v,_,hew,_,hk0,_,hne,hm0,_,hr0⟩ := ht _ hx0
  have missing (a : Fin k) (hm : a.val ∉ L i) (t : V) (h : (c a).Adj w t) : False :=
    hm (hew ▸ hl.2 _ hw _ _ h)
  have hyw : ∃ p, (c ⟨y,hy⟩).Adj w p := by
    by_contra! h
    exact not_reachable_isolated (H := c ⟨x0,hk0⟩ ⊔ c ⟨y,hy⟩) (u := w) (fun t h' => h'.elim
      (missing ⟨x0,hk0⟩ hm0 t) (h t)) hne hr0
  obtain ⟨p, hwp⟩ := hyw
  have hyL : y ∈ L i := hew ▸ hl.2 _ hw _ _ hwp
  have hforce (x : ℕ) (hx : x ∈ X) :
      x ∉ L i ∧ ∃ a : Fin k, a.val = x ∧ ∃ t, (c a).Adj p t := by
    obtain ⟨_,_,j,w',hw',v',hv',hew',hev',hxk,_,hne',hm,hm',hp⟩ := ht _ hx
    have : w' = w := hinj _ hw' _ hw (hew'.trans hew.symm)
    subst w'
    refine ⟨hm,⟨x,hxk⟩,rfl,?_⟩
    by_contra! hp0
    have eq : p = v' := end_unique (ha.1 ⟨x,hxk⟩) (ha.1 ⟨y,hy⟩)
      (fun t _ h _ => missing _ hm t h) (fun t _ h _ => hp0 t h)
      (fun _ t _ h => hm' (hev' ▸ hl.2 _ hv' _ t h)) hwp.ne hne'
      ((show (c ⟨x,hxk⟩ ⊔ c ⟨y,hy⟩).Adj w p from Or.inr hwp).reachable) hp
    subst v'
    exact hm' (hev' ▸ hl.2 _ hv' _ _ hwp.symm)
  have hyX : y ∉ X := fun h => (hforce y h).1 hyL
  have hzX : z ∉ X := fun h => (ht z h).2.1 rfl
  let Y := insert y X
  have hY : Y.card = r := by
    rw [show Y = insert y X from rfl, Finset.card_insert_of_notMem hyX]; omega
  have seen (x) (hx : x ∈ Y) : ∃ a : Fin k, a.val = x ∧ ∃ t, (c a).Adj p t := by
    rcases Finset.mem_insert.1 hx with rfl | hx
    · exact ⟨⟨_,hy⟩,rfl,w,hwp.symm⟩
    · exact (hforce x hx).2
  have hpN : p ∉ N := by
    intro h
    obtain ⟨B,hb,hb'⟩ := hd p h
    have := color_bound hc p B hb Y seen
    omega
  have hpSeen (a : Fin k) (t) (h : (c a).Adj p t) : a.val ∈ Y := by
    by_contra hnot
    obtain ⟨B,hb,hb'⟩ := hd' p
    have hle := color_bound hc p B hb (insert a.val Y) (by
      intro x hx
      rcases Finset.mem_insert.1 hx with h' | h'
      · exact ⟨a,h'.symm,t,h⟩
      · exact seen _ h')
    rw [Finset.card_insert_of_notMem hnot] at hle
    omega
  have hzp (t) (h : (c ⟨z,hz⟩).Adj p t) : False := by
    rcases Finset.mem_insert.1 (hpSeen _ t h) with h' | h'
    · exact hn ((show z = y from h').symm ▸ hyL)
    · exact hzX h'
  have hsep (b : Fin k) (hb : b ≠ ⟨y,hy⟩) (v) (hv : (c b).Adj w v)
      (t) (h : (c b).Adj p t) : False := by
    rcases Finset.mem_insert.1 (hpSeen b t h) with h' | h'
    · exact hb (Fin.ext h')
    · exact missing b (hforce _ h').1 _ hv
  obtain ⟨c',hc',ha',hrel⟩ := recolour hc ha hwp (missing ⟨z,hz⟩ hn) hzp hsep
  apply Nat.not_le_of_gt (energy_drop hi hy hz hyL hn hgap)
  apply hmin c' _ hc' ha'
  constructor
  · intro j
    by_cases h : j = i
    · subst j
      simp only [changeRow, ite_true]
      refine ⟨Finset.insert_subset (Finset.mem_range.2 hz)
        ((Finset.erase_subset _ _).trans (hl.1 i).1), ?_⟩
      rw [Finset.card_insert_of_notMem (by simp [hn]), Finset.card_erase_add_one hyL,
        (hl.1 i).2]
    · simpa [changeRow,h] using hl.1 j
  · intro v hv a t hadj
    rcases hrel a v t hadj with ⟨h1,h2⟩ | ⟨eaz,h2⟩
    · have hmem := hl.2 _ hv _ _ h1
      by_cases h : e v = i
      · have : v = w := hinj _ hv _ hw (h.trans hew.symm)
        subst v
        rw [changeRow, ite_eq_left hew]
        refine Finset.mem_insert_of_mem (Finset.mem_erase.2 ⟨?_,hmem⟩)
        intro ha'
        have eq : a = ⟨y,hy⟩ := Fin.ext ha'
        subst a
        have et := ha.1 _ _ _ _ h1 hwp
        subst t
        exact h2 ((edge_adj _ _ _ _).2 ⟨.inl ⟨rfl,rfl⟩,hwp.ne⟩)
      · simpa [changeRow,h] using hmem
    · rw [edge_adj] at h2
      rcases h2.1 with ⟨rfl,_⟩ | ⟨rfl,_⟩
      · rw [changeRow,ite_eq_left hew,eaz]
        exact Finset.mem_insert_self _ _
      · exact (hpN hv).elim

/-- Extending an acyclic colouring over one new vertex. -/
lemma extend {r k : ℕ} (hr : BalancedExt r (r - 1) k) (hr2 : 2 ≤ r) (hk : r-1 ≤ k) [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hG : ∀ v, G.degree v ≤ r) (S : Finset V) (u : V) (hu : u ∉ S)
    (hS : AcyclicEdgeColourable (restr G S) k) :
    AcyclicEdgeColourable (restr G (insert u S)) k := by
  classical
  set N : Finset V := S.filter (fun w => G.Adj u w) with hN
  have huN : u ∉ N := fun h => hu (Finset.mem_filter.1 h).1
  have hNcard : N.card ≤ r := by
    refine le_trans (Finset.card_le_card ?_) (hG u)
    intro w hw
    rw [mem_neighborFinset]
    exact (Finset.mem_filter.1 hw).2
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
  have hd (w) (hw : w ∈ N) : ∃ B : Finset V,
      (∀ v, (restr G S).Adj w v → v ∈ B) ∧ B.card ≤ r-1 := by
    refine ⟨(G.neighborFinset w).erase u,?_,?_⟩
    · intro v hv
      exact Finset.mem_erase.2 ⟨fun e => hu (e ▸ hv.2.2), (mem_neighborFinset _ _ _).2 hv.1⟩
    · have hu' : u ∈ G.neighborFinset w := by
        rw [mem_neighborFinset]; exact (Finset.mem_filter.1 hw).2.symm
      rw [Finset.card_erase_of_mem hu',card_neighborFinset_eq_degree]
      exact Nat.sub_le_sub_right (hG w) 1
  have hd' (w) : ∃ B : Finset V, (∀ v, (restr G S).Adj w v → v ∈ B) ∧ B.card ≤ r := by
    exact ⟨G.neighborFinset w,fun v hv => (mem_neighborFinset _ _ _).2 hv.1,hG w⟩
  let Q : ℕ → Prop := fun n => ∃ (c : Fin k → SimpleGraph V) (L : ℕ → Finset ℕ),
    IsEdgeColouring (restr G S) c ∧ IsAcyclicEdgeColouring c ∧ Fits r N e c L ∧ energy r k L = n
  have hQ : ∃ n, Q n := by
    obtain ⟨c,hc,ha⟩ := hS
    obtain ⟨L,hL⟩ := padding hk hc N e hinj hd
    exact ⟨_,c,L,hc,ha,hL,rfl⟩
  obtain ⟨c,L,hc,ha,hL,hbest⟩ := Nat.find_spec hQ
  have hmin : ∀ c' L', IsEdgeColouring (restr G S) c' → IsAcyclicEdgeColouring c' →
      Fits r N e (k := k) c' L' → energy r k L ≤ energy r k L' := by
    intro c' L' hc' ha' hL'
    rw [hbest]
    exact Nat.find_min' hQ ⟨c',L',hc',ha',hL',rfl⟩
  have hcov := hc.1
  have hdis := hc.2
  have hprop := ha.1
  have hac := ha.2
  have hle : ∀ a, c a ≤ restr G S := fun a => hcov ▸ le_iSup c a
  have hiso : ∀ a z, ¬ (c a).Adj u z := fun a z h => hu (hle a h).2.1
  let T : Sys r (r - 1) k :=
    { M := fun i x => x ∈ L i
      conf := badPath N e c L
      card := by
        intro i _ s hs
        exact (Finset.card_le_card (show s ⊆ L i from fun x hx => (hs x hx).2)).trans
          (hL.1 i).2.le
      full := fun i _ => ⟨L i,(hL.1 i).2,fun _ h => ⟨Finset.mem_range.1 ((hL.1 i).1 h),h⟩⟩
      bal := exchange_bound hr2 hinj hd hd' hc ha hL hmin
      symm := by
        rintro i j x y ⟨w, hw, w', hw', h1, h2, hx, hy, h3, h4, h5, h6⟩
        exact ⟨w', hw', w, hw, h2, h1, hy, hx, h3.symm, h5, h4, by rw [sup_comm]; exact h6.symm⟩
      mem := by
        rintro i j x y ⟨w, hw, w', hw', h1, h2, hx, hy, h3, h4, h5, ⟨P⟩⟩
        cases P with
        | nil => exact absurd rfl h3
        | @cons _ z _ h _ =>
          rcases h with h | h
          · exact absurd (h1 ▸ hL.2 w hw _ _ h) h4
          · exact h1 ▸ hL.2 w hw _ _ h
      uniq := by
        rintro i j j' x y ⟨w, hw, v, hv, h1, h2, hx, hy, h3, h4, h5, h6⟩
          ⟨w', hw', v', hv', h1', h2', _, _, h3', _, h5', h6'⟩
        have : w' = w := hinj _ hw' _ hw (h1'.trans h1.symm)
        subst this
        have := end_unique (hprop ⟨x, hx⟩) (hprop ⟨y, hy⟩) (p := w') (q := v) (r := v')
          (fun z _ h _ => h4 (h1 ▸ hL.2 w' hw _ z h)) (fun _ z _ h => h5 (h2 ▸ hL.2 v hv _ z h))
          (fun _ z _ h => h5' (h2' ▸ hL.2 v' hv' _ z h)) h3 h3' h6 h6'
        rw [← h2, ← h2', this] }

  obtain ⟨f, hf1, hf2⟩ := hr T
  let g : V → ℕ := fun w => f (e w)
  have hgk : ∀ w ∈ N, g w < k := fun w hw => (hf1 _ (he w hw)).1
  have hginj : ∀ x ∈ N, ∀ y ∈ N, g x = g y → x = y := by
    intro x hx y hy hxy
    by_contra hne
    exact (hf2 _ (he x hx) _ (he y hy) (fun h => hne (hinj x hx y hy h))).1 hxy
  have hfree : ∀ (a : Fin k), ∀ w ∈ N, g w = a → ∀ z, ¬ (c a).Adj w z := by
    rintro a w hw hga z hz
    apply (hf1 _ (he w hw)).2
    change g w ∈ L (e w)
    rw [hga]
    exact hL.2 w hw a z hz
  have hstar_c : ∀ (a : Fin k) (x y z : V), (star u N huN g a).Adj x y → ¬ (c a).Adj x z := by
    rintro a x y z (⟨rfl, _, _⟩ | ⟨rfl, hx, hxa⟩) h
    · exact hiso _ _ h
    · exact hfree a x hx hxa z h
  refine ⟨fun a => c a ⊔ star u N huN g a, ⟨?_, ?_⟩, ?_, ?_⟩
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

/-- The reduction to the finite statement. -/
theorem colourable_of_balancedExt {r k : ℕ} (hr : BalancedExt r (r - 1) k) (hr2 : 2 ≤ r) (hk : r-1 ≤ k) [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : ∀ v, G.degree v ≤ r) :
    AcyclicEdgeColourable G k := by
  classical
  have key : ∀ S : Finset V, AcyclicEdgeColourable (restr G S) k := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      have h0 : restr G (∅ : Finset V) = ⊥ := by
        ext x y; simp [restr]
      refine ⟨fun _ => ⊥, ⟨by simp [h0], fun _ _ _ => disjoint_bot_left⟩, ?_, ?_⟩
      · intro _ _ _ _ h; exact absurd h (by simp)
      · intro _ _; simp
    | insert u S hu ih => exact extend hr hr2 hk G hG S u hu ih
  have h1 : restr G (Finset.univ : Finset V) = G := by
    ext x y; simp [restr]
  rw [← h1]; exact key _

end Star

section Checker

/-- Test bit `i` of `t` (written so that the kernel evaluates it with its built-in arithmetic). -/
def bit (i t : ℕ) : Bool := Nat.beq (Nat.mod (Nat.shiftRight t i) 2) 1

/-- Check a predicate on the first n natural numbers. -/
def allBelow (f : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | n + 1 => f n && allBelow f n

lemma allBelow_iff (f : ℕ → Bool) (n : ℕ) : allBelow f n = true ↔ ∀ i < n, f i = true := by
  induction n with
  | zero => simp [allBelow]
  | succ n ih =>
    simp only [allBelow, Bool.and_eq_true, ih]
    constructor
    · rintro ⟨h, h'⟩ i hi
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h1 | rfl
      · exact h' i h1
      · exact h
    · intro h
      exact ⟨h n (by omega), fun i hi => h i (by omega)⟩

/-- Read a list entry, returning zero past the end. -/
def nth : List ℕ → ℕ → ℕ
  | [], _ => 0
  | a :: _, 0 => a
  | _ :: l, n + 1 => nth l n

/-- Length of a list of natural numbers. -/
def len : List ℕ → ℕ
  | [] => 0
  | _ :: l => len l + 1

/-- Count entries passing the given test. -/
def cnt (f : ℕ → Bool) : List ℕ → ℕ
  | [] => 0
  | a :: l => cond (f a) (cnt f l + 1) (cnt f l)

lemma bit_eq (i t : ℕ) : bit i t = t.testBit i := by
  rw [Bool.eq_iff_iff, bit, Nat.beq_eq, Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_iff]
  show t >>> i % 2 = 1 ↔ _
  rw [Nat.shiftRight_eq_div_pow]

lemma cnt_eq (f : ℕ → Bool) (l : List ℕ) : cnt f l = l.countP f := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [cnt, ih, List.countP_cons]; cases f a <;> simp

lemma len_eq (l : List ℕ) : len l = l.length := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [len, ih]

/-! ## Partial colour types and the remaining incidence budget

Each element of a prefix is the bit mask of a colour, the least significant bit for row 0.
A prefix is *exact* during the case split. For terminal witnesses it is enough to know
an upper bound on each mask. In particular extra colours may be selected by counting.
-/

variable {r d k : ℕ}

/-- Assign distinct colours to masks that cover their actual incidences. -/
structure Placement (S : Sys r d k) (p : List ℕ) (f : ℕ → ℕ) : Prop where
  lt : ∀ j < len p, f j < k
  inj : ∀ j < len p, ∀ l < len p, f j = f l → j = l
  cover : ∀ j < len p, ∀ i < r, S.M i (f j) → bit i (nth p j) = true

/-- A placement where each mask lists precisely the rows using its colour. -/
structure Exact (S : Sys r d k) (p : List ℕ) (f : ℕ → ℕ) : Prop extends Placement S p f where
  sound : ∀ j < len p, ∀ i < r, bit i (nth p j) = true → S.M i (f j)

/-- Every balanced system realizing the exact prefix admits a solution. -/
def Closed (r d k : ℕ) (p : List ℕ) : Prop :=
  ∀ (S : Sys r d k) (f : ℕ → ℕ), Exact S p f → S.Sol

variable {S : Sys r d k} {p : List ℕ} {f : ℕ → ℕ}

/-- Colours already used as columns of the prefix. -/
def placed (p : List ℕ) (f : ℕ → ℕ) : Finset ℕ := (Finset.range (len p)).image f

/-- Palette colours outside the assigned prefix. -/
def fresh (k : ℕ) (p : List ℕ) (f : ℕ → ℕ) : Finset ℕ := Finset.range k \ placed p f

lemma placed_subset (hf : Placement S p f) : placed p f ⊆ Finset.range k := by
  intro x hx
  obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hx
  exact Finset.mem_range.2 (hf.lt _ (Finset.mem_range.1 hj))

lemma placed_card (hf : Placement S p f) : (placed p f).card = len p := by
  rw [placed, Finset.card_image_of_injOn, Finset.card_range]
  intro j hj l hl he
  exact hf.inj _ (Finset.mem_range.1 hj) _ (Finset.mem_range.1 hl) he

lemma fresh_card (hf : Placement S p f) : (fresh k p f).card = k - len p := by
  rw [fresh, Finset.card_sdiff_of_subset (placed_subset hf), placed_card hf, Finset.card_range]

lemma mem_fresh {x : ℕ} :
    x ∈ fresh k p f ↔ x < k ∧ ∀ j < len p, f j ≠ x := by
  simp [fresh, placed]

lemma cnt_sum (b : ℕ → Bool) (p : List ℕ) :
    cnt b p = ∑ j ∈ Finset.range (len p), (b (nth p j)).toNat := by
  induction p with
  | nil => simp [cnt, len]
  | cons x p ih =>
    rw [len, Finset.sum_range_succ', cnt, ih]
    simp only [nth]
    cases b x <;> rfl

open scoped Classical in
lemma budget (hf : Exact S p f) {i : ℕ} (hi : i < r) :
    (∑ x ∈ fresh k p f, if S.M i x then 1 else 0) ≤ d - cnt (bit i) p := by
  classical
  have hcard := S.card i hi ((Finset.range k).filter (S.M i)) (by
    intro x hx
    exact ⟨Finset.mem_range.1 (Finset.mem_filter.1 hx).1, (Finset.mem_filter.1 hx).2⟩)
  have hsum : (∑ x ∈ Finset.range k, if S.M i x then 1 else 0) ≤ d := by
    simpa only [Finset.sum_boole, Nat.cast_id] using hcard
  have hused : (∑ x ∈ placed p f, if S.M i x then 1 else 0) = cnt (bit i) p := by
    rw [placed, Finset.sum_image, cnt_sum]
    · apply Finset.sum_congr rfl
      intro j hj
      have hj' := Finset.mem_range.1 hj
      by_cases h : S.M i (f j)
      · simp [h, hf.cover j hj' i hi h]
      · have h' : bit i (nth p j) ≠ true := fun hb => h (hf.sound j hj' i hi hb)
        simp [h, Bool.eq_false_iff.mpr h']
    · intro j hj l hl he
      exact hf.inj _ (Finset.mem_range.1 hj) _ (Finset.mem_range.1 hl) he
  rw [← Finset.sum_sdiff (placed_subset hf.toPlacement), hused] at hsum
  exact Nat.le_sub_of_add_le hsum

/-- Put a fresh colour before an existing column assignment. -/
def prepend (x : ℕ) (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => x
  | j + 1 => f j

lemma Placement.cons (hf : Placement S p f) {x v : ℕ} (hx : x ∈ fresh k p f)
    (hv : ∀ i < r, S.M i x → bit i v = true) :
    Placement S (v :: p) (prepend x f) where
  lt := by
    rintro (_ | j) hj
    · exact (mem_fresh.1 hx).1
    · exact hf.lt j (Nat.lt_of_succ_lt_succ hj)
  inj := by
    rintro (_ | j) hj (_ | l) hl he
    · rfl
    · exact absurd he.symm ((mem_fresh.1 hx).2 _ (Nat.lt_of_succ_lt_succ hl))
    · exact absurd he ((mem_fresh.1 hx).2 _ (Nat.lt_of_succ_lt_succ hj))
    · exact congrArg Nat.succ
        (hf.inj j (Nat.lt_of_succ_lt_succ hj) l (Nat.lt_of_succ_lt_succ hl) he)
  cover := by
    rintro (_ | j) hj i hi
    · exact hv i hi
    · exact hf.cover _ (Nat.lt_of_succ_lt_succ hj) i hi

lemma Exact.cons (hf : Exact S p f) {x v : ℕ} (hx : x ∈ fresh k p f)
    (hv : ∀ i < r, S.M i x ↔ bit i v = true) :
    Exact S (v :: p) (prepend x f) where
  toPlacement := hf.toPlacement.cons hx (fun i hi => (hv i hi).1)
  sound := by
    rintro (_ | j) hj i hi
    · exact (hv i hi).2
    · exact hf.sound _ (Nat.lt_of_succ_lt_succ hj) i hi

/-! ## Counting certificates

With a nonnegative weight per row, a remaining colour has a cost equal to
the sum of the weights of its incident rows. The sum of all costs is bounded
by the sum of the weighted residual row capacities. A cut lists types already
dealt with and checks that every other type costs too much. A reservation uses
the same bound with weights zero or one.
-/

/-- Total residual row capacity weighted by row costs. -/
def bill (p : List ℕ) (d : ℕ) (w : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => Nat.add (bill p d w n) (Nat.mul (w n) (Nat.sub d (cnt (bit n) p)))

lemma bill_eq (p : List ℕ) (d : ℕ) (w : ℕ → ℕ) (n : ℕ) :
    bill p d w n = ∑ i ∈ Finset.range n, w i * (d - cnt (bit i) p) := by
  induction n with
  | zero => simp [bill]
  | succ n ih =>
    rw [bill, ih, Finset.sum_range_succ]
    rfl

open scoped Classical in
/-- Cost of one colour summed over rows containing it. -/
noncomputable def price (S : Sys r d k) (w : ℕ → ℕ) (x : ℕ) : ℕ :=
  ∑ i ∈ Finset.range r, if S.M i x then w i else 0

lemma prices_le (hf : Exact S p f) (w : ℕ → ℕ) :
    (∑ x ∈ fresh k p f, price S w x) ≤ bill p d w r := by
  classical
  unfold price
  rw [Finset.sum_comm, bill_eq]
  apply Finset.sum_le_sum
  intro i hi
  have h := Nat.mul_le_mul_left (w i) (budget hf (Finset.mem_range.1 hi))
  simpa only [Finset.mul_sum, mul_ite, mul_one, mul_zero] using h

/-- The bit at each type of cost below the cutoff must be on in the bitset of closed types. -/
def covers (w : ℕ → ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, b, t => Nat.beq t 0 || bit 0 b
  | i + 1, b, t => Nat.beq t 0 ||
    (covers w i b t &&
      covers w i (Nat.shiftRight b (Nat.pow 2 i)) (Nat.sub t (w i)))

lemma bit_add_pow {v i : ℕ} (hv : v < 2 ^ i) :
    bit i (v + 2 ^ i) = true ∧ ∀ j < i, bit j (v + 2 ^ i) = bit j v := by
  constructor
  · rw [bit_eq, Nat.testBit_eq_decide_div_mod_eq, Nat.add_div_right _ (by positivity),
      Nat.div_eq_of_lt hv]
    rfl
  · intro j hj
    rw [bit_eq, bit_eq]
    have h := Nat.testBit_mod_two_pow (v + 2 ^ i) i j
    rw [Nat.add_mod_right, Nat.mod_eq_of_lt hv, decide_eq_true hj, Bool.true_and] at h
    exact h.symm

lemma mask_of_pred (A : ℕ → Prop) (r : ℕ) :
    ∃ v < 2 ^ r, ∀ i < r, A i ↔ bit i v = true := by
  induction r with
  | zero => exact ⟨0, by decide, by simp⟩
  | succ r ih =>
    obtain ⟨v, hv, ha⟩ := ih
    rw [pow_succ]
    by_cases h : A r
    · refine ⟨v + 2 ^ r, by omega, ?_⟩
      intro j hj
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hlt | rfl
      · rw [(bit_add_pow hv).2 j hlt]
        exact ha j hlt
      · simp [h, (bit_add_pow hv).1]
    · refine ⟨v, by omega, ?_⟩
      intro j hj
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hlt | rfl
      · exact ha j hlt
      · simp [h, bit_eq, Nat.testBit_lt_two_pow hv]

lemma covers_sound (w : ℕ → ℕ) (n : ℕ) {b t v : ℕ}
    (h : covers w n b t = true) (hv : v < 2 ^ n) (hn : bit v b ≠ true) :
    t ≤ ∑ i ∈ Finset.range n, if bit i v then w i else 0 := by
  induction n generalizing b t v with
  | zero =>
    have hv0 : v = 0 := by simpa using hv
    subst v
    simp [covers, hn] at h
    simp [h]
  | succ n ih =>
    rw [covers, Bool.or_eq_true, Nat.beq_eq, Bool.and_eq_true] at h
    rcases h with rfl | ⟨h1, h2⟩
    · exact Nat.zero_le _
    rw [Finset.sum_range_succ]
    by_cases hs : v < 2 ^ n
    · exact le_trans (ih h1 hs hn) (Nat.le_add_right _ _)
    · rw [pow_succ] at hv
      set a := v - 2 ^ n
      have ha : a < 2 ^ n := by dsimp [a]; omega
      have he : a + 2 ^ n = v := by dsimp [a]; omega
      have hn' : bit a (Nat.shiftRight b (Nat.pow 2 n)) ≠ true := by
        change bit a (b >>> 2 ^ n) ≠ true
        rw [bit_eq, Nat.testBit_shiftRight, Nat.add_comm, he]
        rwa [bit_eq] at hn
      have h3 := ih h2 ha hn'
      have h4 := bit_add_pow ha
      rw [he] at h4
      rw [h4.1, ite_eq_left rfl, Finset.sum_congr rfl
        (g := fun i => if bit i a then w i else 0)
        (fun i hi => by rw [h4.2 i (Finset.mem_range.1 hi)])]
      exact Nat.sub_le_iff_le_add.1 h3

/-- Each marked next column would give a closed case. -/
def Ban (r d k : ℕ) (p : List ℕ) (b : ℕ) : Prop :=
  ∀ v, bit v b = true → Closed r d k (v :: p)

/-- Remaining colours cannot all have cost at least the threshold. -/
def cutOK (r d k : ℕ) (p : List ℕ) (b : ℕ) (w : ℕ → ℕ) (t : ℕ) : Bool :=
  Nat.blt (bill p d w r) (Nat.mul (Nat.sub k (len p)) t) && covers w r b t

theorem cut_sound {b t : ℕ} {w : ℕ → ℕ} (hb : Ban r d k p b)
    (hc : cutOK r d k p b w t = true) : Closed r d k p := by
  classical
  intro S f hf
  by_contra hns
  rw [cutOK, Bool.and_eq_true, Nat.blt_eq] at hc
  have hle : ∀ x ∈ fresh k p f, t ≤ price S w x := by
    intro x hx
    obtain ⟨v, hv, hM⟩ := mask_of_pred (fun i => S.M i x) r
    have hn : bit v b ≠ true := fun h => hns (hb v h S _ (hf.cons hx hM))
    refine (covers_sound w r hc.2 hv hn).trans_eq ?_
    apply Finset.sum_congr rfl
    intro i hi
    exact if_congr (hM i (Finset.mem_range.1 hi)).symm rfl rfl
  have h := (Finset.sum_le_sum hle).trans (prices_le hf w)
  rw [Finset.sum_const, smul_eq_mul, fresh_card hf.toPlacement] at h
  exact (Nat.not_le_of_gt hc.1) h

/-- A virtual column is an *upper* bound on the incidence mask of a new colour. -/
def miss (v i : ℕ) : ℕ := cond (bit i v) 0 1

/-- Check that counting guarantees successive fresh columns with the specified omissions. -/
def reserveOK (r d k : ℕ) (p : List ℕ) : ℕ → List ℕ → Bool
  | _, [] => true
  | m, v :: vs => Nat.blt (Nat.add (bill p d (miss v) r) m) k &&
    reserveOK r d k p (Nat.succ m) vs

lemma reserve_sound (hf : Exact S p f) (vs : List ℕ) {q : List ℕ} {g : ℕ → ℕ}
    (hg : Placement S q g) (hsub : placed p f ⊆ placed q g)
    (h : reserveOK r d k p (len q) vs = true) :
    ∃ e, Placement S (vs.reverse ++ q) e := by
  classical
  induction vs generalizing q g with
  | nil => exact ⟨g, by simpa using hg⟩
  | cons v vs ih =>
    rw [reserveOK, Bool.and_eq_true, Nat.blt_eq] at h
    obtain ⟨x, hx, hzero⟩ : ∃ x ∈ fresh k q g, price S (miss v) x = 0 := by
      by_contra! hn
      have hle : (∑ _x ∈ fresh k q g, 1 : ℕ) ≤ ∑ x ∈ fresh k p f, price S (miss v) x := by
        refine (Finset.sum_le_sum (g := price S (miss v)) ?_).trans
          (Finset.sum_le_sum_of_subset (Finset.sdiff_subset_sdiff (by exact le_rfl) hsub))
        intro x hx
        exact Nat.pos_of_ne_zero (hn x hx)
      have hlt := hle.trans (prices_le hf _)
      rw [Finset.sum_const, smul_eq_mul, mul_one, fresh_card hg] at hlt
      have h1 := h.1
      change bill p d (miss v) r + len q < k at h1
      omega
    have hv : ∀ i < r, S.M i x → bit i v = true := by
      intro i hi hM
      have h1 := Finset.single_le_sum
        (f := fun j => if S.M j x then miss v j else 0)
        (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 hi)
      rw [ite_eq_left hM, show (∑ j ∈ Finset.range r, if S.M j x then miss v j else 0) = 0 from
        hzero, miss] at h1
      cases he : bit i v <;> simp [he] at h1 ⊢
    have hsub' : placed q g ⊆ placed (v :: q) (prepend x g) := by
      intro y hy
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hy
      exact Finset.mem_image.2 ⟨j + 1, Finset.mem_range.2
        (Nat.succ_lt_succ (Finset.mem_range.1 hj)), rfl⟩
    rw [List.reverse_cons, List.append_assoc, List.singleton_append]
    exact ih (hg.cons hx hv) (hsub.trans hsub') h.2

/-! ## Reusing closed cases

A case is universal over systems. A row permutation and any injection of columns suffice
to transport a previously closed case to the current prefix. No canonical labelling
algorithm is trusted.
-/

/-- Read one five-bit entry from a packed number. -/
def digit (a i : ℕ) : ℕ := Nat.mod (Nat.shiftRight a (Nat.mul 5 i)) 32

/-- A one-to-one map of the first a indices into the first b. -/
def Injection (a b : ℕ) (u : ℕ → ℕ) : Prop :=
  (∀ i < a, u i < b) ∧ ∀ i < a, ∀ j < a, u i = u j → i = j

/-- Incrementally mark the images in a bitset. -/
def injFrom (b z : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | n + 1, s =>
    let x := digit z n
    Nat.blt x b && !bit x s && injFrom b z n (Nat.lor s (Nat.pow 2 x))

lemma injFrom_spec {a b z s : ℕ} (h : injFrom b z a s = true) :
    Injection a b (digit z) ∧ ∀ i < a, bit (digit z i) s = false := by
  induction a generalizing s with
  | zero =>
    simp [Injection]
  | succ n ih =>
    rw [injFrom, Bool.and_eq_true, Bool.and_eq_true, Nat.blt_eq, Bool.not_eq_true'] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    obtain ⟨hin, hmiss⟩ := ih h3
    have hm (i : ℕ) (hi : i < n) : bit (digit z i) s = false ∧ digit z i ≠ digit z n := by
      have hv := hmiss i hi
      change bit (digit z i) (s ||| 2 ^ digit z n) = false at hv
      simp only [bit_eq, Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_false_iff,
        decide_eq_false_iff_not] at hv
      rw [bit_eq]
      exact ⟨hv.1, Ne.symm hv.2⟩
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro i hi
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hi | rfl
      · exact hin.1 _ hi
      · exact h1
    · intro i hi j hj e
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hi | rfl <;>
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hj | rfl
      · exact hin.2 _ hi _ hj e
      · exact absurd e (hm _ hi).2
      · exact absurd e.symm (hm _ hj).2
      · rfl
    · intro i hi
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hi | rfl
      · exact (hm _ hi).1
      · exact h2

/-- Check the packed map starting from no occupied indices. -/
def injOK (a b z : ℕ) : Bool := injFrom b z a 0

lemma inj_of_ok {a b z : ℕ} (hz : injOK a b z = true) : Injection a b (digit z) :=
  (injFrom_spec hz).1

lemma freq_relabel (S : Sys r d k) {u : ℕ → ℕ} (hu : Injection r r u) (x : ℕ) :
    freq r (fun i => S.M (u i)) x = freq r S.M x := by
  classical
  have h : (Finset.range r).image u = Finset.range r := by
    apply Finset.eq_of_subset_of_card_le
    · intro y hy
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hy
      exact Finset.mem_range.2 (hu.1 i (Finset.mem_range.1 hi))
    · rw [Finset.card_image_of_injOn (fun i hi j hj => hu.2 i (Finset.mem_range.1 hi)
        j (Finset.mem_range.1 hj))]
  unfold freq
  rw [← Finset.card_image_of_injOn (f := u) (s := (Finset.range r).filter fun i => S.M (u i) x)
    (fun i hi j hj => hu.2 i (Finset.mem_range.1 (Finset.mem_filter.1 hi).1)
      j (Finset.mem_range.1 (Finset.mem_filter.1 hj).1))]
  congr 1
  ext i
  simp only [Finset.mem_image,Finset.mem_filter]
  constructor
  · rintro ⟨j,⟨hj,hm⟩,rfl⟩
    exact ⟨Finset.mem_range.2 (hu.1 _ (Finset.mem_range.1 hj)),hm⟩
  · rintro ⟨hi,hm⟩
    rw [← h] at hi
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.1 hi
    exact ⟨j,⟨hj,hm⟩,rfl⟩


/-- Change row indices by a permutation. -/
def Sys.relabel (S : Sys r d k) {u : ℕ → ℕ} (hu : Injection r r u) : Sys r d k where
  M i x := S.M (u i) x
  conf i x j y := i < r ∧ j < r ∧ S.conf (u i) x (u j) y
  card i hi s hs := S.card _ (hu.1 i hi) s hs
  full i hi := S.full _ (hu.1 i hi)
  bal i hi y hy z hz hn X hc ht := by
    rw [freq_relabel S hu, freq_relabel S hu]
    refine S.bal _ (hu.1 i hi) y hy z hz hn X hc ?_
    intro x hx
    obtain ⟨ha,hb,j,_,_,hj⟩ := ht x hx
    exact ⟨ha,hb,u j,hj⟩
  symm _ _ _ _ h := ⟨h.2.1, h.1, S.symm _ _ _ _ h.2.2⟩
  mem _ _ _ _ h := S.mem _ _ _ _ h.2.2
  uniq _ _ _ _ _ h h' := hu.2 _ h.2.1 _ h'.2.1 (S.uniq _ _ _ _ _ h.2.2 h'.2.2)

lemma unlabel {u : ℕ → ℕ} (hu : Injection r r u) (h : (S.relabel hu).Sol) : S.Sol := by
  let v : Fin r → Fin r := fun i => ⟨u i, hu.1 i i.2⟩
  have hv : Function.Injective v := by
    intro i j he
    exact Fin.ext (hu.2 _ i.2 _ j.2 (congrArg Fin.val he))
  have hex : ∀ i, ∃ j, i < r → j < r ∧ u j = i := by
    intro i
    by_cases hi : i < r
    · obtain ⟨j, hj⟩ := Finite.surjective_of_injective hv ⟨i, hi⟩
      exact ⟨j, fun _ => ⟨j.2, congrArg Fin.val hj⟩⟩
    · exact ⟨0, fun h' => (hi h').elim⟩
  choose g hg using hex
  obtain ⟨f, h1, h2⟩ := h
  refine ⟨fun i => f (g i), ?_, ?_⟩
  · intro i hi
    have h3 := h1 _ (hg i hi).1
    simpa only [Sys.relabel, (hg i hi).2] using h3
  · intro i hi j hj hij
    have hgij : g i ≠ g j := by
      intro he
      exact hij ((hg i hi).2.symm.trans ((congrArg u he).trans (hg j hj).2))
    have h3 := h2 _ (hg i hi).1 _ (hg j hj).1 hgij
    exact ⟨h3.1, fun hc => h3.2 ⟨(hg i hi).1, (hg j hj).1,
      by simpa only [(hg i hi).2, (hg j hj).2] using hc⟩⟩

lemma restrict_exact {q : List ℕ} {e : ℕ → ℕ} (hf : Exact S p f)
    (he : Injection (len q) (len p) e)
    (hm : ∀ j < len q, ∀ i < r, bit i (nth q j) = bit i (nth p (e j))) :
    Exact S q (fun j => f (e j)) where
  lt j hj := hf.lt _ (he.1 j hj)
  inj j hj l hl h := he.2 j hj l hl (hf.inj _ (he.1 j hj) _ (he.1 l hl) h)
  cover j hj i hi h := (hm j hj i hi).trans (hf.cover _ (he.1 j hj) i hi h)
  sound j hj i hi h := hf.sound _ (he.1 j hj) i hi ((hm j hj i hi).symm.trans h)

/- Compare eight rows in parallel across up to 24 column positions. -/
/-- Pack column masks in the indicated order, one byte per mask. -/
def cols (p : List ℕ) (e : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | j + 1 => Nat.lor (cols p e j)
    (Nat.shiftLeft (Nat.mod (nth p (e j)) 256) (Nat.mul 8 j))

lemma bit_cols (p : List ℕ) (e : ℕ → ℕ) (n i j : ℕ) (hi : i < 8) :
    (cols p e n).testBit (8 * j + i) = (decide (j < n) && (nth p (e j)).testBit i) := by
  induction n with
  | zero => simp [cols]
  | succ n ih =>
    rw [cols]
    change (cols p e n ||| ((nth p (e n) % 2 ^ 8) <<< (8 * n))).testBit _ = _
    rw [Nat.testBit_or, ih, Nat.testBit_shiftLeft, Nat.testBit_mod_two_pow]
    rcases lt_trichotomy j n with h | rfl | h
    · simp [h, show j < n + 1 by omega, show ¬8 * j + i ≥ 8 * n by omega]
    · simp [hi]
    · simp [show ¬j < n by omega, show ¬j < n + 1 by omega,
        show ¬8 * j + i - 8 * n < 8 by omega]

/-- Bit mask selecting the first bit of every byte. -/
def stripe : ℕ := 0x010101010101010101010101010101010101010101010101

/-- Extract one row from a packed column array. -/
def byRow (b i : ℕ) : ℕ := Nat.land (Nat.shiftRight b i) stripe

lemma bit_byRow {i j n : ℕ} (p : List ℕ) (e : ℕ → ℕ) (hi : i < 8) (hj : j < n)
    (hn : n ≤ 24) : (byRow (cols p e n) i).testBit (8 * j) = bit i (nth p (e j)) := by
  have hs : stripe.testBit (8 * j) = true := by
    have : j < 24 := by omega
    interval_cases j <;> decide +kernel
  change ((cols p e n >>> i) &&& stripe).testBit (8 * j) = _
  rw [Nat.testBit_and, hs, Bool.and_true, Nat.testBit_shiftRight, Nat.add_comm i,
    bit_cols _ _ _ _ _ hi, decide_eq_true hj, Bool.true_and, bit_eq]

/-- Check that a permuted closed prefix embeds in this prefix. -/
def embedOK (r : ℕ) (p q : List ℕ) (a z : ℕ) : Bool :=
  let n := len q
  let x := cols q id n
  let y := cols p (digit z) n
  Nat.ble r 8 && Nat.ble n 24 && injOK r r a && injOK n (len p) z &&
    allBelow (fun i => Nat.beq (byRow x i) (byRow y (digit a i))) r

lemma embed_sound {q : List ℕ} {a z : ℕ} (ht : Closed r d k q)
    (h : embedOK r p q a z = true) : Closed r d k p := by
  intro S f hf
  simp only [embedOK, Bool.and_eq_true, allBelow_iff, Nat.ble_eq, Nat.beq_eq] at h
  obtain ⟨⟨⟨⟨hr, hn⟩, ha⟩, hz⟩, hrows⟩ := h
  have hu := inj_of_ok ha
  have he := inj_of_ok hz
  apply unlabel hu
  apply ht _ (fun j => f (digit z j))
  have hmat (j : ℕ) (hj : j < len q) (i : ℕ) (hi : i < r) :
      bit i (nth q j) = bit (digit a i) (nth p (digit z j)) := by
    have h1 := bit_byRow q id (hi.trans_le hr) hj hn
    rw [hrows i hi, bit_byRow _ _ ((hu.1 i hi).trans_le hr) hj hn] at h1
    exact h1.symm
  exact {
    lt := fun j hj => hf.lt _ (he.1 _ hj)
    inj := fun j hj l hl h' => he.2 _ hj _ hl (hf.inj _ (he.1 _ hj) _ (he.1 _ hl) h')
    cover := fun j hj i hi h' =>
      (hmat j hj i hi).trans (hf.cover _ (he.1 _ hj) _ (hu.1 i hi) h')
    sound := fun j hj i hi h' =>
      hf.sound _ (he.1 _ hj) _ (hu.1 i hi) ((hmat j hj i hi).symm.trans h') }

/-- A ban on a possible next type still holds after fixing another fresh colour. -/
lemma Ban.inherit {b v : ℕ} (hb : Ban r d k p b) : Ban r d k (v :: p) b := by
  intro w hw S f hf
  let e : ℕ → ℕ := fun i => if i = 0 then 0 else i + 1
  have he : Injection (len (w :: p)) (len (w :: v :: p)) e := by
    simp only [Injection, len, e]
    constructor
    · intro i hi
      split <;> omega
    · intro i hi j hj h
      split at h <;> split at h <;> omega
  refine hb _ hw S _ (restrict_exact hf he ?_)
  rintro (_ | j) _ i _
  · rfl
  · rfl

/-! ## Conflict trees

A witness chooses a distinct, permitted colour position for every row. If the assignment
fails, at least one unordered pair conflicts. Explore every such pair still possible.
The facts on a path, in both orders, exclude alternative endpoints by uniqueness.
-/

/-- Known conflicts recorded as row, proposed colour, opposite colour, opposite row. -/
abbrev Facts := List (ℕ × ℕ × ℕ × ℕ)

/-- A known partner excludes a different endpoint for this ordered colour pair. -/
def excl (F : Facts) (i x y j : ℕ) : Bool :=
  F.any fun u => Nat.beq i u.1 && Nat.beq x u.2.1 && Nat.beq y u.2.2.1 && !Nat.beq j u.2.2.2

/-! Up to eight rows fit in an eight by eight bit matrix. Bit 8i+j means
that row j may contain the colour assigned to i. Shifting the j,i entry by
7(i-j) places it over the i,j entry. Only the strict lower triangle is used.
Enumerate the set bits in decreasing order and prepend to the work list. -/

/-- Matrix recording the rows containing each selected colour. -/
def matrix (p : List ℕ) (w : ℕ) : ℕ → ℕ
  | 0 => 0
  | i + 1 => Nat.lor (matrix p w i)
    (Nat.shiftLeft (nth p (digit w i)) (Nat.mul 8 i))

/-- Bits on the diagonal of an eight by eight array. -/
def diag : ℕ := 0x8040201008040201

/-- Reflect entries across the diagonal for mutual incidence tests. -/
def reflectRows (a : ℕ) : ℕ → ℕ
  | 0 => 0
  | d + 1 => Nat.lor (reflectRows a d)
    (Nat.land (Nat.shiftLeft a (Nat.mul 7 (d + 1))) (Nat.shiftLeft diag (Nat.mul 8 (d + 1))))

/-- Candidate pairs in the strict lower triangle. -/
def mutualBits (a : ℕ) : ℕ := Nat.mod (Nat.land a (reflectRows a 7)) 0x10000000000000000

lemma bit_matrix {w i j : ℕ} (hi : i < r) (h : bit j (nth p (digit w i)) = true) :
    bit (8 * i + j) (matrix p w r) = true := by
  induction r with
  | zero => omega
  | succ r ih =>
    rw [matrix]
    change bit _ (_ ||| _ <<< (8 * r)) = true
    rw [bit_eq, Nat.testBit_or, Bool.or_eq_true]
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hi | rfl
    · left
      simpa only [bit_eq] using ih hi
    · right
      rw [Nat.testBit_shiftLeft, decide_eq_true (by omega), Bool.true_and, Nat.add_sub_cancel_left]
      rwa [bit_eq] at h

lemma bit_diag {i : ℕ} (hi : i < 8) : diag.testBit (8 * i + i) = true := by
  interval_cases i <;> decide +kernel

lemma bit_reflected {a n x : ℕ} (d : ℕ) (hd : d ≤ n) (hd0 : 0 < d)
    (h : ((a <<< (7 * d)) &&& (diag <<< (8 * d))).testBit x = true) :
    (reflectRows a n).testBit x = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [reflectRows]
    change (reflectRows a n ||| _).testBit x = true
    rw [Nat.testBit_or, Bool.or_eq_true]
    rcases Nat.lt_or_eq_of_le hd with hd | rfl
    · exact Or.inl (ih (by omega))
    · exact Or.inr h

lemma bit_mutual {a i j : ℕ} (hi : i < 8) (hj : j < i)
    (h1 : bit (8 * i + j) a = true) (h2 : bit (8 * j + i) a = true) :
    bit (8 * i + j) (mutualBits a) = true := by
  rw [bit_eq] at h1 h2 ⊢
  change ((a &&& reflectRows a 7) % 2 ^ 64).testBit _ = true
  rw [Nat.testBit_mod_two_pow, decide_eq_true (by omega), Bool.true_and, Nat.testBit_and,
    h1, Bool.true_and]
  apply bit_reflected (i - j) (by omega) (by omega)
  rw [Nat.testBit_and, Nat.testBit_shiftLeft, Nat.testBit_shiftLeft,
    decide_eq_true (by omega), decide_eq_true (by omega),
    show 8 * i + j - 7 * (i - j) = 8 * j + i by omega,
    show 8 * i + j - 8 * (i - j) = 8 * j + j by omega, h2, bit_diag (by omega)]
  rfl

/-- The proposed colour indices are distinct, in range and outside their own lists. -/
def validW (r : ℕ) (p : List ℕ) (w : ℕ) : Bool :=
  injOK r (len p) w && Nat.ble r 8 && Nat.beq (Nat.land (matrix p w r) diag) 0

lemma valid_spec {w : ℕ} (h : validW r p w = true) :
    Injection r (len p) (digit w) ∧ r ≤ 8 ∧
      ∀ i < r, bit i (nth p (digit w i)) = false := by
  rw [validW, Bool.and_eq_true, Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq] at h
  obtain ⟨⟨hin, hr⟩, he⟩ := h
  refine ⟨inj_of_ok hin, hr, ?_⟩
  intro i hi
  apply Bool.eq_false_iff.2
  intro hbad
  have h1 := bit_matrix hi hbad
  rw [bit_eq] at h1
  have h2 := Nat.testBit_and (matrix p w r) diag (8 * i + i)
  change matrix p w r &&& diag = 0 at he
  rw [he, h1, bit_diag (by omega)] at h2
  simp at h2

/-- Known endpoint facts do not exclude this pair. -/
def possible (w : ℕ) (F : Facts) (ij : ℕ × ℕ) : Bool :=
  let x := digit w ij.1
  let y := digit w ij.2
  !excl F ij.1 x y ij.2 && !excl F ij.2 y x ij.1

/-- Add both orientations of a conflict to the current facts. -/
def added (w : ℕ) (F : Facts) (ij : ℕ × ℕ) : Facts :=
  (ij.1, digit w ij.1, digit w ij.2, ij.2) ::
    (ij.2, digit w ij.2, digit w ij.1, ij.1) :: F

/-- Add a pending case if the selected pair can still conflict. -/
def consPair (w : ℕ) (F : Facts) (b : ℕ) (G : List Facts) : List Facts :=
  let ij := (Nat.div b 8, Nat.mod b 8)
  cond (possible w F ij) (added w F ij :: G) G

/-- Process the set bits of the candidate matrix. -/
def expand (w : ℕ) (F : Facts) : ℕ → ℕ → List Facts → List Facts
  | 0, _, G => G
  | n + 1, m, G => cond (Nat.beq m 0) G
    (expand w F n (Nat.mod m (Nat.pow 2 (Nat.log2 m))) (consPair w F (Nat.log2 m) G))

/-- Pending conflicts arising from one attempted transversal. -/
def kids (r : ℕ) (p : List ℕ) (w : ℕ) (F : Facts) (G : List Facts) : List Facts :=
  expand w F 64 (mutualBits (matrix p w r)) G

lemma consPair_mem (w : ℕ) (F : Facts) (b : ℕ) {G : List Facts} {F' : Facts} (h : F' ∈ G) :
    F' ∈ consPair w F b G := by
  unfold consPair
  dsimp only
  cases possible w F (Nat.div b 8, Nat.mod b 8)
  · exact h
  · exact List.mem_cons_of_mem _ h

lemma tail_mem_expand (w : ℕ) (F : Facts) (n m : ℕ) {G : List Facts} {F' : Facts} (h : F' ∈ G) :
    F' ∈ expand w F n m G := by
  induction n generalizing m G with
  | zero => exact h
  | succ n ih =>
    rw [expand]
    cases Nat.beq m 0
    · exact ih _ (consPair_mem _ _ _ h)
    · exact h

lemma mem_expand (w : ℕ) (F : Facts) (n m : ℕ) (G : List Facts) (i j : ℕ)
    (hj : j < 8) (hm : m < 2 ^ n) (hb : bit (8 * i + j) m = true)
    (h : possible w F (i,j) = true) : added w F (i,j) ∈ expand w F n m G := by
  have hne : m ≠ 0 := by
    intro e
    simp [bit_eq, e] at hb
  induction n generalizing m G with
  | zero => simp at hm; omega
  | succ n ih =>
    rw [expand, show Nat.beq m 0 = false by
      exact Bool.eq_false_iff.2 (fun h => hne (by rwa [Nat.beq_eq] at h)), Bool.cond_false]
    have hlog := (Nat.log2_lt hne).2 hm
    have hle : 8 * i + j ≤ m.log2 := by
      by_contra! hh
      have h1 := Nat.testBit_lt_two_pow ((Nat.log2_lt hne).1 hh)
      simp [bit_eq, h1] at hb
    rcases Nat.lt_or_eq_of_le hle with hlt | he
    · have hb' : bit (8 * i + j) (m % 2 ^ m.log2) = true := by
        rw [bit_eq, Nat.testBit_mod_two_pow, decide_eq_true hlt, Bool.true_and]
        rwa [bit_eq] at hb
      exact ih (m % 2 ^ m.log2) _ ((Nat.mod_lt _ (by positivity)).trans_le
        (Nat.pow_le_pow_right (by decide) (show m.log2 ≤ n by omega))) hb'
        (by intro hh; rw [hh] at hb'; simp [bit_eq] at hb')
    · apply tail_mem_expand
      unfold consPair
      dsimp only
      rw [show Nat.div m.log2 8 = i by change m.log2 / 8 = i; omega,
        show Nat.mod m.log2 8 = j by change m.log2 % 8 = j; omega, h]
      exact List.mem_cons_self

lemma mem_kids (r : ℕ) (p : List ℕ) (w : ℕ) (F : Facts) (G : List Facts) (i j : ℕ)
    (hr : r ≤ 8) (hi : i < r) (hji : j < i)
    (h1 : bit j (nth p (digit w i)) = true) (h2 : bit i (nth p (digit w j)) = true)
    (h : possible w F (i,j) = true) : added w F (i,j) ∈ kids r p w F G :=
  mem_expand w F 64 (mutualBits (matrix p w r)) G i j (by omega)
    (Nat.mod_lt (_ &&& _) (show 0 < 2 ^ 64 by decide))
    (bit_mutual (by omega) hji (bit_matrix hi h1) (bit_matrix (by omega) h2)) h

/-- Every recorded conflict holds under the actual placement. -/
def TrueFacts (S : Sys r d k) (f : ℕ → ℕ) (F : Facts) : Prop :=
  ∀ u ∈ F, S.conf u.1 (f u.2.1) u.2.2.2 (f u.2.2.1)

lemma not_excl {F : Facts} (hF : TrueFacts S f F) {i x y j : ℕ}
    (h : S.conf i (f x) j (f y)) : excl F i x y j = false := by
  by_contra hne
  rw [Bool.not_eq_false, excl, List.any_eq_true] at hne
  obtain ⟨u, hu, h1⟩ := hne
  simp only [Bool.and_eq_true, Nat.beq_eq, Bool.not_eq_true', and_assoc] at h1
  obtain ⟨rfl, rfl, rfl, h4⟩ := h1
  have := S.uniq _ _ _ _ _ h (hF u hu)
  subst this
  simp at h4

/-- Number of rows occupied by one exact mask. -/
def population (m : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => cond (bit n m) (population m n + 1) (population m n)

lemma pop_eq (hf : Exact S p f) (j : ℕ) (hj : j < len p) :
    population (nth p j) r = freq r S.M (f j) := by
  classical
  suffices ∀ n ≤ r, population (nth p j) n =
      ((Finset.range n).filter fun i => S.M i (f j)).card from this _ le_rfl
  intro n
  induction n with
  | zero => simp [population]
  | succ n ih =>
    intro hn
    rw [population, ih (by omega), Finset.range_add_one, Finset.filter_insert]
    by_cases h : S.M n (f j)
    · simp [h, hf.cover _ hj _ hn]
    · have hb : bit n (nth p j) = false :=
        Bool.eq_false_iff.2 fun b => h (hf.sound _ hj _ hn b)
      simp [hb,h]

lemma rows_full (hf : Exact S p f) (hk : len p = k) (i : ℕ) (hi : i < r) :
    d ≤ cnt (bit i) p := by
  classical
  obtain ⟨L,hL,hmem⟩ := S.full _ hi
  have he : placed p f = Finset.range k :=
    Finset.eq_of_subset_of_card_le (placed_subset hf.toPlacement)
      (by rw [placed_card hf.toPlacement, Finset.card_range, hk])
  let A := (Finset.range (len p)).filter fun j => bit i (nth p j)
  have hsub : L ⊆ A.image f := by
    intro x hx
    obtain ⟨hxk,hxm⟩ := hmem _ hx
    have hx' : x ∈ placed p f := he.symm ▸ Finset.mem_range.2 hxk
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.1 hx'
    exact Finset.mem_image.2 ⟨j,Finset.mem_filter.2 ⟨hj,
      hf.cover _ (Finset.mem_range.1 hj) i hi hxm⟩,rfl⟩
  have h := (Finset.card_le_card hsub).trans Finset.card_image_le
  rw [hL] at h
  rw [cnt_sum]
  have e (b : Bool) : b.toNat = if b then 1 else 0 := by cases b <;> rfl
  simpa only [e, Finset.sum_boole, Nat.cast_id] using h

/-- The entry in position t of the list of conflicting colours. -/
def alt (w t : ℕ) : ℕ := digit w (t+3)

/-- Check a certificate that a specified exchange would improve the colouring. -/
def improve (r d : ℕ) (p : List ℕ) (F : Facts) (w : ℕ) : Bool :=
  let i := digit w 0
  let y := digit w 1
  let z := digit w 2
  Nat.blt i r && Nat.blt y (len p) && Nat.blt z (len p) && !bit i (nth p z) &&
    Nat.blt (population (nth p z) r + 1) (population (nth p y) r) &&
    injOK d (len p) (Nat.shiftRight w 15) &&
    allBelow (fun t => !Nat.beq (alt w t) z &&
      F.any fun u => Nat.beq u.1 i && Nat.beq u.2.1 (alt w t) && Nat.beq u.2.2.1 y) d

lemma improve_false (hf : Exact S p f) {F : Facts} (ht : TrueFacts S f F) {w : ℕ}
    (hw : improve r d p F w = true) : False := by
  simp only [improve, Bool.and_eq_true, Nat.blt_eq, Bool.not_eq_true', allBelow_iff,
    List.any_eq_true, Nat.beq_eq] at hw
  obtain ⟨⟨⟨⟨⟨⟨hi,hy⟩,hz⟩,hn⟩,hp⟩,ha⟩,hb⟩ := hw
  rw [pop_eq hf _ hz, pop_eq hf _ hy] at hp
  have he : Injection d (len p) (alt w) := by
    have eq : alt w = digit (Nat.shiftRight w 15) := by
      funext t
      change w >>> (5 * (t + 3)) % 32 = (w >>> 15) >>> (5 * t) % 32
      rw [show 5 * (t + 3) = 15 + 5 * t by omega, Nat.shiftRight_add]
    rw [eq]
    exact inj_of_ok ha
  apply Nat.not_le_of_gt hp
  apply S.bal _ hi _ (hf.lt _ hy) _ (hf.lt _ hz) (fun h => Bool.false_ne_true
    (hn.symm.trans (hf.cover _ hz _ hi h))) ((Finset.range d).image fun t => f (alt w t))
  · rw [Finset.card_image_of_injOn, Finset.card_range]
    intro i h1 j h2 h
    have h3 := Finset.mem_range.1 h1
    have h4 := Finset.mem_range.1 h2
    exact he.2 _ h3 _ h4 (hf.inj _ (he.1 _ h3) _ (he.1 _ h4) h)
  · intro x hx
    obtain ⟨t,ht',rfl⟩ := Finset.mem_image.1 hx
    have h1 := Finset.mem_range.1 ht'
    obtain ⟨hne,u,hu,⟨e1,e2⟩,e3⟩ := hb _ h1
    refine ⟨hf.lt _ (he.1 _ h1), fun h => ?_, u.2.2.2, ?_⟩
    · have := hf.inj _ (he.1 _ h1) _ hz h
      simp [this] at hne
    · simpa only [e1,e2,e3] using ht u hu

/-- A branch may stop when the exact full prefix contradicts padding or balance.
Virtual columns cannot be used for these tests. -/
def stopOK (r d k : ℕ) (p : List ℕ) (F : Facts) (w : ℕ) : Bool :=
  Nat.beq (len p) k &&
    (cond (bit 41 w) (!allBelow (fun i => Nat.ble d (cnt (bit i) p)) r)
      (improve r d p F w))

lemma stop_false (hf : Exact S p f) {F : Facts} (ht : TrueFacts S f F) {w : ℕ}
    (h : stopOK r d k p F w = true) : False := by
  rw [stopOK, Bool.and_eq_true, Nat.beq_eq] at h
  obtain ⟨hk,h⟩ := h
  cases hb : bit 41 w <;> rw [hb] at h
  · exact improve_false hf ht h
  · rw [Bool.cond_true, Bool.not_eq_true'] at h
    exact Bool.false_ne_true (h.symm.trans ((allBelow_iff _ _).2
      (fun i hi => Nat.ble_eq.mpr (rows_full hf hk i hi))))


/-- Check a sequence of assignment attempts and terminal contradictions. -/
def runW (r d k : ℕ) (real : Bool) (p : List ℕ) : List ℕ → List Facts → Bool
  | [], [] => true
  | [], _ :: _ => false
  | _ :: _, [] => false
  | w :: ws, F :: G => cond (Nat.ble (Nat.pow 2 40) w)
    (real && stopOK r d k p F w && runW r d k real p ws G)
    (validW r p w && runW r d k real p ws (kids r p w F G))

lemma runW_sound (hf : Placement S p f) {real : Bool} (hrl : real = true → Exact S p f) (ws : List ℕ) :
    ∀ G : List Facts, runW r d k real p ws G = true → ∀ F ∈ G, TrueFacts S f F → S.Sol := by
  induction ws with
  | nil =>
    intro G h F hF
    cases G with
    | nil => exact absurd hF (by simp)
    | cons _ _ => simp [runW] at h
  | cons w ws ih =>
    intro G h F hF hFT
    cases G with
    | nil => exact absurd hF (by simp)
    | cons F0 G =>
      rw [runW] at h
      cases ht : Nat.ble (Nat.pow 2 40) w <;> rw [ht] at h
      swap
      · rw [Bool.cond_true, Bool.and_eq_true, Bool.and_eq_true] at h
        rcases List.mem_cons.1 hF with rfl | hF
        · exact (stop_false (hrl h.1.1) hFT h.1.2).elim
        · exact ih _ h.2 _ hF hFT
      rw [Bool.cond_false, Bool.and_eq_true] at h
      obtain ⟨hv, h⟩ := h
      rcases List.mem_cons.1 hF with rfl | hF
      swap
      · exact ih _ h F (tail_mem_expand w F0 64 (mutualBits (matrix p w r)) hF) hFT
      obtain ⟨he, hr, hmiss⟩ := valid_spec hv
      by_cases hconf : ∃ i < r, ∃ j < i, S.conf i (f (digit w i)) j (f (digit w j))
      · obtain ⟨i, hi, j, hji, hcf⟩ := hconf
        have hj : j < r := by omega
        have hcf' := S.symm _ _ _ _ hcf
        have h1 := hf.cover _ (he.1 i hi) _ hj (S.mem _ _ _ _ hcf')
        have h2 := hf.cover _ (he.1 j hj) _ hi (S.mem _ _ _ _ hcf)
        refine ih _ h _ (mem_kids r p w F G i j hr hi hji h1 h2 ?_) ?_
        · simp [possible, not_excl hFT hcf, not_excl hFT hcf']
        · intro a ha
          rcases List.mem_cons.1 ha with rfl | ha
          · exact hcf
          rcases List.mem_cons.1 ha with rfl | ha
          · exact hcf'
          · exact hFT a ha
      · push Not at hconf
        refine ⟨fun i => f (digit w i), ?_, ?_⟩
        · intro i hi
          refine ⟨hf.lt _ (he.1 i hi), fun hM => ?_⟩
          exact Bool.false_ne_true ((hmiss i hi).symm.trans (hf.cover _ (he.1 i hi) i hi hM))
        · intro i hi j hj hij
          refine ⟨fun h' => hij (he.2 _ hi _ hj (hf.inj _ (he.1 _ hi) _ (he.1 _ hj) h')), ?_⟩
          intro h'
          rcases Nat.lt_or_gt_of_ne hij with h1 | h1
          · exact hconf j hj i h1 (S.symm _ _ _ _ h')
          · exact hconf i hi j h1 h'

/-- Check a complete terminal tree, optionally reserving columns first. -/
def win (r d k : ℕ) (p vs ws : List ℕ) : Bool :=
  reserveOK r d k p (len p) vs && runW r d k vs.isEmpty (vs.reverse ++ p) ws [[]]

theorem win_sound {vs ws : List ℕ} (h : win r d k p vs ws = true) : Closed r d k p := by
  rw [win, Bool.and_eq_true] at h
  intro S f hf
  cases vs with
  | nil =>
    exact runW_sound hf.toPlacement (real := true) (fun _ => hf) ws _ h.2 []
      (by simp) (by simp [TrueFacts])
  | cons v vs =>
    obtain ⟨e, he⟩ := reserve_sound hf (v :: vs) hf.toPlacement (Finset.Subset.refl _) h.1
    exact runW_sound he (real := false) (by simp) ws _ h.2 [] (by simp) (by simp [TrueFacts])

/-! ## Linear proof format

A frame contains a prefix and a bitset of extensions already closed. A push splits
off one possible next type. Finishing it marks that type closed in the parent.
The semantic invariant applies to every system, so a smaller already closed pattern
can be used under any relabelling. -/

/-- Prefix of colour masks and the bitset of next masks already closed. -/
structure Frame where
  p : List ℕ
  b : ℕ
  deriving DecidableEq

/-- Add the new column while preserving prior exclusions. -/
def pushed (g : Frame) (v : ℕ) : Frame := ⟨v :: g.p, g.b⟩

/-- Record that a case with this next mask has been proved. -/
def marked (h : Frame) (v : ℕ) : Frame := ⟨h.p, Nat.lor h.b (Nat.pow 2 v)⟩

/-- Pop a solved case and mark it in its parent. -/
def finished (g : Frame) : List Frame → List Frame
  | [] => []
  | h :: hs => marked h (nth g.p 0) :: hs

/-- Every ban in this stack has been justified. -/
def Ready (r d k : ℕ) (s : List Frame) : Prop :=
  ∀ g ∈ s, Ban r d k g.p g.b

/-- The currently available bans suffice for this frame. -/
def Entails (r d k : ℕ) (g : Frame) (s : List Frame) : Prop :=
  Ready r d k (g :: s) → Closed r d k g.p

/-- Obligations remaining after closing the current branch. -/
def Pending (r d k : ℕ) : Frame → List Frame → Prop
  | g, [] => Entails r d k g []
  | g, h :: hs => Entails r d k g (h :: hs) ∧ Pending r d k (marked h (nth g.p 0)) hs

/-- All outstanding obligations on the stack hold. -/
def OK (r d k : ℕ) : List Frame → Prop
  | [] => True
  | g :: s => Pending r d k g s

lemma ok_cons {g : Frame} {s : List Frame} :
    OK r d k (g :: s) ↔ Entails r d k g s ∧ OK r d k (finished g s) := by
  cases s <;> simp [OK, Pending, finished]

lemma ready_cons {g : Frame} {s : List Frame} :
    Ready r d k (g :: s) ↔ Ban r d k g.p g.b ∧ Ready r d k s := by
  simp [Ready]

lemma ok_push {v : ℕ} {g : Frame} {s : List Frame}
    (h : OK r d k (pushed g v :: g :: s)) : OK r d k (g :: s) := by
  rw [ok_cons, finished] at h
  change Entails r d k (pushed g v) (g :: s) ∧ OK r d k (marked g v :: s) at h
  rw [ok_cons] at h ⊢
  refine ⟨fun hr => ?_, h.2.2⟩
  have hb := (ready_cons.1 hr).1
  have hc : Closed r d k (v :: g.p) := h.1 (ready_cons.2 ⟨hb.inherit, hr⟩)
  apply h.2.1
  refine ready_cons.2 ⟨?_, (ready_cons.1 hr).2⟩
  intro x hx
  change bit x (g.b ||| 2 ^ v) = true at hx
  rw [bit_eq, Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_true, decide_eq_true_eq] at hx
  rcases hx with hx | rfl
  · exact hb x (by rwa [bit_eq])
  · exact hc

/-- Read a stack entry with an empty default. -/
def getFrame : List Frame → ℕ → Frame
  | [], _ => ⟨[], 0⟩
  | g :: _, 0 => g
  | _ :: s, j + 1 => getFrame s j

lemma lookup_closed {s : List Frame} (h : Ready r d k s) (j : ℕ) :
    Ban r d k (getFrame s j).p (getFrame s j).b := by
  induction s generalizing j with
  | nil =>
    intro v hv
    change bit v 0 = true at hv
    simp [bit_eq] at hv
  | cons g s ih =>
    cases j with
    | zero => exact (ready_cons.1 h).1
    | succ j => exact ih (ready_cons.1 h).2 j

/-- One certificate instruction for branching, symmetry, counting or a terminal proof. -/
inductive Op where
  | push (v : ℕ)
  | reuse (j v a z : ℕ)
  | cut (w t : ℕ)
  | win (vs ws : List ℕ)

/-- Read the twelve-bit weight of a row. -/
def weight (w i : ℕ) : ℕ := Nat.mod (Nat.shiftRight w (Nat.mul i 12)) 4096

/-- Check one instruction and update the pending stack. -/
def step (r d k : ℕ) : Op → List Frame → Option (List Frame)
  | _, [] => none
  | .push v, g :: s => some (pushed g v :: g :: s)
  | .reuse j v a z, g :: s =>
    let h := getFrame (g :: s) j
    cond (bit v h.b && embedOK r g.p (v :: h.p) a z) (some (finished g s)) none
  | .cut w t, g :: s =>
    cond (cutOK r d k g.p g.b (weight w) t) (some (finished g s)) none
  | .win vs ws, g :: s =>
    cond (win r d k g.p vs ws) (some (finished g s)) none

lemma close_step {g : Frame} {s s' : List Frame} {b : Bool}
    (h : cond b (some (finished g s)) none = some s')
    (h' : OK r d k s') (he : b = true → Entails r d k g s) : OK r d k (g :: s) := by
  cases b with
  | false => simp at h
  | true =>
    have hh : finished g s = s' := Option.some.inj h
    exact ok_cons.2 ⟨he rfl, hh.symm ▸ h'⟩

theorem step_sound {s s' : List Frame} {op : Op}
    (h : step r d k op s = some s') (h' : OK r d k s') : OK r d k s := by
  cases s with
  | nil => cases op <;> simp [step] at h
  | cons g s =>
    cases op with
    | push v =>
      rw [step, Option.some.injEq] at h
      subst s'
      exact ok_push h'
    | reuse j v a z =>
      rw [step] at h
      apply close_step h h'
      intro hv hr
      exact embed_sound (lookup_closed hr j _ (Bool.and_eq_true _ _ |>.mp hv).1)
        (Bool.and_eq_true _ _ |>.mp hv).2
    | cut w t =>
      rw [step] at h
      apply close_step h h'
      intro hv hr
      exact cut_sound (ready_cons.1 hr).1 hv
    | win vs ws =>
      rw [step] at h
      exact close_step h h' (fun hv _ => win_sound hv)

/-- Check all instructions, propagating any failure. -/
def exec (r d k : ℕ) : List Op → List Frame → Option (List Frame)
  | [], s => some s
  | op :: os, s =>
    match step r d k op s with
    | none => none
    | some s' => exec r d k os s'

theorem ok_segment (os : List Op) {s s' : List Frame}
    (h : exec r d k os s = some s') (h' : OK r d k s') : OK r d k s := by
  induction os generalizing s with
  | nil =>
    rw [exec, Option.some.injEq] at h
    exact h.symm ▸ h'
  | cons op os ih =>
    rw [exec] at h
    cases ht : step r d k op s with
    | none => simp [ht] at h
    | some t =>
      rw [ht] at h
      exact step_sound ht (ih h)

theorem balancedExt_of_ok (h : OK r d k [⟨[], 0⟩]) : BalancedExt r d k := by
  intro S
  have he := (ok_cons.1 h).1
  have hr : Ready r d k [⟨[], 0⟩] := by
    intro g hg
    obtain rfl := List.mem_singleton.1 hg
    intro v hv
    simp [bit_eq] at hv
  exact he hr S (fun _ => 0) (by constructor <;> first | constructor <;> simp [len] | simp [len])

/-! ## Serialization

Data are natural numbers, read low bits first. The proofs depend only on the
decoded operations passing the checker. Consecutive segments meet at an exact
stack of pending obligations, including every previously closed extension.
-/

/-- Decode consecutive fixed-width fields, low bits first. -/
def readDigits (width : ℕ) : ℕ → ℕ → List ℕ
  | 0, _ => []
  | n + 1, z => Nat.mod z (Nat.pow 2 width) :: readDigits width n (Nat.shiftRight z width)

/-- Read a fixed-width field at a given offset. -/
def field (z off size : ℕ) : ℕ := Nat.mod (Nat.shiftRight z off) (Nat.pow 2 size)

/-- Decode a block of instructions with 42-bit terminal words. -/
def unpack (r : ℕ) : ℕ → ℕ → List Op
  | 0, _ => []
  | n + 1, z =>
    let rw := Nat.mul 5 r
    match Nat.mod z 4 with
    | 0 => .push (field z 2 8) :: unpack r n (Nat.shiftRight z 10)
    | 1 =>
      let cw := Nat.mul 5 (field z 15 5)
      let off := Nat.add 20 rw
      .reuse (field z 2 5) (field z 7 8) (field z 20 rw) (field z off cw) ::
        unpack r n (Nat.shiftRight z (Nat.add off cw))
    | 2 =>
      let wb := Nat.mul r 12
      .cut (field z 14 wb) (field z 2 12) ::
        unpack r n (Nat.shiftRight z (Nat.add 14 wb))
    | _ =>
      let m := field z 2 3
      let c := field z 5 19
      let off := Nat.add 24 (Nat.mul m 8)
      .win (readDigits 8 m (Nat.shiftRight z 24)) (readDigits 42 c (Nat.shiftRight z off)) ::
        unpack r n (Nat.shiftRight z (Nat.add off (Nat.mul 42 c)))

/-- Concatenate all decoded instruction blocks. -/
def ops (r : ℕ) : List ℕ → List Op
  | [] => []
  | z :: zs => unpack r (Nat.mod z 256) (Nat.shiftRight z 8) ++ ops r zs

/-- Reconstruct a stack at a certificate boundary. -/
def stk (r : ℕ) : ℕ → ℕ → List Frame
  | 0, _ => []
  | n + 1, z =>
    let q := Nat.pow 2 r
    let s := stk r n (Nat.shiftRight z (Nat.add 8 q))
    let p := match s with
      | [] => []
      | h :: _ => Nat.mod z 256 :: h.p
    ⟨p, field z 8 q⟩ :: s

lemma piece (zs : List ℕ) {s s' : List Frame} (h' : OK r d k s')
    (h : exec r d k (ops r zs) s = some s') : OK r d k s :=
  ok_segment _ h h'

set_option maxRecDepth 4096
set_option maxHeartbeats 2000000

/-! Replay for 5 rows, list bound 4, palette of 9 colours. -/

lemma seg5_9_8 : OK 5 4 9 [] := by trivial

lemma seg5_9_7 : OK 5 4 9 (stk 5 4 0x100000101170100010117060007177f18) :=
  piece [0x380d02c048000000006004000005000000000800000800c00c00c00c0260260270000104098e0000410c038000218e0340c80000218e50000008629c03000008e0c18a41882020c2201c0c282800002182700c0000138186288640806410407090a22000000000800000800c00a00c00c02e02e02f0000048098e0000120c038000218e03400200280b80b80b80bc0c0480c14831040418440305050c0a40806410404121a140880c0c4101061100824145000000c2220000002184801c0000471202400400400400400400b8611004120c04060a300c4100c8110081414502c, 0x88208083088030a0a1800300300300600300940000090401800004400463200008e180c202086100c244828308082184031812280c401904100c24488814003003003003006009431040418440205050c000003200a200000ca008800003200a1000008832840000228064000008a309000003288241b1c0000eb0a000001c01c01c01403200400400500500600d8a41882020c220180c2828000011c25300000e3280c383400009606148110c03208203048511000000c00000400c00e000000001000001001801801801804c04c04e00000d0131c00003418070000431e, 0x1203018820208610101828500000208a30800004329020000100a3200000a01904000021423100000a309042e340001960c08818018310404000851008208060010a101061008002141020c400800428100180180180100300410402090601030518020184820081828a0100c4408040c14480808118802060a18040410c20103050a002002004c0400400821040320440185051404100c82080614144810403208201848522, 0x30030030020058000004000000004006006006013006013013800005320e1000020c038400007400c50000110629c000050a0c70000142611c00008098a7000020c029c00005418e100001d0030400008300e5000014c811c00008098a70000142831c00005400c70001e31a05800501501500501501583011030290620808218406140a300c850046220080c34500300000409460000014612000000228480000008251900000219481000014232080000428460000014232000000209480000008a11900000518482000008652040000228c811e0001a710, 0x408062001850c08200c20030a141041180006142420c020800c2830418440001850500400300000400340660808310022050a0c00300200600600880ac208064104030a0a24040418440106090a01408044184020c0a30040320820106051400000340340280280521040410c2018a051802201020188622145010404188011888512001801801802403004a18820208610105028c0110c01188802030514003402800002802805210c8008c440101848a04188202086101414284841840418801203090504800700700700000500c800c01001001002402e2d, 0x800240480480380a601] seg5_9_8 (by decide +kernel)

lemma seg5_9_6 : OK 5 4 9 (stk 5 9 0x100000101170100010117060001013f180003033f060003033f180117177f06011717ff19013717ff0b) :=
  piece [0x100000000000000118a82a05062144300824180c0c2460310a218402090603860512000000304850000230c000c0040080040000120000182701400008c34006017006017005017a00000000000000231502c006006017017005017a00000000000000231901c394c32004120c06061a301cc520c2200c811010141450398a418440190220203028900000018e1280001186000c03200c032008033400000000000000462a40000000000000046280502805000a00a00c00c00801f00180080100080000247314831040418440405850d001804c01804c01804e2a, 0x641500000038ca60000230c0e31040410c2028c11140281402800500500500500400e8a320440104830181828c0520c4100c81100c1414502906208064104060a0a2414831040418440305050c001401801401801003e003001002001000004800000388a60000230d001804c01804c01804e401190c810800008104c7000014e141800008118870000204331c00008110c70000c31502c006006013013006013900064320420000204031c00003381060000204621c0000810cc70000204431c00030c6407054005011005011004011801805c01805c01405e21, 0xc001401401801801003e00300100200100000480000611c050000230d001804c01804c01804e400194e810c00008008c70000206231c00008288c7000010e241800005410c70000c31502c0060060130130060139004653a0430000202231c00008188c7000020a231c00004389060000050431c00005410c70000e31901c190014014044044010046006006017017005017a000000000000002319064060c520c2200c81100e1414503148308803204403860512000000298240000230c0000004000004000006006006017017005017a00000000000000231d, 0x19064190180608310403204402850514083104032082028505120831040418440285050c001001401401801003600400600500e00400e80000040000040000060060060130130060139004453a0030000202031c00008100c7000020a031c00004381060000150431c00030c64150540a001001401803801003a000001000001000001801801804c04c01804e401194e810c00008088c70000206231c00008288c7000010e241800003410c70000150431c00038c641506406000004004a300002312000000284640000231f, 0x2a0a82a0501410430082418080c24602086100824180a1814480000008110c00008c3000500500500500400e8a32004120c04061a301483088032044030505140a418440190220183028900000010a1180001186051040410c202030d0a05020c4019041010244888140c2200824180806142400400400500500400c801801401801800c03a00400400d00d00400d8014014040040014042006006013013006013900c853a04400000ce2418000043890600001ca241900c853a04300001c62418000072090600001ca2418000053890600012322, 0xc4100c820808141448188201904101024288831040418440205050c001001401001401003200600600500600300e8010034010034010036005010005010005010801804c01804c01804e403214e8110000070a04500000ce8118000043a046000014e811800008094c70000c30c] seg5_9_7 (by decide +kernel)

lemma seg5_9_5 : OK 5 4 9 (stk 5 8 0x1000001011501000101170101151517060115151706011715170901171517060517155709) :=
  piece [0x280000290260000008509800000190a600e0d0000358184188201904101424288800000200c00000c00d000004509880000114c020e0000238d0520c4101061100c06141400000cc13940000331c051c1a00004b03000000c00000400c00e000000001000001001801401801805c05c05e000010e1418000043a0060000431c06816024000000003002000002800000000400000400600500600601701701780000438506000010e801800010c701a064000010a63806000009c183148310404184403818505000004298e01800002703000000000400000400622, 0x3000001003003800000000400000400600600600601301301380000538506000014e801800010c701a0581602420c4101061100a06141400000ca131000003298041c1a00004b03001800800400001c01e000003000001003003800000000400000400600600600601301301380000538506000014e801800010c701a0580e04409000c00c01401401402e00300300600600500c800000000c00800000a000000001000001001801801801804c04c04e00001d011980000740c060000431c06819000004298e018000027060640608310404184402818526, 0x12030310404184402018505000004088030000048200c7000011c0c1801800300300300300500984100c4120060614441040410460181850904101061100606141400600600400600a0108620806220404050a220c410104308080a142400300300400400a00a814030410082418060c14601040309040183051404100c4408060c14481040408c40183050c0410104308060c142800300300400400500a8620808308804030a0a000008228060000110a018000044094638340000d6060c4100c82080812144400300400400400600b800c0140100100300322a, 0x6415000000384a60000230c00180180640640100668000000000000008c64140280030010020010000048e62906208083088080b0a1a00300b80300b80280bd00000000000000118a81600300300b80b80280bd00000000000000118c80e1ca6190220082418100c1460398a418820190220202828a0731483104032082040505120e62906208083088080a0a1800300c80300c80200cd00000000000000118a900000000000000118a01400300300c80c80200cd00000000000000118c900000000000000118c00c0c00c0c041882019041014242888410c0209060201892e, 0x6407064005005011011004011801801805c05c01405e8000000000000008c641901831483104032044038505140c520c4100c82080e141448314831040418440385050c0000004000004000006006006017017005017a000000000000002312, 0x1502c0060060130130060139004653a0440000050231c00003408c700001ca24180000728906000020a611c00005408c70000202431c00001391060000202431c00001410c70000206431c0000339106000014e821800008290c7401194e810c00008088c70000206231c0000538906000014e24180000541847000020a231c00001410c700001c2441800001410c70000202431c00003410c700000ce82180000539106000020a431c00005410c70003e304, 0x1000653a0430000200231c00008188c7000020a231c000013890600000d0431c00007191060000150431c0000729106000004e441800001410c700016301] seg5_9_6 (by decide +kernel)

lemma seg5_9_4 : OK 5 4 9 (stk 5 3 0x10000000001010001111702) :=
  piece [0x600000214261000008530043800008e14000006401420000190a008000218c00c00802008100c4120040414400808208c02020a100404184401010504000c00c00c01001002600000860204000041002300000c4020400002180810000088008c6c700002ac0c1040311020183051204100c4408060a14441040410c20183050a0410104308060a1424088041880118285060000032004100001060104000041002300000860204000031008100000c8010400003100810000086020400004180410000088008c6c7000052c141040220c20186051804100c82080618145022, 0x800000800c0000288c7180000a239860000288c7180000a609c60000298e018e0000538d02c070418820104830141828c0418820184820141828a0418820188810141828904188202046201418286041882020861014182850000000002000002003000008509840000214c010e0000238d000000000200000200300000a609c60000298e018e0000238d000000000200000200300200200300f80f80fc000031c28200000c74008000086380d00060060320320320330300c030520c4100c81100c1414502906208064104060a0a24148310404184403050523, 0xa00a00c03603603700000c70a0a000031d0028000218e0340c80000190c700c0000138306290620808308807030a0a000006431c03000004e06030520c4100c82080c121444000000001000001001800005304e4000014c70107000011c680000000010000010018010014018074074076000018e1414000063a0050000431c068003004019019019019818060240608310403204402850514083104032082028505120831040418440285050c000003204a200000c850087000011c2800000860204000021900100004318018008001000002009009800001000400001001228, 0x580e070030620804120c04060a300c4100c2410080c1450188201888101018289031040408c40203050c0620808218404060a1400000100300100300440000190251000006428043800008e3410620808308805030a0a000008509860000214c018e0d00002581841882019041014242888000008002000008009000000000800000800c000029827200000a638083800008e340b01200000000100000100140000214261800008530063800008e34148310404184403018505000005304e4000014c7010706800012c0c000000003002000002800000000400000400626, 0x68000000001000001001801401401806c06c06e000010e1418000043a0060000431c068004004019019019019818060440901818820190220102828a031040320820205051206208083088040a0a18000002220c000001102300e00002385000001106008000082180200001902010e8000338c00c007002001000007008400600800800800c017106200c4120080624440e0620808208c04030a120c4101061100806141400300300300400a00a801800800400001c01e00000300000100300380000231ca3000008e628c0000231ca30000182728c00006380a31a0000a724, 0x400600601901901980000438506000010e801800010c701a000c01405c05c05c05e0602406000000000400000400600000cc13940000331c051c0000470a] seg5_9_5 (by decide +kernel)

lemma seg5_9_3 : OK 5 4 9 (stk 5 9 0x101170000010117030117011f0c0117175f050117175f050117177f1a0117177f1a1117177f13) :=
  piece [0x1a014030620806410404090a220000043080800000886020e000023848000010c800800006220023800008e0c0c4100c8208081414481840418440186090a0141040220c20186051804100c82080618145000300400400400400b8611008100c44030a180c410104300480a14281882020861010142848310404188012028506001801c01c01801c04e000000003000003002801001401801401803e00000300100200100480000601c8500002316001801804c01804c04e401214c83840000629c28000018a72200000621ca80000148732000028c6815001801801804c04c04e26, 0xe0380e0060183801820806220023050a2408201888100c14288820808218023050a1408202086100c14284820808310023050a0c0018018020020028054308804184402018505000c00c01001401802e00400400500500600d801001001401803803a000000001000001001801801801804c04c04e401194e830800005384c8000014e332000003394c800000ca732000028c701a07003070000000002000002002801001001401803803a000000001000001001801801801804c04c04e401194e830800005384c8000014e332000004394c8000010a732000028c701a07027, 0x403100811018512020188240080c288810102018840614300808200c22030a14040410460101850902020c020880c28301010611004061414003003003004004009800c00c00c01401402a00400400400500500c801801400c01801803a00400400400d00d00d8014014014040040042006006006013013013900c863a0a400000cc72a00000621ca8000018872a000007218a800001cc42a00000621ca800001c862a100c863a0a3000018672a00000621ca8000010e62a000007218a8000018e42a100c863a0a2000018e32a000006390a8000010e62a00000431ca800026316, 0xc220106110080614140000082400c00001110031c0000470306208064104040c0a280c4100c820808141448188201904101024288830880418440205050c0430808310024090a1400000622040000020c220000004418400000088640000002320803c00014e120000083088000001902200f0000238c03088041844020105040430808310024010a04000004119000000190220000004119000000088640000002320803c00014e020c4100c820808101440000004641000000110c801e0000470801002004003003003003003008820104041880c28c0100c20208406145024, 0xa0000044080600001048018e00002381831040410c2020a0518000004180220000088008c00003080820000088008c00004080431b0000a7140430808310024110a2400000441840000010c810000006408800000110610000006120803c00014e2206011008310023010a0400000640082000020c0208000044004636380000d60208201888100c10288020808218403040a10001801802002002005c3088041844020d051c0430808310024190a34000004418400000190220000004418400000208610000008308803c00014e3208610106200480a14181d, 0x6008008008008017000002301040000090021800002019040000100811800002020862600014e180c410104308080c14281882020861010142848218404188012028506000001190020000048300800002090031d0000670a] seg5_9_4 (by decide +kernel)

lemma seg5_9_2 : OK 5 4 9 (stk 5 6 0x10117000001011703011701170c01170117030117177f0c) :=
  piece [0xa41882020c400985428b000800a00c00a00c01f00000180080100080240000300e5180000a031c20000862c003003009803009809c800229d06100000a70190000029c46400000e32990000028ce640000518d02a0d02a002002802803003007c0000060020040020091cc520c410106200502a14580060060130060130139000653a0c200001ca03200000728cc8000010e53200000509cc80000a31a0540060060060130130139004653a0c300001c253200000519cc8000010e5321004653a0c200001ca13200000538cc8000010e53200000429cc80001231c04c1c04c1a, 0x1c0681c00c00000c8009400008c240000100508c00008c18000001000005004004800000c0040080040120000100638800008c58005006017006017017a00000000000000231a054005006006017017017a00000000000000231c04c1c000c014014044044046004006006019019019a00000000000000231c070030c520c2201043004e0a1428314830880410c013830509000004014c1000023060000000004000004006004006006019019019a00000000000000231c0680000180719400008c1838c4101061100a184428050280500000180080100080222e, 0xa0831040410c20282850908310404188012828506000000401800001801a00400500500600600f800000c0040080040120000180719400008c580060060130060130139000653a0c2000014e03200000538cc800001c853200000521cc80000a31a0540060060060130130139004653a0c200001ca13200000538cc8000010e53200000521cc80000a31c04c1c0680000000020000010018000000004000004006005006006017017017a00000000000000231c0681a0140000000000020010018000000004000004006005006006017017017a000000000000002320, 0x9000003010a1000023060a20808308804031a0a0500a003003803003803809c000000000006006005002002802803003007c0000060020040020091cc520c410106200502a14580060060130060130139000853a0c2000014e032000007290c8000010e53200000509cc80000a31a0540060060060130130139004853a0c3000014273200000521cc8000010e5321004853a0c2000014e132000005390c8000010e53200000429cc80001231c04c1c0010014014044044046005006006017017017a00000000000000231c07003070030831040410c01282851f, 0x280300b80300b80bd00000000000000118d03402834028410c0408062201890c08218404080622830509000003010220000230600000180080100080220000080428400008c58288241808308806130a2a002002802803003007c000006002004002009000008031c60000462c003003009803009809c800321d06100000870190000039466400000a721900000214e640000518d02a003003003009809809c802321d06100000e50990000021c66400000a721900000214e640000518e0260e0261464010201888063430290611008218026050a1414830880410c013030525, 0x1004433a0c200001c223200000708cc800001ca13200000429cc80000a31c04c1a001001404401404404605] seg5_9_3 (by decide +kernel)

lemma seg5_9_1 : OK 5 4 9 (stk 5 4 0x10000010115010115155f01) :=
  piece [0xa00000612004000008c8010e00002381831040320440205051406208064104040a0a240c4100c8208081214441882020c22010282860000010c240000002219003c00008e14000004408c0000010c240000004320400000088830000002219003c00014e12000008208c00000188240000004408c00000188240000004309003c00014e3003000400c0080000140190c410088308081c146818820190410103828b0000008c82000000241880000008c820000002220c000000886400f0000538703104031048020185110620808208c04030a120c410106110080614141f, 0x2000c00c00c00c01002610403104801818511041010411806061424104041844018185050000022006100000c4009000004100610000088018400002180241b1c0000ab030410082418060c14601040309040183051404100c4408060c14481040408c40183050c0410104308060c142800300300400400400b86208083088041a0a38000008208c00000188240000004408c00000188240000004309003c00014e34000006408040000188202000006408040000188202000004308083a00014e32000002220c000000886400f00002383031040418440201851e, 0x40000000000000046380987298640880408062401850c0e6290620808218028050a141cc520c410104308100a1424398a41882020c400a014283000600c03200c0320334000000000000004634400000000000000461402800600c00c03203203340000000000000046384000000000000004618018180181801831040410c2020a05180611008100c44110a280c4101062004822144800000c241000000320440000008612000000208c8000000c2410000002190201e0000c711030030201882020804288010104100c40214200808308042010a08040418801100852c, 0x2c00280300b80300b80bd00000000000000118d02a00280300300b80b80bd00000000000000118e0260e000600a00a02202202300200300300c80c80cd00000000000000118e0380186290620808218027050a1418a4188202086101c1428486290620808310027050a0c000000000800000800c00800c00c03203203340000000000000046380d00000300e1280001183000600c00c03203203340000000000000046380500a0000018008010008024731483104041880140a851600100180640180640668000000000000008c681500100180180640640662a, 0x200300c80300c80cd00000000000000118d03402862144301020188c062430310a2184040806238305090000050182400002306000000c0040080040120000100638400008c58004006019006019019a00000000000000231a054004006006019019019a00000000000000231c04c394c32008100c46031a181cc520c220104300500a1428398a418440208600a01828480000280c7080001183000600c03200c032033400000000000000463440000000000000046140281402800000200000a0080090000018008010008024731483104041880140a8529, 0x28c811008100c46030a1814831040410c01302850a0a41882020861018142848520c4101062004c0a1418000001005000004004800000c00400800401200000c4728000008c58005006017006017017a00000000000000231a054005006006017017017a00000000000000231c04c1a000c01404401404404616] seg5_9_2 (by decide +kernel)

lemma seg5_9_0 : OK 5 4 9 (stk 5 1 0x0) :=
  piece [0x2a0c4100c4408080e144c18820200620901c287031040408c40203850d0620808218404070a160000041190000000886400f0000238383104020808320185180620806101044030a280c4100c40204806144818820188240100c288831040408062201850c0620808200c24030a140c410104118080614241882020c020900c283031040418440201850500000308880000004432007800011c0c18820188202100428803104041040320085080620808308044010a080c41010620048021408000010221800000110c801e0000470100000110c801e00002700000000002e, 0x110620808208c04030a120c41010611008061414000008612000000310480000008612000000120860000004432007800029c0c18820104830101828c03104030904020305140620806220404060a240c410102310080c143018820208610101828500000088640000004119003c00008e0c000006408800000208230000006408800000090430000002219003c00014e020c4100c412008041440188202082301008284031040418440201050400000308880000008232007800011c0801003003002001001006e18820180820901c28b0310403090402038522, 0x60c4100c4400480a1448188201888101014288831040410c01202850a0620808218404050a120c410106200480a1418000008232000000311020000008232000000118880000004432007800029c1418820110610103028c031040320820206051400000118880000004432007800011c300304100c4101060214401040410403180850804101061008602141010404188011808502001801801001003005218820090620103828e031040220c20207051a06208064104040e0a2c0000023110000000886400f000023870310403104802018526, 0x100000023110000000886400f0000238200400800600600600600601308201040418c0c28c020806101043030a2808201880408c0c289020806209003030a2208202040310c0c286020808200c23030a1408202082300c0c284820808300823030a0c082020c2200c0c28280140040000120180270c410106200481a1438000010620800000410c20000008640800000220c20000004821800000110c801e0000c70d0000041882000001043080000032082000000c4408000002190201e0000a71c0000021840400000c410100000218404000004620100000110c041c0000a720, 0x34000010430800000418820000008830800000311020000008640807800029c700000102300800001190021c000047030620806220404060a240c4100c4408080a1444188202086101018285031040410c2020285090611008310024050a0c000008110c00000184440000004119000000088640000002311003c00014e0a0c4100883080818146018820190410103028a0000008c440000002219003c00008e180c2201062004802140800000c41200000021848000000c412000000110c80000004622007800029c04188201888101010288031040410c20202051e, 0xc220100000110c041c000047030620804120c04060a300c4100c2410080c1450188201888101018289031040408c40203050c0620808218404060a14000008110c00000184440000002220c00000104830000004119003c00014e0c000002218083a00004e0200820806209003020a2008202082300c08284020808308803020a08005001000004806009c30880418801206850e00000220c20000008640800000220c200000048218000001188801e0000a71b] seg5_9_1 (by decide +kernel)

public theorem balancedExt_5_4_9 : BalancedExt 5 4 9 :=
  balancedExt_of_ok seg5_9_0

#print axioms balancedExt_5_4_9

/-! Replay for 6 rows, list bound 5, palette of 12 colours. -/

lemma seg6_12_30 : OK 6 5 12 [] := by trivial

lemma seg6_12_29 : OK 6 5 12 (stk 6 6 0x10001011700000101110111111703000101150115151705000101170117171706000101170117171738000101170117173703) :=
  piece [0xe0030a32082029062004c0a141804, 0xc538c24000194e131000065384c400031ca309000067284c4000198e1214000663848500039861214000e33048500030ce10140006639005000198e4014000e61900500038cc4014000c33902500030ce4094000e33102500039864094000c33902500038cc4094000c33900500038cc4014000c33848500038cc1214000a638c2400028ce1310000a3384c4000398a3090000e3284c400030ce12140006730485000198e1014000c33900500019cc4014000673102500038cc4094000c71902500030ce4014000e61900500030ce1214000e61848500029cc3090000a7184c400029c61310000e530c2400039461310000c718485000198e1214000673040500031c64014000663900500019cc409400066390253c0006a701, 0x3088052086101014284821840520c220100c282800600600800800a00e0171043080a410c2029a0538002802802002802802006a00800800600800901601681400800800600900801601680c00400400500500500d00d8243400c1882021462080822148400300400400400400700b80100100100100100300322104409000c00c00c01401401402e184402906200480a141810c2029061100806141400300300300500600600b80c00400400400500500500c8821840520c4009414283032082029061100a06141400a00800800a009009019801001001001401c01c03625, 0x1e01e00a01402802804708202146208063814b000300400400400500500b800c01001001001801802e030700302020c4500440a14880808311420102852102028c4400440a1448080a31102010285110202904300440a1428080a410c2010285090202906200440a141800a00a00a00c00a01301e800c00c00c01001401802a00400400400400500600c801001001001001801c03203002802802002802802006a21422180a4184403018505002002001802402005805a030143800c104041944100c2429082080a320820184851100400380480480380480ae28, 0x3003003003003003008862080a40018530082080a30018528083080a20018524083100a10018522083104a000185210a20808300185180a30808200185140a31008100185120a31048000185110a408062001850c0a410061001850a0a41046000185090a41804100185060a4184400018505000c00c00c00c0100100261e] seg6_12_30 (by decide +kernel)

lemma seg6_12_28 : OK 6 5 12 (stk 6 5 0x1000101170000000001000101170300010117011701170c000101170117011703000101170117013f0c) :=
  piece [0x2400010c25010000620940400008ca011000065080443800008706000001002003804c03805a00021801188000860886500021801194d800019cc4000194e1300000a3384c0000194e1218d8e00001ac0c29061100a410c0131a05380000640980500020c2601400064098a239000067340a41844029043004c0a142829061100a410c01303050900004430065000110c0284e000011c180001100708c000a700486363800004b0502805003002c03003003004408e190220148100c45030a181062080a410c01282850a083104052086101414284841882029062004a0a14181f, 0x30e0030d003062080a410c01202850a062080a410c202028509062080a4188012028506003c0340400400540400b200020cc1114000643044500010c060940008600465363800008b050000640182500020c060940008600465000110c1194d8e000022c0c00019801114000c30044500021801194000860086500021822194d8cc0002ace000300300500500500700c8a41844029043080c6814e0000110c009400082300250001902611400086080453a0000873400008510c2000029043080000430142400021461100000a41844000008ca011000030cc819, 0x6818a32044029043004e6214c8000090460140002430c05000043310a60148100c43032a1818a3200a410c012828d0a0c5190220148218027060a1218a2080a4188012828d06024060410148308803031a0a0500a00480480300580480480c400600600800800c00c0171062080a410c2029a0538002802002002802402406600400400400500700700d801401401401401c01c03e0003206221c00106188870002988311c000e02a044000380c8208000e0414820003208538800068288e4000380c3110000e031444000380c8208000e0320442c0001871b, 0x51802410000ca00904000510023200014600904000328024100008a008c86600018e700c8029020188606343020c2029062004814242406003002c03003003004408e190052040310c0c686041844029043004a0a142820c220148218025060a1200000200400980700700b40003118050800086601420002190c509c8000339900002190c500000c86014400033100511c0000338304288610148008866310a7000010a100c4000128043200008a100c80000c66210a02902018860644302904301482180250512140008000040020020020044531061100a408062398851d, 0x120101444184020c0a300405190410083028a00060060080080080080150440290201886061430104052086008c1428502080a410c2018285090410148310023050a0c00480480300480580480c400600600800c00800c0170c82080a40806229905380000c31008500031040194000a4198220002146608800064100250002184019400066100853a390000eb3201410c052040310c0c48602184052040311018284801e01a02002002002a0591061100a41880128285060000a32182000021466080000c41844500021861114000851982000019486080e8e000032c141e, 0xa018700c410106510404090a420c410146410404090a220c202906200461424240604101065104030a0a44082028c820806141448080a418440106090a01408062290201060530020208a308041814a008083288201060516, 0x290c200c000c510c04000110a600c0008530023000110c028c000a620803000308a30100004521803000218a008c00044300a30001188028c000a230064000288c0190000c22806400031440190000a230064000308a01900008530803000298430100008229803000290c008c00082300a30003148200c0004628c040002888600c000c428023000208c028c000c2200a3000288c01900004628064000308a0190000a610064000218a200c000a230c040002144600c000a6200230002184028c000c428803000114c3010000a4118030003148008c00086100a30003104028c000a610064000118a01900004530064380005c701] seg6_12_29 (by decide +kernel)

lemma seg6_12_27 : OK 6 5 12 (stk 6 8 0x1000101170000000001000101170300010117011701170c00010117011701170300010117011701170c00010117011701170300010117011701170c001101170117111703) :=
  piece [0x1a0629062080a4188013988532000800001801401402402a398a4188202904308106814e000019500104000c8100670003204029c000c8088a73a0000873400008609c4000029c20110000653844600011007098000a70044600029c01218000863844000029c011100006509c46000110e0098000a70804600029c01218000a7080860001a3320c429864088052040311c0c2860629062080a410c01382850a0c520c410148218407050a1218a41882029062004e0a14180002190111c00086404e000029c44080000a711820363800008b05000000001000001801401216, 0x782d4941c8530c22014821840c340a7040000000000000046682d4941cc520c41010a31040c1c0a5840000000000000046381c068018700186814831040520860098142850520c410148218406050a1214831040520c400981428300002280e130001440384c00053802230000ca7088c6c700001160a0008000040020020020044530c81100a4080623988519, 0x340000000004000004004006000000000001001001001801c01c01c01c0740740760004acc7510001285848a000429693100010959cca00042561328000e9590ca0004a1643280016931d44000425612280010a5a4c40004a16732800128584ca00049d6432800109590ca0003a4cb4280012b391460004a04b3280010a4ac86000424eb2280010912c8a0003a4cb2280012832c8a0005a4e45180010912cca0004292b218001283ac8a0004a04b2280012732c8a000424cb228000e95910a0003c305, 0x18800600600a00a00e00e01b018520c410148218406340a7000400400300400400400b40040000040100100100150018000020020038038054000749448200019053888000131524400014e44a04000641524100019074888000749444400019053904000131528200014e44890000641522200019074888000641d2411e0000d38e08398a4088602904308126814e00003a4a2410000e92150200032127208000c829c44000320a9208000c83a44400029d22220000c84948200032127110000c829c8200029c89120000c82a444000320e9110000c83a4823c0001c70d, 0x3208510c05204031140c48604288610148100c46060a12000088601420001188c5000010c20142700000ce0c0008000040020020020044530c82080a40806239885340c520c220148218027310a640000ca0384c0005180e130000c87104c6c0000ce6214c3200a4080622818d0c0c520c220148218027050a1418a41844029043004e0c1424000114e019800045380c138000047060000a720c2000029c8808cd8e000012c140a01400000400800e01300e016801001001401401801c03a1c, 0x1002004c03803805a00019427118000a309c46000190e0118000a71006600029c40218000a7088663a360000cb310000a70046600010c07098000653844600029c61300000861942000021867080d8e000032c1421443080a40806231905380000620980500020cc111400044098050002082601400064304450001944600400065300410002182010c00086080453900012708] seg6_12_28 (by decide +kernel)

lemma seg6_12_26 : OK 6 5 12 (stk 6 6 0x1000101170000000001000101170300010001000101170c000101150001155711000101170111177712000111170117177703) :=
  piece [0x210432040508c440140c288841882029043080a0a1424000208c0194000433008500010c26214e8d80001ac1400010c062140004330485363a00004b0308418820290430808281460088602846220080c145000300400400400400400b8830880520c4009444289021902028462200a06144400900d00b00900d00d01f800044094600001902500800010cd00001148600c0006611005000308640140006030885000308830140008230c0500010066214000453100300019882014000c220c0500018046214000c219005000208660140004019885000100c3214b000079c0c18, 0x700001c6541820008194060800110600ce0004404c339d0000439a000a00a00c00c00c02202320e629062080a410c2049a0538000104480e10002a4e04100010939444000490e02a0000a9380880002a427220e800031cd000028cc8380000a3020c700040c0621c000883006700021d0618000105018670003140819c000a3020c700028d0031c000c72a08000041c4530000105218e00003a08618000068cc82c00c2c04420c410148218405050a120001066008a00031180428000c41310a746c0000d60a01800800800800800800c019106110085188202888515, 0xe00003988028800087280c2000098e42880002621ca23a1e00008b34001001001401401801c03a31483104052086101cd029c0000611c85080010e501820007310050800184439427400010e6800020e521820005400c7080020e0298200071a0a609b1c0000458185801800602c01601001802803f14831040520861018982950000331c0510000ce50184000139466100004e32984743c0001164c0c850880508c440180c288800401800000401801c01d01800800a00a00a00a00e01d10a610c2028462200e06144400400500500500600f00f8e629062080a410c2041a051a, 0x28041010a310403140a4808202146200462214881040428c4100c4429082080a410c2018a05180220148100c43110a28082029062004622144800300400400400400500b822180a1188802018511062080a410c202028509003805004003c0400480b6000208c01940006230085000188c0214000462006500010cc0214000460906500010c26214e8d80003ac1410c8028462200806244400018806214000430188500010cc1214000620188500010c062140006230485363a0000cb0901400e01401001000f01202d800c01001001001801c03229062080a410c2031a051d, 0x1c08398a4188202906200520a141800009c49020000e11240800029d200a0e000019c140000000000020010010018000000004000004004006006006007020020020020a0000000000000023380d03800c41cc520c410148310029090a1400004e9009000070a402400014e24850700000ce121a000000000c00a00800000900014e050820008500454800214011d200085082749b1c00004598818018180181801820808510c2018a051c, 0x60050040048000e928502000320a7088000862a44800029c49404000c82a441000320e9088000e928448000320a7104000862a50200029c490a0000c82a422000320e9088000c83a4413c0001a702] seg6_12_27 (by decide +kernel)

lemma seg6_12_25 : OK 6 5 12 (stk 6 8 0x1000101170000000001000101170300010001000101170c00010115000105571100010117000505570c000101170115155703000101170115155711000111170115155703) :=
  piece [0x19000001201401000401e0230000c8539800003200e530001c80288c00033940430000cc729000003380a430001460390c0003200e530000c87014c0007188a6000018e229000002c664160629062080a410c20393052a000067404c20002a06638800068304e20002a0c3388e8e800022c98214c30880508c4401c0c2888629062080a410c203828509000082400c70003110011c000820a0c73a3600006b050000008018014030034036398a4188202904308106814e000029d0030400088300e5000414c019c00088300a70002202629ce800029cd014, 0x6416000000000400400c008009018629062080a410c2039a0538000086380a100019ca031000067094c400019ca021800067094863a0000a7340c520c410148218407050a120001040418e00062202239b1c00002582806000003003001801804805c429861100a1188803930534000043218a000010c06214000c30102500011880194000453106000011804194000820186500010c0621400043300850003082428000066090a000016311, 0xd000011461200000a218480000094602080002428062000184a0110000a200464000088051900004508c80000288232000002500c8200009005188000a208064000184051100002201464000088a019000078cc829062080a410c2030285090000a338046000208e029800064380a600018827298e8d800022c14000002003003006007008800800001801401402402a000218a70800008339426000190072980006728086000218e5080000670148600028c070980008101ca60001900729800064380a60001430a, 0x6406041882029043080a0a142400900b00d00d00900d01f800046010a10002980410400066110a1360000672a0000651188000020c4628000022018853200006705000022014640001040519000062094800001102518000020cc800010c06214000620188500008c46280c800019c3000031444180000c52046000019844280c800019c240508310405208610145028c021900508c440101848a021902028462200a06144400300400500500500600d8a41882029043080c6814e000019c45300000e3114c0000218671000008619ca23a3c00008b1a, 0x1100c20c410148218405140a30086401423110040612281062080a410c202828509083080a4188012030905083080a418801211092104800300400400400400400b802402c03403402403407e00400400600600500600e88c00200201101100001201283000021820194000c3080850002982418800066090a2000194262080006521841000114c4184000a221861000188c428400043218a10002182028c000c50808300028cc020800066200a200028cc0208000653008200018886284000a33104100010c8628400043310a13a00028714, 0x90650080004508c04000284430100004028464000284620100006128804000080451900002428c0200011461010000a11880400010025190000a110c04000184450100002011464000080a219000078cb029043080a4188013088512000040218a300010066214000c019025000098830140002531003000098640140008219805000100662140004030c852c00012705] seg6_12_26 (by decide +kernel)

lemma seg6_12_24 : OK 6 5 12 (stk 6 6 0x1000101170000000001000101170300010001000101170c00010115000105571100010115000105570c000101170001177f12) :=
  piece [0xc8000298e9400000a6024e8000498071a0000a9380c80002a127300000a901cc800039409320000a6024e8000299203a00012519d0000032467400c800059c30030440c0a41882029043080c281460190a02846220080c3450030000830184500018806214000833044500020c061140006201885000188c1214d8e800032c8400300500500500500500d8a41882029043080c281460190a02846220080c345029022180a41880130885120642882028462200c06144416, 0x190731483104052086102014284800032850700001020418e6400008e0a14c7204430142311008030a2200010a641c0000428106380020a0308e000441805380010e831400004400c538001880414e000428106380010a8018e0008208c70000150231c0640002ce1800000000100200200300348398a4188202904308126814e000021920384000c9380880002a4e0320000a909cc83a00008734000085320e00002140831c0010501847000220c029c00087418a00002200629c000c4020a70002140831c00085400c700041046380000a8118e00001630f, 0xc8398a4188202904308100a14240001942838000081020c73200004705000086024e100032407220000a901cc80002a4e1320d8e000022c0c00019cc828000064418a70002140831c00088300a700019d0628000088018a70003100829c00085020c70002150031cc800049c3003000000c014018000020022398a4188202904308104c14a80001a0c0284000a3400c70002150031c000850a0c73a0000872600006429cc000019007298000e40142600019ca0218000663948000019c05218000a301c860001900729800064380a600038c2530000087094c000016310, 0x640000ce50188000331c05200008653988000221ca600000ce0290c000231ca400001460390c0003200e53000088539806400024e1818a41882029043080e0a1424000110273000006101ca63200004705000000001400801801c01e398a4188202904308106814e000019447400000c81a440000320a9100000c82a4e23a3c00008b3400004629c8000010ce52180006401ca600019ca0218000463948000019c05218000a301c860001900729800064380a60001230d, 0x1a0000429907000010a0418e0008280c338001106014e00043a0c500001100314e000620105380010a0418e00042a0063800208331c0000740cc500000b199058018220018020030030028030074629062080a410c2039a0538000067094c000038c253000008619c2000021867284e800021cd000000900a00800200f0118e629062080a410c20413052a000068300a100028d0031c00085400c70002142831ce800021c983100002521860000088c4194000430188500011880194000253106000011804194000820186500010c06214000433008500012312, 0x100200200300348398a4188202904308126814e000030920384000c9380480002a4e0320000a909cc83a00008704] seg6_12_25 (by decide +kernel)

lemma seg6_12_23 : OK 6 5 12 (stk 6 5 0x1000101170000000001000101170300000001000101170c000000010001011730000101110111113703) :=
  piece [0x310a3104031148101c7029a0629062080851882038e052c000000800800800c00c016398a4188202904308106814e000021c05304000870142600004334000c00001001001c01c02a000000002004005003005800068324070000233107041cc520c410148218409340a70000150031c40005400c238000219a058000150601c400054180239c00002381838018061062080851880128885220831040428c4101444290841882029062004a2214482086100c4520405050a221062080a410c01282850a083104052086101414284841882029062004a0a141826, 0x604418062080a420189300831040428c4101460294041882021462080a241488190410148100c45120a30000088508c00002204a3000004a219000001214620000088328020004104a301e000063890000228c202000144308087200008e1402800800800800800a00a019002002002002003003006c520c410148218406340a70146410403114810187029a0520c41010a3104061c0a58002002802802803003007c629062080a410c2039a0538000066010a10001980409400010cd00050050060060060060108b01c000800800800001001001a1f, 0x2206208085188202088521062080a410c2020a0518043080a4080622088514062080a418801208851206110062290202028511043080a408062201850c062080a410c01202850a062080a410c202028509062080a418801202850600100100100140100140320002082500c000440940339000047050831040428c4101450292041882021462080a221484190410148100c45110a2800004a30088000510c0121d000023888320805204031100c486032082029020188a0c14240002082518000044094600002044500c00082094600001102518000024114033c0000c723, 0xa10221806428820286052408110c032144101424290831048009480188a12145018824004a400c450c0a220c811008508062281850c0640880428403114182848000228cc4000010a33040000228cc409d1e00003583000041180328000866010a0002184c429d1b00003581832044021420188a2414a0204041944100cc068c00001208a30000104328027800008e24102200c85104042212141202080a120062198092204400400400400400400400b861100622902020605300620808510c2020a0528062080851882020a052406208085188012088525, 0x18110c8028c80088a1214500886401464004450a0a240443200a32002228605110000851982000028c86080000451988000011466204e8f000022c300000904518000044284603c0000470a0000a330081000194c0204000a231023000114c020c00046200a33a3c0000ab09062080a120062212092100006428022000110a0184000a41006100009460208e800021c6006062080a410c2021205280010010010014010014032000208c0194000433008500010cc021400082300650002186011400082198253a390000cb16, 0x181483104052086101814284852040520c40090186828000020ca20800040518880000104a3200000a30888000021462080000a118880003004a22000004128c8000011423200009181852040520c4009088690824060310405208610101828500060080080080080080170443200a3200222818506000083118a000018886280000451988000020c4628000043218a000018826214e8d800032c14000214c100c000a6204030001188028c00046204a3393a00008b13, 0x518482000010a11880008028c41000100652040000228c81000214230080000228c8100010025190000021948100012301] seg6_12_24 (by decide +kernel)

lemma seg6_12_22 : OK 6 5 12 (stk 6 8 0x100000101150115155701000101150115155703000101170117175705000101170117175738000101170117175703000101170117175705000101170557575738) :=
  piece [0x2002002002002803806c00a00a00a00800a00e01d1c0520c4100ca4104061c0a6814831040428c41018702960000229867200008c519c80002298672000140619c80005304672171b0000558e000400c00800001401801918a41882019482080e3814d0314831040428c4101c702960000231c88280008e6220a000231c8828001807220a0006384882971b0000558e006005001000004806009809c621461100a41844038d051c0000463910500011cc44140004639105000300e4414000c7091052e360000ab1a0044018018020020070072394c410c2029061101034147019, 0x8083104a0101852102028c412004061444080a410460101850902029061100406141400a00f00f00f00e012027803c03803000c06007009e188201948208083814d0188202146208083814b000e01401001000f01202d800c01001001001801c03229062080a220c2031605380a41882028c82080c5814d0000188a639000062314e4000188a639000065018e4000194c1390d8e80002acb003070030410106228403050a42082028c4408060a1444104052086100c14284800600600600800800c0150020020020020020030064410c2029061100a06141423, 0x304a0e629062080a410c01502850a128398a4188202904308140a14244a0e629062080a41880150285060000ea400c938000027050000ea400c9380000270303003030030a41882021443080c2814a029062080851882030a05240a41882021462004c22148829062080851882030885210a41882029043080c28146021461100a40806230885140a41882029062004c2214480000904500c00008c440001140309000008cc00c00c30030030831040500085200a31040400085100a41040300085080a41840200085040a4188010008502000c00c00c00c00c01002631, 0x31ca320440290201890061430398a4188202904300500a1428398a4188202904308100a1424398a4188202906200500a141800021c28018e400009c140000000060040090050098000872a00600002331107314831040520861024d029c00005400c438000119a0000649c0541c0000138188398a4188202904300520a142841cc520c410148218409050a1220e629062080a41880148285060000c9380a83800002705000000001400801000c016424e530c81100a4080625188534128398a4188202906200546214c80002a0c901c00008cc4424e530c81100a4080625018523, 0xc80001988701400008cc41c0c520c410148218407340a700000cc0208a00004668000800002001003003003c00000400400c012010015000000001002002801802c0005419203800011988580e000054180439c0000138187314831040520861020d029c00004380a330000119a00618a41882029043004e0a142831483104052086101c142848629062080a418801382850600006609c053900002705000400002402401c01c03a398a4188202904308106814e031ca3204402902018906214d0398a4188202906200506214c80001988701400008cc427, 0x28410c20188a4080a1814c020c41010a218405140a501062080851882028a052408310405208610145028c0000510464000008a1190000012144301d0000338a000800800a00a00a00a01d14831040520861018d029c0428c220148100c46310a6814831040520c40098c429900001208a01800011988428c220148100c46030a1814831040520860098142850520c410148218406050a1214831040520c400981428300002284c021c80001382800c00c00c00c01c01802f18a41882021462080e3814b00040050060060060060108e629062080a4188014188523, 0x85100230002904008c00045180243900006701] seg6_12_23 (by decide +kernel)

lemma seg6_12_21 : OK 6 5 12 (stk 6 5 0x100000000010001011701000101170117171706000101170117177703000101170117177f38) :=
  piece [0x64380e629062080a32082041485310000e430505000120c509c00046414270001190129c0008730905000404c511c000c1414470003050229ce400041ca400031c80414000e620105000120e0298000e8008a6000218e241400107008a60003a002298000863890500021cc2414c400049c1819018060e0060410148308803030a0a007005007808007807813c00600800800a00a00a0190e000e00a0060180200200311062080851882028e052c000003290c2000014833080000428cc200000ca430800065204c2000190a13087ce800032c7003001001001001001401403219, 0x800800800c00c00801b002802802803003002007c7014831040329041018642988520c41010a310406190a52002002802803003002807c00a00c00c00c00c00a0211c0629062080a32082039485310000a2200c3000098830140002430c05000090c019400045204c3000300830940008030c25000200c119400040ca419000800800801001000001a31483104032904101c642988629062080851882038c8529000000800800c00c00801600600600600b00a000010800000801001400c000016000229213a000089504e80004192151ce400019c8c19, 0x3400000a621c40000314e4100000a621c4000430c27100010a338443c00014e70130220480a018100c4129002060a600404104a300818294010106128802060a480404188a100818291010144120c02060a300405184820081828a010146220402060a2404052046200818286010148218402060a14002802802803003003007c01c01401e01e01e02004f00180200200280280280643200380280180800800600c441882021462080a3214a400900b00900d00d00d01f801001001401801801803a29000800800004404404804a0606406001001001001401401003229, 0x70000114c74100004831ca4000120e531000101394c400029868010f0b80002ac680000186741000008394c400001867410000c119d040003206711078b80002ace0050c820c41010a310405110a4200000700500680180b80bc520c2201464104062a0a6414641040520c22018a829605208610148218406260a54005001000004806009809c621462080a41844038d051c00002629c82000094c438800024298e2000310a1388000e4304a2000290c13880008519c023c0000e714, 0x1a0520c41010a3104061c0a5800004851984000431461100010a61844000129864100004c519040006014641000148618445c0001ce380010030020000050060064621460094830880605126818a41882021462080e3814b000029cc408c000a6390230000984728c00026110e300009cc428c000e0310a3000314e408cb800039c70030a410c2029043080c0a142400a00200000900c013013800025118e300029c4608c000a611c230000984728c00027310a3000380c428c000c511c232e0000e711, 0x4741526000120e5498000474152600038105498000e8095262e360000ab1a0e629062080a320820407051600002731105000098e44140002639105000384c4414000c701105360000a70e0e00500c3806208083288202048521062080a3208202048511000c00c01001001001c02e20c220148218405340a701043080a4184402990534001001001001001401c03629043080a410c2031a0538000005310e300001cc428c00005310e3000284c438c000a7310431e2e0000ab17] seg6_12_22 (by decide +kernel)

lemma seg6_12_20 : OK 6 5 12 (stk 6 5 0x100000000010001011701000101010101011706000101150115155709000101170115155f11) :=
  piece [0x120001043018a000220c0628000883304a000410c0628000883018a0003208c129d1e000065828060c41010a310404110a42000004004002002007008441882029061100a6414d020c2201464104052a0a641062080a418440295052c0000c428c22000290c3088000a400cc2000194c2204000c518881000288033040008600865000208c30940006430825363c00012b2a000064100c50002086031400064118250001904031400082180c500020866094e8f000032c9820c220146410405090a220000c46010a00031188129d1e00002584841882029061100a06141417, 0xc809062080a4184402018505002001002002003403806200011864094000433102500010cc021400064300453a3c00008b1c0000821980500019046014000821980500011066014000433100500010cc121400044184c53c3a0000eb030000622840400010ca1010f000011ce000019040314000831182500030c4409400083118250001904609400064100c500019844094000661008500021860114e8f00004acd000010cc121400043310050001106601400044184c53c3a00008b0e, 0x240000864014200041006508000c4401420002190050800088019426678000156180c2029043080612241418820214620808281490188041944100c2449083080a410c2018c0914062014641040309122205002401e02e0240240240670c410148308804320a6800200200200200280280646400400200680400400700c400600800a00a00a00c01b0000c86080a7800004e700b000021980428000866204a7478000096121062080a41844029905340000c31100500019844014000c30888500030c4401400066110050001982221400064308053c350000eb1d, 0xc4184402904308080c14280001904128000083104a000011023280f0cc0001ac1800800400800800e00d018800023208a000009043280f000011c70000204432800008208ca00001848228000023208a000009043280f000029c0c208610148218405340a700000c81114000041046500001481100600042844018000c81114000022046501e0000639a0410c2029043080a0c142800008c822800002410ca03c0000470600c188202146208082414880000148208c0000428c220000144309000003288240000104508c0000428c2200000c850880000410ca11f3c00010b16, 0x1880104a00043004128000c851182000428c4608000c85118200051904608001483118200032808608000ca021846e780002567003000600600600a00a00c0170001022194000020906501c000023830000328820200014620808000328820200008a3080800021942021e0000539c00a01820808328440185052404101065104030a0a44082020ca20806121484104051902200c2828a02080a32082018505120410146410403090a22082029061100614143001200f01701201201203380100100100140140100323400100100100100140140321c, 0x19422010000a30880400019422010000251880400008ca2010f000029c0c38000c00c00c01401801402e04] seg6_12_21 (by decide +kernel)

lemma seg6_12_19 : OK 6 5 12 (stk 6 6 0x100000000010001011701000000010001011706000101170001013f18000101170117173f06010303170117173f06) :=
  piece [0x240482080652082018c0530041010a310403180a50001802002002002002005c308805104830101828c0310405190220102828a0310405190410102828903104051904101024288831040520c2201028286000002844320000081114600001102518f99800035850308805104830100c284800600800800a00a0080190020028028028028020074520c410148308806230a4a0000c440142000046461c041882028c82080a5214c40002888100c0006228404000104a30100008128c023c00008729000000c00c01801800c02621, 0xc20c4101483088050a0a1800010a33002000520cc00800086521820002194c408000ca611026a78000156140000866010a00031180428000866204a00021980428000c46010a00031188129d1e00006584841882021462080a2214840001106031400083100c50001106609400044180c500020c4031400083118253a3c0000cb110181882021461100824149018820214620808241488188202906110082414500001102518000085088600001102518000085088600001102328000083088a03c360000cb13, 0x520c41010a310406190a520018020028030030030074629062080a41844039905340000a6204e00003148138000086094e03c0000673206400010ca620000043290c038000047060028000008030030028052314831040520c2201c6828e0000439825000010c709400003218e5000010e2094c7800010e3400008c800ce00023206139d1e0000258c80003218e500000c8629c07000008e0c1880001110a30000044419400000867003041882029061100a061414000190a230000083288c0000110a1300000a4104c0000190a230000065110c03c3a0000cb1a, 0x90000a3110c0000190a230000065104c000010ca130000083288c03c3a0000ab030000232880400010ca0090e400011c30000188c0214000433008500010cc40940004430c253a3c00008b050831040428c410144429084180251904101048488814001801802002802802806441882029061100a6414d00001904128000083104a000011023280f000019cc800030c40214000661008500030c44094000c3100850001984021400066110253a3c0000cb3100006520402000190a10080006520402000190a100800083284023c0000a738001800c01c04c04402c06a16, 0x3000082180c500020866094e8f000012c8411062080a418440205050c000c00c014010014014032000188a101000043284043c00004738000043204a000018881280f000011cc800030c4409400066110250001984021400086280430002984408c00086288233b3c0000cb310000a408c0200020c250080008508c0200020c2500800064094023c0000a7340000a301881000194062040004530c80000114c3204d8f000022c28000114c408c000a231023000110a030c000433008500010cc40940004430c253b3c0000cb12, 0x64118050002086601400082184c53c3a00006b01] seg6_12_20 (by decide +kernel)

lemma seg6_12_18 : OK 6 5 12 (stk 6 5 0x100000000010001011701000000010001011706000000030001011718000000030113133722) :=
  piece [0xc00004a2180800011146021e0000238280001288602000044518087800008e301062080a320820286051400002510c04000088a3010f000011c3003062080a3208202140530061100a2090602110528062080a41844021105240010010010010014010032204430088328405060a441062080a3208202850512000061208a03c0000270a000061208a03c00002706000064088a000020443280f000011c0c20c410146410405280a6010221804419420286052800008111460000208251800008208ca000020445180000820946000020443280f800031c9021, 0x3000030520520c400009c280003a806424c400009c181801818018180831040519041014242888410c05104830100c48480c0c410148308804030a0a001802002002002802806400032882020000c4508087800008e701062080a320820296053400006228024000104a0190e800011cb000011423010000a208c04000114230100002510c04000088a3010f000029c0c20c4101464104050a0a241062080a320820284851100008110ca000018482280f000011c28000088a30100004128c043c0000470900002220ca00000904328000061208a03c00006723, 0xc00008138106330000270a0000018010024014000026000214e041800008c8c000324053a0c400009c1841cc520c410146410409290a620001408218e0000465220e629062080a32044048505141073148310405190410242828908398a4188202906110121414300002850049cc400009c28000005002004003000005927414c3204402882418144614a44a0e629062080a41844051185250000a64012700002323127414c3204402882418140c14604a0e629062080a3204405050514128398a41882028c8208141414484a0e629062080a4184405050522, 0x14800000800400c00c00200f000003002004802800004c000429c0830000119180006480a7418800013830701cc520c410146410408290a620001007194c00004652030629062080a32044038505140c520c4101464104070a0a2418a41882029061100e141430000184c0394cc00009c2800000700700500500000a8e629062080a32082041485310e530c81100a20906041185290e629062080a4184404118525000064300e5000023230e530c81100a20906040305180e629062080a32044040505140e629062080a32082040505120e629062080a4184404050525, 0x1480c1062080a3204402850514083104051904101428289041882029061100a1414300001140119000044004a3330000470a000004c04c04004000c08229062080a32082031485310a32044028824180c4614a429062080a4184403118525000022200a3000023230a32044028824180c0c146029062080a32044030505140a41882028c82080c14144829062080a418440305050c000041280c4330000270a0000018018018018008032314831040520c2201c8c29280002194062000011918629062080a32082039485310000603088500002325, 0x10030030030030000064629062080a4184403918525000083280c1000023230010018018018018014042398a418820290611010461494000090c039400008c8c19000401000801801800001e000006004009005000009800025381060000232306400031ca800c000c7281033100004706018380a41882028c82080c5214c400030ca10100008330405000184c4014000a1310033c00008717] seg6_12_19 (by decide +kernel)

lemma seg6_12_17 : OK 6 5 12 (stk 6 8 0x100000000010001011501000101150115155701000101150115155703000101150115155705000101150115155738001111151115155703001111151115555738) :=
  piece [0x1a0a41882028c82080c1c1458000098851880002431462000090c5188000c12146200021805188d800029c3829062080832882030485210a41882028c82080c12144400600600c0040040140148c5190410148308807320a6800000e81948000041c65200000e8194800070a06520001d0219483c5c0001566418a41882021462080e2c149800009cc220c000263888300009ca230c000e0288c30003942620cb800029c58090a410c2029061100c06141400600600400400c014014802402c00000402804c04e17, 0x2c0004020000030024044046000204e530c00081314e3000284e620c000a70188300011c8608cd800029cb0000308a7410000c241ca4000288e6410000a70990400019507010f0d80002aca8050a41880419441014244908341062080a3208202848511000800002803803405c05e2906101482184053812681482080a408c4029c093202400900900500000400f0128a41882021462080c3814b029062080851882030d052a0a41882020ca2080c1c149829043080a41844030d051c0000453988300011ca620c0004539883000280e620c000a7098832e360000ab1c, 0x2c00c20c4020c4508080a24841c062080a3110202028511062080a410c202028509002401400005004006407a20c41010a3104051c0a581062080851882028d052a083104041944101424290841844029061100a34147000900800600900e00f01c8000a0218e3000280e620c00080314e30002182538c000a4398432e360000ab1c0000008018010028030032030a41882028c82080c5814d0000184c428800061290c2000184862880006531022000198850880006431422000204053080006601422360001071a, 0x10800001001000800801c0211062080a3208202960534083104051888101498299000800800a00a00800c01b1483100a31102029309320b020c410148218405260a5400010450186000428806180010412986746c0000d64c00480400300480700780e400000c00600600c01201718a41882029043080e4c14a8000184e53100006129cc4000184a731000067094c4000194e0310e800029c981c0000008018010028030032030a41882028883080c5814e029062080a320820316053400006229cc4000188e53100006229cc40001940731000065384c4363a0000ab1c, 0x301062080a3204402850514083104051904101428289041882029061100a141430000284430100002228c043c0000470a0000a120803000088a30100008228c013c000067060841801801400f00f00f00f01002d84101444184030e0a34082028c8208061c145801200f017012012012033862080a4184402190534001001001001001401403232038104041882500c0c29082080a31048018185110410148208c03030a12082029061100606141400300300300300400600a8620804520c2020e0538062080652082020e0534062080851882020e052c06208083114202028529, 0x42806110000ca010486a00008e301062080a3208202860514083104051904101424288800041146100000c2411407c00008e180000c25100800011146021e0000238484104022848301084482844002002002002002002806400050886021e00001390841882028c82080a121444208610144120c05030a121062080a418440281850500002510c0400028443010f000011c0c20c410146410405280a601043080a20906029105280831040520c220148829200005104602000142218087800008e441043080a2090602830521] seg6_12_18 (by decide +kernel)

lemma seg6_12_16 : OK 6 5 12 (stk 6 5 0x10000000001000101150100000001000101170100010101010101170600010117011717770a) :=
  piece [0x90181882020ca110081414901882020ca208081414881882028c8110081414501882028c8208081414481882029061100814143000300300400400500500c800064088a000020c22280f000011cc80002988010c00065100c40001944609000085118230002988208c000a610c243b3c0000cb310831040428c410147029600001194440000044329007800008e381061100a410c2029a05380000830940200019025008f000011cd0000208a330000062214c0000208a33000004428cc000010c85300f0e80002ac0c1b, 0xd0000228c06200008650188000228cc1200008a3018800021940620000865304874780001963200010a30182000520c06080010a3018200032900608000c8501820002190a609d1e00006583041882029061100a06141400020865300000a3208c00002888130000082284c0000190a230000043214c03c3a0000cb030000a41840200028c81008000851840200020ca100800064284023c0000a738083104041944101424290841882028c82080a12144400010ca031000062280c400010ca609000043280c4000188a031000062298243a3c0000cb10, 0x1a000065100c400010ca031000065118240001944031000043280c400010ca6090e8f000032c58000110a100cf000009ce020c410148308805320a68000146230480003288c120000ca01188000530043200014c2184800032984121b9e0000659900002194062000086530487478000096121062080a41844028185050000622980400010ca601000043284c43c3a00006b030831040428c410144429080002194062000086530487478000096220480280060000260260200471062080a41844028d051c000044184a000010c8128000022190a03c00006718, 0x20020020020020028064700c410148308804030a0a00300500480600b00a011c41882019482080a3814d020c41010a3104051c0a5800008a330480002194c120000865018800032980221d1e0000458e0000510c06200008650188000510cc120001443018800021940620000c45304874780001960a0001444080600022142019e0000239c0060c410106510404090a420c410146410404090a22003000002004004007009441882029061100a341470000190a030800064300a20001948608800064298220001988028800043300a400010cc509000065308243b3c00010b18, 0x6818a41882021462080e3814b0000119033900004830ce400011903390000c040ce400032023390b8d80002ac70030e00500c10403104a400c1829802080820946018305280410106128803060a48082020c4508060c1488104051048300c1828c02080a30904018305140410146220403060a2408202902310060c1430104052086100c18285001401201002c0220300530c4100ca4104041a0a640c41010a3088041a0a580c41010a3104041a0a540c4101483088041a0a38001802002002002802806441882028c82080a5814d0000204650080008301422350000472c0682a, 0x50619c8000132067200004c819c80008098672000190019c86c00014e1c1c0629062080652082038e0504] seg6_12_17 (by decide +kernel)

lemma seg6_12_15 : OK 6 5 12 (stk 6 5 0x100000000010001011501000000010001011501000000010001011701010101170517177f06) :=
  piece [0x1303818a41882028883080e1c146831483104051904101c3828b0000511d06200014483988000511d06200014e0418800053a02621b1d000055870420e0060c4100c4129004060a600c410104128c04060a500c410106128804060a480c410106228404060a440c410144120c04060a300c410146120804060a280c410146220404060a240c410148118804060a180c410148218404060a1400580500380a00a00e016c41882019481100a3414d020c4100ca4104051a0a641062080851844028d052c0831040428c4101468295041882029061100a34147028, 0x5002002002001803c07407600000600900000800e00e80008531d01000394c0404000463a0813a0000672607031483104051106101cb029c0629062080a32082039605340000a23a0c400028907310000a23a0c400029c08310000a7404c4363a0000ab2c00c00c00c00800400401b01b8c52044300483114070e0a5818a41882029043080e4c14a8000204e628c0008131ca3000204c728c00087098a3000218e028ce800029c9800300400700600000d00d8e629062080a31102041305320e629062080a410c20413052a00008531d01000394c0404000463a0813a0000671a, 0x1c0520c4101464104062c0a68148310405188810189829900004118e51800104731460004118e5180010c03946000431c2519b1d000055960520c410148218406260a540000c2629040003094c410000c2531040003304a410000ca601047400014e4c14831040518881018142888520c410148218406050a1200400400400780300e80ec000501d06200014083988000501d06200014e1418800053a0462171b0000558d0629060088a41840621127018a41882028c82080e5414c8000204e628c0008131ca3000204e628c00087018a300021cc128cd800029ca818, 0x2144600c00085308030002144130cf0e80001acc820c4020c41280806248420c4028c4120080624440e062080a4104602018509062080a4184402018505003c02401401004005c08220c4101444184050e0a341062080a320820287051608310405188810141428880080080080080140120211483100831142028289210a418805188810141448881c1062080a410c202828509003c0100080440500940962906101483088051c123402841882011483080a3814e020c4100ca4104051c0a681062080851882028e052c000001801002402403c04e29062080a220c203160526, 0xc00c00a80a8038050070108184310404094620103829603104041146101038295031040419441010382930310404188250100c2908310405090620103828e0310405110610103828d0310405190410103828b0310405188240100c288800c00000801001001c0251062080a408c4028b051c08310405208610145828d000600800800a00a00c01b14831040520c22018a82960520c2028c82080a6424a8160831040520823014c829c041882029061100a6414d022, 0x120000443214000011904501e0000238300003114062000086501880002194c1200008a6184874780001160a1062080851882028905220831040428c41014442908000110c850000106111407800008e2400008a401860002218a1180008c4284600021940620000865304800023146121d9e0000658880001194440000044329007800008e181062080851882028a0524083080a410c2020c0914028188201948208083014c0188202146208083014a000000ca410400003214410000146220400003208a100001065104000051888100000ca220400004288231f3c00010b19, 0x20c220148218405060a141061100a410c202828503] seg6_12_16 (by decide +kernel)

lemma seg6_12_14 : OK 6 5 12 (stk 6 5 0x100000000000000000101000101110111111702010101171517177f05010101171517177f2a) :=
  piece [0x1c0310403290410107029a031040428c4101070296000600800800800a00a0191062080a220c2029605380831040519041014b029a000030900510000c25008800030808510000c2500880003080a2219800053960000219420200008a30808000219420200008251808000208ca021e000053818380182080831142018305220410106228403050a42082028c4408060c1448104051888100c1428882080a410c20183050a0410148218403050a1204402906200460a141800a009008016011018029862080652082020d0532062080851882020e052c062080851882020d0524, 0x1901c00841882018825200a0c14c020c410104128c05060a5010620808309440283052408310404188a101418291041882028824180a0c146020c410146120805060a281062080a3110202830512083104052046201418286041882029043080a0c1428000190a030800064298223a3c00004b060040100408083104a0101052002028c412004041440080a410460101050802029061100404141000f00f00f00f00e00e02a84100ca4104031c0a6808202146208063814b000300400400400400400b87000400400400400900900f8620804520c2020e052b, 0x440e001802802801401406806a29062080612904030705340a418820188a4080c1c14c8290620808128c40307052c0a418820208a3080c1c14a829062080832882030705260a41882028483100c1c147029062080a220c20307051a0a41882028c82080c1c145800d00000c00a00e0230238c520c410148118807160a3818a41882029043080e2c14680002984740c000a6120e30002984740c000a638103000298e808ce8f00002ac5831483104052082301cc829c0629062080a418440399053400008509cc20002142638800085098e2000214e13080008531c023c0000a71f, 0x5829062080a41046030185090a41882029061100c06141400000100c00a00c01601680c29062080a41046031905380a41882029061100c6414d00001902628800064094c20001902530800064304a2000190a6008f000029cc82906208085188203088521000001801002002004804a31483104052082301cc829c0629062080a418440399053400008509cc30002142638c00085098e3000214e130c0008531c033c0000a7320c520c410148118807260a5818a41882029043080e4c14a800029847410000a6120e400029847410000a638104000298e8090e8f00002ac981c, 0x141062080652082028c05300831040428c4101460294000032142011e0000138c00c00280500380380300c00cc418820104a4180a1c14e020c4100c25208050e0a681062080622902028705320831040409462014382960418820208a3080a1c14a820c4101065104050e0a4c1062080a120c40287051c08310405110610143828d041882028c82080a1c145800700000700b0090110178a41882029023100c2c147029062080a410c2030b051a000085118e30002144730c00085118e3000214c038c0008531c233a3c0000ab21, 0x6820c410148308805030a0a000144430060002214c018000885098678740000d6060000c8508047800004e701062080832882028485210831040519041014242888000221406180008853046747800009612000144401860002214061800144430460005110061800088501860002214c119d1e00006583041882020ca1100a14149020c4101065104050a0a441062080a3204402850514083104051904101428289041882029061100a1414300002146030800064314220002146608800044280c3000110a608c00085308233b3c0000cb1a, 0x20cc5088000861942200020c0530800085008c3000110a608c0008530823373c0000cb01] seg6_12_15 (by decide +kernel)

lemma seg6_12_13 : OK 6 5 12 (stk 6 5 0x10000000000000000010100000001000101170200000001000101170c000001170117177f30) :=
  piece [0x88038018020020018018063000046520800001190a201f0000238e041882029043080a2c146820c410148218405150a320c82080a41880128a8516000064094020000944400cf400011c5420c2200c4520405070a260c82080a418801286850e000025208030002844400c000a1208030000948200c00025110033d0000a70d08310405208610141c28580001188850000046228080003088850000046228080003088a021e000053838418440188a4080a1814c018, 0x5000060208a10001804428400060110a1000180a209000060114242f3c0000ab030620808510c2020a0528062080851882020a05240620808518820209052206208085188202088521062080a410c2020a051800008328402000190a1008000641140100028c81008000832840200019441010000452040300020ca1008000642840200010c85004f4e800052c5010c20290620048221448000180851040006029041000180a209000060208a1000180442840008011461000180822840006021441000180a410400060114242f3c00014b12, 0x46000086409400002194202000086508080002184850000086128087800014e260c82080a41880129885320000a2200230001148008ce800011cc400200200600600300300a8a41882021462080c26148c00010ca1310000433048500010c25310000440986500010c26214cc00029c4c21462080a4188013188532000022290030000888500c00010cc40c030188202904308080c1428188202904308080a142410c202906200480a1418000180442840006021441000100a418400040214610002808110c00060214410002004518400040204a32f3a00010b19, 0x1402820806229020186053004101045184030c0a50082020ca20806181490104051106100c3028c02080a3208201860514000c00c01001001001002e188202904308086814e0000200a118800060204a200018085104000a0204430002004128c00080284620002808110c00080104a30001808128800080114612f3a00014b34043080a4188012188532001001001001001001403231000c00c01401401001003220c410148218405340a70000086428407400004e6810620808518820289851b, 0x5000064008a10001880428400043010a10001880509000062010a100020c0228400064008a10001880428400043010a100010c05090dcf000052c0c1882020ca208081214841882028c82080812144400020065104000a019041000280821840004021461000180a410400040194242f3c0000cb09000043010a100018804284000620142400010c0428400062010a100010c05090dcf000032c181882020ca208081414881882028c8208081414480001006428400060208a1000180a209000040190a10001808228400040194242f3c0000cb10, 0xa800300400400500400500c883100652082020d0932083100851882020d092a070000110a11800004520460000110a118000045204600001106128000043204a03c3a0000cb1a0010010010010010014032380000651040400028c4101000065104040001146101000043284043c390000ab0c] seg6_12_14 (by decide +kernel)

lemma seg6_12_12 : OK 6 5 12 (stk 6 4 0x100000000000000000101000000000000000102000101010101031704) :=
  piece [0x4c1904101483100250d0a1c1043080a418440285850d000023208a000008ca201000061208a000008ca201000061288043c0000a70b0000250086400018405110000a100864000094021900002301444370000a7070e010c202906200480a14181844029061100806141400010c0428400062014240001880428400043010a100010c05090dcf00002ac0c1882020ca208081814901882020ca208081414881882020ca208081214841882028c8208081814501882028c8208081414481882028c8208081214441844029061100814143010c2029062004812142820, 0x1000380380180a0078078104310403290410106829903104032904101064298831040428c4101070296031040428c4101068295031040428c4101064294830880520c220106828e021840520c400906428d00004180a2080014602082000328041200010a010c20002200a30800106028820003200450800086021420005180820800086028486e780002963200e006008008006006018c410c2029061100a341470190410148310025190a3400004a4100600012144019e8000238c841882028c82080a1c145820c4101464104050d0a2a1062080a320820285851e, 0x30310403114810103029803104041146101030294031040419441010302920310405110610103028c0310405190410103028a00004114030800144400c20003114012000104500c20005110030800104500c2000221403080008a400c200021940121d9e000095860000520c02080010a30082000520c0208000c85008200032900208000865004876780001960200010430142000311005080014430048000410c0508000c44014200021940121d9e00006581002082020c450806081480104051888100c1028802080a410c201820517, 0x581062080a410c20293052a000064080a200018480288e800011c981c0000442806100011480184000a2180240002904018400085100610002904018400044280610001148018400043280243b3c00012b0306208083114202028521062080a3110202028511062080a410c2020285090000820146100028804184000a400c4100019005104000450106100010c05090dcf000032c141882020c4508080c14881882028c4408080c1448188202904308080c142800011005184000a201061000188050900004401461000288041840004301424373c0000cb17, 0xc300300880520c4008c04281000c00c00400400c0180210c4101045184040e0a540c4101065104040e0a4c0c4101444184040e0a340c4101464104040e0a2c0001043094000031102500000883094000031102500000864094078740001561c0c41008a4184041c0a700c4100ca4104041c0a680c41010a3104041c0a58001802002002002002806441882028883080a5814e020c4101464104052c0a681062080a3110202930532000061200a20002846011000061010a2000184a0110000a100c44330000a71e, 0x83104042886101450294041882021462080a28149020c41010a310405120a4410620808518820288852108310405208610145028c00001194820000048228c07c00008e2810611006229020283051208308803114810141428880001194820000046428807c00008e181062080a410c20283050a083104052086101414284832082029062004a0a14180001902500800025110033d000047050000a31040400008c45010000651040400008c4501000061114043c0000a71b] seg6_12_13 (by decide +kernel)

lemma seg6_12_11 : OK 6 5 12 (stk 6 7 0x1000101170000010117011717770300010117011717770300010117011717771c000101170117177703011101171117177f2c) :=
  piece [0x16000600800800800a00a0191062080a220c2029605380831040519041014b029a000800800a00a00a00a01d14831040520861018d029c0000409462000010232880000220ca100000c2428800003200a2080010251804000408ca01000088328020003200a208000c2428040003200a110000b19a0520c410148310026310a6400010a730860004298e2180010a730860004298e21800146730880005198e221f1e00006598858000001801801803003004c520c4101444184062c0a7014831040519041018b029a000c00c00c00c01c01802f18a40886021462080e3814b018, 0x100200400801000c00c00c00c00c00c02608062080a410185300202082028c40614a008083080a2101852402020c40284406148808083104a010185210202882020c4061460080a308082101851402028c402044061448080a3104801018511020290201884061430080a410061101850a020290411804061424080a418041101850602029061100406141400f00f00f00f00e00e02a84100ca4104031c0a6808202146208063814b000300400400400400400b87000400400400400900900f8620804520c2020e0538062080652082020e0534062080851882020e052f, 0x1841882021462080a3014a020c41010a310405140a481062080851882028905220831040428c4101444290841844029043080a281460208610148308805120a280c82080a4188012888512000082194200002888118000043090a000008ca410000022214603e0000a7110000850886000019022280f800011cc020c220148218405040a101043080a41844028105040641040520c40094042810000208c85000008a408c0000208c8500000443214000012904301f00005380841882021462080a2014800000888518000022190a03e0000471e, 0x1003104051904101020288001600001002001801803f1043080a41844028d051c08308805208610145828d041844029043080a2a1464190410148310025150a2c1043080a41844028985150000430940400008865010f000011c4c20c220148218405340a701043080a41844029905340641040520c40094c429900002214230000106128800003204a200001443204000051102301f000053988410c2029061100a14143020c220148218405060a141061100a410c2028285090641040520c40094142830410c2029061100a0614140001046501000022194043c00004723, 0x140000825200600030944021e80002384832082029062004a0a1418208610148308805030a0a0000ca11008000208ca021e00002381841882028c82080a5014c00001848228000081288603e000047280821840520c2201488292032082029062004a42148800018482280000441942000020465100000a11904000011481180f800029c8418061100a4184402010504043080a41880120085020000a41804100021460104000a2180240002906010400085180410002906010400064280410001948010400062280243b3c00012b010620808328820204051b, 0x24188201948208083014c0188202146208083014a000300400400400400400c80004520460000110a1180f800011ce020c4101464104052c0a681062080a32082029505320831040519041014a42988410c2029061100a5414b0190410148310025290a540001025100600030944021e80002394832082029062004a4a1498208610148308805230a4a0000ca1100800030944021e0000239180001290430000048510c07c00008e301062080a3208202860514083104051904101428289041882028c82080a1214442086101483088050a0a180c82080a4188012848525, 0x82180a100010c8028400043280240002086028400062200a10001106028400062200a100010c8028400062280243b3c00012b01] seg6_12_12 (by decide +kernel)

lemma seg6_12_10 : OK 6 5 12 (stk 6 7 0x1000101170000000001000101170300010117011701170c00010117011701170300010117011701170c011701170117177f03) :=
  piece [0x3314e04000011988000532009380014c801d27000008e06160060e0520c410148218406340a700000440214600011008328000219a0061062080a410c01282850a083104052086101414284841882029062004a0a141800010c8009400062200253900004705000c00c01401401401403629062080a410c2031a05380a32044029020188c6214d029062080a418801318853200002311005000023310a32044029020188c06143029062080a410c01302850a0a41882029043080c0a142429062080a4188013028506000044094063900002705000400001801801801802e28, 0x18841882021462080a3814b00000030130130100100208a41882029062004c6214c800008c4401400008cc41c0831040520861014d029c000032888008000c8228020004104a018000ca220020004188a00800104128060002204a019e0000739a000400400600600c00c01514831040428c4101870296000000400c00c00c00c01918a41882029062004e6214c80000906501800008cc400100000900900700700e8e629062080a418801418853200004521807000023310b000000100400200600600780000000180100240140261d, 0x1804101464104030c0a28001801802002002002005c31040520861010d029c030880520403110c429a031040520c40090c4299000800800800800800a019188308805204031100c2860310405208600901428503104052086101014284831040520c400901428300004100232800088008ca0002180812800104008ca000220023280010a0088600041802228000c80088a00031008129b9c80009582800600600800800a00a0191062080a418801298853200004409460000110a11800006520820000110a118000044094600001948208000065110203c0000e71a, 0x160340020020020020020028064700c220148308804030a0a0000c80104a0004180412800088008ca6e720000d6060c410106510404090a420c410146410404090a22000140410c20004014430800100328820003014820800080428c2000500c8208000c05208200030104128000803204a5e7800025612000104028c20003200a11000088028c20004100a30800106028446e780001560c0c4101065104040a0a440c4101464104040a0a240c202906110061824280504100c45204030c0a600820208a308061814a0104041944100c3029202080a220c20186051e, 0x38000062298870001980521c00062314e40001980539000062314870001940621c00030cd0030b003070030410106228023050a44082020c4508060a1484104051888008c1428902080a31102018285110410148218023050a1408202904308060a14241040520c4008c14283001401201002c0220300530c4100ca4104041a0a640c41010a3104041c0a580c41010a3104041a0a540c2201483088041a0a38001802002002002802806441882028c82080a5814d0000110a018400061200a2000190a00880004418025000104640140006129002390000c723, 0x200280300300300300847314831040520c400a0c42990000430ca038001843280e000086620e0629062080a410c2039a0538000041214660001140419800041290c30001140430c00041290660001100519800030cd0001000004002006006007800000800801802402002a0000000020040050030058000c829c09000410a702400010cc42c07000020cc72a000087300a800020cc7414000873010500020cc72a000086380a8380000c7030e629062080a410c2041a0514] seg6_12_11 (by decide +kernel)

lemma seg6_12_9 : OK 6 5 12 (stk 6 4 0x100000101150115155701000101150115157703) :=
  piece [0x38188201148308083814e0188201948208083814d0188202146208083814b000300400400400400500c8831040511061014b029c041882028c82080a5814d020c410146220405260a6400010251804000408ca010001023280400040946010000c2520040003090a011e80006396041882029043080a4c14a80001106500400043214013c0000472607000019441200000a31048000019441200000451848000010ca1200f0e80002ac0c1882020c4508080a14841882028c4408080a1444188202904308080a14241d, 0x580820208a308061c14a8104041944100c3829302080a120c40187051c04101444184030e0a34082028c8208061c145800300300400400400400b862080a4104602190538062080a4184402190534001001001001001401003232001001001001001001403231038104041882500c0c29082080a31048018185110410148208c03030a12082029061100606141400600600200200600c0108620808228c20207052a06208083288202070526062080a220c20207051a062080a32082020705160000a218480000188a12000004518480000188a120000043284803c3a0000ab27, 0x421062080a410c2028a051808218405204031144428a041882029062004a22144820c2200c4520405050a221043080a408062281850c083104052086009414285041882029043080a0a142420c410148310025050a0c000048228060004088a019e8000238280003284801000102228060003284801000102228060001208a019e000053818600600604041882028804290010146208082010a2004052082018804284010148308042010a08040520c4008804281001402802801400a03c05b0820184a410061c14d0104031148100c38299020808128c401870528, 0x2200e006008008006006018c410c2029020188a26147020c410148218025150a341062080a410c2028a85190831040520c400945428b00003284801000048228067a00008e2a1061100622902028385130831040520c40094342870410c2029020188a0e143420c410148218405070a160000ca120040004088a018000ca120040004088a01800048228067800014e0e106110062290202860530083104042886101450294041882021462080a28149020c41010a310025110a4410620808518820288851f, 0xc00010c800527000004e0a20e629062080a410c2049a05380000a70208600002334000000001400801000c01649d0530c81100a4080625188534128398a4188202906200546214c800029cc802400008cc40c00c0c00c0c00c188202144308082814a01882021462080828149018820214620048221488188202146208082214841882029043080828146018440290201888221450188202906200482214480000104508c0000320825000010a208c000032082500000c44094000042882300000c44094000032082500000ca410400003214411f3c00014b23, 0x340c520c410148218027050a1418a41882029043080e0a1424314831040520c4009c14283000022180139c80001382800000000e00e00a00a0151cc520c410148218408340a701ca6190220148100c48310a681cc520c410148310028310a640000ca4300e000046621ca6190220148100c48030a181cc520c410148218028050a141cc520c410148218408050a121cc520c410148310028050a0c00010c138107200004e0a000000003002004802804c0004314e040000119888398a4188202904300520a142841cc520c410148218409050a1220e629062080a4188014828524, 0x314831040520c4009cc42990000220ca0300001198800000000a00601200a0110000ca4300e000046621cc520c41010a3104081c0a58000000003002004802804c0004314e0400001198800064240539c00001381838018629062080a410c2039a05380000650184400002313] seg6_12_10 (by decide +kernel)

lemma seg6_12_8 : OK 6 5 12 (stk 6 4 0x100000000010001011501000101170117577f01) :=
  piece [0x1046520000041190a03e000047060831040520c220140c28280002204a01800082428067800008e061062080a3208202940530083088051048301488294041882029061100a4414900001848228000064088a03e0000472200006409440000194241000004328480000184a220000061208a03e0000a72106006000c00c00c00c00c01402e18820104a418081c14e018820184a410081c14d018820188a408081c14c818820204a310081c14b018820208a308081c14a81882020ca208081c1498188202848310081c1470188202888308081c14681882028c8208081c145825, 0x1061100a20906029305380831040519022014a829a041882028c82080a5414c820c410146410405290a621062080a418440295052c0000612888000018482280f800011ca820c220144120c05230a520000c24114000021848500000c8111400003090450000082321407c00014e4c1062080a4184402918525000085088030002848200cf000011c8c20c220144120c05060a301062080a3204402850514083104051904101428289041882028c82080a12144420c4101483088050a0a180000823214000030904501f00002385041844028824180a06142422, 0xc1882020ca110081414901882020ca208081414881882020ca208081214841882028c8110081414501882028c8208081414481882028c82080812144418820290611008141430000208a008c000442802300010ca02040008228023000110a008c0008328022000290600880006428022000188a0204ecf00004ac280001900510400083014410002080508c00043010a100018805204000640144100018805204000430148100020c051040004401423373c00014b09062080652082020c0530062080851882020c0528000c01001001001001003218, 0x1a0000241880500008c8201400024288033d0000671908310405190410143828b041882028c81100a16145420c4101464104050b0a2600014230104000309404100004a301040003094041000046501047200014e1c1062080a418440285850d00008128803000090a200cf000011c2c0002902200c000a1208030002142200c0008128803000090a200cf000029c1c3800008301422000190050880004301481373c00006b06062080a4184402018505000043014810002080508c000620148100010c052040004401423373c0000ab17, 0x1c0000650102200020c05088000650088100019404088000830142200028c0408800065010220002140208c000440142300010c05204dcf000052c6800300400400400400500c8831040519022014a829a041882028c82080a5414c820c4101483088052a0a580001023100a00032144008001025100600022142019e000043950000220ca0080008642802000220ca00800086428020002204a01800082428067800018e4c0c80380180200200180180631062080a41844028d051c000025188800000906228000023288800000906228000023208a03e0000a713, 0x32808208000c80288200021808128000860290200051006408001060288200032808208000c80288200031008129b9e0000958280608201882520060c14c010404104a300c1829402080830944018305240410106228403060a4408202882418060c1460104051848200c1828a02080a31102018305120410148118803060a1808202904308060c142800700700301400f00f020862080652082020d0532062080652082020c8531062080851844020d052c062080851882020d052a062080851882020c8529062080a41844020d0521] seg6_12_9 (by decide +kernel)

lemma seg6_12_7 : OK 6 5 12 (stk 6 5 0x100000000000000000101000000000000001102000000000000001108) :=
  piece [0x60000430900500008864014f400011c140001048500c00022214033c00004703083104042886101450294041882021462080a28149020c41010a310405120a4410620808518820288852108310405208610145028c00001190a20000044329007c00008e281043080a418801288851200004508c80000110232800004328480000088a32000002220ca03e0000a7110000640944000019481100f800011cc00c061100a41880120085020000a32004100020ca010400044280233b3c00006b0106208083114202020520062080a3110202020510062080a410c202020521, 0x62080a220c202060518062080a3208202060514002c00002004003003007e0000886520000023214403e0000471c08310405208610145828d041882029043080a2a1464208610148310025150a2c0000861200a000110c8029e8000238a80002204a01800044428067800008e261062080a410c2029a05380000830944000019025100f800011cd0208610148310025310a640000c85088000051848200000c8508800004194220000106128807c00014e62000044329000001190a201f00002386041882029043080a0c142820c410148218405050a121043080a4188012828520, 0x110a100c00044094030001148100c00044094030001048500cf000029c8c1c000043280810002888008c000a21808100010ca020400044280233b3c0000ab030620808311420203052206208083114202028521062080a3110202030512062080a3110202028511062080a410c20203050a062080a410c202028509061100a41880120285060000a32004100020ca0104000a22002300011060284000a21808100028c80104000a21808100010ca02040008328041000110a008cecf000052c1418820188a408081814c018820208a308081814a01882020ca208081814901b, 0x70000519002080010650082000411401180008640142000510c0408001464008200031140408000865010200041940208000885004676780002961a0c41008a4184041c0a700c4100ca4104041c0a680c41010a3104041c0a58001802002002002002006441882028883080a5814e020c4101464104052c0a681062080a3110202930532083104051888101494298800030948200000c2428807c00008e581062080a410c20293052a0831040520861014942948410c2029062004a4a149800011023014000430900500010483014000430900500010464014f400029c941c, 0x901882020c4508080c1488188202882418080c14601882028c2410080c14501882028c4408080c1448188202902310080c1430188202904308080c142800011005184000820146100019005088dcf00001ac1800021460104000a418041000214601040006520041000190a010400043200253b3c0000cb01004104041882500c0829002080a31048018105100410148208c03020a10082029061100604141001500900c00601301802e862080a220c20207051a062080a220c202068519062080a3208202070516062080a3208202068515061100a4188012068524, 0x100a41840004021461000100a41840004021461000180a408800060214222f3c0000cb0e06208083104a02018521062080a3104802018511062080a4104602018509062080a418440201850500004520061000110a0184000821802500021440184000a410061000214401840004520061000110a018400043200253b3c00012b03062080620948020305300620808209460203052806208083094402030511] seg6_12_8 (by decide +kernel)

lemma seg6_12_6 : OK 6 5 12 (stk 6 8 0x101170117177f00000101170117177f0700010117011717ff3800110117011717ff0b00110117011717ff1501110717171717ff26) :=
  piece [0x1a08308802080a41942c28c841882028c80104a16145820c4101464088050b0a2a1062080a32082028585130831040520c020942c287041882029061100a16143400800800f00101300f01f8a410c0110403290c3814c429062080851882030e052c0a41882021462004c2a149829062080851882030a85250000032848200000ca111000010c7029062080a41880130a8516001001401401401401803e314640082029065071a7018a41844028c81100e5814c80001008509800008cb031483080a32044031a092a0018018008028028020052398a4184402146200503814b026, 0xe000003910928000118b0941ca021462004a4c645400700300400400300300d94941ca620c22014640880b1a0a382927418a3208202882418161c1468524e831464104051048302c1c28c8a4a0e531061100a320440587051614941ca620c22014640880b0b0a2a2928394c41844028c8110161a144c52506394821840428c400ac3428700007021255000011868a4a0a019481008a4c742c00700700701601601601681c340a81901c340a820c202882418087024981900700300400400300300c620c410148308045190a381062080a41880128c8527, 0x1c0c5190410144120c070e0a3418a32082028824180e0e146431483088051902201c3828b0629061100a32044038585150c520c2201464088070d0a2618a410c2021462004e1a14380001808509800008c343148100ca408045261a16002802800005805804809c7314641040428c400a07029607314641040428c400a06429507314641040428c400a068294873148218405190220206828e000051988700000118d000000800400800400e01120e628c82080a320440496053200010619c040000232c001400001800401801402a4a0c729043080a20906050b0523, 0xc4100ca410024190a640c4100ca410404190a620c41010a308044190a580c41010a310024190a540c41010a310404190a520c410148308044190a380c410148310024190a34001802002002002002806441882028c81100a5414d020c4101464104052a0a641062080a418440295052c001801802c00c03c02c06629043080a20906031285310a41844021462004c3814b029061100851880130b05250a410c2028824180c2c14700001848228000061008a400010c0129000018c5829061010a31002526122a00a804806006004804812c629061100a32044038d0524, 0x1400001110650000044321407c00008e301061100a41844028105040821840520c4009404281000030888500000881194000030888500000443214000012086501f00005380841882020ca2080a10148020c410146410405080a2000004441940000110c8501f000023840080100201180780a00a00780781ec2080a101062183851c0410144020c23070a3408202882418060e1464104051808208c1c28b02080a30904018385150410146220403070a2608202900310460e1438104052046200c1c28682080a410c20183850b001c01c00c05003c03c08226, 0x1a00004518480000110612800004518480000094432000002410ca03e0000a71900006520440000190a1100f800011ce0208610148310025050a0c1061100a4184402818505000081114030000888500cf000011c0c20c4101065104050c0a48106208083288202850522083104041944101424290841882028c82080a18145020c4101464104050a0a241062080a32082028485110830880520c22014282860410c2029062004a121428000284432000008110ca00001046428000022190a000009043280f800029c2420c4100ca410405180a601062080851882028c0520, 0x2001000b00000c0100100278821840520c4009434287041844029061100a1614340001048500c00022214033c0000470b08310403290410147029a041882019482080a3414c820c4100ca410405190a621062080851882028e052c0831040428c4101468295041882021462080a3214a420c2201483088051a0a381043080a41880128c8517] seg6_12_7 (by decide +kernel)

lemma seg6_12_5 : OK 6 5 12 (stk 6 9 0x101170117177f00000101170117177f07000101170117177f38000101170117177f0700010117011717ff3800110117011717ff0b00110557011717ff15) :=
  piece [0x19098190054024030030024024096314831040520c2011c6428e0629062080a41880138c851a0c51902200820290670b0a3218a41882028c80104e16145831483104051902201c2c28a8629062080a32082038585130c520c4101483008270b0a1c18a41882029061100e16143400500500b00000b0090138e629062080851882040e052c0e629062080851880140a85260e629062080851882040a8525000006384440000231c0e629062080a41880140a8516001401801801801801c04a41ca619002080a419c1c69c08398a41844028c8110125814c8000200c70a000008cb026, 0x580000020010010020040048000c04242a0000232c001c01c05801c05805805a2a05400700300400400300300d94941cc520c22014640880b1a0a38292520d07308202882418161c1468524a41a0e6104051048302c1c28c8a4a0e629061100a320440587051614941cc520c22014640880b0b0a2a2928398a41844028c8110161a144c0000190951000008c38000281090a800008c340070070160070160160169008a74ad0300049c0852c001271214b00049ca852c000c93a14b00008d2852c00030cd00b001c01c01c05805805805a070d02a1071882028824180c70449822, 0xe3411200000231a000000800000400800c00e0005112501c00008cb0007007016007016016016900c874acc30003a40652c001271994b0003a48652c000693994b0003952652c00030cd02a064070d02a001401400002c02c02404e398a4188202906110105414b000800100000a00a00a0128a8000180a611c00060288c7000043290e629062080a41844040d051c000003298e10000231a000001000801000801c02241cc520c4101464104092a0a6420e629062080a418440495052c001400001800401801402a4a08311cc5080a20906050b051c0000053a12300002321, 0x320c520c4101483088072a0a5800300300500100500400a47314830880428c400a07029607314830880428c400a0582928000031c4408000118e00003094c700000118b073148308085188013930915003801802002001801806641cc520c2201464088091a0a3800018471a000000463400300280280000080200543220e629061100a32044048705161073148308805190220242c28a88398a41844028c8110121a144c41cc520861010a3100290d0a1c0000c0638500000461a20e62902019481008e4c342c00500000100600600500a928398a410c2028c81101434147024, 0xd0a49d05308200804329122a34642606441cc5104051902011c3468b08398a2080a3204403858d150a815000082080a60000102229800010c4c314831040520c4009c3428700000110a130000804284c0000861a18a2080a410c202838d0b0d00b001801800c03c02c02c06629062080652080130c85320a41882019482080c3214c429062080851840230c852c0a41882021462004c3214a829062080851882030c85290a41882029061008c32147029062080a41880130c851a001001401401401401803e31483104051902201ca829a0629062080a3208203950528, 0x7000000ca638400008c68398a4080832804131a0d190e621402080a41941c89c04c0a802a01201801801201204b18a32044008043290e1a1470314831040520c4009c6428d0628c811002010ca438a85190c520c410148310027150a2c003803801003800003007401000c00201000000c01b13073148310085188203898923000007298220000231a003801802002001801806641cc51048301464088091a0a3820e530c811000110c8548b051a001801401400000401002a00700300400400300300d94941c8331441014640880b1a0a382927414c32000110c8548b0d23, 0xe629061100851880140c852a0e629061100851880140d05290e629043080a32044040d0505] seg6_12_6 (by decide +kernel)

lemma seg6_12_4 : OK 6 5 12 (stk 6 11 0x101170117177f00000101170117177f07000101170117177f38000101170117177f07000101170117177f38000101170117177f0700010117011717ff3800010117011717ff0b0001011701177fff34) :=
  piece [0x1a002800003000803002805400004242430000118e0941cc520c41014831002a150a2c000001000800001001801c0006021215000011960a4a0e629061014640880a34125400380380380b00b00b00b4b52126390a01040520d20e44e02605400700300400400300300d9493a0a619022004021948b0d0a382928398a418820290620056321468524e829864088010086522c5428c8a4a0e629062080a41880158a8516001c05801c05801c05805a42229d2b40c000e90a14b0003a44852c001272a14b00048ce852c000604a14b0000c32a054000320024a800008c4c1f, 0xe0000029d0908000118d00000040000020040060072928398a4188202906110165414b0007007016007016016016900ca74ac8300049c0452c001271914b0003a4a452c000a93914b0003852452c00030cd02a001c01c01c05805805805a260642606400e006008008006006019907314831040520c201246428e08398a41882029062005232146841ca61902200820290690b0a3220e629062080a32004148585161073148310405190220242c28a88398a41882028c82081216144c41cc520c4101483008290b0a1c20e629062080a418440485851f, 0xc841cc520c4101483088092a0a58002800003000803002805400004244430000118e0000509d0900000118b0941cc520c202146200524c245400700300400400300300d94941cc520c22014640880b1a0a3800020491a800000463400380b00b00380380b00b4322928398a41844028c8110161c14585250731483088051902202c2c28a8a4a0e629061100a320440586851314941cc520861010a31002b0d0a1c0000c0848540000461a2928398a408065204024930d0b001c01c01c05805805805a070d02a001400000401801801402a4a0e629062080a41844050d0523, 0xd0a49d0530c811002010ca458a851914941cc520c41014831002b150a2c00380b00380b00380b00b484443a56818001d21429600074890a58001d244296000929d0a580014694296000186540a80006400895000011898a4a0e629062080a418801586850e0000c81a40a0000230d14920c410148218407072a161a0161a016002802800005805804809c7314831040428c201206429607314831040428c400a06429507314831040428c410206429487314831040520c201206428e07314831040520c400a06428d000000800400800400e01120e629062080a3208204950522, 0x26064525073144101464080490d1a2c2928398a2080a3204404858d150a815000086008e800002313107314831040520c400a43428700004304e0400001186800a00000c00200c00a0150000109190c000046382507314831040520c400a85428b0000004002000004006007000180848540000465800380380b00380b00b00b45400380380380b00b00b00b4b521263804101483383993809815001c00c01001000c00c036524e829864088010086522c3428e0a4a0e629062080a41880158c8521, 0x25073148218405190220286828e0000029d0908000118d0941cc520404194020a0d068c89418e42804101483383913809815003801802002001801806641ca61902200402194890d0a3820e629062080a41880148c851a1072986408801008652245428c88398a4188202906200522a145800500600000600100500a800009410260000231a001c00c01001000c00c036525073144120c051902202c6828e0a49d0530c811000110c8558b051a001c05805801c01c05805a40321d2b40c001270214b0003a46852c000e92214b0002a4e852c000254a14b0000c31d, 0x10731483080a32044041a092a001400400001801802002e03] seg6_12_5 (by decide +kernel)

lemma seg6_12_3 : OK 6 5 12 (stk 6 5 0x1000101170000000001000101170301170117017f177f0c) :=
  piece [0x38018310404188a0090142910310404188a10101429083104051888009014289031040518881010142888310405208600901428503104052086101014284831040520c400901428300003200a208000860204a00051808208000c80288200031008129b9e000055828310403114810103029803104041146101030294031040419441010302920310405110610103028c0310405190410103028a001600001002001801803f1061100a408062289851c08310405208600945428d041882029043080a2a146423, 0x9400018480114000430808500019020114000612004500010460214ec00029c8c1c003002401801003c03007a20c4101065100250d0a4c10620808328820286852508310405110600943428d041882028883080a1a146420c4101464100250d0a2c1062080a32082028685150831040520c4009434287000040886028000c22200a00011106028000824180a000208c8029e000053868000110c0429d80001381841882011483080a3814e020c4100ca4104051c0a681062080851882028e052c000023208050000906201400023208050000888301400022190053c0000a71e, 0x2a0c4101483100240d0a1c00014041882000500c8208000c04288200050106208000c042882000400ca208000804184a000200c812979e000085868310402290610107029c0310403290410107029a031040428c410107029600060080080080080080191062080a220c2029605380831040519041014b029a041882028c44004a4a14c820c410146220405250a62000086428400003090a201f00002396041882029043004a4a14a820c410148218405250a521062080a418801292852600004408c0500010c240140004120c0500010c2401400041190053d0000a71d, 0xe0070e0070e0070e0070e00704100c4101483030a6008202082028c60614a0104041840510c0c2920208083100a118185220410106209403030a4208202882020c6061460104051840410c0c28a02080a31008118185120410146209003030a220820290201886061430104052080308c0c28502080a41046018185090410148300823030a0c082029061100606141401500900c00601301802e862080a220c01206851a062080a220c202068519062080a3208012068516062080a320820206852e, 0xa8a4a0e629062080a320820585851314941cc520c41014830082b0b0a1c2928398a418820290611016161434007007016007016016016900ca74ac230003a40152c000e91854b0003a4a152c000a93854b00029d2152c00030cd00b001c01c01c05805805805a42329d2b414000274a14b00019d2852c000e54a14b0003952852c001253a14b00049ca852c000e54a14b000494e852d08ca74ad040003852852c000e34a14b0003952852c000a93a14b000494e852c000e92a14b42329d2b40c000e90a14b0003a46852c000e92a14b0002a4e852c000a74a14b0002c30d, 0xd00b0d00b001400000401801801402a4a0e629062080a41840250c851c128398a41882029062005432146800000200000100200300394941cc520c41014830880b2a0a5800380380b00380b00b00b480653a56218001d201296000938c4a58001d251296000549c4a58001c2912960001866815000e00e00e02c02c02c02d13032003801802002001801806ca4a0e629062080a41840258c851c14941cc520c41014831002b190a342927414c3204401040520d6161464525073148310405190020ac2c28b0a4a0e629062080a320440585851d, 0xa4a0e629062080a418801586850e0000c80a40a0000230d001c01c05801c05805805a40229d2b40c000e90214b0003a44852c000e92a14b0001a4e852c000234a14b0000c306] seg6_12_4 (by decide +kernel)

lemma seg6_12_2 : OK 6 5 12 (stk 6 5 0x10000000001000101150101151557155757ff01) :=
  piece [0x2108310405190220142828a041882028c82080a14144820c410146410405090a221062080a418440285050c000023110a000008864280f800011c280002844320000061110a00001046428000022190a000008c44280f800029c2420c4100ca410405180a601062080851882028c0528000023110a000008864280f800011c6006002001801801801802806220c410104128c05070a5210620808309440283852508310404188a10141c291841882028824180a0e146420c410146120805070a2a1062080a311020283851308310405204620141c286841882029043080a0e142c25, 0x34083104032904101468299041882019482080a3214c420c41010a3088051a0a581062080851882028d052a0831040428c4101464294841882029061100a34147000008c4428000022190a03e0000471a0000451848000010c8128000045184800000944320000023110a03e0000a719000082184a000020c4128000044184a00001888128000043204a03e0000a738000041190a000018444280f800011c1820c410148308805030a0a000102328040001190a011e00002381841882020ca1100a14149020c4101065104050a0a4410620808328820284851e, 0x6208083104a02018521062080a3104802018511062080a4104602018509062080a41844020185050000442806100020860094000a220061000110a018400043200253b3c0000ab0306208062094802030530062080820946020305280620808309440203052406208083114202030522062080a2090602030518062080a3090402030514062080a3110202030512062080a408c40203050c062080a410c20203050a004002c00003004004009e00008c4428000022190a03e0000470e0831040520c220142c28680003090a01000046428047800008e161062080652044028d0524, 0x2c0620808228c20207052a06208083288202070526062080a120c40207051c062080a220c20207051a062080a3208202070516002c00002004003003007e20c410148118805160a381062080a410c2028b051a08310405208230144c28c80002184850000044321407c00008e2c1062080a41844028985150000222146000008c85008f000011c4c20c410148208c05320a701062080a418440299053400008208ca0000188242800004408ca00001882428000043090a03e0000a732000043204050001882401400062204050001882401400043090053d0000a73103821, 0xc20c41010a218405140a501062080851882028a05240831040428c4009444291041882021462080a22148420c410148218405140a301061100a40806228885140831040520c4009444289000051848200000c442840000321422000008a119000001190a201f0000538880004184a200000ca120807c00008e6006006082020c410146021480104051882020c0428802080a41040318085080410148308043010a08082029062004602140800a01201100f00e0210388620804129060207053806208061290402070534062080622902020705320620808128c402070527, 0x831040520c400945428b000021848028000443200a7a00008e2a0000881180a00021848028000864080a00011106028000443200a7800014e261062080a410c2029a05380830880520403114c429a041882029062004a6214c800019025100000642844000028c24100000650904000011065080f800029cc420c220148100c45030a181062080a410c01282850a083104052086101414284841882029062004a0a141800010c2401400022190053d0000470500008208c05000188240140004120c050000888301400022190053c0000a719] seg6_12_3 (by decide +kernel)

lemma seg6_12_1 : OK 6 5 12 (stk 6 5 0x1000101170001171777177777ff03) :=
  piece [0xc800041882500001043094000032082500000c44094000021902501f0000539c00e0c4100c4101484030a600c410104101464030a500c410106101444030a480c410106201424030a440c410106209404030a420c410144101064030a300c410146101044030a280c410146201024030a240c410146209004030a220c410148100c44030a180c410148200c24030a140c410148208c04030a120c410148300824030a0c0c410148308804030a0a004806003003006006010c41882029043080a0e142c23, 0x1882028c4408080e144c188202900310480e1438188202902310080e1434188202904308080e142c01000b00000c0100100278831040520c020942c287041882029061100a16143400010464014000622040500010464014000231100500008864014f000029c2c20c4100ca408045190a681062080652080128c8532083104032904101464298841882021461008a3214b020c41010a310025190a541062080851882028c85290831040520c201146428e041882029062004a32146800028c41200000a218480000110a118000045184800000944320000022190a03e0000c720, 0x3020c220148310025010a040000c81114000041844500000c8111400001208650000046221407c00014e02106208083114202820520083104051888101410288041882029043080a0814200001046428000061110a03e0000470400801004003c0300280380100a2188201882520080e14c4188202040518880e14b0188202080518480e14a8188202082518080e14a41882020c0510480e14981882020c2510080e14941882020c4508080e148c188202840418880e1470188202880418480e1468188202882418080e14641882028c0410480e14581882028c2410080e145428, 0x1a041882021462080a3814b000008c4428000022190a03e0000471c0000a11900200008c85008f000011c0c20c410106228405060a44106208083114202828521083104051888101418289041882028c44080a0a144420c410148218405060a141062080a410c2028285090830880520c4009414283000031048500000861214000031048500000482194000011888501f000053828418820188a4080a1814c020c4101045184050c0a5010620808328820286052408310405110610143028c041882028c82080a18145000008c4428000022190a03e00004722, 0x201882029061100804141000900c00600600c00c02188310405208610141c2858000408ca01000046428047800008e0e1062080622902028705320831040311481014342988418820208a3080a1c14a820c4101045184050d0a52106208083288202870526083104041944101434292841882028883080a1c146820c4101444184050d0a321062080a320820287051608310405190410143428a841844029062004a1a14380002844320000061110a0000104642800002410ca000008c44280f800029c3420c41008a4184051c0a701062080652082028e0523, 0x2108310405188240140c288841882029041180a06142420c410148308805030a0a0001022180a000110c8029e00002381841882018825200a0c14c020c410104128c05060a5010620808309440283052408310404188a101418291041882028824180a0c146020c410146120805060a281062080a3110202830512083104052046201418286041882029043080a0c14280000886428000023110a00000886428000041190a000010c24280f800029c1800008864014f400009c040106208083104a02010520062080a3104802010510062080a4104602010525, 0x611100500008864014f000011c1c20c410082520c050e0a701062080612904028705340831040311481014382990418820204a3100a1c14b020c4101045184050e0a5410620808328820287052608310405090620143828e041882028883080a1c146820c4101464104050e0a2c000142219000003088850000044519000002094640000082321407c00014e1c106208083104a02818517] seg6_12_2 (by decide +kernel)

lemma seg6_12_0 : OK 6 5 12 (stk 6 1 0x0) :=
  piece [0x9020c410106201425030a44106208083104a0281852108310405104041940c28c041882028c20208a06145020c410146201025030a241062080a310480281851108310405204031140c286041882029040184a06142820c410148208c05030a121062080a41804128185060831040520c220140c28280004088650000044321407c00008e0610620808310405280852008310405188202140428804188202904100ca02142020c410148308045010a081062080a41880128085020000a110c8000008864280f800011c0400008864280f800009c0000000000002b, 0x6410620806209480283853108310404080a31141c296041882020805184a0e14a820c410104128c05070a5210620808301441283852608310404184a20141c292841882020c45080a0e148c20c410142020c45070a381062080a201061283851a08310405104830141c28c841882028c04104a0e145820c410146120805070a2a1062080a311020283851308310405200620941c287041882029023100a0e143420c410148218405070a160000c222140000110c8501f00002383841882018820290a0614c020c410104101465030a50106208083080a22818528, 0xa020c410106128805060a4810620808311420283052208310405104830141828c041882028c24100a0c145020c410146220405060a241062080a408c40283050c08310405208610141828500003088850000082321407c00008e0c00010a110c0000510464000010a110c00001288640000044321407c00014e02106208083104a02810520083104051882401408288041882029041180a04142020c410148308805020a0800010221940000208c8501f0000238100200180180180180180180644188201040520ca0e14e020c4100c2029045070a68106208062014812838524, 0xe10620804129060287053808310403094820143829a0418820188a4080a1c14c820c4101025188050e0a5810620808228c20287052a083104041944101438293041882028483100a1c147020c4101444184050e0a341062080a3208202870516000022190a000010464280f800011c3820c410106209405030a421062080a310480281851108310405208230140c284841882029061100a061414000190222800008208ca0000190222800002510c8000008864280f800029c0c20c4100c4129005060a60106208082094602830522, 0x1062080a220c20286051808310405190410143028a0000110c850000082321407c00008e1801831040418820290042900310405188202100428803104052082019004284031040520c2011004282031040520c4009004281000600600600600600801910620806209480283853108310404104a30141c294841882020c25100a0e149420c410106228405070a461062080a209060283851908310405184820141c28a841882028c44080a0e144c20c410148118805070a1a1062080a410c20283850b000043090a00001882428000043090a00000944320000022190a03e0000a725, 0x1a10620804520c2028e053808310403290410147029a041882021462080a3814b000008c4428000022190a03e0000471c000064088050002082301400064088050000904301400022190053c0000a70308310404188a009414291041882020c45080a0a148420c410146220025050a241062080a3110202828511083104052086009414285041882029043080a0a142420c410148310025050a0c000086121400004104a30000086121400001208650000044321407c00014e0a106208062290202860530083104041146101430294041882020ca2080a18149021, 0x21848028000c41200a00021848028000482180a000110c8029e000053838418820188a4004a1a14c820c4100c45204050d0a6210620808228c01286852a083104041146101434294841882020ca2004a1a149820c4101065104050d0a4a1062080a220c01286851a08310405110610143428c841882028c82004a1a145820c4101464104050d0a2a1062080a418801286850e000041190a00001888508000041190a00000904328000022190a03e0000a719] seg6_12_1 (by decide +kernel)

public theorem balancedExt_6_5_12 : BalancedExt 6 5 12 :=
  balancedExt_of_ok seg6_12_0

#print axioms balancedExt_6_5_12


end Checker

section Main
variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Every finite simple graph of maximum degree at most five admits a proper
edge colouring in nine colours with no two-coloured cycle. -/
public theorem acyclicEdgeColourable_nine_of_maxDegree_le_five (h : G.maxDegree ≤ 5) :
    AcyclicEdgeColourable G 9 :=
  colourable_of_balancedExt balancedExt_5_4_9 (by decide) (by decide) G
    (fun v => (G.degree_le_maxDegree v).trans h)

/-- Every finite simple graph of maximum degree at most six admits a proper
edge colouring in twelve colours with no two-coloured cycle. -/
public theorem acyclicEdgeColourable_twelve_of_maxDegree_le_six (h : G.maxDegree ≤ 6) :
    AcyclicEdgeColourable G 12 :=
  colourable_of_balancedExt balancedExt_6_5_12 (by decide) (by decide) G
    (fun v => (G.degree_le_maxDegree v).trans h)

example (h : G.maxDegree ≤ 5) : SimpleGraph.AcyclicEdgeColourable G 9 :=
  acyclicEdgeColourable_nine_of_maxDegree_le_five G h

example (h : G.maxDegree ≤ 6) : SimpleGraph.AcyclicEdgeColourable G 12 :=
  acyclicEdgeColourable_twelve_of_maxDegree_le_six G h

#print axioms acyclicEdgeColourable_nine_of_maxDegree_le_five
#print axioms acyclicEdgeColourable_twelve_of_maxDegree_le_six
end Main


end D30A5
