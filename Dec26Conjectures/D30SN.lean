import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Tactic.FinCases
import Mathlib.Data.Set.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fin.VecNotation
import Mathlib.Order.Lattice.Nat

/-!
# Locally irregular chromatic index two for treelike snarks

The Petersen fragments of Abreu, Kaiser, Labbate & Mazzuoccolo (2016), Section 3,
can be placed around any bipartite core. Two separate permutations route the two
kinds of peripheral wire. No planarity, cyclic order, or tree condition is needed.
This gives a partial result on Botler & Lomenha, arXiv:2612.37965, Conjecture 2.

The definitions and two-colour equivalence below are adapted from PmS01Fix.
-/

namespace D30SN
open SimpleGraph
universe u v
section Defs
variable {V : Type u}

/-- Adjacent vertices have distinct degrees. -/
def LocallyIrregular (H : SimpleGraph V) : Prop :=
  ∀ x y, H.Adj x y → (H.neighborSet x).ncard ≠ (H.neighborSet y).ncard

/-- The subgraph of `G` formed by the edges of colour `i`. -/
def colorClass (G : SimpleGraph V) {k : ℕ} (c : Sym2 V → Fin k) (i : Fin k) : SimpleGraph V where
  Adj x y := G.Adj x y ∧ c s(x, y) = i
  symm := ⟨fun x y h => ⟨h.1.symm, by rw [Sym2.eq_swap]; exact h.2⟩⟩
  loopless := ⟨fun x h => G.loopless.irrefl x h.1⟩

/-- `G` has an edge colouring with `k` colours in which every colour class is locally irregular. -/
def LIColorable (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∃ c : Sym2 V → Fin k, ∀ i, LocallyIrregular (colorClass G c i)

/-- The locally irregular chromatic index (it is `0` if there is no such colouring). -/
noncomputable def chiIrr (G : SimpleGraph V) : ℕ := sInf {k | LIColorable G k}

/-- Every vertex has degree three. -/
def IsCubic (G : SimpleGraph V) : Prop := ∀ x, (G.neighborSet x).ncard = 3

/-- The number of neighbours of `x` in `R`. -/
noncomputable def deg (R : SimpleGraph V) (x : V) : ℕ := (R.neighborSet x).ncard

/-- `R` is a spanning subgraph of `G` whose degrees distinguish the ends of every edge of `G`. -/
def Splits (G R : SimpleGraph V) : Prop := R ≤ G ∧ ∀ x y, G.Adj x y → deg R x ≠ deg R y

end Defs

/-! ### Two colours on a cubic graph -/

section Two
variable {V : Type u} {G : SimpleGraph V}

lemma finite_nbr (hG : IsCubic G) (x : V) : (G.neighborSet x).Finite :=
  Set.finite_of_ncard_ne_zero (by rw [hG x]; decide)

lemma deg_add (hG : IsCubic G) {R S : SimpleGraph V} (hR : R ≤ G)
    (hS : ∀ x y, S.Adj x y ↔ G.Adj x y ∧ ¬ R.Adj x y) (x : V) : deg R x + deg S x = 3 := by
  have h : G.neighborSet x \ R.neighborSet x = S.neighborSet x := by
    ext y; simp [hS]
  have hsub : R.neighborSet x ⊆ G.neighborSet x := fun y hy => hR hy
  have := Set.ncard_sdiff_add_ncard_of_subset hsub (finite_nbr hG x)
  rw [h, hG x] at this
  unfold deg; omega

/-- For cubic graphs, a locally irregular 2-colouring is the same as a spanning subgraph whose
degrees distinguish the ends of every edge. -/
theorem liColorable_two_iff (hG : IsCubic G) : LIColorable G 2 ↔ ∃ R, Splits G R := by
  constructor
  · rintro ⟨c, hc⟩
    have key := deg_add hG (R := colorClass G c 0) (S := colorClass G c 1) (fun x y h => h.1)
      (fun x y => by
        have : c s(x, y) = 1 ↔ ¬ c s(x, y) = 0 := by omega
        simp only [colorClass, this]; tauto)
    refine ⟨colorClass G c 0, fun x y h => h.1, fun x y h => ?_⟩
    by_cases h0 : c s(x, y) = 0
    · exact hc 0 x y ⟨h, h0⟩
    · have h1 : c s(x, y) = 1 := by omega
      have h2 : deg (colorClass G c 1) x ≠ deg (colorClass G c 1) y := hc 1 x y ⟨h, h1⟩
      have := key x; have := key y; omega
  · rintro ⟨R, hR, hd⟩
    classical
    let c : Sym2 V → Fin 2 := fun e => if e ∈ R.edgeSet then 0 else 1
    have e0 : colorClass G c 0 = R := by
      ext x y
      simp only [colorClass, c, mem_edgeSet]
      constructor
      · rintro ⟨_, h⟩; by_contra h'; simp [h'] at h
      · intro h; exact ⟨hR h, by simp [h]⟩
    have key := deg_add hG (R := R) (S := colorClass G c 1) hR (fun x y => by
      simp only [colorClass, c, mem_edgeSet]
      by_cases h : R.Adj x y <;> simp [h])
    refine ⟨c, fun i => ?_⟩
    have hi : i = 0 ∨ i = 1 := by omega
    rcases hi with rfl | rfl
    · rw [e0]; exact fun x y h => hd x y (hR h)
    · intro x y h h'
      have := key x; have := key y; have := hd x y h.1
      change deg (colorClass G c 1) x = deg (colorClass G c 1) y at h'
      omega

/-- One colour never suffices for a nonempty cubic graph. -/
theorem not_liColorable_of_lt_two [Nonempty V] (hG : IsCubic G) {k : ℕ} (hk : k < 2) :
    ¬ LIColorable G k := by
  rintro ⟨c, hc⟩
  obtain ⟨x⟩ := ‹Nonempty V›
  have hx : (G.neighborSet x).Nonempty := Set.nonempty_of_ncard_ne_zero (by rw [hG x]; decide)
  obtain ⟨y, hy⟩ := hx
  have hall : ∀ z, (colorClass G c (c s(x, y))).neighborSet z = G.neighborSet z := by
    intro z; ext w
    have : c s(z, w) = c s(x, y) := by omega
    simp [colorClass, this]
  refine hc (c s(x, y)) x y ⟨hy, rfl⟩ ?_
  rw [hall, hall, hG x, hG y]

theorem chiIrr_eq_two_iff [Nonempty V] (hG : IsCubic G) : chiIrr G = 2 ↔ LIColorable G 2 := by
  constructor
  · intro h
    have hne : {k | LIColorable G k}.Nonempty := by
      by_contra h'
      rw [Set.not_nonempty_iff_eq_empty] at h'
      simp [chiIrr, h'] at h
    have := Nat.sInf_mem hne
    unfold chiIrr at h; rwa [h] at this
  · intro h
    refine le_antisymm (Nat.sInf_le h) ?_
    by_contra h'
    exact not_liColorable_of_lt_two hG (not_le.mp h')
      (Nat.sInf_mem (s := {k | LIColorable G k}) ⟨2, h⟩)

end Two

/-- The graph on `Fin n` with the listed edges. -/
def ofList {n : ℕ} (l : List (Fin n × Fin n)) : SimpleGraph (Fin n) where
  Adj i j := i ≠ j ∧ ((i, j) ∈ l ∨ (j, i) ∈ l)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

instance {n : ℕ} (l : List (Fin n × Fin n)) : DecidableRel (ofList l).Adj := fun i j =>
  inferInstanceAs (Decidable (i ≠ j ∧ ((i, j) ∈ l ∨ (j, i) ∈ l)))

lemma deg_eq_card {V : Type*} [Fintype V] (R : SimpleGraph V) [DecidableRel R.Adj] (x : V) :
    deg R x = (Finset.univ.filter fun y => R.Adj x y).card := by
  rw [deg, ← Set.ncard_coe_finset]; congr 1; ext y; simp


section Parity
variable {V : Type u} {G : SimpleGraph V}

/-- Add the single edge xy, without any additional vertices. -/
def withEdge (R : SimpleGraph V) (x y : V) (h : x ≠ y) : SimpleGraph V where
  Adj a b := R.Adj a b ∨ (a = x ∧ b = y) ∨ (a = y ∧ b = x)
  symm := ⟨by
    rintro a b (hab | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩)
    · exact Or.inl hab.symm
    · exact Or.inr (Or.inr ⟨rfl,rfl⟩)
    · exact Or.inr (Or.inl ⟨rfl,rfl⟩)⟩
  loopless := ⟨by
    rintro a (ha | ⟨rfl,e⟩ | ⟨rfl,e⟩)
    · exact ha.ne rfl
    · exact h e
    · exact h e.symm⟩

lemma cut_edge (hc : G.Connected) (s : Finset V) (hs : s.Nonempty)
    (z : V) (hz : z ∉ s) : ∃ x ∈ s, ∃ y ∉ s, G.Adj x y := by
  by_contra! h
  obtain ⟨x,hx⟩ := hs
  obtain ⟨p⟩ := hc.preconnected x z
  clear hc
  induction p with
  | nil => exact hz hx
  | @cons a b c hab _ ih =>
    have hb : b ∈ s := by by_contra hn; exact h a hx b hn hab
    exact ih hz hb

/-- Prescribe red degree parity on any proper subset of a connected finite cubic graph.
Peel a boundary vertex, then use its free edge to adjust its parity. -/
theorem prescribe (hc : G.Connected) (hg : IsCubic G) (b : V → Bool)
    (s : Finset V) (z : V) (hz : z ∉ s) :
    ∃ R : SimpleGraph V, R ≤ G ∧ (∀ x y, R.Adj x y → x ∈ s ∨ y ∈ s) ∧
      ∀ x ∈ s, deg R x % 2 = (b x).toNat := by
  classical
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases hs : s.Nonempty
    · obtain ⟨x,hx,y,hy,he⟩ := cut_edge hc s hs z hz
      obtain ⟨R,hR,hr,hp⟩ := ih (s.erase x) (Finset.erase_ssubset hx)
        (fun h => hz (Finset.mem_of_mem_erase h))
      have hxy := he.ne
      have hnot : y ∉ R.neighborSet x := by
        intro h
        rcases hr x y h with ha | ha
        · exact Finset.notMem_erase _ _ ha
        · exact hy (Finset.mem_of_mem_erase ha)
      by_cases h : deg R x % 2 = (b x).toNat
      · refine ⟨R,hR,fun a c e => (hr a c e).imp Finset.mem_of_mem_erase
            Finset.mem_of_mem_erase,fun a ha => ?_⟩
        by_cases hax : a = x
        · exact hax.symm ▸ h
        · exact hp a (Finset.mem_erase.mpr ⟨hax, ha⟩)
      refine ⟨withEdge R x y hxy, ?_, ?_, fun a ha => ?_⟩
      · rintro a c (e | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩)
        · exact hR e
        · exact he
        · exact he.symm
      · rintro a c (e | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩)
        · exact (hr a c e).imp Finset.mem_of_mem_erase Finset.mem_of_mem_erase
        · exact Or.inl hx
        · exact Or.inr hx
      by_cases hax : a = x
      · subst a
        have hh : (withEdge R x y hxy).neighborSet x = insert y (R.neighborSet x) := by
          ext w
          simp only [mem_neighborSet, withEdge, Set.mem_insert_iff]
          tauto
        have hf : (R.neighborSet x).Finite := (finite_nbr hg x).subset (fun _ e => hR e)
        unfold deg at h ⊢
        rw [hh, Set.ncard_insert_of_notMem hnot hf]
        cases hb : b x <;> rw [hb] at h <;> simp only [Bool.toNat_true, Bool.toNat_false] at * <;> omega
      · have hay : a ≠ y := fun e => hy (e ▸ ha)
        have hh : (withEdge R x y hxy).neighborSet a = R.neighborSet a := by
          ext w
          simp [withEdge, hax, hay]
        unfold deg
        rw [hh]
        exact hp a (Finset.mem_erase.mpr ⟨hax,ha⟩)
    · have hempty := Finset.not_nonempty_iff_eq_empty.mp hs
      subst s
      exact ⟨⊥, bot_le, by simp, by simp⟩
end Parity



/-! ### One Petersen fragment

Use the eight-cycle 0,...,7 with chords 15 and 37. Recover the Petersen graph by
adding adjacent vertices y and x with other neighbours 0,4 and 2,6 respectively.
Remove x and subdivide 0y,4y at 8,9. Vertex 10 is y. The five half-edges a₁,...,a₅
of Abreu et al. are at 8,9,10,6,2 respectively. -/

/-- The internal edges of the Petersen fragment F₀. -/
def edges : List (Fin 11 × Fin 11) :=
  [(0,1),(0,7),(1,2),(1,5),(2,3),(3,4),(3,7),(4,5),(5,6),(6,7),
    (0,8),(4,9),(8,10),(9,10)]

/-- Red edges internal to a fragment. The first bit is the colour of the central
spoke. The second selects one of two possible red degrees at its endpoint. -/
def paint : Bool → Bool → List (Fin 11 × Fin 11)
  | false, false => [(0,1),(0,7),(3,4),(4,5),(5,6),(6,7),(0,8),(4,9)]
  | false, true  => [(0,1),(0,7),(3,4),(4,5),(5,6),(6,7),(0,8),(4,9),(8,10)]
  | true,  false => [(1,5),(3,7),(5,6),(6,7),(8,10)]
  | true,  true  => [(1,5),(3,7),(5,6),(6,7),(8,10),(9,10)]

/-- Red degrees, including the incident external edges. -/
def D : Bool → Bool → Fin 11 → ℕ
  | false, false => ![3,1,0,1,3,2,3,2,1,2,0]
  | false, true  => ![3,1,0,1,3,2,3,2,2,2,1]
  | true,  false => ![0,1,0,1,0,2,3,2,1,1,2]
  | true,  true  => ![0,1,0,1,0,2,3,2,1,2,3]

/-- A red external edge is present at 6 and 9, and at 10 exactly when t is true. -/
def extra (t : Bool) (x : Fin 11) : ℕ :=
  if x = 6 ∨ x = 9 ∨ (x = 10 ∧ t = true) then 1 else 0

lemma paint_le : ∀ t b : Bool, ∀ x y, (ofList (paint t b)).Adj x y → (ofList edges).Adj x y := by
  decide +kernel

lemma paint_deg (t b : Bool) (x : Fin 11) :
    deg (ofList (paint t b)) x + extra t x = D t b x := by
  rw [deg_eq_card]
  revert t b x
  decide +kernel

lemma paint_internal : ∀ t b : Bool, ∀ x y,
    (ofList edges).Adj x y → D t b x ≠ D t b y := by
  decide +kernel

lemma paint_links : ∀ t b r s : Bool, D t b 2 ≠ D r s 8 ∧ D t b 6 ≠ D r s 9 := by
  decide

lemma paint_tip : ∀ t : Bool, D t false 10 ≠ D t true 10 := by decide

lemma paint_simple : ¬ (ofList edges).Adj 6 9 := by decide

/-! ### The assembly -/

variable {U : Type u} {I : Type v}

/-- Core vertices on the left, one labelled copy of F₀ per index on the right. -/
abbrev Vert (U : Type u) (I : Type v) := U ⊕ (I × Fin 11)

/-- A cubic graph with the indicated blocks and wires. The core is the subgraph
on U. Port 10 of copy i meets core vertex a i. Wires run from 2 to 8 according
to p and from 6 to 9 according to q. Taking p = q to be the successor permutation
of the leaves gives the peripheral part of a treelike snark. -/
structure Layout (G : SimpleGraph (Vert U I)) (a : I → U) (p q : Equiv.Perm I) : Prop where
  cubic : IsCubic G
  spokes : ∀ i x u, G.Adj (.inr (i,x)) (.inl u) ↔ x = 10 ∧ u = a i
  blocks : ∀ i x j y, G.Adj (.inr (i,x)) (.inr (j,y)) ↔
      (i = j ∧ (ofList edges).Adj x y) ∨
      (x = 2 ∧ y = 8 ∧ p i = j) ∨ (x = 8 ∧ y = 2 ∧ p j = i) ∨
      (x = 6 ∧ y = 9 ∧ q i = j) ∨ (x = 9 ∧ y = 6 ∧ q j = i)

/-- The induced graph on the core admits a proper binary vertex colouring. -/
def BipartiteCore (G : SimpleGraph (Vert U I)) : Prop :=
  ∃ b : U → Bool, ∀ u w, G.Adj (.inl u) (.inl w) → b u ≠ b w

/-- Keep R on the core and its boundary, and use the prescribed patterns and red
wires on the other vertices. -/
def fill (R : SimpleGraph (Vert U I)) (q : Equiv.Perm I) (t b : I → Bool) :
    SimpleGraph (Vert U I) where
  Adj
    | .inl u, z => R.Adj (.inl u) z
    | .inr v, .inl u => R.Adj (.inr v) (.inl u)
    | .inr (i,x), .inr (j,y) =>
        (i = j ∧ (ofList (paint (t i) (b i))).Adj x y) ∨
        (x = 6 ∧ y = 9 ∧ q i = j) ∨ (x = 9 ∧ y = 6 ∧ q j = i)
  symm := ⟨by
    rintro (u | ⟨i,x⟩) (w | ⟨j,y⟩) h
    · exact R.symm.symm _ _ h
    · exact R.symm.symm _ _ h
    · exact R.symm.symm _ _ h
    · rcases h with ⟨rfl,e⟩ | ⟨h1,h2,h3⟩ | ⟨h1,h2,h3⟩
      · exact Or.inl ⟨rfl,e.symm⟩
      · exact Or.inr (Or.inr ⟨h2,h1,h3⟩)
      · exact Or.inr (Or.inl ⟨h2,h1,h3⟩)⟩
  loopless := ⟨by
    rintro (u | ⟨i,x⟩) h
    · exact R.loopless.irrefl _ h
    · rcases h with ⟨_,e⟩ | ⟨e,f,_⟩ | ⟨e,f,_⟩
      · exact e.ne rfl
      · omega
      · omega⟩

variable {G R : SimpleGraph (Vert U I)} {a : I → U} {p q : Equiv.Perm I}
  {t b : I → Bool}

lemma fill_le (L : Layout G a p q) (hr : R ≤ G) : fill R q t b ≤ G := by
  rintro (u | ⟨i,x⟩) (w | ⟨j,y⟩) h
  · exact hr h
  · exact hr h
  · exact hr h
  · apply (L.blocks i x j y).mpr
    rcases h with ⟨e,f⟩ | h | h
    · exact Or.inl ⟨e,paint_le _ _ _ _ f⟩
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr h)))

lemma deg_core (R : SimpleGraph (Vert U I)) (q : Equiv.Perm I) (t b : I → Bool)
    (u : U) : deg (fill R q t b) (.inl u) = deg R (.inl u) := rfl



/-- The other endpoint of a possible red link, relevant only at 6, 9 and 10. -/
def outside (a : I → U) (q : Equiv.Perm I) (i : I) (x : Fin 11) : Vert U I :=
  if x = 6 then .inr (q i,9)
  else if x = 9 then .inr (q.symm i,6)
  else .inl (a i)

lemma outside_new (a : I → U) (q : Equiv.Perm I) (i : I) (x : Fin 11) :
    outside a q i x ∉ (fun z => Sum.inr (i,z)) ''
      (ofList (paint (t i) (b i))).neighborSet x := by
  rintro ⟨z,hz,he⟩
  have h := paint_le (t i) (b i) x z hz
  unfold outside at he
  split at he
  · obtain rfl := congrArg Prod.snd (Sum.inr.inj he)
    subst x
    exact paint_simple h
  · split at he
    · obtain rfl := congrArg Prod.snd (Sum.inr.inj he)
      subst x
      exact paint_simple h.symm
    · contradiction

lemma deg_fragment (L : Layout G a p q) (hr : R ≤ G)
    (ht : ∀ i, t i = true ↔ R.Adj (.inr (i,10)) (.inl (a i))) (b : I → Bool)
    (i : I) (x : Fin 11) : deg (fill R q t b) (.inr (i,x)) = D (t i) (b i) x := by
  let F : Fin 11 → Vert U I := fun z => .inr (i,z)
  let T := (ofList (paint (t i) (b i))).neighborSet x
  have hi : Function.Injective F := by intro r s e; exact congrArg Prod.snd (Sum.inr.inj e)
  have hsp : ∀ u, R.Adj (.inr (i,x)) (.inl u) ↔ x = 10 ∧ u = a i ∧ t i = true := by
    intro u
    constructor
    · intro h
      obtain ⟨rfl,rfl⟩ := (L.spokes i x u).mp (hr h)
      exact ⟨rfl,rfl,(ht i).mpr h⟩
    · rintro ⟨rfl,rfl,h⟩
      exact (ht i).mp h
  have hs : (fill R q t b).neighborSet (.inr (i,x)) =
      if x = 6 ∨ x = 9 ∨ (x = 10 ∧ t i = true) then insert (outside a q i x) (F '' T)
      else F '' T := by
    ext y
    cases y with
    | inl u =>
      simp only [mem_neighborSet, fill, hsp]
      by_cases h6 : x = 6
      · subst x; simp [F, outside]
      by_cases h9 : x = 9
      · subst x; simp [F, outside]
      simp only [h6, h9, false_or]
      split <;> simp [F, outside, h6, h9] <;> grind
    | inr z =>
      obtain ⟨j,y⟩ := z
      simp only [mem_neighborSet, fill]
      by_cases h6 : x = 6
      · subst x; simp [F,T,outside]; grind
      by_cases h9 : x = 9
      · subst x; simp [F,T,outside,Equiv.eq_symm_apply]; grind
      simp only [h6,h9,false_and,or_false,false_or]
      split <;> simp [F,T,outside,h6,h9] <;> tauto
  rw [← paint_deg, deg, hs]
  have hf : (F '' T).Finite := (Set.toFinite T).image _
  have hnew : outside a q i x ∉ F '' T := outside_new (t := t) (b := b) a q i x
  unfold extra
  split
  · rw [Set.ncard_insert_of_notMem hnew hf, Set.ncard_image_of_injective _ hi]
    rfl
  · rw [Set.ncard_image_of_injective _ hi, Nat.add_zero]
    rfl

/-- Any subgraph separating the core vertices along all core edges extends to a
two-colouring. It need only specify the core and the spokes, with arbitrary spoke
colours. No hypothesis on degrees at the fragment ends of the spokes is needed. -/
theorem extend (L : Layout G a p q) (hr : R ≤ G)
    (sep : ∀ u w, G.Adj (.inl u) (.inl w) → deg R (.inl u) ≠ deg R (.inl w)) :
    ∃ S, Splits G S ∧ ∀ u y, S.Adj (.inl u) y ↔ R.Adj (.inl u) y := by
  classical
  let t := fun i => decide (R.Adj (.inr (i,10)) (.inl (a i)))
  have ht : ∀ i, t i = true ↔ R.Adj (.inr (i,10)) (.inl (a i)) := by simp [t]
  let b := fun i => decide (D (t i) false 10 = deg R (.inl (a i)))
  have tip : ∀ i, D (t i) (b i) 10 ≠ deg R (.inl (a i)) := by
    intro i
    by_cases hi : D (t i) false 10 = deg R (.inl (a i))
    · have hb : b i = true := decide_eq_true hi
      rw [hb, ← hi]
      exact (paint_tip _).symm
    · have hb : b i = false := decide_eq_false hi
      rwa [hb]
  have hf := deg_fragment L hr ht b
  have sp : ∀ i x u, G.Adj (.inr (i,x)) (.inl u) →
      deg (fill R q t b) (.inr (i,x)) ≠ deg (fill R q t b) (.inl u) := by
    intro i x u e
    obtain ⟨rfl,rfl⟩ := (L.spokes i x u).mp e
    rw [hf, deg_core]
    exact tip _
  refine ⟨fill R q t b, ⟨fill_le L hr, ?_⟩, fun _ _ => Iff.rfl⟩
  rintro (u | ⟨i,x⟩) (w | ⟨j,y⟩) e
  · exact sep u w e
  · exact (sp j y u e.symm).symm
  · exact sp i x w e
  · rw [hf,hf]
    rcases (L.blocks i x j y).mp e with ⟨rfl,h⟩ | ⟨rfl,rfl,_⟩ | ⟨rfl,rfl,_⟩ |
        ⟨rfl,rfl,_⟩ | ⟨rfl,rfl,_⟩
    · exact paint_internal _ _ _ _ h
    · exact (paint_links _ _ _ _).1
    · exact (paint_links _ _ _ _).1.symm
    · exact (paint_links _ _ _ _).2
    · exact (paint_links _ _ _ _).2.symm

/-- Every connected cubic assembly of these Petersen fragments around a finite
bipartite core has locally irregular chromatic index exactly two. -/
theorem index_two [Finite U] [Nonempty I] (L : Layout G a p q)
    (hc : G.Connected) (hbp : BipartiteCore G) : chiIrr G = 2 := by
  classical
  obtain ⟨i⟩ := ‹Nonempty I›
  let _ : Nonempty (Vert U I) := ⟨.inr (i,0)⟩
  obtain ⟨b,hb⟩ := hbp
  let _ := Fintype.ofFinite U
  let s : Finset (Vert U I) := Finset.univ.image Sum.inl
  have hs : ∀ u, Sum.inl u ∈ s := by simp [s]
  obtain ⟨R,hr,_,hp⟩ := prescribe hc L.cubic (Sum.elim b (fun _ => false))
    s (.inr (i,0)) (by simp [s])
  have sep : ∀ u w, G.Adj (.inl u) (.inl w) → deg R (.inl u) ≠ deg R (.inl w) := by
    intro u w hw h
    have h1 : deg R (.inl u) % 2 = (b u).toNat := hp _ (hs u)
    have h2 : deg R (.inl w) % 2 = (b w).toNat := hp _ (hs w)
    rw [h, h2] at h1
    exact hb u w hw (by cases hbu : b u <;> cases hbw : b w <;> simp_all)
  obtain ⟨S,hsplit,_⟩ := extend L hr sep
  exact (chiIrr_eq_two_iff L.cubic).mpr ((liColorable_two_iff L.cubic).mpr ⟨S,hsplit⟩)

#print axioms prescribe
#print axioms extend
#print axioms index_two




/-! ### Direct construction, including the treelike snark family -/

/-- Construct the graph from a core H and a nonempty system of fragments. The
port 10 spoke of fragment i goes to a i. The two remaining pairs of half-edges
are joined by p and q respectively. -/
def assembly (H : SimpleGraph U) (a : I → U) (p q : Equiv.Perm I) :
    SimpleGraph (Vert U I) where
  Adj
    | .inl u, .inl v => H.Adj u v
    | .inl u, .inr (i,x) => x = 10 ∧ u = a i
    | .inr (i,x), .inl u => x = 10 ∧ u = a i
    | .inr (i,x), .inr (j,y) =>
        (i = j ∧ (ofList edges).Adj x y) ∨
        (x = 2 ∧ y = 8 ∧ p i = j) ∨ (x = 8 ∧ y = 2 ∧ p j = i) ∨
        (x = 6 ∧ y = 9 ∧ q i = j) ∨ (x = 9 ∧ y = 6 ∧ q j = i)
  symm := ⟨by
    rintro (u | ⟨i,x⟩) (w | ⟨j,y⟩) h
    · exact H.symm.symm _ _ h
    · exact h
    · exact h
    · rcases h with ⟨rfl,e⟩ | ⟨e,f,g⟩ | ⟨e,f,g⟩ | ⟨e,f,g⟩ | ⟨e,f,g⟩
      · exact Or.inl ⟨rfl,e.symm⟩
      · exact Or.inr (Or.inr (Or.inl ⟨f,e,g⟩))
      · exact Or.inr (Or.inl ⟨f,e,g⟩)
      · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨f,e,g⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨f,e,g⟩)))⟩
  loopless := ⟨by
    rintro (u | ⟨i,x⟩) h
    · exact H.loopless.irrefl _ h
    · rcases h with ⟨_,e⟩ | ⟨e,f,_⟩ | ⟨e,f,_⟩ | ⟨e,f,_⟩ | ⟨e,f,_⟩
      · exact e.ne rfl
      all_goals omega⟩

variable {H : SimpleGraph U}

lemma core_reachable (hc : H.Connected) (a : I → U) (p q : Equiv.Perm I) (u v : U) :
    (assembly H a p q).Reachable (.inl u) (.inl v) := by
  obtain ⟨w⟩ := hc.preconnected u v
  induction w with
  | nil => exact .refl _
  | cons h _ ih =>
    exact (show (assembly H a p q).Adj (.inl _) (.inl _) from h).reachable.trans ih

lemma to_anchor (H : SimpleGraph U) (a : I → U) (p q : Equiv.Perm I) (i : I) (x : Fin 11) :
    (assembly H a p q).Reachable (.inl (a i)) (.inr (i,x)) := by
  let J := assembly H a p q
  have h : J.Adj (.inl (a i)) (.inr (i,10)) := ⟨rfl,rfl⟩
  have step : ∀ r s : Fin 11, (ofList edges).Adj r s →
      J.Reachable (.inl (a i)) (.inr (i,r)) →
      J.Reachable (.inl (a i)) (.inr (i,s)) :=
    fun r s e w => w.trans (show J.Adj (.inr (i,r)) (.inr (i,s)) from Or.inl ⟨rfl,e⟩).reachable
  have h10 := h.reachable
  have h8 := step 10 8 (by decide) h10
  have h9 := step 10 9 (by decide) h10
  have h0 := step 8 0 (by decide) h8
  have h1 := step 0 1 (by decide) h0
  have h2 := step 1 2 (by decide) h1
  have h3 := step 2 3 (by decide) h2
  have h4 := step 3 4 (by decide) h3
  have h5 := step 4 5 (by decide) h4
  have h6 := step 5 6 (by decide) h5
  have h7 := step 6 7 (by decide) h6
  fin_cases x <;> assumption

lemma assembly_connected (hc : H.Connected) (a : I → U) (p q : Equiv.Perm I) :
    (assembly H a p q).Connected := by
  obtain ⟨r⟩ := hc.nonempty
  have fromRoot : ∀ z, (assembly H a p q).Reachable (.inl r) z := by
    rintro (u | ⟨i,x⟩)
    · exact core_reachable hc a p q r u
    · exact (core_reachable hc a p q r (a i)).trans (to_anchor H a p q i x)
  let _ : Nonempty (Vert U I) := ⟨.inl r⟩
  exact ⟨fun x y => (fromRoot x).symm.trans (fromRoot y)⟩

/-- The external neighbour of each of the five ports. The value elsewhere is unused. -/
def endOf (a : I → U) (p q : Equiv.Perm I) (i : I) (x : Fin 11) : Vert U I :=
  if x = 2 then .inr (p i,8) else if x = 8 then .inr (p.symm i,2)
  else outside a q i x

/-- The five ports of F₀. -/
def ports : Finset (Fin 11) := {2,6,8,9,10}

lemma fragment_degree (x : Fin 11) :
    deg (ofList edges) x + (if x ∈ ports then 1 else 0) = 3 := by
  rw [deg_eq_card]
  revert x
  decide +kernel

lemma assembly_layout [Finite U] [Finite I] (p q : Equiv.Perm I)
    (h : ∀ u, deg H u + {i | a i = u}.ncard = 3) :
    Layout (assembly H a p q) a p q := by
  classical
  refine ⟨?_, fun _ _ _ => Iff.rfl, fun _ _ _ _ => Iff.rfl⟩
  rintro (u | ⟨i,x⟩)
  · let W : I → Vert U I := fun j => .inr (j,10)
    have hinj : Function.Injective W := by intro r s he; exact congrArg Prod.fst (Sum.inr.inj he)
    have hs : (assembly H a p q).neighborSet (.inl u) =
        (Sum.inl '' H.neighborSet u) ∪ (W '' {i | a i = u}) := by
      ext z
      rcases z with w | ⟨j,y⟩
      · simp [assembly,W]
      · simp [assembly,W]; grind
    have hd : Disjoint (Sum.inl '' H.neighborSet u) (W '' {i | a i = u}) := by
      rw [Set.disjoint_left]
      rintro _ ⟨_,_,rfl⟩ ⟨_,_,he⟩
      contradiction
    rw [hs, Set.ncard_union_eq hd, Set.ncard_image_of_injective _ Sum.inl_injective,
      Set.ncard_image_of_injective _ hinj]
    exact h u
  · let F : Fin 11 → Vert U I := fun z => .inr (i,z)
    let T := (ofList edges).neighborSet x
    have hi : Function.Injective F := by intro r s e; exact congrArg Prod.snd (Sum.inr.inj e)
    have hs : (assembly H a p q).neighborSet (.inr (i,x)) =
        if x ∈ ports then insert (endOf a p q i x) (F '' T) else F '' T := by
      ext z
      rcases z with u | ⟨j,y⟩
      · simp only [mem_neighborSet, assembly]
        simp [ports, endOf, outside, F]; split_ifs <;> grind
      · simp only [mem_neighborSet, assembly]
        simp [ports, endOf, outside, F, T]
        split_ifs <;> simp [Equiv.eq_symm_apply] <;> grind
    have hn : endOf a p q i x ∉ F '' T := by
      rintro ⟨z,hz,he⟩
      have he28 : ¬ (ofList edges).Adj 2 8 := by decide
      unfold endOf outside at he
      split_ifs at he
      · obtain rfl := congrArg Prod.snd (Sum.inr.inj he)
        subst x
        exact he28 hz
      · obtain rfl := congrArg Prod.snd (Sum.inr.inj he)
        subst x
        exact he28 (Adj.symm hz)
      · obtain rfl := congrArg Prod.snd (Sum.inr.inj he)
        subst x
        exact paint_simple hz
      · obtain rfl := congrArg Prod.snd (Sum.inr.inj he)
        subst x
        exact paint_simple (Adj.symm hz)
    rw [hs, ← fragment_degree x]
    split
    · rw [Set.ncard_insert_of_notMem hn ((Set.toFinite T).image _),
        Set.ncard_image_of_injective _ hi]
      rfl
    · rw [Set.ncard_image_of_injective _ hi, Nat.add_zero]
      rfl



/-- Arbitrary finite connected bipartite core, degree deficiencies filled by the
spokes, and two unrestricted permutations. There is no snark hypothesis. -/
theorem assembly_index_two [Finite U] [Finite I] [Nonempty I]
    (p q : Equiv.Perm I) (hc : H.Connected)
    (h : ∀ u, deg H u + {i | a i = u}.ncard = 3)
    (hb : ∃ b : U → Bool, ∀ u w, H.Adj u w → b u ≠ b w) :
    chiIrr (assembly H a p q) = 2 :=
  index_two (assembly_layout p q h) (assembly_connected hc a p q) hb

-- The bridge induction is adapted from NightS01R2.exists_potential.
lemma forest_bipartite [Finite U] (H : SimpleGraph U) (h : H.IsAcyclic) :
    ∃ b : U → Bool, ∀ u w, H.Adj u w → b u ≠ b w := by
  classical
  suffices ∀ n : ℕ, ∀ J : SimpleGraph U, J.edgeSet.ncard = n → J.IsAcyclic →
      ∃ b : U → Bool, ∀ u w, J.Adj u w → b u ≠ b w from this _ H rfl h
  intro n
  induction n with
  | zero =>
    intro J hn _
    refine ⟨fun _ => false, fun x y e => ?_⟩
    rw [Set.ncard_eq_zero] at hn
    have he : s(x,y) ∈ J.edgeSet := e
    rw [hn] at he
    exact he.elim
  | succ n ih =>
    intro J hn hj
    obtain ⟨e,he⟩ : J.edgeSet.Nonempty := Set.nonempty_of_ncard_ne_zero (by omega)
    induction e using Sym2.ind with
    | _ r s =>
    have hb := isBridge_iff.mp (isAcyclic_iff_forall_adj_isBridge.mp hj he)
    obtain ⟨b,hb'⟩ := ih (J.deleteEdges {s(r,s)}) (by
      rw [edgeSet_deleteEdges, Set.ncard_sdiff_singleton_of_mem he]; omega)
      (hj.anti (deleteEdges_le _))
    let J' := J.deleteEdges {s(r,s)}
    let c := fun x => if J'.Reachable s x ∧ b r = b s then !(b x) else b x
    have hdiff : c r ≠ c s := by
      have hnreach : ¬ J'.Reachable s r := fun hr => hb hr.symm
      simp only [c, hnreach, Reachable.refl, false_and, true_and, ite_false]
      cases b r <;> cases b s <;> decide
    refine ⟨c,fun x y e => ?_⟩
    by_cases hxy : s(x,y) = s(r,s)
    · rw [Sym2.eq_iff] at hxy
      rcases hxy with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact hdiff
      · exact hdiff.symm
    have h' : J'.Adj x y := deleteEdges_adj.mpr ⟨e,by simpa using hxy⟩
    have hr : J'.Reachable s x ↔ J'.Reachable s y :=
      ⟨fun r => r.trans h'.reachable, fun r => r.trans h'.symm.reachable⟩
    have hne := hb' _ _ h'
    unfold c
    rw [hr]
    split
    · simpa using hne
    · exact hne

/-- Treelike snarks of Abreu et al., §3. H is the tree on the nonleaves,
a sends each leaf to its parent, and next is the successor around the leaf cycle.
The conclusion even holds with arbitrary order and multiple cycles. -/
theorem treelike_index_two [Finite U] [Finite I] [Nonempty I]
    (next : Equiv.Perm I) (hT : H.IsTree)
    (h : ∀ u, deg H u + {i | a i = u}.ncard = 3) :
    chiIrr (assembly H a next next) = 2 :=
  assembly_index_two next next hT.connected h (forest_bipartite H hT.isAcyclic)

#print axioms assembly_index_two
#print axioms treelike_index_two

end D30SN

