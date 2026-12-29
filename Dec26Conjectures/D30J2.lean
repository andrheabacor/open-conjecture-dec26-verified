import Mathlib.Combinatorics.Hall.Basic
import Mathlib.Combinatorics.SimpleGraph.Tutte
import Mathlib.Combinatorics.SimpleGraph.Connectivity.EdgeConnectivity
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Set.Card
import Mathlib.Tactic.Tauto

/-!
# Six-edge partitions of three-edge-connected cubic graphs

Conjecture 1.1 of Barát, Blázsik, Máčajová and Mazák (arXiv:2612.40746v1),
restricted to part size six and finite simple cubic graphs.

We use Tutte twice, before and after contracting a perfect matching. Hall's theorem
assigns the remaining edges to the endpoints of the matching. The partition
definitions, bookkeeping and some counting arguments are adapted from the earlier
project files PmD6 and PmD5.
-/

namespace D30J2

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

/-- `M` can be partitioned into connected pieces with exactly `s` edges. -/
inductive Tiled (G : SimpleGraph V) (s : ℕ) : Finset (Sym2 V) → Prop
  | nil : Tiled G s ∅
  | cons {R M : Finset (Sym2 V)} : Conn G R → R.card = s → Disjoint R M → Tiled G s M →
      Tiled G s (R ∪ M)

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

lemma exists_parts {s : ℕ} (hs : 1 ≤ s) {M : Finset (Sym2 V)} (h : Tiled G s M) {R : Finset (Sym2 V)} (hR : Conn G R)
    (c1 : 1 ≤ R.card) (c5 : R.card ≤ s) (d : Disjoint M R) :
    ∃ (k : ℕ) (P : Fin (k + 1) → G.Subgraph), (∀ i, (P i).Connected) ∧
      (∀ i j, i ≠ j → Disjoint (P i).edgeSet (P j).edgeSet) ∧
      (⋃ i, (P i).edgeSet) = ((M ∪ R : Finset (Sym2 V)) : Set (Sym2 V)) ∧
      (∀ i, 1 ≤ (P i).edgeSet.ncard ∧ (P i).edgeSet.ncard ≤ s) ∧
      (∀ i : Fin (k + 1), (i : ℕ) + 1 < k + 1 → (P i).edgeSet.ncard = s) := by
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
    have cK : K.edgeSet.ncard = s := by rw [eK, Set.ncard_coe_finset, r]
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
      · simp [cK, hs]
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

end Graph

section Cubic
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

lemma handshake {d : ℕ} (h3 : G.IsRegularOfDegree d) (C : Finset V) :
    d * C.card = 2 * (ins G C).card + (bd G C).card := by
  have h1 : ∑ v ∈ C, (G.edgeFinset.filter fun e => v ∈ e).card =
      ∑ e ∈ G.edgeFinset, (C.filter fun v => v ∈ e).card :=
    Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (fun v e => v ∈ e)
  have h2 : ∀ v ∈ C, (G.edgeFinset.filter fun e => v ∈ e).card = d := by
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
  rw [f1, f2, Nat.mul_comm] at h1
  omega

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

end Cubic

section Matching
open scoped Classical
variable {J : Type*} [Fintype J] [DecidableEq J] {E : Type*} [DecidableEq E]

/-- Tutte with cut certificates. Each odd shore has ≥ d labels leaving it.
Each deleted vertex absorbs at most d such labels. One extra allowance of d
is harmless by parity, allowing a single vertex to have been set aside. -/
lemma mate_of_cuts (G : SimpleGraph J) (ev : Even (Fintype.card J)) (d : ℕ) (hd : 0 < d)
    (D : Finset J → Finset E) (B : J → Finset E) (R : Finset E)
    (cap : ∀ j, (B j).card ≤ d) (rem : R.card ≤ d)
    (low : ∀ S : Finset J, Odd S.card → d ≤ (D S).card)
    (sep : ∀ S T : Finset J, Disjoint S T → (∀ i ∈ S, ∀ j ∈ T, ¬ G.Adj i j) → Disjoint (D S) (D T))
    (cover : ∀ (S : Finset J) (u : Set J), (∀ i ∈ S, ∀ j, G.Adj i j → j ∉ S → j ∈ u) →
      D S ⊆ R ∪ u.toFinset.biUnion B) :
    ∃ μ : J → J, (∀ x, G.Adj x (μ x)) ∧ ∀ x, μ (μ x) = x := by
  classical
  obtain ⟨M, hM⟩ : ∃ M : G.Subgraph, M.IsPerfectMatching := by
    rw [SimpleGraph.tutte]
    intro u hu
    unfold SimpleGraph.IsTutteViolator at hu
    set H := ((⊤ : G.Subgraph).deleteVerts u).coe with hH
    let C : H.ConnectedComponent → Finset J := fun c =>
      Finset.univ.filter fun x => ∃ y ∈ c.supp, (y : J) = x
    have cC : ∀ c, (C c).card = c.supp.ncard := by
      intro c
      rw [← Set.ncard_image_of_injective c.supp Subtype.val_injective, ← Set.ncard_coe_finset]
      congr 1
      ext x; simp only [C, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq,
        Set.mem_image]
    have out : ∀ c, ∀ a ∈ C c, ∀ b, G.Adj a b → b ∉ C c → b ∈ u := by
      intro c a ha b hab hb
      by_contra hbu
      simp only [C, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
      obtain ⟨y, hy, rfl⟩ := ha
      apply hb
      have hb' : b ∈ ((⊤ : G.Subgraph).deleteVerts u).verts := by simp [hbu]
      refine ⟨⟨b, hb'⟩, ?_, rfl⟩
      rw [SimpleGraph.ConnectedComponent.mem_supp_iff] at hy ⊢
      rw [← hy, SimpleGraph.ConnectedComponent.eq]
      refine SimpleGraph.Adj.reachable ?_
      rw [hH, SimpleGraph.Subgraph.coe_adj, SimpleGraph.Subgraph.deleteVerts_adj]
      have hy2 := y.2
      simp only [SimpleGraph.Subgraph.deleteVerts_verts, SimpleGraph.Subgraph.verts_top,
        Set.mem_sdiff, Set.mem_univ, true_and] at hy2
      simp [hbu, hy2, hab.symm]
    have nu : ∀ c, ∀ a ∈ C c, a ∉ u := by
      intro c a ha
      simp only [C, Finset.mem_filter, Finset.mem_univ, true_and] at ha
      obtain ⟨y, -, rfl⟩ := ha
      have hy2 := y.2
      simp only [SimpleGraph.Subgraph.deleteVerts_verts, SimpleGraph.Subgraph.verts_top,
        Set.mem_sdiff, Set.mem_univ, true_and] at hy2
      exact hy2
    have uniq : ∀ c c' a, a ∈ C c → a ∈ C c' → c = c' := by
      intro c c' a ha ha'
      simp only [C, Finset.mem_filter, Finset.mem_univ, true_and] at ha ha'
      obtain ⟨y, hy, rfl⟩ := ha
      obtain ⟨y', hy', h'⟩ := ha'
      rw [Subtype.val_injective h'] at hy'
      rw [SimpleGraph.ConnectedComponent.mem_supp_iff] at hy hy'
      exact hy.symm.trans hy'
    have h1 : H.oddComponents.toFinset.card * d ≤
        ∑ c ∈ H.oddComponents.toFinset, (D (C c)).card := by
      rw [← smul_eq_mul]
      refine Finset.card_nsmul_le_sum _ _ _ fun c hc => ?_
      rw [Set.mem_toFinset] at hc
      exact low _ (by rw [cC]; exact hc)
    have h2 : ∑ c ∈ H.oddComponents.toFinset, (D (C c)).card ≤
        (R ∪ u.toFinset.biUnion B).card := by
      rw [← Finset.card_biUnion]
      · exact Finset.card_le_card (Finset.biUnion_subset.mpr fun c _ => cover _ _ (out c))
      · intro c _ c' _ hcc
        apply sep
        · exact Finset.disjoint_left.mpr fun a ha ha' => hcc (uniq c c' a ha ha')
        · intro i hi j hj hij
          exact nu c' j hj (out c i hi j hij fun hj' => hcc (uniq c c' j hj' hj))
    have h4 : (u.toFinset.biUnion B).card ≤ u.toFinset.card * d :=
      Finset.card_biUnion_le_card_mul _ _ _ fun v _ => cap v
    have h5 := (h1.trans h2).trans (Finset.card_union_le _ _)
    have h6 : H.oddComponents.toFinset.card ≤ u.toFinset.card + 1 := by
      apply Nat.le_of_mul_le_mul_right _ hd
      rw [Nat.add_mul, one_mul]
      omega
    have parity := SimpleGraph.odd_ncard_oddComponents H
    have cv : Nat.card ((⊤ : G.Subgraph).deleteVerts u).verts = uᶜ.ncard := by
      rw [Nat.card_coe_set_eq, SimpleGraph.Subgraph.deleteVerts_verts,
        SimpleGraph.Subgraph.verts_top, Set.compl_eq_univ_sdiff]
    rw [cv] at parity
    have add := Set.ncard_add_ncard_compl u
    rw [Nat.card_eq_fintype_card] at add
    rw [← Set.ncard_eq_toFinset_card', ← Set.ncard_eq_toFinset_card'] at h6
    rw [Nat.odd_iff, Nat.odd_iff] at parity
    rw [Nat.even_iff] at ev
    omega
  rw [SimpleGraph.Subgraph.isPerfectMatching_iff] at hM
  choose μ hμ hu using hM
  exact ⟨μ, fun x => (hμ x).adj_sub, fun x => (hu (μ x) x (hμ x).symm).symm⟩

end Matching

section Blocks
variable {V J : Type*} [Fintype V] [DecidableEq V] [Fintype J] [DecidableEq J]
  {G : SimpleGraph V} [DecidableRel G.Adj]

lemma bd_form {S : Finset V} {e : Sym2 V} (h : e ∈ bd G S) :
    ∃ x y, e = s(x, y) ∧ x ∈ S ∧ y ∉ S ∧ G.Adj x y := by
  induction e with
  | _ x y =>
    rw [mem_bd] at h
    rcases h with ⟨a, ⟨i, j⟩ | ⟨i, j⟩⟩
    · exact ⟨x, y, rfl, i, j, a⟩
    · exact ⟨y, x, Sym2.eq_swap, j, i, a.symm⟩

/-- The parts indexed by J can be paired across edges of G. L contains any
vertices set aside. Boundary sizes are computed before contraction. -/
lemma pair_blocks (H : SimpleGraph J) (ev : Even (Fintype.card J)) (d : ℕ) (hd : 0 < d)
    (P : J → Finset V) (L : Finset V)
    (dis : ∀ i j x, x ∈ P i → x ∈ P j → i = j)
    (dl : ∀ i x, x ∈ P i → x ∉ L)
    (all : ∀ x, x ∈ L ∨ ∃ i, x ∈ P i)
    (adj : ∀ i j, i ≠ j → ∀ x ∈ P i, ∀ y ∈ P j, G.Adj x y → H.Adj i j)
    (cap : ∀ j, (bd G (P j)).card ≤ d) (rem : (bd G L).card ≤ d)
    (low : ∀ S : Finset J, Odd S.card → d ≤ (bd G (S.biUnion P)).card) :
    ∃ μ : J → J, (∀ x, H.Adj x (μ x)) ∧ ∀ x, μ (μ x) = x := by
  classical
  refine mate_of_cuts H ev d hd (fun S => bd G (S.biUnion P)) (fun i => bd G (P i))
    (bd G L) cap rem low ?_ ?_
  · intro S T dst sep
    rw [Finset.disjoint_left]
    intro e he he'
    obtain ⟨x, y, rfl, hx, _, a⟩ := bd_form he
    obtain ⟨i, hi, hx⟩ := Finset.mem_biUnion.mp hx
    rw [mem_bd] at he'
    rcases he'.2 with h | h
    · obtain ⟨j, hj, hjx⟩ := Finset.mem_biUnion.mp h.1
      exact Finset.disjoint_left.mp dst hi (dis i j x hx hjx ▸ hj)
    · obtain ⟨j, hj, hjy⟩ := Finset.mem_biUnion.mp h.2
      exact sep i hi j hj (adj i j (fun h => Finset.disjoint_left.mp dst hi (h ▸ hj))
        x hx y hjy a)
  · intro S u out e he
    obtain ⟨x, y, rfl, hx, hy, a⟩ := bd_form he
    obtain ⟨i, hi, hx⟩ := Finset.mem_biUnion.mp hx
    rw [Finset.mem_union]
    rcases all y with yl | ⟨j, jy⟩
    · exact .inl (mem_bd.mpr ⟨a, .inr ⟨dl i x hx, yl⟩⟩)
    · have nj : j ∉ S := fun hj => hy (Finset.mem_biUnion.mpr ⟨j, hj, jy⟩)
      have ne : i ≠ j := by rintro rfl; exact nj hi
      have ju := out i hi j (adj i j ne x hx y jy a) nj
      exact .inr (Finset.mem_biUnion.mpr ⟨j, Set.mem_toFinset.mpr ju,
        mem_bd.mpr ⟨a, .inr ⟨fun h => ne (dis i j x hx h), jy⟩⟩⟩)

/-- An odd subset of an even universe has points on both sides. -/
lemma proper (ev : Even (Fintype.card J)) (S : Finset J) (ho : Odd S.card) :
    S.Nonempty ∧ Sᶜ.Nonempty := by
  refine ⟨Finset.card_pos.mp ho.pos, Finset.card_pos.mp ?_⟩
  rw [Finset.card_compl]
  have b := Finset.card_le_univ S
  rw [Nat.even_iff] at ev
  rw [Nat.odd_iff] at ho
  omega

lemma bd_zero (G : SimpleGraph V) [DecidableRel G.Adj] : bd G ∅ = ∅ := by
  ext e
  induction e with | _ x y => simp [mem_bd]

lemma handshake_all {d : ℕ} (hr : G.IsRegularOfDegree d) :
    d * Fintype.card V = 2 * G.edgeFinset.card := by
  have h := handshake hr Finset.univ
  have hi : ins G Finset.univ = G.edgeFinset := by simp [ins]
  have hb : bd G Finset.univ = ∅ := by simp [bd]
  simpa [hi, hb] using h

lemma first_pairing (hr : G.IsRegularOfDegree 3) (hc : G.IsEdgeConnected 3) :
    ∃ μ : V → V, (∀ x, G.Adj x (μ x)) ∧ ∀ x, μ (μ x) = x := by
  have ev : Even (Fintype.card V) := by
    have := handshake_all hr
    rw [Nat.even_iff]
    omega
  refine pair_blocks (G := G) G ev 3 (by decide) (fun v => {v}) ∅ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · simp
  · simp
  · simp
  · simp
  · intro j
    have h := handshake hr {j}
    rw [Finset.card_singleton] at h
    omega
  · simp [bd_zero]
  · intro S ho
    obtain ⟨h, h'⟩ := proper ev S ho
    simpa using three_le_bd hc h h'

end Blocks

section Assignment
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Each vertex of a two-regular graph can take a distinct incident edge.
This uses every edge. -/
lemma assign (hr : G.IsRegularOfDegree 2) :
    ∃ f : V → Sym2 V, Function.Injective f ∧ (∀ x, x ∈ f x) ∧
      Finset.univ.image f = G.edgeFinset := by
  have hall : ∀ S : Finset V, S.card ≤ (S.biUnion (fun v => G.incidenceFinset v)).card := by
    intro S
    let T := S.biUnion (fun v => G.incidenceFinset v)
    have h : S.card * 2 ≤ T.card * 2 := by
      apply Finset.card_mul_le_card_mul (fun (x : V) (e : Sym2 V) => x ∈ e)
      · intro x hx
        rw [← hr x, ← SimpleGraph.card_incidenceFinset_eq_degree]
        apply Finset.card_le_card
        intro e he
        exact Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨x,hx,he⟩,
          (SimpleGraph.mem_incidenceFinset.mp he).2⟩
      · intro e _
        induction e with
        | _ x y =>
          apply le_trans (b := ({x,y} : Finset V).card)
          · apply Finset.card_le_card
            intro z hz
            simpa [Sym2.mem_iff] using (Finset.mem_filter.mp hz).2
          · exact Finset.card_le_two
    exact Nat.le_of_mul_le_mul_right h (by decide)
  obtain ⟨f, inj, hf⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective _).mp hall
  refine ⟨f, inj, fun x => (SimpleGraph.mem_incidenceFinset.mp (hf x)).2, ?_⟩
  apply Finset.eq_of_subset_of_card_le
  · intro e he
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp he
    exact SimpleGraph.mem_edgeFinset.mpr (SimpleGraph.mem_incidenceFinset.mp (hf x)).1
  · rw [Finset.card_image_of_injective _ inj, Finset.card_univ]
    have := handshake_all hr
    omega

/-- The graph left after deleting the edges joining matched partners. -/
def rest (G : SimpleGraph V) (μ : V → V) (inv : ∀ x, μ (μ x) = x) : SimpleGraph V where
  Adj x y := G.Adj x y ∧ y ≠ μ x
  symm := ⟨fun x y h => ⟨h.1.symm, fun e => h.2 (by rw [e, inv])⟩⟩
  loopless := ⟨fun x h => h.1.ne rfl⟩

end Assignment

section Packing
variable {V J : Type*} [DecidableEq V] [Fintype J] [DecidableEq J] {G : SimpleGraph V}

/-- Unite the triples in each pair, then remove the pair and continue. -/
lemma pack (T : J → Finset (Sym2 V)) (sz : ∀ i, (T i).card = 3)
    (dis : ∀ i j, i ≠ j → Disjoint (T i) (T j)) (μ : J → J)
    (inv : ∀ x, μ (μ x) = x) (ne : ∀ x, x ≠ μ x)
    (co : ∀ i, Conn G (T i ∪ T (μ i))) :
    Tiled G 6 (Finset.univ.biUnion T) := by
  suffices ∀ S : Finset J, (∀ i ∈ S, μ i ∈ S) → Tiled G 6 (S.biUnion T) from
    this _ (by simp)
  intro S
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    intro cl
    rcases S.eq_empty_or_nonempty with rfl | ⟨i, hi⟩
    · simpa using (Tiled.nil : Tiled G 6 ∅)
    let R := S \ {i, μ i}
    have rm : ∀ j, j ∈ R ↔ j ∈ S ∧ j ≠ i ∧ j ≠ μ i := by simp [R]
    have sub : R ⊂ S :=
      ⟨Finset.sdiff_subset, fun h => ((rm i).mp (h hi)).2.1 rfl⟩
    have rc : ∀ j ∈ R, μ j ∈ R := by
      intro j hj
      obtain ⟨h, h1, h2⟩ := (rm j).mp hj
      exact (rm _).mpr ⟨cl _ h, fun e => h2 (by rw [← e, inv]),
        fun e => h1 (by simpa only [inv] using congrArg μ e)⟩
    have eq : S = insert i (insert (μ i) R) := by
      have := cl i hi
      ext j
      rw [Finset.mem_insert, Finset.mem_insert, rm]
      grind
    rw [eq, Finset.biUnion_insert, Finset.biUnion_insert, ← Finset.union_assoc]
    refine Tiled.cons (co i) ?_ ?_ (ih R sub rc)
    · rw [Finset.card_union_of_disjoint (dis _ _ (ne i)), sz, sz]
    · rw [Finset.disjoint_biUnion_right]
      intro j hj
      obtain ⟨_, h1, h2⟩ := (rm j).mp hj
      exact Finset.disjoint_union_left.mpr ⟨dis _ _ h1.symm, dis _ _ h2.symm⟩

variable [Fintype V] [DecidableRel G.Adj]

lemma finish_tail {M R : Finset (Sym2 V)} (h : Tiled G 6 M) (c : Conn G R)
    (lo : 1 ≤ R.card) (hi : R.card ≤ 6) (d : Disjoint M R) (eq : M ∪ R = G.edgeFinset) :
    HasSPartition G 6 := by
  obtain ⟨k, P, h1, h2, h3, h4, h5⟩ := exists_parts (by decide) h c lo hi d
  rw [eq, SimpleGraph.coe_edgeFinset] at h3
  exact ⟨k+1, P, h1, h2, h3, h4, h5⟩

lemma finish_exact {M : Finset (Sym2 V)} (h : Tiled G 6 M) (eq : M = G.edgeFinset) :
    HasSPartition G 6 := by
  cases h with
  | nil =>
    refine ⟨0, Fin.elim0, fun i => i.elim0, fun i => i.elim0, ?_, fun i => i.elim0,
      fun i => i.elim0⟩
    rw [Set.iUnion_of_empty, ← SimpleGraph.coe_edgeFinset, ← eq, Finset.coe_empty]
  | cons c r d h =>
    exact finish_tail h c (by omega) (by omega) d.symm (by rw [Finset.union_comm,eq])

end Packing

section Join
variable {V I : Type*} [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]
  {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Leave at most one index unused to obtain an even number of indices. -/
lemma even_core (I : Type*) [Fintype I] [DecidableEq I] :
    ∃ A : Finset I, Even (Fintype.card A) ∧ (Aᶜ = ∅ ∨ ∃ i, Aᶜ = {i}) := by
  by_cases h : Even (Fintype.card I)
  · exact ⟨Finset.univ, by simpa using h, Or.inl (by simp)⟩
  · rw [Nat.even_iff] at h
    obtain ⟨i⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card I by omega)
    refine ⟨({i} : Finset I)ᶜ, ?_, Or.inr ⟨i, compl_compl _⟩⟩
    rw [Fintype.card_coe, Finset.card_compl, Finset.card_singleton, Nat.even_iff]
    omega

/-- Pair connected triples indexed by a partition of the vertices into adjacent
pairs. Each quotient cut lifts to an even cut and hence has at least four edges. -/
lemma join_triples (hr : G.IsRegularOfDegree 3) (hc : G.IsEdgeConnected 3)
    (P : I → Finset V) (T : I → Finset (Sym2 V))
    (pdis : ∀ i j x, x ∈ P i → x ∈ P j → i = j)
    (pall : ∀ x, ∃ i, x ∈ P i)
    (pc : ∀ i, (P i).card = 2)
    (pin : ∀ i, (ins G (P i)).Nonempty)
    (tsz : ∀ i, (T i).card = 3)
    (tco : ∀ i, Conn G (T i))
    (tdis : ∀ i j, i ≠ j → Disjoint (T i) (T j))
    (tall : Finset.univ.biUnion T = G.edgeFinset)
    (touch : ∀ i j, i ≠ j → ∀ x ∈ P i, ∀ y ∈ P j, G.Adj x y → Conn G (T i ∪ T j)) :
    HasSPartition G 6 := by
  obtain ⟨A, ev, left⟩ := even_core I
  let H : SimpleGraph A := {
    Adj := fun i j => i ≠ j ∧ Conn G (T i ∪ T j)
    symm := ⟨fun i j h => ⟨h.1.symm, by rw [Finset.union_comm]; exact h.2⟩⟩
    loopless := ⟨fun _ h => h.1 rfl⟩ }
  let Q := fun i : A => P i.val
  let L := Aᶜ.biUnion P
  have qdis : ∀ i j x, x ∈ Q i → x ∈ Q j → i = j := fun i j x a b =>
    Subtype.ext (pdis _ _ x a b)
  have cap : ∀ i, (bd G (P i)).card ≤ 4 := by
    intro i
    have h := handshake hr (P i)
    rw [pc] at h
    have := Finset.card_pos.mpr (pin i)
    omega
  have nonempty : ∀ i, (P i).Nonempty := fun i => Finset.card_pos.mp (by rw [pc]; decide)
  obtain ⟨μ, adj, inv⟩ : ∃ μ : A → A, (∀ x, H.Adj x (μ x)) ∧ ∀ x, μ (μ x) = x := by
    refine pair_blocks (G := G) H ev 4 (by decide) Q L qdis ?_ ?_ ?_ (fun j => cap j) ?_ ?_
    · intro i x hx h
      obtain ⟨j, hj, hjx⟩ := Finset.mem_biUnion.mp h
      exact Finset.mem_compl.mp hj (pdis i.val j x hx hjx ▸ i.property)
    · intro x
      obtain ⟨i, hi⟩ := pall x
      by_cases h : i ∈ A
      · exact .inr ⟨⟨i,h⟩,hi⟩
      · exact .inl (Finset.mem_biUnion.mpr ⟨i,Finset.mem_compl.mpr h,hi⟩)
    · intro i j ne x hx y hy a
      exact ⟨ne, touch i j (fun e => ne (Subtype.ext e)) x hx y hy a⟩
    · rcases left with e | ⟨i,e⟩
      · simp [L,e,bd_zero]
      · simpa [L,e] using cap i
    · intro S ho
      obtain ⟨⟨i, hi⟩, ⟨j, hj⟩⟩ := proper ev S ho
      obtain ⟨x, hx⟩ := nonempty i
      obtain ⟨y, hy⟩ := nonempty j
      have nx : (S.biUnion Q).Nonempty := ⟨x,Finset.mem_biUnion.mpr ⟨i,hi,hx⟩⟩
      have ny : (S.biUnion Q)ᶜ.Nonempty := by
        refine ⟨y, Finset.mem_compl.mpr ?_⟩
        intro h
        obtain ⟨k,hk,hky⟩ := Finset.mem_biUnion.mp h
        exact Finset.mem_compl.mp hj (qdis k j y hky hy ▸ hk)
      have c : (S.biUnion Q).card = S.card * 2 := by
        rw [Finset.card_biUnion]
        · simp [Q, pc]
        · intro k _ l _ ne
          exact Finset.disjoint_left.mpr fun z hz hz' => ne (qdis k l z hz hz')
      have h := handshake hr (S.biUnion Q)
      rw [c] at h
      have := three_le_bd hc nx ny
      omega
  have til : Tiled G 6 (A.biUnion T) := by
    have eq : A.biUnion T = Finset.univ.biUnion (fun i : A => T i) := by
      ext e
      simp
    rw [eq]
    exact pack _ (fun i => tsz i) (fun i j ne => tdis i j fun e => ne (Subtype.ext e)) μ
      inv (fun i => (adj i).1) (fun i => (adj i).2)
  have eq : A.biUnion T ∪ Aᶜ.biUnion T = G.edgeFinset := by
    rw [← tall]
    ext e
    simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_compl, Finset.mem_univ, true_and]
    grind
  rcases left with e | ⟨i,e⟩
  · exact finish_exact til (by simpa [e] using eq)
  · have hi : i ∉ A := Finset.mem_compl.mp (by simp [e])
    refine finish_tail til (tco i) (by rw [tsz]; decide) (by rw [tsz]; decide) ?_
      (by simpa [e] using eq)
    rw [Finset.disjoint_biUnion_left]
    exact fun j hj => tdis j i (by rintro rfl; exact hi hj)

end Join

section Cubic
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Every finite simple three-edge-connected cubic graph has a six-partition:
connected edge-disjoint subgraphs cover every edge, with six edges per part
except that the final part may be smaller. -/
theorem cubic_has_six_partition (G : SimpleGraph V) [DecidableRel G.Adj]
    (hr : G.IsRegularOfDegree 3) (hc : G.IsEdgeConnected 3) : HasSPartition G 6 := by
  classical
  obtain ⟨μ, hμ, inv⟩ := first_pairing hr hc
  let F := rest G μ inv
  have fa : ∀ x y, F.Adj x y ↔ G.Adj x y ∧ y ≠ μ x := fun _ _ => Iff.rfl
  have fr : F.IsRegularOfDegree 2 := by
    intro x
    have eq : F.neighborFinset x = (G.neighborFinset x).erase (μ x) := by
      ext y
      rw [SimpleGraph.mem_neighborFinset, fa, Finset.mem_erase, SimpleGraph.mem_neighborFinset]
      exact and_comm
    rw [← SimpleGraph.card_neighborFinset_eq_degree, eq,
      Finset.card_erase_of_mem (by simpa using hμ x), SimpleGraph.card_neighborFinset_eq_degree,
      hr x]
  obtain ⟨f, inj, inc, allF⟩ := assign fr
  have fe : ∀ x, f x ∈ F.edgeSet := by
    intro x
    rw [← SimpleGraph.mem_edgeFinset, ← allF]
    exact Finset.mem_image_of_mem f (Finset.mem_univ x)
  have fg : ∀ x, f x ∈ G.edgeSet := by
    intro x
    have sub : F ≤ G := fun a b h => ((fa a b).mp h).1
    exact SimpleGraph.edgeSet_mono sub (fe x)
  let M := Finset.univ.image fun x => s(x, μ x)
  let P := fun i : M => i.val.toFinset
  let T := fun i : M => insert i.val ((P i).image f)
  have rep : ∀ i : M, ∃ x, i.val = s(x, μ x) := by
    intro i
    obtain ⟨x, _, e⟩ := Finset.mem_image.mp i.property
    exact ⟨x,e.symm⟩
  have ie : ∀ i : M, i.val ∈ G.edgeSet := by
    intro i
    obtain ⟨x, e⟩ := rep i
    rw [e]; exact hμ x
  have nf : ∀ (i : M) x, f x ≠ i.val := by
    intro i x h
    obtain ⟨y, e⟩ := rep i
    have a := fe x
    rw [h, e, SimpleGraph.mem_edgeSet, fa] at a
    exact a.2 rfl
  have ip : ∀ (i : M) x, x ∈ P i → i.val = s(x, μ x) := by
    intro i x h
    obtain ⟨y, e⟩ := rep i
    rw [show P i = i.val.toFinset from rfl, Sym2.mem_toFinset, e, Sym2.mem_iff] at h
    rcases h with rfl | rfl
    · exact e
    · rw [e, inv, Sym2.eq_swap]
  have dis : ∀ i j x, x ∈ P i → x ∈ P j → i = j :=
    fun i j x a b => Subtype.ext ((ip i x a).trans (ip j x b).symm)
  have all : ∀ x, ∃ i, x ∈ P i := by
    intro x
    refine ⟨⟨s(x, μ x), Finset.mem_image.mpr ⟨x, Finset.mem_univ x,rfl⟩⟩, ?_⟩
    exact Sym2.mem_toFinset.mpr (Sym2.mem_mk_left _ _)
  have pc : ∀ i, (P i).card = 2 := by
    intro i
    obtain ⟨x,e⟩ := rep i
    simp only [P, e, Sym2.toFinset_mk_eq]
    exact Finset.card_pair (hμ x).ne
  have im : ∀ i, i.val ∈ T i := fun i => Finset.mem_insert_self _ _
  have fm : ∀ i x, x ∈ P i → f x ∈ T i := fun _ _ h =>
    Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ h)
  have tm : ∀ i e, e ∈ T i ↔ e = i.val ∨ ∃ x ∈ P i, f x = e := by
    simp [T]
  have tc : ∀ i, Conn G (T i) := by
    intro i
    obtain ⟨x, e⟩ := rep i
    have c : Conn G {i.val} := Conn.single (ie i)
    have a : Conn G ({i.val} ∪ {f x}) :=
      c.union (Conn.single (fg x)) (Finset.mem_singleton_self _)
        (by rw [e]; exact Sym2.mem_mk_left x (μ x)) (Finset.mem_singleton_self _) (inc x)
    have b : Conn G (({i.val} ∪ {f x}) ∪ {f (μ x)}) :=
      a.union (Conn.single (fg (μ x))) (Finset.mem_union_left _ (Finset.mem_singleton_self _))
        (by rw [e]; exact Sym2.mem_mk_right x (μ x)) (Finset.mem_singleton_self _) (inc (μ x))
    have eq : T i = ({i.val} ∪ {f x}) ∪ {f (μ x)} := by
      simp [T,P,e,Sym2.toFinset_mk_eq]
    rw [eq]
    exact b
  refine join_triples hr hc P T dis all pc ?_ ?_ tc ?_ ?_ ?_
  · intro i
    obtain ⟨x,e⟩ := rep i
    refine ⟨s(x, μ x), mem_ins.mpr ⟨hμ x, ?_, ?_⟩⟩ <;> simp [P,e]
  · intro i
    have h : i.val ∉ (P i).image f := by
      intro a
      obtain ⟨x,_,hx⟩ := Finset.mem_image.mp a
      exact nf i x hx
    unfold T
    rw [Finset.card_insert_of_notMem h, Finset.card_image_of_injective _ inj, pc]
  · intro i j ne
    rw [Finset.disjoint_left]
    intro e hi hj
    rcases (tm i e).mp hi with rfl | ⟨x,hx,rfl⟩
    · rcases (tm j _).mp hj with a | ⟨y,_,a⟩
      · exact ne (Subtype.ext a)
      · exact nf i y a
    · rcases (tm j _).mp hj with a | ⟨y,hy,a⟩
      · exact nf j x a
      · exact ne (dis i j x hx (inj a ▸ hy))
  · ext e
    rw [Finset.mem_biUnion, SimpleGraph.mem_edgeFinset]
    constructor
    · rintro ⟨i,_,hi⟩
      rcases (tm i _).mp hi with rfl | ⟨x,_,rfl⟩
      · exact ie i
      · exact fg x
    · induction e with
      | _ x y =>
        intro a
        by_cases h : y = μ x
        · obtain ⟨i, hi⟩ := all x
          exact ⟨i, Finset.mem_univ _, (tm _ _).mpr (.inl (by rw [h,ip i x hi]))⟩
        · have b : s(x,y) ∈ F.edgeFinset := SimpleGraph.mem_edgeFinset.mpr ((fa x y).mpr ⟨a,h⟩)
          rw [← allF, Finset.mem_image] at b
          obtain ⟨z,_,e⟩ := b
          obtain ⟨i,hi⟩ := all z
          exact ⟨i, Finset.mem_univ _, e ▸ fm i z hi⟩
  · intro i j ne x hx y hy a
    have ny : y ≠ μ x := by
      intro h
      apply ne
      apply Subtype.ext
      rw [ip i x hx, ip j y hy, h, inv, Sym2.eq_swap]
    have b : s(x,y) ∈ F.edgeFinset := SimpleGraph.mem_edgeFinset.mpr ((fa x y).mpr ⟨a,ny⟩)
    rw [← allF, Finset.mem_image] at b
    obtain ⟨z,_,e⟩ := b
    have hz := inc z
    rw [e, Sym2.mem_iff] at hz
    rcases hz with rfl | rfl
    · exact (tc i).union (tc j) (fm i _ hx) (by rw [e]; exact Sym2.mem_mk_right _ _)
        (im j) (Sym2.mem_toFinset.mp hy)
    · exact (tc i).union (tc j) (im i) (Sym2.mem_toFinset.mp hx)
        (fm j _ hy) (by rw [e]; exact Sym2.mem_mk_left _ _)

/-- When six divides the edge count, every part has exactly six edges. -/
theorem cubic_six_decomposition (G : SimpleGraph V) [DecidableRel G.Adj]
    (h3 : G.IsRegularOfDegree 3) (h : G.IsEdgeConnected 3)
    (hd : 6 ∣ G.edgeFinset.card) :
    ∃ (k : ℕ) (P : Fin k → G.Subgraph), (∀ i, (P i).Connected) ∧
      (∀ i j, i ≠ j → Disjoint (P i).edgeSet (P j).edgeSet) ∧
      (⋃ i, (P i).edgeSet) = G.edgeSet ∧ ∀ i, (P i).edgeSet.ncard = 6 := by
  classical
  obtain ⟨k, P, h1, h2, h4, h5, h6⟩ := cubic_has_six_partition G h3 h
  refine ⟨k, P, h1, h2, h4, fun i => ?_⟩
  by_cases hi : (i : ℕ) + 1 < k
  · exact h6 i hi
  have tot : G.edgeFinset.card = ∑ i, (P i).edgeSet.ncard := by
    have e1 : G.edgeFinset = Finset.univ.biUnion fun i => (P i).edgeSet.toFinset := by
      ext e
      rw [SimpleGraph.mem_edgeFinset, ← h4, Set.mem_iUnion]; simp
    rw [e1, Finset.card_biUnion]
    · exact Finset.sum_congr rfl fun i _ => (Set.ncard_eq_toFinset_card' _).symm
    · intro i _ j _ hij
      change Disjoint (P i).edgeSet.toFinset (P j).edgeSet.toFinset
      rw [Set.disjoint_toFinset]; exact h2 i j hij
  rw [tot, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at hd
  have h7 : 6 ∣ ∑ j ∈ Finset.univ.erase i, (P j).edgeSet.ncard :=
    Finset.dvd_sum fun j hj => by
      have : j ≠ i := Finset.ne_of_mem_erase hj
      rw [h6 j (by have h8 := j.2; have h9 : (j : ℕ) ≠ i := fun e => this (Fin.ext e); omega)]
  exact Nat.le_antisymm (h5 i).2 (Nat.le_of_dvd (h5 i).1 ((Nat.dvd_add_left h7).mp hd))

end Cubic

#print axioms cubic_has_six_partition
#print axioms cubic_six_decomposition

end D30J2
