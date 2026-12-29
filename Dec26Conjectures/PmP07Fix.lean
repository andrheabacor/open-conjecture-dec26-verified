import Mathlib.Combinatorics.SimpleGraph.Walk.Operations
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Set.Card
import Mathlib.Data.Set.Finite.Lemmas
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases

/-!
# Longest paths in graphs whose nontrivial blocks are Hamiltonian

Class of graphs: finite connected graphs in which every block with at least three vertices is
Hamiltonian. Main theorem (`more_than_two_thirds`): among any `k ≥ 1` longest paths of such a graph,
more than `2k/3` pass through one common vertex.

**Credit.** This is a short averaging extension of the argument of de Rezende, Fernandes, Martin and
Wakabayashi (*Intersecting longest paths*, Discrete Math. 313 (2013) 1401-1408), who proved the case
`k = 3` for this class (here `three_meet`). The following ingredients of their proof are not new here:
* the block lemma: longest paths without a common vertex all use one common block (`exists_block`).
  De Rezende's 2011 monograph states it in this form and attributes the proof to Klavžar and
  Petkovšek (Ars Combin. 29 (1990) 43-52);
* the longest tails and the two arcs of the Hamilton cycle (`Tail`, `arcs`, `join_tails`);
* the counting inequality for three paths, which `cycle_sum` and `counting` rework for `k` paths.
The step added here is only the averaging over `k` paths.

The case `k = 4` gives 3 of 4, which already follows from their theorem. Two classical graphs show
that "more than two thirds" cannot be replaced by "all" for every `k`: Schmitz's 17-vertex graph
(1975), with seven longest paths (`seven_fail_in_class`), and the Petersen graph with one vertex split
into three leaves (found by Walther and by Zamfirescu), with nine (`all_fails_in_class`). Nothing here
settles whether all of any four, five or six longest paths share a vertex.
-/

namespace PmP07Fix

open SimpleGraph Finset

variable {V : Type*} {G : SimpleGraph V}

/-- `p` is a longest path of `G`: it is a path, and no path of `G` has more edges. -/
def IsLongestPath {u v : V} (p : G.Walk u v) : Prop :=
  p.IsPath ∧ ∀ (a b : V) (q : G.Walk a b), q.IsPath → q.length ≤ p.length

/-- The subgraph induced on `S` is connected and has no cut vertex: it stays connected when
any one vertex is removed (a single vertex and a single edge count as having no cut vertex). -/
def NoCutVertex (G : SimpleGraph V) (S : Set V) : Prop :=
  (G.induce S).Connected ∧ ∀ v ∈ S, (G.induce (S \ {v})).Preconnected

/-- `S` is (the vertex set of) a block of `G`: a maximal set inducing a connected subgraph
without a cut vertex. -/
def IsBlock (G : SimpleGraph V) (S : Set V) : Prop := Maximal (NoCutVertex G) S

/-- Every nontrivial block (one with at least three vertices) is Hamiltonian: some cycle of `G`
visits exactly the vertices of the block. -/
def NontrivialBlocksHamiltonian (G : SimpleGraph V) : Prop :=
  ∀ S, IsBlock G S → 2 < S.ncard →
    ∃ (v : V) (c : G.Walk v v), c.IsCycle ∧ {x | x ∈ c.support} = S

/-! ### Walks inside a set -/

/-- There is a walk from `a` to `b` inside `S`. -/
def R (G : SimpleGraph V) (S : Set V) (a b : V) : Prop :=
  ∃ w : G.Walk a b, ∀ x ∈ w.support, x ∈ S

theorem R.symm {S : Set V} {a b : V} (h : R G S a b) : R G S b a := by
  obtain ⟨w, hw⟩ := h
  exact ⟨w.reverse, by simpa using hw⟩

theorem R.trans {S : Set V} {a b c : V} (h : R G S a b) (h' : R G S b c) : R G S a c := by
  obtain ⟨w, hw⟩ := h
  obtain ⟨w', hw'⟩ := h'
  refine ⟨w.append w', fun x hx => ?_⟩
  rcases (Walk.mem_support_append_iff _ _).1 hx with h | h
  · exact hw x h
  · exact hw' x h

theorem R.mono {S T : Set V} (h : S ⊆ T) {a b : V} (hr : R G S a b) : R G T a b := by
  obtain ⟨w, hw⟩ := hr
  exact ⟨w, fun x hx => h (hw x hx)⟩

theorem R.refl {S : Set V} {a : V} (h : a ∈ S) : R G S a a :=
  ⟨Walk.nil, by simpa using h⟩

theorem R.right {S : Set V} {a b : V} (h : R G S a b) : b ∈ S := by
  obtain ⟨w, hw⟩ := h
  exact hw b w.end_mem_support

theorem R.left {S : Set V} {a b : V} (h : R G S a b) : a ∈ S := h.symm.right

theorem R.adj {S : Set V} {a b : V} (ha : a ∈ S) (hb : b ∈ S) (h : G.Adj a b) : R G S a b :=
  ⟨Walk.cons h Walk.nil, by simp [ha, hb]⟩

theorem preconnected_iff_R (S : Set V) :
    (G.induce S).Preconnected ↔ ∀ a ∈ S, ∀ b ∈ S, R G S a b := by
  constructor
  · intro h a ha b hb
    obtain ⟨w⟩ := h ⟨a, ha⟩ ⟨b, hb⟩
    let f : G.induce S →g G := ⟨Subtype.val, fun h => h⟩
    refine ⟨w.map f, fun x hx => ?_⟩
    rw [Walk.support_map, List.mem_map] at hx
    obtain ⟨y, -, rfl⟩ := hx
    exact y.2
  · rintro h ⟨a, ha⟩ ⟨b, hb⟩
    obtain ⟨w, hw⟩ := h a ha b hb
    exact ⟨w.induce S hw⟩

theorem noCutVertex_iff (S : Set V) :
    NoCutVertex G S ↔ S.Nonempty ∧ (∀ a ∈ S, ∀ b ∈ S, R G S a b) ∧
      ∀ v ∈ S, ∀ a ∈ S \ {v}, ∀ b ∈ S \ {v}, R G (S \ {v}) a b := by
  unfold NoCutVertex
  rw [connected_iff, preconnected_iff_R, Set.nonempty_coe_sort]
  simp only [preconnected_iff_R]
  tauto

/-- Adding a path between two vertices of the set keeps a set free of cut vertices. -/
theorem noCut_union {S : Set V} (hS : NoCutVertex G S) {a b : V} (p : G.Walk a b) (hp : p.IsPath)
    (ha : a ∈ S) (hb : b ∈ S) : NoCutVertex G (S ∪ {x | x ∈ p.support}) := by
  classical
  rw [noCutVertex_iff] at hS ⊢
  obtain ⟨hne, h1, h2⟩ := hS
  refine ⟨hne.mono Set.subset_union_left, ?_, ?_⟩
  · have key : ∀ y ∈ S ∪ {x | x ∈ p.support}, R G (S ∪ {x | x ∈ p.support}) y a := by
      rintro y (hy | hy)
      · exact (h1 y hy a ha).mono Set.subset_union_left
      · exact R.symm ⟨p.takeUntil y hy, fun x hx =>
          Or.inr (p.support_takeUntil_subset_support hy hx)⟩
    exact fun x hx y hy => (key x hx).trans (key y hy).symm
  · intro v _ x hx y hy
    have key : ∀ y ∈ (S ∪ {x | x ∈ p.support}) \ {v}, ∃ z ∈ S \ {v},
        R G ((S ∪ {x | x ∈ p.support}) \ {v}) y z := by
      rintro y ⟨hy | hy, hv⟩
      · exact ⟨y, ⟨hy, hv⟩, R.refl ⟨Or.inl hy, hv⟩⟩
      · by_cases hvt : v ∈ (p.takeUntil y hy).support
        · have hvd : v ∉ (p.dropUntil y hy).support := by
            intro hvd
            have hq : ((p.takeUntil y hy).append (p.dropUntil y hy)).IsPath := by
              rw [Walk.take_spec]; exact hp
            exact hq.ne_of_mem_support_of_append (fun e => hv e.symm) hvt hvd rfl
          refine ⟨b, ⟨hb, fun e => hvd ?_⟩, ⟨p.dropUntil y hy, fun x hx => ⟨Or.inr
            (p.support_dropUntil_subset_support hy hx), fun e => hvd ?_⟩⟩⟩
          · rw [← Set.mem_singleton_iff.1 e]; exact Walk.end_mem_support _
          · rw [← Set.mem_singleton_iff.1 e]; exact hx
        · refine ⟨a, ⟨ha, fun e => hvt ?_⟩, R.symm ⟨p.takeUntil y hy, fun x hx => ⟨Or.inr
            (p.support_takeUntil_subset_support hy hx), fun e => hvt ?_⟩⟩⟩
          · rw [← Set.mem_singleton_iff.1 e]; exact Walk.start_mem_support _
          · rw [← Set.mem_singleton_iff.1 e]; exact hx
    have h2' : ∀ a ∈ S \ {v}, ∀ b ∈ S \ {v}, R G (S \ {v}) a b := by
      by_cases hvS : v ∈ S
      · exact h2 v hvS
      · rw [Set.sdiff_singleton_eq_self hvS]; exact h1
    obtain ⟨z, hz, hyz⟩ := key x hx
    obtain ⟨z', hz', hyz'⟩ := key y hy
    exact hyz.trans (((h2' z hz z' hz').mono
      (Set.sdiff_subset_sdiff_left Set.subset_union_left)).trans hyz'.symm)

/-- Blocks are closed under paths between two of their vertices. -/
theorem block_closed {S : Set V} (hS : IsBlock G S) {a b : V} (p : G.Walk a b) (hp : p.IsPath)
    (ha : a ∈ S) (hb : b ∈ S) : ∀ x ∈ p.support, x ∈ S := by
  intro x hx
  exact hS.2 (noCut_union hS.1 p hp ha hb) Set.subset_union_left (Or.inr hx)

/-- No walk outside a block joins neighbours of two different vertices of the block. -/
theorem block_no_ear {S : Set V} (hS : IsBlock G S) {u u' a b : V} (hu : u ∈ S) (hu' : u' ∈ S)
    (hne : u ≠ u') (ha : G.Adj u a) (hb : G.Adj b u') (hr : R G Sᶜ a b) : False := by
  classical
  obtain ⟨w, hw⟩ := hr
  have hq : ∀ x ∈ w.bypass.support, x ∉ S := fun x hx => hw x (w.support_bypass_subset_support hx)
  have hp : ((Walk.cons ha w.bypass).concat hb).IsPath := by
    refine Walk.IsPath.concat ?_ ?_ hb
    · rw [Walk.cons_isPath_iff]
      exact ⟨w.bypass_isPath, fun h => hq u h hu⟩
    · rw [Walk.support_cons, List.mem_cons]
      rintro (h | h)
      · exact hne h.symm
      · exact hq u' h hu'
  refine hq a (Walk.start_mem_support _) (block_closed hS _ hp hu hu' a ?_)
  rw [Walk.support_concat]
  simp

/-- The gate map of a block: every vertex is sent to the vertex of the block through which it is
attached; every edge is either inside the block or has both ends sent to the same vertex. -/
theorem exists_gate (hG : G.Connected) {S : Set V} (hS : IsBlock G S) :
    ∃ π : V → V, (∀ z, π z ∈ S) ∧ (∀ z ∈ S, π z = z) ∧
      ∀ x y, G.Adj x y → π x = π y ∨ (x ∈ S ∧ y ∈ S) := by
  classical
  have hne : S.Nonempty := ((noCutVertex_iff S).1 hS.1).1
  have hex : ∀ z, z ∉ S → ∃ u ∈ S, ∃ a, G.Adj u a ∧ R G Sᶜ a z := by
    intro z hz
    obtain ⟨s, hs⟩ := hne
    obtain ⟨w⟩ := hG.preconnected z s
    induction w with
    | nil => exact absurd hs hz
    | @cons x y t h w ih =>
      by_cases hy : y ∈ S
      · exact ⟨y, hy, x, h.symm, R.refl hz⟩
      · obtain ⟨u, hu, a, hua, hr⟩ := ih hy hs
        exact ⟨u, hu, a, hua, hr.trans (R.adj hy hz h.symm)⟩
  choose! f hf a ha hr using hex
  refine ⟨fun z => if z ∈ S then z else f z, ?_, ?_, ?_⟩
  · intro z
    by_cases hz : z ∈ S
    · simp [hz]
    · simpa [hz] using hf z hz
  · intro z hz
    simp [hz]
  · intro x y hxy
    by_cases hx : x ∈ S <;> by_cases hy : y ∈ S
    · exact Or.inr ⟨hx, hy⟩
    · left
      simp only [hx, hy, ite_true, ite_false]
      by_contra hne
      exact block_no_ear hS (hf y hy) hx (Ne.symm hne) (ha y hy) hxy.symm (hr y hy)
    · left
      simp only [hx, hy, ite_true, ite_false]
      by_contra hne
      exact block_no_ear hS (hf x hx) hy hne (ha x hx) hxy (hr x hx)
    · left
      simp only [hx, hy, ite_false]
      by_contra hne
      exact block_no_ear hS (hf x hx) (hf y hy) hne (ha x hx) (ha y hy).symm
        (((hr x hx).trans (R.adj hx hy hxy)).trans (hr y hy).symm)

/-! ### All paths of a pairwise meeting family use a common block -/

theorem gate_const {S : Set V} {π : V → V} (h1 : ∀ z ∈ S, π z = z)
    (h2 : ∀ x y, G.Adj x y → π x = π y ∨ (x ∈ S ∧ y ∈ S)) {u x y : V} (hr : R G {u}ᶜ x y)
    (hx : π x = u) : π y = u := by
  obtain ⟨w, hw⟩ := hr
  induction w with
  | nil => exact hx
  | @cons x z y h w ih =>
    refine ih ?_ (fun t ht => hw t (by simp [ht]))
    rcases h2 x z h with h | ⟨h, -⟩
    · rw [← h, hx]
    · exact absurd ((h1 x h).symm.trans hx) (hw x (by simp))

theorem noCut_pair {v w : V} (h : G.Adj v w) : NoCutVertex G {v, w} := by
  rw [noCutVertex_iff]
  refine ⟨⟨v, by simp⟩, ?_, ?_⟩
  · have hv : v ∈ ({v, w} : Set V) := by simp
    have hw : w ∈ ({v, w} : Set V) := by simp
    rintro a (rfl | rfl) b (rfl | rfl)
    · exact R.refl hv
    · exact R.adj hv hw h
    · exact R.adj hw hv h.symm
    · exact R.refl hw
  · rintro x (rfl | rfl) a ⟨rfl | rfl, ha⟩ b ⟨rfl | rfl, hb⟩
    all_goals first
      | exact absurd rfl ha
      | exact absurd rfl hb
      | exact R.refl ⟨by simp, ha⟩

theorem exists_last_step {v z : V} (w : G.Walk z v) (hz : z ≠ v) :
    ∃ y, G.Adj y v ∧ R G {v}ᶜ z y := by
  induction w with
  | nil => exact absurd rfl hz
  | @cons x y v h w ih =>
    by_cases hy : y = v
    · subst hy
      exact ⟨x, h, R.refl hz⟩
    · obtain ⟨t, ht, hr⟩ := ih hy
      exact ⟨t, ht, (R.adj hz hy h).trans hr⟩

/-- If the paths of a family meet pairwise but have no common vertex, then some block contains at
least two vertices of every path. For longest paths this is the known block lemma used by
de Rezende, Fernandes, Martin and Wakabayashi and attributed to Klavžar and Petkovšek. -/
theorem exists_block [Finite V] (hG : G.Connected) {ι : Type*} {a b : ι → V}
    (p : ∀ i, G.Walk (a i) (b i))
    (hmeet : ∀ i j, ∃ z, z ∈ (p i).support ∧ z ∈ (p j).support)
    (hno : ∀ v, ∃ i, v ∉ (p i).support) :
    ∃ S, IsBlock G S ∧ ∀ i, ∃ x ∈ S, ∃ y ∈ S, x ≠ y ∧ x ∈ (p i).support ∧ y ∈ (p i).support := by
  classical
  have := hG.nonempty
  let D : V → Set V := fun v => {y | ∃ i, v ∉ (p i).support ∧ ∃ z ∈ (p i).support, R G {v}ᶜ z y}
  obtain ⟨v, -, hv⟩ := Set.exists_min_image Set.univ (fun v => (D v).ncard) (Set.toFinite _)
    Set.univ_nonempty
  have hin : ∀ (i : ι) (u : V), u ∉ (p i).support → ∀ x ∈ (p i).support, ∀ y ∈ (p i).support,
      R G {u}ᶜ x y := by
    intro i u hu x hx y hy
    have key : ∀ x ∈ (p i).support, R G {u}ᶜ (a i) x := fun x hx =>
      ⟨(p i).takeUntil x hx, fun t ht e => hu
        (Set.mem_singleton_iff.1 e ▸ (p i).support_takeUntil_subset_support hx ht)⟩
    exact (key x hx).symm.trans (key y hy)
  obtain ⟨i₀, hi₀⟩ := hno v
  obtain ⟨w₀⟩ := hG.preconnected (a i₀) v
  obtain ⟨w, hwv, hrw⟩ := exists_last_step w₀
    (fun e => hi₀ (e ▸ Walk.start_mem_support _))
  have hwD : w ∈ D v := ⟨i₀, hi₀, a i₀, Walk.start_mem_support _, hrw⟩
  obtain ⟨S, hvS, hS⟩ := Finite.exists_le_maximal (noCut_pair hwv.symm)
  have hvS' : v ∈ S := hvS (by simp)
  have hwS : w ∈ S := hvS (by simp)
  refine ⟨S, hS, ?_⟩
  obtain ⟨π, h0, h1, h2⟩ := exists_gate hG hS
  by_contra hcon
  push Not at hcon
  obtain ⟨i, hi⟩ := hcon
  -- the path `p i` is attached to the block at a single vertex
  have hconst : ∀ {x y : V} (q : G.Walk x y), (∀ t ∈ q.support, t ∈ (p i).support) →
      ∀ t ∈ q.support, π t = π x := by
    intro x y q
    induction q with
    | nil => simp
    | @cons x z y h q ih =>
      intro hq t ht
      rw [Walk.support_cons, List.mem_cons] at ht
      rcases ht with rfl | ht
      · rfl
      · have e : π x = π z := by
          rcases h2 x z h with e | ⟨hx, hz⟩
          · exact e
          · exact absurd (hq z (by simp)) (hi x hx z hz h.ne (hq x (by simp)))
        rw [e]
        exact ih (fun t ht => hq t (by simp [ht])) t ht
  have hc : ∀ t ∈ (p i).support, π t = π (a i) := hconst (p i) (fun t ht => ht)
  generalize π (a i) = u at hc
  obtain ⟨j₀, hj₀⟩ := hno u
  have huS : u ∈ S := by rw [← hc _ (Walk.start_mem_support _)]; exact h0 _
  -- everything in `D u` hangs at `u`
  have hD : ∀ y ∈ D u, π y = u := by
    rintro y ⟨j, hj, z, hz, hr⟩
    obtain ⟨t, hti, htj⟩ := hmeet i j
    exact gate_const h1 h2 ((hin j u hj t htj z hz).trans hr) (hc t hti)
  by_cases huv : u = v
  · subst huv
    have := hD w hwD
    rw [h1 w hwS] at this
    exact hwv.ne this
  · have hsub : D u ⊂ D v := by
      refine ⟨?_, fun h => ?_⟩
      · rintro y ⟨j, hj, z, hz, ⟨q, hq⟩⟩
        have hav : ∀ t, R G {u}ᶜ z t → t ≠ v := by
          rintro t ht rfl
          have := hD t ⟨j, hj, z, hz, ht⟩
          rw [h1 t hvS'] at this
          exact huv this.symm
        refine ⟨j, fun h => hav v (hin j u hj z hz v h) rfl, z, hz, q, fun t ht => ?_⟩
        exact hav t ⟨q.takeUntil t ht, fun s hs =>
          hq s (q.support_takeUntil_subset_support ht hs)⟩
      · have h3 := h hwD
        have h4 := hD w h3
        rw [h1 w hwS] at h4
        subst h4
        obtain ⟨_, _, _, _, hr⟩ := h3
        exact hr.right rfl
    exact absurd (hv u (Set.mem_univ u)) (not_le.2 (Set.ncard_lt_ncard hsub (Set.toFinite _)))

/-! ### Tails, and how a longest path runs through a block

The tails and the two arcs of the Hamilton cycle are the construction of de Rezende, Fernandes, Martin
and Wakabayashi. -/

/-- `Tail G π u n`: some path with `n` edges starts at `u` and only visits vertices attached to
the block at `u`. -/
def Tail (G : SimpleGraph V) (π : V → V) (u : V) (n : ℕ) : Prop :=
  ∃ (b : V) (q : G.Walk u b), q.IsPath ∧ (∀ x ∈ q.support, π x = u) ∧ q.length = n

theorem exists_max_tail [Finite V] {π : V → V} {u : V} (hu : π u = u) :
    ∃ n, Tail G π u n ∧ ∀ m, Tail G π u m → m ≤ n := by
  classical
  have := Fintype.ofFinite V
  have hb : ∀ m, Tail G π u m → m ≤ Fintype.card V := by
    rintro m ⟨b, q, hq, -, rfl⟩
    exact hq.length_lt.le
  have h0 : Tail G π u 0 := ⟨u, Walk.nil, by simp, by simpa using hu, rfl⟩
  exact ⟨Nat.findGreatest (Tail G π u) (Fintype.card V),
    Nat.findGreatest_spec (Nat.zero_le _) h0, fun m hm => Nat.le_findGreatest (hb m hm) hm⟩

/-- Two paths that only share the junction vertex concatenate to a path. -/
theorem isPath_append_of {u v w : V} {p : G.Walk u v} {q : G.Walk v w} (hp : p.IsPath)
    (hq : q.IsPath) (h : ∀ x ∈ p.support, x ∈ q.support → x = v) : (p.append q).IsPath := by
  rw [Walk.isPath_def, Walk.support_append]
  have hq' := hq.support_nodup
  rw [← Walk.cons_tail_support] at hq'
  refine List.Nodup.append hp.support_nodup (List.nodup_cons.1 hq').2 fun x hx hx' => ?_
  have := h x hx (List.mem_of_mem_tail hx')
  subst this
  exact (List.nodup_cons.1 hq').1 hx'

/-- Joining two tails at different vertices of the block by a path inside the block. -/
theorem join_tails {S : Set V} {π : V → V} (h1 : ∀ z ∈ S, π z = z) {u v : V} (huv : u ≠ v)
    {n n' L : ℕ} (hn : Tail G π u n) (hn' : Tail G π v n') (q : G.Walk u v) (hq : q.IsPath)
    (hqS : ∀ x ∈ q.support, x ∈ S)
    (hL : ∀ (a b : V) (q : G.Walk a b), q.IsPath → q.length ≤ L) : n + n' + q.length ≤ L := by
  obtain ⟨b, t, ht, htu, rfl⟩ := hn
  obtain ⟨b', t', ht', htv, rfl⟩ := hn'
  have hp1 : (q.append t').IsPath := by
    refine isPath_append_of hq ht' fun x hx hx' => ?_
    rw [← h1 x (hqS x hx), htv x hx']
  have hp2 : (t.reverse.append (q.append t')).IsPath := by
    refine isPath_append_of ht.reverse hp1 fun x hx hx' => ?_
    have hxu : π x = u := htu x (by simpa using hx)
    rcases (Walk.mem_support_append_iff _ _).1 hx' with h | h
    · rw [← h1 x (hqS x h), hxu]
    · exact absurd (hxu.symm.trans (htv x h)) huv
  have := hL _ _ _ hp2
  rw [Walk.length_append, Walk.length_append, Walk.length_reverse] at this
  omega

/-- Cut a walk at its first vertex in the block. -/
theorem split_first {S : Set V} {π : V → V} (h1 : ∀ z ∈ S, π z = z)
    (h2 : ∀ x y, G.Adj x y → π x = π y ∨ (x ∈ S ∧ y ∈ S)) {a b : V} (p : G.Walk a b)
    (h : ∃ x ∈ p.support, x ∈ S) :
    ∃ s ∈ S, ∃ (p1 : G.Walk a s) (p2 : G.Walk s b), p = p1.append p2 ∧
      ∀ x ∈ p1.support, π x = s := by
  induction p with
  | @nil a =>
    obtain ⟨x, hx, hxS⟩ := h
    have hxa : x = a := by simpa using hx
    subst hxa
    exact ⟨x, hxS, Walk.nil, Walk.nil, rfl, by simpa using h1 x hxS⟩
  | @cons a y b e p ih =>
    by_cases ha : a ∈ S
    · exact ⟨a, ha, Walk.nil, Walk.cons e p, rfl, by simpa using h1 a ha⟩
    · obtain ⟨x, hx, hxS⟩ := h
      rw [Walk.support_cons, List.mem_cons] at hx
      have hx' : x ∈ p.support := hx.resolve_left (fun e => ha (e ▸ hxS))
      obtain ⟨s, hs, p1, p2, rfl, hp1⟩ := ih ⟨x, hx', hxS⟩
      refine ⟨s, hs, Walk.cons e p1, p2, rfl, fun t ht => ?_⟩
      rw [Walk.support_cons, List.mem_cons] at ht
      rcases ht with rfl | ht
      · rcases h2 t y e with h | h
        · rw [h, hp1 y (Walk.start_mem_support _)]
        · exact absurd h.1 ha
      · exact hp1 t ht

/-- A path with two vertices in the block consists of a tail, a segment inside the block and
another tail. -/
theorem through_block {S : Set V} (hS : IsBlock G S) {π : V → V} (h1 : ∀ z ∈ S, π z = z)
    (h2 : ∀ x y, G.Adj x y → π x = π y ∨ (x ∈ S ∧ y ∈ S)) {a b : V} (p : G.Walk a b)
    (hp : p.IsPath) (h : ∃ x ∈ S, ∃ y ∈ S, x ≠ y ∧ x ∈ p.support ∧ y ∈ p.support) :
    ∃ s ∈ S, ∃ t ∈ S, s ≠ t ∧ s ∈ p.support ∧ t ∈ p.support ∧ ∃ n n' : ℕ, Tail G π s n ∧
      Tail G π t n' ∧ ∃ q : G.Walk s t, q.IsPath ∧ p.length = n + n' + q.length ∧
        (∀ x ∈ q.support, x ∈ S) ∧ ∀ x ∈ q.support, x ∈ p.support := by
  obtain ⟨x, hx, y, hy, hxy, hxp, hyp⟩ := h
  obtain ⟨s, hs, p1, p2, rfl, hp1⟩ := split_first h1 h2 p ⟨x, hxp, hx⟩
  have hP1 := hp.of_append_left
  have hP2 := hp.of_append_right
  obtain ⟨t, ht, q1, q2, hq, hq1⟩ := split_first h1 h2 p2.reverse
    ⟨s, by simp, hs⟩
  have hp2 : p2 = q2.reverse.append q1.reverse := by
    rw [← Walk.reverse_append, ← hq, Walk.reverse_reverse]
  subst hp2
  have hQ1 : q1.IsPath := by simpa using hP2.of_append_right
  have hQ2 : q2.reverse.IsPath := hP2.of_append_left
  have hst : s ≠ t := by
    rintro rfl
    have hnil : q2.reverse = Walk.nil := Walk.eq_nil_iff_nil.2 (Walk.isPath_iff_nil.1 hQ2)
    have key : ∀ z ∈ S, z ∈ (p1.append (q2.reverse.append q1.reverse)).support → z = s := by
      intro z hz hzp
      rw [hnil, Walk.nil_append, Walk.mem_support_append_iff] at hzp
      rw [← h1 z hz]
      rcases hzp with h | h
      · exact hp1 z h
      · exact hq1 z (by simpa using h)
    exact hxy ((key x hx hxp).trans (key y hy hyp).symm)
  refine ⟨s, hs, t, ht, hst, by simp, by simp, p1.length, q1.length,
    ⟨a, p1.reverse, hP1.reverse, by simpa using hp1, by simp⟩, ⟨b, q1.reverse, hQ1.reverse, by simpa using hq1, by simp⟩,
    q2.reverse, hQ2, ?_, block_closed hS _ hQ2 hs ht, ?_⟩
  · simp only [Walk.length_append, Walk.length_reverse]
    omega
  · intro z hz
    rw [Walk.mem_support_append_iff, Walk.mem_support_append_iff]
    exact Or.inr (Or.inl hz)

/-- The two arcs of a Hamiltonian cycle, given as a path `q` whose ends are adjacent. -/
theorem arcs {x y : V} (q : G.Walk x y) (hq : q.IsPath) (e : G.Adj y x) {i j : ℕ} (hij : i < j)
    (hj : j ≤ q.length) :
    (∃ w : G.Walk (q.getVert i) (q.getVert j), w.IsPath ∧ w.length = j - i ∧
      ∀ z ∈ w.support, z ∈ q.support) ∧
    ∃ w : G.Walk (q.getVert j) (q.getVert i), w.IsPath ∧ w.length = q.length + 1 - (j - i) ∧
      ∀ z ∈ w.support, z ∈ q.support := by
  have ht : ∀ n, ∀ z ∈ (q.take n).support, ∃ l ≤ q.length, l ≤ n ∧ q.getVert l = z := by
    intro n z hz
    obtain ⟨l, hl, hle⟩ := Walk.mem_support_iff_exists_getVert.1 hz
    rw [Walk.take_getVert] at hl
    rw [Walk.take_length] at hle
    exact ⟨n ⊓ l, by omega, by omega, hl⟩
  have hd : ∀ n ≤ q.length, ∀ z ∈ (q.drop n).support, ∃ l ≤ q.length, n ≤ l ∧ q.getVert l = z := by
    intro n hn z hz
    obtain ⟨l, hl, hle⟩ := Walk.mem_support_iff_exists_getVert.1 hz
    rw [Walk.drop_getVert] at hl
    rw [Walk.drop_length] at hle
    exact ⟨n + l, by omega, by omega, hl⟩
  constructor
  · have e' : (q.take j).getVert i = q.getVert i := by
      rw [Walk.take_getVert, min_eq_right hij.le]
    refine ⟨((q.take j).drop i).copy e' rfl, ?_, ?_, ?_⟩
    · rw [Walk.isPath_copy]
      exact (hq.take j).drop i
    · rw [Walk.length_copy, Walk.drop_length, Walk.take_length]
      omega
    · intro z hz
      rw [Walk.support_copy] at hz
      obtain ⟨l, hl, -⟩ := Walk.mem_support_iff_exists_getVert.1 hz
      rw [Walk.drop_getVert, Walk.take_getVert] at hl
      rw [← hl]
      exact Walk.getVert_mem_support _ _
  · have hc : (Walk.cons e (q.take i)).IsPath := by
      rw [Walk.cons_isPath_iff]
      refine ⟨hq.take i, fun h => ?_⟩
      obtain ⟨l, hl, hli, hlz⟩ := ht i _ h
      have := hq.getVert_injOn (Set.mem_Iic.2 hl) (Set.mem_Iic.2 le_rfl)
        (hlz.trans q.getVert_length.symm)
      omega
    refine ⟨(q.drop j).append (Walk.cons e (q.take i)), ?_, ?_, ?_⟩
    · refine isPath_append_of (hq.drop j) hc fun z hz hz' => ?_
      rw [Walk.support_cons, List.mem_cons] at hz'
      rcases hz' with h | h
      · exact h
      · obtain ⟨l, hl, hlj, hlz⟩ := hd j hj z hz
        obtain ⟨l', hl', hli, hlz'⟩ := ht i z h
        have := hq.getVert_injOn (Set.mem_Iic.2 hl) (Set.mem_Iic.2 hl') (hlz.trans hlz'.symm)
        omega
    · rw [Walk.length_append, Walk.length_cons, Walk.drop_length, Walk.take_length]
      omega
    · intro z hz
      rw [Walk.mem_support_append_iff, Walk.support_cons, List.mem_cons] at hz
      rcases hz with h | rfl | h
      · obtain ⟨l, -, -, rfl⟩ := hd j hj z h
        exact Walk.getVert_mem_support _ _
      · exact Walk.end_mem_support _
      · obtain ⟨l, -, -, rfl⟩ := ht i z h
        exact Walk.getVert_mem_support _ _

/-! ### The counting argument on a cycle of positions `0, …, m - 1`

For three paths this kind of count is due to de Rezende, Fernandes, Martin and Wakabayashi; the version
below averages over `k` paths. -/

theorem line_sum (F : ℕ → ℤ) (T : Finset ℕ)
    (h1 : ∀ p ∈ T, ∀ q ∈ T, p < q → F p + F q ≤ 2 * ((q : ℤ) - p) - 2) (hT : T.Nonempty) :
    ∃ x ∈ T, ∃ y ∈ T, x ≤ y ∧ (T.card = 1 ∨ x < y) ∧
      2 * ∑ n ∈ T, F n ≤ F x + F y + 2 * ((y : ℤ) - x) - 2 * ((T.card : ℤ) - 1) := by
  induction T using Finset.induction_on_max with
  | empty => exact absurd hT (by simp)
  | insert z T hz ih =>
    have hzT : z ∉ T := fun h => lt_irrefl _ (hz z h)
    rcases T.eq_empty_or_nonempty with rfl | hne
    · refine ⟨z, by simp, z, by simp, le_rfl, Or.inl (by simp), ?_⟩
      simp
      linarith
    · obtain ⟨x, hx, y, hy, hxy, -, hs⟩ := ih (fun p hp q hq => h1 p (by simp [hp]) q (by simp [hq]))
        hne
      have := h1 y (by simp [hy]) z (by simp) (hz y hy)
      refine ⟨x, by simp [hx], z, by simp, hxy.trans (hz y hy).le,
        Or.inr (lt_of_le_of_lt hxy (hz y hy)), ?_⟩
      rw [Finset.sum_insert hzT, Finset.card_insert_of_notMem hzT]
      push_cast
      linarith

theorem cycle_sum (F : ℕ → ℤ) (m : ℕ) (T : Finset ℕ)
    (h1 : ∀ p ∈ T, ∀ q ∈ T, p < q → F p + F q ≤ 2 * ((q : ℤ) - p) - 2)
    (h2 : ∀ p ∈ T, ∀ q ∈ T, p < q → F p + F q ≤ 2 * ((m : ℤ) - (q - p)) - 2)
    (hT : 2 ≤ T.card) : ∑ n ∈ T, F n ≤ (m : ℤ) - T.card := by
  obtain ⟨x, hx, y, hy, -, h | h, hs⟩ := line_sum F T h1 (Finset.card_pos.1 (by omega))
  · omega
  · have := h2 x hx y hy h
    linarith

/-- The counting step. `X i` is the set of positions of the block visited by path `i`, which
enters and leaves the block at the positions `σ i ≠ τ i`; `h n` is the length of a longest tail
hanging at position `n`. -/
theorem counting {m k L : ℕ} (hk : 0 < k) (h : ℕ → ℕ) (σ τ : Fin k → ℕ) (X : Fin k → Finset ℕ)
    (hX : ∀ i, X i ⊆ range m) (hσ : ∀ i, σ i ∈ X i) (hτ : ∀ i, τ i ∈ X i)
    (hστ : ∀ i, σ i ≠ τ i) (hL : ∀ i, L + 1 ≤ h (σ i) + h (τ i) + (X i).card)
    (h1 : ∀ p q, p < q → q < m → h p + h q + (q - p) ≤ L)
    (h2 : ∀ p q, p < q → q < m → h p + h q + (m - (q - p)) ≤ L) :
    ∃ n < m, 2 * k < 3 * (univ.filter (fun i => n ∈ X i)).card := by
  classical
  by_contra hcon
  push Not at hcon
  set d : ℕ → ℕ := fun n => (univ.filter (fun i => n ∈ X i)).card with hd
  set F : ℕ → ℤ := fun n => 2 * (h n : ℤ) - ((L : ℤ) + 1 - m) with hF
  set T : Finset ℕ := (range m).filter (fun n => 0 ≤ F n) with hT
  have hFL : ∀ i, 2 * ((m : ℤ) - (X i).card) ≤ F (σ i) + F (τ i) := by
    intro i
    have := hL i
    simp only [hF]
    push_cast [← Int.ofNat_le] at this
    linarith
  have hXm : ∀ i, ((X i).card : ℤ) ≤ m := by
    intro i
    have := Finset.card_le_card (hX i)
    rw [card_range] at this
    exact_mod_cast this
  have hor : ∀ i, σ i ∈ T ∨ τ i ∈ T := by
    intro i
    have a1 := hFL i
    have a2 := hXm i
    by_cases h0 : 0 ≤ F (σ i)
    · exact Or.inl (mem_filter.2 ⟨hX i (hσ i), h0⟩)
    · exact Or.inr (mem_filter.2 ⟨hX i (hτ i), by omega⟩)
  -- at least two positions carry a nonnegative weight
  have hT2 : 2 ≤ T.card := by
    by_contra hlt
    have hle : T.card ≤ 1 := by omega
    rw [Finset.card_le_one] at hle
    obtain ⟨v, hvT, hv⟩ : ∃ v ∈ T, ∀ i, v ∈ X i := by
      have pick : ∀ i, ∃ v ∈ T, v ∈ X i := fun i => (hor i).elim
        (fun h => ⟨_, h, hσ i⟩) (fun h => ⟨_, h, hτ i⟩)
      obtain ⟨v, hvT, -⟩ := pick ⟨0, hk⟩
      refine ⟨v, hvT, fun i => ?_⟩
      obtain ⟨w, hwT, hw⟩ := pick i
      rwa [hle v hvT w hwT]
    have := hcon v (mem_range.1 (mem_filter.1 hvT).1)
    rw [Finset.filter_true_of_mem (fun i _ => hv i), card_univ, Fintype.card_fin] at this
    omega
  have hsum : ∑ n ∈ T, F n ≤ (m : ℤ) - T.card := by
    refine cycle_sum F m T ?_ ?_ hT2
    · intro p _ q hq hpq
      have hqm := mem_range.1 (mem_filter.1 hq).1
      have := h2 p q hpq hqm
      simp only [hF]
      zify [hpq.le, (show q - p ≤ m by omega)] at this
      linarith
    · intro p _ q hq hpq
      have hqm := mem_range.1 (mem_filter.1 hq).1
      have := h1 p q hpq hqm
      simp only [hF]
      zify [hpq.le] at this
      linarith
  -- each path sees its two entries
  have hpath : ∀ i, F (σ i) + F (τ i) ≤ ∑ n ∈ T, if n ∈ X i then F n else 0 := by
    intro i
    have hnn : ∀ n ∈ T, 0 ≤ (if n ∈ X i then F n else 0) := by
      intro n hn
      split_ifs
      · exact (mem_filter.1 hn).2
      · exact le_rfl
    by_cases a1 : 0 ≤ F (σ i) <;> by_cases a2 : 0 ≤ F (τ i)
    · have hs : ({σ i, τ i} : Finset ℕ) ⊆ T := by
        intro n hn
        rcases Finset.mem_insert.1 hn with rfl | hn
        · exact mem_filter.2 ⟨hX i (hσ i), a1⟩
        · rw [Finset.mem_singleton.1 hn]
          exact mem_filter.2 ⟨hX i (hτ i), a2⟩
      have := Finset.sum_le_sum_of_subset_of_nonneg hs (fun n hn _ => hnn n hn)
      rw [Finset.sum_pair (hστ i), ite_eq_left (hσ i), ite_eq_left (hτ i)] at this
      exact this
    · have := Finset.single_le_sum hnn (mem_filter.2 ⟨hX i (hσ i), a1⟩)
      rw [ite_eq_left (hσ i)] at this
      linarith
    · have := Finset.single_le_sum hnn (mem_filter.2 ⟨hX i (hτ i), a2⟩)
      rw [ite_eq_left (hτ i)] at this
      linarith
    · have := Finset.sum_nonneg hnn
      linarith
  have hswap : ∑ i, ∑ n ∈ T, (if n ∈ X i then F n else 0) = ∑ n ∈ T, (d n : ℤ) * F n := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have hbound : 3 * ∑ n ∈ T, (d n : ℤ) * F n ≤ 2 * k * ∑ n ∈ T, F n := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun n hn => ?_
    have a1 : (3 * d n : ℤ) ≤ 2 * k := by
      exact_mod_cast hcon n (mem_range.1 (mem_filter.1 hn).1)
    have a2 := (mem_filter.1 hn).2
    nlinarith
  have hcard : ∑ i, ((X i).card : ℤ) = ∑ n ∈ range m, (d n : ℤ) := by
    have : ∀ i, ((X i).card : ℤ) = ∑ n ∈ range m, if n ∈ X i then 1 else 0 := by
      intro i
      rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.2 (hX i)]
      simp
    simp_rw [this]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun n _ => ?_
    simp [hd]
  have hdm : 3 * ∑ n ∈ range m, (d n : ℤ) ≤ 2 * k * m := by
    rw [Finset.mul_sum]
    calc ∑ n ∈ range m, 3 * (d n : ℤ) ≤ ∑ _n ∈ range m, (2 * k : ℤ) :=
          Finset.sum_le_sum fun n hn => by exact_mod_cast hcon n (mem_range.1 hn)
      _ = 2 * k * m := by simp; ring
  have hleft : 2 * ((k : ℤ) * m - ∑ i, ((X i).card : ℤ)) ≤ ∑ n ∈ T, (d n : ℤ) * F n := by
    rw [← hswap]
    calc 2 * ((k : ℤ) * m - ∑ i, ((X i).card : ℤ)) = ∑ i, 2 * ((m : ℤ) - (X i).card) := by
          rw [← Finset.mul_sum, Finset.sum_sub_distrib]; simp
      _ ≤ _ := Finset.sum_le_sum fun i _ => (hFL i).trans (hpath i)
  have hk' : (0 : ℤ) < k := by exact_mod_cast hk
  have hT2' : (2 : ℤ) ≤ T.card := by exact_mod_cast hT2
  rw [hcard] at hleft
  nlinarith

/-! ### Two longest paths meet -/

/-- From a vertex `x` of a path one can walk along the path at least half of its length. -/
theorem half_path {a b x : V} (p : G.Walk a b) (hp : p.IsPath) (hx : x ∈ p.support) :
    ∃ (c : V) (r : G.Walk c x), r.IsPath ∧ (∀ z ∈ r.support, z ∈ p.support) ∧
      p.length ≤ 2 * r.length := by
  classical
  have h := congrArg Walk.length (p.take_spec hx)
  rw [Walk.length_append] at h
  by_cases hc : (p.dropUntil x hx).length ≤ (p.takeUntil x hx).length
  · exact ⟨a, p.takeUntil x hx, hp.takeUntil hx,
      fun z hz => p.support_takeUntil_subset_support hx hz, by omega⟩
  · refine ⟨b, (p.dropUntil x hx).reverse, (hp.dropUntil hx).reverse, fun z hz => ?_, ?_⟩
    · exact p.support_dropUntil_subset_support hx (by simpa using hz)
    · rw [Walk.length_reverse]
      omega

/-- The classical fact that two longest paths of a connected graph share a vertex. -/
theorem two_meet (hG : G.Connected) {a b c d : V} (p : G.Walk a b) (q : G.Walk c d)
    (hp : IsLongestPath p) (hq : IsLongestPath q) : ∃ z, z ∈ p.support ∧ z ∈ q.support := by
  classical
  by_contra hcon
  push Not at hcon
  have hex : ∃ n, ∃ x ∈ p.support, ∃ y ∈ q.support, ∃ w : G.Walk x y, w.IsPath ∧ w.length = n := by
    obtain ⟨w⟩ := hG.preconnected a c
    exact ⟨_, a, by simp, c, by simp, w.bypass, w.bypass_isPath, rfl⟩
  obtain ⟨x, hx, y, hy, w, hw, hwn⟩ := Nat.find_spec hex
  have hmin : ∀ x' ∈ p.support, ∀ y' ∈ q.support, ∀ w' : G.Walk x' y', w'.IsPath →
      w.length ≤ w'.length := fun x' hx' y' hy' w' hw' => by
    rw [hwn]; exact Nat.find_min' hex ⟨x', hx', y', hy', w', hw', rfl⟩
  have hA : ∀ z ∈ w.support, z ∈ p.support → z = x := by
    intro z hz hzp
    have h1 := congrArg Walk.length (w.take_spec hz)
    rw [Walk.length_append] at h1
    have h2 := hmin z hzp y hy _ (hw.dropUntil hz)
    exact (Walk.eq_of_length_eq_zero (p := w.takeUntil z hz) (by omega)).symm
  have hB : ∀ z ∈ w.support, z ∈ q.support → z = y := by
    intro z hz hzq
    have h1 := congrArg Walk.length (w.take_spec hz)
    rw [Walk.length_append] at h1
    have h2 := hmin x hx z hzq _ (hw.takeUntil hz)
    exact Walk.eq_of_length_eq_zero (p := w.dropUntil z hz) (by omega)
  have hw0 : 0 < w.length := by
    rcases Nat.eq_zero_or_pos w.length with h | h
    · exact absurd (Walk.eq_of_length_eq_zero h ▸ hy) (hcon x hx)
    · exact h
  obtain ⟨e, r, hr, hrp, hrl⟩ := half_path p hp.1 hx
  obtain ⟨f, t, ht, htq, htl⟩ := half_path q hq.1 hy
  have h1 : (w.append t.reverse).IsPath := isPath_append_of hw ht.reverse
    fun z hz hz' => hB z hz (htq z (by simpa using hz'))
  have h2 : (r.append (w.append t.reverse)).IsPath := by
    refine isPath_append_of hr h1 fun z hz hz' => ?_
    rcases (Walk.mem_support_append_iff _ _).1 hz' with h | h
    · exact hA z h (hrp z hz)
    · exact absurd (htq z (by simpa using h)) (hcon z (hrp z hz))
  have h3 := hp.2 _ _ _ h2
  have h4 := hq.2 _ _ p hp.1
  rw [Walk.length_append, Walk.length_append, Walk.length_reverse] at h3
  omega

/-! ### The main theorem -/

/-- **Main theorem** (averaged form of the argument of de Rezende, Fernandes, Martin and Wakabayashi,
whose theorem is the case `k = 3`). Let `G` be a finite connected graph all of whose nontrivial blocks are
Hamiltonian. Then among any `k ≥ 1` longest paths of `G`, more than `2k/3` pass through one common
vertex. -/
theorem more_than_two_thirds [Finite V] (hG : G.Connected) (hB : NontrivialBlocksHamiltonian G)
    {k : ℕ} (hk : 0 < k) {a b : Fin k → V} (p : ∀ i, G.Walk (a i) (b i))
    (hp : ∀ i, IsLongestPath (p i)) :
    ∃ v, 2 * k < 3 * {i | v ∈ (p i).support}.ncard := by
  classical
  by_cases hno : ∀ v, ∃ i, v ∉ (p i).support
  swap
  · push Not at hno
    obtain ⟨v, hv⟩ := hno
    refine ⟨v, ?_⟩
    have : {i | v ∈ (p i).support} = Set.univ := Set.eq_univ_of_forall hv
    rw [this, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]
    omega
  obtain ⟨S, hS, hpS⟩ := exists_block hG p (fun i j => two_meet hG _ _ (hp i) (hp j)) hno
  have hS2 : 2 < S.ncard := by
    by_contra hlt
    obtain ⟨x, hx, y, hy, hxy, -, -⟩ := hpS ⟨0, hk⟩
    have hsub : ({x, y} : Set V) ⊆ S := by
      rintro z (rfl | rfl)
      · exact hx
      · exact hy
    have hSe : ({x, y} : Set V) = S := Set.eq_of_subset_of_ncard_le hsub
      (by rw [Set.ncard_pair hxy]; omega) (Set.toFinite _)
    obtain ⟨i, hi⟩ := hno x
    obtain ⟨x', hx', y', hy', hne, hxi, hyi⟩ := hpS i
    rw [← hSe] at hx' hy'
    rcases hx' with rfl | hx'
    · exact hi hxi
    · rcases hy' with rfl | hy'
      · exact hi hyi
      · exact hne (hx'.trans hy'.symm)
  obtain ⟨v, c, hc, hcS⟩ := hB S hS hS2
  obtain ⟨π, -, h1, h2⟩ := exists_gate hG hS
  -- the cycle as a path `q` through the block with adjacent ends
  obtain ⟨x, q, he, hq, hqS⟩ : ∃ (x : V) (q : G.Walk x v), G.Adj v x ∧ q.IsPath ∧
      ∀ z, z ∈ q.support ↔ z ∈ S := by
    have hcn : ¬ c.Nil := hc.not_nil
    refine ⟨c.snd, c.tail, c.adj_snd hcn, hc.isPath_tail, fun z => ?_⟩
    rw [← hcS, Set.mem_ofPred_eq, Walk.mem_support_iff (p := c), Walk.support_tail_of_not_nil c hcn]
    refine ⟨Or.inr, fun h => h.elim (fun h => ?_) id⟩
    rw [h, ← Walk.support_tail_of_not_nil c hcn]
    exact Walk.end_mem_support _
  have hπ : ∀ u, π u = u → ∃ n, Tail G π u n ∧ ∀ m, Tail G π u m → m ≤ n :=
    fun u hu => exists_max_tail hu
  choose! H hH hHm using hπ
  set L := (p ⟨0, hk⟩).length with hLdef
  have hLi : ∀ i, (p i).length = L := fun i =>
    le_antisymm ((hp ⟨0, hk⟩).2 _ _ _ (hp i).1) ((hp i).2 _ _ _ (hp ⟨0, hk⟩).1)
  have hLm : ∀ (a b : V) (r : G.Walk a b), r.IsPath → r.length ≤ L := (hp ⟨0, hk⟩).2
  have hgS : ∀ n, q.getVert n ∈ S := fun n => (hqS _).1 (Walk.getVert_mem_support _ _)
  have hinj : ∀ i j, i < j → j ≤ q.length → q.getVert i ≠ q.getVert j := by
    intro i j hij hj e
    have := hq.getVert_injOn (Set.mem_Iic.2 (hij.le.trans hj)) (Set.mem_Iic.2 hj) e
    omega
  let X : Fin k → Finset ℕ := fun i => (range (q.length + 1)).filter
    (fun n => q.getVert n ∈ (p i).support)
  have hseg : ∀ i, ∃ σ ∈ X i, ∃ τ ∈ X i, σ ≠ τ ∧
      L + 1 ≤ H (q.getVert σ) + H (q.getVert τ) + (X i).card := by
    intro i
    obtain ⟨s, hs, t, ht, hst, hsp, htp, n, n', hn, hn', r, hr, hl, hrS, hrp⟩ :=
      through_block hS h1 h2 (p i) (hp i).1 (hpS i)
    obtain ⟨σ, rfl, hσ⟩ := Walk.mem_support_iff_exists_getVert.1 ((hqS s).2 hs)
    obtain ⟨τ, rfl, hτ⟩ := Walk.mem_support_iff_exists_getVert.1 ((hqS t).2 ht)
    refine ⟨σ, mem_filter.2 ⟨mem_range.2 (by omega), hsp⟩, τ,
      mem_filter.2 ⟨mem_range.2 (by omega), htp⟩, fun e => hst (by rw [e]), ?_⟩
    have a1 := hHm _ (h1 _ hs) _ hn
    have a2 := hHm _ (h1 _ ht) _ hn'
    have a3 : r.length + 1 ≤ (X i).card := by
      rw [← Walk.length_support, ← List.toFinset_card_of_nodup hr.support_nodup]
      refine (Finset.card_le_card (t := (X i).image q.getVert) fun z hz => ?_).trans
        Finset.card_image_le
      rw [List.mem_toFinset] at hz
      obtain ⟨l, rfl, hl⟩ := Walk.mem_support_iff_exists_getVert.1 ((hqS z).2 (hrS z hz))
      exact mem_image_of_mem _ (mem_filter.2 ⟨mem_range.2 (by omega), hrp _ hz⟩)
    rw [← hLi i, hl]
    omega
  choose σ hσ τ hτ hστ hL using hseg
  obtain ⟨n, -, hn⟩ := counting (m := q.length + 1) (L := L) hk (fun n => H (q.getVert n)) σ τ X
    (fun i => filter_subset _ _) hσ hτ hστ hL
    (by
      intro i j hij hj
      obtain ⟨⟨w, hw, hwl, hwq⟩, -⟩ := arcs q hq he hij (by omega)
      rw [← hwl]
      exact join_tails h1 (hinj i j hij (by omega)) (hH _ (h1 _ (hgS i))) (hH _ (h1 _ (hgS j))) w hw
        (fun z hz => (hqS z).1 (hwq z hz)) hLm)
    (by
      intro i j hij hj
      obtain ⟨-, w, hw, hwl, hwq⟩ := arcs q hq he hij (by omega)
      have := join_tails h1 (hinj i j hij (by omega)).symm (hH _ (h1 _ (hgS j)))
        (hH _ (h1 _ (hgS i))) w hw (fun z hz => (hqS z).1 (hwq z hz)) hLm
      omega)
  refine ⟨q.getVert n, lt_of_lt_of_le hn (Nat.mul_le_mul_left 3 ?_)⟩
  rw [← Set.ncard_coe_finset]
  refine Set.ncard_le_ncard (fun i hi => ?_) (Set.toFinite _)
  have hi' : i ∈ univ.filter (fun i => n ∈ X i) := hi
  exact (mem_filter.1 (mem_filter.1 hi').2).2

/-- Among any five longest paths, some four share a vertex. -/
theorem four_of_five [Finite V] (hG : G.Connected) (hB : NontrivialBlocksHamiltonian G)
    {a b : Fin 5 → V} (p : ∀ i, G.Walk (a i) (b i)) (hp : ∀ i, IsLongestPath (p i)) :
    ∃ v, 4 ≤ {i | v ∈ (p i).support}.ncard := by
  obtain ⟨v, hv⟩ := more_than_two_thirds hG hB (by omega) p hp
  exact ⟨v, by omega⟩

/-- Among any six longest paths, some five share a vertex. -/
theorem five_of_six [Finite V] (hG : G.Connected) (hB : NontrivialBlocksHamiltonian G)
    {a b : Fin 6 → V} (p : ∀ i, G.Walk (a i) (b i)) (hp : ∀ i, IsLongestPath (p i)) :
    ∃ v, 5 ≤ {i | v ∈ (p i).support}.ncard := by
  obtain ⟨v, hv⟩ := more_than_two_thirds hG hB (by omega) p hp
  exact ⟨v, by omega⟩

/-- The case `k = 3`, which is the known theorem of de Rezende, Fernandes, Martin and Wakabayashi:
any three longest paths share a vertex. -/
theorem three_meet [Finite V] (hG : G.Connected) (hB : NontrivialBlocksHamiltonian G)
    {a b : Fin 3 → V} (p : ∀ i, G.Walk (a i) (b i)) (hp : ∀ i, IsLongestPath (p i)) :
    ∃ v, ∀ i, v ∈ (p i).support := by
  obtain ⟨v, hv⟩ := more_than_two_thirds hG hB (by omega) p hp
  refine ⟨v, fun i => ?_⟩
  have h : {i | v ∈ (p i).support} = Set.univ := by
    refine Set.eq_of_subset_of_ncard_le (Set.subset_univ _) ?_ (Set.toFinite _)
    rw [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]
    omega
  exact Set.eq_univ_iff_forall.1 h i

/-! ### "All" is not possible in this class: the Petersen graph with one vertex split -/

/-- The vertices of a cycle span a connected graph without a cut vertex. -/
theorem cycle_noCut {v : V} (c : G.Walk v v) (hc : c.IsCycle) :
    NoCutVertex G {x | x ∈ c.support} := by
  have hcn : ¬ c.Nil := hc.not_nil
  have h := noCut_union (noCut_pair (c.adj_snd hcn)) c.tail hc.isPath_tail (by simp) (by simp)
  convert h using 1
  ext x
  rw [Set.mem_ofPred_eq, Set.mem_union, Set.mem_ofPred_eq, Walk.mem_support_iff (p := c),
    Walk.support_tail_of_not_nil c hcn]
  have h2 : c.snd ∈ c.support.tail := by
    rw [← Walk.support_tail_of_not_nil c hcn]; exact Walk.start_mem_support _
  constructor
  · rintro (rfl | h)
    · exact Or.inl (by simp)
    · exact Or.inr h
  · rintro ((rfl | rfl) | h)
    · exact Or.inl rfl
    · exact Or.inr h2
    · exact Or.inr h

/-- The edges: the 9-cycle `0, …, 8`, three chords, and leaves `9, 10, 11` at `0, 3, 6`. -/
def wEdges : List (Fin 12 × Fin 12) :=
  [(0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (5, 6), (6, 7), (7, 8), (8, 0),
   (1, 5), (2, 7), (4, 8), (0, 9), (3, 10), (6, 11)]

/-- Adjacency test. -/
def wAdj (x y : Fin 12) : Bool := wEdges.contains (x, y) || wEdges.contains (y, x)

/-- The Petersen graph with one vertex replaced by three leaves (12 vertices, 15 edges). -/
def W : SimpleGraph (Fin 12) where
  Adj x y := wAdj x y = true
  symm := ⟨by decide +kernel⟩
  loopless := ⟨by decide +kernel⟩

instance : DecidableRel W.Adj := fun x y => inferInstanceAs (Decidable (wAdj x y = true))

/-- `stuck n vis v`: no path with `n` edges starts at `v` and otherwise avoids `vis`. -/
def stuck : ℕ → List (Fin 12) → Fin 12 → Bool
  | 0, _, _ => false
  | n + 1, vis, v => (List.finRange 12).all fun u =>
      !(wAdj v u) || (vis.contains u || stuck n (u :: vis) u)

theorem stuck_sound {v w : Fin 12} (q : W.Walk v w) : ∀ (n : ℕ) (vis : List (Fin 12)),
    q.IsPath → (∀ x ∈ q.support.tail, x ∉ vis) → stuck n vis v = true → q.length < n := by
  induction q with
  | nil =>
    intro n vis _ _ h
    cases n with
    | zero => simp [stuck] at h
    | succ n => simp
  | @cons v u w e q ih =>
    intro n vis hq hv h
    cases n with
    | zero => simp [stuck] at h
    | succ n =>
      rw [stuck, List.all_eq_true] at h
      have h' := h u (List.mem_finRange u)
      have he : wAdj v u = true := e
      have hu : u ∉ vis := hv u (by simp)
      rw [he] at h'
      simp only [Bool.not_true, Bool.false_or, Bool.or_eq_true, List.contains_iff_mem, hu,
        false_or] at h'
      have hq' := (Walk.cons_isPath_iff _ _).1 hq
      have := ih n (u :: vis) hq'.1 (fun x hx => ?_) h'
      · rw [Walk.length_cons]; omega
      · rw [List.mem_cons, not_or]
        have hn := hq'.1.support_nodup
        rw [← Walk.cons_tail_support] at hn
        refine ⟨fun e => (List.nodup_cons.1 hn).1 (e ▸ hx), hv x ?_⟩
        simpa using List.mem_of_mem_tail hx

theorem W_bound {v w : Fin 12} (q : W.Walk v w) (hq : q.IsPath) : q.length ≤ 9 := by
  have h : ∀ v, stuck 10 [v] v = true := by decide +kernel
  have := stuck_sound q 10 [v] hq (fun x hx => ?_) (h v)
  · omega
  · have hn := hq.support_nodup
    rw [← Walk.cons_tail_support] at hn
    rw [List.mem_singleton]
    rintro rfl
    exact (List.nodup_cons.1 hn).1 hx

/-- Nine longest paths; the `i`-th one misses the vertex `i` of the 9-cycle. -/
def wPath : Fin 9 → List (Fin 12) := ![
  [10, 3, 2, 1, 5, 4, 8, 7, 6, 11],
  [9, 0, 8, 4, 5, 6, 7, 2, 3, 10],
  [9, 0, 1, 5, 6, 7, 8, 4, 3, 10],
  [9, 0, 8, 4, 5, 1, 2, 7, 6, 11],
  [9, 0, 8, 7, 6, 5, 1, 2, 3, 10],
  [9, 0, 1, 2, 3, 4, 8, 7, 6, 11],
  [9, 0, 8, 7, 2, 1, 5, 4, 3, 10],
  [9, 0, 8, 4, 3, 2, 1, 5, 6, 11],
  [9, 0, 1, 2, 7, 6, 5, 4, 3, 10]]

theorem W_connected : W.Connected := by
  refine ⟨?_⟩
  have h : ∀ y : Fin 12, W.Reachable 0 y := by
    have step : ∀ x y : Fin 12, W.Adj x y → W.Reachable x y := fun x y h => h.reachable
    have e1 : W.Reachable 0 1 := step _ _ (by decide)
    have e2 := e1.trans (step 1 2 (by decide))
    have e3 := e2.trans (step 2 3 (by decide))
    have e4 := e3.trans (step 3 4 (by decide))
    have e5 := e4.trans (step 4 5 (by decide))
    have e6 := e5.trans (step 5 6 (by decide))
    have e7 := e6.trans (step 6 7 (by decide))
    have e8 := e7.trans (step 7 8 (by decide))
    have e9 := step 0 9 (by decide)
    have e10 := e3.trans (step 3 10 (by decide))
    have e11 := e6.trans (step 6 11 (by decide))
    intro y
    fin_cases y <;> first | exact Reachable.refl _ | assumption
  exact fun x y => (h x).symm.trans (h y)

/-- The Hamiltonian cycle of the only nontrivial block. -/
def wCycle : W.Walk 0 0 := Walk.ofSupport [0, 1, 2, 3, 4, 5, 6, 7, 8, 0] (by simp) (by decide)

theorem wCycle_support : wCycle.support = [0, 1, 2, 3, 4, 5, 6, 7, 8, 0] :=
  Walk.support_ofSupport _ _

theorem wCycle_isCycle : wCycle.IsCycle := by
  rw [Walk.isCycle_iff_isPath_tail_and_le_length]
  have hl := wCycle.length_support
  rw [wCycle_support] at hl
  have hl' : wCycle.length = 9 := by simpa using hl.symm
  refine ⟨?_, by omega⟩
  have hn : ¬ wCycle.Nil := by
    intro h
    have := Walk.length_eq_zero_iff.2 h
    omega
  rw [Walk.isPath_def, Walk.support_tail_of_not_nil _ hn, wCycle_support]
  decide

/-- A leaf is not in a nontrivial block. -/
theorem leaf_notMem {S : Set (Fin 12)} (hS : IsBlock W S) (h2 : 2 < S.ncard) {l n : Fin 12}
    (hl : ∀ y, W.Adj l y → y = n) : l ∉ S := by
  intro hlS
  obtain ⟨z, hz, hzn⟩ := Set.exists_mem_notMem_of_ncard_lt_ncard
    (s := ({l, n} : Set (Fin 12))) (t := S) (by
      have := Set.ncard_insert_le l ({n} : Set (Fin 12))
      rw [Set.ncard_singleton] at this
      omega)
  rw [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hzn
  obtain ⟨-, h1, h3⟩ := (noCutVertex_iff S).1 hS.1
  have hr : R W (S \ {n}) l z := by
    by_cases hn : n ∈ S
    · by_cases hln : l = n
      · subst hln
        obtain ⟨w, -⟩ := h1 l hlS z hz
        cases w with
        | nil => exact absurd rfl hzn.1
        | cons e _ => exact absurd (hl _ e) e.ne'
      · exact h3 n hn l ⟨hlS, hln⟩ z ⟨hz, hzn.2⟩
    · rw [Set.sdiff_singleton_eq_self hn]
      exact h1 l hlS z hz
  obtain ⟨w, hw⟩ := hr
  cases w with
  | nil => exact hzn.1 rfl
  | @cons _ y _ e t => exact (hw y (by simp)).2 (hl y e)

theorem W_blocks : NontrivialBlocksHamiltonian W := by
  intro S hS h2
  refine ⟨0, wCycle, wCycle_isCycle, ?_⟩
  have hsub : S ⊆ {x | x ∈ wCycle.support} := by
    intro x hx
    rw [Set.mem_ofPred_eq, wCycle_support]
    have a1 : (9 : Fin 12) ∉ S := leaf_notMem hS h2 (n := 0) (by decide)
    have a2 : (10 : Fin 12) ∉ S := leaf_notMem hS h2 (n := 3) (by decide)
    have a3 : (11 : Fin 12) ∉ S := leaf_notMem hS h2 (n := 6) (by decide)
    have key : ∀ x : Fin 12, x = 9 ∨ x = 10 ∨ x = 11 ∨ x ∈ ([0, 1, 2, 3, 4, 5, 6, 7, 8, 0] :
        List (Fin 12)) := by decide
    rcases key x with rfl | rfl | rfl | h
    · exact absurd hx a1
    · exact absurd hx a2
    · exact absurd hx a3
    · exact h
  exact Set.Subset.antisymm (hS.2 (cycle_noCut _ wCycle_isCycle) hsub) hsub

/-- In this class the longest paths need not all share a vertex: here nine longest paths have no
common vertex. So "more than two thirds" cannot be replaced by "all" for every `k`. -/
theorem all_fails_in_class : ∃ G : SimpleGraph (Fin 12), G.Connected ∧
    NontrivialBlocksHamiltonian G ∧ ∃ (a b : Fin 9 → Fin 12) (p : ∀ i, G.Walk (a i) (b i)),
      (∀ i, IsLongestPath (p i)) ∧ ∀ v, ∃ i, v ∉ (p i).support := by
  have hne : ∀ i, wPath i ≠ [] := by decide
  have hch : ∀ i, (wPath i).IsChain W.Adj := by decide
  refine ⟨W, W_connected, W_blocks, _, _, fun i => Walk.ofSupport (wPath i) (hne i) (hch i), ?_, ?_⟩
  · intro i
    have hl := (Walk.ofSupport (wPath i) (hne i) (hch i)).length_support
    rw [Walk.support_ofSupport] at hl
    have h10 : ∀ i, (wPath i).length = 10 := by decide
    rw [h10] at hl
    refine ⟨?_, fun a b q hq => (W_bound q hq).trans ?_⟩
    · rw [Walk.isPath_def, Walk.support_ofSupport]
      exact (by decide : ∀ i, (wPath i).Nodup) i
    · change 9 ≤ (Walk.ofSupport (wPath i) (hne i) (hch i)).length
      omega
  · intro v
    simp only [Walk.support_ofSupport]
    exact (by decide : ∀ v, ∃ i, v ∉ wPath i) v

/-! ### Schmitz's 17-vertex graph (1975): already seven longest paths can fail

The definitions below follow the same pattern as for the 12-vertex graph. -/

namespace Schmitz

/-- The edges: a 10-cycle `0, …, 9`, two chords, and pendant paths at `0`, `3`, `6`. -/
def wEdges : List (Fin 17 × Fin 17) :=
  [(11, 10), (10, 0), (0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (5, 6), (6, 7), (7, 8),
   (8, 9), (9, 0), (2, 7), (4, 9), (6, 15), (15, 16), (3, 12), (12, 13), (13, 14)]

/-- Adjacency test. -/
def wAdj (x y : Fin 17) : Bool := wEdges.contains (x, y) || wEdges.contains (y, x)

/-- Schmitz's graph (17 vertices, 19 edges). -/
def W : SimpleGraph (Fin 17) where
  Adj x y := wAdj x y = true
  symm := ⟨by decide +kernel⟩
  loopless := ⟨by decide +kernel⟩

instance : DecidableRel W.Adj := fun x y => inferInstanceAs (Decidable (wAdj x y = true))

/-- `stuck n vis v`: no path with `n` edges starts at `v` and otherwise avoids `vis`. -/
def stuck : ℕ → List (Fin 17) → Fin 17 → Bool
  | 0, _, _ => false
  | n + 1, vis, v => (List.finRange 17).all fun u =>
      !(wAdj v u) || (vis.contains u || stuck n (u :: vis) u)

theorem stuck_sound {v w : Fin 17} (q : W.Walk v w) : ∀ (n : ℕ) (vis : List (Fin 17)),
    q.IsPath → (∀ x ∈ q.support.tail, x ∉ vis) → stuck n vis v = true → q.length < n := by
  induction q with
  | nil =>
    intro n vis _ _ h
    cases n with
    | zero => simp [stuck] at h
    | succ n => simp
  | @cons v u w e q ih =>
    intro n vis hq hv h
    cases n with
    | zero => simp [stuck] at h
    | succ n =>
      rw [stuck, List.all_eq_true] at h
      have h' := h u (List.mem_finRange u)
      have he : wAdj v u = true := e
      have hu : u ∉ vis := hv u (by simp)
      rw [he] at h'
      simp only [Bool.not_true, Bool.false_or, Bool.or_eq_true, List.contains_iff_mem, hu,
        false_or] at h'
      have hq' := (Walk.cons_isPath_iff _ _).1 hq
      have := ih n (u :: vis) hq'.1 (fun x hx => ?_) h'
      · rw [Walk.length_cons]; omega
      · rw [List.mem_cons, not_or]
        have hn := hq'.1.support_nodup
        rw [← Walk.cons_tail_support] at hn
        refine ⟨fun e => (List.nodup_cons.1 hn).1 (e ▸ hx), hv x ?_⟩
        simpa using List.mem_of_mem_tail hx

theorem W_bound {v w : Fin 17} (q : W.Walk v w) (hq : q.IsPath) : q.length ≤ 12 := by
  have h : ∀ v, stuck 13 [v] v = true := by decide +kernel
  have := stuck_sound q 13 [v] hq (fun x hx => ?_) (h v)
  · omega
  · have hn := hq.support_nodup
    rw [← Walk.cons_tail_support] at hn
    rw [List.mem_singleton]
    rintro rfl
    exact (List.nodup_cons.1 hn).1 hx

/-- Seven longest paths with no common vertex (Schmitz). -/
def wPath : Fin 7 → List (Fin 17) := ![
  [11, 10, 0, 1, 2, 7, 8, 9, 4, 5, 6, 15, 16],
  [11, 10, 0, 1, 2, 7, 8, 9, 4, 3, 12, 13, 14],
  [16, 15, 6, 7, 8, 9, 0, 1, 2, 3, 12, 13, 14],
  [16, 15, 6, 5, 4, 9, 0, 1, 2, 3, 12, 13, 14],
  [16, 15, 6, 5, 4, 9, 8, 7, 2, 3, 12, 13, 14],
  [11, 10, 0, 9, 8, 7, 6, 5, 4, 3, 12, 13, 14],
  [11, 10, 0, 1, 2, 7, 6, 5, 4, 3, 12, 13, 14]]

theorem W_connected : W.Connected := by
  refine ⟨?_⟩
  have step : ∀ x y : Fin 17, W.Adj x y → W.Reachable x y := fun x y h => h.reachable
  have h : ∀ y : Fin 17, W.Reachable 0 y := by
    have e1 : W.Reachable 0 1 := step _ _ (by decide)
    have e2 := e1.trans (step 1 2 (by decide))
    have e3 := e2.trans (step 2 3 (by decide))
    have e4 := e3.trans (step 3 4 (by decide))
    have e5 := e4.trans (step 4 5 (by decide))
    have e6 := e5.trans (step 5 6 (by decide))
    have e7 := e6.trans (step 6 7 (by decide))
    have e8 := e7.trans (step 7 8 (by decide))
    have e9 := e8.trans (step 8 9 (by decide))
    have e10 := step 0 10 (by decide)
    have e11 := e10.trans (step 10 11 (by decide))
    have e12 := e3.trans (step 3 12 (by decide))
    have e13 := e12.trans (step 12 13 (by decide))
    have e14 := e13.trans (step 13 14 (by decide))
    have e15 := e6.trans (step 6 15 (by decide))
    have e16 := e15.trans (step 15 16 (by decide))
    intro y
    fin_cases y <;> first | exact Reachable.refl _ | assumption
  exact fun x y => (h x).symm.trans (h y)

/-- The Hamiltonian cycle of the only nontrivial block. -/
def wCycle : W.Walk 0 0 := Walk.ofSupport [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 0] (by simp) (by decide)

theorem wCycle_support : wCycle.support = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 0] :=
  Walk.support_ofSupport _ _

theorem wCycle_isCycle : wCycle.IsCycle := by
  rw [Walk.isCycle_iff_isPath_tail_and_le_length]
  have hl := wCycle.length_support
  rw [wCycle_support] at hl
  have hl' : wCycle.length = 10 := by simpa using hl.symm
  refine ⟨?_, by omega⟩
  have hn : ¬ wCycle.Nil := by
    intro h
    have := Walk.length_eq_zero_iff.2 h
    omega
  rw [Walk.isPath_def, Walk.support_tail_of_not_nil _ hn, wCycle_support]
  decide

/-- A leaf is not in a nontrivial block. -/
theorem leaf_notMem {S : Set (Fin 17)} (hS : IsBlock W S) (h2 : 2 < S.ncard) {l n : Fin 17}
    (hl : ∀ y ∈ S, W.Adj l y → y = n) : l ∉ S := by
  intro hlS
  obtain ⟨z, hz, hzn⟩ := Set.exists_mem_notMem_of_ncard_lt_ncard
    (s := ({l, n} : Set (Fin 17))) (t := S) (by
      have := Set.ncard_insert_le l ({n} : Set (Fin 17))
      rw [Set.ncard_singleton] at this
      omega)
  rw [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hzn
  obtain ⟨-, h1, h3⟩ := (noCutVertex_iff S).1 hS.1
  have hr : R W (S \ {n}) l z := by
    by_cases hn : n ∈ S
    · by_cases hln : l = n
      · subst hln
        obtain ⟨w, hw⟩ := h1 l hlS z hz
        cases w with
        | nil => exact absurd rfl hzn.1
        | @cons _ y _ e t => exact absurd (hl _ (hw y (by simp)) e) e.ne'
      · exact h3 n hn l ⟨hlS, hln⟩ z ⟨hz, hzn.2⟩
    · rw [Set.sdiff_singleton_eq_self hn]
      exact h1 l hlS z hz
  obtain ⟨w, hw⟩ := hr
  cases w with
  | nil => exact hzn.1 rfl
  | @cons _ y _ e t => exact (hw y (by simp)).2 (hl y (hw y (by simp)).1 e)

theorem W_blocks : NontrivialBlocksHamiltonian W := by
  intro S hS h2
  refine ⟨0, wCycle, wCycle_isCycle, ?_⟩
  have hsub : S ⊆ {x | x ∈ wCycle.support} := by
    intro x hx
    rw [Set.mem_ofPred_eq, wCycle_support]
    have a11 : (11 : Fin 17) ∉ S := leaf_notMem hS h2 (n := 10) fun y hy e => by
      have := (by decide : ∀ y : Fin 17, W.Adj 11 y → y = 10) y e
      exact this
    have a10 : (10 : Fin 17) ∉ S := leaf_notMem hS h2 (n := 0) fun y hy e => by
      have := (by decide : ∀ y : Fin 17, W.Adj 10 y → y = 0 ∨ y = 11) y e
      exact this.resolve_right (fun e => a11 (e ▸ hy))
    have a14 : (14 : Fin 17) ∉ S := leaf_notMem hS h2 (n := 13) fun y hy e => by
      have := (by decide : ∀ y : Fin 17, W.Adj 14 y → y = 13) y e
      exact this
    have a13 : (13 : Fin 17) ∉ S := leaf_notMem hS h2 (n := 12) fun y hy e => by
      have := (by decide : ∀ y : Fin 17, W.Adj 13 y → y = 12 ∨ y = 14) y e
      exact this.resolve_right (fun e => a14 (e ▸ hy))
    have a12 : (12 : Fin 17) ∉ S := leaf_notMem hS h2 (n := 3) fun y hy e => by
      have := (by decide : ∀ y : Fin 17, W.Adj 12 y → y = 3 ∨ y = 13) y e
      exact this.resolve_right (fun e => a13 (e ▸ hy))
    have a16 : (16 : Fin 17) ∉ S := leaf_notMem hS h2 (n := 15) fun y hy e => by
      have := (by decide : ∀ y : Fin 17, W.Adj 16 y → y = 15) y e
      exact this
    have a15 : (15 : Fin 17) ∉ S := leaf_notMem hS h2 (n := 6) fun y hy e => by
      have := (by decide : ∀ y : Fin 17, W.Adj 15 y → y = 6 ∨ y = 16) y e
      exact this.resolve_right (fun e => a16 (e ▸ hy))
    have key : ∀ x : Fin 17, x = 10 ∨ x = 11 ∨ x = 12 ∨ x = 13 ∨ x = 14 ∨ x = 15 ∨ x = 16 ∨
        x ∈ ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 0] : List (Fin 17)) := by decide
    rcases key x with rfl | rfl | rfl | rfl | rfl | rfl | rfl | h
    · exact absurd hx a10
    · exact absurd hx a11
    · exact absurd hx a12
    · exact absurd hx a13
    · exact absurd hx a14
    · exact absurd hx a15
    · exact absurd hx a16
    · exact h
  exact Set.Subset.antisymm (hS.2 (cycle_noCut _ wCycle_isCycle) hsub) hsub

/-- Schmitz's graph is in the class and has seven longest paths with no common vertex. -/
theorem seven_fail : ∃ G : SimpleGraph (Fin 17), G.Connected ∧
    NontrivialBlocksHamiltonian G ∧ ∃ (a b : Fin 7 → Fin 17) (p : ∀ i, G.Walk (a i) (b i)),
      (∀ i, IsLongestPath (p i)) ∧ ∀ v, ∃ i, v ∉ (p i).support := by
  have hne : ∀ i, wPath i ≠ [] := by decide
  have hch : ∀ i, (wPath i).IsChain W.Adj := by decide
  refine ⟨W, W_connected, W_blocks, _, _, fun i => Walk.ofSupport (wPath i) (hne i) (hch i), ?_, ?_⟩
  · intro i
    have hl := (Walk.ofSupport (wPath i) (hne i) (hch i)).length_support
    rw [Walk.support_ofSupport] at hl
    have h10 : ∀ i, (wPath i).length = 13 := by decide
    rw [h10] at hl
    refine ⟨?_, fun a b q hq => (W_bound q hq).trans ?_⟩
    · rw [Walk.isPath_def, Walk.support_ofSupport]
      exact (by decide : ∀ i, (wPath i).Nodup) i
    · change 12 ≤ (Walk.ofSupport (wPath i) (hne i) (hch i)).length
      omega
  · intro v
    simp only [Walk.support_ofSupport]
    exact (by decide : ∀ v, ∃ i, v ∉ wPath i) v

end Schmitz

/-- In this class seven longest paths need not share a vertex (Schmitz's graph, 1975): some graph in
the class has seven longest paths with no common vertex. So "more than two thirds" cannot be replaced
by "all" for `k = 7`. -/
theorem seven_fail_in_class : ∃ G : SimpleGraph (Fin 17), G.Connected ∧
    NontrivialBlocksHamiltonian G ∧ ∃ (a b : Fin 7 → Fin 17) (p : ∀ i, G.Walk (a i) (b i)),
      (∀ i, IsLongestPath (p i)) ∧ ∀ v, ∃ i, v ∉ (p i).support :=
  Schmitz.seven_fail

end PmP07Fix

#print axioms PmP07Fix.more_than_two_thirds
#print axioms PmP07Fix.four_of_five
#print axioms PmP07Fix.five_of_six
#print axioms PmP07Fix.three_meet
#print axioms PmP07Fix.all_fails_in_class
#print axioms PmP07Fix.seven_fail_in_class
