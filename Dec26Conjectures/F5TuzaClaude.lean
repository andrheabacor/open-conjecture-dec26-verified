import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
import Mathlib.Combinatorics.SimpleGraph.Sum
import Mathlib.Data.Set.Card
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Basic.Finite.Prod
import Mathlib.Basic.Finite.Sum
import Mathlib.Tactic.Linarith

/-!
# Tuza's conjecture for graphs with at most `4 ν` triangles, and why `4` is the end of the road

For a finite simple graph `G` let `ν(G)` be the largest number of pairwise edge-disjoint triangles,
`τ(G)` the least number of edges meeting every triangle and `t(G)` the number of triangles.
Tuza's conjecture (1981) is `τ(G) ≤ 2 ν(G)`.

Chen, Diao, Hu and Tang (*Sufficient conditions for Tuza's conjecture on packing and covering
triangles*, arXiv:1605.01816) proved it when `ν / t ≥ 1/3`, noted that any constant below `1/4`
would give the whole conjecture, and left the interval between `1/4` and `1/3` open.

* `three_mul_cover_le`: `3 τ(G) ≤ t(G) + 2 ν(G)` for **every** finite simple graph `G`.
* `tuza_of_triangleCount_le`: `t(G) ≤ 4 ν(G)` implies `τ(G) ≤ 2 ν(G)`.  This is `ν / t ≥ 1/4`.
* `tuza_of_threshold_gt_four`, `triangle_threshold`: for each `c > 4`, "`t ≤ c ν` implies
  `τ ≤ 2 ν`" is equivalent to Tuza's conjecture.
* `tuza_of_edge_threshold_lt_two`: in the same paper's condition `|E| ≥ 2 t` (every edge in a
  triangle) the constant `2` cannot be lowered either, unless Tuza's conjecture is true.

Outline of `three_mul_cover_le`.  If an edge lies in at least three triangles, delete it and use
induction.  Otherwise consider the graph `H` whose vertices are the triangles, two of them being
adjacent when they share an edge.  It has maximum degree at most three, and each of its triangles
lies in a `K₄`, because three mutually adjacent triangles are faces of a tetrahedron (`good_tri`).
If `H` has a matching `M` and an independent set `I` with `2 |H| ≤ 3 |M| + 2 |I|`, then one common
edge for each matched pair and one edge for each other triangle give the cover (`pair_base`).
Such `M` and `I` are found by induction (`core`).  The only case that is not a local reduction is
a cubic `H`, where an exchange argument for maximum matchings (`exchange`) produces a vertex whose
closed neighbourhood can be removed.

The definitions of `IsTriangleCover`, `IsTrianglePacking`, `triangleCoverNumber` and
`trianglePackingNumber` are copied verbatim from `FormalConjectures/Wikipedia/TuzaConjecture.lean`
in google-deepmind/formal-conjectures.
-/

namespace F5TuzaClaude

open Finset

section Matching

variable {W : Type*} [DecidableEq W] {H : SimpleGraph W} {S : Finset W}

/-- `M` is a matching of `H` all of whose edges lie inside `S`. -/
def Mat (H : SimpleGraph W) (S : Finset W) (M : Finset (Sym2 W)) : Prop :=
  (∀ e ∈ M, e ∈ H.edgeSet ∧ ∀ x ∈ e, x ∈ S) ∧
    ∀ e ∈ M, ∀ f ∈ M, ∀ x, x ∈ e → x ∈ f → e = f

/-- `M` misses the vertex `x`. -/
def Miss (M : Finset (Sym2 W)) (x : W) : Prop := ∀ e ∈ M, x ∉ e

omit [DecidableEq W] in
theorem Mat.mono {S' : Finset W} {M : Finset (Sym2 W)} (h : Mat H S M) (hS : S ⊆ S') :
    Mat H S' M :=
  ⟨fun e he => ⟨(h.1 e he).1, fun x hx => hS ((h.1 e he).2 x hx)⟩, h.2⟩

omit [DecidableEq W] in
theorem Mat.miss {M : Finset (Sym2 W)} (h : Mat H S M) {x : W} (hx : x ∉ S) : Miss M x :=
  fun e he hxe => hx ((h.1 e he).2 x hxe)

/-- Add an edge between two missed vertices. -/
theorem Mat.add {M : Finset (Sym2 W)} (h : Mat H S M) {a b : W} (ha : a ∈ S) (hb : b ∈ S)
    (hab : H.Adj a b) (ma : Miss M a) (mb : Miss M b) :
    Mat H S (insert s(a, b) M) ∧ (insert s(a, b) M).card = M.card + 1 := by
  have key : ∀ e ∈ M, ∀ x, x ∈ e → x ∈ s(a, b) → False := by
    intro e he x hx hx'
    rcases Sym2.mem_iff.1 hx' with rfl | rfl
    · exact ma e he hx
    · exact mb e he hx
  refine ⟨⟨?_, ?_⟩, card_insert_of_notMem fun hm => ma _ hm (Sym2.mem_mk_left a b)⟩
  · intro e he
    rcases mem_insert.1 he with rfl | he
    · refine ⟨hab, fun x hx => ?_⟩
      rcases Sym2.mem_iff.1 hx with rfl | rfl
      · exact ha
      · exact hb
    · exact h.1 e he
  · intro e he f hf x hxe hxf
    rcases mem_insert.1 he with rfl | he <;> rcases mem_insert.1 hf with rfl | hf
    · rfl
    · exact (key f hf x hxf hxe).elim
    · exact (key e he x hxe hxf).elim
    · exact h.2 e he f hf x hxe hxf

/-- Replace the matching edge `v w` by `w z`, where `z` is missed. -/
theorem Mat.swap {M : Finset (Sym2 W)} (h : Mat H S M) {v w z : W} (hvw : s(v, w) ∈ M)
    (hz : z ∈ S) (hwz : H.Adj w z) (mz : Miss M z) :
    Mat H S (insert s(w, z) (M.erase s(v, w))) ∧
      (insert s(w, z) (M.erase s(v, w))).card = M.card ∧
      Miss (insert s(w, z) (M.erase s(v, w))) v ∧
      ∀ x, Miss M x → x ≠ z → Miss (insert s(w, z) (M.erase s(v, w))) x := by
  have hadj : H.Adj v w := (h.1 _ hvw).1
  have hvz : v ≠ z := fun e => mz _ hvw (e ▸ Sym2.mem_mk_left v w)
  have h' : Mat H S (M.erase s(v, w)) :=
    ⟨fun e he => h.1 e (mem_of_mem_erase he),
      fun e he f hf => h.2 e (mem_of_mem_erase he) f (mem_of_mem_erase hf)⟩
  have mw : Miss (M.erase s(v, w)) w := fun e he hwe =>
    (mem_erase.1 he).1 (h.2 e (mem_of_mem_erase he) _ hvw w hwe (Sym2.mem_mk_right v w))
  have mv : Miss (M.erase s(v, w)) v := fun e he hve =>
    (mem_erase.1 he).1 (h.2 e (mem_of_mem_erase he) _ hvw v hve (Sym2.mem_mk_left v w))
  have mz' : Miss (M.erase s(v, w)) z := fun e he => mz e (mem_of_mem_erase he)
  obtain ⟨h1, h2⟩ := h'.add ((h.1 _ hvw).2 w (Sym2.mem_mk_right v w)) hz hwz mw mz'
  refine ⟨h1, ?_, ?_, ?_⟩
  · rw [h2, card_erase_of_mem hvw]
    have := card_pos.2 ⟨_, hvw⟩
    omega
  · intro e he hve
    rcases mem_insert.1 he with rfl | he
    · rcases Sym2.mem_iff.1 hve with e | e
      · exact hadj.ne e
      · exact hvz e
    · exact mv e he hve
  · intro x mx hxz e he hxe
    rcases mem_insert.1 he with rfl | he
    · rcases Sym2.mem_iff.1 hxe with rfl | e
      · exact mx _ hvw (Sym2.mem_mk_right v x)
      · exact hxz e
    · exact mx e (mem_of_mem_erase he) hxe

/-- Exchange: if one maximum matching misses `x ≠ y` and another one misses `v`, then some maximum
matching misses `v` together with `x` or `y`. -/
theorem exchange {k : ℕ} (hmax : ∀ M, Mat H S M → M.card ≤ k) {x y : W} (hxy : x ≠ y) :
    ∀ (n : ℕ) (M N : Finset (Sym2 W)) (v : W), (M \ N).card ≤ n → Mat H S M → Mat H S N →
      M.card = k → N.card = k → Miss M x → Miss M y → Miss N v → v ∈ S →
      ∃ M', Mat H S M' ∧ M'.card = k ∧ M ∩ N ⊆ M' ∧ Miss M' v ∧ (Miss M' x ∨ Miss M' y) := by
  intro n
  induction n with
  | zero =>
    intro M N v hn hM hN cM cN mx my mv _
    have hsub : M ⊆ N := sdiff_eq_empty_iff_subset.1 (card_eq_zero.1 (Nat.le_zero.1 hn))
    have : M = N := eq_of_subset_of_card_le hsub (by omega)
    subst this
    exact ⟨M, hM, cM, inter_subset_left, mv, Or.inl mx⟩
  | succ n ih =>
    intro M N v hn hM hN cM cN mx my mv hvS
    by_cases hMv : Miss M v
    · exact ⟨M, hM, cM, inter_subset_left, hMv, Or.inl mx⟩
    have : ∃ e ∈ M, v ∈ e := by
      by_contra hcon
      exact hMv fun e he hve => hcon ⟨e, he, hve⟩
    obtain ⟨e, heM, hve⟩ := this
    obtain ⟨w, rfl⟩ := Sym2.mem_iff_exists.1 hve
    have hvw : H.Adj v w := (hM.1 _ heM).1
    have hwS : w ∈ S := (hM.1 _ heM).2 w (Sym2.mem_mk_right v w)
    have hvwN : s(v, w) ∉ N := fun h => mv _ h (Sym2.mem_mk_left v w)
    have : ∃ f ∈ N, w ∈ f := by
      by_contra hcon
      have mw : Miss N w := fun e he hwe => hcon ⟨e, he, hwe⟩
      obtain ⟨h1, h2⟩ := hN.add hvS hwS hvw mv mw
      have := hmax _ h1
      omega
    obtain ⟨f, hfN, hwf⟩ := this
    obtain ⟨z, rfl⟩ := Sym2.mem_iff_exists.1 hwf
    have hwz : H.Adj w z := (hN.1 _ hfN).1
    have hzS : z ∈ S := (hN.1 _ hfN).2 z (Sym2.mem_mk_right w z)
    have hvz : v ≠ z := fun e => mv _ hfN (e ▸ Sym2.mem_mk_right w z)
    have hwzM : s(w, z) ∉ M := fun h => by
      have := hM.2 _ h _ heM w (Sym2.mem_mk_left w z) (Sym2.mem_mk_right v w)
      have hv : v ∈ s(w, z) := this ▸ Sym2.mem_mk_left v w
      rcases Sym2.mem_iff.1 hv with e | e
      · exact hvw.ne e
      · exact hvz e
    by_cases mz : Miss M z
    · obtain ⟨h1, h2, h3, h4⟩ := hM.swap heM hzS hwz mz
      refine ⟨_, h1, h2.trans cM, ?_, h3, ?_⟩
      · intro e he
        rw [mem_inter] at he
        exact mem_insert_of_mem (mem_erase.2 ⟨fun e' => hvwN (e' ▸ he.2), he.1⟩)
      · by_cases hxz : x = z
        · exact Or.inr (h4 y my fun e => hxy (hxz.trans e.symm))
        · exact Or.inl (h4 x mx hxz)
    · have hfN' : s(z, w) ∈ N := by rwa [Sym2.eq_swap]
      obtain ⟨h1, h2, h3, _⟩ := hN.swap hfN' hvS hvw.symm mv
      have hlt : (M \ insert s(w, v) (N.erase s(z, w))).card < (M \ N).card := by
        apply card_lt_card
        rw [ssubset_iff_of_subset]
        · exact ⟨s(v, w), mem_sdiff.2 ⟨heM, hvwN⟩, fun h => (mem_sdiff.1 h).2
            (by rw [Sym2.eq_swap]; exact mem_insert_self _ _)⟩
        · intro e he
          rw [mem_sdiff] at he ⊢
          refine ⟨he.1, fun heN => he.2 (mem_insert_of_mem (mem_erase.2 ⟨?_, heN⟩))⟩
          rintro rfl
          exact hwzM (by rw [Sym2.eq_swap]; exact he.1)
      obtain ⟨M2, g1, g2, g3, g4, g5⟩ :=
        ih M _ z (by omega) hM h1 cM (h2.trans cN) mx my h3 hzS
      have hvw2 : s(v, w) ∈ M2 := g3 (mem_inter.2 ⟨heM, by
        rw [Sym2.eq_swap]; exact mem_insert_self _ _⟩)
      obtain ⟨k1, k2, k3, k4⟩ := g1.swap hvw2 hzS hwz g4
      have hne : ∀ u, Miss M u → u ≠ z := fun u hu e => mz (e ▸ hu)
      refine ⟨_, k1, k2.trans g2, ?_, k3, g5.imp (fun h => k4 x h (hne x mx))
        fun h => k4 y h (hne y my)⟩
      intro e he
      rw [mem_inter] at he
      refine mem_insert_of_mem (mem_erase.2 ⟨fun e' => hvwN (e' ▸ he.2), g3 ?_⟩)
      refine mem_inter.2 ⟨he.1, mem_insert_of_mem (mem_erase.2 ⟨?_, he.2⟩)⟩
      rintro rfl
      exact hwzM (by rw [Sym2.eq_swap]; exact he.1)

/-- The class of vertex sets used in the induction: all degrees are at most three, and every
triangle lies in a `K₄`. -/
def Good (H : SimpleGraph W) (S : Finset W) : Prop :=
  (∀ v ∈ S, ∀ X ⊆ S, (∀ x ∈ X, H.Adj v x) → X.card ≤ 3) ∧
    ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, H.Adj a b → H.Adj a c → H.Adj b c →
      ∃ d ∈ S, H.Adj d a ∧ H.Adj d b ∧ H.Adj d c

theorem Good.sdiff (h : Good H S) {X : Finset W} (hX : X ⊆ S)
    (hc : ∀ d ∈ X, (∃ e ∈ X, H.Adj d e) ∨ ∀ y ∈ S, ¬ H.Adj d y) : Good H (S \ X) := by
  refine ⟨fun v hv Y hY => h.1 v (mem_sdiff.1 hv).1 Y (hY.trans sdiff_subset), ?_⟩
  intro a ha b hb c hc' hab hac hbc
  rw [mem_sdiff] at ha hb hc'
  obtain ⟨d, hd, h1, h2, h3⟩ := h.2 a ha.1 b hb.1 c hc'.1 hab hac hbc
  refine ⟨d, mem_sdiff.2 ⟨hd, fun hdX => ?_⟩, h1, h2, h3⟩
  rcases hc d hdX with ⟨e, he, hde⟩ | hno
  · have hc4 : ({a, b, c, e} : Finset W).card = 4 := by
      have : a ≠ e := fun i => ha.2 (i ▸ he)
      have : b ≠ e := fun i => hb.2 (i ▸ he)
      have : c ≠ e := fun i => hc'.2 (i ▸ he)
      have := hab.ne
      have := hac.ne
      have := hbc.ne
      simp [*]
    have := h.1 d hd {a, b, c, e} (by
      intro u hu
      simp only [mem_insert, mem_singleton] at hu
      rcases hu with rfl | rfl | rfl | rfl
      exacts [ha.1, hb.1, hc'.1, hX he]) (by
      intro u hu
      simp only [mem_insert, mem_singleton] at hu
      rcases hu with rfl | rfl | rfl | rfl <;> assumption)
    omega
  · exact hno a ha.1 h1

/-- `S` has a matching `M` and an independent set `I` with `2 |S| ≤ 3 |M| + 2 |I|`. -/
def Ok (H : SimpleGraph W) (S : Finset W) : Prop :=
  ∃ M I, Mat H S M ∧ I ⊆ S ∧ (∀ a ∈ I, ∀ b ∈ I, ¬ H.Adj a b) ∧
    2 * S.card ≤ 3 * M.card + 2 * I.card

/-- Extend a solution on `S \ X` by the vertex `v ∈ X`, all of whose neighbours lie in `X`. -/
theorem indep_extend {X I : Finset W} (hX : X ⊆ S) (hI : I ⊆ S \ X)
    (hi : ∀ a ∈ I, ∀ b ∈ I, ¬ H.Adj a b) {v : W} (hv : v ∈ X)
    (hN : ∀ y ∈ S, H.Adj v y → y ∈ X) :
    insert v I ⊆ S ∧ (∀ a ∈ insert v I, ∀ b ∈ insert v I, ¬ H.Adj a b) ∧
      (insert v I).card = I.card + 1 := by
  have hno : ∀ b ∈ I, ¬ H.Adj v b := fun b hb hvb =>
    (mem_sdiff.1 (hI hb)).2 (hN b (mem_sdiff.1 (hI hb)).1 hvb)
  refine ⟨insert_subset (hX hv) (hI.trans sdiff_subset), ?_,
    card_insert_of_notMem fun h => (mem_sdiff.1 (hI h)).2 hv⟩
  intro a ha b hb hab
  rcases mem_insert.1 ha with ha' | ha' <;> rcases mem_insert.1 hb with hb' | hb'
  · exact hab.ne (ha'.trans hb'.symm)
  · exact hno b hb' (ha' ▸ hab)
  · exact hno a ha' (hb' ▸ hab.symm)
  · exact hi a ha' b hb' hab

/-- The combinatorial core. -/
theorem core : ∀ (n : ℕ) (S : Finset W), S.card ≤ n → Good H S → Ok H S := by
  intro n
  induction n with
  | zero =>
    intro S hS _
    exact ⟨∅, ∅, ⟨by simp, by simp⟩, empty_subset _, by simp, by rw [Nat.le_zero.1 hS]; simp⟩
  | succ n ih =>
    intro S hS hG
    have two : ∀ {a b : W}, a ∈ S → b ∈ S → H.Adj a b → ∀ v ∈ ({a, b} : Finset W),
        ∃ e ∈ ({a, b} : Finset W), H.Adj v e := by
      intro a b _ _ hab v hv
      simp only [mem_insert, mem_singleton] at hv
      rcases hv with rfl | rfl
      · exact ⟨b, by simp, hab⟩
      · exact ⟨a, by simp, hab.symm⟩
    -- the solution on the rest
    have rest : ∀ X ⊆ S, X.Nonempty →
        (∀ d ∈ X, (∃ e ∈ X, H.Adj d e) ∨ ∀ y ∈ S, ¬ H.Adj d y) →
        Ok H (S \ X) ∧ (S \ X).card + X.card = S.card := by
      intro X hX hne hc
      have h1 := card_sdiff_add_card_eq_card hX
      exact ⟨ih _ (by have := hne.card_pos; omega) (hG.sdiff hX hc), h1⟩
    rcases S.eq_empty_or_nonempty with rfl | ⟨v₀, hv₀⟩
    · exact ⟨∅, ∅, ⟨by simp, by simp⟩, empty_subset _, by simp, by simp⟩
    let N : W → Finset W := fun v => by classical exact S.filter (H.Adj v)
    have mN : ∀ v y, y ∈ N v ↔ y ∈ S ∧ H.Adj v y := fun v y => by simp [N]
    have cN : ∀ v ∈ S, (N v).card ≤ 3 := fun v hv =>
      hG.1 v hv (N v) (fun y hy => ((mN v y).1 hy).1) fun y hy => ((mN v y).1 hy).2
    -- isolated vertices
    by_cases h0 : ∃ v ∈ S, (N v).card = 0
    · obtain ⟨v, hv, hc⟩ := h0
      have hno : ∀ y ∈ S, ¬ H.Adj v y := fun y hy hvy => by
        have := (mN v y).2 ⟨hy, hvy⟩
        rw [card_eq_zero.1 hc] at this
        simp at this
      obtain ⟨⟨M, I, hM, hI, hi, hle⟩, hcard⟩ := rest {v} (by simpa using hv) (by simp)
        fun d hd => Or.inr (by rw [mem_singleton.1 hd]; exact hno)
      obtain ⟨g1, g2, g3⟩ := indep_extend (by simpa using hv) hI hi (mem_singleton_self v)
        fun y hy hvy => (hno y hy hvy).elim
      refine ⟨M, _, hM.mono sdiff_subset, g1, g2, ?_⟩
      rw [card_singleton] at hcard
      omega
    -- vertices of degree one
    by_cases h1 : ∃ v ∈ S, (N v).card = 1
    · obtain ⟨v, hv, hc⟩ := h1
      obtain ⟨w, hw⟩ := card_eq_one.1 hc
      obtain ⟨hwS, hvw⟩ := (mN v w).1 (by simp [hw])
      have hX : ({v, w} : Finset W) ⊆ S := by simp [insert_subset_iff, hv, hwS]
      obtain ⟨⟨M, I, hM, hI, hi, hle⟩, hcard⟩ := rest {v, w} hX (by simp)
        fun d hd => Or.inl (two hv hwS hvw d hd)
      obtain ⟨g1, g2, g3⟩ := indep_extend hX hI hi (v := v) (by simp) fun y hy hvy => by
        have := (mN v y).2 ⟨hy, hvy⟩
        rw [hw, mem_singleton] at this
        simp [this]
      obtain ⟨k1, k2⟩ := (hM.mono sdiff_subset).add hv hwS hvw (hM.miss (by simp))
        (hM.miss (by simp))
      refine ⟨_, _, k1, g1, g2, ?_⟩
      rw [card_pair hvw.ne] at hcard
      omega
    -- triangles
    by_cases ht : ∃ a ∈ S, ∃ b ∈ S, ∃ c ∈ S, H.Adj a b ∧ H.Adj a c ∧ H.Adj b c
    · obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩ := ht
      obtain ⟨d, hd, hda, hdb, hdc⟩ := hG.2 a ha b hb c hc hab hac hbc
      have hX : ({d, a, b, c} : Finset W) ⊆ S := by simp [insert_subset_iff, *]
      have c4 : ({d, a, b, c} : Finset W).card = 4 := by
        simp [hda.ne, hdb.ne, hdc.ne, hab.ne, hac.ne, hbc.ne]
      obtain ⟨⟨M, I, hM, hI, hi, hle⟩, hcard⟩ := rest {d, a, b, c} hX (by simp) (by
        intro u hu
        simp only [mem_insert, mem_singleton] at hu
        rcases hu with rfl | rfl | rfl | rfl
        · exact Or.inl ⟨a, by simp, hda⟩
        · exact Or.inl ⟨d, by simp, hda.symm⟩
        · exact Or.inl ⟨d, by simp, hdb.symm⟩
        · exact Or.inl ⟨d, by simp, hdc.symm⟩)
      obtain ⟨g1, g2, g3⟩ := indep_extend hX hI hi (v := d) (by simp) fun y hy hdy => by
        by_contra hyX
        simp only [mem_insert, mem_singleton, not_or] at hyX
        have := hG.1 d hd {y, a, b, c} (by simp [insert_subset_iff, *]) (by simp [*])
        have h4 : ({y, a, b, c} : Finset W).card = 4 := by
          simp [hyX, hab.ne, hac.ne, hbc.ne]
        omega
      obtain ⟨k1, k2⟩ := (hM.mono sdiff_subset).add hd ha hda (hM.miss (by simp))
        (hM.miss (by simp))
      have aux : ∀ u ∈ ({b, c} : Finset W), Miss (insert s(d, a) M) u := by
        intro u hu e he hue
        rcases mem_insert.1 he with rfl | he
        · simp only [mem_insert, mem_singleton] at hu
          rcases Sym2.mem_iff.1 hue with rfl | rfl <;> rcases hu with rfl | rfl
          exacts [hdb.ne rfl, hdc.ne rfl, hab.ne rfl, hac.ne rfl]
        · refine hM.miss ?_ e he hue
          simp only [mem_insert, mem_singleton] at hu
          rcases hu with rfl | rfl <;> simp
      obtain ⟨l1, l2⟩ := k1.add hb hc hbc (aux b (by simp)) (aux c (by simp))
      refine ⟨_, _, l1, g1, g2, ?_⟩
      omega
    -- vertices of degree two
    by_cases h2 : ∃ v ∈ S, (N v).card = 2
    · obtain ⟨v, hv, hc⟩ := h2
      obtain ⟨a, b, hab, hN⟩ := card_eq_two.1 hc
      obtain ⟨haS, hva⟩ := (mN v a).1 (by simp [hN])
      obtain ⟨hbS, hvb⟩ := (mN v b).1 (by simp [hN])
      -- `b` has a neighbour besides `v`
      have : ∃ c ∈ N b, c ≠ v := by
        by_contra hcon
        have hsub : N b ⊆ {v} := fun c hc' => by
          by_contra hcv
          exact hcon ⟨c, hc', by simpa using hcv⟩
        have := card_le_card hsub
        rw [card_singleton] at this
        rcases Nat.le_one_iff_eq_zero_or_eq_one.1 this with h | h
        · exact h0 ⟨b, hbS, h⟩
        · exact h1 ⟨b, hbS, h⟩
      obtain ⟨c, hcb, hcv⟩ := this
      obtain ⟨hcS, hbc⟩ := (mN b c).1 hcb
      have hca : c ≠ a := by
        rintro rfl
        exact ht ⟨v, hv, b, hbS, c, hcS, hvb, hva, hbc⟩
      have hX : ({v, a, b, c} : Finset W) ⊆ S := by simp [insert_subset_iff, *]
      have c4 : ({v, a, b, c} : Finset W).card = 4 := by
        simp [hva.ne, hvb.ne, hcv.symm, hab, hca.symm, hbc.ne]
      obtain ⟨⟨M, I, hM, hI, hi, hle⟩, hcard⟩ := rest {v, a, b, c} hX (by simp) (by
        intro u hu
        simp only [mem_insert, mem_singleton] at hu
        rcases hu with rfl | rfl | rfl | rfl
        · exact Or.inl ⟨a, by simp, hva⟩
        · exact Or.inl ⟨v, by simp, hva.symm⟩
        · exact Or.inl ⟨v, by simp, hvb.symm⟩
        · exact Or.inl ⟨b, by simp, hbc.symm⟩)
      obtain ⟨g1, g2, g3⟩ := indep_extend hX hI hi (v := v) (by simp) fun y hy hvy => by
        have := (mN v y).2 ⟨hy, hvy⟩
        rw [hN, mem_insert, mem_singleton] at this
        rcases this with rfl | rfl <;> simp
      obtain ⟨k1, k2⟩ := (hM.mono sdiff_subset).add hv haS hva (hM.miss (by simp))
        (hM.miss (by simp))
      have aux : ∀ u ∈ ({b, c} : Finset W), Miss (insert s(v, a) M) u := by
        intro u hu e he hue
        rcases mem_insert.1 he with rfl | he
        · simp only [mem_insert, mem_singleton] at hu
          rcases Sym2.mem_iff.1 hue with rfl | rfl <;> rcases hu with rfl | rfl
          exacts [hvb.ne rfl, hcv rfl, hab rfl, hca rfl]
        · refine hM.miss ?_ e he hue
          simp only [mem_insert, mem_singleton] at hu
          rcases hu with rfl | rfl <;> simp
      obtain ⟨l1, l2⟩ := k1.add hbS hcS hbc (aux b (by simp)) (aux c (by simp))
      refine ⟨_, _, l1, g1, g2, ?_⟩
      omega
    -- all degrees are three
    have h3 : ∀ v ∈ S, (N v).card = 3 := fun v hv => by
      have := cN v hv
      have : (N v).card ≠ 0 := fun h => h0 ⟨v, hv, h⟩
      have : (N v).card ≠ 1 := fun h => h1 ⟨v, hv, h⟩
      have : (N v).card ≠ 2 := fun h => h2 ⟨v, hv, h⟩
      omega
    by_contra hbad
    -- a maximum matching
    obtain ⟨k, hk, hmax⟩ : ∃ k, (∃ M, Mat H S M ∧ M.card = k) ∧ ∀ M, Mat H S M → M.card ≤ k := by
      classical
      have hbd : ∀ M, Mat H S M → M ⊆ S.sym2 := fun M hM e he =>
        mem_sym2_iff.2 (hM.1 e he).2
      have hne : (S.sym2.powerset.filter (Mat H S)).Nonempty :=
        ⟨∅, by simp [Mat]⟩
      obtain ⟨M, hM, hmax⟩ := exists_max_image _ card hne
      refine ⟨M.card, ⟨M, (mem_filter.1 hM).2, rfl⟩, fun M' hM' => hmax M' ?_⟩
      exact mem_filter.2 ⟨mem_powerset.2 (hbd M' hM'), hM'⟩
    -- closed neighbourhoods
    have nb : ∀ z ∈ S, ∃ M, Mat H (S \ insert z (N z)) M ∧ k ≤ M.card + 1 := by
      intro z hz
      have hX : insert z (N z) ⊆ S := insert_subset hz fun y hy => ((mN z y).1 hy).1
      have hzN : z ∉ N z := fun h => ((mN z z).1 h).2.ne rfl
      obtain ⟨⟨M, I, hM, hI, hi, hle⟩, hcard⟩ := rest (insert z (N z)) hX (by simp) (by
        intro u hu
        rcases mem_insert.1 hu with rfl | hu
        · obtain ⟨y, hy⟩ := card_pos.1 (by rw [h3 u hz]; norm_num : 0 < (N u).card)
          exact Or.inl ⟨y, mem_insert_of_mem hy, ((mN u y).1 hy).2⟩
        · exact Or.inl ⟨z, mem_insert_self _ _, ((mN z u).1 hu).2.symm⟩)
      obtain ⟨g1, g2, g3⟩ := indep_extend hX hI hi (mem_insert_self z (N z)) fun y hy hzy =>
        mem_insert_of_mem ((mN z y).2 ⟨hy, hzy⟩)
      rw [card_insert_of_notMem hzN, h3 z hz] at hcard
      refine ⟨M, hM, ?_⟩
      by_contra hlt
      obtain ⟨M', hM', rfl⟩ := hk
      exact hbad ⟨M', _, hM', g1, g2, by omega⟩
    obtain ⟨x, y, w, hxy, hxw, hyw, hN⟩ := card_eq_three.1 (h3 v₀ hv₀)
    obtain ⟨hxS, hvx⟩ := (mN v₀ x).1 (by simp [hN])
    obtain ⟨hyS, hvy⟩ := (mN v₀ y).1 (by simp [hN])
    obtain ⟨hwS, hvw⟩ := (mN v₀ w).1 (by simp [hN])
    -- a maximum matching missing `x` and `y`
    obtain ⟨M, hM, hMk⟩ := nb v₀ hv₀
    rw [hN] at hM
    obtain ⟨a1, a2⟩ := (hM.mono sdiff_subset).add hv₀ hwS hvw (hM.miss (by simp))
      (hM.miss (by simp))
    have miss1 : ∀ u ∈ ({x, y} : Finset W), Miss (insert s(v₀, w) M) u := by
      intro u hu e he hue
      rcases mem_insert.1 he with rfl | he
      · simp only [mem_insert, mem_singleton] at hu
        rcases Sym2.mem_iff.1 hue with rfl | rfl <;> rcases hu with rfl | rfl
        exacts [hvx.ne rfl, hvy.ne rfl, hxw rfl, hyw rfl]
      · refine hM.miss ?_ e he hue
        simp only [mem_insert, mem_singleton] at hu
        rcases hu with rfl | rfl <;> simp
    -- a maximum matching missing `v₀`
    obtain ⟨M', hM', hMk'⟩ := nb x hxS
    have hvNx : v₀ ∈ N x := (mN x v₀).2 ⟨hv₀, hvx.symm⟩
    obtain ⟨x', hx', hxv⟩ : ∃ x' ∈ N x, x' ≠ v₀ :=
      exists_mem_ne (by rw [h3 x hxS]; norm_num) v₀
    obtain ⟨hxS', hxx'⟩ := (mN x x').1 hx'
    obtain ⟨b1, b2⟩ := (hM'.mono sdiff_subset).add hxS hxS' hxx' (hM'.miss (by simp))
      (hM'.miss (by simp [hx']))
    have miss2 : Miss (insert s(x, x') M') v₀ := by
      intro e he hue
      rcases mem_insert.1 he with rfl | he
      · rcases Sym2.mem_iff.1 hue with e | e
        · exact hvx.ne e
        · exact hxv e.symm
      · exact hM'.miss (by simp [hvNx]) e he hue
    have := hmax _ a1
    have := hmax _ b1
    obtain ⟨M2, c1, c2, _, c3, c4⟩ := exchange hmax hxy _ _ _ v₀ le_rfl a1 b1 (by omega) (by omega)
      (miss1 x (by simp)) (miss1 y (by simp)) miss2 hv₀
    rcases c4 with c4 | c4
    · obtain ⟨d1, d2⟩ := c1.add hv₀ hxS hvx c3 c4
      have := hmax _ d1
      omega
    · obtain ⟨d1, d2⟩ := c1.add hv₀ hyS hvy c3 c4
      have := hmax _ d1
      omega

end Matching

section Definitions

variable {V : Type*}

/-- `C` is a **triangle cover** of `G`: a set of edges of `G` meeting every triangle of `G`.
Removing the edges of `C` from `G` leaves a triangle-free graph. -/
def IsTriangleCover (G : SimpleGraph V) (C : Set (Sym2 V)) : Prop :=
  C ⊆ G.edgeSet ∧ ∀ t : Finset V, G.IsNClique 3 t → ∃ e ∈ C, ∀ x ∈ e, x ∈ t

/-- `T` is a **triangle packing** of `G`: a set of pairwise edge-disjoint triangles of `G`.
Two distinct triangles are edge-disjoint exactly when they share at most one vertex. -/
def IsTrianglePacking (G : SimpleGraph V) (T : Set (Finset V)) : Prop :=
  (∀ t ∈ T, G.IsNClique 3 t) ∧
    ∀ t₁ ∈ T, ∀ t₂ ∈ T, t₁ ≠ t₂ → ((t₁ : Set V) ∩ (t₂ : Set V)).ncard ≤ 1

/-- The **triangle covering number** `τ(G)`: the least number of edges meeting every triangle
of `G`. -/
noncomputable def triangleCoverNumber (G : SimpleGraph V) : ℕ :=
  sInf {n | ∃ C : Set (Sym2 V), IsTriangleCover G C ∧ C.ncard = n}

/-- The **triangle packing number** `ν(G)`: the greatest number of pairwise edge-disjoint
triangles of `G`. -/
noncomputable def trianglePackingNumber (G : SimpleGraph V) : ℕ :=
  sSup {n | ∃ T : Set (Finset V), IsTrianglePacking G T ∧ T.ncard = n}

/-- The number `t(G)` of triangles of `G`. -/
noncomputable def triangleCount (G : SimpleGraph V) : ℕ := {t : Finset V | G.IsNClique 3 t}.ncard

/-- Every edge of `G` lies in a triangle ("irreducible" in Chen, Diao, Hu and Tang). -/
def EveryEdgeInTriangle (G : SimpleGraph V) : Prop :=
  ∀ a b, G.Adj a b → ∃ t : Finset V, G.IsNClique 3 t ∧ a ∈ t ∧ b ∈ t

end Definitions

section Graph

variable {V : Type*} [DecidableEq V]

/-- Choose one witness per element. -/
theorem select {α β : Type*} [DecidableEq β] (P : α → β → Prop) (A : Finset α)
    (h : ∀ a ∈ A, ∃ b, P a b) :
    ∃ C : Finset β, C.card ≤ A.card ∧ (∀ a ∈ A, ∃ b ∈ C, P a b) ∧ ∀ b ∈ C, ∃ a ∈ A, P a b := by
  choose f hf using h
  refine ⟨A.attach.image fun a => f a.1 a.2, card_image_le.trans_eq card_attach, ?_, ?_⟩
  · intro a ha
    exact ⟨f a ha, mem_image.2 ⟨⟨a, ha⟩, mem_attach _ _, rfl⟩, hf a ha⟩
  · intro b hb
    obtain ⟨a, _, rfl⟩ := mem_image.1 hb
    exact ⟨a.1, a.2, hf a.1 a.2⟩

/-- Two triangles are in conflict when they are distinct and share an edge. -/
def conflict (V : Type*) [DecidableEq V] : SimpleGraph (Finset V) :=
  SimpleGraph.fromRel fun s t => 2 ≤ (s ∩ t).card

theorem conflict_adj {s t : Finset V} : (conflict V).Adj s t ↔ s ≠ t ∧ 2 ≤ (s ∩ t).card := by
  rw [conflict, SimpleGraph.fromRel_adj, inter_comm t s, or_self]

theorem exists_third {G : SimpleGraph V} {s : Finset V} (hs : G.IsNClique 3 s) {p q : V}
    (hp : p ∈ s) (hq : q ∈ s) (hpq : p ≠ q) : ∃ r, r ≠ p ∧ r ≠ q ∧ s = {p, q, r} := by
  have h1 : ((s.erase p).erase q).card = 1 := by
    rw [card_erase_of_mem (mem_erase.2 ⟨hpq.symm, hq⟩), card_erase_of_mem hp, hs.card_eq]
  obtain ⟨r, hr⟩ := card_eq_one.1 h1
  have hr' : r ∈ (s.erase p).erase q := by simp [hr]
  simp only [mem_erase] at hr'
  refine ⟨r, hr'.2.1, hr'.1, ?_⟩
  rw [← insert_erase hp, ← insert_erase (mem_erase.2 ⟨hpq.symm, hq⟩ : q ∈ s.erase p), hr]

theorem two_le_inter {s t : Finset V} {p q : V} (hpq : p ≠ q) (h1 : p ∈ s) (h2 : q ∈ s)
    (h3 : p ∈ t) (h4 : q ∈ t) : 2 ≤ (s ∩ t).card :=
  one_lt_card.2 ⟨p, mem_inter.2 ⟨h1, h3⟩, q, mem_inter.2 ⟨h2, h4⟩, hpq⟩

/-- The fourth face of a tetrahedron. -/
theorem fourth_face {G : SimpleGraph V} {s t u : Finset V} {p q r r' : V}
    (hs : G.IsNClique 3 s) (ht : G.IsNClique 3 t) (hu : G.IsNClique 3 u)
    (es : s = {p, q, r}) (et : t = {p, q, r'}) (hrp : r ≠ p) (hrq : r ≠ q)
    (hrp' : r' ≠ p) (hrq' : r' ≠ q) (hrr : r ≠ r') (hpq : p ≠ q)
    (hru : r ∈ u) (hru' : r' ∈ u) (hpu : p ∈ u) :
    ∃ d, G.IsNClique 3 d ∧ (conflict V).Adj d s ∧ (conflict V).Adj d t ∧ (conflict V).Adj d u := by
  have ps : p ∈ s := by simp [es]
  have qs : q ∈ s := by simp [es]
  have rs : r ∈ s := by simp [es]
  have pt : p ∈ t := by simp [et]
  have qt : q ∈ t := by simp [et]
  have rt : r' ∈ t := by simp [et]
  have pd : p ∉ ({q, r, r'} : Finset V) := by simp [hpq, hrp.symm, hrp'.symm]
  refine ⟨{q, r, r'}, ?_, ?_, ?_, ?_⟩
  · rw [SimpleGraph.is3Clique_triple_iff]
    exact ⟨hs.isClique (by simpa using qs) (by simpa using rs) hrq.symm,
      ht.isClique (by simpa using qt) (by simpa using rt) hrq'.symm,
      hu.isClique (by simpa using hru) (by simpa using hru') hrr⟩
  · exact conflict_adj.2 ⟨fun e => pd (e ▸ ps), two_le_inter hrq (by simp) (by simp) rs qs⟩
  · exact conflict_adj.2 ⟨fun e => pd (e ▸ pt), two_le_inter hrq' (by simp) (by simp) rt qt⟩
  · exact conflict_adj.2 ⟨fun e => pd (e ▸ hpu), two_le_inter hrr (by simp) (by simp) hru hru'⟩

variable [Fintype V]

/-- The finset of triangles of `G`. -/
noncomputable def tri (G : SimpleGraph V) : Finset (Finset V) := by
  classical exact univ.filter (G.IsNClique 3)

@[simp] theorem mem_tri {G : SimpleGraph V} {t : Finset V} : t ∈ tri G ↔ G.IsNClique 3 t := by
  simp [tri]

/-- If every edge lies in at most two triangles, the conflict graph is in the class `Good`. -/
theorem good_tri {G : SimpleGraph V}
    (h2 : ∀ a b, G.Adj a b → ((tri G).filter fun t => a ∈ t ∧ b ∈ t).card ≤ 2) :
    Good (conflict V) (tri G) := by
  constructor
  · intro v hv X hX hadj
    rw [mem_tri] at hv
    obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := SimpleGraph.is3Clique_iff.1 hv
    have key : ∀ p q, G.Adj p q → p ∈ ({a, b, c} : Finset V) → q ∈ ({a, b, c} : Finset V) →
        (((tri G).filter fun t => p ∈ t ∧ q ∈ t).erase {a, b, c}).card ≤ 1 := by
      intro p q hpq hp hq
      rw [card_erase_of_mem (mem_filter.2 ⟨mem_tri.2 hv, hp, hq⟩)]
      have := h2 p q hpq
      omega
    have hsub : X ⊆ ((tri G).filter fun t => a ∈ t ∧ b ∈ t).erase {a, b, c} ∪
        (((tri G).filter fun t => a ∈ t ∧ c ∈ t).erase {a, b, c} ∪
          ((tri G).filter fun t => b ∈ t ∧ c ∈ t).erase {a, b, c}) := by
      intro x hx
      obtain ⟨hne, hcard⟩ := conflict_adj.1 (hadj x hx)
      obtain ⟨p, hp, q, hq, hpq⟩ := one_lt_card.1 hcard
      simp only [mem_inter, mem_insert, mem_singleton] at hp hq
      have hxT := hX hx
      simp only [mem_union, mem_erase, mem_filter]
      rcases hp with ⟨rfl | rfl | rfl, hp⟩ <;> rcases hq with ⟨rfl | rfl | rfl, hq⟩ <;>
        first
        | exact (hpq rfl).elim
        | exact Or.inl ⟨hne.symm, hxT, by assumption, by assumption⟩
        | exact Or.inr (Or.inl ⟨hne.symm, hxT, by assumption, by assumption⟩)
        | exact Or.inr (Or.inr ⟨hne.symm, hxT, by assumption, by assumption⟩)
    have h1 := card_le_card hsub
    have h2' := card_union_le (((tri G).filter fun t => a ∈ t ∧ b ∈ t).erase {a, b, c})
      (((tri G).filter fun t => a ∈ t ∧ c ∈ t).erase {a, b, c} ∪
          ((tri G).filter fun t => b ∈ t ∧ c ∈ t).erase {a, b, c})
    have h3 := card_union_le (((tri G).filter fun t => a ∈ t ∧ c ∈ t).erase {a, b, c})
      (((tri G).filter fun t => b ∈ t ∧ c ∈ t).erase {a, b, c})
    have := key a b hab (by simp) (by simp)
    have := key a c hac (by simp) (by simp)
    have := key b c hbc (by simp) (by simp)
    omega
  · intro s hs t ht u hu hst hsu htu
    rw [mem_tri] at hs ht hu
    obtain ⟨hst, cst⟩ := conflict_adj.1 hst
    obtain ⟨hsu, csu⟩ := conflict_adj.1 hsu
    obtain ⟨htu, ctu⟩ := conflict_adj.1 htu
    obtain ⟨p, hp, q, hq, hpq⟩ := one_lt_card.1 cst
    rw [mem_inter] at hp hq
    obtain ⟨r, hrp, hrq, es⟩ := exists_third hs hp.1 hq.1 hpq
    obtain ⟨r', hrp', hrq', et⟩ := exists_third ht hp.2 hq.2 hpq
    have hrr : r ≠ r' := by
      rintro rfl
      exact hst (es.trans et.symm)
    have hnot : ¬ (p ∈ u ∧ q ∈ u) := fun ⟨h1, h3⟩ => by
      have hsub : ({s, t, u} : Finset (Finset V)) ⊆
          (tri G).filter fun t => p ∈ t ∧ q ∈ t := by
        intro x hx
        simp only [mem_insert, mem_singleton] at hx
        rw [mem_filter, mem_tri]
        rcases hx with rfl | rfl | rfl
        exacts [⟨hs, hp.1, hq.1⟩, ⟨ht, hp.2, hq.2⟩, ⟨hu, h1, h3⟩]
      have := card_le_card hsub
      have := h2 p q (hs.isClique (by simpa using hp.1) (by simpa using hq.1) hpq)
      have : ({s, t, u} : Finset (Finset V)).card = 3 := by simp [hst, hsu, htu]
      omega
    -- a triangle `{p, q, z}` meeting `u` in two vertices, not both `p` and `q`
    have aux : ∀ z, ∀ w : Finset V, w = {p, q, z} → 2 ≤ (w ∩ u).card →
        z ∈ u ∧ (p ∈ u ∨ q ∈ u) := by
      rintro z w rfl hw
      obtain ⟨x, hx, y, hy, hxy⟩ := one_lt_card.1 hw
      simp only [mem_inter, mem_insert, mem_singleton] at hx hy
      rcases hx with ⟨rfl | rfl | rfl, hx⟩ <;> rcases hy with ⟨rfl | rfl | rfl, hy⟩ <;>
        first
        | exact (hxy rfl).elim
        | exact (hnot ⟨by assumption, by assumption⟩).elim
        | exact ⟨by assumption, Or.inl (by assumption)⟩
        | exact ⟨by assumption, Or.inr (by assumption)⟩
    obtain ⟨hru, hor⟩ := aux r s es csu
    obtain ⟨hru', _⟩ := aux r' t et ctu
    rcases hor with hpu | hqu
    · obtain ⟨d, hd, h⟩ := fourth_face hs ht hu es et hrp hrq hrp' hrq' hrr hpq hru hru' hpu
      exact ⟨d, mem_tri.2 hd, h⟩
    · obtain ⟨d, hd, h⟩ := fourth_face hs ht hu (es.trans (insert_comm _ _ _))
        (et.trans (insert_comm _ _ _)) hrq hrp hrq' hrp' hrr hpq.symm hru hru' hqu
      exact ⟨d, mem_tri.2 hd, h⟩

/-- A cover `C` and a packing `P` with `3 |C| ≤ t(G) + 2 |P|`. -/
def Pair (G : SimpleGraph V) : Prop :=
  ∃ (C : Finset (Sym2 V)) (P : Finset (Finset V)), (∀ e ∈ C, e ∈ G.edgeSet) ∧
    (∀ t, G.IsNClique 3 t → ∃ e ∈ C, ∀ x ∈ e, x ∈ t) ∧ (∀ t ∈ P, G.IsNClique 3 t) ∧
    (∀ s ∈ P, ∀ t ∈ P, s ≠ t → (s ∩ t).card ≤ 1) ∧ 3 * C.card ≤ (tri G).card + 2 * P.card

omit [DecidableEq V] [Fintype V] in
theorem edge_in {G : SimpleGraph V} {s : Finset V} (hs : G.IsNClique 3 s) {p q : V}
    (hp : p ∈ s) (hq : q ∈ s) (hpq : p ≠ q) : s(p, q) ∈ G.edgeSet :=
  hs.isClique (by simpa using hp) (by simpa using hq) hpq

theorem pair_base {G : SimpleGraph V}
    (h2 : ∀ a b, G.Adj a b → ((tri G).filter fun t => a ∈ t ∧ b ∈ t).card ≤ 2) : Pair G := by
  obtain ⟨M, I, hM, hI, hi, hle⟩ := core _ (tri G) le_rfl (good_tri h2)
  -- one edge for every matched pair of triangles
  obtain ⟨C₁, c1, c2, c3⟩ := select (α := Sym2 (Finset V)) (β := Sym2 V)
    (fun e f => f ∈ G.edgeSet ∧ ∀ t ∈ e, ∀ x ∈ f, x ∈ t) M (by
      intro e he
      induction e using Sym2.ind with
      | _ s t =>
        have hst : (conflict V).Adj s t := (hM.1 _ he).1
        have hs := mem_tri.1 ((hM.1 _ he).2 s (Sym2.mem_mk_left s t))
        obtain ⟨p, hp, q, hq, hpq⟩ := one_lt_card.1 (conflict_adj.1 hst).2
        rw [mem_inter] at hp hq
        refine ⟨s(p, q), edge_in hs hp.1 hq.1 hpq, fun u hu x hx => ?_⟩
        rcases Sym2.mem_iff.1 hu with rfl | rfl <;> rcases Sym2.mem_iff.1 hx with rfl | rfl
        exacts [hp.1, hq.1, hp.2, hq.2])
  -- one edge for every unmatched triangle
  let U := tri G \ M.biUnion Sym2.toFinset
  obtain ⟨C₂, d1, d2, d3⟩ := select (α := Finset V) (β := Sym2 V)
    (fun t f => f ∈ G.edgeSet ∧ ∀ x ∈ f, x ∈ t) U (by
      intro t ht
      have ht := mem_tri.1 (mem_sdiff.1 ht).1
      obtain ⟨p, hp, q, hq, hpq⟩ := one_lt_card.1 (by rw [ht.card_eq]; norm_num : 1 < t.card)
      refine ⟨s(p, q), edge_in ht hp hq hpq, fun x hx => ?_⟩
      rcases Sym2.mem_iff.1 hx with rfl | rfl <;> assumption)
  have hcov : (M.biUnion Sym2.toFinset).card = 2 * M.card := by
    rw [card_biUnion, sum_congr rfl fun e he => Sym2.card_toFinset_of_not_isDiag e
      ((conflict V).not_isDiag_of_mem_edgeSet (hM.1 e he).1), sum_const, smul_eq_mul, mul_comm]
    intro e he f hf hef
    rw [Function.onFun, disjoint_left]
    intro x hxe hxf
    exact hef (hM.2 e he f hf x (Sym2.mem_toFinset.1 hxe) (Sym2.mem_toFinset.1 hxf))
  have hUc : U.card + 2 * M.card = (tri G).card := by
    rw [← hcov]
    apply card_sdiff_add_card_eq_card
    intro t ht
    obtain ⟨e, he, hte⟩ := mem_biUnion.1 ht
    exact (hM.1 e he).2 t (Sym2.mem_toFinset.1 hte)
  refine ⟨C₁ ∪ C₂, I, ?_, ?_, fun t ht => mem_tri.1 (hI ht), ?_, ?_⟩
  · intro e he
    rcases mem_union.1 he with he | he
    · obtain ⟨a, _, h⟩ := c3 e he
      exact h.1
    · obtain ⟨a, _, h⟩ := d3 e he
      exact h.1
  · intro t ht
    by_cases hU : t ∈ U
    · obtain ⟨f, hf, h⟩ := d2 t hU
      exact ⟨f, mem_union_right _ hf, h.2⟩
    · have : t ∈ M.biUnion Sym2.toFinset := by
        by_contra hn
        exact hU (mem_sdiff.2 ⟨mem_tri.2 ht, hn⟩)
      obtain ⟨e, he, hte⟩ := mem_biUnion.1 this
      obtain ⟨f, hf, h⟩ := c2 e he
      exact ⟨f, mem_union_left _ hf, h.2 t (Sym2.mem_toFinset.1 hte)⟩
  · intro s hs t ht hst
    by_contra hcon
    exact hi s hs t ht (conflict_adj.2 ⟨hst, by omega⟩)
  · have := card_union_le C₁ C₂
    omega

theorem pair_all : ∀ (n : ℕ) (G : SimpleGraph V), (tri G).card ≤ n → Pair G := by
  intro n
  induction n with
  | zero =>
    intro G hG
    refine pair_base fun a b _ => (card_filter_le _ _).trans (by omega)
  | succ n ih =>
    intro G hG
    by_cases h : ∀ a b, G.Adj a b → ((tri G).filter fun t => a ∈ t ∧ b ∈ t).card ≤ 2
    · exact pair_base h
    push Not at h
    obtain ⟨a, b, hab, h3⟩ := h
    have hsub : ∀ t, (G.deleteEdges {s(a, b)}).IsNClique 3 t ↔
        G.IsNClique 3 t ∧ ¬ (a ∈ t ∧ b ∈ t) := by
      intro t
      constructor
      · intro ht
        refine ⟨ht.mono (G.deleteEdges_le _), fun ⟨h1, h2⟩ => ?_⟩
        have := ht.isClique (by simpa using h1) (by simpa using h2) hab.ne
        rw [SimpleGraph.deleteEdges_adj] at this
        exact this.2 rfl
      · rintro ⟨ht, hn⟩
        refine ⟨fun x hx y hy hxy => ?_, ht.card_eq⟩
        rw [SimpleGraph.deleteEdges_adj]
        refine ⟨ht.isClique hx hy hxy, fun he => hn ?_⟩
        rw [Set.mem_singleton_iff, Sym2.eq_iff] at he
        rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        exacts [⟨hx, hy⟩, ⟨hy, hx⟩]
    have hcard : (tri (G.deleteEdges {s(a, b)})).card +
        ((tri G).filter fun t => a ∈ t ∧ b ∈ t).card = (tri G).card := by
      rw [← card_filter_add_card_filter_not (s := tri G) (fun t => a ∈ t ∧ b ∈ t), add_comm]
      congr 2
      ext t
      rw [mem_tri, hsub, mem_filter, mem_tri]
    obtain ⟨C, P, h1, h2, h4, h5, h6⟩ := ih (G.deleteEdges {s(a, b)}) (by omega)
    refine ⟨insert s(a, b) C, P, ?_, ?_, fun t ht => ((hsub t).1 (h4 t ht)).1, h5, ?_⟩
    · intro e he
      rcases mem_insert.1 he with rfl | he
      · exact hab
      · exact SimpleGraph.edgeSet_mono (G.deleteEdges_le _) (h1 e he)
    · intro t ht
      by_cases hm : a ∈ t ∧ b ∈ t
      · refine ⟨_, mem_insert_self _ _, fun x hx => ?_⟩
        rcases Sym2.mem_iff.1 hx with rfl | rfl
        exacts [hm.1, hm.2]
      · obtain ⟨e, he, h⟩ := h2 t ((hsub t).2 ⟨ht, hm⟩)
        exact ⟨e, mem_insert_of_mem he, h⟩
    · have := card_insert_le s(a, b) C
      omega

end Graph

section Numbers

variable {V : Type*}

theorem cover_le {G : SimpleGraph V} {C : Set (Sym2 V)} (h : IsTriangleCover G C) :
    triangleCoverNumber G ≤ C.ncard :=
  Nat.sInf_le ⟨C, h, rfl⟩

theorem exists_cover (G : SimpleGraph V) :
    ∃ C, IsTriangleCover G C ∧ C.ncard = triangleCoverNumber G := by
  refine Nat.sInf_mem (s := {n | ∃ C : Set (Sym2 V), IsTriangleCover G C ∧ C.ncard = n})
    ⟨_, G.edgeSet, ⟨subset_rfl, fun t ht => ?_⟩, rfl⟩
  obtain ⟨p, hp, q, hq, hpq⟩ := one_lt_card.1 (by rw [ht.card_eq]; norm_num : 1 < t.card)
  refine ⟨s(p, q), ht.isClique (by simpa using hp) (by simpa using hq) hpq, fun x hx => ?_⟩
  rcases Sym2.mem_iff.1 hx with rfl | rfl <;> assumption

variable [Finite V]

theorem finite_finset : Finite (Finset V) := by
  have := Fintype.ofFinite V
  infer_instance

theorem packing_bdd (G : SimpleGraph V) :
    BddAbove {n | ∃ T : Set (Finset V), IsTrianglePacking G T ∧ T.ncard = n} := by
  have := finite_finset (V := V)
  refine ⟨Nat.card (Finset V), ?_⟩
  rintro n ⟨T, _, rfl⟩
  exact Set.ncard_le_card T

theorem packing_le {G : SimpleGraph V} {T : Set (Finset V)} (h : IsTrianglePacking G T) :
    T.ncard ≤ trianglePackingNumber G :=
  le_csSup (packing_bdd G) ⟨T, h, rfl⟩

theorem exists_packing (G : SimpleGraph V) :
    ∃ T, IsTrianglePacking G T ∧ T.ncard = trianglePackingNumber G :=
  Nat.sSup_mem (s := {n | ∃ T : Set (Finset V), IsTrianglePacking G T ∧ T.ncard = n})
    ⟨0, ∅, ⟨by simp, by simp⟩, by simp⟩ (packing_bdd G)

/-- **Main inequality.** `3 τ(G) ≤ t(G) + 2 ν(G)` for every finite simple graph. -/
theorem three_mul_cover_le (G : SimpleGraph V) :
    3 * triangleCoverNumber G ≤ triangleCount G + 2 * trianglePackingNumber G := by
  classical
  have := Fintype.ofFinite V
  obtain ⟨C, P, h1, h2, h3, h4, h5⟩ := pair_all _ G le_rfl
  have hC : triangleCoverNumber G ≤ C.card := by
    rw [← Set.ncard_coe_finset C]
    exact cover_le ⟨fun e he => h1 e he, fun t ht => h2 t ht⟩
  have hP : P.card ≤ trianglePackingNumber G := by
    rw [← Set.ncard_coe_finset P]
    refine packing_le ⟨fun t ht => h3 t ht, fun s hs t ht hst => ?_⟩
    rw [← coe_inter, Set.ncard_coe_finset]
    exact h4 s hs t ht hst
  have hT : (tri G).card = triangleCount G := by
    rw [triangleCount, ← Set.ncard_coe_finset]
    congr 1
    ext t
    simp
  omega

/-- **Tuza's conjecture holds for every graph with `t(G) ≤ 4 ν(G)`.** -/
theorem tuza_of_triangleCount_le (G : SimpleGraph V)
    (h : triangleCount G ≤ 4 * trianglePackingNumber G) :
    triangleCoverNumber G ≤ 2 * trianglePackingNumber G := by
  have := three_mul_cover_le G
  omega

/-- Below the threshold the inequality is strict: a graph with `τ(G) ≥ 2 ν(G)` has at least
`4 ν(G)` triangles. -/
theorem four_mul_packing_le_of_extremal (G : SimpleGraph V)
    (h : 2 * trianglePackingNumber G ≤ triangleCoverNumber G) :
    4 * trianglePackingNumber G ≤ triangleCount G := by
  have := three_mul_cover_le G
  omega

end Numbers

section Sharpness

open SimpleGraph (IsNClique)

/-- The statement of Tuza's conjecture. -/
def TuzaConjecture : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
    triangleCoverNumber G ≤ 2 * trianglePackingNumber G

section Sum

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

theorem clique_map_inl {s : Finset V} :
    (G ⊕g H).IsNClique 3 (s.map .inl) ↔ G.IsNClique 3 s := by
  simp [SimpleGraph.isNClique_iff, SimpleGraph.isClique_iff, Set.Pairwise]

theorem clique_map_inr {s : Finset W} :
    (G ⊕g H).IsNClique 3 (s.map .inr) ↔ H.IsNClique 3 s := by
  simp [SimpleGraph.isNClique_iff, SimpleGraph.isClique_iff, Set.Pairwise]

theorem clique_sum {t : Finset (V ⊕ W)} (ht : (G ⊕g H).IsNClique 3 t) :
    (∃ s, G.IsNClique 3 s ∧ s.map .inl = t) ∨ ∃ s, H.IsNClique 3 s ∧ s.map .inr = t := by
  classical
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := SimpleGraph.is3Clique_iff.1 ht
  rcases a with a | a <;> rcases b with b | b <;> rcases c with c | c <;>
    simp only [SimpleGraph.sum_adj] at hab hac hbc
  · exact Or.inl ⟨{a, b, c}, SimpleGraph.is3Clique_triple_iff.2 ⟨hab, hac, hbc⟩, by simp⟩
  · exact Or.inr ⟨{a, b, c}, SimpleGraph.is3Clique_triple_iff.2 ⟨hab, hac, hbc⟩, by simp⟩

theorem inl_ne_inr {s : Finset V} {t : Finset W} (hs : s.Nonempty) :
    (s.map .inl : Finset (V ⊕ W)) ≠ t.map .inr := by
  intro h
  obtain ⟨x, hx⟩ := hs
  have : (Sum.inl x : V ⊕ W) ∈ t.map .inr := h ▸ mem_map.2 ⟨x, hx, rfl⟩
  simp at this

theorem clique_nonempty {s : Finset V} (hs : G.IsNClique 3 s) : s.Nonempty :=
  card_pos.1 (by rw [hs.card_eq]; norm_num)

theorem inter_map (f : V ↪ W) (s t : Finset V) :
    ((s.map f : Set W) ∩ (t.map f : Set W)).ncard = ((s : Set V) ∩ (t : Set V)).ncard := by
  rw [coe_map, coe_map, ← Set.image_inter f.injective, Set.ncard_image_of_injective _ f.injective]

theorem every_sum (hG : EveryEdgeInTriangle G) (hH : EveryEdgeInTriangle H) :
    EveryEdgeInTriangle (G ⊕g H) := by
  rintro (a | a) (b | b) hab
  · obtain ⟨t, ht, h1, h2⟩ := hG a b (by simpa using hab)
    exact ⟨t.map .inl, clique_map_inl.2 ht, by simpa using h1, by simpa using h2⟩
  · simp at hab
  · simp at hab
  · obtain ⟨t, ht, h1, h2⟩ := hH a b (by simpa using hab)
    exact ⟨t.map .inr, clique_map_inr.2 ht, by simpa using h1, by simpa using h2⟩

variable [Finite V] [Finite W]

/-- `t` is additive under disjoint unions. -/
theorem triangleCount_sum : triangleCount (G ⊕g H) = triangleCount G + triangleCount H := by
  have := finite_finset (V := V)
  have := finite_finset (V := W)
  have : {t : Finset (V ⊕ W) | (G ⊕g H).IsNClique 3 t} =
      (fun s : Finset V => s.map .inl) '' {s | G.IsNClique 3 s} ∪
        (fun s : Finset W => s.map .inr) '' {s | H.IsNClique 3 s} := by
    ext t
    constructor
    · exact fun ht => clique_sum ht
    · rintro (⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩)
      exacts [clique_map_inl.2 hs, clique_map_inr.2 hs]
  rw [triangleCount, this, Set.ncard_union_eq, Set.ncard_image_of_injective _ (map_injective _),
    Set.ncard_image_of_injective _ (map_injective _), triangleCount, triangleCount]
  rw [Set.disjoint_left]
  rintro _ ⟨s, hs, rfl⟩ ⟨t, _, h⟩
  exact inl_ne_inr (clique_nonempty hs) h.symm

/-- `ν` is additive under disjoint unions. -/
theorem packing_sum :
    trianglePackingNumber (G ⊕g H) = trianglePackingNumber G + trianglePackingNumber H := by
  have := finite_finset (V := V)
  have := finite_finset (V := W)
  have := finite_finset (V := V ⊕ W)
  apply le_antisymm
  · obtain ⟨T, hT, hc⟩ := exists_packing (G ⊕g H)
    have h1 : IsTrianglePacking G {s : Finset V | s.map .inl ∈ T} :=
      ⟨fun s hs => clique_map_inl.1 (hT.1 _ hs), fun s hs t ht hst => by
        rw [← inter_map (.inl : V ↪ V ⊕ W)]
        exact hT.2 _ hs _ ht fun h => hst (map_injective _ h)⟩
    have h2 : IsTrianglePacking H {s : Finset W | s.map .inr ∈ T} :=
      ⟨fun s hs => clique_map_inr.1 (hT.1 _ hs), fun s hs t ht hst => by
        rw [← inter_map (.inr : W ↪ V ⊕ W)]
        exact hT.2 _ hs _ ht fun h => hst (map_injective _ h)⟩
    have hsub : T ⊆ (fun s : Finset V => s.map .inl) '' {s : Finset V | s.map .inl ∈ T} ∪
        (fun s : Finset W => s.map .inr) '' {s : Finset W | s.map .inr ∈ T} := by
      intro t ht
      rcases clique_sum (hT.1 t ht) with ⟨s, _, rfl⟩ | ⟨s, _, rfl⟩
      exacts [Or.inl ⟨s, ht, rfl⟩, Or.inr ⟨s, ht, rfl⟩]
    have h3 := Set.ncard_le_ncard hsub
    have h4 := Set.ncard_union_le ((fun s : Finset V => s.map .inl) '' {s : Finset V | s.map .inl ∈ T})
      ((fun s : Finset W => s.map .inr) '' {s : Finset W | s.map .inr ∈ T})
    rw [Set.ncard_image_of_injective _ (map_injective _),
      Set.ncard_image_of_injective _ (map_injective _)] at h4
    have := packing_le h1
    have := packing_le h2
    omega
  · obtain ⟨P, hP, cP⟩ := exists_packing G
    obtain ⟨Q, hQ, cQ⟩ := exists_packing H
    have hdis : Disjoint ((fun s : Finset V => s.map .inl) '' P : Set (Finset (V ⊕ W)))
        ((fun s : Finset W => s.map .inr) '' Q) := by
      rw [Set.disjoint_left]
      rintro _ ⟨s, hs, rfl⟩ ⟨t, _, h⟩
      exact inl_ne_inr (clique_nonempty (hP.1 s hs)) h.symm
    have hpack : IsTrianglePacking (G ⊕g H)
        ((fun s : Finset V => s.map .inl) '' P ∪ (fun s : Finset W => s.map .inr) '' Q) := by
      have hmix : ∀ (s : Finset V) (t : Finset W), ((s.map .inl : Finset (V ⊕ W)) : Set (V ⊕ W)) ∩
          ((t.map .inr : Finset (V ⊕ W)) : Set (V ⊕ W)) = ∅ := by
        intro s t
        ext x
        rcases x with x | x <;> simp
      refine ⟨?_, ?_⟩
      · rintro _ (⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩)
        exacts [clique_map_inl.2 (hP.1 s hs), clique_map_inr.2 (hQ.1 s hs)]
      · rintro _ (⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩) _ (⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩) hst
        · rw [inter_map]
          exact hP.2 s hs t ht fun h => hst (by rw [h])
        · rw [hmix, Set.ncard_empty]
          exact zero_le_one
        · rw [Set.inter_comm, hmix, Set.ncard_empty]
          exact zero_le_one
        · rw [inter_map]
          exact hQ.2 s hs t ht fun h => hst (by rw [h])
    have := packing_le hpack
    rw [Set.ncard_union_eq hdis, Set.ncard_image_of_injective _ (map_injective _),
      Set.ncard_image_of_injective _ (map_injective _)] at this
    omega

omit [Finite V] [Finite W] in
theorem edge_images_disjoint {A : Set (Sym2 V)} {B : Set (Sym2 W)} :
    Disjoint (Sym2.map Sum.inl '' A : Set (Sym2 (V ⊕ W))) (Sym2.map Sum.inr '' B) := by
  rw [Set.disjoint_left]
  rintro _ ⟨e, _, rfl⟩ ⟨f, _, h⟩
  induction e using Sym2.ind with
  | _ a b =>
    induction f using Sym2.ind with
    | _ c d => simp [Sym2.map_mk] at h

/-- `τ` is superadditive (in fact additive) under disjoint unions. -/
theorem cover_sum :
    triangleCoverNumber G + triangleCoverNumber H ≤ triangleCoverNumber (G ⊕g H) := by
  obtain ⟨C, hC, hc⟩ := exists_cover (G ⊕g H)
  have h1 : IsTriangleCover G {e | e.map Sum.inl ∈ C} := by
    refine ⟨fun e he => ?_, fun t ht => ?_⟩
    · have := hC.1 he
      induction e using Sym2.ind with
      | _ a b => simpa [Sym2.map_mk] using this
    · obtain ⟨e, he, h⟩ := hC.2 _ (clique_map_inl.2 ht)
      induction e using Sym2.ind with
      | _ a b =>
        have ha := h a (Sym2.mem_mk_left a b)
        have hb := h b (Sym2.mem_mk_right a b)
        rw [mem_map] at ha hb
        obtain ⟨a, ha, rfl⟩ := ha
        obtain ⟨b, hb, rfl⟩ := hb
        refine ⟨s(a, b), he, fun x hx => ?_⟩
        rcases Sym2.mem_iff.1 hx with rfl | rfl <;> assumption
  have h2 : IsTriangleCover H {e | e.map Sum.inr ∈ C} := by
    refine ⟨fun e he => ?_, fun t ht => ?_⟩
    · have := hC.1 he
      induction e using Sym2.ind with
      | _ a b => simpa [Sym2.map_mk] using this
    · obtain ⟨e, he, h⟩ := hC.2 _ (clique_map_inr.2 ht)
      induction e using Sym2.ind with
      | _ a b =>
        have ha := h a (Sym2.mem_mk_left a b)
        have hb := h b (Sym2.mem_mk_right a b)
        rw [mem_map] at ha hb
        obtain ⟨a, ha, rfl⟩ := ha
        obtain ⟨b, hb, rfl⟩ := hb
        refine ⟨s(a, b), he, fun x hx => ?_⟩
        rcases Sym2.mem_iff.1 hx with rfl | rfl <;> assumption
  have hsub : Sym2.map Sum.inl '' {e : Sym2 V | e.map Sum.inl ∈ C} ∪
      Sym2.map Sum.inr '' {e : Sym2 W | e.map Sum.inr ∈ C} ⊆ C := by
    rintro _ (⟨e, he, rfl⟩ | ⟨e, he, rfl⟩) <;> exact he
  have h3 := Set.ncard_le_ncard hsub
  rw [Set.ncard_union_eq edge_images_disjoint,
    Set.ncard_image_of_injective _ (Sym2.map.injective Sum.inl_injective),
    Set.ncard_image_of_injective _ (Sym2.map.injective Sum.inr_injective)] at h3
  have := cover_le h1
  have := cover_le h2
  omega

/-- The number of edges is superadditive (in fact additive) under disjoint unions. -/
theorem edges_sum : G.edgeSet.ncard + H.edgeSet.ncard ≤ (G ⊕g H).edgeSet.ncard := by
  have hsub : Sym2.map Sum.inl '' G.edgeSet ∪ Sym2.map Sum.inr '' H.edgeSet ⊆
      (G ⊕g H).edgeSet := by
    rintro _ (⟨e, he, rfl⟩ | ⟨e, he, rfl⟩) <;> induction e using Sym2.ind with
      | _ a b => simpa [Sym2.map_mk] using he
  have h3 := Set.ncard_le_ncard hsub
  rwa [Set.ncard_union_eq edge_images_disjoint,
    Set.ncard_image_of_injective _ (Sym2.map.injective Sum.inl_injective),
    Set.ncard_image_of_injective _ (Sym2.map.injective Sum.inr_injective)] at h3

end Sum

/-- Deleting the edges that lie in no triangle changes neither `τ` nor `ν`. -/
theorem exists_every {V : Type} [Fintype V] (G : SimpleGraph V) :
    ∃ G' : SimpleGraph V, EveryEdgeInTriangle G' ∧
      triangleCoverNumber G ≤ triangleCoverNumber G' ∧
      trianglePackingNumber G' ≤ trianglePackingNumber G := by
  let G' : SimpleGraph V :=
    { Adj := fun a b => G.Adj a b ∧ ∃ t : Finset V, G.IsNClique 3 t ∧ a ∈ t ∧ b ∈ t
      symm := ⟨fun a b ⟨h, t, ht, h1, h2⟩ => ⟨h.symm, t, ht, h2, h1⟩⟩
      loopless := ⟨fun a h => h.1.ne rfl⟩ }
  have hle : G' ≤ G := fun a b h => h.1
  have hcl : ∀ t : Finset V, G.IsNClique 3 t → G'.IsNClique 3 t := fun t ht =>
    ⟨fun a ha b hb hab => ⟨ht.isClique ha hb hab, t, ht, by simpa using ha, by simpa using hb⟩,
      ht.card_eq⟩
  refine ⟨G', fun a b ⟨_, t, ht, h1, h2⟩ => ⟨t, hcl t ht, h1, h2⟩, ?_, ?_⟩
  · obtain ⟨C, hC, hc⟩ := exists_cover G'
    rw [← hc]
    exact cover_le ⟨hC.1.trans (SimpleGraph.edgeSet_mono hle), fun t ht => hC.2 t (hcl t ht)⟩
  · obtain ⟨T, hT, hc⟩ := exists_packing G'
    rw [← hc]
    exact packing_le ⟨fun t ht => (hT.1 t ht).mono hle, hT.2⟩

section K4

theorem top_clique {t : Finset (Fin 4)} :
    (⊤ : SimpleGraph (Fin 4)).IsNClique 3 t ↔ t.card = 3 :=
  ⟨fun h => h.card_eq, fun h => ⟨fun _ _ _ _ hab => hab, h⟩⟩

theorem k4_every : EveryEdgeInTriangle (⊤ : SimpleGraph (Fin 4)) := by
  intro a b _
  have : ∀ a b : Fin 4, ∃ t : Finset (Fin 4), t.card = 3 ∧ a ∈ t ∧ b ∈ t := by decide
  obtain ⟨t, h1, h2⟩ := this a b
  exact ⟨t, top_clique.2 h1, h2⟩

theorem k4_count : triangleCount (⊤ : SimpleGraph (Fin 4)) = 4 := by
  have : {t : Finset (Fin 4) | (⊤ : SimpleGraph (Fin 4)).IsNClique 3 t} =
      ((univ : Finset (Fin 4)).powersetCard 3 : Set (Finset (Fin 4))) := by
    ext t
    simp [top_clique]
  rw [triangleCount, this, Set.ncard_coe_finset]
  decide

theorem k4_packing : trianglePackingNumber (⊤ : SimpleGraph (Fin 4)) = 1 := by
  apply le_antisymm
  · obtain ⟨T, hT, hc⟩ := exists_packing (⊤ : SimpleGraph (Fin 4))
    rw [← hc, Set.ncard_le_one_iff]
    intro s t hs ht
    by_contra hst
    have h1 := hT.2 s hs t ht hst
    rw [← coe_inter, Set.ncard_coe_finset] at h1
    have h2 := card_union_add_card_inter s t
    have h3 : (s ∪ t).card ≤ 4 := (card_le_univ _).trans_eq (Fintype.card_fin 4)
    rw [(hT.1 s hs).card_eq, (hT.1 t ht).card_eq] at h2
    omega
  · have : IsTrianglePacking (⊤ : SimpleGraph (Fin 4)) {{0, 1, 2}} := by
      refine ⟨fun t ht => ?_, fun s hs t ht hst => (hst (hs.trans ht.symm)).elim⟩
      rw [Set.mem_singleton_iff.1 ht, top_clique]
      decide
    simpa using packing_le this

theorem k4_cover : 2 ≤ triangleCoverNumber (⊤ : SimpleGraph (Fin 4)) := by
  obtain ⟨C, hC, hc⟩ := exists_cover (⊤ : SimpleGraph (Fin 4))
  rw [← hc]
  by_contra hlt
  obtain ⟨e, he, _⟩ := hC.2 {0, 1, 2} (top_clique.2 (by decide))
  have key : ∀ e : Sym2 (Fin 4), ∃ t : Finset (Fin 4), t.card = 3 ∧ ¬ ∀ x ∈ e, x ∈ t := by decide
  obtain ⟨t, h3, hn⟩ := key e
  obtain ⟨f, hf, h⟩ := hC.2 t (top_clique.2 h3)
  have : e = f := (Set.ncard_le_one_iff (s := C)).1 (by omega) he hf
  exact hn (this ▸ h)

/-- Disjoint unions of `m` copies of `K₄`. -/
theorem k4_copies (m : ℕ) : ∃ (W : Type) (_ : Fintype W) (K : SimpleGraph W),
    EveryEdgeInTriangle K ∧ triangleCount K = 4 * m ∧ trianglePackingNumber K = m ∧
      2 * m ≤ triangleCoverNumber K := by
  induction m with
  | zero =>
    have hno : ∀ t : Finset (Fin 0), ¬ (⊥ : SimpleGraph (Fin 0)).IsNClique 3 t := fun t ht => by
      have := ht.card_eq
      rw [t.eq_empty_of_isEmpty] at this
      simp at this
    refine ⟨Fin 0, inferInstance, ⊥, fun a => a.elim0, ?_, ?_, by simp⟩
    · simp [triangleCount, hno]
    · obtain ⟨T, hT, hc⟩ := exists_packing (⊥ : SimpleGraph (Fin 0))
      have : T = ∅ := Set.eq_empty_of_forall_notMem fun t ht => hno t (hT.1 t ht)
      rw [← hc, this, Set.ncard_empty]
  | succ m ih =>
    obtain ⟨W, _, K, h1, h2, h3, h4⟩ := ih
    refine ⟨W ⊕ Fin 4, inferInstance, K ⊕g ⊤, every_sum h1 k4_every, ?_, ?_, ?_⟩
    · rw [triangleCount_sum, k4_count, h2]
      ring
    · rw [packing_sum, k4_packing, h3]
    · have := cover_sum (G := K) (H := (⊤ : SimpleGraph (Fin 4)))
      have := k4_cover
      omega

end K4

/-- **The constant `4` cannot be raised without proving Tuza's conjecture.**  If for some `c > 4`
the bound `τ ≤ 2ν` holds for all graphs with every edge in a triangle and `t ≤ c ν`, then Tuza's
conjecture holds for every graph. -/
theorem tuza_of_threshold_gt_four {c : ℝ} (hc : 4 < c)
    (h : ∀ (V : Type) [Fintype V] (G : SimpleGraph V), EveryEdgeInTriangle G →
      (triangleCount G : ℝ) ≤ c * trianglePackingNumber G →
      triangleCoverNumber G ≤ 2 * trianglePackingNumber G) : TuzaConjecture := by
  intro V _ G₀
  obtain ⟨G, hG, hτ, hν⟩ := exists_every G₀
  obtain ⟨m, hm⟩ := exists_nat_ge ((triangleCount G : ℝ) / (c - 4))
  obtain ⟨W, _, K, h1, h2, h3, h4⟩ := k4_copies m
  have key := h (V ⊕ W) (G ⊕g K) (every_sum hG h1) (by
    rw [triangleCount_sum, packing_sum, h2, h3]
    rw [div_le_iff₀ (by linarith)] at hm
    push_cast
    have : 0 ≤ c * (trianglePackingNumber G : ℝ) := by positivity
    linarith)
  have := cover_sum (G := G) (H := K)
  rw [packing_sum, h3] at key
  omega

section Book

/-- The book with `m` pages: `m` triangles through a common edge. -/
def book (m : ℕ) : SimpleGraph (Fin m ⊕ Bool) where
  Adj x y := x ≠ y ∧ (x.isRight ∨ y.isRight)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- The `i`-th page. -/
def page {m : ℕ} (i : Fin m) : Finset (Fin m ⊕ Bool) := {.inl i, .inr true, .inr false}

theorem book_clique {m : ℕ} {t : Finset (Fin m ⊕ Bool)} :
    (book m).IsNClique 3 t ↔ ∃ i, page i = t := by
  constructor
  · intro ht
    have hc := ht.card_eq
    have hex : ∃ i, Sum.inl i ∈ t := by
      by_contra hno
      have hsub : t ⊆ {.inr true, .inr false} := by
        rintro (i | b) hx
        · exact (hno ⟨i, hx⟩).elim
        · cases b <;> simp
      have := card_le_card hsub
      have h2 : ({.inr true, .inr false} : Finset (Fin m ⊕ Bool)).card = 2 := by simp
      omega
    obtain ⟨i, hi⟩ := hex
    have hsub : t ⊆ page i := by
      rintro (j | b) hx
      · by_cases hij : (Sum.inl j : Fin m ⊕ Bool) = .inl i
        · simp [page, hij]
        · have := (ht.isClique (by simpa using hx) (by simpa using hi) hij).2
          simp at this
      · cases b <;> simp [page]
    refine ⟨i, (eq_of_subset_of_card_le hsub ?_).symm⟩
    rw [hc]
    exact card_le_three
  · rintro ⟨i, rfl⟩
    rw [page, SimpleGraph.is3Clique_triple_iff]
    simp [book]

theorem page_injective {m : ℕ} : Function.Injective (page (m := m)) := by
  intro i j h
  have : (Sum.inl i : Fin m ⊕ Bool) ∈ page j := h ▸ (by simp [page])
  simpa [page] using this

theorem book_count (m : ℕ) : triangleCount (book m) = m := by
  have : {t : Finset (Fin m ⊕ Bool) | (book m).IsNClique 3 t} = page '' Set.univ := by
    ext t
    simp [book_clique]
  rw [triangleCount, this, Set.ncard_image_of_injective _ page_injective, Set.ncard_univ,
    Nat.card_eq_fintype_card, Fintype.card_fin]

theorem book_packing (m : ℕ) : trianglePackingNumber (book m) ≤ 1 := by
  obtain ⟨T, hT, hc⟩ := exists_packing (book m)
  rw [← hc, Set.ncard_le_one_iff]
  intro s t hs ht
  by_contra hst
  have h1 := hT.2 s hs t ht hst
  obtain ⟨i, rfl⟩ := book_clique.1 (hT.1 s hs)
  obtain ⟨j, rfl⟩ := book_clique.1 (hT.1 t ht)
  rw [← coe_inter, Set.ncard_coe_finset] at h1
  have := two_le_inter (s := page i) (t := page j) (p := .inr true) (q := .inr false) (by simp)
    (by simp [page]) (by simp [page]) (by simp [page]) (by simp [page])
  omega

theorem book_cover {m : ℕ} (hm : 0 < m) : 1 ≤ triangleCoverNumber (book m) := by
  obtain ⟨C, hC, hc⟩ := exists_cover (book m)
  obtain ⟨e, he, _⟩ := hC.2 _ (book_clique.2 ⟨⟨0, hm⟩, rfl⟩)
  rw [← hc]
  exact (Set.ncard_pos (Set.toFinite C)).2 ⟨e, he⟩

theorem book_every {m : ℕ} (hm : 0 < m) : EveryEdgeInTriangle (book m) := by
  have hp : ∀ (i : Fin m) (b : Bool), (Sum.inr b : Fin m ⊕ Bool) ∈ page i := by
    intro i b
    cases b <;> simp [page]
  rintro (i | b) (j | b') hab
  · simp [book] at hab
  · exact ⟨page i, book_clique.2 ⟨i, rfl⟩, by simp [page], hp i b'⟩
  · exact ⟨page j, book_clique.2 ⟨j, rfl⟩, hp j b, by simp [page]⟩
  · exact ⟨page ⟨0, hm⟩, book_clique.2 ⟨_, rfl⟩, hp _ b, hp _ b'⟩

theorem book_edges (m : ℕ) : 2 * m ≤ (book m).edgeSet.ncard := by
  let f : Fin m × Bool → Sym2 (Fin m ⊕ Bool) := fun p => s(.inl p.1, .inr p.2)
  have hf : Function.Injective f := by
    rintro ⟨i, b⟩ ⟨j, b'⟩ h
    simpa [f] using h
  have hsub : f '' Set.univ ⊆ (book m).edgeSet := by
    rintro _ ⟨⟨i, b⟩, _, rfl⟩
    simp [f, book]
  have := Set.ncard_le_ncard hsub
  rw [Set.ncard_image_of_injective _ hf, Set.ncard_univ, Nat.card_eq_fintype_card,
    Fintype.card_prod, Fintype.card_fin, Fintype.card_bool] at this
  omega

end Book

/-- **The constant `2` in the edge-count condition `|E| ≥ 2 t` cannot be lowered without proving
Tuza's conjecture.**  If for some `c < 2` the bound `τ ≤ 2ν` holds for all graphs with every edge
in a triangle and `c t ≤ |E|`, then Tuza's conjecture holds for every graph. -/
theorem tuza_of_edge_threshold_lt_two {c : ℝ} (hc : c < 2)
    (h : ∀ (V : Type) [Fintype V] (G : SimpleGraph V), EveryEdgeInTriangle G →
      c * triangleCount G ≤ G.edgeSet.ncard →
      triangleCoverNumber G ≤ 2 * trianglePackingNumber G) : TuzaConjecture := by
  intro V _ G₀
  obtain ⟨G, hG, hτ, hν⟩ := exists_every G₀
  obtain ⟨m, hm⟩ := exists_nat_ge (c * (2 * triangleCount G) / (2 - c))
  have key := h ((V ⊕ V) ⊕ (Fin (m + 1) ⊕ Bool)) ((G ⊕g G) ⊕g book (m + 1))
    (every_sum (every_sum hG hG) (book_every m.succ_pos)) (by
      have h1 := edges_sum (G := G ⊕g G) (H := book (m + 1))
      have h2 : ((2 * (m + 1) : ℕ) : ℝ) ≤ ((G ⊕g G) ⊕g book (m + 1)).edgeSet.ncard := by
        have := book_edges (m + 1)
        exact_mod_cast by omega
      refine le_trans ?_ h2
      rw [triangleCount_sum, triangleCount_sum, book_count]
      rw [div_le_iff₀ (by linarith)] at hm
      push_cast
      linarith)
  have h1 := cover_sum (G := G ⊕g G) (H := book (m + 1))
  have h2 := cover_sum (G := G) (H := G)
  have h3 : 1 ≤ triangleCoverNumber (book (m + 1)) := book_cover m.succ_pos
  have h4 := book_packing (m + 1)
  rw [packing_sum, packing_sum] at key
  omega

/-- **Exact status of the triangle-count condition.**  The condition `t ≤ 4 ν` implies
`τ ≤ 2ν`, and for every `c > 4` the condition `t ≤ c ν` implies `τ ≤ 2ν` for all graphs if and
only if Tuza's conjecture is true. -/
theorem triangle_threshold :
    (∀ (V : Type) [Fintype V] (G : SimpleGraph V),
      triangleCount G ≤ 4 * trianglePackingNumber G →
      triangleCoverNumber G ≤ 2 * trianglePackingNumber G) ∧
    ∀ c : ℝ, 4 < c →
      ((∀ (V : Type) [Fintype V] (G : SimpleGraph V),
        (triangleCount G : ℝ) ≤ c * trianglePackingNumber G →
        triangleCoverNumber G ≤ 2 * trianglePackingNumber G) ↔ TuzaConjecture) :=
  ⟨fun _ _ G => tuza_of_triangleCount_le G, fun _ hc =>
    ⟨fun h => tuza_of_threshold_gt_four hc fun V _ G _ => h V G, fun h V _ G _ => h V G⟩⟩

/-- The main inequality is an equality for `K₄`. -/
theorem three_mul_cover_eq_k4 :
    3 * triangleCoverNumber (⊤ : SimpleGraph (Fin 4)) =
      triangleCount (⊤ : SimpleGraph (Fin 4)) +
        2 * trianglePackingNumber (⊤ : SimpleGraph (Fin 4)) := by
  have h1 := three_mul_cover_le (⊤ : SimpleGraph (Fin 4))
  have h2 := k4_cover
  rw [k4_count, k4_packing] at h1 ⊢
  omega

end Sharpness

end F5TuzaClaude

#print axioms F5TuzaClaude.three_mul_cover_le
#print axioms F5TuzaClaude.tuza_of_triangleCount_le
#print axioms F5TuzaClaude.four_mul_packing_le_of_extremal
#print axioms F5TuzaClaude.three_mul_cover_eq_k4
#print axioms F5TuzaClaude.tuza_of_threshold_gt_four
#print axioms F5TuzaClaude.triangle_threshold
#print axioms F5TuzaClaude.tuza_of_edge_threshold_lt_two
#print axioms F5TuzaClaude.core
#print axioms F5TuzaClaude.exchange
