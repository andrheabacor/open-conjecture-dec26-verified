import Mathlib.Combinatorics.SimpleGraph.Circulant
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Rat.Floor
import Mathlib.Data.Multiset.Bind
import Mathlib.Data.Nat.Cast.Order.Field
import Mathlib.Order.Interval.Set.OrdConnected
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fin.VecNotation
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Data.Set.Finite.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Gallai's path decomposition bound for sign-alternating bipartite graphs

Partial results on Erdős problem 583 (the conjecture itself stays open). A finite bipartite graph on
`n` vertices decomposes into at most `⌊n/2⌋` paths whenever its vertices can be put on two lines and
its edges given signs so that signs alternate along every row and column of the biadjacency matrix.
This covers graphs with odd gaps, biconvex graphs, incidence graphs of laminar set families, blow-ups
of forests with arbitrary part sizes and blow-ups of even cycles with odd part sizes, and the class is
closed under gluing at a vertex and under odd blow-ups.
The insertion argument below is copied from our earlier file `E5Erdos583Claude.lean`.
-/

namespace SimpleGraph

/-- Verbatim from `FormalConjecturesForMathlib/Combinatorics/SimpleGraph/Decomposition.lean`. -/
def IsDecomposition {V : Type*} (G : SimpleGraph V) (D : Finset G.Subgraph) : Prop :=
  Set.PairwiseDisjoint (D : Set G.Subgraph) (fun H ↦ H.edgeSet) ∧
  (⋃ H ∈ D, H.edgeSet) = G.edgeSet

end SimpleGraph

open SimpleGraph

namespace Dec26.PmL1

/-- Verbatim from `FormalConjectures/ErdosProblems/583.lean`. -/
def IsPathSubgraph {V : Type*} {G : SimpleGraph V} (H : G.Subgraph) : Prop :=
  ∃ (u v : V) (p : G.Walk u v), p.IsPath ∧ H = p.toSubgraph

variable {V : Type*}

/-- `G` has an edge partition into at most `k` paths, in the exact form used by `erdos_583`. -/
def HasPathDecomp (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∃ D : Finset G.Subgraph, (∀ H ∈ D, IsPathSubgraph H) ∧ IsDecomposition G D ∧ D.card ≤ k

/-! ### The insertion argument -/

/-- A nontrivial walk with strictly increasing labels, together with its top edge at `dst`. -/
structure IncWalk (G : SimpleGraph V) (lam : Sym2 V → ℕ) where
  src : V
  dst : V
  walk : G.Walk src dst
  inc : (walk.edges.map lam).Pairwise (· < ·)
  last : ∃ x, s(x, dst) ∈ walk.edges ∧ ∀ e ∈ walk.edges, lam e ≤ lam s(x, dst)

open Classical in
/-- Number of `w` with `s(v, w) ∈ F` and `P v w`. -/
noncomputable def cnt [Fintype V] (F : Finset (Sym2 V)) (P : V → V → Prop) (v : V) : ℕ :=
  (Finset.univ.filter fun w => s(v, w) ∈ F ∧ P v w).card

open Classical in
lemma cnt_insert [Fintype V] {F : Finset (Sym2 V)} {u v : V} (huv : u ≠ v) (ha : s(u, v) ∉ F)
    (P : V → V → Prop) (x : V) :
    cnt (insert s(u, v) F) P x =
      cnt F P x + (if x = u ∧ P u v then 1 else 0) + (if x = v ∧ P v u then 1 else 0) := by
  unfold cnt
  by_cases hxu : x = u
  · subst hxu
    by_cases hP : P x v
    · have : (Finset.univ.filter fun w => s(x, w) ∈ insert s(x, v) F ∧ P x w) =
          insert v (Finset.univ.filter fun w => s(x, w) ∈ F ∧ P x w) := by
        ext w
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Sym2.congr_right]
        constructor
        · rintro ⟨rfl | h, h'⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨h, h'⟩
        · rintro (rfl | h)
          · exact ⟨Or.inl rfl, hP⟩
          · exact ⟨Or.inr h.1, h.2⟩
      rw [this, Finset.card_insert_of_notMem (by simp [ha])]
      simp [hP, huv]
    · have : (Finset.univ.filter fun w => s(x, w) ∈ insert s(x, v) F ∧ P x w) =
          (Finset.univ.filter fun w => s(x, w) ∈ F ∧ P x w) := by
        ext w
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Sym2.congr_right]
        constructor
        · rintro ⟨rfl | h, h'⟩
          · exact absurd h' hP
          · exact ⟨h, h'⟩
        · exact fun h => ⟨Or.inr h.1, h.2⟩
      rw [this]
      simp [hP, huv]
  · by_cases hxv : x = v
    · subst hxv
      by_cases hP : P x u
      · have : (Finset.univ.filter fun w => s(x, w) ∈ insert s(u, x) F ∧ P x w) =
            insert u (Finset.univ.filter fun w => s(x, w) ∈ F ∧ P x w) := by
          ext w
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Sym2.eq_swap (a := u), Sym2.congr_right]
          constructor
          · rintro ⟨rfl | h, h'⟩
            · exact Or.inl rfl
            · exact Or.inr ⟨h, h'⟩
          · rintro (rfl | h)
            · exact ⟨Or.inl rfl, hP⟩
            · exact ⟨Or.inr h.1, h.2⟩
        rw [this, Finset.card_insert_of_notMem (by simp [Sym2.eq_swap (a := x), ha])]
        simp [hP, hxu]
      · have : (Finset.univ.filter fun w => s(x, w) ∈ insert s(u, x) F ∧ P x w) =
            (Finset.univ.filter fun w => s(x, w) ∈ F ∧ P x w) := by
          ext w
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Sym2.eq_swap (a := u), Sym2.congr_right]
          constructor
          · rintro ⟨rfl | h, h'⟩
            · exact absurd h' hP
            · exact ⟨h, h'⟩
          · exact fun h => ⟨Or.inr h.1, h.2⟩
        rw [this]
        simp [hP, hxu]
    · have : (Finset.univ.filter fun w => s(x, w) ∈ insert s(u, v) F ∧ P x w) =
          (Finset.univ.filter fun w => s(x, w) ∈ F ∧ P x w) := by
        ext w
        have : s(x, w) ≠ s(u, v) := by
          intro h
          rcases Sym2.eq_iff.1 h with h | h
          · exact hxu h.1
          · exact hxv h.1
        rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_insert, or_iff_right this]
      rw [this]
      simp [hxu, hxv]

open Classical in
/-- Insert the edges in increasing order of label; keep a family of increasing walks partitioning
the inserted edges, and count the walks ending at each vertex. -/
lemma insertion [Fintype V] (G : SimpleGraph V) (lam : Sym2 V → ℕ) (out : V → V → Prop)
    (hout : ∀ u v, G.Adj u v → (out u v ↔ ¬ out v u))
    (hinj : ∀ v a b, G.Adj v a → G.Adj v b → lam s(v, a) = lam s(v, b) → a = b)
    (m : V → ℕ) (F : Finset (Sym2 V)) :
    (∀ e ∈ F, e ∈ G.edgeSet) →
    (∀ v t, cnt F (fun a b => out a b ∧ lam s(a, b) < t) v ≤
      cnt F (fun a b => ¬ out a b ∧ lam s(a, b) < t) v + m v) →
    ∃ (S : Multiset (IncWalk G lam)) (st : V → ℕ),
      S.bind (fun p => (p.walk.edges : Multiset (Sym2 V))) = F.val ∧
      (∀ v, S.countP (fun p => p.dst = v) + cnt F out v = cnt F (fun a b => ¬ out a b) v + st v) ∧
      (∀ v, st v ≤ m v) ∧ S.card = ∑ v, st v := by
  induction F using Finset.induction_on_max_value lam with
  | empty =>
    intro _ _
    exact ⟨0, fun _ => 0, by simp, by simp [cnt], by simp, by simp⟩
  | insert a F ha hmax ih =>
    intro hE hF
    -- choose the direction of `a`
    obtain ⟨u, v, rfl, huvout⟩ : ∃ u v, a = s(u, v) ∧ out u v := by
      induction a using Sym2.ind with
      | _ x y =>
        have hxy : G.Adj x y := hE _ (Finset.mem_insert_self _ _)
        by_cases h : out x y
        · exact ⟨x, y, rfl, h⟩
        · refine ⟨y, x, Sym2.eq_swap, ?_⟩
          exact (hout y x hxy.symm).2 h
    have hadj : G.Adj u v := hE _ (Finset.mem_insert_self _ _)
    have hne : u ≠ v := hadj.ne
    have hvu : ¬ out v u := (hout u v hadj).1 huvout
    have hE' : ∀ e ∈ F, e ∈ G.edgeSet := fun e he => hE e (Finset.mem_insert_of_mem he)
    -- edges of `F` at an endpoint of `a` have strictly smaller label
    have hltu : ∀ w, s(u, w) ∈ F → lam s(u, w) < lam s(u, v) := by
      intro w hw
      refine lt_of_le_of_ne (hmax _ hw) fun h => ha ?_
      rw [← hinj u w v (hE' _ hw) hadj h]; exact hw
    have hltv : ∀ w, s(v, w) ∈ F → lam s(v, w) < lam s(u, v) := by
      intro w hw
      refine lt_of_le_of_ne (hmax _ hw) fun h => ha ?_
      rw [Sym2.eq_swap (a := u)] at h ⊢
      rw [← hinj v w u (hE' _ hw) hadj.symm h]; exact hw
    have key : ∀ (P : V → V → Prop) (x : V) (t : ℕ), ∃ t', (∀ P : V → V → Prop,
        cnt F (fun a b => P a b ∧ lam s(a, b) < t) x =
        cnt (insert s(u, v) F) (fun a b => P a b ∧ lam s(a, b) < t') x) := by
      intro _ x t
      by_cases hx : x = u ∨ x = v
      · refine ⟨min t (lam s(u, v)), fun P => ?_⟩
        rw [cnt_insert hne ha]
        have h1 : ¬ (lam s(u, v) < min t (lam s(u, v))) := by omega
        have h2 : ¬ (lam s(v, u) < min t (lam s(u, v))) := by
          rw [Sym2.eq_swap (a := v)]; omega
        simp only [h1, h2, and_false, ite_false, add_zero]
        unfold cnt
        congr 1
        ext w
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨h, h', h''⟩
          refine ⟨h, h', lt_min h'' ?_⟩
          rcases hx with rfl | rfl
          · exact hltu w h
          · exact hltv w h
        · rintro ⟨h, h', h''⟩
          exact ⟨h, h', lt_of_lt_of_le h'' (min_le_left _ _)⟩
      · push Not at hx
        refine ⟨t, fun P => ?_⟩
        rw [cnt_insert hne ha]
        simp [hx.1, hx.2]
    obtain ⟨S, st, hS, hcount, hst, hcard⟩ := ih hE' (by
      intro x t
      obtain ⟨t', ht'⟩ := key out x t
      rw [ht' out, ht' (fun a b => ¬ out a b)]
      exact hF x t')
    have hmemF : ∀ p ∈ S, ∀ e ∈ p.walk.edges, e ∈ F := by
      intro p hp e he
      rw [← Finset.mem_val, ← hS, Multiset.mem_bind]
      exact ⟨p, hp, by simpa using he⟩
    have hOut : ∀ x, cnt (insert s(u, v) F) out x = cnt F out x + (if x = u then 1 else 0) := by
      intro x
      rw [cnt_insert hne ha]; simp [huvout, hvu]
    have hIn : ∀ x, cnt (insert s(u, v) F) (fun a b => ¬ out a b) x =
        cnt F (fun a b => ¬ out a b) x + (if x = v then 1 else 0) := by
      intro x
      rw [cnt_insert hne ha]; simp [huvout, hvu]
    by_cases hp : ∃ p ∈ S, p.dst = u
    · -- prolong a walk ending at `u`
      obtain ⟨p, hpS, hpu⟩ := hp
      obtain ⟨T, rfl⟩ := Multiset.exists_cons_of_mem hpS
      obtain ⟨src, dst, w, hinc, hlast⟩ := p
      dsimp only at hpu
      subst hpu
      have hlt : ∀ e ∈ w.edges, lam e < lam s(dst, v) := by
        intro e he
        obtain ⟨x, hx, hx'⟩ := hlast
        refine lt_of_le_of_lt (hx' e he) ?_
        rw [Sym2.eq_swap]
        apply hltu
        rw [Sym2.eq_swap]
        exact hmemF _ hpS _ hx
      let q : IncWalk G lam :=
        { src := src
          dst := v
          walk := w.concat hadj
          inc := by
            rw [Walk.edges_concat, List.concat_eq_append, List.map_append, List.pairwise_append]
            refine ⟨hinc, by simp, ?_⟩
            intro a ha b hb
            simp only [List.mem_map] at ha
            obtain ⟨e, he, rfl⟩ := ha
            simp only [List.map_cons, List.map_nil, List.mem_singleton] at hb
            subst hb
            exact hlt e he
          last := by
            refine ⟨dst, by simp [Walk.edges_concat], ?_⟩
            intro e he
            rw [Walk.edges_concat, List.concat_eq_append, List.mem_append] at he
            rcases he with he | he
            · exact (hlt e he).le
            · simp only [List.mem_singleton] at he
              rw [he] }
      refine ⟨q ::ₘ T, st, ?_, ?_, hst, ?_⟩
      · rw [Multiset.cons_bind] at hS ⊢
        rw [Finset.insert_val_of_notMem ha, ← hS]
        simp only [q, Walk.edges_concat, List.concat_eq_append]
        rw [← Multiset.coe_add, ← Multiset.singleton_add, ← Multiset.coe_singleton]
        ac_rfl
      · intro x
        have h := hcount x
        rw [Multiset.countP_cons] at h ⊢
        rw [hOut, hIn]
        simp only [q]
        by_cases h1 : x = dst <;> by_cases h2 : x = v
        · exact absurd (h1.symm.trans h2) hne
        · subst h1; simp [Ne.symm h2, h2] at h ⊢; omega
        · subst h2; simp [Ne.symm h1, h1] at h ⊢; omega
        · simp [Ne.symm h1, h1, Ne.symm h2, h2] at h ⊢; omega
      · simpa using hcard
    · -- start a new walk at `u`
      push Not at hp
      have h0 : S.countP (fun p => p.dst = u) = 0 := by
        rw [Multiset.countP_eq_zero]; exact hp
      let q : IncWalk G lam :=
        { src := u
          dst := v
          walk := Walk.cons hadj Walk.nil
          inc := by simp
          last := ⟨u, by simp, by simp⟩ }
      refine ⟨q ::ₘ S, fun x => st x + if x = u then 1 else 0, ?_, ?_, ?_, ?_⟩
      · rw [Multiset.cons_bind, hS, Finset.insert_val_of_notMem ha]
        simp [q]
      · intro x
        have h := hcount x
        rw [Multiset.countP_cons, hOut, hIn]
        simp only [q]
        by_cases h1 : x = u <;> by_cases h2 : x = v
        · exact absurd (h1.symm.trans h2) hne
        · subst h1; simp [Ne.symm h2, h2] at h ⊢; omega
        · simp [h2, hne.symm] at h ⊢; omega
        · simp [h1, Ne.symm h2, h2] at h ⊢; omega
      · intro x
        by_cases hx : x = u
        · subst hx
          have h := hF x (lam s(x, v) + 1)
          have h1 : cnt (insert s(x, v) F) (fun a b => out a b ∧ lam s(a, b) < lam s(x, v) + 1) x
              = cnt F out x + 1 := by
            rw [cnt_insert hne ha]
            simp only [huvout, hvu, true_and, false_and, and_false, ite_false, add_zero,
              Nat.lt_succ_self, ite_true]
            congr 1
            unfold cnt
            congr 1
            ext w
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨fun h => ⟨h.1, h.2.1⟩, fun h => ⟨h.1, h.2, (hltu w h.1).trans (Nat.lt_succ_self _)⟩⟩
          have h2 : cnt (insert s(x, v) F) (fun a b => ¬ out a b ∧ lam s(a, b) < lam s(x, v) + 1) x
              = cnt F (fun a b => ¬ out a b) x := by
            rw [cnt_insert hne ha]
            simp only [huvout, hne, not_true_eq_false, false_and, and_false, ite_false, add_zero]
            unfold cnt
            congr 1
            ext w
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨fun h => ⟨h.1, h.2.1⟩, fun h => ⟨h.1, h.2, (hltu w h.1).trans (Nat.lt_succ_self _)⟩⟩
          rw [h1, h2] at h
          have h3 := hcount x
          rw [h0] at h3
          simp only [ite_true]
          omega
        · simpa [hx] using hst x
      · rw [Finset.sum_add_distrib, Multiset.card_cons, hcard]
        simp

/-- A family of paths whose edge lists concatenate to the edge set is a decomposition. -/
lemma assemble [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (lam : Sym2 V → ℕ)
    (S : Multiset (IncWalk G lam)) (hpath : ∀ p ∈ S, p.walk.IsPath)
    (hS : S.bind (fun p => (p.walk.edges : Multiset (Sym2 V))) = G.edgeFinset.val) :
    HasPathDecomp G S.card := by
  classical
  refine ⟨(S.map fun p => p.walk.toSubgraph).toFinset, ?_, ⟨?_, ?_⟩, ?_⟩
  · intro H hH
    rw [Multiset.mem_toFinset, Multiset.mem_map] at hH
    obtain ⟨p, hp, rfl⟩ := hH
    exact ⟨p.src, p.dst, p.walk, hpath p hp, rfl⟩
  · intro H₁ h₁ H₂ h₂ hne
    rw [Finset.mem_coe, Multiset.mem_toFinset, Multiset.mem_map] at h₁ h₂
    obtain ⟨p, hp, rfl⟩ := h₁
    obtain ⟨q, hq, rfl⟩ := h₂
    have hpq : q ≠ p := by rintro rfl; exact hne rfl
    obtain ⟨T, rfl⟩ := Multiset.exists_cons_of_mem hp
    obtain ⟨U, rfl⟩ := Multiset.exists_cons_of_mem ((Multiset.mem_cons.1 hq).resolve_left hpq)
    have hnd := G.edgeFinset.nodup
    rw [← hS, Multiset.cons_bind, Multiset.cons_bind, ← add_assoc] at hnd
    have hdis := (Multiset.nodup_add.1 (Multiset.nodup_add.1 hnd).1).2.2
    rw [Function.onFun, Set.disjoint_left]
    intro e he he'
    rw [Walk.edgeSet_toSubgraph] at he he'
    exact Multiset.disjoint_left.1 hdis (by simpa using he) (by simpa using he')
  · ext e
    have hmem : e ∈ G.edgeSet ↔ ∃ p ∈ S, e ∈ p.walk.edges := by
      rw [← mem_edgeFinset, ← Finset.mem_val, ← hS, Multiset.mem_bind]
      simp
    rw [hmem]
    simp only [Set.mem_iUnion, Multiset.mem_toFinset, Multiset.mem_map, exists_prop]
    constructor
    · rintro ⟨_, ⟨p, hp, rfl⟩, he⟩
      rw [Walk.edgeSet_toSubgraph] at he
      exact ⟨p, hp, he⟩
    · rintro ⟨p, hp, he⟩
      exact ⟨_, ⟨p, hp, rfl⟩, by rw [Walk.edgeSet_toSubgraph]; exact he⟩
  · exact (Multiset.toFinset_card_le _).trans (by simp)

lemma HasPathDecomp.mono {G : SimpleGraph V} {k l : ℕ} (h : HasPathDecomp G k) (hkl : k ≤ l) :
    HasPathDecomp G l := by
  obtain ⟨D, h1, h2, h3⟩ := h
  exact ⟨D, h1, h2, h3.trans hkl⟩

open Classical in
/-- The number of `w` with `A w` and `χ w` whose label is smaller than `t`. -/
noncomputable def labelCount [Fintype V] (A χ : V → Prop) (l : V → ℕ) (t : ℕ) : ℕ :=
  (Finset.univ.filter fun w => A w ∧ χ w ∧ l w < t).card

/-- One-sided form: the number of paths is at most the total downward excursion. -/
theorem pathDecomp_one_sided [Fintype V] (G : SimpleGraph V) (lam : Sym2 V → ℕ)
    (out : V → V → Prop)
    (hout : ∀ u v, G.Adj u v → (out u v ↔ ¬ out v u))
    (hinj : ∀ v a b, G.Adj v a → G.Adj v b → lam s(v, a) = lam s(v, b) → a = b)
    (hpath : ∀ (u v : V) (p : G.Walk u v), (p.edges.map lam).Pairwise (· < ·) → p.IsPath)
    (m : V → ℕ)
    (hm : ∀ v t, labelCount (G.Adj v) (out v) (fun w => lam s(v, w)) t ≤
      labelCount (G.Adj v) (fun w => ¬ out v w) (fun w => lam s(v, w)) t + m v) :
    HasPathDecomp G (∑ v, m v) := by
  classical
  obtain ⟨S, st, hS, -, hst, hcard⟩ := insertion G lam out hout hinj m G.edgeFinset
    (fun e he => mem_edgeFinset.1 he) (by
      intro v t
      have := hm v t
      unfold labelCount at this
      unfold cnt
      simpa only [mem_edgeFinset, mem_edgeSet] using this)
  exact (assemble G lam S (fun p _ => hpath _ _ p.walk p.inc) hS).mono
    (hcard.trans_le (Finset.sum_le_sum fun v _ => hst v))

/-- **Discrepancy inequality.** Let `lam` label the edges of `G`, injectively at each vertex, so
that every walk with strictly increasing labels is a path, and orient `G` by `out`. If, reading the
edges at `v` by increasing label, the excess of out-edges over in-edges stays in `[-M v, m v]`,
then `G` decomposes into at most `(∑ v, (m v + M v)) / 2` paths. -/
theorem pathDecomp_of_discrepancy [Fintype V] (G : SimpleGraph V) (lam : Sym2 V → ℕ)
    (out : V → V → Prop)
    (hout : ∀ u v, G.Adj u v → (out u v ↔ ¬ out v u))
    (hinj : ∀ v a b, G.Adj v a → G.Adj v b → lam s(v, a) = lam s(v, b) → a = b)
    (hpath : ∀ (u v : V) (p : G.Walk u v), (p.edges.map lam).Pairwise (· < ·) → p.IsPath)
    (m M : V → ℕ)
    (hm : ∀ v t, labelCount (G.Adj v) (out v) (fun w => lam s(v, w)) t ≤
      labelCount (G.Adj v) (fun w => ¬ out v w) (fun w => lam s(v, w)) t + m v)
    (hM : ∀ v t, labelCount (G.Adj v) (fun w => ¬ out v w) (fun w => lam s(v, w)) t ≤
      labelCount (G.Adj v) (out v) (fun w => lam s(v, w)) t + M v) :
    HasPathDecomp G ((∑ v, (m v + M v)) / 2) := by
  have h1 := pathDecomp_one_sided G lam out hout hinj hpath m hm
  have h2 := pathDecomp_one_sided G lam (fun u v => ¬ out u v)
    (fun u v h => not_congr (hout u v h)) hinj hpath M (by simpa only [not_not] using hM)
  rw [Finset.sum_add_distrib]
  rcases le_total (∑ v, m v) (∑ v, M v) with h | h
  · exact h1.mono (by omega)
  · exact h2.mono (by omega)

/-! ### Alternating orientations -/

open Classical in
lemma alternating_aux [Fintype V] (A χ : V → Prop) (l : V → ℕ)
    (hinj : ∀ a b, A a → A b → l a = l b → a = b)
    (halt : ∀ a b, A a → A b → l a < l b → (∀ c, A c → ¬ (l a < l c ∧ l c < l b)) →
      (χ a ↔ ¬ χ b))
    (hmin : ∀ a, A a → (∀ b, A b → l a ≤ l b) → χ a) (t : ℕ) :
    (labelCount A χ l t =
        labelCount A (fun w => ¬ χ w) l t ∧ ∀ a, A a → t ≤ l a) ∨
    ∃ a, A a ∧ l a < t ∧ (∀ b, A b → ¬ (l a < l b ∧ l b < t)) ∧
      ((χ a ∧ labelCount A χ l t =
          labelCount A (fun w => ¬ χ w) l t + 1) ∨
       (¬ χ a ∧ labelCount A χ l t =
          labelCount A (fun w => ¬ χ w) l t)) := by
  induction t with
  | zero => left; simp [labelCount]
  | succ t ih =>
    by_cases hb : ∃ b, A b ∧ l b = t
    · obtain ⟨b, hbA, hbt⟩ := hb
      have hgen : ∀ Q : V → Prop,
          labelCount A Q l (t + 1) = labelCount A Q l t + if Q b then 1 else 0 := by
        intro Q
        unfold labelCount
        by_cases hQ : Q b
        · have : (Finset.univ.filter fun w => A w ∧ Q w ∧ l w < t + 1) =
              insert b (Finset.univ.filter fun w => A w ∧ Q w ∧ l w < t) := by
            ext w
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
            constructor
            · rintro ⟨h1, h2, h3⟩
              rcases Nat.lt_succ_iff_lt_or_eq.1 h3 with h | h
              · exact Or.inr ⟨h1, h2, h⟩
              · exact Or.inl (hinj w b h1 hbA (h.trans hbt.symm))
            · rintro (rfl | ⟨h1, h2, h3⟩)
              · exact ⟨hbA, hQ, by omega⟩
              · exact ⟨h1, h2, by omega⟩
          rw [this, Finset.card_insert_of_notMem (by simp [hbt]), ite_eq_left hQ]
        · rw [ite_eq_right hQ, add_zero]
          congr 1
          ext w
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨h1, h2, h3⟩
            rcases Nat.lt_succ_iff_lt_or_eq.1 h3 with h | h
            · exact ⟨h1, h2, h⟩
            · exact absurd (hinj w b h1 hbA (h.trans hbt.symm) ▸ h2) hQ
          · rintro ⟨h1, h2, h3⟩
            exact ⟨h1, h2, by omega⟩
      right
      refine ⟨b, hbA, by omega, fun c _ => by omega, ?_⟩
      rw [hgen χ, hgen fun w => ¬ χ w]
      rcases ih with ⟨heq, hall⟩ | ⟨a, haA, hat, hno, hcase⟩
      · have : χ b := hmin b hbA fun c hc => hbt ▸ hall c hc
        left
        simp [this, heq]
      · have hab := halt a b haA hbA (by omega) (by rw [hbt]; exact hno)
        rcases hcase with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · right
          have : ¬ χ b := hab.1 h1
          simp [this, h2]
        · left
          have : χ b := by_contra fun h => h1 (hab.2 h)
          simp [this, h2]
    · push Not at hb
      have hlt : ∀ w, A w → (l w < t + 1 ↔ l w < t) := by
        intro w hw
        have := hb w hw
        omega
      have hgen : ∀ Q : V → Prop,
          labelCount A Q l (t + 1) = labelCount A Q l t := by
        intro Q
        unfold labelCount
        congr 1
        ext w
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact and_congr_right fun hw => and_congr_right fun _ => hlt w hw
      rw [hgen χ, hgen fun w => ¬ χ w]
      rcases ih with ⟨heq, hall⟩ | ⟨a, haA, hat, hno, hcase⟩
      · exact Or.inl ⟨heq, fun a ha => lt_of_le_of_ne (hall a ha) (Ne.symm (hb a ha))⟩
      · refine Or.inr ⟨a, haA, by omega, fun c hc => ?_, hcase⟩
        rw [hlt c hc]
        exact hno c hc

lemma alternating_excursion [Fintype V] (A χ : V → Prop) (l : V → ℕ)
    (hinj : ∀ a b, A a → A b → l a = l b → a = b)
    (halt : ∀ a b, A a → A b → l a < l b → (∀ c, A c → ¬ (l a < l c ∧ l c < l b)) →
      (χ a ↔ ¬ χ b)) :
    ∃ m M : ℕ, m + M ≤ 1 ∧ ∀ t,
      labelCount A χ l t ≤
        labelCount A (fun w => ¬ χ w) l t + m ∧
      labelCount A (fun w => ¬ χ w) l t ≤
        labelCount A χ l t + M := by
  by_cases hmin : ∀ a, A a → (∀ b, A b → l a ≤ l b) → χ a
  · refine ⟨1, 0, le_rfl, fun t => ?_⟩
    rcases alternating_aux A χ l hinj halt hmin t with ⟨h, -⟩ | ⟨a, -, -, -, ⟨-, h⟩ | ⟨-, h⟩⟩ <;>
      omega
  · push Not at hmin
    obtain ⟨a, haA, hamin, hχ⟩ := hmin
    refine ⟨0, 1, le_rfl, fun t => ?_⟩
    have := alternating_aux A (fun w => ¬ χ w) l hinj
      (fun x y hx hy hxy h => not_congr (halt x y hx hy hxy h))
      (fun b hb hbmin => by
        rw [← hinj a b haA hb (le_antisymm (hamin b hb) (hbmin a haA))]; exact hχ) t
    simp only [not_not] at this
    have e : labelCount A (fun w => χ w) l t = labelCount A χ l t := rfl
    rw [e] at this
    rcases this with ⟨h, -⟩ | ⟨a, -, -, -, ⟨-, h⟩ | ⟨-, h⟩⟩ <;> omega

/-- **Alternating criterion.** If increasing walks are paths and at every vertex consecutive edges
(by label) have opposite directions, then `G` decomposes into at most `⌊n/2⌋` paths. -/
theorem pathDecomp_of_alternating [Fintype V] (G : SimpleGraph V) (lam : Sym2 V → ℕ)
    (out : V → V → Prop)
    (hout : ∀ u v, G.Adj u v → (out u v ↔ ¬ out v u))
    (hinj : ∀ v a b, G.Adj v a → G.Adj v b → lam s(v, a) = lam s(v, b) → a = b)
    (hpath : ∀ (u v : V) (p : G.Walk u v), (p.edges.map lam).Pairwise (· < ·) → p.IsPath)
    (halt : ∀ v a b, G.Adj v a → G.Adj v b → lam s(v, a) < lam s(v, b) →
      (∀ c, G.Adj v c → ¬ (lam s(v, a) < lam s(v, c) ∧ lam s(v, c) < lam s(v, b))) →
      (out v a ↔ ¬ out v b)) :
    HasPathDecomp G (Fintype.card V / 2) := by
  choose m M hmM h using fun v => alternating_excursion (G.Adj v) (out v) (fun w => lam s(v, w))
    (hinj v) (halt v)
  refine (pathDecomp_of_discrepancy G lam out hout hinj hpath m M (fun v t => (h v t).1)
    (fun v t => (h v t).2)).mono (Nat.div_le_div_right ?_)
  calc ∑ v, (m v + M v) ≤ ∑ _v : V, 1 := Finset.sum_le_sum fun v _ => hmM v
    _ = Fintype.card V := by simp

/-! ### Bipartite graphs with cyclic sum labels -/

/-- The label `f a + f b`, read as a representative in `[0, N)`. -/
def sumLabel {N : ℕ} (f : V → ZMod N) : Sym2 V → ℕ :=
  Sym2.lift ⟨fun a b => (f a + f b).val, fun _ _ => congrArg ZMod.val (add_comm _ _)⟩

lemma sumLabel_mk {N : ℕ} (f : V → ZMod N) (a b : V) : sumLabel f s(a, b) = (f a + f b).val := rfl

lemma increasing_walk_aux {N : ℕ} [NeZero N] {G : SimpleGraph V} (c : V → Bool)
    (hc : ∀ u v, G.Adj u v → c u ≠ c v) (f : V → ZMod N) {u v : V} (p : G.Walk u v) :
    ∀ L, L < N → (∀ e ∈ p.edges, L < sumLabel f e) →
      (p.edges.map (sumLabel f)).Pairwise (· < ·) → ∀ x ∈ p.support,
      (c x = c u → ∃ δ : ℕ, δ + L < N ∧ f x = f u + δ) ∧
      (c x ≠ c u → ∃ l : ℕ, L < l ∧ l < N ∧ f x + f u = l) := by
  induction p with
  | nil =>
    intro L hL _ _ x hx
    simp only [Walk.support_nil, List.mem_singleton] at hx
    subst hx
    exact ⟨fun _ => ⟨0, by omega, by simp⟩, fun h => absurd rfl h⟩
  | @cons u w v h q ih =>
    intro L hL hlow hinc x hx
    rw [Walk.edges_cons, List.map_cons, List.pairwise_cons] at hinc
    have hL1 : L < sumLabel f s(u, w) := hlow _ (by simp)
    have hN1 : sumLabel f s(u, w) < N := by rw [sumLabel_mk]; exact ZMod.val_lt _
    have hcast : ((sumLabel f s(u, w) : ℕ) : ZMod N) = f u + f w := by
      rw [sumLabel_mk, ZMod.natCast_val, ZMod.cast_id', id]
    rw [Walk.support_cons, List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact ⟨fun _ => ⟨0, by omega, by simp⟩, fun h => absurd rfl h⟩
    · have key := ih _ hN1 (fun e he => hinc.1 _ (List.mem_map_of_mem he)) hinc.2 x hx
      have huw := hc u w h
      constructor
      · intro hxu
        obtain ⟨l, h1, h2, h3⟩ := key.2 (hxu ▸ huw)
        refine ⟨l - sumLabel f s(u, w), by omega, ?_⟩
        rw [Nat.cast_sub h1.le, hcast, ← h3]
        ring
      · intro hxu
        have hxw : c x = c w := by
          revert hxu huw
          cases c x <;> cases c u <;> cases c w <;> simp
        obtain ⟨δ, h1, h2⟩ := key.1 hxw
        refine ⟨sumLabel f s(u, w) + δ, by omega, by omega, ?_⟩
        rw [Nat.cast_add, hcast, h2]
        ring

/-- In a bipartite graph, a walk whose cyclic sum labels strictly increase never repeats a vertex. -/
lemma increasing_walk_isPath {N : ℕ} [NeZero N] {G : SimpleGraph V} (c : V → Bool)
    (hc : ∀ u v, G.Adj u v → c u ≠ c v) (f : V → ZMod N) {u v : V} (p : G.Walk u v)
    (hp : (p.edges.map (sumLabel f)).Pairwise (· < ·)) : p.IsPath := by
  induction p with
  | nil => exact Walk.IsPath.nil
  | @cons u w v h q ih =>
    rw [Walk.edges_cons, List.map_cons, List.pairwise_cons] at hp
    rw [Walk.cons_isPath_iff]
    refine ⟨ih hp.2, fun hu => ?_⟩
    have hN1 : sumLabel f s(u, w) < N := by rw [sumLabel_mk]; exact ZMod.val_lt _
    obtain ⟨l, h1, h2, h3⟩ := (increasing_walk_aux c hc f q _ hN1
      (fun e he => hp.1 _ (List.mem_map_of_mem he)) hp.2 u hu).2 (hc u w h)
    rw [sumLabel_mk, h3, ZMod.val_natCast, Nat.mod_eq_of_lt h2] at h1
    exact lt_irrefl _ h1

/-! ### Sign-alternating bipartite graphs -/

/-- `G` is *sign-alternating*: `G` is bipartite with sides given by `c`, its vertices carry integer
positions `f`, distinct on every neighbourhood, and its edges can be given signs (`σ a b` true or
false, symmetric in `a, b`) so that at every vertex the signs alternate when the neighbours are read
in order of position. For distinct positions on each side, this says that the biadjacency matrix is
the support of a `{0, 1, -1}`-matrix whose nonzero entries alternate in sign along every row and
every column. -/
def IsSignAlternating (G : SimpleGraph V) : Prop :=
  ∃ (c : V → Bool) (f : V → ℤ) (σ : V → V → Prop), (∀ u v, G.Adj u v → c u ≠ c v) ∧
    (∀ v, Set.InjOn f (G.neighborSet v)) ∧ (∀ a b, σ a b ↔ σ b a) ∧
    ∀ v a b, G.Adj v a → G.Adj v b → f a < f b →
      (∀ w, G.Adj v w → ¬ (f a < f w ∧ f w < f b)) → (σ v a ↔ ¬ σ v b)

/-- `G` has *odd gaps*: `G` is bipartite with sides given by `c`, its vertices carry integer
positions `f`, distinct on every neighbourhood, and at every vertex two neighbours that are
consecutive in order of position have positions differing by an odd number. (Equivalently, every
hole in a neighbourhood has even size.) -/
def IsOddGap (G : SimpleGraph V) : Prop :=
  ∃ (c : V → Bool) (f : V → ℤ), (∀ u v, G.Adj u v → c u ≠ c v) ∧
    (∀ v, Set.InjOn f (G.neighborSet v)) ∧
    ∀ v a b, G.Adj v a → G.Adj v b → f a < f b →
      (∀ w, G.Adj v w → ¬ (f a < f w ∧ f w < f b)) → Odd (f b - f a)

/-- **Gallai's bound for sign-alternating bipartite graphs**, in the strong form `⌊n/2⌋`. -/
theorem pathDecomp_signAlternating [Fintype V] (G : SimpleGraph V) (hG : IsSignAlternating G) :
    HasPathDecomp G (Fintype.card V / 2) := by
  obtain ⟨c, f, σ, hc, hf, hσ, halt⟩ := hG
  obtain ⟨m, hm⟩ : ∃ m : ℤ, ∀ v, m ≤ f v := by
    obtain ⟨m, hm⟩ := (Set.finite_range f).bddBelow
    exact ⟨m, fun v => hm ⟨v, rfl⟩⟩
  obtain ⟨g, hg⟩ : ∃ g : V → ℕ, ∀ v, (g v : ℤ) = f v - m :=
    ⟨fun v => (f v - m).toNat, fun v => Int.toNat_of_nonneg (by have := hm v; omega)⟩
  obtain ⟨B, hB⟩ : ∃ B, ∀ v, g v ≤ B :=
    ⟨Finset.univ.sup g, fun v => Finset.le_sup (Finset.mem_univ v)⟩
  have hlab : ∀ a b, sumLabel (fun v => ((g v : ℕ) : ZMod (2 * B + 1))) s(a, b) = g a + g b := by
    intro a b
    have := hB a
    have := hB b
    rw [sumLabel_mk, ← Nat.cast_add, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
  refine pathDecomp_of_alternating G (sumLabel fun v => ((g v : ℕ) : ZMod (2 * B + 1)))
    (fun u v => (c u = true ↔ σ u v)) ?_ ?_
    (fun u v p hp => increasing_walk_isPath c hc _ p hp) ?_
  · intro u v h
    have := hc u v h
    have := hσ u v
    revert this
    cases hu : c u <;> cases hv : c v <;> simp_all
  · intro v a b ha hb h
    rw [hlab, hlab] at h
    have := hg a
    have := hg b
    exact hf v ha hb (by omega)
  · intro v a b ha hb hlt hno
    simp only [hlab] at hlt hno
    have := hg a
    have := hg b
    have := halt v a b ha hb (by omega) (fun w hw h => hno w hw (by have := hg w; omega))
    tauto

/-- Odd gaps imply sign-alternation: give the edge `ab` the parity of `f a + f b`. -/
theorem IsOddGap.isSignAlternating {G : SimpleGraph V} (hG : IsOddGap G) :
    IsSignAlternating G := by
  obtain ⟨c, f, hc, hf, hodd⟩ := hG
  refine ⟨c, f, fun a b => Even (f a + f b), hc, hf, fun a b => by simp only [add_comm], ?_⟩
  intro v a b ha hb hab hno
  have h := hodd v a b ha hb hab hno
  simp only [Int.even_iff]
  rw [Int.odd_iff] at h
  omega

/-- **Gallai's bound for bipartite graphs with odd gaps**, in the strong form `⌊n/2⌋`. -/
theorem pathDecomp_oddGap [Fintype V] (G : SimpleGraph V) (hG : IsOddGap G) :
    HasPathDecomp G (Fintype.card V / 2) :=
  pathDecomp_signAlternating G hG.isSignAlternating

/-! ### Biconvex graphs -/

/-- `G` is *locally biconvex*: positions are distinct on every neighbourhood, and every
neighbourhood occupies an interval of consecutive integers. Positions may repeat on a side, so this
is weaker than the usual notion `IsBiconvex` below. -/
def IsLocallyBiconvex (G : SimpleGraph V) : Prop :=
  ∃ (c : V → Bool) (f : V → ℤ), (∀ u v, G.Adj u v → c u ≠ c v) ∧
    ∀ v, Set.InjOn f (G.neighborSet v) ∧ (f '' G.neighborSet v).OrdConnected

/-- `G` is *biconvex* in the usual sense: positions are distinct on each side, and no vertex on
that side lying between two neighbours of `v` is a non-neighbour of `v`. -/
def IsBiconvex (G : SimpleGraph V) : Prop :=
  ∃ (c : V → Bool) (f : V → ℤ), (∀ u v, G.Adj u v → c u ≠ c v) ∧
    (∀ u v, c u = c v → f u = f v → u = v) ∧
    ∀ v a b z, G.Adj v a → G.Adj v b → c z = c a → f a < f z → f z < f b → G.Adj v z

/-- Locally biconvex graphs have odd gaps (every gap is `1`). -/
theorem IsLocallyBiconvex.isOddGap {G : SimpleGraph V} (hG : IsLocallyBiconvex G) :
    IsOddGap G := by
  obtain ⟨c, f, hc, hf⟩ := hG
  refine ⟨c, f, hc, fun v => (hf v).1, fun v a b ha hb hlt hno => ?_⟩
  obtain ⟨w, hw, hwf⟩ := (hf v).2.out (Set.mem_image_of_mem f ha) (Set.mem_image_of_mem f hb)
    (show f a + 1 ∈ Set.Icc (f a) (f b) from ⟨by omega, by omega⟩)
  have := hno w hw
  have hab : f b - f a = 1 := by omega
  rw [hab]
  exact odd_one

open Classical in
/-- Usual biconvex graphs are locally biconvex: replace positions by ranks on each side. -/
theorem IsBiconvex.isLocallyBiconvex [Fintype V] {G : SimpleGraph V} (hG : IsBiconvex G) :
    IsLocallyBiconvex G := by
  obtain ⟨c, f, hc, hinj, hconv⟩ := hG
  let r : V → ℕ := fun x => (Finset.univ.filter fun z => c z = c x ∧ f z < f x).card
  have hmono : ∀ a b, c a = c b → f a < f b → r a < r b := by
    intro a b hab h
    refine Finset.card_lt_card (Finset.ssubset_iff_of_subset ?_ |>.2 ⟨a, ?_, ?_⟩)
    · intro z hz
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
      exact ⟨hz.1.trans hab, hz.2.trans h⟩
    · simp [hab, h]
    · simp
  have hside : ∀ v a b, G.Adj v a → G.Adj v b → c a = c b := by
    intro v a b ha hb
    have h1 := hc v a ha
    have h2 := hc v b hb
    revert h1 h2
    cases c v <;> cases c a <;> cases c b <;> simp
  -- every rank below `r b` is attained on the side of `b`
  have hsurj : ∀ n b, r b = n → ∀ k ≤ n, ∃ z, c z = c b ∧ r z = k := by
    intro n
    induction n with
    | zero => exact fun b hb k hk => ⟨b, rfl, by omega⟩
    | succ n ih =>
      intro b hb k hk
      rcases Nat.lt_or_ge n k with h | h
      · exact ⟨b, rfl, by omega⟩
      · have hne : (Finset.univ.filter fun z => c z = c b ∧ f z < f b).Nonempty := by
          rw [← Finset.card_pos]; change 0 < r b; omega
        obtain ⟨p, hp, hpmax⟩ := Finset.exists_max_image _ f hne
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp hpmax
        have hset : (Finset.univ.filter fun z => c z = c b ∧ f z < f b) =
            insert p (Finset.univ.filter fun z => c z = c p ∧ f z < f p) := by
          ext z
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
          constructor
          · intro hz
            rcases (hpmax z hz).lt_or_eq with h | h
            · exact Or.inr ⟨hz.1.trans hp.1.symm, h⟩
            · exact Or.inl (hinj z p (hz.1.trans hp.1.symm) h)
          · rintro (rfl | hz)
            · exact hp
            · exact ⟨hz.1.trans hp.1, hz.2.trans hp.2⟩
        have hrb : r b = r p + 1 := by
          change (Finset.univ.filter fun z => c z = c b ∧ f z < f b).card = _
          rw [hset, Finset.card_insert_of_notMem (by simp)]
        obtain ⟨z, hz, hzk⟩ := ih p (by omega) k h
        exact ⟨z, hz.trans hp.1, hzk⟩
  refine ⟨c, fun v => (r v : ℤ), hc, fun v => ⟨?_, ⟨?_⟩⟩⟩
  · intro a ha b hb hab
    have hs := hside v a b ha hb
    have hab' : r a = r b := Int.ofNat_inj.1 hab
    rcases lt_trichotomy (f a) (f b) with h | h | h
    · have := hmono a b hs h; omega
    · exact hinj a b hs h
    · have := hmono b a hs.symm h; omega
  · rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ k ⟨hk1, hk2⟩
    have hs := hside v a b ha hb
    obtain ⟨j, rfl⟩ : ∃ j : ℕ, k = j := ⟨k.toNat, by simp only at hk1; omega⟩
    obtain ⟨z, hz, hzj⟩ := hsurj _ b rfl j (Int.ofNat_le.1 hk2)
    have hk1' : r a ≤ j := Int.ofNat_le.1 hk1
    have hk2' : j ≤ r b := Int.ofNat_le.1 hk2
    refine ⟨z, ?_, by simp [hzj]⟩
    rcases lt_trichotomy (f a) (f z) with h | h | h
    · rcases lt_trichotomy (f z) (f b) with h' | h' | h'
      · exact hconv v a b z ha hb (hz.trans hs.symm) h h'
      · rw [hinj z b hz h']; exact hb
      · have := hmono b z hz.symm h'; omega
    · rw [← hinj a z (hs.trans hz.symm) h]; exact ha
    · have := hmono z a (hz.trans hs.symm) h; omega

/-! ### Laminar families -/

/-- A laminar family of sets on a finite type can be arranged on a line so that no point outside a
member lies between two of its points. -/
lemma laminar_order {ι : Type*} [Fintype V] (F : ι → Set V)
    (hF : ∀ i j, F i ⊆ F j ∨ F j ⊆ F i ∨ Disjoint (F i) (F j)) (X : Finset V) :
    ∃ f : V → ℕ, Set.InjOn f X ∧ ∀ i, ∀ a ∈ X, ∀ b ∈ X, ∀ z ∈ X, a ∈ F i → b ∈ F i →
      f a < f z → f z < f b → z ∈ F i := by
  classical
  induction X using Finset.strongInduction with
  | H X ih =>
    by_cases h2 : ∃ n i, (X.filter (· ∈ F i)).card = n ∧ 2 ≤ n
    · obtain ⟨i, hi, h2i⟩ := Nat.find_spec h2
      have hmin : ∀ j, 2 ≤ (X.filter (· ∈ F j)).card →
          (X.filter (· ∈ F i)).card ≤ (X.filter (· ∈ F j)).card := by
        intro j hj
        rw [hi]
        exact Nat.find_min' h2 ⟨j, rfl, hj⟩
      rw [← hi] at h2i
      obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.1 h2i
      rw [Finset.mem_filter] at hx hy
      have htwin : ∀ j, ∀ a ∈ X, ∀ b ∈ X, a ∈ F j → b ∈ F j → a ≠ b → (x ∈ F j ↔ y ∈ F j) := by
        intro j a ha b hb haj hbj hab
        have hcard : 2 ≤ (X.filter (· ∈ F j)).card :=
          Finset.one_lt_card.2 ⟨a, by simp [ha, haj], b, by simp [hb, hbj], hab⟩
        rcases hF i j with h | h | h
        · exact iff_of_true (h hx.2) (h hy.2)
        · have hsub : X.filter (· ∈ F j) ⊆ X.filter (· ∈ F i) := by
            intro z hz
            rw [Finset.mem_filter] at hz ⊢
            exact ⟨hz.1, h hz.2⟩
          have heq := Finset.eq_of_subset_of_card_le hsub (hmin j hcard)
          have h1 : x ∈ X.filter (· ∈ F j) := heq ▸ Finset.mem_filter.2 hx
          have h2 : y ∈ X.filter (· ∈ F j) := heq ▸ Finset.mem_filter.2 hy
          exact iff_of_true (Finset.mem_filter.1 h1).2 (Finset.mem_filter.1 h2).2
        · exact iff_of_false (Set.disjoint_left.1 h hx.2) (Set.disjoint_left.1 h hy.2)
      obtain ⟨f, hfi, hfc⟩ := ih (X.erase x) (Finset.erase_ssubset hx.1)
      have hmem : ∀ z ∈ X, z ≠ x → z ∈ X.erase x := fun z hz h => Finset.mem_erase.2 ⟨h, hz⟩
      have hyX := hmem y hy.1 (Ne.symm hxy)
      refine ⟨fun z => if z = x then 2 * f y + 1 else 2 * f z, ?_, ?_⟩
      · intro a ha b hb hab
        by_cases hax : a = x <;> by_cases hbx : b = x <;> simp only [hax, hbx, ite_true, ite_false]
          at hab ⊢
        · omega
        · omega
        · exact hfi (hmem a ha hax) (hmem b hb hbx) (by omega)
      · intro j a ha b hb z hz haj hbj h1 h2
        have hab : a ≠ b := by rintro rfl; omega
        have ht := htwin j a ha b hb haj hbj hab
        by_cases hax : a = x
        · subst hax
          by_cases hzx : z = a
          · rw [hzx]; exact haj
          by_cases hbx : b = a
          · exact absurd hbx.symm hab
          simp only [hzx, hbx, ite_true, ite_false] at h1 h2
          exact hfc j y hyX b (hmem b hb hbx) z (hmem z hz hzx) (ht.1 haj) hbj (by omega) (by omega)
        by_cases hbx : b = x
        · subst hbx
          by_cases hzx : z = b
          · rw [hzx]; exact hbj
          simp only [hzx, hax, ite_true, ite_false] at h1 h2
          rcases Nat.lt_or_ge (f z) (f y) with h | h
          · exact hfc j a (hmem a ha hax) y hyX z (hmem z hz hzx) haj (ht.1 hbj) (by omega) h
          · rw [hfi (hmem z hz hzx) hyX (by omega)]
            exact ht.1 hbj
        by_cases hzx : z = x
        · subst hzx
          simp only [hbx, hax, ite_true, ite_false] at h1 h2
          refine ht.2 ?_
          rcases Nat.lt_or_ge (f a) (f y) with h | h
          · exact hfc j a (hmem a ha hax) b (hmem b hb hbx) y hyX haj hbj h (by omega)
          · rw [← hfi (hmem a ha hax) hyX (by omega)]
            exact haj
        simp only [hbx, hax, hzx, ite_false] at h1 h2
        exact hfc j a (hmem a ha hax) b (hmem b hb hbx) z (hmem z hz hzx) haj hbj
          (by omega) (by omega)
    · push Not at h2
      refine ⟨fun v => (Fintype.equivFin V v).val, ?_, ?_⟩
      · intro a _ b _ hab
        exact (Fintype.equivFin V).injective (Fin.ext hab)
      · intro i a ha b hb z _ hai hbi h1 h2'
        have hab : a ≠ b := by rintro rfl; omega
        have := h2 _ i rfl
        have h3 : 1 < (X.filter (· ∈ F i)).card :=
          Finset.one_lt_card.2 ⟨a, by simp [ha, hai], b, by simp [hb, hbi], hab⟩
        omega

/-- `G` is *laminar bipartite*: `G` is bipartite with sides given by `c`, and the neighbourhoods of
any two vertices on the side `c = true` are nested or disjoint. -/
def IsLaminarBipartite (G : SimpleGraph V) : Prop :=
  ∃ c : V → Bool, (∀ u v, G.Adj u v → c u ≠ c v) ∧
    ∀ u v, c u = true → c v = true → G.neighborSet u ⊆ G.neighborSet v ∨
      G.neighborSet v ⊆ G.neighborSet u ∨ Disjoint (G.neighborSet u) (G.neighborSet v)

open Classical in
/-- Laminar bipartite graphs have odd gaps: order the points so that every set is an interval, and
place each set at its depth in the containment order. -/
theorem IsLaminarBipartite.isOddGap [Fintype V] {G : SimpleGraph V}
    (hG : IsLaminarBipartite G) : IsOddGap G := by
  obtain ⟨c, hc, hlam⟩ := hG
  obtain ⟨f, hfi, hfc⟩ := laminar_order (ι := {v : V // c v = true})
    (fun v => G.neighborSet v) (fun i j => hlam i j i.2 j.2) Finset.univ
  have hfinj : ∀ a b, f a = f b → a = b := fun a b h => hfi (by simp) (by simp) h
  have hopp : ∀ u v, G.Adj u v → c u = true → c v = false := by
    intro u v h hu
    have := hc u v h
    rw [hu] at this
    simpa using this.symm
  have hopp' : ∀ u v, G.Adj u v → c u = false → c v = true := by
    intro u v h hu
    have := hc u v h
    rw [hu] at this
    simpa using this.symm
  -- an order on the vertices in which larger neighbourhoods come first
  obtain ⟨g, hginj, hg⟩ : ∃ g : V → ℕ, (∀ a b, g a = g b → a = b) ∧
      ∀ u v, G.neighborSet u ⊂ G.neighborSet v → g v < g u := by
    let n := Fintype.card V
    let e := Fintype.equivFin V
    have he : ∀ v, (e v).val < n := fun v => (e v).2
    have hdeg : ∀ v, (Finset.univ.filter (G.Adj v)).card ≤ n := fun v => Finset.card_le_univ _
    have key : ∀ u v, (Finset.univ.filter (G.Adj u)).card < (Finset.univ.filter (G.Adj v)).card →
        (n - (Finset.univ.filter (G.Adj v)).card) * n + (e v).val <
          (n - (Finset.univ.filter (G.Adj u)).card) * n + (e u).val := by
      intro u v h
      have h1 := Nat.mul_le_mul_right n (show n - (Finset.univ.filter (G.Adj v)).card + 1 ≤
        n - (Finset.univ.filter (G.Adj u)).card by have := hdeg v; omega)
      rw [Nat.succ_mul] at h1
      have := he v
      omega
    refine ⟨fun v => (n - (Finset.univ.filter (G.Adj v)).card) * n + (e v).val, ?_, ?_⟩
    · intro a b hab
      beta_reduce at hab
      rcases lt_trichotomy (Finset.univ.filter (G.Adj a)).card
        (Finset.univ.filter (G.Adj b)).card with h | h | h
      · have := key a b h; omega
      · simp only [h] at hab
        exact e.injective (Fin.ext (by omega))
      · have := key b a h; omega
    · intro u v h
      refine key u v (Finset.card_lt_card ?_)
      rw [Finset.ssubset_iff_subset_ne]
      constructor
      · intro z hz
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
        exact h.1 hz
      · intro heq
        apply h.2
        intro z hz
        have : z ∈ Finset.univ.filter (G.Adj v) := by simpa using hz
        rw [← heq] at this
        simpa using this
  let r : V → ℕ := fun x => (Finset.univ.filter fun z => c z = false ∧ f z < f x).card
  let d : V → ℕ := fun u => (Finset.univ.filter fun v => c v = true ∧
    G.neighborSet u ⊆ G.neighborSet v ∧ g v < g u).card
  have hrmono : ∀ a b, c a = false → f a < f b → r a < r b := by
    intro a b ha h
    refine Finset.card_lt_card ((Finset.ssubset_iff_of_subset ?_).2 ⟨a, ?_, ?_⟩)
    · intro z hz
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
      exact ⟨hz.1, hz.2.trans h⟩
    · simp [ha, h]
    · simp
  have hchain : ∀ x u v, G.Adj x u → G.Adj x v → c x = false → g u < g v →
      G.neighborSet v ⊆ G.neighborSet u := by
    intro x u v hu hv hx huv
    rcases hlam u v (hopp' x u hu hx) (hopp' x v hv hx) with h | h | h
    · by_contra hn
      have := hg u v ⟨h, hn⟩
      omega
    · exact h
    · exact absurd hv.symm (Set.disjoint_left.1 h (show x ∈ G.neighborSet u from hu.symm))
  have hdmono : ∀ x u v, G.Adj x u → G.Adj x v → c x = false → g u < g v → d u < d v := by
    intro x u v hu hv hx huv
    have hs := hchain x u v hu hv hx huv
    refine Finset.card_lt_card ((Finset.ssubset_iff_of_subset ?_).2 ⟨u, ?_, ?_⟩)
    · intro z hz
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
      exact ⟨hz.1, hs.trans hz.2.1, hz.2.2.trans huv⟩
    · simp [hopp' x u hu hx, hs, huv]
    · simp
  refine ⟨c, fun v => if c v = true then (d v : ℤ) else (r v : ℤ), hc, ?_, ?_⟩
  · intro v a ha b hb hab
    cases hv : c v with
    | true =>
      have ha' := hopp v a ha hv
      have hb' := hopp v b hb hv
      simp only [ha', hb', Bool.false_eq_true, ite_false, Nat.cast_inj] at hab
      rcases lt_trichotomy (f a) (f b) with h | h | h
      · have := hrmono a b ha' h; omega
      · exact hfinj a b h
      · have := hrmono b a hb' h; omega
    | false =>
      have ha' := hopp' v a ha hv
      have hb' := hopp' v b hb hv
      simp only [ha', hb', ite_true, Nat.cast_inj] at hab
      rcases lt_trichotomy (g a) (g b) with h | h | h
      · have := hdmono v a b ha hb hv h; omega
      · exact hginj a b h
      · have := hdmono v b a hb ha hv h; omega
  · intro v a b ha hb hab hno
    cases hv : c v with
    | true =>
      have ha' := hopp v a ha hv
      have hb' := hopp v b hb hv
      have hlt : f a < f b := by
        simp only [ha', hb', Bool.false_eq_true, ite_false, Nat.cast_lt] at hab
        rcases lt_trichotomy (f a) (f b) with h | h | h
        · exact h
        · rw [hfinj a b h] at hab; omega
        · have := hrmono b a hb' h; omega
      have hset : (Finset.univ.filter fun z => c z = false ∧ f z < f b) =
          insert a (Finset.univ.filter fun z => c z = false ∧ f z < f a) := by
        ext z
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
        constructor
        · rintro ⟨hz, hzb⟩
          rcases lt_trichotomy (f z) (f a) with h | h | h
          · exact Or.inr ⟨hz, h⟩
          · exact Or.inl (hfinj z a h)
          · exfalso
            have hvz : G.Adj v z := hfc ⟨v, hv⟩ a (by simp) b (by simp) z (by simp) ha hb h hzb
            refine hno z hvz ?_
            simp only [ha', hb', hz, Bool.false_eq_true, ite_false, Nat.cast_lt]
            exact ⟨hrmono a z ha' h, hrmono z b hz hzb⟩
        · rintro (rfl | ⟨hz, hza⟩)
          · exact ⟨ha', hlt⟩
          · exact ⟨hz, hza.trans hlt⟩
      have hrb : r b = r a + 1 := by
        change (Finset.univ.filter fun z => c z = false ∧ f z < f b).card = _
        rw [hset, Finset.card_insert_of_notMem (by simp)]
      simp [ha', hb', hrb]
    | false =>
      have ha' := hopp' v a ha hv
      have hb' := hopp' v b hb hv
      have hlt : g a < g b := by
        simp only [ha', hb', ite_true, Nat.cast_lt] at hab
        rcases lt_trichotomy (g a) (g b) with h | h | h
        · exact h
        · rw [hginj a b h] at hab; omega
        · have := hdmono v b a hb ha hv h; omega
      have hsub := hchain v a b ha hb hv hlt
      have hset : (Finset.univ.filter fun z => c z = true ∧
            G.neighborSet b ⊆ G.neighborSet z ∧ g z < g b) =
          insert a (Finset.univ.filter fun z => c z = true ∧
            G.neighborSet a ⊆ G.neighborSet z ∧ g z < g a) := by
        ext z
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
        constructor
        · rintro ⟨hz, hbz, hzb⟩
          have hvz : G.Adj v z := (hbz (show v ∈ G.neighborSet b from hb.symm) : G.Adj z v).symm
          rcases lt_trichotomy (g z) (g a) with h | h | h
          · exact Or.inr ⟨hz, hchain v z a hvz ha hv h, h⟩
          · exact Or.inl (hginj z a h)
          · exfalso
            refine hno z hvz ?_
            simp only [ha', hb', hz, ite_true, Nat.cast_lt]
            exact ⟨hdmono v a z ha hvz hv h, hdmono v z b hvz hb hv hzb⟩
        · rintro (rfl | ⟨hz, haz, hza⟩)
          · exact ⟨ha', hsub, hlt⟩
          · exact ⟨hz, hsub.trans haz, hza.trans hlt⟩
      have hdb : d b = d a + 1 := by
        change (Finset.univ.filter fun z => c z = true ∧
          G.neighborSet b ⊆ G.neighborSet z ∧ g z < g b).card = _
        rw [hset, Finset.card_insert_of_notMem (by simp)]
      simp [ha', hb', hdb]

/-- **Gallai's bound for laminar bipartite graphs** (incidence graphs of laminar set families, with
repeated sets allowed), in the strong form `⌊n/2⌋`. -/
theorem pathDecomp_laminar [Fintype V] (G : SimpleGraph V) (hG : IsLaminarBipartite G) :
    HasPathDecomp G (Fintype.card V / 2) :=
  pathDecomp_oddGap G hG.isOddGap

/-! ### The inclusions between the classes are strict -/

/-- The graph on `Fin n` with the given list of edges. -/
def listGraph (n : ℕ) (L : List (ℕ × ℕ)) : SimpleGraph (Fin n) where
  Adj u v := u ≠ v ∧ ((u.val, v.val) ∈ L ∨ (v.val, u.val) ∈ L)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

instance (n : ℕ) (L : List (ℕ × ℕ)) : DecidableRel (listGraph n L).Adj := fun u v =>
  inferInstanceAs (Decidable (u ≠ v ∧ ((u.val, v.val) ∈ L ∨ (v.val, u.val) ∈ L)))

/-- An 8-cycle `0 4 1 5 2 6 3 7` together with a vertex `8` joined to `0, 1, 2, 3`. -/
def wheelGraph : SimpleGraph (Fin 9) :=
  listGraph 9 [(0, 4), (4, 1), (1, 5), (5, 2), (2, 6), (6, 3), (3, 7), (7, 0),
    (8, 0), (8, 1), (8, 2), (8, 3)]

/-- The 6-cycle. -/
def hexagon : SimpleGraph (Fin 6) :=
  listGraph 6 [(0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (5, 0)]

/-- The spider with centre `0` and three legs of length two. -/
def spider : SimpleGraph (Fin 7) :=
  listGraph 7 [(0, 1), (0, 2), (0, 3), (1, 4), (2, 5), (3, 6)]

instance : DecidableRel wheelGraph.Adj := inferInstanceAs (DecidableRel (listGraph _ _).Adj)
instance : DecidableRel hexagon.Adj := inferInstanceAs (DecidableRel (listGraph _ _).Adj)
instance : DecidableRel spider.Adj := inferInstanceAs (DecidableRel (listGraph _ _).Adj)

/-- `wheelGraph` has odd gaps. -/
theorem wheelGraph_isOddGap : IsOddGap wheelGraph := by
  refine ⟨fun v => decide (4 ≤ v.val), ![0, 1, 2, 3, 2, 4, 0, 6, 3], by decide, ?_, ?_⟩
  · have : ∀ v a b, wheelGraph.Adj v a → wheelGraph.Adj v b →
        (![0, 1, 2, 3, 2, 4, 0, 6, 3] : Fin 9 → ℤ) a = ![0, 1, 2, 3, 2, 4, 0, 6, 3] b → a = b := by
      decide
    exact fun v a ha b hb hab => this v a b ha hb hab
  · decide

/-- If `v` has exactly the neighbours `a ≠ b`, and there are odd gaps, then the positions of `a` and
`b` have different parity. -/
lemma odd_of_two {G : SimpleGraph V} {f : V → ℤ} {v a b : V}
    (hf : Set.InjOn f (G.neighborSet v))
    (hodd : ∀ v a b, G.Adj v a → G.Adj v b → f a < f b →
      (∀ w, G.Adj v w → ¬ (f a < f w ∧ f w < f b)) → Odd (f b - f a))
    (ha : G.Adj v a) (hb : G.Adj v b) (hab : a ≠ b) (hall : ∀ w, G.Adj v w → w = a ∨ w = b) :
    (f a - f b) % 2 = 1 := by
  rcases lt_trichotomy (f a) (f b) with h | h | h
  · have := hodd v a b ha hb h (fun w hw => by rcases hall w hw with rfl | rfl <;> omega)
    rw [Int.odd_iff] at this
    omega
  · exact absurd (hf ha hb h) hab
  · have := hodd v b a hb ha h (fun w hw => by rcases hall w hw with rfl | rfl <;> omega)
    rw [Int.odd_iff] at this
    omega

/-- If `v` has exactly the neighbours `a ≠ b` in a locally biconvex graph, their positions are
consecutive. -/
lemma consecutive_of_two {G : SimpleGraph V} {f : V → ℤ} {v a b : V}
    (hf : Set.InjOn f (G.neighborSet v)) (hconv : (f '' G.neighborSet v).OrdConnected)
    (ha : G.Adj v a) (hb : G.Adj v b) (hab : a ≠ b) (hall : ∀ w, G.Adj v w → w = a ∨ w = b) :
    f a = f b + 1 ∨ f b = f a + 1 := by
  rcases lt_trichotomy (f a) (f b) with h | h | h
  · obtain ⟨w, hw, hwf⟩ := hconv.out (Set.mem_image_of_mem f ha) (Set.mem_image_of_mem f hb)
      (show f a + 1 ∈ Set.Icc (f a) (f b) from ⟨by omega, by omega⟩)
    rcases hall w hw with rfl | rfl <;> omega
  · exact absurd (hf ha hb h) hab
  · obtain ⟨w, hw, hwf⟩ := hconv.out (Set.mem_image_of_mem f hb) (Set.mem_image_of_mem f ha)
      (show f b + 1 ∈ Set.Icc (f b) (f a) from ⟨by omega, by omega⟩)
    rcases hall w hw with rfl | rfl <;> omega

/-- `wheelGraph` is not locally biconvex, whatever the positions and the sides. -/
theorem wheelGraph_not_isLocallyBiconvex : ¬ IsLocallyBiconvex wheelGraph := by
  rintro ⟨c, f, -, hf⟩
  have h4 := consecutive_of_two (v := 4) (a := 0) (b := 1) (hf 4).1 (hf 4).2
    (by decide) (by decide) (by decide) (by decide)
  have h5 := consecutive_of_two (v := 5) (a := 1) (b := 2) (hf 5).1 (hf 5).2
    (by decide) (by decide) (by decide) (by decide)
  have h6 := consecutive_of_two (v := 6) (a := 2) (b := 3) (hf 6).1 (hf 6).2
    (by decide) (by decide) (by decide) (by decide)
  have h7 := consecutive_of_two (v := 7) (a := 3) (b := 0) (hf 7).1 (hf 7).2
    (by decide) (by decide) (by decide) (by decide)
  have h02 : f 0 ≠ f 2 := fun h => absurd
    ((hf 8).1 (show wheelGraph.Adj 8 0 by decide) (show wheelGraph.Adj 8 2 by decide) h) (by decide)
  have h13 : f 1 ≠ f 3 := fun h => absurd
    ((hf 8).1 (show wheelGraph.Adj 8 1 by decide) (show wheelGraph.Adj 8 3 by decide) h) (by decide)
  omega

/-- `wheelGraph` is not biconvex. -/
theorem wheelGraph_not_isBiconvex : ¬ IsBiconvex wheelGraph :=
  fun h => wheelGraph_not_isLocallyBiconvex h.isLocallyBiconvex

/-- The hexagon is sign-alternating. -/
theorem hexagon_isSignAlternating : IsSignAlternating hexagon := by
  refine ⟨fun v => decide (v.val % 2 = 1), fun v => v.val,
    fun a b => a.val / 2 = b.val / 2, by decide, ?_, ?_, ?_⟩
  · intro v a _ b _ hab
    exact Fin.ext (Int.ofNat_inj.1 hab)
  · exact fun a b => eq_comm
  · decide

/-- The hexagon does not have odd gaps, whatever the positions and the sides. -/
theorem hexagon_not_isOddGap : ¬ IsOddGap hexagon := by
  rintro ⟨c, f, -, hf, hodd⟩
  have h1 := odd_of_two (v := 1) (a := 0) (b := 2) (hf 1) hodd
    (by decide) (by decide) (by decide) (by decide)
  have h3 := odd_of_two (v := 3) (a := 2) (b := 4) (hf 3) hodd
    (by decide) (by decide) (by decide) (by decide)
  have h5 := odd_of_two (v := 5) (a := 4) (b := 0) (hf 5) hodd
    (by decide) (by decide) (by decide) (by decide)
  omega

/-- The spider is laminar bipartite. -/
theorem spider_isLaminarBipartite : IsLaminarBipartite spider := by
  refine ⟨fun v => decide (v.val = 0 ∨ 4 ≤ v.val), by decide, ?_⟩
  have : ∀ u v : Fin 7, decide (u.val = 0 ∨ 4 ≤ u.val) = true →
      decide (v.val = 0 ∨ 4 ≤ v.val) = true →
      (∀ z, spider.Adj u z → spider.Adj v z) ∨ (∀ z, spider.Adj v z → spider.Adj u z) ∨
        ∀ z, spider.Adj u z → ¬ spider.Adj v z := by decide
  intro u v hu hv
  exact (this u v hu hv).imp id (Or.imp id fun h => Set.disjoint_left.2 h)

/-- The spider is not biconvex, whatever the positions and the sides. -/
theorem spider_not_isBiconvex : ¬ IsBiconvex spider := by
  rintro ⟨c, f, hc, hinj, hconv⟩
  have side : ∀ v a b, spider.Adj v a → spider.Adj v b → c a = c b := by
    intro v a b ha hb
    have h1 := hc v a ha
    have h2 := hc v b hb
    revert h1 h2
    cases c v <;> cases c a <;> cases c b <;> simp
  have c4 : c 4 = c 0 := side 1 4 0 (by decide) (by decide)
  have c5 : c 5 = c 0 := side 2 5 0 (by decide) (by decide)
  have c6 : c 6 = c 0 := side 3 6 0 (by decide) (by decide)
  have ne : ∀ a b, c a = c 0 → c b = c 0 → a ≠ b → f a ≠ f b :=
    fun a b ha hb hab h => hab (hinj a b (ha.trans hb.symm) h)
  have n04 := ne 0 4 rfl c4 (by decide)
  have n05 := ne 0 5 rfl c5 (by decide)
  have n06 := ne 0 6 rfl c6 (by decide)
  have n45 := ne 4 5 c4 c5 (by decide)
  have n46 := ne 4 6 c4 c6 (by decide)
  have n56 := ne 5 6 c5 c6 (by decide)
  have btw : ∀ v b z, spider.Adj v 0 → spider.Adj v b → c b = c 0 → c z = c 0 →
      ¬ spider.Adj v z → ¬ (f 0 < f z ∧ f z < f b) ∧ ¬ (f b < f z ∧ f z < f 0) :=
    fun v b z h0 hb cb cz hn => ⟨fun h => hn (hconv v 0 b z h0 hb cz h.1 h.2),
      fun h => hn (hconv v b 0 z hb h0 (cz.trans cb.symm) h.1 h.2)⟩
  have b1 := btw 1 4 5 (by decide) (by decide) c4 c5 (by decide)
  have b2 := btw 1 4 6 (by decide) (by decide) c4 c6 (by decide)
  have b3 := btw 2 5 4 (by decide) (by decide) c5 c4 (by decide)
  have b4 := btw 2 5 6 (by decide) (by decide) c5 c6 (by decide)
  have b5 := btw 3 6 4 (by decide) (by decide) c6 c4 (by decide)
  have b6 := btw 3 6 5 (by decide) (by decide) c6 c5 (by decide)
  -- two of the three outer positions lie on the same side of `f 0`
  have two : ∀ p q : ℤ, p ≠ q → ¬ (f 0 < q ∧ q < p) ∧ ¬ (p < q ∧ q < f 0) →
      ¬ (f 0 < p ∧ p < q) ∧ ¬ (q < p ∧ p < f 0) → f 0 ≠ p → f 0 ≠ q →
      (f 0 < p ↔ q < f 0) := by
    intro p q _ _ _ _ _
    omega
  have t45 := two _ _ n45 b1 b3 n04 n05
  have t46 := two _ _ n46 b2 b5 n04 n06
  have t56 := two _ _ n56 b4 b6 n05 n06
  clear b1 b2 b3 b4 b5 b6 n45 n46 n56
  omega

/-- Bound for `wheelGraph`: nine vertices, at most four paths. -/
theorem wheelGraph_pathDecomp : HasPathDecomp wheelGraph 4 := by
  simpa using pathDecomp_oddGap wheelGraph wheelGraph_isOddGap

/-! ### Closure under odd blow-ups -/

/-- **Odd blow-ups.** Replace every vertex `w` of a sign-alternating graph `G` by an odd number of
independent copies (the fibre of `w` under `π`), and every edge by all edges between the copies.
The result is again sign-alternating. The numbers of copies may differ from vertex to vertex. -/
theorem IsSignAlternating.oddBlowup {W : Type*} [Fintype V] {G : SimpleGraph W} (π : V → W)
    (hG : IsSignAlternating G) (hπ : ∀ w, Odd (Nat.card {v // π v = w})) :
    IsSignAlternating (G.comap π) := by
  classical
  obtain ⟨c, f, σ, hc, hf, hσ, halt⟩ := hG
  let e := Fintype.equivFin V
  let n : ℤ := Fintype.card V
  have he : ∀ v, ((e v).val : ℤ) < n := fun v => Int.ofNat_lt.2 (e v).2
  let g : V → ℤ := fun v => f (π v) * n + (e v).val
  let r : V → ℕ := fun v => (Finset.univ.filter fun z => π z = π v ∧ e z < e v).card
  have hodd : ∀ w, Odd (Finset.univ.filter fun v => π v = w).card := by
    intro w
    have := hπ w
    rwa [Nat.card_eq_fintype_card, Fintype.card_subtype] at this
  have hsurj : ∀ w, ∃ v, π v = w := by
    intro w
    obtain ⟨v, hv⟩ := Finset.card_pos.1 (hodd w).pos
    exact ⟨v, (Finset.mem_filter.1 hv).2⟩
  have hglt : ∀ a b, f (π a) < f (π b) → g a < g b := by
    intro a b h
    have h1 : (f (π a) + 1) * n ≤ f (π b) * n :=
      mul_le_mul_of_nonneg_right (by omega) (by positivity)
    have h2 := he a
    change f (π a) * n + (e a).val < f (π b) * n + (e b).val
    rw [add_mul, one_mul] at h1
    omega
  have hgeq : ∀ a b, π a = π b → (g a < g b ↔ e a < e b) := by
    intro a b h
    change f (π a) * n + (e a).val < f (π b) * n + (e b).val ↔ _
    rw [h, Fin.lt_def]
    omega
  refine ⟨fun v => c (π v), g, fun a b => (σ (π a) (π b) ↔ Even (r a + r b)),
    fun u v h => hc _ _ h, ?_, ?_, ?_⟩
  · intro v a ha b hb hab
    rcases lt_trichotomy (f (π a)) (f (π b)) with h | h | h
    · have := hglt a b h; omega
    · have h' := hf (π v) ha hb h
      have h1 := hgeq a b h'
      have h2 := hgeq b a h'.symm
      rw [hab] at h1 h2
      simp only [lt_irrefl, false_iff, not_lt] at h1 h2
      exact e.injective (le_antisymm h2 h1)
    · have := hglt b a h; omega
  · intro a b
    simp only [hσ (π a) (π b), add_comm (r a)]
  · intro v a b ha hb hab hno
    have ha' : G.Adj (π v) (π a) := ha
    have hb' : G.Adj (π v) (π b) := hb
    by_cases h : π a = π b
    · have hlt := (hgeq a b h).1 hab
      have hset : (Finset.univ.filter fun z => π z = π b ∧ e z < e b) =
          insert a (Finset.univ.filter fun z => π z = π a ∧ e z < e a) := by
        ext z
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
        constructor
        · rintro ⟨hz, hzb⟩
          rcases lt_trichotomy (e z) (e a) with h' | h' | h'
          · exact Or.inr ⟨hz.trans h.symm, h'⟩
          · exact Or.inl (e.injective h')
          · refine absurd ⟨(hgeq a z (h.trans hz.symm)).2 h', (hgeq z b hz).2 hzb⟩ (hno z ?_)
            change G.Adj (π v) (π z)
            rw [hz]; exact hb'
        · rintro (rfl | ⟨hz, hza⟩)
          · exact ⟨h, hlt⟩
          · exact ⟨hz.trans h, hza.trans hlt⟩
      have hr : r b = r a + 1 := by
        change (Finset.univ.filter fun z => π z = π b ∧ e z < e b).card = _
        rw [hset, Finset.card_insert_of_notMem (by simp)]
      simp only [h, hr, ← add_assoc, Nat.even_add_one]
      tauto
    · have hlt : f (π a) < f (π b) := by
        rcases lt_trichotomy (f (π a)) (f (π b)) with h' | h' | h'
        · exact h'
        · exact absurd (hf (π v) ha hb h') h
        · have := hglt b a h'; omega
      have hs := halt (π v) (π a) (π b) ha hb hlt fun w hw hw' => by
        obtain ⟨z, rfl⟩ := hsurj w
        exact hno z hw ⟨hglt a z hw'.1, hglt z b hw'.2⟩
      have hb0 : r b = 0 := by
        refine Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 ?_)
        rintro z - ⟨hz, hzb⟩
        refine hno z ?_ ⟨hglt a z (by rw [hz]; exact hlt), (hgeq z b hz).2 hzb⟩
        change G.Adj (π v) (π z)
        rw [hz]; exact hb'
      have hset : (Finset.univ.filter fun z => π z = π a) =
          insert a (Finset.univ.filter fun z => π z = π a ∧ e z < e a) := by
        ext z
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
        constructor
        · intro hz
          rcases lt_trichotomy (e z) (e a) with h' | h' | h'
          · exact Or.inr ⟨hz, h'⟩
          · exact Or.inl (e.injective h')
          · refine absurd ⟨(hgeq a z hz.symm).2 h', hglt z b (by rw [hz]; exact hlt)⟩ (hno z ?_)
            change G.Adj (π v) (π z)
            rw [hz]; exact ha'
        · rintro (rfl | hz)
          · rfl
          · exact hz.1
      have hra : Even (r a) := by
        have h1 := hodd (π a)
        rw [hset, Finset.card_insert_of_notMem (by simp)] at h1
        exact Nat.not_odd_iff_even.1 fun h2 => (Nat.not_even_iff_odd.2 h1) h2.add_one
      simp only [hb0, add_zero, Nat.even_add, hra, iff_true]
      tauto

/-- Even cycles are sign-alternating: give consecutive edges opposite signs. -/
theorem isSignAlternating_evenCycle (k : ℕ) (hk : 2 ≤ k) :
    IsSignAlternating (cycleGraph (2 * k)) := by
  have hadj : ∀ u v : Fin (2 * k), (cycleGraph (2 * k)).Adj u v →
      v.val = u.val + 1 ∨ u.val = v.val + 1 ∨ (u.val = 0 ∧ v.val = 2 * k - 1) ∨
        (v.val = 0 ∧ u.val = 2 * k - 1) := by
    intro u v h
    rw [cycleGraph_adj'] at h
    have hu := u.2
    have hv := v.2
    rcases h with h | h
    · rcases le_or_gt v u with h' | h'
      · rw [Fin.sub_val_of_le h'] at h; rw [Fin.le_def] at h'; omega
      · rw [Fin.coe_sub_iff_lt.2 h'] at h; rw [Fin.lt_def] at h'; omega
    · rcases le_or_gt u v with h' | h'
      · rw [Fin.sub_val_of_le h'] at h; rw [Fin.le_def] at h'; omega
      · rw [Fin.coe_sub_iff_lt.2 h'] at h; rw [Fin.lt_def] at h'; omega
  refine ⟨fun v => decide (v.val % 2 = 1), fun v => v.val, fun a b => a.val / 2 = b.val / 2,
    ?_, ?_, fun _ _ => eq_comm, ?_⟩
  · intro u v h
    have := hadj u v h
    have : v.val % 2 = 1 ↔ ¬ u.val % 2 = 1 := by omega
    by_cases h1 : u.val % 2 = 1 <;> simp [this, h1]
  · intro v a _ b _ hab
    exact Fin.ext (Int.ofNat_inj.1 hab)
  · intro v a b ha hb hab _
    have h1 := hadj v a ha
    have h2 := hadj v b hb
    have := v.2
    have h3 : a.val < b.val := Int.ofNat_lt.1 hab
    change v.val / 2 = a.val / 2 ↔ ¬ v.val / 2 = b.val / 2
    omega

/-- **Odd blow-ups of even cycles** satisfy Gallai's bound in the strong form `⌊n/2⌋`. The numbers of
copies of the vertices must be odd, but may all be different. -/
theorem pathDecomp_oddBlowup_evenCycle [Fintype V] (k : ℕ) (hk : 2 ≤ k) (π : V → Fin (2 * k))
    (hπ : ∀ w, Odd (Nat.card {v // π v = w})) :
    HasPathDecomp ((cycleGraph (2 * k)).comap π) (Fintype.card V / 2) :=
  pathDecomp_signAlternating _ ((isSignAlternating_evenCycle k hk).oddBlowup π hπ)

/-! ### Blow-ups of forests with arbitrary part sizes -/

/-- Auxiliary: the vertices of `T` carry integer blocks `[p x, p x + m x)` such that at every vertex
the blocks of its neighbours are disjoint and follow each other without holes. -/
def IsBlockTiled {W : Type*} (T : SimpleGraph W) (m : W → ℕ) : Prop :=
  ∃ (c : W → Bool) (p : W → ℤ), (∀ u v, T.Adj u v → c u ≠ c v) ∧
    (∀ w x y, T.Adj w x → T.Adj w y → x ≠ y → p x + m x ≤ p y ∨ p y + m y ≤ p x) ∧
    ∀ w x y, T.Adj w x → T.Adj w y → p x < p y →
      (∀ z, T.Adj w z → ¬ (p x < p z ∧ p z < p y)) → p y = p x + m x

lemma IsBlockTiled.of_bridge {W : Type*} [Finite W] {T : SimpleGraph W} {m : W → ℕ}
    (hm : ∀ w, 0 < m w) {u v : W} (huv : T.Adj u v)
    (hbr : ¬ (T.deleteEdges {s(u, v)}).Reachable u v)
    (hT : IsBlockTiled (T.deleteEdges {s(u, v)}) m) : IsBlockTiled T m := by
  classical
  obtain ⟨c, p, hc, hdis, hcon⟩ := hT
  set H := T.deleteEdges {s(u, v)} with hH
  have hadj : ∀ x a, T.Adj x a → H.Adj x a ∨ (x = u ∧ a = v) ∨ (x = v ∧ a = u) := by
    intro x a h
    by_cases he : s(x, a) = s(u, v)
    · exact Or.inr (Sym2.eq_iff.1 he)
    · exact Or.inl (by rw [hH, deleteEdges_adj]; exact ⟨h, by simpa using he⟩)
  have hle : ∀ x a, H.Adj x a → T.Adj x a := fun x a h => deleteEdges_le _ h
  have hP : ∀ x a, H.Adj x a → (H.Reachable u x ↔ H.Reachable u a) := fun x a h =>
    ⟨fun h' => h'.trans h.reachable, fun h' => h'.trans h.symm.reachable⟩
  have hPu : H.Reachable u u := Reachable.refl u
  have huv' : u ≠ v := huv.ne
  -- the free position just after the neighbours of `u`, and the first position used at `v`
  obtain ⟨τ, hτ, hτ'⟩ : ∃ τ : ℤ, (∀ a, H.Adj u a → p a + m a ≤ τ) ∧
      ∀ a, H.Adj u a → (∀ w, H.Adj u w → p w ≤ p a) → τ = p a + m a := by
    by_cases h : (H.neighborSet u).Nonempty
    · obtain ⟨a, ha, hmax⟩ := Set.exists_max_image _ p (Set.toFinite _) h
      refine ⟨p a + m a, fun b hb => ?_, fun b hb hb' => ?_⟩
      · by_cases hab : a = b
        · rw [hab]
        · have := hmax b hb
          have := hm b
          rcases hdis u a b ha hb hab with h | h <;> have := hm a <;> omega
      · by_cases hab : a = b
        · rw [hab]
        · have := hmax b hb
          have := hb' a ha
          have := hm a
          have := hm b
          rcases hdis u a b ha hb hab with h | h <;> omega
    · have : ∀ a, ¬ H.Adj u a := fun a ha => h ⟨a, ha⟩
      exact ⟨0, fun a ha => absurd ha (this a), fun a ha => absurd ha (this a)⟩
  obtain ⟨β, hβ, hβ'⟩ : ∃ β : ℤ, (∀ a, H.Adj v a → β ≤ p a) ∧
      ∀ a, H.Adj v a → (∀ w, H.Adj v w → p a ≤ p w) → p a = β := by
    by_cases h : (H.neighborSet v).Nonempty
    · obtain ⟨a, ha, hmin⟩ := Set.exists_min_image _ p (Set.toFinite _) h
      exact ⟨p a, fun b hb => hmin b hb, fun b hb hb' => le_antisymm (hb' a ha) (hmin b hb)⟩
    · have : ∀ a, ¬ H.Adj v a := fun a ha => h ⟨a, ha⟩
      exact ⟨0, fun a ha => absurd ha (this a), fun a ha => absurd ha (this a)⟩
  obtain ⟨p', pin, psame, popp⟩ : ∃ p' : W → ℤ, (∀ x, H.Reachable u x → p' x = p x) ∧
      (∀ x, ¬ H.Reachable u x → c x = c v → p' x = p x + (τ - p v)) ∧
      ∀ x, ¬ H.Reachable u x → c x ≠ c v → p' x = p x + (p u + m u - β) := by
    refine ⟨fun x => if H.Reachable u x then p x else if c x = c v then p x + (τ - p v)
      else p x + (p u + m u - β), ?_, ?_, ?_⟩
    · intro x hx; simp [hx]
    · intro x hx h; simp [hx, h]
    · intro x hx h; simp [hx, h]
  have hpv : p' v = τ := by rw [psame v hbr rfl]; ring
  have hpu : p' u = p u := pin u hPu
  have hNu : ∀ a, H.Adj u a → p' a = p a := fun a ha => pin a ha.reachable
  have hNv : ∀ b, H.Adj v b → p' b = p b + (p u + m u - β) := fun b hb =>
    popp b (fun h => hbr ((hP v b hb).2 h)) (hc v b hb).symm
  -- old neighbours of a vertex are shifted by the same amount
  have hshift : ∀ x, ∃ d, ∀ a, H.Adj x a → p' a = p a + d := by
    intro x
    by_cases hx : H.Reachable u x
    · exact ⟨0, fun a ha => by rw [pin a ((hP x a ha).1 hx), add_zero]⟩
    · by_cases hcx : c x = c v
      · refine ⟨_, fun a ha => popp a (fun h => hx ((hP x a ha).2 h)) ?_⟩
        rw [← hcx]; exact (hc x a ha).symm
      · refine ⟨_, fun a ha => psame a (fun h => hx ((hP x a ha).2 h)) ?_⟩
        have := hc x a ha
        revert this hcx
        cases c x <;> cases c a <;> cases c v <;> simp
  refine ⟨fun x => if H.Reachable u x then c x else (c x ^^ (c u == c v)), p', ?_, ?_, ?_⟩
  · intro x a h
    rcases hadj x a h with h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have := hc x a h
      by_cases hx : H.Reachable u x
      · simpa [hx, (hP x a h).1 hx] using this
      · have ha : ¬ H.Reachable u a := fun h' => hx ((hP x a h).2 h')
        simpa [hx, ha] using this
    · simp only [hPu, hbr, ite_true, ite_false]
      cases c x <;> cases c a <;> simp
    · simp only [hPu, hbr, ite_true, ite_false]
      cases c x <;> cases c a <;> simp
  · intro x a b ha hb hab
    rcases hadj x a ha with ha' | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      rcases hadj x b hb with hb' | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · obtain ⟨d, hd⟩ := hshift x
      rw [hd a ha', hd b hb']
      have := hdis x a b ha' hb' hab
      omega
    · subst h1 h2; rw [hpv, hNu a ha']; exact Or.inl (hτ a ha')
    · subst h1 h2; rw [hpu, hNv a ha']; have := hβ a ha'; omega
    · rw [hpv, hNu b hb']; exact Or.inr (hτ b hb')
    · exact absurd h2.symm hab
    · exact absurd h1 huv'
    · rw [hpu, hNv b hb']; have := hβ b hb'; omega
    · exact absurd h1.symm huv'
    · exact absurd h2.symm hab
  · intro x a b ha hb hab hno
    rcases hadj x a ha with ha' | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      rcases hadj x b hb with hb' | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · obtain ⟨d, hd⟩ := hshift x
      rw [hd a ha', hd b hb'] at hab ⊢
      have := hcon x a b ha' hb' (by omega) fun w hw h =>
        hno w (hle x w hw) (by rw [hd a ha', hd b hb', hd w hw]; omega)
      omega
    · subst h1 h2
      rw [hpv, hNu a ha']
      refine hτ' a ha' fun w hw => ?_
      by_contra hlt
      refine hno w (hle x w hw) ?_
      rw [hNu a ha', hNu w hw, hpv]
      have := hτ w hw
      have := hm w
      omega
    · subst h1 h2; rw [hpu, hNv a ha'] at hab; have := hβ a ha'; omega
    · rw [hpv, hNu b hb'] at hab; have := hτ b hb'; omega
    · subst h2; omega
    · exact absurd h1 huv'
    · have := hβ' b hb' fun w hw => by
        by_contra hlt
        refine hno w (hle x w hw) ?_
        rw [hNv b hb', hNv w hw, hpu]
        have := hβ w hw
        have := hm a
        omega
      rw [hpu, hNv b hb']
      omega
    · exact absurd h1.symm huv'
    · subst h2; omega

lemma isBlockTiled_of_isAcyclic {W : Type*} [Finite W] (T : SimpleGraph W) (hT : T.IsAcyclic)
    (m : W → ℕ) (hm : ∀ w, 0 < m w) : IsBlockTiled T m := by
  obtain ⟨n, hn⟩ : ∃ n, T.edgeSet.ncard = n := ⟨_, rfl⟩
  induction n using Nat.strong_induction_on generalizing T with
  | ind n ih =>
    by_cases h : ∃ u v, T.Adj u v
    · obtain ⟨u, v, huv⟩ := h
      have hb := (isBridge_iff.1 (isAcyclic_iff_forall_adj_isBridge.1 hT huv))
      refine IsBlockTiled.of_bridge hm huv hb ?_
      refine ih _ ?_ _ (hT.anti (deleteEdges_le _)) rfl
      rw [← hn]
      refine Set.ncard_lt_ncard (edgeSet_ssubset_edgeSet.2 ?_) (Set.toFinite _)
      refine lt_of_le_of_ne (deleteEdges_le _) fun heq => ?_
      rw [← heq, deleteEdges_adj] at huv
      exact huv.2 rfl
    · push Not at h
      exact ⟨fun _ => true, fun _ => 0, fun u v huv => absurd huv (h u v),
        fun w x _ hx => absurd hx (h w x), fun w x _ hx => absurd hx (h w x)⟩

/-- Number the points of every fibre of `π` by `0, 1, 2, …`. -/
lemma exists_fibre_rank {W : Type*} [Fintype V] (π : V → W) :
    ∃ r : V → ℕ, (∀ a b, π a = π b → r a = r b → a = b) ∧
      (∀ a, r a < Nat.card {v // π v = π a}) ∧
      ∀ w, ∀ k < Nat.card {v // π v = w}, ∃ b, π b = w ∧ r b = k := by
  classical
  let E : ∀ w, {v // π v = w} ≃ Fin (Nat.card {v // π v = w}) := fun w => Finite.equivFin _
  have key : ∀ w a (h : π a = w), (E w ⟨a, h⟩).val = (E (π a) ⟨a, rfl⟩).val := by
    rintro w a rfl; rfl
  refine ⟨fun v => (E (π v) ⟨v, rfl⟩).val, ?_, fun a => (E (π a) ⟨a, rfl⟩).2, ?_⟩
  · intro a b h hab
    beta_reduce at hab
    rw [← key (π b) a h] at hab
    exact congrArg Subtype.val ((E (π b)).injective (Fin.ext hab))
  · intro w k hk
    refine ⟨((E w).symm ⟨k, hk⟩).1, ((E w).symm ⟨k, hk⟩).2, ?_⟩
    beta_reduce
    rw [← key w _ ((E w).symm ⟨k, hk⟩).2]
    simp

lemma isOddGap_comap_of_isBlockTiled {W : Type*} [Fintype V] {T : SimpleGraph W} (π : V → W)
    (hπ : Function.Surjective π) (hT : IsBlockTiled T fun w => Nat.card {v // π v = w}) :
    IsOddGap (T.comap π) := by
  obtain ⟨c, p, hc, hdis, hcon⟩ := hT
  beta_reduce at hdis hcon
  obtain ⟨r, hrinj, hrlt, hrsurj⟩ := exists_fibre_rank π
  have hpos : ∀ w, 0 < Nat.card {v // π v = w} := by
    intro w
    obtain ⟨v, rfl⟩ := hπ w
    exact (Nat.zero_le _).trans_lt (hrlt v)
  refine ⟨fun v => c (π v), fun v => p (π v) + r v, fun u v h => hc _ _ h, ?_, ?_⟩
  · intro v a ha b hb hab
    beta_reduce at hab
    by_cases h : π a = π b
    · rw [h] at hab
      exact hrinj a b h (by omega)
    · have h1 := hrlt a
      have h2 := hrlt b
      rcases hdis (π v) (π a) (π b) ha hb h with h' | h' <;> omega
  · intro v a b ha hb hab hno
    beta_reduce at hab
    have h1 := hrlt a
    have h2 := hrlt b
    have ha' : T.Adj (π v) (π a) := ha
    have hb' : T.Adj (π v) (π b) := hb
    have hno' : ∀ z, T.Adj (π v) (π z) →
        ¬ (p (π a) + r a < p (π z) + r z ∧ p (π z) + r z < p (π b) + r b) := hno
    suffices h : p (π b) + r b - (p (π a) + r a) = 1 by rw [h]; exact odd_one
    by_cases h : π a = π b
    · rw [h] at hab h1 ⊢
      by_contra hne
      obtain ⟨z, hz, hzr⟩ := hrsurj (π b) (r a + 1) (by omega)
      refine hno' z (hz ▸ hb') ?_
      rw [h, hz, hzr]
      omega
    · have hlt : p (π a) + Nat.card {v // π v = π a} ≤ p (π b) := by
        rcases hdis (π v) (π a) (π b) ha hb h with h' | h' <;> omega
      have hra : r a + 1 = Nat.card {v // π v = π a} := by
        by_contra hne
        obtain ⟨z, hz, hzr⟩ := hrsurj (π a) (r a + 1) (by omega)
        refine hno' z (hz ▸ ha') ?_
        rw [hz, hzr]
        omega
      have hrb : r b = 0 := by
        by_contra hne
        obtain ⟨z, hz, hzr⟩ := hrsurj (π b) 0 (hpos _)
        refine hno' z (hz ▸ hb') ?_
        rw [hz, hzr]
        omega
      have := hcon (π v) (π a) (π b) ha hb (by have := hpos (π a); omega) fun w hw hw' => by
        obtain ⟨z, hz, hzr⟩ := hrsurj w 0 (hpos w)
        refine hno' z (hz ▸ hw) ?_
        rw [hz, hzr, hrb]
        rcases hdis (π v) (π a) w ha hw (by rintro rfl; omega) with h' | h' <;> omega
      omega

/-- **Blow-ups of forests** have odd gaps. Here `T` is a forest, `π : V → W` is any map, and
`T.comap π` is the graph in which `a b` are adjacent when `π a, π b` are adjacent in `T`: vertex `w`
of `T` is replaced by an independent set, the fibre of `w`, of arbitrary (possibly zero) size. -/
theorem isOddGap_forestBlowup {W : Type*} [Fintype V] (T : SimpleGraph W) (hT : T.IsAcyclic)
    (π : V → W) : IsOddGap (T.comap π) := by
  classical
  let ρ : V → Set.range π := fun v => ⟨π v, v, rfl⟩
  have hρ : Function.Surjective ρ := by
    rintro ⟨_, v, rfl⟩
    exact ⟨v, rfl⟩
  have hacyc : (T.comap (Subtype.val : Set.range π → W)).IsAcyclic :=
    hT.comap ⟨Subtype.val, fun h => h⟩ Subtype.val_injective
  have hfin : Finite (Set.range π) := Set.toFinite _
  have key := isOddGap_comap_of_isBlockTiled ρ hρ (isBlockTiled_of_isAcyclic _ hacyc _ fun w => by
    obtain ⟨v, rfl⟩ := hρ w
    have : Nonempty {x // ρ x = ρ v} := ⟨⟨v, rfl⟩⟩
    exact Nat.card_pos)
  exact key

/-- **Gallai's bound for blow-ups of forests**, in the strong form `⌊n/2⌋`. The parts may have
arbitrary sizes. -/
theorem pathDecomp_forestBlowup {W : Type*} [Fintype V] (T : SimpleGraph W) (hT : T.IsAcyclic)
    (π : V → W) : HasPathDecomp (T.comap π) (Fintype.card V / 2) :=
  pathDecomp_oddGap _ (isOddGap_forestBlowup T hT π)

/-! ### Gluing at a vertex -/

/-- **Gluing at a vertex.** If `G₁` and `G₂` are sign-alternating and `w` is the only vertex that
has edges in both, then their union is sign-alternating. -/
theorem IsSignAlternating.glue [Finite V] {G₁ G₂ : SimpleGraph V} (w : V)
    (h₁ : IsSignAlternating G₁) (h₂ : IsSignAlternating G₂)
    (hw : ∀ x a b, G₁.Adj x a → G₂.Adj x b → x = w) : IsSignAlternating (G₁ ⊔ G₂) := by
  classical
  obtain ⟨c₁, f₁, σ₁, hc₁, hf₁, hσ₁, halt₁⟩ := h₁
  obtain ⟨c₂, f₂, σ₂, hc₂, hf₂, hσ₂, halt₂⟩ := h₂
  obtain ⟨M, hM⟩ : ∃ M : ℤ, ∀ x, f₁ x ≤ M := by
    obtain ⟨M, hM⟩ := (Set.finite_range f₁).bddAbove
    exact ⟨M, fun v => hM ⟨v, rfl⟩⟩
  obtain ⟨m, hm⟩ : ∃ m : ℤ, ∀ x, m ≤ f₂ x := by
    obtain ⟨m, hm⟩ := (Set.finite_range f₂).bddBelow
    exact ⟨m, fun v => hm ⟨v, rfl⟩⟩
  obtain ⟨s, hs⟩ : ∃ s : Prop, ∀ a, G₁.Adj w a → (∀ z, G₁.Adj w z → f₁ z ≤ f₁ a) →
      (σ₁ w a ↔ ¬ s) := by
    refine ⟨∀ a, G₁.Adj w a → (∀ z, G₁.Adj w z → f₁ z ≤ f₁ a) → ¬ σ₁ w a, fun a ha hmax => ?_⟩
    refine ⟨fun h h' => h' a ha hmax h, fun h => ?_⟩
    push Not at h
    obtain ⟨b, hb, hbmax, hsb⟩ := h
    rwa [hf₁ w ha hb (le_antisymm (hbmax a ha) (hmax b hb))]
  obtain ⟨t, ht⟩ : ∃ t : Prop, ∀ a, G₂.Adj w a → (∀ z, G₂.Adj w z → f₂ a ≤ f₂ z) →
      (σ₂ w a ↔ ¬ t) := by
    refine ⟨∀ a, G₂.Adj w a → (∀ z, G₂.Adj w z → f₂ a ≤ f₂ z) → ¬ σ₂ w a, fun a ha hmin => ?_⟩
    refine ⟨fun h h' => h' a ha hmin h, fun h => ?_⟩
    push Not at h
    obtain ⟨b, hb, hbmin, hsb⟩ := h
    rwa [hf₂ w ha hb (le_antisymm (hmin b hb) (hbmin a ha))]
  -- positions: `G₁` keeps its own, the two sides of `G₂` are shifted separately
  obtain ⟨f, hfin, hfw, hfB⟩ : ∃ f : V → ℤ, (∀ x a, G₁.Adj x a → f x = f₁ x) ∧
      (∀ x a, G₂.Adj x a → c₂ x = c₂ w → f x = f₂ x + (f₁ w - f₂ w)) ∧
      ∀ x a, G₂.Adj x a → c₂ x ≠ c₂ w → f x = f₂ x + (M - m + 1) := by
    refine ⟨fun x => if ∃ a, G₁.Adj x a then f₁ x else if c₂ x = c₂ w then f₂ x + (f₁ w - f₂ w)
      else f₂ x + (M - m + 1), ?_, ?_, ?_⟩
    · intro x a h
      exact ite_eq_left ⟨a, h⟩
    · intro x a h hx
      by_cases h1 : ∃ b, G₁.Adj x b
      · obtain ⟨b, hb⟩ := h1
        obtain rfl := hw x b a hb h
        beta_reduce
        rw [ite_eq_left ⟨b, hb⟩]
        ring
      · simp only [h1, hx, ite_true, ite_false]
    · intro x a h hx
      have h1 : ¬ ∃ b, G₁.Adj x b := by
        rintro ⟨b, hb⟩
        exact hx (congrArg c₂ (hw x b a hb h))
      simp only [h1, hx, ite_false]
  have hf1 : ∀ x a, G₁.Adj x a → f a = f₁ a := fun x a h => hfin a x h.symm
  have hf2 : ∀ x, ∃ d, ∀ a, G₂.Adj x a → f a = f₂ a + d := by
    intro x
    by_cases hx : c₂ x = c₂ w
    · refine ⟨_, fun a ha => hfB a x ha.symm ?_⟩
      rw [← hx]; exact (hc₂ x a ha).symm
    · refine ⟨_, fun a ha => hfw a x ha.symm ?_⟩
      have := hc₂ x a ha
      revert this hx
      cases c₂ x <;> cases c₂ a <;> cases c₂ w <;> simp
  have hfw2 : ∀ a, G₂.Adj w a → f a = f₂ a + (M - m + 1) := fun a ha =>
    hfB a w ha.symm (hc₂ w a ha).symm
  have hlt : ∀ a b, G₁.Adj w a → G₂.Adj w b → f a < f b := by
    intro a b ha hb
    rw [hf1 w a ha, hfw2 b hb]
    have := hM a
    have := hm b
    omega
  have hnot : ∀ x a, G₂.Adj x a → ¬ G₁.Adj x a := fun x a h2 h1 =>
    h1.ne ((hw x a a h1 h2).trans (hw a x x h1.symm h2.symm).symm)
  let σ : V → V → Prop := fun a b => if G₁.Adj a b then σ₁ a b else (σ₂ a b ↔ (s ↔ ¬ t))
  have s1 : ∀ x a, G₁.Adj x a → (σ x a ↔ σ₁ x a) := by
    intro x a h
    change (if _ then _ else _) ↔ _
    rw [ite_eq_left h]
  have s2 : ∀ x a, G₂.Adj x a → (σ x a ↔ (σ₂ x a ↔ (s ↔ ¬ t))) := by
    intro x a h
    change (if _ then _ else _) ↔ _
    rw [ite_eq_right (hnot x a h)]
  refine ⟨fun x => if ∃ a, G₁.Adj x a then c₁ x else (c₂ x ^^ (c₁ w ^^ c₂ w)), f, σ, ?_, ?_, ?_, ?_⟩
  · have key : ∀ x a, G₂.Adj x a → (if ∃ a, G₁.Adj x a then c₁ x else (c₂ x ^^ (c₁ w ^^ c₂ w))) =
        (c₂ x ^^ (c₁ w ^^ c₂ w)) := by
      intro x a h
      by_cases h1 : ∃ b, G₁.Adj x b
      · obtain ⟨b, hb⟩ := h1
        obtain rfl := hw x b a hb h
        rw [ite_eq_left ⟨b, hb⟩]
        cases c₁ x <;> cases c₂ x <;> rfl
      · rw [ite_eq_right h1]
    rintro x a (h | h)
    · beta_reduce
      rw [ite_eq_left ⟨a, h⟩, ite_eq_left ⟨x, h.symm⟩]
      exact hc₁ x a h
    · beta_reduce
      rw [key x a h, key a x h.symm]
      have := hc₂ x a h
      revert this
      cases c₂ x <;> cases c₂ a <;> simp
  · rintro x a (ha | ha) b (hb | hb) hab
    · rw [hf1 x a ha, hf1 x b hb] at hab
      exact hf₁ x ha hb hab
    · obtain rfl := hw x a b ha hb
      have := hlt a b ha hb
      omega
    · obtain rfl := hw x b a hb ha
      have := hlt b a hb ha
      omega
    · obtain ⟨d, hd⟩ := hf2 x
      rw [hd a ha, hd b hb] at hab
      exact hf₂ x ha hb (by omega)
  · intro a b
    simp only [σ, G₁.adj_comm a b, hσ₁ a b, hσ₂ a b]
  · rintro x a b (ha | ha) (hb | hb) hab hno
    · rw [s1 x a ha, s1 x b hb]
      rw [hf1 x a ha, hf1 x b hb] at hab
      refine halt₁ x a b ha hb hab fun z hz h => hno z (Or.inl hz) ?_
      rwa [hf1 x a ha, hf1 x b hb, hf1 x z hz]
    · obtain rfl := hw x a b ha hb
      have h1 := hs a ha fun z hz => by
        by_contra hz'
        refine hno z (Or.inl hz) ⟨?_, hlt z b hz hb⟩
        rw [hf1 x a ha, hf1 x z hz]
        omega
      have h2 := ht b hb fun z hz => by
        by_contra hz'
        refine hno z (Or.inr hz) ⟨hlt a z ha hz, ?_⟩
        rw [hfw2 b hb, hfw2 z hz]
        omega
      rw [s1 x a ha, s2 x b hb]
      tauto
    · obtain rfl := hw x b a hb ha
      have := hlt b a hb ha
      omega
    · obtain ⟨d, hd⟩ := hf2 x
      rw [s2 x a ha, s2 x b hb]
      rw [hd a ha, hd b hb] at hab
      have := halt₂ x a b ha hb (by omega) fun z hz h => hno z (Or.inr hz) (by
        rw [hd a ha, hd b hb, hd z hz]
        omega)
      tauto

/-- **Gluing, path version.** If `G₁` and `G₂` are sign-alternating and share at most the vertex `w`,
their union on `n` vertices decomposes into at most `⌊n/2⌋` paths. -/
theorem pathDecomp_glue [Fintype V] {G₁ G₂ : SimpleGraph V} (w : V)
    (h₁ : IsSignAlternating G₁) (h₂ : IsSignAlternating G₂)
    (hw : ∀ x a b, G₁.Adj x a → G₂.Adj x b → x = w) :
    HasPathDecomp (G₁ ⊔ G₂) (Fintype.card V / 2) :=
  pathDecomp_signAlternating _ (h₁.glue w h₂ hw)

/-! ### Statements in the literal form of `erdos_583` -/

lemma HasPathDecomp.official [Fintype V] {G : SimpleGraph V}
    (h : HasPathDecomp G (Fintype.card V / 2)) :
    ∃ D : Finset G.Subgraph,
      (∀ H ∈ D, IsPathSubgraph H) ∧
      IsDecomposition G D ∧
      D.card ≤ ⌈(Fintype.card V : ℚ) / 2⌉₊ := by
  obtain ⟨D, h1, h2, h3⟩ := h
  refine ⟨D, h1, h2, h3.trans ?_⟩
  have h4 : ((Fintype.card V / 2 : ℕ) : ℚ) ≤ ⌈(Fintype.card V : ℚ) / 2⌉₊ :=
    le_trans Nat.cast_div_le (by simpa using Nat.le_ceil ((Fintype.card V : ℚ) / 2))
  exact_mod_cast h4

/-- The conclusion of `erdos_583` for sign-alternating bipartite graphs (connectivity is not needed). -/
theorem erdos_583_signAlternating {V : Type*} [Fintype V] (G : SimpleGraph V) (hG : IsSignAlternating G) :
    ∃ D : Finset G.Subgraph,
      (∀ H ∈ D, IsPathSubgraph H) ∧
      IsDecomposition G D ∧
      D.card ≤ ⌈(Fintype.card V : ℚ) / 2⌉₊ :=
  (pathDecomp_signAlternating G hG).official

/-- The conclusion of `erdos_583` for bipartite graphs with odd gaps (connectivity is not needed). -/
theorem erdos_583_oddGap {V : Type*} [Fintype V] (G : SimpleGraph V) (hG : IsOddGap G) :
    ∃ D : Finset G.Subgraph,
      (∀ H ∈ D, IsPathSubgraph H) ∧
      IsDecomposition G D ∧
      D.card ≤ ⌈(Fintype.card V : ℚ) / 2⌉₊ :=
  (pathDecomp_oddGap G hG).official

/-- The conclusion of `erdos_583` for incidence graphs of laminar set families (connectivity is not needed). -/
theorem erdos_583_laminar {V : Type*} [Fintype V] (G : SimpleGraph V) (hG : IsLaminarBipartite G) :
    ∃ D : Finset G.Subgraph,
      (∀ H ∈ D, IsPathSubgraph H) ∧
      IsDecomposition G D ∧
      D.card ≤ ⌈(Fintype.card V : ℚ) / 2⌉₊ :=
  (pathDecomp_laminar G hG).official

/-- The conclusion of `erdos_583` for blow-ups of forests with arbitrary part sizes. -/
theorem erdos_583_forestBlowup {V W : Type*} [Fintype V] (T : SimpleGraph W) (hT : T.IsAcyclic)
    (π : V → W) :
    ∃ D : Finset (T.comap π).Subgraph,
      (∀ H ∈ D, IsPathSubgraph H) ∧
      IsDecomposition (T.comap π) D ∧
      D.card ≤ ⌈(Fintype.card V : ℚ) / 2⌉₊ :=
  (pathDecomp_forestBlowup T hT π).official

/-- The conclusion of `erdos_583` for biconvex bipartite graphs (connectivity is not needed). -/
theorem erdos_583_biconvex {V : Type*} [Fintype V] (G : SimpleGraph V) (hG : IsBiconvex G) :
    ∃ D : Finset G.Subgraph,
      (∀ H ∈ D, IsPathSubgraph H) ∧
      IsDecomposition G D ∧
      D.card ≤ ⌈(Fintype.card V : ℚ) / 2⌉₊ :=
  (pathDecomp_oddGap G hG.isLocallyBiconvex.isOddGap).official

end Dec26.PmL1

#print axioms Dec26.PmL1.pathDecomp_signAlternating
#print axioms Dec26.PmL1.pathDecomp_oddGap
#print axioms Dec26.PmL1.pathDecomp_laminar
#print axioms Dec26.PmL1.IsOddGap.isSignAlternating
#print axioms Dec26.PmL1.IsLocallyBiconvex.isOddGap
#print axioms Dec26.PmL1.IsBiconvex.isLocallyBiconvex
#print axioms Dec26.PmL1.IsLaminarBipartite.isOddGap
#print axioms Dec26.PmL1.wheelGraph_isOddGap
#print axioms Dec26.PmL1.wheelGraph_not_isLocallyBiconvex
#print axioms Dec26.PmL1.wheelGraph_not_isBiconvex
#print axioms Dec26.PmL1.hexagon_isSignAlternating
#print axioms Dec26.PmL1.hexagon_not_isOddGap
#print axioms Dec26.PmL1.spider_isLaminarBipartite
#print axioms Dec26.PmL1.spider_not_isBiconvex
#print axioms Dec26.PmL1.wheelGraph_pathDecomp
#print axioms Dec26.PmL1.erdos_583_signAlternating
#print axioms Dec26.PmL1.erdos_583_oddGap
#print axioms Dec26.PmL1.erdos_583_laminar
#print axioms Dec26.PmL1.erdos_583_forestBlowup
#print axioms Dec26.PmL1.erdos_583_biconvex
#print axioms Dec26.PmL1.IsSignAlternating.oddBlowup
#print axioms Dec26.PmL1.isSignAlternating_evenCycle
#print axioms Dec26.PmL1.pathDecomp_oddBlowup_evenCycle
#print axioms Dec26.PmL1.isOddGap_forestBlowup
#print axioms Dec26.PmL1.pathDecomp_forestBlowup
#print axioms Dec26.PmL1.IsSignAlternating.glue
#print axioms Dec26.PmL1.pathDecomp_glue
