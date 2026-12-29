import Mathlib.Combinatorics.SimpleGraph.Circulant
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Rat.Floor
import Mathlib.Data.Multiset.Bind
import Mathlib.Data.Nat.Cast.Order.Field
import Mathlib.Tactic.Ring
import Mathlib.Tactic.DeriveFintype

/-! # Gallai path decomposition for doubled incidence systems with a subdivided forest
The insertion, counting and increasing-walk lemmas below are reused from PmL1.
New material starts at ForestPairs. -/

namespace SimpleGraph

/-- Verbatim from `FormalConjecturesForMathlib/Combinatorics/SimpleGraph/Decomposition.lean`. -/
def IsDecomposition {V : Type*} (G : SimpleGraph V) (D : Finset G.Subgraph) : Prop :=
  Set.PairwiseDisjoint (D : Set G.Subgraph) (fun H ↦ H.edgeSet) ∧
  (⋃ H ∈ D, H.edgeSet) = G.edgeSet

end SimpleGraph

open SimpleGraph

namespace Dec26.D30GA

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


open Classical in
/-- Number of later neighbours of x after a in the order given by f. -/
noncomputable def later [Fintype V] (G : SimpleGraph V) (f : V → ℕ) (x a : V) : ℕ :=
  (Finset.univ.filter fun b => G.Adj x b ∧ f a < f b).card

/-- True vertices are points, false vertices are rows. A row is either one of two copies
of a set (paired by p, with consecutive numbers), or the subdivision vertex of a forest
edge (paired with its child), allowing a leaf row in place of that edge.
Points are ordered child before parent, paired rows before forest rows.
Points paired with points are roots. Each such pair (possibly a singleton) includes a
marked point. In each duplicated set, the marked roots occur at ranks of one parity,
which can vary between sets. No rank condition applies to the forest rows. -/
structure ForestPairs [Fintype V] (G : SimpleGraph V) where
  c : V → Bool
  p : V → V
  f : V → ℕ
  inj : Function.Injective f
  inv : Function.Involutive p
  bip : ∀ x y, G.Adj x y → c x ≠ c y
  mark : V → Prop
  points : ∀ x, c x = true → c (p x) = true → mark x ∨ mark (p x)
  twins : ∀ x, c x = false → c (p x) = false →
    (f x + 1 = f (p x) ∨ f (p x) + 1 = f x) ∧ ∀ y, G.Adj (p x) y ↔ G.Adj x y
  late : ∀ x y, c x = false → c (p x) = false → c y = false → c (p y) = true → f x < f y
  branch : ∀ x, c x = false → c (p x) = true →
    ∃ y, f (p x) ≤ f y ∧ ∀ z, G.Adj x z ↔ z = p x ∨ z = y
  phase : V → ℕ
  same : ∀ x, c x = false → c (p x) = false → phase (p x) = phase x
  root : ∀ x a, c x = false → c (p x) = false → G.Adj x a → c (p a) = true → mark a →
    later G f x a % 2 = phase x % 2

namespace ForestPairs

variable [Fintype V] {G : SimpleGraph V} (D : ForestPairs G)
open Classical
/-- The row sends the edge to the point. The first twin sends at all marked roots. -/
def send (x a : V) : Prop :=
  if D.c (D.p x) then a ≠ D.p x else (D.f x < D.f (D.p x) ↔ later G D.f x a % 2 = D.phase x % 2)

/-- Orient a subdivided edge from child to parent, and opposite ways on twin rows. -/
def out (x y : V) : Prop := if D.c x then ¬D.send y x else D.send x y

lemma flip {x : V} (h : D.c x = false) (hp : D.c (D.p x) = false) (a : V) :
    D.send (D.p x) a ↔ ¬D.send x a := by
  have ht := D.twins x h hp
  have he : later G D.f (D.p x) a = later G D.f x a := by simp only [later, ht.2]
  simp only [send, D.inv x, h, hp, Bool.false_eq_true, ite_false, he, D.same x h hp]
  have hlt : D.f (D.p x) < D.f x ↔ ¬D.f x < D.f (D.p x) := by rcases ht.1 with ha | ha <;> omega
  rw [hlt]
  tauto

lemma alt {x : V} (h : D.c x = false) (hp : D.c (D.p x) = false)
    (a b : V) (_ha : G.Adj x a) (hb : G.Adj x b) (hlt : D.f a < D.f b)
    (hno : ∀ z, G.Adj x z → ¬ (D.f a < D.f z ∧ D.f z < D.f b)) :
    D.out x a ↔ ¬ D.out x b := by
  have he : (Finset.univ.filter fun z => G.Adj x z ∧ D.f a < D.f z) =
      insert b (Finset.univ.filter fun z => G.Adj x z ∧ D.f b < D.f z) := by
    ext z
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    constructor
    · rintro ⟨hz, hz'⟩
      rcases lt_trichotomy (D.f z) (D.f b) with hh | hh | hh
      · exact absurd ⟨hz', hh⟩ (hno z hz)
      · exact Or.inl (D.inj hh)
      · exact Or.inr ⟨hz, hh⟩
    · rintro (rfl | ⟨hz, hz'⟩)
      · exact ⟨hb, hlt⟩
      · exact ⟨hz, hlt.trans hz'⟩
  have hr : later G D.f x a = later G D.f x b + 1 := by
    unfold later
    rw [he, Finset.card_insert_of_notMem (by simp)]
  have hh : later G D.f x a % 2 = D.phase x % 2 ↔ ¬later G D.f x b % 2 = D.phase x % 2 := by omega
  simp only [out, h, send, hp, Bool.false_eq_true, ite_false, hh]
  tauto

/-- Budget one start at each point except marked roots and at a twin whose first edge goes out. -/
noncomputable def cost (x : V) : ℕ :=
  if D.c x then if D.c (D.p x) = true ∧ D.mark x then 0 else 1
  else if D.c (D.p x) then 0 else
    if ∃ a, G.Adj x a ∧ (∀ b, G.Adj x b → D.f a ≤ D.f b) ∧ D.send x a then 1 else 0

lemma pairCost (x : V) : D.cost x + D.cost (D.p x) ≤ 1 := by
  cases h : D.c x <;> cases hp : D.c (D.p x)
  · have bad : ¬ ((∃ a, G.Adj x a ∧ (∀ b, G.Adj x b → D.f a ≤ D.f b) ∧ D.send x a) ∧
        ∃ a, G.Adj (D.p x) a ∧ (∀ b, G.Adj (D.p x) b → D.f a ≤ D.f b) ∧ D.send (D.p x) a) := by
      rintro ⟨⟨a, ha, la, sa⟩, b, hb, lb, sb⟩
      have ht := (D.twins x h hp).2
      obtain rfl := D.inj (le_antisymm (la b ((ht b).mp hb)) (lb a ((ht a).mpr ha)))
      exact (D.flip h hp _).mp sb sa
    simp only [cost, h, hp, D.inv x, Bool.false_eq_true, ite_false]
    split_ifs <;> simp_all only [not_true_eq_false, true_and, Nat.reduceLeDiff] <;> omega
  · simp only [cost, h, hp, D.inv x, Bool.false_eq_true, ite_false, ite_true]
    split <;> omega
  · simp only [cost, h, hp, D.inv x, Bool.false_eq_true, ite_false, ite_true]
    split <;> omega
  · have he := D.points x h hp
    simp only [cost, h, hp, D.inv x, ite_true, true_and]
    split_ifs <;> first | omega | tauto

lemma budgets : ∑ x, D.cost x ≤ Fintype.card V / 2 := by
  have h : (∑ x, (D.cost x + D.cost (D.p x))) ≤ ∑ _x : V, 1 :=
    Finset.sum_le_sum fun x _ => D.pairCost x
  have he : (∑ x, D.cost (D.p x)) = ∑ x, D.cost x := Equiv.sum_comp D.inv.toPerm D.cost
  rw [Finset.sum_add_distrib, he] at h
  simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one] at h
  omega

lemma count_neg (x : V) (t : ℕ) :
    labelCount (G.Adj x) (fun y => ¬D.out x y) (fun y => D.f x + D.f y) t =
    (Finset.univ.filter fun y => G.Adj x y ∧ ¬D.out x y ∧ D.f x + D.f y < t).card := by
  unfold labelCount
  congr 1
  ext
  simp only [Finset.mem_filter]

omit [Fintype V] in
/-- Count the excess of outgoing edges by injecting all but a small exceptional set
into the incoming edges of the same initial segment. -/
lemma excess (A B : Finset V) (p : V → V) (hi : Function.Injective p) (k : ℕ)
    (h : (A.filter fun x => p x ∉ B).card ≤ k) : A.card ≤ B.card + k := by
  have h' : (A.filter fun x => p x ∈ B).card ≤ B.card :=
    Finset.card_le_card_of_injOn p (fun x hx => (Finset.mem_filter.mp hx).2) hi.injOn
  have := Finset.card_filter_add_card_filter_not (s := A) (fun x => p x ∈ B)
  omega

lemma point (x : V) (h : D.c x = true) (t : ℕ) :
    labelCount (G.Adj x) (D.out x) (fun y => D.f x + D.f y) t ≤
    labelCount (G.Adj x) (fun y => ¬ D.out x y) (fun y => D.f x + D.f y) t + D.cost x := by
  let A := Finset.univ.filter fun y => G.Adj x y ∧ D.out x y ∧ D.f x + D.f y < t
  let B := Finset.univ.filter fun y => G.Adj x y ∧ ¬ D.out x y ∧ D.f x + D.f y < t
  let E := A.filter fun y => D.p y ∉ B
  rw [D.count_neg]
  refine excess A B D.p D.inv.injective (D.cost x) ?_
  have classify : ∀ y ∈ E, D.c y = false ∧ D.f x + D.f y < t ∧ ¬ (D.c (D.p x) = true ∧ D.mark x) ∧
      ((D.c (D.p y) = true ∧ D.p x = y) ∨ (D.c (D.p y) = false ∧ D.f x + D.f y + 1 = t)) := by
    intro y hy
    obtain ⟨hay, hby⟩ := Finset.mem_filter.mp hy
    obtain ⟨hadj, ho, ht⟩ := (Finset.mem_filter.mp hay).2
    have hc : D.c y = false := by
      have := D.bip x y hadj
      cases he : D.c y
      · rfl
      · exact False.elim (this (h.trans he.symm))
    have hs : ¬D.send y x := by simpa only [out, h, ite_true] using ho
    refine ⟨hc, ht, ?_⟩
    cases hp : D.c (D.p y)
    · have hh := D.twins y hc hp
      have hlt : ¬D.f x + D.f (D.p y) < t := by
        intro he
        apply hby
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ((hh.2 _).mpr hadj.symm).symm, ?_, he⟩
        simpa only [out, h, ite_true, not_not] using (D.flip hc hp x).mpr hs
      have hy1 : D.f y + 1 = D.f (D.p y) := by rcases hh.1 with he | he <;> omega
      refine ⟨?_, Or.inr ⟨rfl, by omega⟩⟩
      rintro ⟨hpx, hmark⟩
      have hz := D.root y x hc hp hadj.symm hpx hmark
      apply hs
      have hl : D.f y < D.f (D.p y) := by omega
      simp [send, hp, hz, hl]
    · have he : x = D.p y := by simpa [send, hp] using hs
      have hh : D.p x = y := by rw [he, D.inv y]
      exact ⟨fun hgood => Bool.false_ne_true (hc.symm.trans ((congrArg D.c hh).symm.trans hgood.1)), Or.inl ⟨rfl, hh⟩⟩
  change E.card ≤ D.cost x
  by_cases hx : D.c (D.p x) = true ∧ D.mark x
  · have he : E = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun y hy =>
      (classify y hy).2.2.1 hx
    simp [he]
  · simp only [cost, h, ite_true, hx, ite_false]
    apply Finset.card_le_one.mpr
    intro y hy z hz
    obtain ⟨cy, ty, -, ⟨py, ey⟩ | ⟨py, ey⟩⟩ := classify y hy <;>
      obtain ⟨cz, tz, -, ⟨pz, ez⟩ | ⟨pz, ez⟩⟩ := classify z hz
    · exact ey.symm.trans ez
    · have := D.late z y cz pz cy py
      omega
    · have := D.late y z cy py cz pz
      omega
    · exact D.inj (by omega)

lemma row (x : V) (h : D.c x = false) (t : ℕ) :
    labelCount (G.Adj x) (D.out x) (fun y => D.f x + D.f y) t ≤
    labelCount (G.Adj x) (fun y => ¬ D.out x y) (fun y => D.f x + D.f y) t + D.cost x := by
  let l := fun y => D.f x + D.f y
  cases hp : D.c (D.p x)
  · have hi : ∀ a b, G.Adj x a → G.Adj x b → l a = l b → a = b :=
      fun _ _ _ _ e => D.inj (Nat.add_left_cancel e)
    have halt : ∀ a b, G.Adj x a → G.Adj x b → l a < l b →
        (∀ z, G.Adj x z → ¬ (l a < l z ∧ l z < l b)) → (D.out x a ↔ ¬ D.out x b) := by
      simpa only [l, add_lt_add_iff_left] using D.alt h hp
    by_cases he : ∃ a, G.Adj x a ∧ (∀ b, G.Adj x b → D.f a ≤ D.f b) ∧ D.send x a
    · obtain ⟨a, ha, hmin, hs⟩ := he
      have hc : D.cost x = 1 := by
        simp only [cost, h, hp, Bool.false_eq_true, ite_false]
        exact ite_eq_left ⟨a, ha, hmin, hs⟩
      have hm : ∀ b, G.Adj x b → (∀ z, G.Adj x z → l b ≤ l z) → D.out x b := by
        intro b hb hb'
        obtain rfl := D.inj (le_antisymm (hmin b hb) (Nat.le_of_add_le_add_left (hb' a ha)))
        simpa only [out, h, Bool.false_eq_true, ite_false] using hs
      rw [hc]
      change labelCount _ _ l _ ≤ labelCount _ _ l _ + 1
      rcases alternating_aux (G.Adj x) (D.out x) l hi halt hm t with
        ⟨hh, -⟩ | ⟨a, -, -, -, ⟨-, hh⟩ | ⟨-, hh⟩⟩ <;> omega
    · have hm : ∀ b, G.Adj x b → (∀ z, G.Adj x z → l b ≤ l z) → ¬ D.out x b := by
        intro b hb hb' ho
        exact he ⟨b, hb, fun z hz => Nat.le_of_add_le_add_left (hb' z hz),
          by simpa only [out, h, Bool.false_eq_true, ite_false] using ho⟩
      have hh := alternating_aux (G.Adj x) (fun z => ¬D.out x z) l hi
        (fun a b ha hb hab hno => not_congr (halt a b ha hb hab hno)) hm t
      simp only [not_not] at hh
      have heq : labelCount (G.Adj x) (fun w => D.out x w) l t = labelCount (G.Adj x) (D.out x) l t := rfl
      rw [heq] at hh
      change labelCount _ _ l _ ≤ labelCount _ _ l _ + _
      rcases hh with ⟨hh, -⟩ | ⟨a, -, -, -, ⟨-, hh⟩ | ⟨-, hh⟩⟩ <;> omega
  · obtain ⟨y, hy, hbranch⟩ := D.branch x h hp
    have ho : ∀ a, D.out x a ↔ a ≠ D.p x := by simp [out, h, send, hp]
    rw [D.count_neg]
    apply le_trans _ (Nat.le_add_right _ _)
    unfold labelCount
    apply Finset.card_le_card_of_injOn (fun _ => D.p x)
    · intro a ha
      obtain ⟨hadj, hh, ht⟩ := (Finset.mem_filter.mp ha).2
      have hne := (ho _).mp hh
      obtain rfl := ((hbranch a).mp hadj).resolve_left hne
      have hlt := lt_of_le_of_ne hy (fun e => hne (D.inj e.symm))
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hbranch _).mpr (Or.inl rfl),
        fun he => (ho _).mp he rfl, lt_trans (Nat.add_lt_add_left hlt _) ht⟩
    · intro a ha b hb _
      have ha' := (Finset.mem_filter.mp ha).2
      have hb' := (Finset.mem_filter.mp hb).2
      exact (((hbranch _).mp ha'.1).resolve_left ((ho _).mp ha'.2.1)).trans
        (((hbranch _).mp hb'.1).resolve_left ((ho _).mp hb'.2.1)).symm

end ForestPairs

/-- A bound by starts in the chosen point order. -/
theorem pathDecomp_forestPairs_cost [Fintype V] (G : SimpleGraph V) (D : ForestPairs G) :
    HasPathDecomp G (∑ x, D.cost x) := by
  let B := Finset.univ.sup D.f
  have hB : ∀ v, D.f v ≤ B := fun v => Finset.le_sup (Finset.mem_univ v)
  let L := sumLabel fun v => ((D.f v : ℕ) : ZMod (2 * B + 1))
  have hl : ∀ a b, L s(a, b) = D.f a + D.f b := by
    intro a b
    have := hB a
    have := hB b
    unfold L
    rw [sumLabel_mk, ← Nat.cast_add, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
  refine pathDecomp_one_sided G L D.out ?_ ?_
    (fun _ _ p hp => increasing_walk_isPath D.c D.bip _ p hp) _ ?_
  · intro u v h
    have := D.bip u v h
    cases hu : D.c u <;> cases hv : D.c v <;> simp_all only [ForestPairs.out, ne_eq,
      Bool.false_eq_true, ite_false, ite_true, not_not, not_true_eq_false]
  · intro v a b _ _ e
    rw [hl, hl] at e
    exact D.inj (Nat.add_left_cancel e)
  · intro v t
    simp only [hl]
    cases h : D.c v
    · exact D.row v h t
    · exact D.point v h t

/-- The strong Gallai bound for doubled set systems with a subdivided forest
and at least half its roots marked compatibly in the sense of ForestPairs.
No connectivity is required. -/
theorem pathDecomp_forestPairs [Fintype V] (G : SimpleGraph V) (D : ForestPairs G) :
    HasPathDecomp G (Fintype.card V / 2) :=
  (pathDecomp_forestPairs_cost G D).mono D.budgets

/-- The literal conclusion of Erdős 583 for the class above. -/
theorem erdos_583_forestPairs [Fintype V] (G : SimpleGraph V) (D : ForestPairs G) :
    ∃ S : Finset G.Subgraph,
      (∀ H ∈ S, IsPathSubgraph H) ∧
      IsDecomposition G S ∧
      S.card ≤ ⌈(Fintype.card V : ℚ) / 2⌉₊ := by
  apply (pathDecomp_forestPairs G D).mono
  have hh := Nat.le_ceil ((Fintype.card V : ℚ) / 2)
  have h2 := (div_le_iff₀ (by norm_num : (0 : ℚ) < 2)).mp hh
  have h3 : Fintype.card V ≤ ⌈(Fintype.card V : ℚ) / 2⌉₊ * 2 := by exact_mod_cast h2
  omega

#print axioms pathDecomp_forestPairs_cost
#print axioms pathDecomp_forestPairs
#print axioms erdos_583_forestPairs

/-! ## Direct construction with arbitrary incidences -/

namespace Doubled

/-- The m points, k pairs of copies, and n subdivision or leaf rows. -/
inductive Vertex (m n k : ℕ) where
  | pt (j : Fin m)
  | twin (a : Fin k) (b : Bool)
  | link (i : Fin n)
  deriving Fintype

open Vertex
variable {m n k : ℕ}

/-- Point side of the incidence graph. -/
def side : Vertex m n k → Bool
  | pt _ => true
  | _ => false

/-- Points first, twin rows in adjacent pairs, then link rows. -/
def pos : Vertex m n k → ℕ
  | pt j => j.val
  | twin a b => m + 2 * a.val + b.toNat
  | link i => m + 2 * k + i.val

/-- Pair i with its link, keep roots fixed, exchange the two copies of each set. -/
def partner (le : n ≤ m) : Vertex m n k → Vertex m n k
  | pt j => if h : j.val < n then link ⟨j.val, h⟩ else pt j
  | twin a b => twin a (!b)
  | link i => pt (Fin.castLE le i)

/-- Two copies of each subset specified by M. Link i joins point i to P i through
a new vertex. If P i equals i, only a single leaf edge is present. -/
def graph (M : Fin k → Fin m → Prop) (P : Fin n → Fin m) : SimpleGraph (Vertex m n k) where
  Adj
    | pt j, twin a _ | twin a _, pt j => M a j
    | pt j, link i | link i, pt j => j.val = i.val ∨ j = P i
    | _, _ => False
  symm := by constructor; intro x y; cases x <;> cases y <;> exact id
  loopless := by constructor; intro x; cases x <;> exact id

lemma pos_inj : Function.Injective (pos (m := m) (n := n) (k := k)) := by
  intro x y
  cases x <;> cases y <;> simp [pos, Fin.ext_iff] <;> try omega
  · rename_i a b a' b'
    cases b <;> cases b' <;> simp <;> omega
  · rename_i a b i
    cases b <;> simp <;> omega
  · rename_i i a b
    cases b <;> simp <;> omega

lemma partner_inv (le : n ≤ m) :
    Function.Involutive (partner (k := k) le) := by
  intro x
  cases x with
  | pt j =>
    by_cases h : j.val < n <;> simp [partner, h]
  | twin a b => simp [partner]
  | link i => simp [partner]

/-- Every set can be arbitrary subject only to meeting at most one root (indices ≥ n).
The links go weakly upwards, so strict ones subdivide a forest. -/
def certificate (le : n ≤ m) (M : Fin k → Fin m → Prop) (P : Fin n → Fin m)
    (hP : ∀ i, i.val ≤ (P i).val)
    (hM : ∀ a i j, M a i → M a j → n ≤ i.val → n ≤ j.val → i = j) :
    ForestPairs (graph M P) where
  c := side
  f := pos
  p := partner le
  inj := pos_inj
  inv := partner_inv le
  bip := by intro x y; cases x <;> cases y <;> simp [graph, side]
  mark := fun _ => True
  points := by intros; exact Or.inl trivial
  twins := by
    intro x h hp
    cases x with
    | pt j => contradiction
    | link i => contradiction
    | twin a b =>
      constructor
      · cases b <;> simp [partner, pos]
      · intro y; cases y <;> rfl
  late := by
    intro x y hx hpx hy hpy
    cases x <;> cases y <;> try contradiction
    rename_i a b i
    cases b <;> simp [pos] <;> omega
  branch := by
    intro x hx hp
    cases x with
    | pt j => contradiction
    | twin a b => contradiction
    | link i =>
      refine ⟨pt (P i), hP i, ?_⟩
      intro z
      cases z <;> simp [graph, partner, Fin.ext_iff]
  phase := fun _ => 0
  same := by intros; rfl
  root := by
    intro x a hx hp ha hpa _
    cases x with
    | pt j => contradiction
    | link i => contradiction
    | twin b t =>
      cases a with
      | twin j u => contradiction
      | link i => contradiction
      | pt j =>
        have hj : n ≤ j.val := by
          by_contra! h
          simp [partner, h, side] at hpa
        have he : later (graph M P) pos (twin b t) (pt j) = 0 := by
          classical
          unfold later
          rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
          intro y hy
          obtain ⟨hadj, hlt⟩ := (Finset.mem_filter.mp hy).2
          cases y with
          | twin i u => contradiction
          | link i => contradiction
          | pt i =>
            change j.val < i.val at hlt
            have he := hM b j i ha hadj hj (hj.trans hlt.le)
            exact hlt.ne (congrArg Fin.val he)
        rw [he]


/-- Split the three types of vertices to count starts. -/
def parts : (Fin m ⊕ ((Fin k × Bool) ⊕ Fin n)) ≃ Vertex m n k where
  toFun
    | .inl j => pt j
    | .inr (.inl (a,b)) => twin a b
    | .inr (.inr i) => link i
  invFun
    | pt j => .inl j
    | twin a b => .inr (.inl (a,b))
    | link i => .inr (.inr i)
  left_inv := by rintro (j | (⟨a,b⟩ | i)) <;> rfl
  right_inv := by intro x; cases x <;> rfl

/-- One path per doubled set and one per link suffice, independently of the number of roots. -/
theorem pathDecomp (le : n ≤ m) (M : Fin k → Fin m → Prop) (P : Fin n → Fin m)
    (hP : ∀ i, i.val ≤ (P i).val)
    (hM : ∀ a i j, M a i → M a j → n ≤ i.val → n ≤ j.val → i = j) :
    HasPathDecomp (graph M P) (n + k) := by
  classical
  let D := certificate le M P hP hM
  apply (pathDecomp_forestPairs_cost _ D).mono
  rw [← Equiv.sum_comp parts D.cost, Fintype.sum_sum_type, Fintype.sum_sum_type,
    Fintype.sum_prod_type]
  change (∑ j, D.cost (pt j)) + ((∑ a, ∑ b, D.cost (twin a b)) + ∑ i, D.cost (link i)) ≤ _
  have hl : ∀ i, D.cost (link i) = 0 := by
    intro i
    simp [ForestPairs.cost, D, certificate, side, partner]
  have hpt : ∀ j, D.cost (pt j) = if j.val < n then 1 else 0 := by
    intro j
    by_cases h : j.val < n <;> simp [ForestPairs.cost, D, certificate, side, partner, h]
  have hsum : (∑ j, D.cost (pt j)) ≤ n := by
    simp only [hpt, ← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
    let S := Finset.univ.filter fun j : Fin m => j.val < n
    have hsub : S ⊆ (Finset.univ : Finset (Fin n)).image (Fin.castLE le) := by
      intro j hj
      exact Finset.mem_image.mpr ⟨⟨j.val, (Finset.mem_filter.mp hj).2⟩, Finset.mem_univ _, rfl⟩
    exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by simp))
  have hsum' : (∑ a, ∑ b, D.cost (twin a b)) ≤ k := by
    calc
      _ ≤ ∑ _a : Fin k, 1 := by
        apply Finset.sum_le_sum
        intro a _
        rw [Fintype.sum_bool]
        exact D.pairCost (twin a true)
      _ = k := by simp
  simp only [hl, Finset.sum_const_zero, add_zero]
  exact Nat.add_le_add hsum hsum'

/-- Arbitrary incidence, no parity or rank restrictions. Every point other than the
last has a link to a strictly later parent, giving a subdivided spanning tree. -/
theorem pathDecomp_tree (M : Fin k → Fin (n+1) → Prop) (P : Fin n → Fin (n+1))
    (hP : ∀ i, i.val < (P i).val) : HasPathDecomp (graph M P) (n + k) :=
  pathDecomp (Nat.le_succ _) M P (fun i => (hP i).le) (by
    intro a i j _ _ hi hj
    exact Fin.ext (by omega))

#print axioms pathDecomp
#print axioms pathDecomp_tree

end Doubled

/-! ## A broader local pairing condition -/

/-- Number of earlier incident edges, with integer labels read in increasing order. -/
noncomputable def beforeEdge [Fintype V] (G : SimpleGraph V) (L : Sym2 V → ℕ) (v w : V) : ℕ :=
  labelCount (G.Adj v) (fun _ => True) (fun a => L s(v,a)) (L s(v,w))

/-- At a charged vertex (b = 1), put incident edges in slots (1,2), (3,4), ...
At an uncharged vertex (b = 0) reserve the first edge for incoming and put the rest
in slots (2,3), (4,5), ... . Allow at most one outgoing edge per slot. -/
def SlotRule [Fintype V] (G : SimpleGraph V) (L : Sym2 V → ℕ) (out : V → V → Prop)
    (b : V → ℕ) : Prop :=
  ∀ v, b v ≤ 1 ∧ (∀ w, G.Adj v w → out v w → 0 < beforeEdge G L v w + b v) ∧
    Set.InjOn (fun w => (beforeEdge G L v w + b v - 1) / 2) {w | G.Adj v w ∧ out v w}

lemma slot_bound [Fintype V] (G : SimpleGraph V) (L : Sym2 V → ℕ) (out : V → V → Prop)
    (b : V → ℕ) (hs : SlotRule G L out b) (v : V) (t : ℕ) :
    labelCount (G.Adj v) (out v) (fun w => L s(v, w)) t ≤
      labelCount (G.Adj v) (fun w => ¬ out v w) (fun w => L s(v, w)) t + b v := by
  classical
  let S := fun t => Finset.univ.filter fun w => G.Adj v w ∧ L s(v,w) < t
  have hs1 : labelCount (G.Adj v) (out v) (fun w => L s(v,w)) t =
      ((S t).filter (out v)).card := by
    unfold labelCount
    congr 1
    ext
    simp [S, and_assoc, and_comm]
  have hs2 : labelCount (G.Adj v) (fun w => ¬out v w) (fun w => L s(v,w)) t =
      ((S t).filter fun w => ¬out v w).card := by
    unfold labelCount
    congr 1
    ext
    simp [S, and_assoc, and_comm]
  rw [hs1, hs2]
  have hcnt : ((S t).filter (out v)).card ≤ (Finset.range (((S t).card + b v) / 2)).card := by
    refine Finset.card_le_card_of_injOn (fun w => (beforeEdge G L v w + b v - 1) / 2) ?_ ?_
    · intro w hw
      obtain ⟨hw', ho⟩ := Finset.mem_filter.mp hw
      obtain ⟨ha, ht⟩ := (Finset.mem_filter.mp hw').2
      have hlo := (hs v).2.1 w ha ho
      have hh : beforeEdge G L v w = (S (L s(v,w))).card := by
        unfold beforeEdge labelCount
        congr 1
        ext
        simp [S]
      have hhi : (S (L s(v,w))).card < (S t).card := by
        apply Finset.card_lt_card
        constructor
        · intro z hz
          obtain ⟨hz1,hz2⟩ := (Finset.mem_filter.mp hz).2
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz1, hz2.trans ht⟩
        · intro h
          have := (Finset.mem_filter.mp (h hw')).2.2
          exact lt_irrefl _ this
      apply Finset.mem_range.mpr
      change (beforeEdge G L v w + b v - 1) / 2 < _
      omega
    · apply (hs v).2.2.mono
      intro w hw
      obtain ⟨hw', ho⟩ := Finset.mem_filter.mp hw
      exact ⟨(Finset.mem_filter.mp hw').2.1, ho⟩
  rw [Finset.card_range] at hcnt
  have := Finset.card_filter_add_card_filter_not (s := S t) (out v)
  omega

/-- For an edge order in which increasing walks are paths, the local slot rule suffices.
The cost is the number of charged vertices. -/
theorem pathDecomp_slots [Fintype V] (G : SimpleGraph V) (L : Sym2 V → ℕ)
    (out : V → V → Prop) (b : V → ℕ)
    (hout : ∀ u v, G.Adj u v → (out u v ↔ ¬out v u))
    (hinj : ∀ v a d, G.Adj v a → G.Adj v d → L s(v, a) = L s(v, d) → a = d)
    (hpath : ∀ (u v : V) (p : G.Walk u v), (p.edges.map L).Pairwise (· < ·) → p.IsPath)
    (hs : SlotRule G L out b) :
    HasPathDecomp G (∑ v, b v) :=
  pathDecomp_one_sided G L out hout hinj hpath b (slot_bound G L out b hs)

/-- Apply the slot criterion to an ordered bipartite matrix. Edge labels are sums of
endpoint positions, so neighbours occur in the order of the other side. -/
theorem pathDecomp_bipartite_slots [Fintype V] (G : SimpleGraph V) (c : V → Bool)
    (f : V → ℕ) (hc : ∀ x y, G.Adj x y → c x ≠ c y)
    (hf : ∀ v, Set.InjOn f (G.neighborSet v))
    (L : Sym2 V → ℕ) (hl : ∀ x y, L s(x,y) = f x + f y)
    (out : V → V → Prop) (b : V → ℕ)
    (hout : ∀ u v, G.Adj u v → (out u v ↔ ¬out v u))
    (hs : SlotRule G L out b) (hb : ∑ v, b v ≤ Fintype.card V / 2) :
    HasPathDecomp G (Fintype.card V / 2) := by
  refine (pathDecomp_slots G L out b hout ?_ ?_ hs).mono hb
  · intro v a d ha hd h
    rw [hl, hl] at h
    exact hf v ha hd (Nat.add_left_cancel h)
  · let B := Finset.univ.sup f
    have hB : ∀ v, f v ≤ B := fun v => Finset.le_sup (Finset.mem_univ v)
    have he : L = sumLabel fun v => ((f v : ℕ) : ZMod (2 * B + 1)) := by
      funext e
      induction e using Sym2.ind with
      | _ x y =>
        have := hB x
        have := hB y
        rw [hl, sumLabel_mk, ← Nat.cast_add, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
    rw [he]
    exact fun _ _ p hp => increasing_walk_isPath c hc _ p hp

#print axioms pathDecomp_slots
#print axioms pathDecomp_bipartite_slots

lemma before_lt [Fintype V] {G : SimpleGraph V} {L : Sym2 V → ℕ} {v x y : V}
    (hx : G.Adj v x) (h : L s(v,x) < L s(v,y)) :
    beforeEdge G L v x < beforeEdge G L v y := by
  classical
  have he : ∀ z, beforeEdge G L v z = (Finset.univ.filter fun w =>
      G.Adj v w ∧ L s(v,w) < L s(v,z)).card := by
    intro z
    unfold beforeEdge labelCount
    congr 1
    ext
    simp
  rw [he, he]
  apply Finset.card_lt_card
  constructor
  · intro z hz
    obtain ⟨ha, hz'⟩ := (Finset.mem_filter.mp hz).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha, hz'.trans h⟩
  · intro hh
    have := hh (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx, h⟩)
    exact lt_irrefl _ (Finset.mem_filter.mp this).2.2

/-- Alternation is a special case of the slot rule. A vertex is charged exactly when its
first incident edge goes out. -/
lemma slots_from_alternation [Fintype V] {G : SimpleGraph V} {L : Sym2 V → ℕ}
    (out : V → V → Prop)
    (hi : ∀ v x y, G.Adj v x → G.Adj v y → L s(v,x) = L s(v,y) → x = y)
    (ha : ∀ v x y, G.Adj v x → G.Adj v y → L s(v,x) < L s(v,y) →
      (∀ z, G.Adj v z → ¬ (L s(v,x) < L s(v,z) ∧ L s(v,z) < L s(v,y))) →
      (out v x ↔ ¬out v y)) :
    ∃ b, SlotRule G L out b ∧ ∀ v, b v = 1 ↔
      ∃ x, G.Adj v x ∧ beforeEdge G L v x = 0 ∧ out v x := by
  classical
  let b := fun v => if ∃ x, G.Adj v x ∧ beforeEdge G L v x = 0 ∧ out v x then 1 else 0
  have hb : ∀ v, b v = 1 ↔ ∃ x, G.Adj v x ∧ beforeEdge G L v x = 0 ∧ out v x := by
    simp [b]
  refine ⟨b, fun v => ?_, hb⟩
  have pos : ∀ x, G.Adj v x → out v x → 0 < beforeEdge G L v x + b v := by
    intro x hx ho
    by_cases h : beforeEdge G L v x = 0
    · rw [(hb v).mpr ⟨x,hx,h,ho⟩]
      omega
    · omega
  refine ⟨by unfold b; split <;> omega, pos, ?_⟩
  have key : ∀ x y, G.Adj v x → out v x → G.Adj v y → out v y → L s(v,x) < L s(v,y) →
      (beforeEdge G L v x + b v - 1) / 2 < (beforeEdge G L v y + b v - 1) / 2 := by
    intro x y hx ox hy oy hh
    have hno : ¬∀ z, G.Adj v z → ¬ (L s(v,x) < L s(v,z) ∧ L s(v,z) < L s(v,y)) :=
      fun h' => (ha v x y hx hy hh h').mp ox oy
    push Not at hno
    obtain ⟨z,hz,h1,h2⟩ := hno
    have := before_lt hx h1
    have := before_lt hz h2
    have := pos x hx ox
    omega
  rintro x ⟨hx,ox⟩ y ⟨hy,oy⟩ h
  rcases lt_trichotomy (L s(v,x)) (L s(v,y)) with he | he | he
  · exact absurd h (key x y hx ox hy oy he).ne
  · exact hi v x y hx hy he
  · exact absurd h.symm (key y x hy oy hx ox he).ne

/-- Every alternating orientation supplies a slot certificate at half cost or better,
possibly after reversing all arrows. -/
theorem slots_of_alternating [Fintype V] (G : SimpleGraph V) (L : Sym2 V → ℕ)
    (out : V → V → Prop)
    (ho : ∀ u v, G.Adj u v → (out u v ↔ ¬out v u))
    (hi : ∀ v x y, G.Adj v x → G.Adj v y → L s(v,x) = L s(v,y) → x = y)
    (ha : ∀ v x y, G.Adj v x → G.Adj v y → L s(v,x) < L s(v,y) →
      (∀ z, G.Adj v z → ¬ (L s(v,x) < L s(v,z) ∧ L s(v,z) < L s(v,y))) →
      (out v x ↔ ¬out v y)) :
    ∃ o b, (∀ u v, G.Adj u v → (o u v ↔ ¬o v u)) ∧ SlotRule G L o b ∧
      ∑ v, b v ≤ Fintype.card V / 2 := by
  obtain ⟨b, hb, eb⟩ := slots_from_alternation out hi ha
  obtain ⟨d, hd, ed⟩ := slots_from_alternation (fun x y => ¬out x y) hi
    (fun v x y hx hy h hh => not_congr (ha v x y hx hy h hh))
  have hsum : (∑ v, (b v + d v)) ≤ ∑ _v : V, 1 := by
    apply Finset.sum_le_sum
    intro v _
    by_contra! he
    obtain ⟨x,hx,ex,ox⟩ := (eb v).mp (by have := (hb v).1; have := (hd v).1; omega)
    obtain ⟨y,hy,ey,oy⟩ := (ed v).mp (by have := (hb v).1; have := (hd v).1; omega)
    rcases lt_trichotomy (L s(v,x)) (L s(v,y)) with h | h | h
    · have := before_lt hx h
      omega
    · exact oy ((hi v x y hx hy h) ▸ ox)
    · have := before_lt hy h
      omega
  rw [Finset.sum_add_distrib] at hsum
  simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one] at hsum
  rcases le_total (∑ v, b v) (∑ v, d v) with h | h
  · exact ⟨out,b,ho,hb,by omega⟩
  · exact ⟨_,d,fun x y h => not_congr (ho x y h),hd,by omega⟩

#print axioms slots_of_alternating


end Dec26.D30GA
