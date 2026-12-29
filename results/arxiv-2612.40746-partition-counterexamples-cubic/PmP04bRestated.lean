import PmP04bFix
open PmP04bFix
#print HasSPartition
#print axioms no_partition
namespace PmP04bRestated
/-- The headline claims written out again without `HasSPartition` and `IsEdgeConnected`. -/
theorem restated (s : ℕ) (hs : 46 ≤ s) (h3 : s % 3 ≠ 0 ∨ 82 ≤ s) :
    ∃ (W : Type) (_ : Fintype W) (G : SimpleGraph W), G.Connected ∧
      (∀ F : Set (Sym2 W), F.ncard ≤ 2 → F.Finite → (G.deleteEdges F).Connected) ∧
      (∀ v, ∃ a b c, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ ∀ w, G.Adj v w ↔ w = a ∨ w = b ∨ w = c) ∧
      ¬ ∃ (k : ℕ) (P : Fin k → G.Subgraph), (∀ i, (P i).Connected) ∧
        (∀ e ∈ G.edgeSet, ∃! i, e ∈ (P i).edgeSet) ∧
        (∀ i : Fin k, i.1 + 1 < k → (P i).edgeSet.ncard = s) ∧
        (∀ i : Fin k, i.1 + 1 = k → 1 ≤ (P i).edgeSet.ncard ∧ (P i).edgeSet.ncard ≤ s) := by
  obtain ⟨W, iW, G, hc, hd, _, hn⟩ := exists_cubic_counterexample s hs h3
  have hne : Nonempty W := by
    by_contra h
    rw [not_nonempty_iff] at h
    refine hn ⟨0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, ?_, fun i => i.elim0,
      fun i => i.elim0⟩
    ext e
    induction e with | _ x y => exact h.elim x
  have hdel : ∀ F : Set (Sym2 W), F.ncard ≤ 2 → F.Finite → (G.deleteEdges F).Connected := by
    intro F hF hfin
    have he : F.encard < 3 := by
      rw [← hfin.cast_ncard_eq]
      exact_mod_cast (by omega : F.ncard < 3)
    exact ⟨fun u v => hc u v he⟩
  refine ⟨W, iW, G, ?_, hdel, ?_, ?_⟩
  · simpa using hdel ∅ (by simp) Set.finite_empty
  · intro v
    obtain ⟨a, b, c, h1, h2, h3, h4⟩ := Set.ncard_eq_three.1 (hd v)
    refine ⟨a, b, c, h1, h2, h3, fun w => ?_⟩
    have : w ∈ G.neighborSet v ↔ w ∈ ({a, b, c} : Set W) := by rw [h4]
    simpa using this
  · rintro ⟨k, P, h1, h2, h4, h5⟩
    refine hn ⟨k, P, h1, ?_, ?_, h4, h5⟩
    · intro i j hij
      rw [Set.disjoint_left]
      intro e hi hj
      exact hij ((h2 e ((P i).edgeSet_subset hi)).unique hi hj)
    · ext e
      rw [Set.mem_iUnion]
      exact ⟨fun ⟨i, hi⟩ => (P i).edgeSet_subset hi, fun he => (h2 e he).exists⟩

/-- Exact values of `s` that are new: checked instances. -/
example : ∀ s ∈ [46, 49, 52, 55, 58, 61], 46 ≤ s ∧ s % 3 = 1 ∧ s < 64 := by decide
/-- Definitions agree with the earlier file, up to the namespace: a part of size `s` exactly is allowed last. -/
example {W : Type*} (G : SimpleGraph W) (hG : G.Connected) (h : G.edgeSet.ncard = 7) :
    HasSPartition G 7 := hasSPartition_of_connected G hG (by omega) h.le
end PmP04bRestated
#print axioms PmP04bRestated.restated
