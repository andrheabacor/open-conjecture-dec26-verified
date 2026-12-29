import Dec26Conjectures.PmD6
open PmD6
namespace Audit
variable {V : Type*} [Fintype V]

/-- The main theorem restated without any of the author's definitions. A side "contains a cycle"
is written with an explicit closed walk that is a cycle of `G` staying inside the side. -/
theorem restated {s : ℕ} (hs : 3 ≤ s) (G : SimpleGraph V) [DecidableRel G.Adj]
    (h3 : ∀ v, {w | G.Adj v w}.ncard = 3)
    (h : ∀ C : Set V, (∃ (v : V) (p : G.Walk v v), p.IsCycle ∧ ∀ x ∈ p.support, x ∈ C) →
      (∃ (v : V) (p : G.Walk v v), p.IsCycle ∧ ∀ x ∈ p.support, x ∉ C) →
      3 * s - 3 ≤ {e | ∃ x y, G.Adj x y ∧ x ∈ C ∧ y ∉ C ∧ e = s(x, y)}.ncard) :
    ∃ (k : ℕ) (P : Fin k → G.Subgraph), (∀ i, (P i).Connected) ∧
      (∀ e ∈ G.edgeSet, ∃! i, e ∈ (P i).edgeSet) ∧
      (∀ i : Fin k, i.1 + 1 < k → (P i).edgeSet.ncard = s) ∧
      (∀ i : Fin k, i.1 + 1 = k → 1 ≤ (P i).edgeSet.ncard ∧ (P i).edgeSet.ncard ≤ s) := by
  classical
  have r : G.IsRegularOfDegree 3 := fun v => by
    rw [← h3 v, ← SimpleGraph.card_neighborFinset_eq_degree, ← Set.ncard_coe_finset]
    congr 1; ext w; simp
  have cyc : ∀ D : Set V, ¬ (G.induce D).IsAcyclic →
      ∃ (v : V) (p : G.Walk v v), p.IsCycle ∧ ∀ x ∈ p.support, x ∈ D := by
    intro D hD
    simp only [SimpleGraph.IsAcyclic, not_forall, not_not] at hD
    obtain ⟨v, p, hp⟩ := hD
    refine ⟨v, p.map (SimpleGraph.Embedding.induce D).toHom,
      hp.map (f := (SimpleGraph.Embedding.induce (G := G) D).toHom) Subtype.val_injective, fun x hx => ?_⟩
    have hx := (congrArg (x ∈ ·) (SimpleGraph.Walk.support_map (f := (SimpleGraph.Embedding.induce (G := G) D).toHom) p)).mp hx
    rw [List.mem_map] at hx
    obtain ⟨y, _, rfl⟩ := hx
    exact y.2
  obtain ⟨k, P, h1, h2, h3', h4, h5⟩ := cubic_has_s_partition hs G r (fun C a b => by
    have := h (C : Set V) (cyc _ a) (by simpa using cyc _ b)
    refine this.trans_eq ?_
    rw [← Set.ncard_coe_finset]; congr 1; ext e
    induction e with
    | _ a b =>
      rw [Finset.mem_coe, mem_bd]
      constructor
      · rintro ⟨x, y, q, hx, hy, e⟩
        rw [Sym2.eq_iff] at e
        rcases e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨q, Or.inl ⟨hx, hy⟩⟩
        · exact ⟨q.symm, Or.inr ⟨hy, hx⟩⟩
      · rintro ⟨q, ⟨ha, hb⟩ | ⟨ha, hb⟩⟩
        · exact ⟨a, b, q, ha, hb, rfl⟩
        · exact ⟨b, a, q.symm, hb, ha, Sym2.eq_swap⟩)
  refine ⟨k, P, h1, fun e he => ?_, h5, fun i _ => h4 i⟩
  rw [← h3', Set.mem_iUnion] at he
  obtain ⟨i, hi⟩ := he
  refine ⟨i, hi, fun j hj => ?_⟩
  by_contra hne
  exact Set.disjoint_left.mp (h2 j i hne) hj hi

end Audit
#print axioms Audit.restated
