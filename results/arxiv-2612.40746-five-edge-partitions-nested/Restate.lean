import Dec26Conjectures.PmD5
open Finset
namespace AuditD5
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- number of edges of `G` between `K` and its complement, counted as ordered pairs (in, out) -/
def cut (G : SimpleGraph V) [DecidableRel G.Adj] (K : Finset V) : ℕ :=
  ((K ×ˢ Kᶜ).filter fun p => G.Adj p.1 p.2).card

/-- number of edges of the induced subgraph on `K` -/
noncomputable def inner (G : SimpleGraph V) (K : Finset V) : ℕ :=
  (G.induce (K : Set V)).edgeSet.ncard

lemma cut_eq (G : SimpleGraph V) [DecidableRel G.Adj] (K : Finset V) :
    (PmD5.bd G K).card = cut G K := by
  symm
  refine Finset.card_bij (fun p _ => s(p.1, p.2)) ?_ ?_ ?_
  · rintro ⟨a, b⟩ h
    simp only [mem_filter, mem_product, mem_compl] at h
    rw [PmD5.mem_bd]
    exact ⟨h.2, Or.inl h.1⟩
  · rintro ⟨a, b⟩ h ⟨c, d⟩ h' e
    simp only [mem_filter, mem_product, mem_compl] at h h'
    rcases Sym2.eq_iff.mp e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact absurd h.1.1 h'.1.2
  · intro e
    induction e using Sym2.ind with
    | _ a b =>
      intro h
      rw [PmD5.mem_bd] at h
      rcases h with ⟨h, ⟨x, y⟩ | ⟨x, y⟩⟩
      · exact ⟨(a, b), by simp [h, x, y], rfl⟩
      · exact ⟨(b, a), by simp [h.symm, x, y], Sym2.eq_swap⟩

lemma inner_eq (G : SimpleGraph V) [DecidableRel G.Adj] (K : Finset V) :
    (PmD5.ins G K).card = inner G K := by
  unfold inner
  rw [← Set.ncard_coe_finset]
  symm
  refine Set.ncard_congr (fun e _ => e.map Subtype.val) ?_ ?_ ?_
  · intro e
    induction e using Sym2.ind with
    | _ a b =>
      intro h
      have h' : G.Adj a b := h
      have : s((a : V), (b : V)) ∈ PmD5.ins G K := PmD5.mem_ins.mpr ⟨h', a.2, b.2⟩
      simpa using this
  · intro e f _ _ h
    exact Sym2.map.injective Subtype.val_injective h
  · intro e
    induction e using Sym2.ind with
    | _ a b =>
      intro h
      have h' := PmD5.mem_ins.mp (Finset.mem_coe.mp h)
      exact ⟨s(⟨a, h'.2.1⟩, ⟨b, h'.2.2⟩), h'.1, rfl⟩

/-- The conclusion: a list of connected subgraphs, every edge in exactly one. -/
def Part (G : SimpleGraph V) (s : ℕ) : Prop :=
  ∃ (k : ℕ) (P : Fin k → G.Subgraph), (∀ i, (P i).Connected) ∧
    (∀ e ∈ G.edgeSet, ∃! i, e ∈ (P i).edgeSet) ∧
    ∀ i : Fin k, 1 ≤ (P i).edgeSet.ncard ∧ (P i).edgeSet.ncard ≤ s ∧
      (i.1 + 1 ≠ k → (P i).edgeSet.ncard = s)

omit [Fintype V] [DecidableEq V] in
lemma part_of {G : SimpleGraph V} {s : ℕ} (h : PmD5.HasSPartition G s) : Part G s := by
  obtain ⟨k, P, h1, h2, h3, h4, h5⟩ := h
  refine ⟨k, P, h1, fun e he => ?_, fun i => ⟨(h4 i).1, (h4 i).2, fun q => h5 i (by omega)⟩⟩
  rw [← h3, Set.mem_iUnion] at he
  obtain ⟨i, hi⟩ := he
  exact ⟨i, hi, fun j hj => by_contra fun ne => Set.disjoint_left.mp (h2 j i ne) hj hi⟩

/-- 3-edge-connected in cut form: every proper nonempty vertex set has at least three leaving
edges. -/
theorem main_cut (G : SimpleGraph V) [DecidableRel G.Adj]
    (h3 : ∀ K : Finset V, K.Nonempty → K ≠ univ → 3 ≤ cut G K)
    (h : ¬ ∃ K : Fin 5 → Finset V, (∀ i j, i ≠ j → Disjoint (K i) (K j)) ∧
      ∀ i, 2 ≤ (K i).card ∧ cut G (K i) = 3 ∧
        (inner G (K i) % 5 = 1 ∨ inner G (K i) % 5 = 2 ∨ inner G (K i) % 5 = 3)) :
    Part G 5 := by
  have hE : G.IsEdgeConnected 3 := by
    intro u v F hF
    by_contra hr
    classical
    let K : Finset V := univ.filter fun x => (G.deleteEdges F).Reachable u x
    have hu : u ∈ K := by simp [K]
    have hv : v ∉ K := by simpa [K] using hr
    have h1 := h3 K ⟨u, hu⟩ (fun e => hv (e ▸ mem_univ v))
    rw [← cut_eq] at h1
    have sub : ((PmD5.bd G K : Finset (Sym2 V)) : Set (Sym2 V)) ⊆ F := by
      intro e
      induction e using Sym2.ind with
      | _ a b =>
        intro he
        have he := PmD5.mem_bd.mp (Finset.mem_coe.mp he)
        by_contra hn
        have ad : (G.deleteEdges F).Adj a b := by
          rw [SimpleGraph.deleteEdges_adj]; exact ⟨he.1, hn⟩
        rcases he.2 with ⟨x, y⟩ | ⟨x, y⟩
        · apply y; simp only [K, mem_filter, mem_univ, true_and] at x ⊢
          exact x.trans ad.reachable
        · apply x; simp only [K, mem_filter, mem_univ, true_and] at y ⊢
          exact y.trans ad.symm.reachable
    have h2 := Set.encard_le_encard sub
    rw [Set.encard_coe_eq_coe_finsetCard] at h2
    have h4 : (((PmD5.bd G K).card : ℕ) : ℕ∞) < 3 := lt_of_le_of_lt h2 hF
    have h5 : (PmD5.bd G K).card < 3 := by exact_mod_cast h4
    omega
  refine part_of (PmD5.five_partition_of_no_five_hard G hE fun S c a d => h ?_)
  let f : Fin 5 ≃ S := (Finset.equivFinOfCardEq c).symm
  refine ⟨fun i => (f i).1, fun i j ne => d _ (f i).2 _ (f j).2 fun e =>
    ne (f.injective (Subtype.ext e)), fun i => ?_⟩
  obtain ⟨h1, h2, h4, h5⟩ := a _ (f i).2
  rw [cut_eq] at h2
  rw [inner_eq] at h4 h5
  have h6 : inner G (f i).1 % 5 = 1 ∨ inner G (f i).1 % 5 = 2 ∨ inner G (f i).1 % 5 = 3 := by omega
  exact ⟨h1, h2, h6⟩

end AuditD5
#print axioms AuditD5.main_cut
