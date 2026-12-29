import PmE2Fix2
open SimpleGraph
/-- Elementary form: no Ramsey or containment vocabulary at all. `Good n N` says every graph on N vertices has a
4-cycle a-b-c-d or a vertex with at least n non-neighbours other than itself. -/
def Good (n N : ℕ) : Prop := ∀ G : SimpleGraph (Fin N),
  (∃ a b c d : Fin N, a ≠ c ∧ b ≠ d ∧ G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a) ∨
  (∃ v : Fin N, ∃ S : Finset (Fin N), S.card = n ∧ ∀ w ∈ S, w ≠ v ∧ ¬ G.Adj v w)

theorem good_iff (n N : ℕ) : Good n N ↔ PmE2Fix.Forces n N := by
  classical
  refine forall_congr' fun G => or_congr ?_ ?_
  · rw [← not_iff_not, ← PmE2Fix.thin_iff]
    constructor
    · intro h a b x y hab h1 h2 h3 h4
      by_contra hxy
      exact h ⟨a, x, b, y, hab, hxy, h1, h2.symm, h4, h3.symm⟩
    · rintro h ⟨a, b, c, d, hac, hbd, h1, h2, h3, h4⟩
      exact hbd (h hac h1 h2.symm h4.symm h3)
  · rw [PmE2Fix.star_iff]
    refine exists_congr fun v => ?_
    rw [← card_neighborFinset_eq_degree, Finset.le_card_iff_exists_subset_card]
    refine exists_congr fun S => ?_
    rw [and_comm]
    refine and_congr_left fun _ => forall_congr' fun w => ?_
    simp [SimpleGraph.compl_adj, ne_comm]

theorem main_elementary (s t : ℕ) (hs : IsPrimePow s) (ho : Odd s) (ht : Even t) (h2 : 2 ≤ t)
    (hT : t ≤ s + (s^2+1)/2) : IsLeast {N | Good (s^4 - s^2 - t) N} (s^4 - t) := by
  have h := PmE2Fix.odd_square_exact hs ho rfl ht h2 hT
  rw [show (s^2)^2 = s^4 by ring] at h
  rw [← h]
  exact ⟨(good_iff _ _).mpr ((PmE2Fix.ramsey_le_iff _ _).mp le_rfl),
    fun N hN => (PmE2Fix.ramsey_le_iff _ _).mpr ((good_iff _ _).mp hN)⟩

theorem v199 : IsLeast {N | Good 199 N} 214 := by
  rw [← PmE2Fix.ramsey_199]
  exact ⟨(good_iff _ _).mpr ((PmE2Fix.ramsey_le_iff _ _).mp le_rfl),
    fun N hN => (PmE2Fix.ramsey_le_iff _ _).mpr ((good_iff _ _).mp hN)⟩

#print axioms main_elementary
#print axioms v199
