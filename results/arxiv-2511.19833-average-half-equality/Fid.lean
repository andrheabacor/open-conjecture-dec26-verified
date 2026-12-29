import PmL3
import Mathlib.Tactic.FieldSimp
import Mathlib.Data.Rat.Defs
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Algebra.Order.Field.Basic
open Finset
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- closed sets of the rooted sets (N v, v), as in Hachimori-Kashiwabara -/
def closedSets (N : V → Finset V) : Finset (Finset V) :=
  univ.filter fun F => ∀ v, N v ⊆ F → v ∈ F

theorem compl_bridge (N : V → Finset V) :
    closedSets N = (PmL3.selfSupporting N).image compl := by
  ext F
  simp only [closedSets, PmL3.selfSupporting, mem_filter, mem_univ, true_and, mem_image]
  constructor
  · intro h
    refine ⟨Fᶜ, fun v hv => ?_, compl_compl F⟩
    by_contra hc
    push Not at hc
    exact (mem_compl.1 hv) (h v fun u hu => by_contra fun hu' => hc u hu (mem_compl.2 hu'))
  · rintro ⟨S, hS, rfl⟩ v hv
    rw [mem_compl]
    intro hvS
    obtain ⟨u, hu, huS⟩ := hS v hvS
    exact (mem_compl.1 (hv hu)) huS

/-- gap in plain average form over the rationals -/
theorem gap_avg (N : V → Finset V) (hN : ∀ v, (N v).Nonempty) (hl : ∀ v, v ∉ N v)
    (hc : (SimpleGraph.fromRel fun v u => u ∈ N v).Connected)
    (hσ : ¬ ∃ σ : Equiv.Perm V, ∀ v, N v = {σ v}) :
    (Fintype.card V : ℚ) / 2 + (Fintype.card V - 2) / (2 * #(PmL3.selfSupporting N)) ≤
      (∑ S ∈ PmL3.selfSupporting N, (#S : ℚ)) / #(PmL3.selfSupporting N) := by
  have h := PmL3.digraph_gap hN hl hc hσ
  have h0 : (0 : ℚ) < #(PmL3.selfSupporting N) := by
    exact_mod_cast card_pos.2 ⟨∅, PmL3.empty_fam⟩
  have h' : (#(PmL3.selfSupporting N) : ℚ) * Fintype.card V + Fintype.card V ≤
      2 * ∑ S ∈ PmL3.selfSupporting N, (#S : ℚ) + 2 := by exact_mod_cast h
  rw [le_div_iff₀ h0, add_mul]
  have e : ((Fintype.card V : ℚ) - 2) / (2 * #(PmL3.selfSupporting N)) * #(PmL3.selfSupporting N) =
      ((Fintype.card V : ℚ) - 2) / 2 := by field_simp
  rw [e]; linarith

example : #(PmL3.selfSupporting (PmL3.tail 2)) = 4 := by decide
#print axioms compl_bridge
#print axioms gap_avg
