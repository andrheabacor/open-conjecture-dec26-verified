import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Union
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Defs

/-!
# A counterexample to compensation under identification

Amir Jafari, *On union-closed families with prescribed number of k-sets*,
arXiv:2609.11358v1, Conjecture 7.2, equation (7.4).
https://arxiv.org/html/2609.11358v1#S7.SS1

Use the seven complements of lines in the Fano plane, with k = 4 and n = 5.
Every identification loses two large sets, less than the model loss of four.
The conjectured local inequality is separate from the layered bound (1.2).
-/

namespace N1P13
open Finset

/-- A finite family of distinct finite sets of natural numbers. -/
abbrev Family := Finset (Finset ℕ)

/-- The points used by at least one member. -/
def support (A : Family) : Finset ℕ := A.biUnion id

/-- All distinct unions of nonempty subfamilies. -/
def cl (A : Family) : Family :=
  (A.powerset.erase ∅).image support

/-- Identify point y with x in one set. -/
def identify (x y : ℕ) (s : Finset ℕ) : Finset ℕ :=
  s.image fun i => if i = y then x else i

/-- The image of the whole supplied family under identification, without duplicates. -/
def merge (D : Family) (x y : ℕ) : Family := D.image (identify x y)

/-- The sets meeting the size cutoff n. -/
def large (n : ℕ) (D : Family) : Family := D.filter fun a => n ≤ a.card

/-- L in §7.1, counting *all* image k-sets up to the original number of generators. -/
def retained (k N : ℕ) (D : Family) (x y : ℕ) : ℕ :=
  min N ((merge D x y).filter fun a => a.card = k).card

/-- Jafari's b: generated sets of size exactly n containing both points. -/
def boundary (n : ℕ) (D : Family) (x y : ℕ) : ℕ :=
  (D.filter fun a => a.card = n ∧ x ∈ a ∧ y ∈ a).card

/-- Jafari's e: for each large image set count its preimages beyond the first.
Here D is the entire union closure before identification. -/
def excess (n : ℕ) (D : Family) (x y : ℕ) : ℕ :=
  (large n (merge D x y)).sum fun Y =>
    (D.filter fun W => identify x y W = Y).card - 1

/-- The model count U at cutoff n when B is the required max-lex segment. -/
def modelCount (n : ℕ) (B : Family) : ℕ := (large n (cl B)).card

/-- Compare maxima first. On a tie, the least point of the symmetric difference
must lie in the earlier set. -/
abbrev Before (a b : Finset ℕ) : Prop :=
  a.sup id < b.sup id ∨
    (a.sup id = b.sup id ∧ ∃ i ∈ a, i ∉ b ∧ ∀ j ∈ b, j < i → j ∈ a)

/-- Exactly t positive-integer k-sets, each earlier in max-lex than every omitted
positive-integer k-set. There is no upper bound on the points of the omitted set. -/
def IsFirst (k t : ℕ) (A : Family) : Prop :=
  A.card = t ∧ (∀ a ∈ A, a.card = k ∧ 0 ∉ a) ∧
  ∀ a ∈ A, ∀ b : Finset ℕ, b.card = k → 0 ∉ b → b ∉ A → Before a b

/-- Conjecture 7.2 on natural-number points. The existence of m expresses that
the support exceeds the least possible size. B and C are the two max-lex models.
The inequality is (7.4) with the smaller model count added to both sides. -/
def Compensation : Prop :=
  ∀ (k n N : ℕ) (A B : Family), 2 ≤ k → k ≤ n → n.choose k < N →
    A.card = N → (∀ a ∈ A, a.card = k) →
    (∃ m : ℕ, k ≤ m ∧ N ≤ m.choose k ∧ m < (support A).card) →
    IsFirst k N B →
    ∃ x ∈ support A, ∃ y ∈ support A, x ≠ y ∧
      ∀ C : Family, IsFirst k (retained k N (cl A) x y) C →
        modelCount n B ≤ boundary n (cl A) x y + excess n (cl A) x y + modelCount n C

/-- The seven complements of the cyclic translates of {1,2,4} modulo seven. -/
def fano : Family := {{3,5,6,7}, {1,4,6,7}, {1,2,5,7}, {1,2,3,6},
  {2,3,4,7}, {1,3,4,5}, {2,4,5,6}}

/-- The seven points used in the witness. -/
def points : Finset ℕ := {1,2,3,4,5,6,7}

/-- A small explicit description of the union closure, verified below.
Besides the generators it contains the seven sets missing one point and the full set. -/
def block : Family := fano ∪ insert points (points.image fun i => points.erase i)

/-- The first five 4-sets in max-lex order. -/
def firstFive : Family :=
  {{1,2,3,4}, {1,2,3,5}, {1,2,4,5}, {1,3,4,5}, {2,3,4,5}}

/-- The first seven 4-sets in max-lex order. -/
def firstSeven : Family := insert {1,2,3,6} (insert {1,2,4,6} firstFive)

private theorem first_of_check {t : ℕ} {A : Family}
    (hc : A.card = t)
    (hm : ∀ a ∈ A, a.card = 4 ∧ 0 ∉ a ∧ a.sup id ≤ 6)
    (ho : ∀ a ∈ A, ∀ b ∈ (range 7).powersetCard 4, 0 ∉ b → b ∉ A → Before a b) :
    IsFirst 4 t A := by
  refine ⟨hc, fun a ha => ⟨(hm a ha).1, (hm a ha).2.1⟩, ?_⟩
  intro a ha b hb hpos hout
  by_cases h : b.sup id ≤ 6
  · have sub : b ⊆ range 7 := by
      intro i hi
      have hi' : i ≤ b.sup id := Finset.le_sup (f := id) hi
      exact mem_range.mpr (Nat.lt_succ_of_le (hi'.trans h))
    exact ho a ha b (mem_powersetCard.mpr ⟨sub,hb⟩) hpos hout
  · exact Or.inl (lt_of_le_of_lt (hm a ha).2.2 (Nat.lt_of_not_le h))

/-- Both model families really are initial segments on all positive integers. -/
theorem models : IsFirst 4 5 firstFive ∧ IsFirst 4 7 firstSeven := by
  constructor
  · apply first_of_check <;> decide +kernel
  · apply first_of_check <;> decide +kernel

/-- Counts of large unions in the two model families. -/
theorem model_counts : modelCount 5 firstFive = 1 ∧ modelCount 5 firstSeven = 5 := by
  decide +kernel

/-- Exact closure, obtained by evaluating all nonempty subfamilies. -/
theorem union_check : cl fano = block := by decide +kernel

/-- All ordered identifications retain five 4-sets. No 5-set is lost at the
cutoff, and the number of large-set coincidences is two. -/
theorem all_pairs : ∀ x ∈ support fano, ∀ y ∈ support fano, x ≠ y →
    retained 4 7 (cl fano) x y = 5 ∧ boundary 5 (cl fano) x y = 0 ∧
      excess 5 (cl fano) x y = 2 := by
  rw [union_check, show support fano = points by decide +kernel]
  decide +kernel

/-- No pair satisfies (7.4) in the Fano-complement example. Thus the proposed
compensation under identification fails. -/
theorem jafari_conjecture_7_2_false : ¬ Compensation := by
  intro h
  obtain ⟨x, hx, y, hy, hne, he⟩ := h 4 5 7 fano firstSeven
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    ⟨6, by decide, by decide, by decide +kernel⟩ models.2
  obtain ⟨hl, hb, hexc⟩ := all_pairs x hx y hy hne
  have hf : IsFirst 4 (retained 4 7 (cl fano) x y) firstFive := by
    rw [hl]
    exact models.1
  have bad := he firstFive hf
  rw [model_counts.1, model_counts.2, hb, hexc] at bad
  exact (by decide : ¬ (5 ≤ 0 + 2 + 1)) bad

#print axioms models
#print axioms model_counts
#print axioms union_check
#print axioms all_pairs
#print axioms jafari_conjecture_7_2_false

end N1P13
