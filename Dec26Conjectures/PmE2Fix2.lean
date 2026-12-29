/-
The graphRamsey definition is from FormalConjecturesForMathlib/Combinatorics/SimpleGraph/Ramsey.lean,
Copyright 2026 The Formal Conjectures Authors, Apache License 2.0.
https://www.apache.org/licenses/LICENSE-2.0
-/
import Mathlib.Combinatorics.SimpleGraph.Copy
import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import Mathlib.Order.Lattice.Nat
import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
import Mathlib.LinearAlgebra.Matrix.Charpoly.FiniteField
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Four-cycle versus star: an exact family at every odd prime-power square (Erdős 552)

`R n` is the Ramsey number `R(C₄, K_{1,n})`: the least `N` such that every graph on `N`
vertices contains a four-cycle, or its complement contains a star with `n` leaves.
Copies are ordinary, not necessarily induced.

Main results (namespace `PmE2Fix`).

* `odd_square_exact`: if `s` is an odd prime power, `q = s^2` and `t` is even with
  `2 ≤ t ≤ s + (q+1)/2`, then `R (q^2-q-t) = q^2-t`.
* `odd_square_two_values`: for odd `t` from 3 up to the same limit the value is `q^2-t` or `q^2-t+1`.
* `beltran`: the case `t = (q+7)/2`, for every odd prime-power square `q`. On 27 December 2026
  J. Beltran proved it for the powers of certain base orders. He conjectured that every such `q` has
  a "base configuration" on two lines, which would give this formula for all of them. The formula
  is proved here by another deletion. His conjecture on base configurations is not settled.
* `ramsey_582`, `ramsey_2320`: the values 607 and 2369.
* `ramsey_199`: `R 199 = 214`. The upper bound is Theorem 4 of Boza. The 213-vertex graph
  was not found in the earlier sources searched.

The question of Erdős, whether `R n ≤ n + √n - c` infinitely often for each `c`, is not touched:
every value here is at least `n + √n`.

Proof of the main lower bound. In the polarity graph of the plane over the field `K` with `q`
elements, delete the subplane over the subfield `F` with `s` elements, and points of one
line `L` whose pole `p` lies in the subplane and which meets the conic outside the subplane. Only
points of `L` lying on no tangent, or on the conic, are used. A surviving point sees at
most one point of the subplane, and at most one deleted point of `L`. A surviving absolute
point sees none of the latter. So the minimum degree stays at least `q-1`.

Earlier work. For odd prime powers `q ≥ 5` the values at even `t ≤ 2⌈q/4⌉` are due to
Zhang, Chen and Cheng (2017), who already select points by a square condition. Deleting a subplane
together with points of one line is in a note of Yi Yu (2 December 2026) for `q` a power of 4,
which also deletes two subplanes at once, as the 213-vertex graph does.
-/

namespace PmE2Fix
open SimpleGraph Finset
open scoped BigOperators

noncomputable section

/-- The Ramsey number of two graphs, for ordinary copies. -/
def graphRamsey {α β : Type*} [Fintype α] [Fintype β]
    (G : SimpleGraph α) (H : SimpleGraph β) : ℕ :=
  sInf { n : ℕ | ∀ (C : SimpleGraph (Fin n)), G.IsContained C ∨ H.IsContained Cᶜ }

/-- The cycle on four vertices. -/
abbrev C4 := cycleGraph 4
/-- The star with `n` leaves. -/
abbrev star (n : ℕ) := completeBipartiteGraph (Fin 1) (Fin n)
/-- `R(C₄, K_{1,n})`. -/
abbrev R (n : ℕ) := graphRamsey C4 (star n)

theorem statement_match (n : ℕ) :
    R n = sInf {N : ℕ | ∀ C : SimpleGraph (Fin N),
      (cycleGraph 4).IsContained C ∨
        (completeBipartiteGraph (Fin 1) (Fin n)).IsContained Cᶜ} := rfl

/-- At most one common neighbour for any two distinct vertices. -/
def Thin {V : Type*} (G : SimpleGraph V) : Prop :=
  ∀ ⦃a b x y⦄, a ≠ b → G.Adj a x → G.Adj b x → G.Adj a y → G.Adj b y → x = y

section Graph
variable {V : Type*} {G : SimpleGraph V}

/-- This tests ordinary copies, so extra edges on the four vertices are allowed. -/
theorem thin_iff : Thin G ↔ ¬ C4.IsContained G := by
  constructor
  · rintro h ⟨f⟩
    have h₀₂ : f 0 ≠ f 2 := f.injective.ne (by decide)
    have h₁₃ : f 1 ≠ f 3 := f.injective.ne (by decide)
    exact h₁₃ (h h₀₂ (f.toHom.map_adj (by decide)) (f.toHom.map_adj (by decide))
      (f.toHom.map_adj (by decide)) (f.toHom.map_adj (by decide)))
  · intro h a b x y hab hax hbx hay hby
    by_contra hxy
    apply h
    let f : Fin 4 → V := ![a,x,b,y]
    refine ⟨⟨⟨f, ?_⟩, ?_⟩⟩
    · intro i j e
      fin_cases i <;> fin_cases j <;> first
        | exact absurd e (by decide)
        | exact hax
        | exact hax.symm
        | exact hbx
        | exact hbx.symm
        | exact hay
        | exact hay.symm
        | exact hby
        | exact hby.symm
    · intro i j h
      fin_cases i <;> fin_cases j <;>
        simp [f, hab, hab.symm, hxy, Ne.symm hxy, hax.ne, hax.ne.symm, hbx.ne, hbx.ne.symm,
          hay.ne, hay.ne.symm, hby.ne, hby.ne.symm] at h ⊢

variable [Fintype V] [DecidableEq V] [DecidableRel G.Adj]

omit [DecidableEq V] in
/-- A star copy is an injective choice of neighbours. This includes the zero-leaf star. -/
theorem star_iff {n : ℕ} : (star n).IsContained G ↔ ∃ v : V, n ≤ G.degree v := by
  constructor
  · rintro ⟨f⟩
    refine ⟨f (.inl 0), ?_⟩
    let g : Fin n → G.neighborSet (f (.inl 0)) := fun i =>
      ⟨f (.inr i), f.toHom.map_adj (by simp [star, completeBipartiteGraph])⟩
    have hi : Function.Injective g := fun _ _ e => Sum.inr_injective (f.injective (congrArg Subtype.val e))
    simpa only [Fintype.card_fin, card_neighborSet_eq_degree] using Fintype.card_le_of_injective g hi
  · rintro ⟨v, hv⟩
    obtain ⟨g⟩ := Function.Embedding.nonempty_of_card_le
      (show Fintype.card (Fin n) ≤ Fintype.card (G.neighborSet v) by simpa only [Fintype.card_fin, card_neighborSet_eq_degree] using hv)
    let f : Fin 1 ⊕ Fin n → V := Sum.elim (fun _ => v) (fun i => (g i).1)
    have edge (i : Fin n) : G.Adj v (g i).1 := (g i).2
    refine ⟨⟨⟨f, ?_⟩, ?_⟩⟩
    · rintro (a | a) (b | b) h
      · simp [star, completeBipartiteGraph] at h
      · exact edge b
      · exact (edge a).symm
      · simp [star, completeBipartiteGraph] at h
    · rintro (a | a) (b | b) e
      · exact congrArg Sum.inl (Subsingleton.elim _ _)
      · exact ((edge b).ne e).elim
      · exact ((edge a).ne e.symm).elim
      · exact congrArg Sum.inr (g.injective (Subtype.ext e))

/-- The strict complement-degree bound avoids truncation of n - 1 at zero. -/
theorem avoids_star_iff {n : ℕ} : ¬ (star n).IsContained Gᶜ ↔
    ∀ v, Fintype.card V - n ≤ G.degree v := by
  rw [star_iff, not_exists]
  apply forall_congr'
  intro v
  rw [degree_compl]
  have := G.degree_lt_card_verts v
  omega

/-- The large two-step neighbourhoods belong to a fixed set of first neighbours. -/
def reach (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) (S : Finset V) : Finset V :=
  S.biUnion fun x => (G.neighborFinset x).erase v

theorem mem_reach {S : Finset V} {v w : V} :
    w ∈ reach G v S ↔ ∃ x ∈ S, w ≠ v ∧ G.Adj x w := by
  simp [reach]

theorem reach_card (h : Thin G) (v : V) {S : Finset V} (hs : S ⊆ G.neighborFinset v) :
    (reach G v S).card = ∑ x ∈ S, (G.degree x - 1) := by
  have disj : Set.PairwiseDisjoint (↑S : Set V) (fun x => (G.neighborFinset x).erase v) := by
    intro x hx y hy hxy
    refine Finset.disjoint_left.mpr ?_
    intro w hw hw'
    have ex := (mem_erase.mp hw)
    have ey := (mem_erase.mp hw')
    exact ex.1 (h hxy (by simpa using ex.2) (by simpa using ey.2)
      (mem_neighborFinset _ _ _ |>.mp (hs hx)).symm (mem_neighborFinset _ _ _ |>.mp (hs hy)).symm)
  unfold reach
  rw [card_biUnion disj]
  apply sum_congr rfl
  intro x hx
  have hv : v ∈ G.neighborFinset x := (mem_neighborFinset _ _ _).mpr
    ((mem_neighborFinset _ _ _).mp (hs hx)).symm
  rw [card_erase_of_mem hv, card_neighborFinset_eq_degree]

theorem reach_lower (h : Thin G) (v : V) {S : Finset V}
    (hs : S ⊆ G.neighborFinset v) {m : ℕ} (hd : ∀ x ∈ S, m + 1 ≤ G.degree x) :
    S.card * m ≤ (reach G v S).card := by
  rw [reach_card h v hs]
  calc
    _ = ∑ _x ∈ S, m := by simp
    _ ≤ _ := sum_le_sum fun x hx => by have := hd x hx; omega

/-- The local count, stronger than the global two-path average. -/
theorem local_bound (h : Thin G) (v : V) {m : ℕ} (hd : ∀ x, m + 1 ≤ G.degree x) :
    G.degree v * m + 1 ≤ Fintype.card V := by
  have hk := reach_lower h v (Finset.Subset.refl (G.neighborFinset v)) (fun x _ => hd x)
  have hsub : reach G v (G.neighborFinset v) ⊆ univ.erase v := by
    intro w hw
    obtain ⟨x, _, ne, _⟩ := mem_reach.mp hw
    simpa using ne
  have ht := card_le_card hsub
  rw [card_erase_of_mem (mem_univ _), card_univ] at ht
  rw [card_neighborFinset_eq_degree] at hk
  have := G.degree_lt_card_verts v
  omega

end Graph

/-- A universal Ramsey statement at a fixed order. -/
def Forces (n N : ℕ) : Prop :=
  ∀ G : SimpleGraph (Fin N), C4.IsContained G ∨ (star n).IsContained Gᶜ

theorem forces_mono {n m N : ℕ} (hm : Forces n m) (hmN : m ≤ N) : Forces n N := by
  intro G
  let e := Fin.castLEEmb hmN
  rcases hm (G.comap e) with h | h
  · exact .inl (h.trans (SimpleGraph.Embedding.comap e G).isContained)
  · right
    refine h.trans (isContained_iff_exists_le_comap.mpr ⟨e, ?_⟩)
    intro x y hxy
    exact ⟨e.injective.ne hxy.1, hxy.2⟩

theorem forces_exists (n : ℕ) : ∃ N, Forces n N := by
  classical
  refine ⟨2 * n + 4, fun G => ?_⟩
  by_contra hn
  have h := not_or.mp hn
  have hthin := thin_iff.mpr h.1
  have hd := avoids_star_iff.mp h.2
  simp only [Fintype.card_fin] at hd
  let v : Fin (2 * n + 4) := ⟨0, by omega⟩
  have hl := local_bound hthin v (m := 2) (fun x => by have := hd x; omega)
  rw [Fintype.card_fin] at hl
  have := hd v
  omega

theorem ramsey_le_iff (n N : ℕ) : R n ≤ N ↔ Forces n N := by
  refine ⟨fun h => forces_mono (m := R n) ?_ h, fun h => Nat.sInf_le (s := {k | Forces n k}) h⟩
  exact Nat.sInf_mem (s := {k | Forces n k}) (forces_exists n)

open scoped Classical in
theorem ramsey_gt_iff (n N : ℕ) :
    N < R n ↔ ∃ G : SimpleGraph (Fin N), Thin G ∧ ∀ x, N - n ≤ G.degree x := by
  rw [← not_le, ramsey_le_iff, Forces]
  simp only [not_forall, not_or, thin_iff, avoids_star_iff, Fintype.card_fin]

theorem ramsey_pos (n : ℕ) : 0 < R n := by
  rw [ramsey_gt_iff]
  exact ⟨⊥, fun {_ _ _ _} _ h => h.elim, fun x => Fin.elim0 x⟩

namespace Polarity

/-- Affine points (x,y), one direction point D_x for each x, and the last point O.
The notation below uses the inner option for D_x and the outer one for O. -/
abbrev Pt (K : Type*) := Option (K × Option K)

variable {K : Type*} [Field K]

abbrev affine (x y : K) : Pt K := some (x, some y)
abbrev dirPt (x : K) : Pt K := some (x, none)
/-- Conjugacy: the form `X X' - Y Z' - Z Y'` vanishes, written out case by case. -/
def Inc : Pt K → Pt K → Prop
  | none, none => True
  | none, some (_, none) => True
  | some (_, none), none => True
  | some (x, none), some (a, some _) => a = x
  | some (x, some _), some (a, none) => x = a
  | some (x, some y), some (a, some b) => x * a = y + b
  | _, _ => False

theorem inc_symm {p q : Pt K} (h : Inc p q) : Inc q p := by
  rcases p with _ | ⟨a, _ | u⟩ <;> rcases q with _ | ⟨b, _ | v⟩ <;>
    simp_all [Inc, mul_comm, add_comm]

/-- Two affine points determine at most one affine polar line. -/
theorem affine_unique {a b u v x y X Y : K}
    (hne : a = b → u ≠ v) (h₁ : x*a = y+u) (h₂ : x*b = y+v)
    (h₃ : X*a = Y+u) (h₄ : X*b = Y+v) : x = X ∧ y = Y := by
  have h : a ≠ b := by
    intro e
    apply hne e
    rw [e] at h₁
    exact add_left_cancel (h₁.symm.trans h₂)
  have ex : x = X := by
    apply mul_right_cancel₀ (sub_ne_zero.mpr h)
    linear_combination h₁ - h₂ - h₃ + h₄
  subst X
  exact ⟨rfl, add_right_cancel (h₁.symm.trans h₃)⟩

theorem inc_unique {a b x y : Pt K} (hne : a ≠ b)
    (hxa : Inc x a) (hxb : Inc x b) (hya : Inc y a) (hyb : Inc y b) : x = y := by
  rcases a with _ | ⟨a, _ | u⟩ <;> rcases b with _ | ⟨b, _ | v⟩ <;>
    rcases x with _ | ⟨x, _ | i⟩ <;> rcases y with _ | ⟨y, _ | j⟩ <;>
    simp_all [Inc]
  exact affine_unique hne hxa hxb hya hyb

/-- The polarity graph: distinct points joined when they are conjugate. -/
def graph (K : Type*) [Field K] : SimpleGraph (Pt K) where
  Adj x y := x ≠ y ∧ Inc x y
  symm := ⟨fun _ _ h => ⟨h.1.symm, inc_symm h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

theorem graph_thin (K : Type*) [Field K] : Thin (graph K) :=
  fun _ _ _ _ hab h1 h2 h3 h4 =>
    inc_unique hab (inc_symm h1.2) (inc_symm h2.2) (inc_symm h3.2) (inc_symm h4.2)

/-- A Ramsey witness can be presented on any finite vertex type. -/
theorem lower_of_copy {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {n : ℕ}
    (ht : Thin G) (hd : ∀ x, Fintype.card V - n ≤ G.degree x) :
    Fintype.card V < R n := by
  classical
  by_contra! he
  let e := (Fintype.equivFin V).symm
  rcases (ramsey_le_iff _ _).mp he (G.comap e) with h | h
  · exact thin_iff.mp ht (h.trans (SimpleGraph.Embedding.comap e.toEmbedding G).isContained)
  · apply avoids_star_iff.mpr hd
    refine h.trans (isContained_iff_exists_le_comap.mpr ⟨e.toEmbedding, ?_⟩)
    intro x y hxy
    exact ⟨e.injective.ne hxy.1, hxy.2⟩

/-- A direction index, including a final point at infinity, lists a polar line. -/
def linePoint : Pt K → Option K → Pt K
  | none, none => none
  | none, some x => dirPt x
  | some (_, none), none => none
  | some (a, none), some x => affine a x
  | some (a, some _), none => dirPt a
  | some (a, some y), some x => affine x (a*x-y)

theorem line_injective (p : Pt K) : Function.Injective (linePoint p) := by
  rintro (_ | x) (_ | y) he
  all_goals rcases p with _ | ⟨a, _ | u⟩ <;> simp_all [linePoint, affine, dirPt]

theorem line_image (p t : Pt K) : (∃ x, linePoint p x = t) ↔ Inc p t := by
  rcases p with _ | ⟨a, _ | y⟩ <;> rcases t with _ | ⟨b, _ | z⟩ <;>
    simp [Option.exists, linePoint, dirPt, affine, Inc, eq_comm, eq_sub_iff_add_eq, add_comm]

variable [Fintype K] [DecidableEq K]

theorem order (K : Type*) [Fintype K] :
    Fintype.card (Pt K) = Fintype.card K ^ 2 + Fintype.card K + 1 := by
  simp [Pt]
  ring

open scoped Classical in
omit [DecidableEq K] in
/-- Exactly the absolute points lose a loop. -/
theorem degrees (p : Pt K) :
    (graph K).degree p = if Inc p p then Fintype.card K else Fintype.card K + 1 := by
  classical
  let S := univ.image (linePoint p)
  have hp (t : Pt K) : t ∈ S ↔ Inc p t := by simp [S, line_image]
  have hs : S.card = Fintype.card K + 1 := by
    unfold S
    rw [card_image_of_injective _ (line_injective p),
      card_univ, Fintype.card_option]
  have hn : (graph K).neighborFinset p = S.erase p := by
    ext t
    rw [mem_neighborFinset, mem_erase, hp]
    exact and_congr_left' ne_comm
  rw [← card_neighborFinset_eq_degree, hn]
  split
  · rename_i he
    rw [card_erase_of_mem ((hp _).mpr he), hs, Nat.add_sub_cancel]
  · rename_i he
    rw [erase_eq_of_notMem (mt (hp _).mp he), hs]

/-! ### Deleting points from a polarity graph -/

variable {K₀ : Type} [Field K₀] [Fintype K₀] [DecidableEq K₀]

open scoped Classical in
/-- Delete a set `D` of points. If every survivor loses at most `k` of its
`q + 1` incidences (its own loop included when it is absolute), the rest is a Ramsey witness. -/
theorem delete_lower (D : Finset (Pt K₀)) {n k : ℕ} (hk : k ≤ Fintype.card K₀ + 1)
    (hD : ∀ p, p ∉ D → (D.filter (Inc p)).card + (if Inc p p then 1 else 0) ≤ k)
    (hc : n + (Fintype.card K₀ + 1 - k) + D.card = Fintype.card K₀ ^ 2 + Fintype.card K₀ + 1) :
    n + (Fintype.card K₀ + 1 - k) < R n := by
  let e : (Dᶜ : Finset (Pt K₀)) ↪ Pt K₀ := ⟨Subtype.val, Subtype.val_injective⟩
  let G := (graph K₀).comap e
  have ht : Thin G := fun a b x y hab h1 h2 h3 h4 =>
    e.injective (graph_thin K₀ (e.injective.ne hab) h1 h2 h3 h4)
  have hcard : Fintype.card (Dᶜ : Finset (Pt K₀)) = n + (Fintype.card K₀ + 1 - k) := by
    rw [Fintype.card_coe, card_compl, order]; omega
  rw [← hcard]
  apply lower_of_copy ht
  intro p
  rw [hcard, Nat.add_sub_cancel_left]
  have hp : (p : Pt K₀) ∉ D := mem_compl.mp p.2
  have h1 := hD p.1 hp
  have h2 := degrees (p : Pt K₀)
  have h3 : (graph K₀).degree p ≤ G.degree p + (D.filter (Inc p.1)).card := by
    rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
    calc ((graph K₀).neighborFinset p).card
        ≤ ((G.neighborFinset p).map e ∪ D.filter (Inc p.1)).card := by
          apply card_le_card
          intro w hw
          rw [mem_neighborFinset] at hw
          by_cases hwD : w ∈ D
          · exact mem_union_right _ (mem_filter.mpr ⟨hwD, hw.2⟩)
          · refine mem_union_left _ (mem_map.mpr ⟨⟨w, mem_compl.mpr hwD⟩, ?_, rfl⟩)
            rw [mem_neighborFinset]
            exact hw
      _ ≤ _ := by
          refine (card_union_le _ _).trans ?_
          rw [card_map]
  split at h1 <;> rename_i hi
  · rw [ite_eq_left hi] at h2; omega
  · rw [ite_eq_right hi] at h2; omega

/-! ### A two-to-one count -/

omit [Field K₀] [Fintype K₀] in
/-- If a fixed-point-free involution on `A` preserves `f`, then `f` is at least
two-to-one, and its image has at most half as many elements. -/
theorem two_to_one {A S : Finset K₀} (f σ : K₀ → K₀)
    (hσ : ∀ u ∈ A, σ u ∈ A ∧ σ u ≠ u ∧ f (σ u) = f u) (hS : S ⊆ A.image f) :
    2 * S.card ≤ A.card := by
  have hm : ∀ u ∈ A, f u ∈ A.image f := fun u hu => mem_image_of_mem f hu
  rw [card_eq_sum_card_fiberwise hm]
  refine (Nat.mul_le_mul_left 2 (card_le_card hS)).trans ?_
  rw [mul_comm, ← smul_eq_mul]
  apply card_nsmul_le_sum
  intro x hx
  obtain ⟨u, hu, rfl⟩ := mem_image.mp hx
  obtain ⟨h1, h2, h3⟩ := hσ u hu
  exact one_lt_card.mpr ⟨σ u, mem_filter.mpr ⟨h1, h3⟩, u, mem_filter.mpr ⟨hu, rfl⟩, h2⟩

/-- A nonzero square. -/
def NZSq {K : Type*} [Field K] (a : K) : Prop := a ≠ 0 ∧ IsSquare a

/-! ### The line deletion, for every odd order -/

open scoped Classical in
/-- The points `(0,y)` of one line for which `-2y` is not a nonzero square. -/
def lineSet (K : Type*) [Field K] [Fintype K] [DecidableEq K] : Finset (Pt K) :=
  ((univ : Finset K).filter (fun y => ¬ NZSq (-(2*y)))).image (affine 0)

open scoped Classical in
theorem lineSet_card (h2 : (2:K₀) ≠ 0) :
    Fintype.card K₀ + 1 ≤ 2 * (lineSet K₀).card := by
  unfold lineSet
  rw [card_image_of_injective _ (by intro x y h; simpa [affine] using h)]
  have h := two_to_one (A := univ.erase (0:K₀))
    (S := (univ : Finset K₀).filter (fun y => NZSq (-(2*y)))) (fun u => -(u^2)/2) (fun u => -u)
    (by
      intro u hu
      have hu0 : u ≠ 0 := (mem_erase.mp hu).1
      refine ⟨mem_erase.mpr ⟨neg_ne_zero.mpr hu0, mem_univ _⟩, ?_, by ring⟩
      intro h
      have : 2 * u = 0 := by linear_combination -h
      exact (mul_ne_zero h2 hu0) this)
    (by
      intro y hy
      obtain ⟨hy0, r, hr⟩ := (mem_filter.mp hy).2
      refine mem_image.mpr ⟨r, mem_erase.mpr ⟨?_, mem_univ _⟩, ?_⟩
      · rintro rfl
        exact hy0 (by rw [hr, mul_zero])
      · field_simp
        linear_combination hr)
  have hs := card_filter_add_card_filter_not (s := (univ : Finset K₀)) (fun y => NZSq (-(2*y)))
  rw [card_erase_of_mem (mem_univ _), card_univ] at h
  rw [card_univ] at hs
  have := Fintype.card_pos (α := K₀)
  omega

/-- The line at infinity, which is the closed neighbourhood of `O`. -/
def infinity (K : Type*) [Fintype K] [DecidableEq K] : Finset (Pt K) :=
  insert none (univ.image dirPt)

omit [Field K₀] in
theorem infinity_card : (infinity K₀).card = Fintype.card K₀ + 1 := by
  unfold infinity
  rw [card_insert_of_notMem (by simp [dirPt]),
    card_image_of_injective _ (by intro x y h; simpa [dirPt] using h), card_univ]

open scoped Classical in
/-- For odd `q` and every `t ≤ (q-1)/2`, the line at infinity together with `t+1`
points of `lineSet` can be deleted. -/
theorem line_lower (h2 : (2:K₀) ≠ 0) {n t : ℕ} (ht : 2 * t + 1 ≤ Fintype.card K₀)
    (hn : n + t + Fintype.card K₀ = Fintype.card K₀ ^ 2) :
    n + (Fintype.card K₀ - 1) < R n := by
  have hU := lineSet_card h2
  obtain ⟨U, hUs, hUc⟩ := exists_subset_card_eq (s := lineSet K₀) (n := t+1) (by omega)
  have hUm : ∀ w ∈ U, ∃ y : K₀, ¬ NZSq (-(2*y)) ∧ w = affine 0 y := by
    intro w hw
    obtain ⟨y, hy, rfl⟩ := mem_image.mp (hUs hw)
    exact ⟨y, (mem_filter.mp hy).2, rfl⟩
  have hdis : Disjoint (infinity K₀) U := by
    rw [Finset.disjoint_left]
    intro w hw hw'
    obtain ⟨y, _, rfl⟩ := hUm w hw'
    simp [infinity, affine, dirPt] at hw
  have hq : 2 ≤ Fintype.card K₀ := Fintype.one_lt_card
  have h := delete_lower (infinity K₀ ∪ U) (n := n) (k := 2) (by omega) ?_ ?_
  · rwa [show Fintype.card K₀ + 1 - 2 = Fintype.card K₀ - 1 by omega] at h
  · intro p hp
    rw [mem_union, not_or] at hp
    rcases p with _ | ⟨a, _ | u⟩
    · exact absurd (mem_insert_self _ _) hp.1
    · exact absurd (mem_insert_of_mem (mem_image_of_mem dirPt (mem_univ a))) hp.1
    change ((infinity K₀ ∪ U).filter (Inc (affine a u))).card +
      (if Inc (affine a u) (affine a u) then 1 else 0) ≤ 2
    have hsub : (infinity K₀ ∪ U).filter (Inc (affine a u)) ⊆
        insert (dirPt a) (U.filter (Inc (affine a u))) := by
      intro w hw
      obtain ⟨hw, hi⟩ := mem_filter.mp hw
      rcases mem_union.mp hw with hw | hw
      · rcases mem_insert.mp hw with rfl | hw
        · exact hi.elim
        · obtain ⟨b, _, rfl⟩ := mem_image.mp hw
          have : a = b := hi
          subst this
          exact mem_insert_self _ _
      · exact mem_insert_of_mem (mem_filter.mpr ⟨hw, hi⟩)
    have hU1 : U.filter (Inc (affine a u)) ⊆ {affine 0 (-u)} := by
      intro w hw
      obtain ⟨hw, hi⟩ := mem_filter.mp hw
      obtain ⟨y, _, rfl⟩ := hUm w hw
      have hi : a * 0 = u + y := hi
      rw [show y = -u by linear_combination -hi]
      exact mem_singleton_self _
    have hc1 := (card_le_card hsub).trans (card_insert_le _ _)
    split
    · rename_i habs
      have habs : a * a = u + u := habs
      have : U.filter (Inc (affine a u)) = ∅ := by
        rw [eq_empty_iff_forall_notMem]
        intro w hw
        have hwu := mem_singleton.mp (hU1 hw)
        obtain ⟨hw, hi⟩ := mem_filter.mp hw
        obtain ⟨y, hy, hwy⟩ := hUm w hw
        have hyu : y = -u := by
          rw [hwy] at hwu; simpa [affine] using hwu
        apply hy
        refine ⟨?_, a, by rw [hyu]; linear_combination -habs⟩
        rw [hyu]
        intro h0
        have ha : a = 0 := by
          have : a * a = 0 := by linear_combination habs + h0
          simpa using this
        have hu : u = 0 := by
          have : 2 * u = 0 := by linear_combination h0
          exact (mul_eq_zero.mp this).resolve_left h2
        apply hp.2
        rw [ha, hu]
        rw [hwy, hyu, hu, neg_zero] at hw
        exact hw
      rw [this, card_empty] at hc1
      omega
    · have := (card_le_card hU1).trans (card_singleton _).le
      omega
  · rw [card_union_of_disjoint hdis, infinity_card, hUc]
    omega

/-! ### The subplane deletion, for every odd prime-power square order -/

section Square
variable {F K : Type} [Field F] [Fintype F] [DecidableEq F] [Field K] [Fintype K] [DecidableEq K]
  [Algebra F K]

/-- Read a point of the small plane in the large one. -/
def lift : Pt F → Pt K
  | none => none
  | some (a, none) => dirPt (algebraMap F K a)
  | some (a, some u) => affine (algebraMap F K a) (algebraMap F K u)

omit [Fintype F] [DecidableEq F] [Fintype K] [DecidableEq K] in
theorem lift_injective : Function.Injective (lift (F := F) (K := K)) := by
  have h := (algebraMap F K).injective
  intro p r e
  rcases p with _ | ⟨a, _ | u⟩ <;> rcases r with _ | ⟨b, _ | v⟩ <;>
    simp_all [lift, dirPt, affine, h.eq_iff]

omit [Fintype F] [DecidableEq F] [Fintype K] [DecidableEq K] in
theorem lift_inc {p r : Pt F} (h : Inc p r) : Inc (lift p : Pt K) (lift r) := by
  rcases p with _ | ⟨a, _ | u⟩ <;> rcases r with _ | ⟨b, _ | v⟩ <;>
    simp_all [lift, dirPt, affine, Inc, ← map_mul, ← map_add]

omit [Fintype F] in
/-- Two points of a plane have a common neighbour (possibly one of themselves). -/
theorem exists_pole {a b : Pt F} (hab : a ≠ b) : ∃ x, Inc x a ∧ Inc x b := by
  rcases a with _ | ⟨a, _ | u⟩ <;> rcases b with _ | ⟨b, _ | v⟩
  · exact absurd rfl hab
  · exact ⟨none, trivial, trivial⟩
  · exact ⟨dirPt b, trivial, rfl⟩
  · exact ⟨none, trivial, trivial⟩
  · exact ⟨none, trivial, trivial⟩
  · exact ⟨affine a (a*b-v), rfl, by change a*b = a*b-v+v; ring⟩
  · exact ⟨dirPt a, rfl, trivial⟩
  · exact ⟨affine b (b*a-u), by change b*a = b*a-u+u; ring, rfl⟩
  · by_cases h : a = b
    · subst h
      exact ⟨dirPt a, rfl, rfl⟩
    · have h' : a - b ≠ 0 := sub_ne_zero.mpr h
      refine ⟨affine ((u-v)/(a-b)) ((u-v)/(a-b)*a-u), ?_, ?_⟩
      · change (u-v)/(a-b)*a = (u-v)/(a-b)*a-u+u
        ring
      · change (u-v)/(a-b)*b = (u-v)/(a-b)*a-u+v
        field_simp
        ring

variable (F K) in
/-- The subplane: all points with coordinates in the small field. -/
def subplane : Finset (Pt K) := univ.image (lift (F := F) (K := K))


omit [Fintype K] [DecidableEq F] in
theorem subplane_card : (subplane F K).card = Fintype.card F ^ 2 + Fintype.card F + 1 := by
  unfold subplane
  rw [card_image_of_injective _ lift_injective, card_univ, order]

open scoped Classical in
omit [Fintype K] in
/-- A point outside the subplane sees at most one point of it. -/
theorem subplane_inc {p : Pt K} (hp : p ∉ subplane F K) :
    ((subplane F K).filter (Inc p)).card ≤ 1 := by
  rw [card_le_one]
  intro a ha b hb
  obtain ⟨ha, hpa⟩ := mem_filter.mp ha
  obtain ⟨hb, hpb⟩ := mem_filter.mp hb
  obtain ⟨a, _, rfl⟩ := mem_image.mp ha
  obtain ⟨b, _, rfl⟩ := mem_image.mp hb
  by_contra hne
  obtain ⟨x, hxa, hxb⟩ := exists_pole (fun e => hne (congrArg lift e))
  apply hp
  rw [inc_unique hne hpa hpb (lift_inc hxa) (lift_inc hxb)]
  exact mem_image_of_mem _ (mem_univ _)

open scoped Classical in
/-- The points `(x, c/2)` for which `x^2-c` is not a nonzero square. -/
def conicSet (c : K) : Finset (Pt K) :=
  ((univ : Finset K).filter (fun x => ¬ NZSq (x^2-c))).image (fun x => affine x (c/2))

open scoped Classical in
theorem conicSet_card (h2 : (2:K) ≠ 0) {r : K} (hr : r ≠ 0) :
    Fintype.card K + 3 ≤ 2 * (conicSet (r^2)).card := by
  unfold conicSet
  rw [card_image_of_injective _ (by intro x y h; simpa [affine] using h)]
  have hrr : r ≠ -r := by
    intro h
    exact mul_ne_zero h2 hr (by linear_combination h)
  have hA : (univ \ {0, r, -r} : Finset K).card + 3 = Fintype.card K := by
    have h3 : ({0, r, -r} : Finset K).card = 3 := by
      rw [card_eq_three]
      exact ⟨0, r, -r, hr.symm, (neg_ne_zero.mpr hr).symm, hrr, rfl⟩
    have := card_sdiff_add_card_eq_card (subset_univ ({0, r, -r} : Finset K))
    rwa [h3, card_univ] at this
  have h := two_to_one (A := univ \ {0, r, -r})
    (S := (univ : Finset K).filter (fun x => NZSq (x^2-r^2)))
    (fun u => (u+r^2/u)/2) (fun u => r^2/u)
    (by
      intro u hu
      simp only [mem_sdiff, mem_univ, true_and, mem_insert, mem_singleton, not_or] at hu ⊢
      obtain ⟨hu0, hu1, hu2⟩ := hu
      have hne : u^2 ≠ r^2 := by
        intro h
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp h with h | h
        · exact hu1 h
        · exact hu2 h
      refine ⟨⟨div_ne_zero (pow_ne_zero 2 hr) hu0, ?_, ?_⟩, ?_, ?_⟩
      · intro h
        rw [div_eq_iff hu0] at h
        exact hu1 (mul_left_cancel₀ hr (by linear_combination -h))
      · intro h
        rw [div_eq_iff hu0] at h
        exact hu2 (mul_left_cancel₀ hr (by linear_combination h))
      · intro h
        rw [div_eq_iff hu0] at h
        exact hne (by linear_combination -h)
      · field_simp
        ring)
    (by
      intro x hx
      obtain ⟨hx0, v, hv⟩ := (mem_filter.mp hx).2
      have hv0 : v ≠ 0 := by
        rintro rfl
        exact hx0 (by rw [hv, mul_zero])
      have hprod : (x+v)*(x-v) = r^2 := by linear_combination hv
      have hu0 : x+v ≠ 0 := by
        intro h
        rw [h, zero_mul] at hprod
        exact pow_ne_zero 2 hr hprod.symm
      have key : ∀ z : K, z^2 = r^2 → x+v = z → False := by
        intro z hz h
        have : (x+v)*(2*v) = 0 := by rw [← h] at hz; linear_combination hz - hprod
        exact mul_ne_zero hu0 (mul_ne_zero h2 hv0) this
      refine mem_image.mpr ⟨x+v, ?_, ?_⟩
      · simp only [mem_sdiff, mem_univ, true_and, mem_insert, mem_singleton, not_or]
        exact ⟨hu0, key r rfl, key (-r) (by ring)⟩
      · rw [← hprod]
        field_simp
        ring)
  have hs := card_filter_add_card_filter_not (s := (univ : Finset K)) (fun x => NZSq (x^2-r^2))
  rw [card_univ] at hs
  omega

omit [Fintype K] [DecidableEq K] in
/-- Every element of the small field is a square in the large one, once one nonsquare is. -/
theorem square_lift {g : F} (hg : ¬ IsSquare g) {r : K}
    (hr : r^2 = algebraMap F K g) (c : F) : IsSquare (algebraMap F K c) := by
  have hg0 : g ≠ 0 := by
    rintro rfl
    exact hg (IsSquare.zero)
  by_cases hc : IsSquare c
  · exact hc.map (algebraMap F K)
  have hc0 : c ≠ 0 := by
    rintro rfl
    exact hc (IsSquare.zero)
  have h1 : quadraticChar F (c*g) = 1 := by
    rw [map_mul, quadraticChar_neg_one_iff_not_isSquare.mpr hc,
      quadraticChar_neg_one_iff_not_isSquare.mpr hg]
    rfl
  obtain ⟨b, hb⟩ := (quadraticChar_one_iff_isSquare (mul_ne_zero hc0 hg0)).mp h1
  have hr0 : r ≠ 0 := by
    rintro rfl
    apply hg0
    apply (algebraMap F K).injective
    rw [← hr, map_zero]
    ring
  refine ⟨algebraMap F K b / r, ?_⟩
  have hb' : algebraMap F K c * r^2 = algebraMap F K b * algebraMap F K b := by
    rw [hr, ← map_mul, hb, map_mul]
  field_simp
  linear_combination hb'

open scoped Classical in
/-- For `|K| = |F|^2` odd and `s-1 ≤ t ≤ s+(q+1)/2`, the subplane over `F` together with
`t+1-s` points of `conicSet` can be deleted. -/
theorem subplane_lower (h2 : ringChar F ≠ 2) {g : F} (hg : ¬ IsSquare g) {r : K}
    (hr : r^2 = algebraMap F K g) (hq : Fintype.card K = Fintype.card F ^ 2) {n t : ℕ}
    (h1 : Fintype.card F ≤ t + 1) (h3 : 2 * t ≤ 2 * Fintype.card F + Fintype.card K + 1)
    (hn : n + t + Fintype.card K = Fintype.card K ^ 2) :
    n + (Fintype.card K - 1) < R n := by
  have h2F : (2:F) ≠ 0 := Ring.two_ne_zero h2
  have h2K : (2:K) ≠ 0 := by
    have h := (map_ne_zero (algebraMap F K)).mpr h2F
    rwa [map_ofNat] at h
  have hg0 : g ≠ 0 := by
    rintro rfl
    exact hg (IsSquare.zero)
  have hr0 : r ≠ 0 := by
    rintro rfl
    apply hg0
    apply (algebraMap F K).injective
    rw [← hr, map_zero]
    ring
  have hU := conicSet_card h2K hr0
  obtain ⟨U, hUs, hUc⟩ := exists_subset_card_eq (s := conicSet (r^2)) (n := t+1-Fintype.card F)
    (by omega)
  have hUm : ∀ w ∈ U, ∃ x : K, ¬ NZSq (x^2-r^2) ∧ w = affine x (r^2/2) := by
    intro w hw
    obtain ⟨y, hy, rfl⟩ := mem_image.mp (hUs hw)
    exact ⟨y, (mem_filter.mp hy).2, rfl⟩
  have hdis : Disjoint (subplane F K) U := by
    rw [Finset.disjoint_left]
    intro w hw hw'
    obtain ⟨x, hx, rfl⟩ := hUm w hw'
    obtain ⟨p, _, hp⟩ := mem_image.mp hw
    rcases p with _ | ⟨a, _ | u⟩
    · simp [lift, affine] at hp
    · simp [lift, affine, dirPt] at hp
    · have hxa : algebraMap F K a = x := by
        have := hp
        simp only [lift, affine, Option.some.injEq, Prod.mk.injEq] at this
        exact this.1
      apply hx
      have e : x^2 - r^2 = algebraMap F K (a^2-g) := by
        rw [map_sub, map_pow, hr, hxa]
      rw [e]
      refine ⟨?_, square_lift hg hr _⟩
      rw [map_ne_zero]
      intro h
      exact hg ⟨a, by linear_combination -h⟩
  have hF : 2 ≤ Fintype.card F := Fintype.one_lt_card
  have hK : 2 ≤ Fintype.card K := Fintype.one_lt_card
  have h := delete_lower (subplane F K ∪ U) (n := n) (k := 2) (by omega) ?_ ?_
  · rwa [show Fintype.card K + 1 - 2 = Fintype.card K - 1 by omega] at h
  · intro p hp
    rw [mem_union, not_or] at hp
    have hP := subplane_inc hp.1
    rw [filter_union]
    have hc := card_union_le ((subplane F K).filter (Inc p)) (U.filter (Inc p))
    split
    · rename_i habs
      have hz : U.filter (Inc p) = ∅ := by
        rw [eq_empty_iff_forall_notMem]
        intro w hw0
        obtain ⟨hw, hi⟩ := mem_filter.mp hw0
        clear hw0
        obtain ⟨x, hx, rfl⟩ := hUm w hw
        rcases p with _ | ⟨a, _ | u⟩
        · exact hi
        · exact habs
        have hi : a * x = u + r^2/2 := hi
        have habs : a * a = u + u := habs
        have ha : a ≠ 0 := by
          rintro rfl
          have hu : u = 0 := by
            have : 2 * u = 0 := by linear_combination -habs
            exact (mul_eq_zero.mp this).resolve_left h2K
          apply hp.1
          refine mem_image.mpr ⟨affine 0 0, mem_univ _, ?_⟩
          simp [lift, affine, hu]
        have hix : 2 * a * x = a^2 + r^2 := by
          field_simp at hi
          linear_combination hi - habs
        by_cases hra : a^2 = r^2
        · have hxa : x = a := by
            apply mul_left_cancel₀ (mul_ne_zero h2K ha)
            linear_combination hix - hra
          have hu : u = r^2/2 := by
            field_simp
            linear_combination hra - habs
          apply hp.2
          rw [hxa, ← hu] at hw
          exact hw
        · apply hx
          have e : x^2 - r^2 = (a^2-r^2)/(2*a) * ((a^2-r^2)/(2*a)) := by
            field_simp
            linear_combination (2*a*x + a^2 + r^2) * hix
          rw [e]
          have : (a^2-r^2)/(2*a) ≠ 0 :=
            div_ne_zero (sub_ne_zero.mpr hra) (mul_ne_zero h2K ha)
          exact ⟨mul_ne_zero this this, ⟨_, rfl⟩⟩
      rw [hz, card_empty] at hc
      rw [hz]
      omega
    · have hU1 : (U.filter (Inc p)).card ≤ 1 := by
        rw [card_le_one]
        intro a ha b hb
        obtain ⟨ha, hpa⟩ := mem_filter.mp ha
        obtain ⟨hb, hpb⟩ := mem_filter.mp hb
        obtain ⟨x, _, rfl⟩ := hUm a ha
        obtain ⟨y, _, rfl⟩ := hUm b hb
        by_contra hne
        apply hp.1
        have hpole : ∀ z : K, Inc (affine 0 (-(r^2/2)) : Pt K) (affine z (r^2/2)) := by
          intro z
          change 0 * z = -(r^2/2) + r^2/2
          ring
        rw [inc_unique hne hpa hpb (hpole x) (hpole y)]
        refine mem_image.mpr ⟨affine 0 (-(g/2)), mem_univ _, ?_⟩
        simp [lift, affine, hr, map_ofNat]
      omega
  · rw [card_union_of_disjoint hdis, subplane_card, hUc]
    omega

end Square

end Polarity

/-! ## The exact values -/

theorem ramsey_mono (n : ℕ) : R n ≤ R (n+1) := by
  classical
  by_contra! h
  obtain ⟨G, ht, hd⟩ := (ramsey_gt_iff _ _).mp h
  have := (ramsey_gt_iff (n+1) (R (n+1))).mpr ⟨G, ht, fun x => by have := hd x; omega⟩
  omega

/-- The parity upper bound for odd `q` (classical): a counterexample would be a
`q`-regular graph on the odd number `q^2-t` of vertices. -/
theorem odd_upper {q t n : ℕ} (hq : Odd q) (ht : Even t) (h2 : 2 ≤ t)
    (hn : n + t + q = q^2) : R n ≤ n + q := by
  classical
  by_contra! hw
  obtain ⟨G, hG, hd⟩ := (ramsey_gt_iff _ _).mp hw
  have hq2 : 2 ≤ q := by
    by_contra! h
    interval_cases q <;> omega
  obtain ⟨m, rfl⟩ : ∃ m, q = m + 1 := ⟨q-1, by omega⟩
  have hd' (x) : m + 1 ≤ G.degree x := by have := hd x; omega
  have heq (x) : G.degree x = m + 1 := by
    have h := local_bound hG x hd'
    rw [Fintype.card_fin] at h
    by_contra hne
    have hhi : m + 2 ≤ G.degree x := by have := hd' x; omega
    nlinarith only [h, hn, h2, Nat.mul_le_mul_right m hhi]
  have h := G.sum_degrees_eq_twice_card_edges
  simp only [heq, sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at h
  have hodd : Odd (n + (m+1)) := by
    have h1 : Odd ((m+1)^2) := hq.pow
    have h3 : Odd (n + (m+1) + t) := by rwa [show n + (m+1) + t = (m+1)^2 by omega]
    exact (Nat.odd_add.mp h3).mpr ht
  have h4 := Nat.not_even_iff_odd.mpr (hodd.mul hq)
  exact h4 ⟨_, h.trans (two_mul _)⟩

section Fields
open Polynomial

/-- A finite field with a nonsquare `g` has a quadratic extension containing a root of `g`. -/
theorem exists_extension {F : Type} [Field F] [Fintype F] {g : F} (hg : ¬ IsSquare g) :
    ∃ (K : Type) (_ : Field K) (_ : Fintype K) (_ : Algebra F K) (r : K),
      r^2 = algebraMap F K g ∧ Fintype.card K = Fintype.card F ^ 2 := by
  classical
  have hm : (X^2 - C g : F[X]).Monic := monic_X_pow_sub_C g two_ne_zero
  have hdeg : (X^2 - C g : F[X]).natDegree = 2 := natDegree_X_pow_sub_C _
  have hirr : Irreducible (X^2 - C g : F[X]) := by
    rw [hm.irreducible_iff_roots_eq_zero_of_degree_le_three (by omega) (by omega),
      Multiset.eq_zero_iff_forall_notMem]
    intro a ha
    have h := (mem_roots hm.ne_zero).mp ha
    have h : a^2 - g = 0 := by simpa [IsRoot] using h
    exact hg ⟨a, by linear_combination -h⟩
  have : Fact (Irreducible (X^2 - C g : F[X])) := ⟨hirr⟩
  let B := AdjoinRoot.powerBasis hm.ne_zero
  have : Module.Finite F (AdjoinRoot (X^2 - C g)) := B.finite
  have : Finite (AdjoinRoot (X^2 - C g)) := Module.finite_of_finite F
  let : Fintype (AdjoinRoot (X^2 - C g)) := Fintype.ofFinite _
  refine ⟨AdjoinRoot (X^2 - C g), inferInstance, inferInstance, inferInstance,
    AdjoinRoot.root _, ?_, ?_⟩
  · have h := AdjoinRoot.eval₂_root (X^2 - C g)
    rw [eval₂_sub, eval₂_pow, eval₂_X, eval₂_C] at h
    exact sub_eq_zero.mp h
  · rw [Module.card_eq_pow_finrank (K := F), B.finrank, AdjoinRoot.powerBasis_dim, hdeg]

end Fields

/-- Odd prime powers are orders of finite fields of odd characteristic. -/
theorem exists_odd_field {q : ℕ} (hq : IsPrimePow q) (ho : Odd q) :
    ∃ (F : Type) (_ : Field F) (_ : Fintype F), Fintype.card F = q ∧ ringChar F ≠ 2 := by
  classical
  obtain ⟨p, e, hp, he, rfl⟩ := hq
  have : Fact p.Prime := ⟨Nat.prime_iff.mpr hp⟩
  let : Fintype (GaloisField p e) := Fintype.ofFinite _
  refine ⟨GaloisField p e, inferInstance, inferInstance, ?_, ?_⟩
  · rw [← Nat.card_eq_fintype_card, GaloisField.card p e he.ne']
  · rw [ringChar.eq (GaloisField p e) p]
    rintro rfl
    exact Nat.not_even_iff_odd.mpr ho ((even_two).pow_of_ne_zero he.ne')

/-- For every odd prime power `q` and `t ≤ (q-1)/2`: `q^2-t ≤ R(q^2-q-t)`. -/
theorem odd_lower {q t n : ℕ} (hq : IsPrimePow q) (ho : Odd q) (ht : 2 * t + 1 ≤ q)
    (hn : n + t + q = q^2) : n + q ≤ R n := by
  classical
  obtain ⟨F, _, _, rfl, h2⟩ := exists_odd_field hq ho
  have := Polarity.line_lower (Ring.two_ne_zero h2) ht hn
  have := Fintype.card_pos (α := F)
  omega

/-- For `q = s^2` an odd prime-power square the lower bound holds up to
`t = s + (q+1)/2`, for every `t` of either parity. -/
theorem odd_square_lower {s q t n : ℕ} (hs : IsPrimePow s) (ho : Odd s) (hq : q = s^2)
    (ht : 2 * t ≤ 2 * s + q + 1) (hn : n + t + q = q^2) : n + q ≤ R n := by
  classical
  by_cases hsmall : 2 * t + 1 ≤ q
  · refine odd_lower ?_ ?_ hsmall hn
    · rw [hq]; exact hs.pow two_ne_zero
    · rw [hq]; exact ho.pow
  obtain ⟨F, _, _, hF, h2⟩ := exists_odd_field hs ho
  obtain ⟨g, hg⟩ := FiniteField.exists_nonsquare h2
  obtain ⟨K, _, _, _, r, hr, hK⟩ := exists_extension hg
  have hKq : Fintype.card K = q := by rw [hK, hF, hq]
  have hs2 : 2 ≤ s := hs.two_le
  have hs3 : 3 ≤ s := by
    obtain ⟨k, hk⟩ := ho
    omega
  have h := Polarity.subplane_lower h2 hg hr hK (n := n) (t := t)
    (by rw [hF]; nlinarith) (by rw [hF, hKq]; omega) (by rw [hKq]; exact hn)
  rw [hKq] at h
  omega

/-- **Main theorem.** Let `s` be an odd prime power, `q = s^2`, and let `t` be even with
`2 ≤ t ≤ s + (q+1)/2`. Then `R(C₄, K_{1, q^2-q-t}) = q^2 - t`. -/
theorem odd_square_exact {s q t : ℕ} (hs : IsPrimePow s) (ho : Odd s) (hq : q = s^2)
    (ht : Even t) (h2 : 2 ≤ t) (hT : t ≤ s + (q+1)/2) :
    R (q^2 - q - t) = q^2 - t := by
  have hs2 : 2 ≤ s := hs.two_le
  have hs3 : 3 ≤ s := by
    obtain ⟨k, hk⟩ := ho
    omega
  have hq9 : 3 * s ≤ q := by rw [hq]; nlinarith
  have hqq : 9 * q ≤ q^2 := by nlinarith
  have hn : (q^2 - q - t) + t + q = q^2 := by omega
  have hqo : Odd q := by rw [hq]; exact ho.pow
  have h1 := odd_upper hqo ht h2 hn
  have h3 := odd_square_lower hs ho hq (by omega) hn
  omega

/-- For odd `t` in the same range the value is one of two consecutive numbers. -/
theorem odd_square_two_values {s q t : ℕ} (hs : IsPrimePow s) (ho : Odd s) (hq : q = s^2)
    (ht : Odd t) (h3 : 3 ≤ t) (hT : t ≤ s + (q+1)/2) :
    q^2 - t ≤ R (q^2 - q - t) ∧ R (q^2 - q - t) ≤ q^2 - t + 1 := by
  have hs2 : 2 ≤ s := hs.two_le
  have hs3 : 3 ≤ s := by
    obtain ⟨k, hk⟩ := ho
    omega
  have hq9 : 3 * s ≤ q := by rw [hq]; nlinarith
  have hqq : 9 * q ≤ q^2 := by nlinarith
  have hn : (q^2 - q - t) + t + q = q^2 := by omega
  have h4 := odd_square_lower hs ho hq (by omega) hn
  have h5 := ramsey_mono (q^2 - q - t)
  have ht' : Even (t-1) := by
    obtain ⟨k, hk⟩ := ht
    exact ⟨k, by omega⟩
  have h6 := odd_square_exact hs ho hq ht' (by omega) (by omega)
  rw [show q^2 - q - (t-1) = q^2 - q - t + 1 by omega] at h6
  omega

/-- The formula at `t = (q+7)/2` for every odd prime-power square `q = s^2`. J. Beltran (27 December
2026) proved it for powers of certain base orders and noted that his conjecture on base
configurations would give it for all such `q`. That conjecture itself is not proved here. -/
theorem beltran {s q : ℕ} (hs : IsPrimePow s) (ho : Odd s) (hq : q = s^2) :
    R (q^2 - q - (q+7)/2) = q^2 - (q+7)/2 := by
  obtain ⟨k, hk⟩ := ho
  have hs2 : 2 ≤ s := hs.two_le
  obtain ⟨j, hj⟩ := Nat.even_mul_succ_self k
  have hq8 : q = 8*j + 1 := by rw [hq, hk]; linear_combination 4 * hj
  exact odd_square_exact hs ⟨k, hk⟩ hq ⟨2*j+2, by omega⟩ (by omega) (by omega)

theorem ramsey_582 : R 582 = 607 :=
  odd_square_exact (s := 5) (q := 25) (t := 18) (Nat.prime_five.isPrimePow) (by decide) rfl
    (by decide) (by decide) (by decide)

theorem ramsey_2320 : R 2320 = 2369 :=
  odd_square_exact (s := 7) (q := 49) (t := 32) (Nat.prime_seven.isPrimePow) (by decide) rfl
    (by decide) (by decide) (by decide)

#print axioms odd_square_exact
#print axioms odd_square_two_values
#print axioms odd_square_lower
#print axioms odd_lower
#print axioms beltran
#print axioms ramsey_582
#print axioms ramsey_2320


/-! ## The value at 199 leaves

Boza (arXiv:2409.12770v2, Theorem 4) proves `R(m^2+3) ≤ m^2+m+4` for `m ≡ 2 (mod 6)`,
`m ≥ 8`. A short proof is included. The matching graph on 213 vertices is stored as bit rows.
-/

section Small
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Degree into a specified set of points. -/
def into (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) (x : V) : ℕ :=
  ((G.neighborFinset x) ∩ S).card

omit [DecidableEq V] in
/-- At small excess every vertex is forced to have the minimum degree. -/
theorem forces_regular {d : ℕ} (ht : Thin G) (hd : ∀ x, d + 1 ≤ G.degree x)
    (hN : Fintype.card V ≤ (d + 2) * d) : ∀ x, G.degree x = d + 1 := by
  classical
  intro x
  have h := local_bound ht x hd
  have := hd x
  by_contra he
  have := Nat.mul_le_mul_right d (show d + 2 ≤ G.degree x by omega)
  omega

theorem shared_at_most_one (ht : Thin G) {x v : V} (hx : x ≠ v) :
    (G.neighborFinset x ∩ G.neighborFinset v).card ≤ 1 := by
  apply card_le_one_iff.mpr
  intro a b ha hb
  simp only [mem_inter, mem_neighborFinset] at ha hb
  exact ht hx ha.1 ha.2 hb.1 hb.2

end Small

namespace CubicLeave
variable {V : Type*} [Fintype V] [LinearOrder V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {m : ℕ}

theorem even_inside (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    Even (∑ x ∈ S, (G.neighborFinset x ∩ S).card) := by
  let f : V → V → ℕ := fun x y => if G.Adj x y ∧ x < y then 1 else 0
  refine ⟨∑ x ∈ S, ∑ y ∈ S, f x y, ?_⟩
  conv_rhs => rhs; rw [sum_comm]
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro x _
  rw [← sum_add_distrib, inter_comm, ← filter_mem_eq_inter, card_filter]
  apply sum_congr rfl
  intro y _
  simp only [mem_neighborFinset]
  by_cases h : G.Adj x y
  · rcases lt_or_gt_of_ne h.ne with hl | hl
    · simp [f, h, h.symm, hl, not_lt_of_ge hl.le]
    · simp [f, h, h.symm, hl, not_lt_of_ge hl.le]
  · simp [f,h, mt Adj.symm h]

/-- The vertices with no common neighbour with `x`, and `x` itself. -/
def unseen (G : SimpleGraph V) [DecidableRel G.Adj] (x : V) : Finset V :=
  (reach G x (G.neighborFinset x))ᶜ

theorem mem_unseen {x y : V} :
    y ∈ unseen G x ↔ (x = y ∨ ∀ z, G.Adj x z → ¬ G.Adj y z) := by
  rw [unseen,mem_compl,mem_reach]
  simp only [mem_neighborFinset]
  constructor
  · intro h
    by_cases e : x = y
    · exact .inl e
    exact .inr (fun z hx hy => h ⟨z,hx,Ne.symm e,hy.symm⟩)
  · rintro (e|h) ⟨z,hx,hn,hy⟩
    · exact hn e.symm
    exact h z hx hy.symm

@[simp] theorem self_unseen (x : V) : x ∈ unseen G x :=
  mem_unseen.mpr (.inl rfl)

theorem link_parity (ht : Thin G) (x : V) :
    ∃ a, G.degree x = a+a + into G (unseen G x) x := by
  have hs (y) (hy : y ∈ G.neighborFinset x) :
      (G.neighborFinset y ∩ G.neighborFinset x).card +
        (if y ∈ unseen G x then 1 else 0) = 1 := by
    have hxy := (mem_neighborFinset _ _ _).mp hy
    by_cases hu : y ∈ unseen G x
    · rw [ite_eq_left hu]
      have he := (mem_unseen.mp hu).resolve_left hxy.ne
      have hem : G.neighborFinset y ∩ G.neighborFinset x = ∅ := by
        apply eq_empty_of_forall_notMem
        intro z hz
        simp only [mem_inter,mem_neighborFinset] at hz
        exact he z hz.2 hz.1
      simp [hem]
    · rw [ite_eq_right hu,add_zero]
      have ne := mt (fun h => mem_unseen.mpr (Or.inr h)) hu
      push Not at ne
      obtain ⟨w,hw,hw'⟩ := ne
      apply card_eq_one.mpr
      refine ⟨w,eq_singleton_iff_unique_mem.mpr ⟨by simp [hw,hw'],?_⟩⟩
      intro z hz
      simp only [mem_inter,mem_neighborFinset] at hz
      exact ht hxy.ne hz.2 hz.1 hw hw'
  have hsum := sum_congr (s₁ := G.neighborFinset x) rfl hs
  rw [sum_add_distrib, ← card_filter,filter_mem_eq_inter,sum_const,smul_eq_mul,
    mul_one,card_neighborFinset_eq_degree] at hsum
  obtain ⟨a,ha⟩ := even_inside G (G.neighborFinset x)
  exact ⟨a,by unfold into;omega⟩

/-- A witness at m²+3 has a regular graph of uncovered pairs of
degree three. We include each vertex itself in its unseen set. -/
structure Data (G : SimpleGraph V) [DecidableRel G.Adj] (m : ℕ) : Prop where
  thin : Thin G
  size : Fintype.card V = (m+1)*m+4
  reg : ∀ x, G.degree x = m+1
  even : Even m
  large : 4 ≤ m

variable (D : Data G m)
include D

theorem Data.four (v : V) : (unseen G v).card = 4 := by
  unfold unseen
  rw [card_compl,reach_card D.thin v (Finset.Subset.refl _)]
  simp only [D.reg,Nat.add_sub_cancel,sum_const,smul_eq_mul,card_neighborFinset_eq_degree,
    D.size,Nat.add_sub_cancel_left]

theorem Data.positive (v : V) : 0 < into G (unseen G v) v := by
  obtain ⟨a,ha⟩ := link_parity D.thin v
  obtain ⟨b,hb⟩ := D.even
  rw [D.reg] at ha
  omega

/-- If the three uncovered pairs at v are all edges, choose a
triangle v-u-t and an edge u-w in no triangle. The other neighbours
of w must meet distinct branches at v, excluding both u and t. -/
theorem Data.unsaturated (v : V)
    (h : ∀ y ∈ unseen G v, y ≠ v → G.Adj v y) : False := by
  have hs : ¬ G.neighborFinset v ⊆ unseen G v := by
    intro hle
    have hh := card_le_card hle
    rw [card_neighborFinset_eq_degree,D.reg,D.four] at hh
    have := D.large
    omega
  obtain ⟨u,hu,hno⟩ := not_subset.mp hs
  have hvu := (mem_neighborFinset _ _ _).mp hu
  have ha : u ∈ reach G v (G.neighborFinset v) := by
    by_contra ha
    exact hno (mem_compl.mpr ha)
  obtain ⟨t,ht,_,htu⟩ := mem_reach.mp ha
  have hvt := (mem_neighborFinset _ _ _).mp ht
  obtain ⟨w,hw⟩ := card_pos.mp (D.positive u)
  obtain ⟨hw',huw'⟩ := mem_inter.mp hw
  have huw := (mem_neighborFinset _ _ _).mp hw'
  have hno' := (mem_unseen.mp huw').resolve_left huw.ne
  have hwv : ¬ G.Adj w v := hno' v hvu.symm
  have hwv' : w ≠ v := by rintro rfl;exact hno' t htu.symm hvt
  have hwt : w ≠ t := by rintro rfl;exact hwv hvt.symm
  let A := ((G.neighborFinset v).erase u).erase t
  have hh : (G.neighborFinset w).erase u ⊆
      A.biUnion (fun p => G.neighborFinset p ∩ G.neighborFinset w) := by
    intro y hy
    obtain ⟨hne,hwy⟩ := mem_erase.mp hy
    have hwy' := (mem_neighborFinset _ _ _).mp hwy
    have hyv : y ≠ v := by rintro rfl;exact hwv hwy'
    have hny : ¬ G.Adj v y := fun hy' =>
      hne (D.thin hwv' hwy' hy' huw.symm hvu)
    have hr : y ∈ reach G v (G.neighborFinset v) := by
      by_contra he
      exact hny (h y (mem_compl.mpr he) hyv)
    obtain ⟨p,hp,_,hpy⟩ := mem_reach.mp hr
    have hpu : p ≠ u := by rintro rfl;exact hno' y hpy hwy'
    have hpt : p ≠ t := by
      rintro rfl
      exact hne (D.thin hwt hwy' hpy huw.symm htu)
    exact mem_biUnion.mpr ⟨p,mem_erase.mpr ⟨hpt,mem_erase.mpr ⟨hpu,hp⟩⟩,
      mem_inter.mpr ⟨(mem_neighborFinset _ _ _).mpr hpy,hwy⟩⟩
  have hl (p : V) (hp : p ∈ A) :
      (G.neighborFinset p ∩ G.neighborFinset w).card ≤ 1 := by
    apply shared_at_most_one D.thin
    intro he
    have h' := (mem_neighborFinset _ _ _).mp (mem_erase.mp (mem_erase.mp hp).2).2
    exact hwv (he ▸ h'.symm)
  have hle : ((G.neighborFinset w).erase u).card ≤ A.card := by
    apply (card_le_card hh).trans
    apply card_biUnion_le.trans
    exact (sum_le_sum hl).trans (by simp)
  unfold A at hle
  rw [card_erase_of_mem ((mem_neighborFinset _ _ _).mpr huw.symm),
    card_erase_of_mem (mem_erase.mpr ⟨htu.ne,ht⟩),card_erase_of_mem hu,
    card_neighborFinset_eq_degree,card_neighborFinset_eq_degree,D.reg,D.reg] at hle
  have := D.large
  omega

theorem Data.single (v : V) : into G (unseen G v) v = 1 := by
  obtain ⟨a,ha⟩ := link_parity D.thin v
  obtain ⟨b,hb⟩ := D.even
  rw [D.reg] at ha
  have hsub : G.neighborFinset v ∩ unseen G v ⊆ (unseen G v).erase v := by
    intro y hy
    obtain ⟨hy,h⟩ := mem_inter.mp hy
    exact mem_erase.mpr ⟨((mem_neighborFinset _ _ _).mp hy).ne.symm,h⟩
  have he : into G (unseen G v) v < 3 := by
    by_contra! hn
    have ee := eq_of_subset_of_card_le hsub (by
      rw [card_erase_of_mem (self_unseen _),D.four]
      exact hn)
    exact D.unsaturated v fun y hy hne => (mem_neighborFinset _ _ _).mp
      (mem_inter.mp (show y ∈ G.neighborFinset v ∩ unseen G v by
        rw [ee];exact mem_erase.mpr ⟨hne,hy⟩)).1
  omega

end CubicLeave

namespace CubicLeave
open Matrix
variable {V : Type*} [Fintype V] [LinearOrder V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {m : ℕ}
variable (D : Data G m)
include D

/-- Count closed three-step walks from v in characteristic three. -/
theorem Data.cube (v : V) :
    (G.adjMatrix (ZMod 3) ^ 3) v v = (m : ZMod 3) := by
  let A := G.adjMatrix (ZMod 3)
  have hs (y : V) (hy : y ∈ G.neighborFinset v) :
      (A^2) y v = if y ∈ unseen G v then 0 else 1 := by
    have hvy := (mem_neighborFinset _ _ _).mp hy
    unfold A
    rw [sq,adjMatrix_mul_apply]
    by_cases hm : y ∈ unseen G v
    · rw [ite_eq_left hm]
      apply sum_eq_zero
      intro z hz
      rw [adjMatrix_apply,ite_eq_right]
      intro hzv
      exact (mem_unseen.mp hm).resolve_left hvy.ne z hzv.symm
        ((mem_neighborFinset _ _ _).mp hz)
    have h' : y ∈ reach G v (G.neighborFinset v) := by
      by_contra he
      exact hm (mem_compl.mpr he)
    obtain ⟨z,hz,_,hzy⟩ := mem_reach.mp h'
    rw [ite_eq_right hm,sum_eq_single_of_mem z ((mem_neighborFinset _ _ _).mpr hzy.symm),
      adjMatrix_apply,ite_eq_left ((mem_neighborFinset _ _ _).mp hz).symm]
    intro a ha hne
    rw [adjMatrix_apply,ite_eq_right]
    intro hav
    exact hne (D.thin hvy.ne hav.symm ((mem_neighborFinset _ _ _).mp ha)
      ((mem_neighborFinset _ _ _).mp hz) hzy.symm)
  have hu : (G.neighborFinset v ∩ unseen G v).card = 1 := D.single v
  have ht : ((G.neighborFinset v).filter (fun y => y ∉ unseen G v)).card = m := by
    have he : (G.neighborFinset v).filter (fun y => y ∉ unseen G v) =
        G.neighborFinset v \ (G.neighborFinset v ∩ unseen G v) := by
      ext y
      simp
    rw [he,card_sdiff_of_subset inter_subset_left,card_neighborFinset_eq_degree,D.reg,hu,
        Nat.add_sub_cancel]
  change (G.adjMatrix (ZMod 3) ^ (2+1)) v v = _
  rw [pow_succ',adjMatrix_mul_apply]
  change (∑ y ∈ G.neighborFinset v, (A^2) y v) = _
  have hs' (y : V) (hy : y ∈ G.neighborFinset v) :
      (A^2) y v = if y ∉ unseen G v then 1 else 0 := by
    rw [hs y hy]
    by_cases he : y ∈ unseen G v <;> simp [he]
  rw [sum_congr rfl hs',← sum_filter,sum_const,ht,nsmul_eq_mul,mul_one]

theorem Data.dvd : 3 ∣ Fintype.card V * m := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  have htr := ZMod.trace_pow_card (G.adjMatrix (ZMod 3))
  rw [trace_adjMatrix,zero_pow (by decide : 3 ≠ 0)] at htr
  have he : (G.adjMatrix (ZMod 3) ^ 3).trace = (↑(Fintype.card V * m) : ZMod 3) := by
    simp only [Matrix.trace,Matrix.diag_apply,D.cube,sum_const,card_univ,nsmul_eq_mul,
      Nat.cast_mul]
  exact (ZMod.natCast_eq_zero_iff _ _).mp (he.symm.trans htr)

end CubicLeave

/-- Boza, Theorem 4 (arXiv:2409.12770v2). -/
theorem boza_upper {m : ℕ} (hm : 8 ≤ m) (hmod : m%6=2) :
    R (m^2+3) ≤ m^2+m+4 := by
  classical
  by_contra! h
  obtain ⟨G,ht,hd⟩ := (ramsey_gt_iff _ _).mp h
  have hc : Fintype.card (Fin (m^2+m+4)) = (m+1)*m+4 := by rw [Fintype.card_fin];ring
  have hreg := forces_regular ht (d := m) (fun x => by have := hd x;omega)
    (by rw [hc];nlinarith)
  have D : CubicLeave.Data G m := ⟨ht,hc,hreg,Nat.even_iff.mpr (by omega),by omega⟩
  have he := Nat.dvd_iff_mod_eq_zero.mp D.dvd
  have hp : 3 ∣ (m+1)*m := dvd_mul_of_dvd_left (by omega : 3 ∣ m+1) m
  have hs : Fintype.card (Fin (m^2+m+4))%3=1 := by omega
  rw [Nat.mul_mod,hs,show m%3=2 by omega] at he
  omega

/-- Row `i` stores the neighbours of vertex `i` of a graph on 213 vertices as bits. It is the
polarity graph of `PG(2,16)` with two subplanes exchanged by the polarity and one affine
norm block deleted, but nothing about its origin is used below. -/
def rows : List ℕ := [
  0x1000200040008001000200040008008010010020040080000,
  0x2000400080010002000400080010010020020040080100000,
  0x4000800100020004000800100020020040040080100200000,
  0x8001000200040008001000200040040080080100200400000,
  0x80010002000400080008001000400000800200400401001000,
  0x100040008001000100020004001000400000800801004004000,
  0x400100010004000400080010002001000001002004010010000,
  0x800200020008000800100020004000001002004008020020000,
  0x1000200010002000100010001000200100100080080080080000,
  0x80008008000800400040040004000000008020020200200400,
  0x40010004001000200080020008000004000010040100400200,
  0x20002000200020002000200020002001001001001002001000,
  0x10004000100040001000400010004002000002000804000810,
  0x8000800800080000800080080009000004004000400804000,
  0x4001000400100000400100040010800002008000001002020,
  0x2000200020002020002000200020400000200210020010000,
  0x1000400010004010004000100040200000100408000008040,
  0x800080080008008000800800080000400800004008040080,
  0x400100040010004001000400100000800400802010020000,
  0x1000100008000400020001000080004801000100000100000101,
  0x800080004000200010000800040003002000200800200000002,
  0x80040010000000000800400200100200402001000040000204,
  0x40020000008000000400200100080400804002000080000408,
  0x8004000020010400200001001000080040010008008002000,
  0x4002000010008200100000000800100080020010010004010,
  0x20001000080005000080004000400020100000022020000800,
  0x10000800040002800040002000200040200000044000001020,
  0x800400200100080020010008000008008000080800820000,
  0x400200100080040010008004000010000000101001040040,
  0x2000100800040100008040002000004010040000002008080,
  0x400400400040200200002000400400401004000000200001,
  0x800200800020400100004000200200800008000000400102,
  0x10001000010010000008008008001001000800200000080404,
  0x20000800020008100000010004000802000400400000100208,
  0x100008010008000020000800020008004020000102000002010,
  0x40040020004000004004000040004010008080010008001000,
  0x80020040002000008002000080002008000040008010000820,
  0x800100001001000001000100100100040100020000402040000,
  0x1000080002000800002000080200080020200010000004020040,
  0x200000004000400000400400400040100040000021000810080,
  0x400200008000200000800200800020080080000040801008000,
  0x100000000080100040040000010021000800080008002000201,
  0x200000040080080080000020040800400040010004000402,
  0x400010000200004800010000400008402000020000008000104,
  0x200008000100003000020000800010201000010000410000008,
  0x801002004000001002002004000100024000800100008000,
  0x400801002000002004004008000080012000000200010010,
  0x1002004008000000801001002000020008000200000140020,
  0x8000110000400010000220000800010200808000000200800,
  0x4000080000200020000440001000008100404000000401040,
  0x20000440001000004000088000200000080202000040002080,
  0x10000220000800008000110000400004040101000080004000,
  0x4000120001000002002001000000202000000104000800401,
  0x80000c0000800001004000002000401000000082001000202,
  0x10040010040000080000c0000800800800000041020000004,
  0x2002002002000004000120001001000400000020800000108,
  0x800040000100004080040000080080004080408000000090000,
  0x1000020000200002040080000040100000040804000000108010,
  0x200010000400010100100000020020008200102000200040000,
  0x400008000800008000200000010040010100201000100020020,
  0x10020000002002020000800040001004000c000000040000840,
  0x40100000040101000010000200002080020000400000204080,
  0x80080000080080800020000100004100011000200000402000,
  0x4000201008001000008000080040000201000800808000200,
  0x10000084002000400020000020100010084000400020000001,
  0x20000108004000200010000010080008042000200400000002,
  0x402000000800100080000800004040020208008000800004,
  0x804010001000000040000400002020010104010001000008,
  0x1000820000200080200000200010100000802002002000100,
  0x2001040000400040100000100008080008401004004000000,
  0x200020000010080020000104002000002000080040040220000,
  0x400040000020100010000082000000001000040020080440010,
  0x80000400002000804010001000000800020100100080880,
  0x100100000800004000402008000800000400010080200101000,
  0x100080000200008004000402002000080000108000420000400,
  0x80200000800002010000100008000020020402001008000001,
  0x40000000400004020000081004000040010801000810000002,
  0x1000008000020080000404020000400008080000804002000004,
  0x800010000010100000802040000200010041000002004000008,
  0x400020000080020001001008001000004202000410000800000,
  0x200040000040040002000810000800000104000208001000100,
  0x802040000200800008000010100800000010100080210000,
  0x404020000401000000000020081000000020080040408020,
  0x20000082008000040200000400004200000040040200084000,
  0x10000101000000080100000800002400000080020100102040,
  0x2000810000040800020200000100001000082000001000100800,
  0x2000408000081000010100000202000800044000000800081000,
  0x2002040000010200008080000404000000200000080400002001,
  0x2001020000020400004040000808000000101000100000004002,
  0x2008100000408000002020000010200000000400030000008004,
  0x2004080000800000001010000020400000008800048000010008,
  0x2020000000102000000808000040800400020100004000420000,
  0x2010200000204000000400000081000200010200002000240000,
  0x2080000104000009000004008000020040000004000084000100,
  0x2040000088000010800002010000040020000008000042000010,
  0x2100000401000002400001020000080102000041000001000000,
  0x2000000202000004200000840000100081000082000000800020,
  0x2200000840000100000000201000004004400020800020000040,
  0x3000004000000020080000102000008010000000200210000280,
  0x2800002010000040040000084000010008000000400108000400,
  0x4800004040000080200001010000020200020800020000001000,
  0x5000002020000100400000808000040400010400040400000800,
  0x4200001010000020800004040000080000000200000800104001,
  0x4400000800000041000002020000100000008100001000082002,
  0x4000000408000008040000101000002000204000002000410004,
  0x4100000204000010080000080000004000102000004000208008,
  0x4040000102000002000000404000008800081000088000040000,
  0x4080000081000004100000202000011000040000110000020000,
  0x4020200000400000008040000102000010000010800000800110,
  0x4004100000202000010200000804000004800000200044000000,
  0x4008080000104000020100000408000000400000400082000020,
  0x4001040000080800000408000020200082000004000110000000,
  0x4002020000041000000800000010400101000008000208000040,
  0x4000410000020200001020000080800020000081000000000480,
  0x4000808000010400002010000041000040000042000020000200,
  0x8200002008000004001000000208000010800044004000002000,
  0x8400004004000002002008000104000008400088002000004000,
  0x8800000802000010000410000802000000000001010000400801,
  0x9000001001000008000820000400000004000002008000201002,
  0x8040000240000040010040000021000100000000000400120004,
  0x80800004200000200200800000108000800000008000000c0008,
  0x8000000090000100004100000080400042000010201000008000,
  0x8100000100000080008200000040200021000020400800010000,
  0x8008000000040200100000108000080200009000000120000010,
  0x8010080000021000040000240000040000022000080010000100,
  0x8020100000010800080000420000020000014000100008000020,
  0x8000420000804000800000801000010000080100020004000200,
  0x8000840000402001000001000000008000040200040002000440,
  0x8001008000200000200002004000005000200400000081000080,
  0x8002010000108000400004002000002800100800000040800000,
  0x10002008000404000080000208000100022000000008000404000,
  0x10001010000802000040000410000080041000000810000202000,
  0x100008200001000001000000a0000040080000020202000001001,
  0x10000440000208000000000140000020100000010404000000802,
  0x10020080000040400400002000000010004000084000800040004,
  0x10010100000080200200004001000008000000048001000020008,
  0x10008200000011001000000802000004008800001000000110000,
  0x10004000000020800800001004000002010400002000400088000,
  0x101000000a0000040000810000108000800200200020010000000,
  0x10000000140000020000420000204001000100100040008000010,
  0x10040000410000080001008000800000000040400000220000120,
  0x11000000804000004008100000011000000021000000041000400,
  0x10800001008000002004200000020800000010000000080800240,
  0x10400002001000010020040000040400200004000080004000080,
  0x1020000400200000801008000008020040000a000100002000000,
  0x20040000800080000400000100400800009000200100004008000,
  0x20080001000048000200000080801000012000100080002010000,
  0x20000002000024001000000400100200004000800000201020001,
  0x20100004000012000800000200200400000000400000100840002,
  0x20200000080801000080001000044000080001000000080000804,
  0x20400000100400800040000800088000100000000000060001008,
  0x20800000200200400100004000010000020404000040010002000,
  0x21000000400100200000002000022000040802000020008004000,
  0x20000480008000100008008020000008200100002010000100000,
  0x20000900004000080004000040000010400200001008000080010,
  0x20001200002000040020020008000002000040028004000000200,
  0x20002000001000020010010010000004000080014002000000420,
  0x20004008040000010000880002000080000010080401000000100,
  0x20008010020000008000440004000100000020040200800000040,
  0x20010020010000004002200000000020800008000800400400080,
  0x40020020020000010010020040000008040400000000101010000,
  0x40010040040000008020010020000010020801000000200808000,
  0x40008008000000004004008010000002100002000040004040001,
  0x40004010010000002008000008000004080004000020002020002,
  0x40002200004000100001200004000080000000100100010001004,
  0x40001000008000080002100002000100004000200080008000808,
  0x40000880001000040000480001000020011000400000040004000,
  0x4000050000200002000084000000004000a0008000000a0002000,
  0x41000000200401000800000400800801000008040402000000000,
  0x40800000400800801000000200401000800000080204000000010,
  0x40400000080100400200000100200200000010000808000100400,
  0x40200000100200200400000080100400000020000010000080220,
  0x40000004000088000100002000048000000080001000400200140,
  0x40080000800014000040001000020000400100018000800000080,
  0x40040001000022000080000800012000200200024001000000000,
  0x80008040004000020040002000800400800010022000000020000,
  0x80004020008000040080004000400201000020011000020040000,
  0x80020010001000080000000800201000000008008000090008001,
  0x80010008002000100100001000100800000000004000048010002,
  0x80000800020000002200000200082000000100000400204002004,
  0x80000600040000004400000400040000000200000200102004008,
  0x80002100000000008800000080028000200040080800001000800,
  0x80001080010000011000000100014000400080040000000801000,
  0x80400000400042000000500040000004020000800100400000200,
  0x80200000200084000000a00020000002040000400080000000410,
  0x81000000100018000001040010000010080400200001000400000,
  0x80800000080020000002080008000008100800100000800200020,
  0x80080004000400200004010004000040005004000004000100000,
  0x80040002000800400008020002000020002002000002000080040,
  0x80100001000100800010000001000100008001000050000000180,
  0x100000001000800200002040020000004400040000400050040000,
  0x100100000800400400001080040000002200080000200088020000,
  0x100040004000200800000900008000010000100040800000010001,
  0x100080002000101000000600010000008000200080000020008002,
  0x100800000100082000020000002000040000008012000001004004,
  0x101000000080044000010008004000020000000021000000802008,
  0x100200000400028000008010000000101000010008000104001000,
  0x100400000200010000004020001000080800020004000202000800,
  0x100001100040000002100000800400400010002000000800400400,
  0x100002080020000004000001000800200008004000001000200210,
  0x100000a00000000010040004000200800006001000020400000020,
  0x100010010008000021000000080042000100400400108000000000,
  0x100020008004000040800000100080000080800800090000000040,
  0x100004040002000080400000200018000040000100002000100080,
  0x100008020001000100200000400024000020000200004000080100,
  0xfffe000000000000000000000,
  0x7fff0000000000000000000000000,
  0x3fff80000000000000000000000000000,
  0x1fffc00000000000000000000000000000000,
  0xfffe000000000000000000000000000000000000,
  0x7fff0000000000000000000000000000000000000000,
  0x3fff80000000000000000000000000000000000000000000,
  0x1fffc00000000000000000000000000000000000000000000000]

/-- The bit of `r` at position `j`, as a number. -/
def bit (r j : ℕ) : ℕ := Nat.land (Nat.shiftRight r j) 1

/-- `z` is zero or a power of two. -/
def single (z : ℕ) : Bool := Nat.beq (Nat.land z (Nat.pred z)) 0

/-- Compare row `i`, stored in `r`, with the rows `j, j+1, ...` listed in `l`: the two
adjacency bits agree and the rows share at most one neighbour. -/
def pairOk (r i : ℕ) (l : List ℕ) : ℕ → Bool :=
  List.rec (fun _ => true) (fun b _ ih j =>
    Bool.rec false (Bool.rec false (ih (Nat.succ j)) (single (Nat.land r b)))
      (Nat.beq (bit r j) (bit b i))) l

/-- All unordered pairs of rows pass `pairOk`. -/
def rowsOk : List ℕ → ℕ → Bool
  | [], _ => true
  | r :: l, i => pairOk r i l (Nat.succ i) && rowsOk l (Nat.succ i)

/-- The number of ones among the lowest `k` bits. -/
def ones (r k : ℕ) : ℕ := Nat.rec 0 (fun j ih => Nat.add (bit r j) ih) k

/-- No loop and at least fourteen neighbours, for each listed row. -/
def degsOk : List ℕ → ℕ → Bool
  | [], _ => true
  | r :: l, i => (Nat.beq (bit r i) 0 && Nat.ble 14 (ones r 213)) && degsOk l (Nat.succ i)

theorem pairs_checked : rowsOk rows 0 = true := by decide +kernel
theorem degrees_checked : degsOk rows 0 = true := by decide +kernel
theorem rows_length : rows.length = 213 := by decide +kernel

theorem bit_eq (r j : ℕ) : bit r j = (r.testBit j).toNat := by
  rw [Nat.toNat_testBit]
  change (r >>> j) &&& 1 = _
  rw [Nat.and_one_is_mod, Nat.shiftRight_eq_div_pow]

theorem bit_inj {r j r' j' : ℕ} (h : bit r j = bit r' j') : r.testBit j = r'.testBit j' := by
  rw [bit_eq, bit_eq] at h
  revert h
  cases r.testBit j <;> cases r'.testBit j' <;> decide

theorem single_unique {z x y : ℕ} (h : single z = true) (hx : z.testBit x = true)
    (hy : z.testBit y = true) : x = y := by
  have h : z &&& (z - 1) = 0 := Nat.eq_of_beq_eq_true h
  have h0 : z ≠ 0 := by
    rintro rfl
    rw [Nat.zero_testBit] at hx
    exact absurd hx Bool.false_ne_true
  obtain ⟨k, rfl⟩ := (Nat.and_sub_one_eq_zero_iff_isPowerOfTwo h0).mp h
  rw [Nat.testBit_two_pow] at hx hy
  exact (of_decide_eq_true hx).symm.trans (of_decide_eq_true hy)

theorem pairOk_spec {r i : ℕ} : ∀ {l : List ℕ} {j : ℕ}, pairOk r i l j = true →
    ∀ k (hk : k < l.length), r.testBit (j+k) = (l[k]).testBit i ∧
      single (r &&& l[k]) = true := by
  intro l
  induction l with
  | nil => intro j _ k hk; exact absurd hk (Nat.not_lt_zero k)
  | cons b l ih =>
    intro j h k hk
    have h' : Nat.beq (bit r j) (bit b i) = true ∧ single (r &&& b) = true ∧
        pairOk r i l (j+1) = true := by
      change (Bool.rec false (Bool.rec false (pairOk r i l (j+1)) (single (r &&& b)))
        (Nat.beq (bit r j) (bit b i)) : Bool) = true at h
      revert h
      cases Nat.beq (bit r j) (bit b i) <;> cases single (r &&& b) <;> simp
    cases k with
    | zero => exact ⟨bit_inj (Nat.eq_of_beq_eq_true h'.1), h'.2.1⟩
    | succ k =>
      have := ih h'.2.2 k (Nat.lt_of_succ_lt_succ hk)
      rwa [show j+1+k = j+(k+1) by omega] at this

theorem rowsOk_spec : ∀ {l : List ℕ} {i : ℕ}, rowsOk l i = true →
    ∀ a b (hab : a < b) (hb : b < l.length),
      (l[a]).testBit (i+b) = (l[b]).testBit (i+a) ∧ single (l[a] &&& l[b]) = true := by
  intro l
  induction l with
  | nil => intro i _ a b _ hb; exact absurd hb (Nat.not_lt_zero b)
  | cons r l ih =>
    intro i h a b hab hb
    obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨b, rfl⟩ : ∃ c, b = c+1 := ⟨b-1, by omega⟩
    cases a with
    | zero =>
      have := pairOk_spec h1 b (Nat.lt_of_succ_lt_succ hb)
      rwa [show i.succ+b = i+(b+1) by omega] at this
    | succ a =>
      have := ih h2 a b (Nat.lt_of_succ_lt_succ hab) (Nat.lt_of_succ_lt_succ hb)
      rwa [show i.succ+b = i+(b+1) by omega, show i.succ+a = i+(a+1) by omega] at this

theorem degsOk_spec : ∀ {l : List ℕ} {i : ℕ}, degsOk l i = true →
    ∀ a (ha : a < l.length), (l[a]).testBit (i+a) = false ∧ 14 ≤ ones l[a] 213 := by
  intro l
  induction l with
  | nil => intro i _ a ha; exact absurd ha (Nat.not_lt_zero a)
  | cons r l ih =>
    intro i h a ha
    obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨h1, h3⟩ := Bool.and_eq_true_iff.mp h1
    cases a with
    | zero =>
      refine ⟨?_, Nat.le_of_ble_eq_true h3⟩
      have := Nat.eq_of_beq_eq_true h1
      rw [bit_eq] at this
      change r.testBit i = false
      revert this
      cases r.testBit i <;> decide
    | succ a =>
      have := ih h2 a (Nat.lt_of_succ_lt_succ ha)
      rwa [show i.succ+a = i+(a+1) by omega] at this

theorem ones_eq (r k : ℕ) : ones r k = ((range k).filter (fun j => r.testBit j)).card := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change bit r k + ones r k = _
    rw [ih, range_add_one, filter_insert, bit_eq]
    by_cases h : r.testBit k = true
    · rw [ite_eq_left h, card_insert_of_notMem (by simp), h, Bool.toNat_true, add_comm]
    · rw [ite_eq_right h, Bool.not_eq_true _ |>.mp h, Bool.toNat_false, zero_add]

def row (i : Fin 213) : ℕ := rows[i.val]'(by rw [rows_length]; exact i.2)

theorem row_pair (i j : Fin 213) (h : i ≠ j) :
    (row i).testBit j = (row j).testBit i ∧ single (row i &&& row j) = true := by
  have key : ∀ i j : Fin 213, i.val < j.val →
      (row i).testBit j = (row j).testBit i ∧ single (row i &&& row j) = true := by
    intro i j h
    have := rowsOk_spec pairs_checked i j h (by rw [rows_length]; exact j.2)
    rwa [zero_add, zero_add] at this
  rcases lt_or_gt_of_ne (fun e => h (Fin.ext e)) with h | h
  · exact key i j h
  · have := key j i h
    exact ⟨this.1.symm, by rw [Nat.and_comm]; exact this.2⟩

theorem row_loop (i : Fin 213) : (row i).testBit i = false := by
  have := (degsOk_spec degrees_checked i (by rw [rows_length]; exact i.2)).1
  rwa [zero_add] at this

theorem row_degree (i : Fin 213) :
    14 ≤ ((univ : Finset (Fin 213)).filter (fun j : Fin 213 => (row i).testBit j)).card := by
  have h := (degsOk_spec degrees_checked i (by rw [rows_length]; exact i.2)).2
  rw [ones_eq] at h
  change 14 ≤ ((range 213).filter (fun j => (row i).testBit j)).card at h
  have e : (range 213).filter (fun j => (row i).testBit j) =
      ((univ : Finset (Fin 213)).filter (fun j : Fin 213 => (row i).testBit j)).map Fin.valEmbedding := by
    ext j
    simp only [mem_filter, Finset.mem_range, mem_map, mem_univ, true_and]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨⟨j, h1⟩, h2, rfl⟩
    · rintro ⟨k, h2, rfl⟩
      exact ⟨k.2, h2⟩
  rw [← card_map Fin.valEmbedding, ← e]
  exact h

/-- The graph on 213 vertices described by `rows`. -/
def witness : SimpleGraph (Fin 213) where
  Adj i j := (row i).testBit j = true
  symm := ⟨fun i j h => by
    by_cases e : i = j
    · exact e ▸ h
    · exact (row_pair i j e).1.symm.trans h⟩
  loopless := ⟨fun i h => Bool.false_ne_true ((row_loop i).symm.trans h)⟩

theorem witness_thin : Thin witness := by
  intro a b x y hab h1 h2 h3 h4
  have hb : ∀ z : Fin 213, (row a).testBit z = true → (row b).testBit z = true →
      (row a &&& row b).testBit z = true := fun z h h' => by
    rw [Nat.testBit_and, h, h']; rfl
  exact Fin.ext (single_unique (row_pair a b hab).2 (hb x h1 h2) (hb y h3 h4))

open scoped Classical in
theorem witness_degree (i : Fin 213) : 14 ≤ witness.degree i := by
  rw [← card_neighborFinset_eq_degree]
  refine (row_degree i).trans (card_le_card ?_)
  intro j hj
  rw [mem_neighborFinset]
  exact (mem_filter.mp hj).2

theorem ramsey_199_lower : 214 ≤ R 199 :=
  (ramsey_gt_iff 199 213).mpr ⟨witness, witness_thin, witness_degree⟩

/-- `R(C₄, K_{1,199}) = 214`. -/
theorem ramsey_199 : R 199 = 214 :=
  le_antisymm (boza_upper (m := 14) (by decide) (by decide)) ramsey_199_lower

#print axioms boza_upper
#print axioms ramsey_199

end
end PmE2Fix
