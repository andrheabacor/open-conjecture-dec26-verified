/-
The graphRamsey definition is from FormalConjecturesForMathlib/Combinatorics/SimpleGraph/Ramsey.lean,
Copyright 2026 The Formal Conjectures Authors, Apache License 2.0.
https://www.apache.org/licenses/LICENSE-2.0
-/
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Combinatorics.SimpleGraph.Copy
import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import Mathlib.Order.Lattice.Nat
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Erdős 552. Two secants for the four-cycle versus star Ramsey problem.

The standard graph theory, polarity, parity argument and field existence below
are adapted from the local PmE2Fix2. The new configuration is inspired by
J. Beltran's two-line construction in Mandrilsquad1441/erdos-resultados.
https://github.com/Mandrilsquad1441/erdos-resultados/blob/main/erdos552/cuerpo_envio.md

For t = (q+7)/2, R(q²-q-t) = q²-t whenever q is a positive power of
a prime p with p ≡ 1 mod 4 and 2a⁴+1 ≡ 0 mod p for some a. This holds
for arbitrarily large primes p. See prime_powers and unbounded_prime_families.
The case p = 233 uses a = 67. The formula has previously been given for
several specific prime bases and all odd prime-power squares q. The new
part proposed here is the uniform construction including infinitely many
nonsquare orders in additional characteristics.

Source: google-deepmind/formal-conjectures, FormalConjectures/ErdosProblems/552.lean.
This is a partial answer to part (i). It gives no deficit in part (ii).
-/
namespace D30E5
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

namespace Polarity

/-- Affine points (x,y), one direction point D_x for each x, and the last point O.
The notation below uses the inner option for D_x and the outer one for O. -/
abbrev Pt (K : Type*) := Option (K × Option K)

variable {K : Type*} [Field K]

/-- The affine point [x:y:1]. -/
abbrev affine (x y : K) : Pt K := some (x, some y)
/-- The point [1:x:0] at infinity. -/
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

end Polarity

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

open Polarity
variable {K : Type} [Field K] [DecidableEq K]

/-- The external coordinates on the second line, in the scaled variable z. -/
def Ext (z : K) : Prop := z^2 ≠ 2 ∧ IsSquare (z^2-2)

open scoped Classical in
omit [DecidableEq K] in
theorem ext_card [Fintype K] (h2 : (2:K) ≠ 0) {d : K} (hd : d^2 = 2) :
    2 * (univ.filter (fun z : K => Ext z)).card + 3 = Fintype.card K := by
  classical
  let S := univ.filter (fun z : K => Ext z)
  let A := (univ : Finset K) \ {0,d,-d}
  let f (a : K) := (a + 2/a)/2
  have hd0 : d ≠ 0 := fun h => h2 (by rw [← hd,h]; ring)
  have hdn : d ≠ -d := fun h => mul_ne_zero h2 hd0 (by linear_combination h)
  have mem (a : K) : a ∈ A ↔ a ≠ 0 ∧ a^2 ≠ 2 := by
    simp [A, ← hd, sq_eq_sq_iff_eq_or_eq_neg, not_or]
  have prop (a z : K) (ha : a ≠ 0) : f a = z ↔ a^2 + 2 = 2*a*z := by
    unfold f
    field_simp
  have hm : ∀ a ∈ A, f a ∈ S := by
    intro a ha
    obtain ⟨ha,hn⟩ := (mem a).mp ha
    have he := (prop a (f a) ha).mp rfl
    have h : (f a)^2-2 = (a-f a)*(a-f a) := by linear_combination -he
    refine mem_filter.mpr ⟨mem_univ _, fun e => ?_, _, h⟩
    have h0 : a - f a = 0 := by simpa [e] using h.symm
    exact hn (by rw [sub_eq_zero.mp h0,e])
  have hf (z : K) (hz : z ∈ S) : (A.filter (fun a => f a = z)).card = 2 := by
    obtain ⟨hn,v,hv⟩ := (mem_filter.mp hz).2
    have hv0 : v ≠ 0 := fun h => hn (by rw [h] at hv; linear_combination hv)
    have hne : z+v ≠ z-v := fun h => mul_ne_zero h2 hv0 (by linear_combination h)
    have hp : (z+v)*(z-v) = 2 := by linear_combination hv
    have hu (a b : K) (h : a*b = 2) (hs : a+b = 2*z) (hab : a ≠ b) :
        a ∈ A.filter (fun a => f a = z) := by
      have ha : a ≠ 0 := fun e => h2 (by rw [← h,e,zero_mul])
      exact mem_filter.mpr ⟨(mem a).mpr ⟨ha, fun e => hab (mul_left_cancel₀ ha
        (by linear_combination e-h))⟩, (prop _ _ ha).mpr (by linear_combination a*hs-h)⟩
    rw [card_eq_two]
    refine ⟨z+v,z-v,hne,?_⟩
    ext a
    rw [mem_insert,mem_singleton]
    constructor
    · intro ha
      have h := (prop a z ((mem a).mp (mem_filter.mp ha).1).1).mp (mem_filter.mp ha).2
      have e : (a-(z+v))*(a-(z-v)) = 0 := by linear_combination h+hv
      simpa [sub_eq_zero] using e
    · rintro (rfl | rfl)
      · exact hu _ _ hp (by ring) hne
      · exact hu _ _ (by rw [mul_comm]; exact hp) (by ring) hne.symm
  have he := card_eq_sum_card_fiberwise hm
  rw [sum_congr rfl hf, sum_const, smul_eq_mul, mul_comm] at he
  have h3 : ({0,d,-d} : Finset K).card = 3 := card_eq_three.mpr
    ⟨0,d,-d,hd0.symm,(neg_ne_zero.mpr hd0).symm,hdn,rfl⟩
  change 2 * S.card + 3 = _
  rw [← he, ← h3, card_sdiff_add_card_eq_card (subset_univ _), card_univ]

/-- Parameters of the two parallel secants. X is kept on the first,
Y is the additional set removed among external coordinates on the second. -/
structure Config (K : Type) [Field K] where
  h : K
  j : K
  u : K
  d : K
  X : Finset K
  Y : Finset K
  h2 : (2:K) ≠ 0
  hh : h+h=1
  hu : h+j=u
  usq : u^2=j
  dsq : d^2=2
  uj : u ≠ 0
  hj : h ≠ j
  nx : X.card=5
  ny : Y.card=6
  ye : ∀ z ∈ Y, Ext z
  xabs : ∀ x ∈ X, x^2 ≠ 1
  cross : ∀ x ∈ X, ∀ z, x*z=1 → Ext z ∧ z ∉ Y
  inv : ∀ z ∈ Y, ∀ w, z*w=2 → w ∈ Y
  tangent : ∀ z ∈ Y, ∀ x, (2*x-z)^2=2-z^2 → x ∈ X ∨ x^2=1

namespace Config

variable (c : Config K) [Fintype K]
open scoped Classical in
/-- All coordinates removed from the second line. -/
def cut : Finset K := (univ.filter (fun z : K => ¬ Ext z)) ∪ c.Y

theorem mem_cut (z : K) : z ∈ c.cut ↔ ¬ Ext z ∨ z ∈ c.Y := by
  classical
  simp [cut]

theorem cut_card : 2*c.cut.card = Fintype.card K + 15 := by
  classical
  have hd : Disjoint (univ.filter (fun z : K => ¬ Ext z)) c.Y :=
    disjoint_left.mpr fun z hz hy => (mem_filter.mp hz).2 (c.ye z hy)
  have h := ext_card c.h2 c.dsq
  have ha := card_filter_add_card_filter_not (s := (univ : Finset K)) Ext
  rw [card_univ] at ha
  rw [cut,card_union_of_disjoint hd,c.ny]
  have ht : (univ.filter (fun z : K => Ext z)).card +
      (univ.filter (fun z : K => ¬ Ext z)).card = Fintype.card K := ha
  linarith only [h,ht]

omit [Fintype K] [DecidableEq K] in
theorem closed {z w : K} (hz : Ext z) (hy : z ∉ c.Y) (e : z*w=2) :
    Ext w ∧ w ∉ c.Y := by
  have hw : w ≠ 0 := fun h => c.h2 (by rw [← e,h,mul_zero])
  have hz0 : z ≠ 0 := fun h => c.h2 (by rw [← e,h,zero_mul])
  have hi : (2*c.j)^2 = -1 := by
    have H := c.hh
    have J := c.hu
    have U := c.usq
    linear_combination 4*U + 4*(c.h+c.j+c.u)*J - (2*c.h+4*c.j+1)*H
  have hn : w^2 ≠ 2 := by
    intro h
    have hzw : z = w := mul_right_cancel₀ hw (by linear_combination e-h)
    exact hz.1 (by rw [hzw,h])
  obtain ⟨v,hv⟩ := hz.2
  have hd := c.dsq
  refine ⟨⟨hn, (2*c.j)*c.d*v/z, ?_⟩, fun h => hy (c.inv w h z (by rw [mul_comm,e]))⟩
  rw [← sq, div_pow, mul_pow, mul_pow, hi, hd, sq v, ← hv, eq_div_iff (pow_ne_zero 2 hz0)]
  linear_combination (z*w+2)*e

/-- The common point at infinity and the two poles. -/
def poles : Finset (Pt K) := {dirPt 0,affine 0 (-c.h),affine 0 (-c.j)}

/-- Points deleted from the first secant. -/
def first : Finset (Pt K) := c.Xᶜ.image (fun x => affine x c.h)

/-- Points deleted from the second secant. -/
def second : Finset (Pt K) := c.cut.image (fun z => affine (c.u*z) c.j)

/-- The full deletion. -/
def deleted : Finset (Pt K) := c.poles ∪ (c.first ∪ c.second)

theorem deleted_card : 2*c.deleted.card = 3*Fintype.card K + 11 := by
  have hh := c.hh
  have hj := c.hj
  have hu := c.uj
  have hu2 := c.usq
  have huu := c.hu
  have hn : -c.h ≠ c.h := by intro e; apply one_ne_zero (α := K); linear_combination -hh-e
  have hnj : -c.j ≠ c.j := by
    intro e
    apply mul_ne_zero c.h2 (pow_ne_zero 2 hu)
    linear_combination 2*hu2-e
  have hhj : -c.h ≠ c.j := fun e => hu (by linear_combination -huu-e)
  have hjh : -c.j ≠ c.h := fun e => hu (by linear_combination -huu-e)
  have hp : c.poles.card = 3 := by
    simp [poles,affine,dirPt,hj]
  have hf : c.first.card + 5 = Fintype.card K := by
    rw [first,card_image_of_injective _ (by intro a b h; simpa [affine] using h),
      ← c.nx,card_compl_add_card]
  have hs : c.second.card = c.cut.card := by
    rw [second,card_image_of_injective _ (by
      intro a b h; apply mul_left_cancel₀ hu; simpa [affine] using h)]
  have h1 : Disjoint c.first c.second := by
    rw [Finset.disjoint_left]
    rintro a ha hb
    obtain ⟨x,_,rfl⟩ := mem_image.mp ha
    obtain ⟨y,_,h⟩ := mem_image.mp hb
    exact hj (by simpa [affine] using (congrArg (fun p : Pt K => p.map Prod.snd) h.symm))
  have h2 : Disjoint c.poles (c.first ∪ c.second) := by
    rw [Finset.disjoint_left]
    intro a ha hb
    simp only [poles,mem_insert,mem_singleton] at ha
    rcases ha with rfl|rfl|rfl <;>
      simp [first,second,dirPt,affine, Ne.symm hn, Ne.symm hnj, Ne.symm hhj, Ne.symm hjh] at hb
  rw [deleted,card_union_of_disjoint h2,card_union_of_disjoint h1,hp,hs]
  have := c.cut_card
  omega

omit [Fintype K] [DecidableEq K] in
theorem tangent_eq {a b x z : K} (ha : a ≠ 0) (hab : a*a=b+b)
    (hx : a*x=b+c.h) (hz : a*(c.u*z)=b+c.j) :
    (2*x-z)^2=2-z^2 := by
  apply mul_left_cancel₀ (mul_ne_zero ha ha)
  have hh := c.hh
  have hu := c.hu
  have hs := c.usq
  have e : a*z*(2*c.u)=a^2+2*c.j := by linear_combination 2*hz-hab
  have hj : 2*c.u^2-2*c.u+1=0 := by linear_combination 2*hs+2*hu-hh
  have ez : a*z = (1-c.u)*a^2+c.u := by
    apply mul_left_cancel₀ (mul_ne_zero c.h2 c.uj)
    linear_combination e - 2*hs + a^2*hj
  have ex : 2*(a*x) = a^2+1 := by linear_combination 2*hx-hab+hh
  linear_combination (2*a*x+a^2+1-2*a*z)*ex +
    (2*a*z+2*((1-c.u)*a^2+c.u)-2*(a^2+1))*ez + (a^2-1)^2*hj

omit [Fintype K] [DecidableEq K] in
theorem tangent_ext {a b z : K} (ha : a ≠ 0) (hab : a*a=b+b)
    (hb : b ≠ c.j) (hz : a*(c.u*z)=b+c.j) : Ext z := by
  have he : z^2-2 = ((b-c.j)/(a*c.u))^2 := by
    field_simp [c.uj]
    linear_combination (a*c.u*z+b+c.j)*hz - 2*a^2*c.usq - 2*c.j*hab
  have hn := div_ne_zero (sub_ne_zero.mpr hb) (mul_ne_zero ha c.uj)
  exact ⟨fun h => pow_ne_zero 2 hn (by rw [← he,h,sub_self]), _, by rw [he,sq]⟩

theorem safe {a b : K} (hp : affine a b ∉ c.deleted) (ha : a ≠ 0)
    (hcase : b = c.h ∨ b = c.j ∨ (a*a = b+b ∧ ∃ x ∉ c.X, a*x=b+c.h)) :
    ∀ z ∈ c.cut, a*(c.u*z) ≠ b+c.j := by
  intro z hz he
  have h1 (e : b = c.h) : a ∈ c.X := by
    by_contra hn
    apply hp
    rw [e]
    exact mem_union_right _ (mem_union_left _ (mem_image_of_mem _ (mem_compl.mpr hn)))
  have h2 (e : b = c.h) : False := by
    have hx := c.cross a (h1 e) z (mul_left_cancel₀ c.uj
      (by rw [e,c.hu] at he; linear_combination he))
    exact ((c.mem_cut z).mp hz).elim (fun h => h hx.1) hx.2
  have h3 (e : b = c.j) : False := by
    obtain ⟨w, hw⟩ : ∃ w, c.u*w = a := ⟨a/c.u, mul_div_cancel₀ _ c.uj⟩
    have hn : w ∉ c.cut := by
      intro h
      apply hp
      rw [e,← hw]
      exact mem_union_right _ (mem_union_right _ (mem_image_of_mem _ h))
    rw [c.mem_cut, not_or, not_not] at hn
    have ew : w*z=2 := by
      apply mul_left_cancel₀ (pow_ne_zero 2 c.uj)
      rw [e,← hw] at he
      linear_combination he-2*c.usq
    have hx := c.closed hn.1 hn.2 ew
    exact ((c.mem_cut z).mp hz).elim (fun h => h hx.1) hx.2
  obtain ⟨hab,x,hnx,hx⟩ := (hcase.resolve_left h2).resolve_left h3
  have ht := c.tangent_ext ha hab h3 he
  have hy := ((c.mem_cut z).mp hz).resolve_left (not_not.mpr ht)
  rcases c.tangent z hy x (c.tangent_eq ha hab hx he) with h|h
  · exact hnx h
  · have e : (a-x)^2=0 := by linear_combination hab-2*hx+h-c.hh
    have e' := sub_eq_zero.mp (sq_eq_zero_iff.mp e)
    apply h2
    rw [e'] at hx
    linear_combination hx.symm + h - c.hh

open scoped Classical in
/-- Every survivor loses at most two incidences, including its loop, if any. -/
theorem losses (p : Pt K) (hp : p ∉ c.deleted) :
    (c.deleted.filter (Inc p)).card + (if Inc p p then 1 else 0) ≤ 2 := by
  classical
  let P := c.poles.filter (Inc p)
  let A := c.first.filter (Inc p)
  let B := c.second.filter (Inc p)
  have bound : (c.deleted.filter (Inc p)).card ≤ P.card + (A.card+B.card) := by
    rw [deleted,filter_union,filter_union]
    exact (card_union_le _ _).trans (Nat.add_le_add_left (card_union_le _ _) _)
  have hA (h : p ≠ affine 0 (-c.h)) : A.card ≤ 1 := by
    rw [card_le_one]
    intro a ha b hb
    obtain ⟨ha,hpa⟩ := mem_filter.mp ha
    obtain ⟨hb,hpb⟩ := mem_filter.mp hb
    obtain ⟨x,_,rfl⟩ := mem_image.mp ha
    obtain ⟨y,_,rfl⟩ := mem_image.mp hb
    by_contra hn
    exact h (inc_unique hn hpa hpb (by simp [Inc]) (by simp [Inc]))
  have hB (h : p ≠ affine 0 (-c.j)) : B.card ≤ 1 := by
    rw [card_le_one]
    intro a ha b hb
    obtain ⟨ha,hpa⟩ := mem_filter.mp ha
    obtain ⟨hb,hpb⟩ := mem_filter.mp hb
    obtain ⟨x,_,rfl⟩ := mem_image.mp ha
    obtain ⟨y,_,rfl⟩ := mem_image.mp hb
    by_contra hn
    exact h (inc_unique hn hpa hpb (by simp [Inc]) (by simp [Inc]))
  have h' : p ∉ c.poles := fun h => hp (mem_union_left _ h)
  simp only [poles,mem_insert,mem_singleton,not_or] at h'
  specialize hA h'.2.1
  specialize hB h'.2.2
  rcases p with _ | ⟨a, _ | b⟩
  · have hP : P.card ≤ 1 := by simp [P,poles,filter_insert,filter_singleton,affine,dirPt,Inc]
    have he : A = ∅ := by simp [A,first,affine,Inc]
    have hf : B = ∅ := by simp [B,second,affine,Inc]
    rw [he,hf,card_empty] at bound
    split <;> omega
  · have ha : a ≠ 0 := by simpa [dirPt] using h'.1
    have he : P = ∅ := by simp [P,poles,filter_insert,filter_singleton,affine,dirPt,Inc,Ne.symm ha]
    rw [he,card_empty] at bound
    rw [ite_eq_right (by simp [Inc])]
    omega
  · change affine a b ∉ c.deleted at hp
    have hzero (x y : K) : (0 : K) = x-y ↔ x=y := eq_comm.trans sub_eq_zero
    have h2 : c.j ≠ 0 := c.usq ▸ pow_ne_zero 2 c.uj
    by_cases ha : a = 0
    · subst a
      have ea : A = ∅ := by
        have hn : b ≠ -c.h := by simpa [affine] using h'.2.1
        rw [eq_empty_iff_forall_notMem]
        intro x hx
        obtain ⟨hx,hi⟩ := mem_filter.mp hx
        obtain ⟨y,_,rfl⟩ := mem_image.mp hx
        change 0*y=b+c.h at hi
        exact hn (by linear_combination -hi)
      have eb : B = ∅ := by
        have hn : b ≠ -c.j := by simpa [affine] using h'.2.2
        rw [eq_empty_iff_forall_notMem]
        intro x hx
        obtain ⟨hx,hi⟩ := mem_filter.mp hx
        obtain ⟨y,_,rfl⟩ := mem_image.mp hx
        change 0*(c.u*y)=b+c.j at hi
        exact hn (by linear_combination -hi)
      rw [ea,eb,card_empty] at bound
      by_cases bh : b=c.h
      · have he : P.card ≤ 2 := by
          simp [P,poles,filter_insert,filter_singleton,affine,dirPt,Inc,bh,hzero,← sub_eq_add_neg,c.hj]
        rw [ite_eq_right (by intro e; change 0*0=b+b at e; rw [bh,c.hh,zero_mul] at e; exact zero_ne_one e)]
        omega
      by_cases bj : b=c.j
      · have he : P.card ≤ 2 := by
          simp [P,poles,filter_insert,filter_singleton,affine,dirPt,Inc,bj,hzero,← sub_eq_add_neg,Ne.symm c.hj]
        rw [ite_eq_right (by
          intro e; change 0*0=b+b at e; rw [bj,zero_mul,← two_mul] at e
          exact mul_ne_zero c.h2 h2 e.symm)]
        omega
      have he : P.card ≤ 1 := by
        simp [P,poles,filter_insert,filter_singleton,affine,dirPt,Inc,← sub_eq_add_neg,hzero,bh,bj]
      split <;> omega
    have hs (h : b=c.h ∨ b=c.j ∨ (a*a=b+b ∧ ∃ x ∉ c.X, a*x=b+c.h)) :
        B.card = 0 := by
      rw [card_eq_zero,eq_empty_iff_forall_notMem]
      intro x hx
      obtain ⟨hx,hi⟩ := mem_filter.mp hx
      obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
      exact c.safe hp ha h z hz hi
    by_cases bh : b=c.h
    · have he : P.card ≤ 1 := by
        simp [P,poles,filter_insert,filter_singleton,affine,dirPt,Inc,bh,← sub_eq_add_neg,hzero,c.hj,ha]
      have hb := hs (.inl bh)
      have hx : a ∈ c.X := by
        by_contra hn
        apply hp
        rw [bh]
        exact mem_union_right _ (mem_union_left _ (mem_image_of_mem _ (mem_compl.mpr hn)))
      rw [ite_eq_right (by intro e; change a*a=b+b at e; rw [bh,c.hh] at e; exact c.xabs a hx (by rw [sq,e]))]
      omega
    by_cases bj : b=c.j
    · have he : P.card ≤ 1 := by
        simp [P,poles,filter_insert,filter_singleton,affine,dirPt,Inc,bj,← sub_eq_add_neg,hzero,Ne.symm c.hj,ha]
      have hb := hs (.inr (.inl bj))
      obtain ⟨w, hw⟩ : ∃ w, c.u*w=a := ⟨a/c.u,mul_div_cancel₀ _ c.uj⟩
      have hw' : Ext w := by
        by_contra hn
        apply hp
        rw [bj,← hw]
        exact mem_union_right _ (mem_union_right _ (mem_image_of_mem _
          ((c.mem_cut w).mpr (.inl hn))))
      rw [ite_eq_right (by
        intro e; change a*a=b+b at e; rw [bj,← hw] at e
        apply hw'.1
        apply mul_left_cancel₀ (pow_ne_zero 2 c.uj)
        linear_combination e-2*c.usq)]
      omega
    have he : P.card = 0 := by
      simp [P,poles,filter_insert,filter_singleton,affine,dirPt,Inc,← sub_eq_add_neg,hzero,bh,bj,ha]
    split
    · rename_i h
      by_cases hn : A.Nonempty
      · obtain ⟨x,hx⟩ := hn
        obtain ⟨hx,hi⟩ := mem_filter.mp hx
        obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
        have := hs (.inr (.inr ⟨h,y,mem_compl.mp hy,hi⟩))
        omega
      · rw [not_nonempty_iff_eq_empty.mp hn,card_empty] at bound
        omega
    · omega

end Config

/-- The five retained first-line coordinates. -/
def keep (r : K) : Finset K := {0, 1+r, 1-r, -(1+r), -(1-r)}

/-- The six external coordinates also removed from the second line. -/
def extra (r : K) : Finset K := {1,-1,2,-2,2*r,-(2*r)}

theorem keep_card {r : K} (hr : 2*r^2=-1) (h2 : (2:K) ≠ 0) (h3 : (3:K) ≠ 0) :
    (keep r).card = 5 := by
  have hr0 : r ≠ 0 := by
    intro e
    apply one_ne_zero (α := K)
    linear_combination hr-2*r*e
  have hm : 1-r ≠ 0 := by
    intro e
    apply h3
    linear_combination hr+2*(1+r)*e
  have hp : 1+r ≠ 0 := by
    intro e
    apply h3
    linear_combination hr+2*(1-r)*e
  have hmp : 1+r ≠ 1-r := fun e => mul_ne_zero h2 hr0 (by linear_combination e)
  have ha : 1+r ≠ -(1-r) := fun e => h2 (by linear_combination e)
  have hb : 1-r ≠ -(1+r) := fun e => h2 (by linear_combination e)
  have hc : 1-r ≠ -(1-r) := fun e => mul_ne_zero h2 hm (by linear_combination e)
  have hd : 1+r ≠ -(1+r) := fun e => mul_ne_zero h2 hp (by linear_combination e)
  unfold keep
  repeat rw [card_insert_of_notMem (by simp only [mem_insert,mem_singleton,not_or,neg_inj,
    hp.symm,hm.symm,(neg_ne_zero.mpr hp).symm,(neg_ne_zero.mpr hm).symm,hmp,ha,hb,hc,hd,
    not_false_eq_true,and_self])]
  simp

theorem extra_card {r : K} (hr : 2*r^2=-1) (h2 : (2:K) ≠ 0) (h3 : (3:K) ≠ 0) :
    (extra r).card = 6 := by
  have hs : (2*r)^2 = -2 := by linear_combination 2*hr
  have h0 : 2*r ≠ 0 := fun e => h2 (by linear_combination hs-(2*r)*e)
  have ha : (1:K) ≠ -1 := fun e => h2 (by linear_combination e)
  have hb : (1:K) ≠ 2 := fun e => one_ne_zero (α := K) (by linear_combination -e)
  have hc : (1:K) ≠ -2 := fun e => h3 (by linear_combination e)
  have hd : (2:K) ≠ -2 := fun e => mul_ne_zero h2 h2 (by linear_combination e)
  have he : 1 ≠ 2*r := fun e => h3 (by linear_combination hs+(1+2*r)*e)
  have hf : 1 ≠ -(2*r) := fun e => h3 (by linear_combination hs+(1-2*r)*e)
  have hg : 2 ≠ 2*r := fun e => mul_ne_zero h2 h3 (by linear_combination hs+(2+2*r)*e)
  have hi : 2 ≠ -(2*r) := fun e => mul_ne_zero h2 h3 (by linear_combination hs+(2-2*r)*e)
  have hj : 2*r ≠ -(2*r) := fun e => mul_ne_zero h2 h0 (by linear_combination e)
  have hk : (-1:K) ≠ 2 := fun e => h3 (by linear_combination -e)
  have hl : -1 ≠ 2*r := fun e => hf (by linear_combination -e)
  have hm : -2 ≠ 2*r := fun e => hi (by linear_combination -e)
  unfold extra
  repeat rw [card_insert_of_notMem (by simp only [mem_insert,mem_singleton,not_or,neg_inj,
    ha,hb,hc,hd,he,hf,hg,hi,hj,hk,hl,hm,not_false_eq_true,and_self])]
  simp

theorem extra_sq {r z : K} (hr : 2*r^2=-1) :
    z ∈ extra r ↔ z^2=1 ∨ z^2=4 ∨ z^2= -2 := by
  have hs : (2*r)^2 = -2 := by linear_combination 2*hr
  rw [show (4:K) = 2^2 by ring, ← hs, sq_eq_sq_iff_eq_or_eq_neg, sq_eq_sq_iff_eq_or_eq_neg,
    sq_eq_one_iff]
  simp only [extra,mem_insert,mem_singleton]
  tauto

theorem extra_ext {r i z : K} (hr : 2*r^2=-1) (hi : i^2=-1) (h2 : (2:K) ≠ 0)
    (hz : z ∈ extra r) : Ext z := by
  rcases (extra_sq hr).mp hz with h|h|h
  · exact ⟨fun e => one_ne_zero (α := K) (by linear_combination h-e),
      i, by linear_combination h-hi⟩
  · refine ⟨fun e => h2 (by linear_combination e-h),2*r*i,?_⟩
    linear_combination h-4*r^2*hi+2*hr
  · exact ⟨fun e => mul_ne_zero h2 h2 (by linear_combination h-e),
      2*i, by linear_combination h-4*hi⟩

theorem extra_inv {r z w : K} (hr : 2*r^2=-1) (h2 : (2:K) ≠ 0)
    (hz : z ∈ extra r) (e : z*w=2) : w ∈ extra r := by
  have he : z^2*w^2=4 := by linear_combination (z*w+2)*e
  rw [extra_sq hr] at hz ⊢
  rcases hz with h|h|h
  · right; left; linear_combination he-w^2*h
  · left
    apply mul_left_cancel₀ (mul_ne_zero h2 h2)
    linear_combination he-w^2*h
  · right; right
    apply mul_left_cancel₀ h2
    linear_combination w^2*h-he

theorem keep_sq {r x : K} (hr : 2*r^2=-1) (hx : x ∈ keep r) (h0 : x ≠ 0) :
    (2*x^2-1)^2 = -8 := by
  have e : (2*x^2-1)^2 = (4*r)^2 := by
    rw [sq_eq_sq_iff_eq_or_eq_neg]
    simp only [keep,mem_insert,mem_singleton] at hx
    rcases hx with h|h|h|h|h
    · exact (h0 h).elim
    · left; rw [h]; linear_combination hr
    · right; rw [h]; linear_combination hr
    · left; rw [h]; linear_combination hr
    · right; rw [h]; linear_combination hr
  linear_combination e+8*hr

theorem keep_abs {r x : K} (hr : 2*r^2=-1) (h3 : (3:K) ≠ 0)
    (hx : x ∈ keep r) : x^2 ≠ 1 := by
  intro e
  have h0 : x ≠ 0 := fun h => one_ne_zero (α := K) (by rw [← e,h];ring)
  have h := keep_sq hr hx h0
  rw [e] at h
  exact mul_ne_zero h3 h3 (by linear_combination h)

theorem keep_cross {r i x z : K} (hr : 2*r^2=-1) (hi : i^2=-1)
    (hs : IsSquare r) (h2 : (2:K) ≠ 0) (h3 : (3:K) ≠ 0) (h11 : (11:K) ≠ 0)
    (hx : x ∈ keep r) (he : x*z=1) : Ext z ∧ z ∉ extra r := by
  have h0 : x ≠ 0 := fun h => zero_ne_one (α := K) (by rw [← he,h,zero_mul])
  have ha : x^2*z^2=1 := by linear_combination (x*z+1)*he
  have hn := keep_sq hr hx h0
  have hb : (2*x^2-1)^2=(4*r)^2 := by linear_combination hn-8*hr
  have hsq : IsSquare (1-2*x^2) := by
    obtain ⟨v,hv⟩ := hs
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hb with h|h
    · refine ⟨2*i*v, ?_⟩
      linear_combination -h-4*v^2*hi-4*hv
    · exact ⟨2*v, by linear_combination -h+4*hv⟩
  constructor
  · constructor
    · intro h
      have hh : 2*x^2-1=0 := by linear_combination ha-x^2*h
      rw [hh] at hn
      exact mul_ne_zero (mul_ne_zero h2 h2) h2 (by linear_combination hn)
    · have e : z^2-2 = z^2*(1-2*x^2) := by linear_combination 2*ha
      rw [e]
      exact (IsSquare.sq z).mul hsq
  · intro hz
    rw [extra_sq hr] at hz
    rcases hz with h|h|h
    · exact keep_abs hr h3 hx (by linear_combination ha-x^2*h)
    · have hh : 4*x^2=1 := by linear_combination ha-x^2*h
      exact mul_ne_zero h3 h11 (by linear_combination 4*hn-(4*x^2-3)*hh)
    · have hh : 2*x^2-1= -2 := by linear_combination x^2*h-ha
      rw [hh] at hn
      exact mul_ne_zero (mul_ne_zero h2 h2) h3 (by linear_combination hn)

theorem extra_tangent {r z x : K} (hr : 2*r^2=-1) (h2 : (2:K) ≠ 0)
    (hz : z ∈ extra r) (he : (2*x-z)^2=2-z^2) :
    x ∈ keep r ∨ x^2=1 := by
  have hs : (2*r)^2= -2 := by linear_combination 2*hr
  have mem (a : K) (ha : x = a)
      (hm : a = 0 ∨ a = 1+r ∨ a = 1-r ∨ a = -(1+r) ∨ a = -(1-r)) : x ∈ keep r := by
    rw [ha]; simpa only [keep,mem_insert,mem_singleton] using hm
  rcases (extra_sq hr).mp hz with h|h|h
  · have e : (2*x-z)^2=z^2 := by linear_combination he-2*h
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp e with h'|h'
    · have : x=z := mul_left_cancel₀ h2 (by linear_combination h')
      exact .inr (this ▸ h)
    · exact .inl (mem 0 (mul_left_cancel₀ h2 (by linear_combination h')) (.inl rfl))
  · have e : (2*x-z)^2=(2*r)^2 := by linear_combination he-h-hs
    have hh : z^2=(2:K)^2 := by linear_combination h
    left
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hh with a|a <;>
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp e with b|b
    · exact mem _ (mul_left_cancel₀ h2 (by linear_combination b+a)) (.inr (.inl rfl))
    · exact mem _ (mul_left_cancel₀ h2 (by linear_combination b+a)) (.inr (.inr (.inl rfl)))
    · exact mem _ (mul_left_cancel₀ h2 (by linear_combination b+a)) (.inr (.inr (.inr (.inr rfl))))
    · exact mem _ (mul_left_cancel₀ h2 (by linear_combination b+a)) (.inr (.inr (.inr (.inl rfl))))
  · have e : (2*x-z)^2=(2:K)^2 := by linear_combination he-h
    have hh : z^2=(2*r)^2 := by linear_combination h-hs
    left
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hh with a|a <;>
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp e with b|b
    · exact mem _ (mul_left_cancel₀ h2 (by linear_combination b+a)) (.inr (.inl rfl))
    · exact mem _ (mul_left_cancel₀ h2 (by linear_combination b+a)) (.inr (.inr (.inr (.inr rfl))))
    · exact mem _ (mul_left_cancel₀ h2 (by linear_combination b+a)) (.inr (.inr (.inl rfl)))
    · exact mem _ (mul_left_cancel₀ h2 (by linear_combination b+a)) (.inr (.inr (.inr (.inl rfl))))

omit [DecidableEq K] in
/-- The two-line deletion yields the parity upper bound with equality
when the characteristic is outside {2,3,11} and the field has a square root of -1 and a fourth root of -1/2. -/
theorem field_exact [Fintype K] {i v : K} (hi : i^2= -1) (hv : 2*v^4= -1)
    (h2 : (2:K) ≠ 0) (h3 : (3:K) ≠ 0) (h11 : (11:K) ≠ 0) {q : ℕ}
    (hq : Fintype.card K = q) :
    R (q^2-q-(q+7)/2) = q^2-(q+7)/2 := by
  classical
  let r := v^2
  have hr : 2*r^2 = -1 := by unfold r; linear_combination hv
  let h : K := 1/2
  let j : K := i/2
  let u := h+j
  have hh : h+h=1 := by unfold h; field_simp; ring
  have hj : j+j=i := by unfold j; field_simp; ring
  have hu : u^2=j := by
    unfold u h j
    field_simp
    linear_combination hi
  have uj : u ≠ 0 := by
    intro e
    have he : j=0 := by rw [← hu,e]; ring
    rw [he,add_zero] at hj
    rw [← hj] at hi
    exact one_ne_zero (α := K) (by linear_combination hi)
  have hhj : h ≠ j := by
    intro he
    rw [← he,hh] at hj
    rw [← hj] at hi
    exact h2 (by linear_combination hi)
  have hd : (2*r*i)^2 = 2 := by linear_combination 4*r^2*hi-2*hr
  let c : Config K := {
    h, j, u, d := 2*r*i, X := keep r, Y := extra r, h2, hh, hu := rfl,
    usq := hu, dsq := hd, uj, hj := hhj
    nx := keep_card hr h2 h3
    ny := extra_card hr h2 h3
    ye := fun _ hz => extra_ext hr hi h2 hz
    xabs := fun _ hx => keep_abs hr h3 hx
    cross := fun _ hx _ he => keep_cross hr hi (IsSquare.sq v) h2 h3 h11 hx he
    inv := fun _ hz _ he => extra_inv hr h2 hz he
    tangent := fun _ hz _ he => extra_tangent hr h2 hz he
  }
  have h6 : 6 ≤ q := by rw [← hq, ← c.ny]; exact card_le_univ _
  have ho : Odd q := by
    rw [← hq,Nat.odd_iff]
    apply FiniteField.odd_card_of_char_ne_two
    intro e
    have he : (↑(ringChar K) : K)=0 := ringChar.Nat.cast_ringChar
    rw [e] at he
    exact h2 (by simpa using he)
  have hm : q % 4 ≠ 3 := by
    rw [← hq,← FiniteField.isSquare_neg_one_iff]
    exact ⟨i, by linear_combination -hi⟩
  have ht : Even ((q+7)/2) := by rw [Nat.even_iff]; rw [Nat.odd_iff] at ho; omega
  let n := q^2-q-(q+7)/2
  have hn : n + (q+7)/2 + q = q^2 := by
    have : 6*q ≤ q^2 := by nlinarith
    unfold n; omega
  have hc := c.deleted_card
  have hlow := delete_lower c.deleted (n := n) (k := 2) (by omega) c.losses (by rw [hq]; omega)
  have hup := odd_upper ho ht (by omega) hn
  rw [hq] at hlow
  change R n = _
  omega

/-- If p is prime, 1 modulo 4, and 2a⁴+1 vanishes modulo p, the formula
holds in every degree over the prime field. -/
theorem prime_powers {p a : ℕ} (hp : p.Prime) (hm : p % 4 = 1)
    (ha : p ∣ 2*a^4+1) {m q : ℕ} (hm' : m ≠ 0) (hq : q=p^m) :
    R (q^2-q-(q+7)/2) = q^2-(q+7)/2 := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  let K := GaloisField p m
  let : Fintype K := Fintype.ofFinite _
  have hk : Fintype.card K = q := by
    rw [hq,← Nat.card_eq_fintype_card]
    exact GaloisField.card p m hm'
  have hqm : q % 4 = 1 := by rw [hq,Nat.pow_mod,hm,one_pow]; decide
  have hi : IsSquare (-1:K) := by rw [FiniteField.isSquare_neg_one_iff,hk,hqm]; decide
  obtain ⟨i,hi⟩ := hi
  have hv : ((2*a^4+1 : ℕ) : K) = 0 := (CharP.cast_eq_zero_iff K p _).mpr ha
  push_cast at hv
  have nz (n : ℕ) (hn : n.Prime) (hne : p ≠ n) : (n:K) ≠ 0 :=
    fun he => hne ((Nat.prime_dvd_prime_iff_eq hp hn).mp ((CharP.cast_eq_zero_iff K p _).mp he))
  exact field_exact (i := i) (v := (a:K)) (by linear_combination -hi)
    (by linear_combination hv) (by simpa using nz 2 (by decide) (by omega))
    (by simpa using nz 3 (by decide) (by omega)) (by simpa using nz 11 (by decide) (by omega)) hk

/-- In particular this gives an explicit sequence beyond the base orders listed by Beltran. -/
theorem powers_233 (m : ℕ) (hm : m ≠ 0) :
    let q := 233^m
    R (q^2-q-(q+7)/2) = q^2-(q+7)/2 :=
  prime_powers (p := 233) (a := 67) (by decide +kernel) (by decide) (by decide) hm rfl

#print axioms field_exact
#print axioms prime_powers
#print axioms powers_233

/-- A Euclidean argument. The two summands in the sum of squares come from
the real and imaginary parts of (2(3b+i)⁴+1)/3 with i² = -1. -/
theorem arbitrarily_large_bases (N : ℕ) :
    ∃ p a : ℕ, p > N ∧ p.Prime ∧ p % 4 = 1 ∧ p ∣ 2*a^4+1 := by
  let b := Nat.factorial (N+7)
  have hpos : 0 < b := Nat.factorial_pos _
  have hb2 : 1 ≤ b^2 := Nat.one_le_pow _ _ hpos
  let A := b^2*(54*b^2-36)+1
  let B := b*(72*b^2-8)
  let M := A^2+B^2
  have hA : 1 ≤ A := Nat.le_add_left _ _
  have hB : 0 < B := Nat.mul_pos hpos (by omega)
  have hM : M ≠ 1 := by
    have := Nat.one_le_pow 2 A hA
    have := Nat.one_le_pow 2 B hB
    unfold M; omega
  obtain ⟨p,hp,hpd⟩ : ∃ p, Nat.Prime p ∧ p ∣ M := ⟨M.minFac,Nat.minFac_prime hM,Nat.minFac_dvd M⟩
  have : Fact p.Prime := ⟨hp⟩
  have he : (A:ZMod p)^2 + (B:ZMod p)^2 = 0 := by
    have h : (M : ZMod p) = 0 := (CharP.cast_eq_zero_iff (ZMod p) p M).mpr hpd
    simpa [M] using h
  have hpb : ¬ p ∣ b := by
    intro h
    have hz := (CharP.cast_eq_zero_iff (ZMod p) p b).mpr h
    simp [A,B,hz] at he
  have hp7 : N+7 < p := lt_of_not_ge fun h => hpb (Nat.dvd_factorial hp.pos h)
  have hn (n : ℕ) (hn : 0 < n) (hle : n ≤ 7) : (n : ZMod p) ≠ 0 := by
    intro h
    have := Nat.le_of_dvd hn ((CharP.cast_eq_zero_iff (ZMod p) p _).mp h)
    omega
  have h2 : (2 : ZMod p) ≠ 0 := by simpa using hn 2 (by decide) (by decide)
  have h3 : (3 : ZMod p) ≠ 0 := by simpa using hn 3 (by decide) (by decide)
  have h7 : (7 : ZMod p) ≠ 0 := by simpa using hn 7 (by decide) (by decide)
  let t : ZMod p := 3*b
  have ht : t ≠ 0 := mul_ne_zero h3 (mt (CharP.cast_eq_zero_iff (ZMod p) p b).mp hpb)
  have hAr : 3*(A:ZMod p) = 2*t^4-12*t^2+3 := by
    unfold A t
    rw [Nat.cast_add,Nat.cast_mul,Nat.cast_sub (by omega : 36 ≤ 54*b^2)]
    push_cast
    ring
  have hBr : 3*(B:ZMod p) = 8*t*(t^2-1) := by
    unfold B t
    rw [Nat.cast_mul,Nat.cast_sub (by omega : 8 ≤ 72*b^2)]
    push_cast
    ring
  have hB0 : (B:ZMod p) ≠ 0 := by
    intro h
    rw [h,zero_pow (by decide : 2 ≠ 0),add_zero] at he
    have hz := sq_eq_zero_iff.mp he
    have h8 : (8:ZMod p) ≠ 0 := by
      rw [show (8:ZMod p) = 2*2*2 by ring]
      exact mul_ne_zero (mul_ne_zero h2 h2) h2
    have h1 : t^2-1=0 := (mul_eq_zero.mp (show 8*t*(t^2-1)=0 by rw [← hBr,h,mul_zero])).resolve_left
      (mul_ne_zero h8 ht)
    apply h7
    linear_combination hAr-3*hz+(2*t^2-10)*h1
  let i : ZMod p := -(A:ZMod p)/B
  have hi : i^2= -1 := by
    unfold i
    rw [div_pow,neg_sq,div_eq_iff (pow_ne_zero 2 hB0)]
    linear_combination he
  have hab : (A:ZMod p)+i*B=0 := by unfold i; rw [div_mul_cancel₀ _ hB0,add_neg_cancel]
  have hz : 2*(t+i)^4+1=0 := by
    linear_combination 3*hab-hAr-i*hBr+(12*t^2+8*t*i+2*i^2-2)*hi
  have h4 : p % 4 ≠ 3 := by
    have h := FiniteField.isSquare_neg_one_iff.mp (show IsSquare (-1 : ZMod p) from
      ⟨i,by linear_combination -hi⟩)
    rwa [ZMod.card] at h
  have ho := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
  refine ⟨p,(t+i).val, by omega,hp,by omega,?_⟩
  apply (CharP.cast_eq_zero_iff (ZMod p) p _).mp
  push_cast
  rwa [ZMod.natCast_zmod_val]

/-- There are arbitrarily large *primes* p for which the answer is exact
at t=(q+7)/2 for every positive power q of p. -/
theorem unbounded_prime_families (N : ℕ) :
    ∃ p > N, p.Prime ∧ ∀ m : ℕ, m ≠ 0 →
      let q := p^m
      R (q^2-q-(q+7)/2) = q^2-(q+7)/2 := by
  obtain ⟨p,a,hp,h,hm,ha⟩ := arbitrarily_large_bases N
  exact ⟨p,hp,h,fun _ he => prime_powers h hm ha he rfl⟩

#print axioms arbitrarily_large_bases
#print axioms unbounded_prime_families

end
end D30E5

