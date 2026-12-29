import Mathlib.Combinatorics.SimpleGraph.Girth
import Mathlib.Combinatorics.SimpleGraph.Sum
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Set.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fin.VecNotation
import Mathlib.Order.Lattice.Nat
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Dot products with the Petersen graph preserve locally irregular chromatic index 2

arXiv:2612.37965 conjectures that every snark of girth at least 4 has locally irregular chromatic
index 2. The conjecture is not proved here. The headline results are

* `chiIrr_dotPetersen`: if `G` is a cubic graph of index 2, then so is every dot product of `G`
  with the Petersen graph along two disjoint edges of `G`;
* `GoodSnark.dotPetersen`: these dot products also preserve "connected snark of girth at least 4",
  so they preserve the conjecture's conclusion inside its own class;
* `PetersenDot.good`: every iterated Petersen dot product satisfies the conjecture.

`disconnected_counterexample` and `bridged_counterexample` show that the conclusion can fail for
graphs that are not connected (the paper leaves "connected" unstated) or not bridgeless. Neither is
a counterexample to the intended conjecture.
-/

namespace PmS01Fix

open SimpleGraph

universe u v

/-! ### Definitions, following arXiv:2612.37965 -/

section Defs
variable {V : Type u}

/-- Adjacent vertices have distinct degrees. -/
def LocallyIrregular (H : SimpleGraph V) : Prop :=
  ∀ x y, H.Adj x y → (H.neighborSet x).ncard ≠ (H.neighborSet y).ncard

/-- The subgraph of `G` formed by the edges of colour `i`. -/
def colorClass (G : SimpleGraph V) {k : ℕ} (c : Sym2 V → Fin k) (i : Fin k) : SimpleGraph V where
  Adj x y := G.Adj x y ∧ c s(x, y) = i
  symm := ⟨fun x y h => ⟨h.1.symm, by rw [Sym2.eq_swap]; exact h.2⟩⟩
  loopless := ⟨fun x h => G.loopless.irrefl x h.1⟩

/-- `G` has an edge colouring with `k` colours in which every colour class is locally irregular. -/
def LIColorable (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∃ c : Sym2 V → Fin k, ∀ i, LocallyIrregular (colorClass G c i)

/-- The locally irregular chromatic index (it is `0` if there is no such colouring). -/
noncomputable def chiIrr (G : SimpleGraph V) : ℕ := sInf {k | LIColorable G k}

/-- Every vertex has degree three. -/
def IsCubic (G : SimpleGraph V) : Prop := ∀ x, (G.neighborSet x).ncard = 3

/-- `G` has a proper edge colouring with three colours. -/
def ThreeEdgeColorable (G : SimpleGraph V) : Prop :=
  ∃ c : Sym2 V → Fin 3, ∀ x y z, G.Adj x y → G.Adj x z → y ≠ z → c s(x, y) ≠ c s(x, z)

/-- No edge is a bridge. -/
def Bridgeless (G : SimpleGraph V) : Prop := ∀ e ∈ G.edgeSet, ¬ G.IsBridge e

/-- A snark: a connected bridgeless cubic graph that is not 3-edge-colourable. This is the
definition of arXiv:2612.37965 with "connected" added; see `disconnected_counterexample`. -/
structure IsSnark (G : SimpleGraph V) : Prop where
  connected : G.Connected
  cubic : IsCubic G
  bridgeless : Bridgeless G
  not_colorable : ¬ ThreeEdgeColorable G

/-- The number of neighbours of `x` in `R`. -/
noncomputable def deg (R : SimpleGraph V) (x : V) : ℕ := (R.neighborSet x).ncard

/-- `R` is a spanning subgraph of `G` whose degrees distinguish the ends of every edge of `G`. -/
def Splits (G R : SimpleGraph V) : Prop := R ≤ G ∧ ∀ x y, G.Adj x y → deg R x ≠ deg R y

end Defs

/-! ### Two colours on a cubic graph -/

section Two
variable {V : Type u} {G : SimpleGraph V}

lemma finite_nbr (hG : IsCubic G) (x : V) : (G.neighborSet x).Finite :=
  Set.finite_of_ncard_ne_zero (by rw [hG x]; decide)

lemma deg_add (hG : IsCubic G) {R S : SimpleGraph V} (hR : R ≤ G)
    (hS : ∀ x y, S.Adj x y ↔ G.Adj x y ∧ ¬ R.Adj x y) (x : V) : deg R x + deg S x = 3 := by
  have h : G.neighborSet x \ R.neighborSet x = S.neighborSet x := by
    ext y; simp [hS]
  have hsub : R.neighborSet x ⊆ G.neighborSet x := fun y hy => hR hy
  have := Set.ncard_sdiff_add_ncard_of_subset hsub (finite_nbr hG x)
  rw [h, hG x] at this
  unfold deg; omega

/-- For cubic graphs, a locally irregular 2-colouring is the same as a spanning subgraph whose
degrees distinguish the ends of every edge. -/
theorem liColorable_two_iff (hG : IsCubic G) : LIColorable G 2 ↔ ∃ R, Splits G R := by
  constructor
  · rintro ⟨c, hc⟩
    have key := deg_add hG (R := colorClass G c 0) (S := colorClass G c 1) (fun x y h => h.1)
      (fun x y => by
        have : c s(x, y) = 1 ↔ ¬ c s(x, y) = 0 := by omega
        simp only [colorClass, this]; tauto)
    refine ⟨colorClass G c 0, fun x y h => h.1, fun x y h => ?_⟩
    by_cases h0 : c s(x, y) = 0
    · exact hc 0 x y ⟨h, h0⟩
    · have h1 : c s(x, y) = 1 := by omega
      have h2 : deg (colorClass G c 1) x ≠ deg (colorClass G c 1) y := hc 1 x y ⟨h, h1⟩
      have := key x; have := key y; omega
  · rintro ⟨R, hR, hd⟩
    classical
    let c : Sym2 V → Fin 2 := fun e => if e ∈ R.edgeSet then 0 else 1
    have e0 : colorClass G c 0 = R := by
      ext x y
      simp only [colorClass, c, mem_edgeSet]
      constructor
      · rintro ⟨_, h⟩; by_contra h'; simp [h'] at h
      · intro h; exact ⟨hR h, by simp [h]⟩
    have key := deg_add hG (R := R) (S := colorClass G c 1) hR (fun x y => by
      simp only [colorClass, c, mem_edgeSet]
      by_cases h : R.Adj x y <;> simp [h])
    refine ⟨c, fun i => ?_⟩
    have hi : i = 0 ∨ i = 1 := by omega
    rcases hi with rfl | rfl
    · rw [e0]; exact fun x y h => hd x y (hR h)
    · intro x y h h'
      have := key x; have := key y; have := hd x y h.1
      change deg (colorClass G c 1) x = deg (colorClass G c 1) y at h'
      omega

/-- One colour never suffices for a nonempty cubic graph. -/
theorem not_liColorable_of_lt_two [Nonempty V] (hG : IsCubic G) {k : ℕ} (hk : k < 2) :
    ¬ LIColorable G k := by
  rintro ⟨c, hc⟩
  obtain ⟨x⟩ := ‹Nonempty V›
  have hx : (G.neighborSet x).Nonempty := Set.nonempty_of_ncard_ne_zero (by rw [hG x]; decide)
  obtain ⟨y, hy⟩ := hx
  have hall : ∀ z, (colorClass G c (c s(x, y))).neighborSet z = G.neighborSet z := by
    intro z; ext w
    have : c s(z, w) = c s(x, y) := by omega
    simp [colorClass, this]
  refine hc (c s(x, y)) x y ⟨hy, rfl⟩ ?_
  rw [hall, hall, hG x, hG y]

theorem chiIrr_eq_two_iff [Nonempty V] (hG : IsCubic G) : chiIrr G = 2 ↔ LIColorable G 2 := by
  constructor
  · intro h
    have hne : {k | LIColorable G k}.Nonempty := by
      by_contra h'
      rw [Set.not_nonempty_iff_eq_empty] at h'
      simp [chiIrr, h'] at h
    have := Nat.sInf_mem hne
    unfold chiIrr at h; rwa [h] at this
  · intro h
    refine le_antisymm (Nat.sInf_le h) ?_
    by_contra h'
    exact not_liColorable_of_lt_two hG (not_le.mp h')
      (Nat.sInf_mem (s := {k | LIColorable G k}) ⟨2, h⟩)

end Two

/-! ### Splicing a 4-pole into two edges (Isaacs' dot product) -/

section Splice
variable {V : Type u} {W : Type v}

/-- The other end of the same deleted edge. -/
def mate : Fin 4 → Fin 4 := ![1, 0, 3, 2]

lemma mate_mate (i : Fin 4) : mate (mate i) = i := by revert i; decide
lemma mate_ne (i : Fin 4) : mate i ≠ i := by revert i; decide

/-- Delete the edges `s 0 s 1` and `s 2 s 3` of `R`, and add the graph `S` together with the links
`s i t i`.  For `R = G` and `S` equal to a cubic graph minus two adjacent vertices this is Isaacs'
dot product. The link `s i t i` is present exactly when the deleted edge at `s i` was. -/
def splice (R : SimpleGraph V) (S : SimpleGraph W) (s : Fin 4 → V) (t : Fin 4 → W) :
    SimpleGraph (V ⊕ W) where
  Adj
    | .inl x, .inl y => R.Adj x y ∧ ¬ ∃ i, x = s i ∧ y = s (mate i)
    | .inl x, .inr w => ∃ i, x = s i ∧ w = t i ∧ R.Adj (s i) (s (mate i))
    | .inr w, .inl x => ∃ i, x = s i ∧ w = t i ∧ R.Adj (s i) (s (mate i))
    | .inr w, .inr z => S.Adj w z
  symm := ⟨by
    rintro (x | w) (y | z) h
    · refine ⟨h.1.symm, ?_⟩
      rintro ⟨i, rfl, rfl⟩
      exact h.2 ⟨mate i, rfl, by rw [mate_mate]⟩
    · exact h
    · exact h
    · exact S.symm.symm _ _ h⟩
  loopless := ⟨by
    rintro (x | w) h
    · exact R.loopless.irrefl x h.1
    · exact S.loopless.irrefl w h⟩

variable {R G : SimpleGraph V} {S H : SimpleGraph W} {s : Fin 4 → V} {t : Fin 4 → W}

open Classical in
/-- Where the edge from `x` to `y` goes after splicing. -/
noncomputable def reroute (s : Fin 4 → V) (t : Fin 4 → W) (x y : V) : V ⊕ W :=
  if h : ∃ i, x = s i ∧ y = s (mate i) then .inr (t h.choose) else .inl y

lemma reroute_link (hs : Function.Injective s) (i : Fin 4) :
    reroute s t (s i) (s (mate i)) = .inr (t i) := by
  have h : ∃ j, s i = s j ∧ s (mate i) = s (mate j) := ⟨i, rfl, rfl⟩
  have : h.choose = i := (hs h.choose_spec.1).symm
  simp only [reroute, dite_eq_left h, this]

lemma reroute_of_not {x y : V} (h : ¬ ∃ i, x = s i ∧ y = s (mate i)) :
    reroute s t x y = .inl y := by simp only [reroute, dite_eq_right h]

lemma reroute_injective (hs : Function.Injective s) (x : V) :
    Function.Injective (reroute s t x) := by
  intro y z hyz
  by_cases hy : ∃ i, x = s i ∧ y = s (mate i) <;> by_cases hz : ∃ i, x = s i ∧ z = s (mate i)
  · obtain ⟨i, rfl, rfl⟩ := hy
    obtain ⟨j, hj, rfl⟩ := hz
    obtain rfl := hs hj; rfl
  · obtain ⟨i, rfl, rfl⟩ := hy
    rw [reroute_link hs, reroute_of_not hz] at hyz; cases hyz
  · obtain ⟨i, rfl, rfl⟩ := hz
    rw [reroute_link hs, reroute_of_not hy] at hyz; cases hyz
  · rw [reroute_of_not hy, reroute_of_not hz] at hyz; exact Sum.inl_injective hyz

lemma splice_adj_reroute (hs : Function.Injective s) {x y : V} (h : R.Adj x y) :
    (splice R S s t).Adj (.inl x) (reroute s t x y) := by
  by_cases hy : ∃ i, x = s i ∧ y = s (mate i)
  · obtain ⟨i, rfl, rfl⟩ := hy
    rw [reroute_link hs]; exact ⟨i, rfl, rfl, h⟩
  · rw [reroute_of_not hy]; exact ⟨h, hy⟩

lemma neighborSet_inl (hs : Function.Injective s) (x : V) :
    (splice R S s t).neighborSet (.inl x) = reroute s t x '' R.neighborSet x := by
  ext z
  constructor
  · rcases z with y | w
    · rintro ⟨h, h'⟩; exact ⟨y, h, reroute_of_not h'⟩
    · rintro ⟨i, rfl, rfl, h⟩; exact ⟨s (mate i), h, reroute_link hs i⟩
  · rintro ⟨y, hy, rfl⟩; exact splice_adj_reroute hs hy

/-- Splicing does not change degrees on the old side. -/
lemma deg_inl (hs : Function.Injective s) (x : V) :
    deg (splice R S s t) (.inl x) = deg R x := by
  unfold deg
  rw [neighborSet_inl hs, Set.ncard_image_of_injective _ (reroute_injective hs x)]

lemma deg_inr_link (ht : Function.Injective t) (hfin : ∀ w, (S.neighborSet w).Finite) (i : Fin 4)
    (h : R.Adj (s i) (s (mate i))) :
    deg (splice R S s t) (.inr (t i)) = deg S (t i) + 1 := by
  have : (splice R S s t).neighborSet (.inr (t i))
      = insert (.inl (s i)) (Sum.inr '' S.neighborSet (t i)) := by
    ext z
    rcases z with y | w
    · simp only [mem_neighborSet, splice, Set.mem_insert_iff, Sum.inl.injEq, Set.mem_image,
        reduceCtorEq, and_false, exists_false, or_false]
      constructor
      · rintro ⟨j, rfl, hj, -⟩; rw [ht hj]
      · rintro rfl; exact ⟨i, rfl, rfl, h⟩
    · simp [splice]
  unfold deg
  rw [this, Set.ncard_insert_of_notMem (by simp) ((hfin _).image _),
    Set.ncard_image_of_injective _ Sum.inr_injective]

lemma deg_inr_of_not (w : W) (h : ∀ i, w = t i → ¬ R.Adj (s i) (s (mate i))) :
    deg (splice R S s t) (.inr w) = deg S w := by
  have : (splice R S s t).neighborSet (.inr w) = Sum.inr '' S.neighborSet w := by
    ext z
    rcases z with y | w'
    · simp only [mem_neighborSet, splice, Set.mem_image, reduceCtorEq, and_false, exists_false,
        iff_false]
      rintro ⟨j, rfl, hj, h'⟩; exact h j hj h'
    · simp [splice]
  unfold deg
  rw [this, Set.ncard_image_of_injective _ Sum.inr_injective]

/-! ### Poles that absorb every pair of good edge states -/

open Classical in
/-- Degree in `S` plus one for each occupied link; `r i` says whether link `i` is in the
subgraph. -/
noncomputable def poleDeg (S : SimpleGraph W) (t : Fin 4 → W) (r : Fin 4 → Prop) (w : W) : ℕ :=
  deg S w + if ∃ i, w = t i ∧ r i then 1 else 0

/-- `H` with terminals `t` absorbs all pairs of good edge states: whatever the bits `r` of the two
deleted edges and the degrees `x` of their four ends are, some subgraph `S` of `H` has unequal
degrees along every edge of `H` and every link. -/
def Absorbs (H : SimpleGraph W) (t : Fin 4 → W) : Prop :=
  ∀ (r : Fin 4 → Prop) (x : Fin 4 → ℕ), (∀ i, r (mate i) ↔ r i) → (∀ i, x (mate i) ≠ x i) →
    (∀ i, r i → 1 ≤ x i ∧ x i ≤ 3) → (∀ i, ¬ r i → x i ≤ 2) →
    ∃ S ≤ H, (∀ w z, H.Adj w z → poleDeg S t r w ≠ poleDeg S t r z) ∧
      ∀ i, poleDeg S t r (t i) ≠ x i

lemma deg_inr_eq_poleDeg (ht : Function.Injective t) (hfin : ∀ w, (S.neighborSet w).Finite)
    (w : W) :
    deg (splice R S s t) (.inr w) = poleDeg S t (fun i => R.Adj (s i) (s (mate i))) w := by
  unfold poleDeg
  split_ifs with h
  · obtain ⟨i, rfl, hi⟩ := h
    exact deg_inr_link ht hfin i hi
  · rw [deg_inr_of_not w fun i hi h' => h ⟨i, hi, h'⟩]; rfl

/-- **Splicing theorem.** If the cubic graph `G` has a subgraph distinguishing the ends of all its
edges, then so does every splice of `G` with an absorbing pole along two disjoint edges. -/
theorem splits_splice (hG : IsCubic G) (hfin : ∀ w, (H.neighborSet w).Finite)
    (hs : Function.Injective s) (ht : Function.Injective t)
    (hadj : ∀ i, G.Adj (s i) (s (mate i))) (habs : Absorbs H t) (h : ∃ R, Splits G R) :
    ∃ R, Splits (splice G H s t) R := by
  obtain ⟨R, hR, hd⟩ := h
  have hle : ∀ x, deg R x ≤ 3 := fun x => by
    rw [← hG x]; exact Set.ncard_le_ncard (fun y hy => hR hy) (finite_nbr hG x)
  have hpos : ∀ x y, R.Adj x y → 1 ≤ deg R x := fun x y hxy =>
    (Set.ncard_pos ((finite_nbr hG x).subset fun z hz => hR hz)).2 ⟨y, hxy⟩
  have hlt : ∀ x y, G.Adj x y → ¬ R.Adj x y → deg R x ≤ 2 := fun x y hxy hn => by
    have : deg R x < 3 := by
      rw [← hG x]
      exact Set.ncard_lt_ncard ⟨fun z hz => hR hz, fun h' => hn (h' hxy)⟩ (finite_nbr hG x)
    omega
  obtain ⟨S, hS, hSd, hSt⟩ := habs (fun i => R.Adj (s i) (s (mate i))) (fun i => deg R (s i))
    (fun i => by rw [mate_mate]; exact R.adj_comm _ _)
    (fun i h' => hd _ _ (hadj i) h'.symm)
    (fun i hi => ⟨hpos _ _ hi, hle _⟩) (fun i hi => hlt _ _ (hadj i) hi)
  have hSfin : ∀ w, (S.neighborSet w).Finite := fun w => (hfin w).subset fun z hz => hS hz
  refine ⟨splice R S s t, ?_, ?_⟩
  · rintro (x | w) (y | z) h
    · exact ⟨hR h.1, h.2⟩
    · obtain ⟨i, h1, h2, -⟩ := h; exact ⟨i, h1, h2, hadj i⟩
    · obtain ⟨i, h1, h2, -⟩ := h; exact ⟨i, h1, h2, hadj i⟩
    · exact hS h
  · rintro (x | w) (y | z) h
    · rw [deg_inl hs, deg_inl hs]; exact hd _ _ h.1
    · obtain ⟨i, rfl, rfl, -⟩ := h
      rw [deg_inl hs, deg_inr_eq_poleDeg ht hSfin]; exact (hSt i).symm
    · obtain ⟨i, rfl, rfl, -⟩ := h
      rw [deg_inl hs, deg_inr_eq_poleDeg ht hSfin]; exact hSt i
    · rw [deg_inr_eq_poleDeg ht hSfin, deg_inr_eq_poleDeg ht hSfin]; exact hSd _ _ h

end Splice

/-! ### Splicing preserves the snark properties -/

section Snark
variable {V : Type u} {W : Type v} {G : SimpleGraph V} {H : SimpleGraph W}
  {s : Fin 4 → V} {t : Fin 4 → W}

/-- The properties of a 4-pole needed for a splice with it to be a triangle-free snark. -/
structure IsSnarkPole (H : SimpleGraph W) (t : Fin 4 → W) : Prop where
  inj : Function.Injective t
  finite : ∀ w, (H.neighborSet w).Finite
  deg_term : ∀ i, deg H (t i) = 2
  deg_inner : ∀ w, (∀ i, w ≠ t i) → deg H w = 3
  connected : H.Connected
  bridgeless : ∀ w z, H.Adj w z → (H.deleteEdges {s(w, z)}).Reachable w z
  triangle_free : ∀ w y z, H.Adj w y → H.Adj y z → ¬ H.Adj z w
  /-- In a proper 3-edge-colouring `c` with colours `l i` on the links, the links to the same
  deleted edge have equal colours. -/
  forces : ∀ (c : Sym2 W → Fin 3) (l : Fin 4 → Fin 3),
    (∀ w y z, H.Adj w y → H.Adj w z → y ≠ z → c s(w, y) ≠ c s(w, z)) →
    (∀ i y, H.Adj (t i) y → c s(t i, y) ≠ l i) → ∀ i, l (mate i) = l i

lemma isCubic_splice (hG : IsCubic G) (hs : Function.Injective s)
    (hadj : ∀ i, G.Adj (s i) (s (mate i))) (hH : IsSnarkPole H t) :
    IsCubic (splice G H s t) := by
  rintro (x | w)
  · exact (deg_inl hs x).trans (hG x)
  · by_cases h : ∃ i, w = t i
    · obtain ⟨i, rfl⟩ := h
      exact (deg_inr_link hH.inj hH.finite i (hadj i)).trans (by rw [hH.deg_term])
    · push Not at h
      exact (deg_inr_of_not w fun i hi => absurd hi (h i)).trans (hH.deg_inner w h)

lemma not_threeEdgeColorable_splice (hs : Function.Injective s)
    (hadj : ∀ i, G.Adj (s i) (s (mate i))) (hH : IsSnarkPole H t)
    (hG : ¬ ThreeEdgeColorable G) : ¬ ThreeEdgeColorable (splice G H s t) := by
  rintro ⟨c, hc⟩
  apply hG
  have hl := hH.forces (fun e => c (e.map Sum.inr)) (fun i => c s(.inr (t i), .inl (s i)))
    (fun w y z h1 h2 h3 => hc (.inr w) (.inr y) (.inr z) h1 h2 (by simpa using h3))
    (fun i y h => hc (.inr (t i)) (.inr y) (.inl (s i)) h ⟨i, rfl, rfl, hadj i⟩ (by simp))
  have hsymm : ∀ x y, c s(.inl x, reroute s t x y) = c s(.inl y, reroute s t y x) := by
    intro x y
    by_cases h : ∃ i, x = s i ∧ y = s (mate i)
    · obtain ⟨i, rfl, rfl⟩ := h
      have h2 := reroute_link (t := t) hs (mate i)
      rw [mate_mate] at h2
      rw [reroute_link hs, h2, Sym2.eq_swap (a := Sum.inl (s i)),
        Sym2.eq_swap (a := Sum.inl (s (mate i)))]
      exact (hl i).symm
    · have h' : ¬ ∃ i, y = s i ∧ x = s (mate i) := by
        rintro ⟨i, rfl, rfl⟩; exact h ⟨mate i, rfl, by rw [mate_mate]⟩
      rw [reroute_of_not h, reroute_of_not h', Sym2.eq_swap]
  refine ⟨Sym2.lift ⟨fun x y => c s(.inl x, reroute s t x y), hsymm⟩, fun x y z hy hz hne => ?_⟩
  exact hc _ _ _ (splice_adj_reroute hs hy) (splice_adj_reroute hs hz)
    ((reroute_injective hs x).ne hne)

lemma triangle_free_splice (hs : Function.Injective s) (hH : IsSnarkPole H t)
    (hG : ∀ x y z, G.Adj x y → G.Adj y z → ¬ G.Adj z x) (x y z : V ⊕ W) :
    (splice G H s t).Adj x y → (splice G H s t).Adj y z → ¬ (splice G H s t).Adj z x := by
  have two : ∀ x y w, (splice G H s t).Adj (.inl x) (.inl y) →
      (splice G H s t).Adj (.inl x) (.inr w) → ¬ (splice G H s t).Adj (.inl y) (.inr w) := by
    rintro x y w h ⟨i, rfl, rfl, -⟩ ⟨j, rfl, hj, -⟩
    rw [hH.inj hj] at h; exact (splice G H s t).loopless.irrefl _ h
  have one : ∀ x w z, (splice G H s t).Adj (.inr w) (.inr z) →
      (splice G H s t).Adj (.inl x) (.inr w) → ¬ (splice G H s t).Adj (.inl x) (.inr z) := by
    rintro x w z h ⟨i, rfl, rfl, -⟩ ⟨j, hj, rfl, -⟩
    rw [hs hj] at h; exact (splice G H s t).loopless.irrefl _ h
  rcases x with x | x <;> rcases y with y | y <;> rcases z with z | z <;> intro h1 h2 h3
  · exact hG x y z h1.1 h2.1 h3.1
  · exact two x y z h1 h3.symm h2
  · exact two z x y h3 h2.symm h1
  · exact one x y z h2 h1 h3.symm
  · exact two y z x h2 h1.symm h3
  · exact one y x z h3.symm h1.symm h2
  · exact one z x y h1 h3 h2.symm
  · exact hH.triangle_free x y z h1 h2 h3

lemma reachable_lift {A : Type*} {B : Type*} {K : SimpleGraph A} {L : SimpleGraph B} (f : A → B)
    (h : ∀ x y, K.Adj x y → L.Reachable (f x) (f y)) {x y : A} (hxy : K.Reachable x y) :
    L.Reachable (f x) (f y) := by
  obtain ⟨p⟩ := hxy
  induction p with
  | nil => exact .refl _
  | cons h' _ ih => exact (h _ _ h').trans ih

/-- Reachability on the old side lifts to a splice from which some links and old edges have been
removed, provided the pole is intact and the deleted edges used have both links. -/
lemma reachable_inl {K : SimpleGraph V} {L : SimpleGraph (V ⊕ W)} (hH : H.Connected)
    (h1 : ∀ x y, K.Adj x y → (¬ ∃ i, x = s i ∧ y = s (mate i)) → L.Adj (.inl x) (.inl y))
    (h2 : ∀ w z, H.Adj w z → L.Adj (.inr w) (.inr z))
    (h3 : ∀ i, K.Adj (s i) (s (mate i)) → L.Adj (.inl (s i)) (.inr (t i)))
    {x y : V} (hxy : K.Reachable x y) : L.Reachable (.inl x) (.inl y) := by
  refine reachable_lift _ (fun x y h => ?_) hxy
  by_cases hi : ∃ i, x = s i ∧ y = s (mate i)
  · obtain ⟨i, rfl, rfl⟩ := hi
    have hm := h3 (mate i) (by rw [mate_mate]; exact h.symm)
    exact (h3 i h).reachable.trans ((reachable_lift Sum.inr (fun w z h => (h2 w z h).reachable)
      (hH.preconnected (t i) (t (mate i)))).trans hm.symm.reachable)
  · exact (h1 x y h hi).reachable

lemma connected_splice (hG : G.Connected) (hadj : ∀ i, G.Adj (s i) (s (mate i)))
    (hH : IsSnarkPole H t) : (splice G H s t).Connected := by
  have hl : ∀ x y, (splice G H s t).Reachable (.inl x) (.inl y) := fun x y =>
    reachable_inl (K := G) (L := splice G H s t) (s := s) (t := t) hH.connected
      (fun x y h h' => ⟨h, h'⟩) (fun _ _ h => h)
      (fun i h => ⟨i, rfl, rfl, h⟩) (hG.preconnected x y)
  have hr : ∀ w z, (splice G H s t).Reachable (.inr w) (.inr z) := fun w z =>
    reachable_lift Sum.inr (fun w z h => Adj.reachable (G := splice G H s t) h)
      (hH.connected.preconnected w z)
  have hlr : ∀ x w, (splice G H s t).Reachable (.inl x) (.inr w) := fun x w =>
    (hl x (s 0)).trans ((Adj.reachable (G := splice G H s t)
      (u := .inl (s 0)) (v := .inr (t 0)) ⟨0, rfl, rfl, hadj 0⟩).trans (hr _ w))
  have : Nonempty (V ⊕ W) := ⟨.inl (s 0)⟩
  refine ⟨?_⟩
  rintro (x | w) (y | z)
  · exact hl x y
  · exact hlr x z
  · exact (hlr y w).symm
  · exact hr w z

lemma bridgeless_iff {A : Type*} {K : SimpleGraph A} :
    Bridgeless K ↔ ∀ x y, K.Adj x y → (K.deleteEdges {s(x, y)}).Reachable x y := by
  constructor
  · intro h x y hxy
    by_contra h'
    exact h s(x, y) hxy (isBridge_iff.2 h')
  · intro h e
    induction e with
    | _ x y => exact fun hxy hb => (isBridge_iff.1 hb) (h x y hxy)

lemma bridgeless_splice (hG : Bridgeless G) (hs : Function.Injective s)
    (hadj : ∀ i, G.Adj (s i) (s (mate i))) (hH : IsSnarkPole H t) :
    Bridgeless (splice G H s t) := by
  rw [bridgeless_iff] at hG ⊢
  have link : ∀ i, ((splice G H s t).deleteEdges {s(.inl (s i), .inr (t i))}).Reachable
      (.inl (s i)) (.inr (t i)) := by
    intro i
    have h1 : ((splice G H s t).deleteEdges {s(.inl (s i), .inr (t i))}).Reachable
        (.inl (s i)) (.inl (s (mate i))) := by
      refine reachable_inl (K := G.deleteEdges {s(s i, s (mate i))}) (s := s) (t := t) hH.connected
        (fun x y h h' => ?_) (fun w z h => ?_) (fun j h => ?_) (hG _ _ (hadj i))
      · rw [deleteEdges_adj] at h ⊢
        exact ⟨⟨h.1, h'⟩, by simp⟩
      · rw [deleteEdges_adj]; exact ⟨h, by simp⟩
      · rw [deleteEdges_adj] at h ⊢
        refine ⟨⟨j, rfl, rfl, h.1⟩, ?_⟩
        intro h'
        apply h.2
        have : s j = s i := by simpa using (And.left (by simpa using h') : s j = s i)
        rw [hs this]; rfl
    refine h1.trans ?_
    have h2 : ((splice G H s t).deleteEdges {s(.inl (s i), .inr (t i))}).Adj
        (.inl (s (mate i))) (.inr (t (mate i))) := by
      rw [deleteEdges_adj]
      refine ⟨⟨mate i, rfl, rfl, by rw [mate_mate]; exact (hadj i).symm⟩, ?_⟩
      intro h'
      have : s (mate i) = s i := And.left (by simpa using h')
      exact mate_ne i (hs this)
    refine h2.reachable.trans (reachable_lift Sum.inr (fun w z h => ?_)
      (hH.connected.preconnected (t (mate i)) (t i)))
    exact Adj.reachable (by rw [deleteEdges_adj]; exact ⟨h, by simp⟩)
  rintro (x | w) (y | z) h
  · refine reachable_inl (K := G.deleteEdges {s(x, y)}) (s := s) (t := t) hH.connected
      (fun x' y' h1 h' => ?_) (fun w z h => ?_) (fun j h1 => ?_) (hG x y h.1)
    · rw [deleteEdges_adj] at h1 ⊢
      refine ⟨⟨h1.1, h'⟩, fun h2 => h1.2 ?_⟩
      simpa using h2
    · rw [deleteEdges_adj]; exact ⟨h, by simp⟩
    · rw [deleteEdges_adj]; exact ⟨⟨j, rfl, rfl, hadj j⟩, by simp⟩
  · obtain ⟨i, rfl, rfl, -⟩ := h; exact link i
  · obtain ⟨i, rfl, rfl, -⟩ := h
    rw [Sym2.eq_swap]; exact (link i).symm
  · refine reachable_lift Sum.inr (fun a b h1 => ?_) (hH.bridgeless w z h)
    refine Adj.reachable ?_
    rw [deleteEdges_adj] at h1 ⊢
    refine ⟨h1.1, fun h2 => h1.2 ?_⟩
    simpa using h2

/-- **Snark preservation.** -/
theorem isSnark_splice (hG : IsSnark G) (hs : Function.Injective s)
    (hadj : ∀ i, G.Adj (s i) (s (mate i))) (hH : IsSnarkPole H t) : IsSnark (splice G H s t) :=
  ⟨connected_splice hG.connected hadj hH, isCubic_splice hG.cubic hs hadj hH,
    bridgeless_splice hG.bridgeless hs hadj hH,
    not_threeEdgeColorable_splice hs hadj hH hG.not_colorable⟩

lemma four_le_egirth_iff {A : Type*} {K : SimpleGraph A} :
    4 ≤ K.egirth ↔ ∀ x y z, K.Adj x y → K.Adj y z → ¬ K.Adj z x := by
  rw [le_egirth]
  constructor
  · intro h x y z h1 h2 h3
    have hc : (Walk.cons h1 (.cons h2 (.cons h3 .nil))).IsCycle := by
      have a1 := h1.ne; have a2 := h2.ne; have a3 := h3.ne
      simp [Walk.isCycle_def, Walk.isTrail_def, a1, a2, a3, a1.symm, a3.symm]
    have := h x _ hc
    simp only [Walk.length_cons, Walk.length_nil] at this
    exact absurd this (by decide)
  · intro h a w hw
    have h3 := hw.three_le_length
    rcases Nat.lt_or_ge 3 w.length with h4 | h4
    · exact_mod_cast h4
    · exfalso
      have hl : w.length = 3 := le_antisymm h4 h3
      match w, hl with
      | .cons h1 (.cons h2 (.cons h3 .nil)), _ => exact h _ _ _ h1 h2 h3

end Snark

/-! ### Finite instances -/

section Finite

/-- The graph on `Fin n` with the listed edges. -/
def ofList {n : ℕ} (l : List (Fin n × Fin n)) : SimpleGraph (Fin n) where
  Adj i j := i ≠ j ∧ ((i, j) ∈ l ∨ (j, i) ∈ l)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

instance {n : ℕ} (l : List (Fin n × Fin n)) : DecidableRel (ofList l).Adj := fun i j =>
  inferInstanceAs (Decidable (i ≠ j ∧ ((i, j) ∈ l ∨ (j, i) ∈ l)))

lemma deg_eq_card {V : Type*} [Fintype V] (R : SimpleGraph V) [DecidableRel R.Adj] (x : V) :
    deg R x = (Finset.univ.filter fun y => R.Adj x y).card := by
  rw [deg, ← Set.ncard_coe_finset]; congr 1; ext y; simp

/-- Walk along the listed vertices, using adjacency `r`. -/
def okPath {n : ℕ} (r : Fin n → Fin n → Bool) : Fin n → List (Fin n) → Fin n → Bool
  | x, [], y => x == y
  | x, z :: l, y => r x z && okPath r z l y

lemma reachable_of_okPath {n : ℕ} {K : SimpleGraph (Fin n)} {r : Fin n → Fin n → Bool}
    (h : ∀ x y, r x y = true → K.Adj x y) (l : List (Fin n)) :
    ∀ x y, okPath r x l y = true → K.Reachable x y := by
  induction l with
  | nil => intro x y hxy; rw [okPath, beq_iff_eq] at hxy; rw [hxy]
  | cons z l ih =>
    intro x y hxy
    rw [okPath, Bool.and_eq_true] at hxy
    exact (h _ _ hxy.1).reachable.trans (ih _ _ hxy.2)

/-- Every edge in the list has a detour in the second list. -/
def okDetours {n : ℕ} (l : List (Fin n × Fin n)) (d : List (List (Fin n))) : Bool :=
  (l.zip d).all fun p => okPath (fun x y => decide ((ofList l).Adj x y) &&
    !(decide (x = p.1.1 ∧ y = p.1.2 ∨ x = p.1.2 ∧ y = p.1.1))) p.1.1 p.2 p.1.2

lemma detour {n : ℕ} {l : List (Fin n × Fin n)} {d : List (List (Fin n))}
    (hl : d.length = l.length) (h : okDetours l d = true) (x y : Fin n)
    (hxy : (ofList l).Adj x y) : ((ofList l).deleteEdges {s(x, y)}).Reachable x y := by
  have main : ∀ x y, (x, y) ∈ l → ((ofList l).deleteEdges {s(x, y)}).Reachable x y := by
    intro x y hm
    obtain ⟨i, hi, hi'⟩ := List.getElem_of_mem hm
    have hz : ((x, y), d[i]'(by omega)) ∈ l.zip d := by
      rw [List.mem_iff_getElem]
      exact ⟨i, by simp; omega, by simp [hi']⟩
    have := List.all_eq_true.1 h _ hz
    refine reachable_of_okPath (fun a b hab => ?_) _ _ _ this
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
      decide_eq_false_iff_not] at hab
    rw [deleteEdges_adj]
    refine ⟨hab.1, fun h' => hab.2 ?_⟩
    simpa using h'
  rcases hxy.2 with h' | h'
  · exact main x y h'
  · rw [Sym2.eq_swap]; exact (main y x h').symm

lemma connected_of_paths {n : ℕ} [NeZero n] {l : List (Fin n × Fin n)}
    (p : Fin n → List (Fin n))
    (h : ∀ x, okPath (fun x y => decide ((ofList l).Adj x y)) 0 (p x) x = true) :
    (ofList l).Connected := by
  have h0 : ∀ x, (ofList l).Reachable 0 x := fun x =>
    reachable_of_okPath (fun _ _ h => of_decide_eq_true h) _ _ _ (h x)
  have : Nonempty (Fin n) := ⟨0⟩
  exact ⟨fun x y => (h0 x).symm.trans (h0 y)⟩

/-- Degree in a subgraph of a graph in which `x` has the three neighbours `a`, `b`, `c`. -/
lemma deg_three {V : Type*} {G R : SimpleGraph V} (hR : R ≤ G) {x a b c : V}
    (hN : ∀ z, G.Adj x z → z = a ∨ z = b ∨ z = c) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    {p q r : Bool} (hp : R.Adj x a ↔ p = true) (hq : R.Adj x b ↔ q = true)
    (hr : R.Adj x c ↔ r = true) : deg R x = p.toNat + q.toNat + r.toNat := by
  classical
  have : R.neighborSet x = ↑(({a, b, c} : Finset V).filter fun z => R.Adj x z) := by
    ext z
    simp only [mem_neighborSet, Finset.coe_filter, Finset.mem_insert, Finset.mem_singleton,
      Set.mem_ofPred_eq]
    exact ⟨fun h => ⟨hN z (hR h), h⟩, fun h => h.2⟩
  rw [deg, this, Set.ncard_coe_finset, Finset.card_filter,
    Finset.sum_insert (by simp [hab, hac]), Finset.sum_insert (by simp [hbc]),
    Finset.sum_singleton]
  simp only [hp, hq, hr]
  cases p <;> cases q <;> cases r <;> rfl

lemma ne_of_proper {V : Type*} {G : SimpleGraph V} {c : Sym2 V → Fin 3}
    (hc : ∀ x y z, G.Adj x y → G.Adj x z → y ≠ z → c s(x, y) ≠ c s(x, z)) (x y z : V)
    {e f : Sym2 V} (he : s(x, y) = e) (hf : s(x, z) = f) (hy : G.Adj x y) (hz : G.Adj x z)
    (hyz : y ≠ z) : c e ≠ c f := by
  subst he hf; exact hc x y z hy hz hyz

/-- Boolean form of `∀ x : Fin n, _`. -/
def allFin {n : ℕ} (f : Fin n → Bool) : Bool := decide (∀ x, f x = true)

/-- Boolean form of `∀ x : Bool, _`. -/
def allBool (f : Bool → Bool) : Bool := f false && f true

/-- Boolean form of `p → _`. -/
def imp (p : Prop) [Decidable p] (b : Bool) : Bool := if p then b else true

lemma allFin_iff {n : ℕ} {f : Fin n → Bool} : allFin f = true ↔ ∀ x, f x = true :=
  decide_eq_true_iff

lemma allBool_iff {f : Bool → Bool} : allBool f = true ↔ ∀ x, f x = true := by
  simp [allBool, Bool.forall_bool]

lemma imp_iff {p : Prop} [Decidable p] {b : Bool} : imp p b = true ↔ (p → b = true) := by
  by_cases h : p <;> simp [imp, h]

/-! #### The Petersen 4-pole -/

/-- The Petersen graph minus two adjacent vertices: an 8-cycle with two chords. -/
def p4Edges : List (Fin 8 × Fin 8) :=
  [(0, 1), (0, 7), (1, 2), (1, 5), (2, 3), (3, 4), (3, 7), (4, 5), (5, 6), (6, 7)]

/-- The Petersen graph minus two adjacent vertices. -/
def p4 : SimpleGraph (Fin 8) := ofList p4Edges

instance : DecidableRel p4.Adj := inferInstanceAs (DecidableRel (ofList p4Edges).Adj)

/-- The terminals: `0, 4` are the neighbours of one deleted vertex and `2, 6` of the other. -/
def p4t : Fin 4 → Fin 8 := ![0, 4, 2, 6]

lemma p4_colour_key :
    ∀ x0_1 : Fin 3, ∀ x0_7 : Fin 3, x0_1 ≠ x0_7 → ∀ x1_2 : Fin 3, x0_1 ≠ x1_2 → ∀ x1_5 : Fin 3,
    x0_1 ≠ x1_5 → x1_2 ≠ x1_5 → ∀ x2_3 : Fin 3, x1_2 ≠ x2_3 → ∀ x3_4 : Fin 3, x2_3 ≠ x3_4 →
    ∀ x3_7 : Fin 3, x0_7 ≠ x3_7 → x2_3 ≠ x3_7 → x3_4 ≠ x3_7 → ∀ x6_7 : Fin 3, x0_7 ≠ x6_7 →
    x3_7 ≠ x6_7 → ∀ x4_5 : Fin 3, x1_5 ≠ x4_5 → x3_4 ≠ x4_5 → ∀ x5_6 : Fin 3, x1_5 ≠ x5_6 →
    x6_7 ≠ x5_6 → x4_5 ≠ x5_6 → ∀ l0 : Fin 3, x0_1 ≠ l0 → x0_7 ≠ l0 → ∀ l1 : Fin 3, x3_4 ≠ l1 →
    x4_5 ≠ l1 → ∀ l2 : Fin 3, x1_2 ≠ l2 → x2_3 ≠ l2 → ∀ l3 : Fin 3, x5_6 ≠ l3 → x6_7 ≠ l3 →
    l0 = l1 ∧ l2 = l3 := by
  have h :
      (allFin fun x0_1 : Fin 3 => allFin fun x0_7 : Fin 3 => imp (x0_1 ≠ x0_7) <|
      allFin fun x1_2 : Fin 3 => imp (x0_1 ≠ x1_2) <| allFin fun x1_5 : Fin 3 =>
      imp (x0_1 ≠ x1_5) <| imp (x1_2 ≠ x1_5) <| allFin fun x2_3 : Fin 3 => imp (x1_2 ≠ x2_3) <|
      allFin fun x3_4 : Fin 3 => imp (x2_3 ≠ x3_4) <| allFin fun x3_7 : Fin 3 =>
      imp (x0_7 ≠ x3_7) <| imp (x2_3 ≠ x3_7) <| imp (x3_4 ≠ x3_7) <| allFin fun x6_7 : Fin 3 =>
      imp (x0_7 ≠ x6_7) <| imp (x3_7 ≠ x6_7) <| allFin fun x4_5 : Fin 3 => imp (x1_5 ≠ x4_5) <|
      imp (x3_4 ≠ x4_5) <| allFin fun x5_6 : Fin 3 => imp (x1_5 ≠ x5_6) <| imp (x6_7 ≠ x5_6) <|
      imp (x4_5 ≠ x5_6) <| allFin fun l0 : Fin 3 => imp (x0_1 ≠ l0) <| imp (x0_7 ≠ l0) <|
      allFin fun l1 : Fin 3 => imp (x3_4 ≠ l1) <| imp (x4_5 ≠ l1) <| allFin fun l2 : Fin 3 =>
      imp (x1_2 ≠ l2) <| imp (x2_3 ≠ l2) <| allFin fun l3 : Fin 3 => imp (x5_6 ≠ l3) <|
      imp (x6_7 ≠ l3) <|
      decide (l0 = l1 ∧ l2 = l3)) = true := by
    decide +kernel
  simpa only [allFin_iff, allBool_iff, imp_iff, decide_eq_true_eq] using h

lemma p4_forces (c : Sym2 (Fin 8) → Fin 3) (l : Fin 4 → Fin 3)
    (hc : ∀ w y z, p4.Adj w y → p4.Adj w z → y ≠ z → c s(w, y) ≠ c s(w, z))
    (hl : ∀ i y, p4.Adj (p4t i) y → c s(p4t i, y) ≠ l i) (i : Fin 4) : l (mate i) = l i := by
  have H := fun x y z {e f} => ne_of_proper hc x y z (e := e) (f := f)
  have K : ∀ i y {e}, s(p4t i, y) = e → p4.Adj (p4t i) y → c e ≠ l i := by
    rintro i y _ rfl h; exact hl i y h
  have := p4_colour_key
    _ _ (H 0 1 7 rfl rfl (by decide) (by decide) (by decide)) _
    (H 1 0 2 Sym2.eq_swap rfl (by decide) (by decide) (by decide)) _
    (H 1 0 5 Sym2.eq_swap rfl (by decide) (by decide) (by decide))
    (H 1 2 5 rfl rfl (by decide) (by decide) (by decide)) _
    (H 2 1 3 Sym2.eq_swap rfl (by decide) (by decide) (by decide)) _
    (H 3 2 4 Sym2.eq_swap rfl (by decide) (by decide) (by decide)) _
    (H 7 0 3 Sym2.eq_swap Sym2.eq_swap (by decide) (by decide) (by decide))
    (H 3 2 7 Sym2.eq_swap rfl (by decide) (by decide) (by decide))
    (H 3 4 7 rfl rfl (by decide) (by decide) (by decide)) _
    (H 7 0 6 Sym2.eq_swap Sym2.eq_swap (by decide) (by decide) (by decide))
    (H 7 3 6 Sym2.eq_swap Sym2.eq_swap (by decide) (by decide) (by decide)) _
    (H 5 1 4 Sym2.eq_swap Sym2.eq_swap (by decide) (by decide) (by decide))
    (H 4 3 5 Sym2.eq_swap rfl (by decide) (by decide) (by decide)) _
    (H 5 1 6 Sym2.eq_swap rfl (by decide) (by decide) (by decide))
    (H 6 7 5 rfl Sym2.eq_swap (by decide) (by decide) (by decide))
    (H 5 4 6 Sym2.eq_swap rfl (by decide) (by decide) (by decide)) _ (K 0 1 rfl (by decide))
    (K 0 7 rfl (by decide)) _ (K 1 3 Sym2.eq_swap (by decide)) (K 1 5 rfl (by decide)) _
    (K 2 1 Sym2.eq_swap (by decide)) (K 2 3 rfl (by decide)) _ (K 3 5 Sym2.eq_swap (by decide))
    (K 3 7 rfl (by decide))
  fin_cases i
  · exact this.1.symm
  · exact this.1
  · exact this.2.symm
  · exact this.2

theorem p4_isSnarkPole : IsSnarkPole p4 p4t where
  inj := by decide
  finite w := Set.toFinite _
  deg_term i := by rw [deg_eq_card]; revert i; decide +kernel
  deg_inner w := by rw [deg_eq_card]; revert w; decide +kernel
  connected := connected_of_paths
    ![[], [1], [1, 2], [7, 3], [1, 5, 4], [1, 5], [7, 6], [7]] (by decide +kernel)
  bridgeless w z h := detour (d :=
    [[7, 3, 2, 1], [1, 2, 3, 7], [0, 7, 3, 2], [0, 7, 6, 5], [1, 0, 7, 3], [2, 1, 5, 4],
    [2, 1, 0, 7], [3, 2, 1, 5], [1, 0, 7, 6], [5, 1, 0, 7]])
    (by decide) (by decide +kernel) w z h
  triangle_free := by decide +kernel
  forces := p4_forces

/-- Sixteen subgraphs of the pole, with their degrees. -/
def p4Wit : List (List (Fin 8 × Fin 8) × (Fin 8 → ℕ)) :=
  [([(0, 1), (0, 7), (2, 3), (3, 4), (3, 7)],
      ![2, 1, 1, 3, 1, 0, 0, 2]),
    ([(0, 1), (0, 7), (1, 5), (2, 3), (3, 4), (3, 7)],
      ![2, 2, 1, 3, 1, 1, 0, 2]),
    ([(0, 1), (0, 7), (1, 2), (1, 5), (4, 5)],
      ![2, 3, 1, 0, 1, 2, 0, 1]),
    ([(0, 1), (1, 2), (1, 5), (3, 4), (4, 5)],
      ![1, 3, 1, 1, 2, 2, 0, 0]),
    ([(0, 7), (2, 3), (3, 4), (4, 5)],
      ![1, 0, 1, 2, 2, 1, 0, 1]),
    ([(0, 7), (2, 3), (3, 4), (3, 7), (4, 5)],
      ![1, 0, 1, 3, 2, 1, 0, 2]),
    ([(0, 1), (1, 2), (2, 3), (5, 6)],
      ![1, 2, 2, 1, 0, 1, 1, 0]),
    ([(0, 1), (0, 7), (1, 5), (4, 5), (5, 6)],
      ![2, 2, 0, 0, 1, 3, 1, 1]),
    ([(0, 1), (3, 4), (4, 5), (5, 6)],
      ![1, 1, 0, 1, 2, 2, 1, 0]),
    ([(0, 1), (1, 5), (3, 4), (4, 5), (5, 6)],
      ![1, 2, 0, 1, 2, 3, 1, 0]),
    ([(0, 1), (0, 7), (1, 5), (3, 7), (4, 5), (5, 6)],
      ![2, 2, 0, 1, 1, 3, 1, 2]),
    ([(1, 2), (1, 5), (2, 3), (3, 7), (4, 5), (5, 6)],
      ![0, 2, 2, 2, 1, 3, 1, 1]),
    ([(0, 1), (0, 7), (3, 4), (3, 7), (6, 7)],
      ![2, 1, 0, 2, 1, 0, 1, 3]),
    ([(0, 7), (3, 4), (3, 7), (4, 5), (6, 7)],
      ![1, 0, 0, 2, 2, 1, 1, 3]),
    ([(0, 7), (2, 3), (5, 6), (6, 7)],
      ![1, 0, 1, 1, 0, 1, 2, 2]),
    ([(1, 5), (2, 3), (3, 4), (3, 7), (5, 6), (6, 7)],
      ![0, 1, 1, 3, 1, 2, 2, 2])]

/-- The contribution of the four links. -/
def p4Link (b c : Bool) : Fin 8 → ℕ := ![b.toNat, 0, c.toNat, 0, b.toNat, 0, c.toNat, 0]

lemma p4Wit_deg : ∀ p ∈ p4Wit, (∀ e ∈ p.1, e ∈ p4Edges) ∧
    ∀ w, (Finset.univ.filter fun y => (ofList p.1).Adj w y).card = p.2 w := by
  decide +kernel

lemma p4Wit_cover : ∀ b c : Bool, ∀ x y : Fin 4, x ≠ y →
    (b = true → 1 ≤ x.val ∧ 1 ≤ y.val) → (b = false → x.val ≤ 2 ∧ y.val ≤ 2) →
    ∀ z u : Fin 4, z ≠ u →
    (c = true → 1 ≤ z.val ∧ 1 ≤ u.val) → (c = false → z.val ≤ 2 ∧ u.val ≤ 2) →
    ∃ p ∈ p4Wit, (∀ e ∈ p4Edges, p.2 e.1 + p4Link b c e.1 ≠ p.2 e.2 + p4Link b c e.2) ∧
      p.2 0 + p4Link b c 0 ≠ x.val ∧ p.2 4 + p4Link b c 4 ≠ y.val ∧
      p.2 2 + p4Link b c 2 ≠ z.val ∧ p.2 6 + p4Link b c 6 ≠ u.val := by
  have h : (allBool fun b => allBool fun c => allFin fun x : Fin 4 => allFin fun y : Fin 4 =>
      imp (x ≠ y) <| imp (b = true → 1 ≤ x.val ∧ 1 ≤ y.val) <|
      imp (b = false → x.val ≤ 2 ∧ y.val ≤ 2) <|
      allFin fun z : Fin 4 => allFin fun u : Fin 4 =>
      imp (z ≠ u) <| imp (c = true → 1 ≤ z.val ∧ 1 ≤ u.val) <|
      imp (c = false → z.val ≤ 2 ∧ u.val ≤ 2) <| decide (∃ p ∈ p4Wit,
        (∀ e ∈ p4Edges, p.2 e.1 + p4Link b c e.1 ≠ p.2 e.2 + p4Link b c e.2) ∧
        p.2 0 + p4Link b c 0 ≠ x.val ∧ p.2 4 + p4Link b c 4 ≠ y.val ∧
        p.2 2 + p4Link b c 2 ≠ z.val ∧ p.2 6 + p4Link b c 6 ≠ u.val)) = true := by
    decide +kernel
  simpa only [allFin_iff, allBool_iff, imp_iff, decide_eq_true_eq] using h

/-- **The Petersen 4-pole absorbs every pair of good edge states.** -/
theorem p4_absorbs : Absorbs p4 p4t := by
  classical
  intro r x hr hx h1 h0
  have hb : ∀ i, x i < 4 := fun i => by
    by_cases h : r i
    · have := (h1 i h).2; omega
    · have := h0 i h; omega
  have r1 : r 1 ↔ r 0 := hr 0
  have r3 : r 3 ↔ r 2 := hr 2
  obtain ⟨p, hp, hE, k0, k1, k2, k3⟩ := p4Wit_cover (decide (r 0)) (decide (r 2))
    ⟨x 0, hb 0⟩ ⟨x 1, hb 1⟩ (fun h => hx 0 (congrArg Fin.val h).symm)
    (fun h => ⟨(h1 0 (of_decide_eq_true h)).1, (h1 1 (r1.2 (of_decide_eq_true h))).1⟩)
    (fun h => ⟨h0 0 (of_decide_eq_false h), h0 1 fun h' => of_decide_eq_false h (r1.1 h')⟩)
    ⟨x 2, hb 2⟩ ⟨x 3, hb 3⟩ (fun h => hx 2 (congrArg Fin.val h).symm)
    (fun h => ⟨(h1 2 (of_decide_eq_true h)).1, (h1 3 (r3.2 (of_decide_eq_true h))).1⟩)
    (fun h => ⟨h0 2 (of_decide_eq_false h), h0 3 fun h' => of_decide_eq_false h (r3.1 h')⟩)
  obtain ⟨hsub, hdeg⟩ := p4Wit_deg p hp
  have key : ∀ w, poleDeg (ofList p.1) p4t r w
      = p.2 w + p4Link (decide (r 0)) (decide (r 2)) w := by
    intro w
    rw [poleDeg, deg_eq_card, hdeg]
    congr 1
    fin_cases w <;> by_cases a : r 0 <;> by_cases b : r 2 <;>
      simp [p4t, p4Link, Fin.exists_fin_succ, r1, r3, a, b]
  have hE' : ∀ w z, (w, z) ∈ p4Edges →
      poleDeg (ofList p.1) p4t r w ≠ poleDeg (ofList p.1) p4t r z := by
    intro w z h; rw [key, key]; exact hE _ h
  refine ⟨ofList p.1, ?_, ?_, ?_⟩
  · rintro w z ⟨hne, h⟩
    exact ⟨hne, h.imp (hsub _) (hsub _)⟩
  · rintro w z ⟨-, h | h⟩
    · exact hE' w z h
    · exact (hE' z w h).symm
  · intro i
    rw [key]
    fin_cases i
    · exact k0
    · exact k1
    · exact k2
    · exact k3

/-! #### The Petersen graph -/

/-- The edges of the Petersen graph `GP(5, 2)`. -/
def petersenEdges : List (Fin 10 × Fin 10) :=
  [(0, 1), (0, 4), (0, 5), (1, 2), (1, 6), (2, 3), (2, 7), (3, 4), (3, 8), (4, 9), (5, 7),
  (5, 8), (6, 8), (6, 9), (7, 9)]

/-- The Petersen graph. -/
def petersen : SimpleGraph (Fin 10) := ofList petersenEdges

instance : DecidableRel petersen.Adj := inferInstanceAs (DecidableRel (ofList petersenEdges).Adj)

lemma petersen_colour_key :
    ∀ x0_1 : Fin 3, ∀ x0_4 : Fin 3, x0_1 ≠ x0_4 → ∀ x0_5 : Fin 3, x0_1 ≠ x0_5 → x0_4 ≠ x0_5 →
    ∀ x1_2 : Fin 3, x0_1 ≠ x1_2 → ∀ x1_6 : Fin 3, x0_1 ≠ x1_6 → x1_2 ≠ x1_6 → ∀ x2_3 : Fin 3,
    x1_2 ≠ x2_3 → ∀ x2_7 : Fin 3, x1_2 ≠ x2_7 → x2_3 ≠ x2_7 → ∀ x3_4 : Fin 3, x0_4 ≠ x3_4 →
    x2_3 ≠ x3_4 → ∀ x3_8 : Fin 3, x2_3 ≠ x3_8 → x3_4 ≠ x3_8 → ∀ x4_9 : Fin 3, x0_4 ≠ x4_9 →
    x3_4 ≠ x4_9 → ∀ x5_7 : Fin 3, x0_5 ≠ x5_7 → x2_7 ≠ x5_7 → ∀ x5_8 : Fin 3, x0_5 ≠ x5_8 →
    x3_8 ≠ x5_8 → x5_7 ≠ x5_8 → ∀ x7_9 : Fin 3, x2_7 ≠ x7_9 → x4_9 ≠ x7_9 → x5_7 ≠ x7_9 →
    ∀ x6_8 : Fin 3, x1_6 ≠ x6_8 → x3_8 ≠ x6_8 → x5_8 ≠ x6_8 → ∀ x6_9 : Fin 3, x1_6 ≠ x6_9 →
    x4_9 ≠ x6_9 → x7_9 ≠ x6_9 → x6_8 ≠ x6_9 →
    False := by
  have h :
      (allFin fun x0_1 : Fin 3 => allFin fun x0_4 : Fin 3 => imp (x0_1 ≠ x0_4) <|
      allFin fun x0_5 : Fin 3 => imp (x0_1 ≠ x0_5) <| imp (x0_4 ≠ x0_5) <|
      allFin fun x1_2 : Fin 3 => imp (x0_1 ≠ x1_2) <| allFin fun x1_6 : Fin 3 =>
      imp (x0_1 ≠ x1_6) <| imp (x1_2 ≠ x1_6) <| allFin fun x2_3 : Fin 3 => imp (x1_2 ≠ x2_3) <|
      allFin fun x2_7 : Fin 3 => imp (x1_2 ≠ x2_7) <| imp (x2_3 ≠ x2_7) <|
      allFin fun x3_4 : Fin 3 => imp (x0_4 ≠ x3_4) <| imp (x2_3 ≠ x3_4) <|
      allFin fun x3_8 : Fin 3 => imp (x2_3 ≠ x3_8) <| imp (x3_4 ≠ x3_8) <|
      allFin fun x4_9 : Fin 3 => imp (x0_4 ≠ x4_9) <| imp (x3_4 ≠ x4_9) <|
      allFin fun x5_7 : Fin 3 => imp (x0_5 ≠ x5_7) <| imp (x2_7 ≠ x5_7) <|
      allFin fun x5_8 : Fin 3 => imp (x0_5 ≠ x5_8) <| imp (x3_8 ≠ x5_8) <| imp (x5_7 ≠ x5_8) <|
      allFin fun x7_9 : Fin 3 => imp (x2_7 ≠ x7_9) <| imp (x4_9 ≠ x7_9) <| imp (x5_7 ≠ x7_9) <|
      allFin fun x6_8 : Fin 3 => imp (x1_6 ≠ x6_8) <| imp (x3_8 ≠ x6_8) <| imp (x5_8 ≠ x6_8) <|
      allFin fun x6_9 : Fin 3 => imp (x1_6 ≠ x6_9) <| imp (x4_9 ≠ x6_9) <| imp (x7_9 ≠ x6_9) <|
      imp (x6_8 ≠ x6_9) <|
      decide (False)) = true := by
    decide +kernel
  simpa only [allFin_iff, allBool_iff, imp_iff, decide_eq_true_eq] using h

lemma petersen_not_colorable : ¬ ThreeEdgeColorable petersen := by
  rintro ⟨c, hc⟩
  have H := fun x y z {e f} => ne_of_proper hc x y z (e := e) (f := f)
  exact petersen_colour_key
    _ _ (H 0 1 4 rfl rfl (by decide) (by decide) (by decide)) _
    (H 0 1 5 rfl rfl (by decide) (by decide) (by decide))
    (H 0 4 5 rfl rfl (by decide) (by decide) (by decide)) _
    (H 1 0 2 Sym2.eq_swap rfl (by decide) (by decide) (by decide)) _
    (H 1 0 6 Sym2.eq_swap rfl (by decide) (by decide) (by decide))
    (H 1 2 6 rfl rfl (by decide) (by decide) (by decide)) _
    (H 2 1 3 Sym2.eq_swap rfl (by decide) (by decide) (by decide)) _
    (H 2 1 7 Sym2.eq_swap rfl (by decide) (by decide) (by decide))
    (H 2 3 7 rfl rfl (by decide) (by decide) (by decide)) _
    (H 4 0 3 Sym2.eq_swap Sym2.eq_swap (by decide) (by decide) (by decide))
    (H 3 2 4 Sym2.eq_swap rfl (by decide) (by decide) (by decide)) _
    (H 3 2 8 Sym2.eq_swap rfl (by decide) (by decide) (by decide))
    (H 3 4 8 rfl rfl (by decide) (by decide) (by decide)) _
    (H 4 0 9 Sym2.eq_swap rfl (by decide) (by decide) (by decide))
    (H 4 3 9 Sym2.eq_swap rfl (by decide) (by decide) (by decide)) _
    (H 5 0 7 Sym2.eq_swap rfl (by decide) (by decide) (by decide))
    (H 7 2 5 Sym2.eq_swap Sym2.eq_swap (by decide) (by decide) (by decide)) _
    (H 5 0 8 Sym2.eq_swap rfl (by decide) (by decide) (by decide))
    (H 8 3 5 Sym2.eq_swap Sym2.eq_swap (by decide) (by decide) (by decide))
    (H 5 7 8 rfl rfl (by decide) (by decide) (by decide)) _
    (H 7 2 9 Sym2.eq_swap rfl (by decide) (by decide) (by decide))
    (H 9 4 7 Sym2.eq_swap Sym2.eq_swap (by decide) (by decide) (by decide))
    (H 7 5 9 Sym2.eq_swap rfl (by decide) (by decide) (by decide)) _
    (H 6 1 8 Sym2.eq_swap rfl (by decide) (by decide) (by decide))
    (H 8 3 6 Sym2.eq_swap Sym2.eq_swap (by decide) (by decide) (by decide))
    (H 8 5 6 Sym2.eq_swap Sym2.eq_swap (by decide) (by decide) (by decide)) _
    (H 6 1 9 Sym2.eq_swap rfl (by decide) (by decide) (by decide))
    (H 9 4 6 Sym2.eq_swap Sym2.eq_swap (by decide) (by decide) (by decide))
    (H 9 7 6 Sym2.eq_swap Sym2.eq_swap (by decide) (by decide) (by decide))
    (H 6 8 9 rfl rfl (by decide) (by decide) (by decide))

theorem petersen_isSnark : IsSnark petersen where
  connected := connected_of_paths
    ![[], [1], [1, 2], [4, 3], [4], [5], [1, 6], [5, 7], [5, 8], [4, 9]]
    (by decide +kernel)
  cubic x := by
    have : ∀ x, (Finset.univ.filter fun y => petersen.Adj x y).card = 3 := by decide +kernel
    exact (deg_eq_card petersen x).trans (this x)
  bridgeless := bridgeless_iff.2 fun x y h => detour (d :=
    [[4, 3, 2, 1], [1, 2, 3, 4], [1, 2, 7, 5], [0, 4, 3, 2], [2, 3, 8, 6], [1, 0, 4, 3],
    [1, 0, 5, 7], [2, 1, 0, 4], [4, 0, 5, 8], [0, 1, 6, 9], [0, 1, 2, 7], [7, 2, 3, 8],
    [1, 2, 3, 8], [1, 0, 4, 9], [5, 0, 4, 9]])
    (by decide) (by decide +kernel) x y h
  not_colorable := petersen_not_colorable

lemma petersen_girth : 4 ≤ petersen.egirth := four_le_egirth_iff.2 (by decide +kernel)

lemma petersen_splits : ∃ R, Splits petersen R := by
  refine ⟨ofList
    [(0, 1), (0, 4), (0, 5), (1, 6), (3, 4), (5, 7)], ?_, ?_⟩
  · intro x y; revert x y; decide +kernel
  · intro x y; rw [deg_eq_card, deg_eq_card]; revert x y; decide +kernel

/-- `p4` with its terminals really is the Petersen graph minus two adjacent vertices. -/
theorem p4_eq_petersen_minus_edge : ∃ (f : Fin 8 → Fin 10) (x y : Fin 10),
    Function.Injective f ∧ petersen.Adj x y ∧ (∀ w, f w ≠ x ∧ f w ≠ y) ∧
    (∀ w z, petersen.Adj (f w) (f z) ↔ p4.Adj w z) ∧
    (∀ w, petersen.Adj x (f w) ↔ w = p4t 0 ∨ w = p4t 1) ∧
    (∀ w, petersen.Adj y (f w) ↔ w = p4t 2 ∨ w = p4t 3) := by
  refine ⟨![0, 4, 9, 7, 2, 3, 8, 5], 1, 6, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

/-! ### Main results -/

/-- The conclusion of the conjecture for a triangle-free snark `G`. -/
structure GoodSnark {V : Type u} (G : SimpleGraph V) : Prop where
  snark : IsSnark G
  girth : 4 ≤ G.egirth
  chi : chiIrr G = 2

/-- Isaacs' dot product of `G` with the Petersen graph along the edges `s 0 s 1` and `s 2 s 3`. -/
def dotPetersen {V : Type u} (G : SimpleGraph V) (s : Fin 4 → V) : SimpleGraph (V ⊕ Fin 8) :=
  splice G p4 s p4t

/-- **Dot products with the Petersen graph preserve `χ'_irr = 2`**, for every cubic graph `G` and
every choice of two disjoint edges. Neither the girth nor the snark property is needed. -/
theorem chiIrr_dotPetersen {V : Type u} {G : SimpleGraph V} (hG : IsCubic G) (h : chiIrr G = 2)
    {s : Fin 4 → V} (hs : Function.Injective s) (hadj : ∀ i, G.Adj (s i) (s (mate i))) :
    chiIrr (dotPetersen G s) = 2 := by
  have : Nonempty V := ⟨s 0⟩
  have hc := isCubic_splice hG hs hadj p4_isSnarkPole
  rw [chiIrr_eq_two_iff hG, liColorable_two_iff hG] at h
  exact (chiIrr_eq_two_iff hc).2 ((liColorable_two_iff hc).2
    (splits_splice hG p4_isSnarkPole.finite hs p4_isSnarkPole.inj hadj p4_absorbs h))

/-- **Closure theorem.** If `G` is a snark of girth at least 4 with `χ'_irr(G) = 2`, then so is
every dot product of `G` with the Petersen graph. -/
theorem GoodSnark.dotPetersen {V : Type u} {G : SimpleGraph V} (hG : GoodSnark G)
    {s : Fin 4 → V} (hs : Function.Injective s) (hadj : ∀ i, G.Adj (s i) (s (mate i))) :
    GoodSnark (dotPetersen G s) where
  snark := isSnark_splice hG.snark hs hadj p4_isSnarkPole
  girth := four_le_egirth_iff.2
    (triangle_free_splice hs p4_isSnarkPole (four_le_egirth_iff.1 hG.girth))
  chi := chiIrr_dotPetersen hG.snark.cubic hG.chi hs hadj

/-- Contrapositive form: if a dot product of a cubic graph `G` with the Petersen graph violates
`χ'_irr = 2`, then `G` already does. Nothing is claimed here about `G` being a snark or about its
girth, so this alone does not say that such a product is never a minimal counterexample; see
`counterexample_descends_in_class`. -/
theorem counterexample_descends {V : Type u} {G : SimpleGraph V} (hG : IsCubic G)
    {s : Fin 4 → V} (hs : Function.Injective s) (hadj : ∀ i, G.Adj (s i) (s (mate i)))
    (h : chiIrr (PmS01Fix.dotPetersen G s) ≠ 2) : chiIrr G ≠ 2 :=
  fun h' => h (chiIrr_dotPetersen hG h' hs hadj)

/-- If `G` is itself a snark of girth at least 4 and its dot product with the Petersen graph
violates `χ'_irr = 2`, then `G` is already a counterexample to the conjecture. (The product has the
vertex set `V ⊕ Fin 8`, so for finite `G` it has eight more vertices than `G`; that remark is not
part of the statement.) -/
theorem counterexample_descends_in_class {V : Type u} {G : SimpleGraph V} (hG : IsSnark G)
    (hg : 4 ≤ G.egirth) {s : Fin 4 → V} (hs : Function.Injective s)
    (hadj : ∀ i, G.Adj (s i) (s (mate i))) (h : chiIrr (PmS01Fix.dotPetersen G s) ≠ 2) :
    IsSnark G ∧ 4 ≤ G.egirth ∧ chiIrr G ≠ 2 :=
  ⟨hG, hg, counterexample_descends hG.cubic hs hadj h⟩

theorem petersen_good : GoodSnark petersen where
  snark := petersen_isSnark
  girth := petersen_girth
  chi := (chiIrr_eq_two_iff petersen_isSnark.cubic).2
    ((liColorable_two_iff petersen_isSnark.cubic).2 petersen_splits)

/-- The graphs obtained from the Petersen graph by iterated dot products with the Petersen graph,
along arbitrary pairs of disjoint edges. -/
inductive PetersenDot : (V : Type) → SimpleGraph V → Prop
  | petersen : PetersenDot (Fin 10) petersen
  | dot {V : Type} {G : SimpleGraph V} (s : Fin 4 → V) (hs : Function.Injective s)
      (hadj : ∀ i, G.Adj (s i) (s (mate i))) (h : PetersenDot V G) :
      PetersenDot (V ⊕ Fin 8) (dotPetersen G s)

/-- **Every iterated Petersen dot product satisfies the conjecture.** -/
theorem PetersenDot.good {V : Type} {G : SimpleGraph V} (h : PetersenDot V G) : GoodSnark G := by
  induction h with
  | petersen => exact petersen_good
  | dot s hs hadj _ ih => exact ih.dotPetersen hs hadj

/-- A nonempty triangle-free cubic graph has two disjoint edges. -/
lemma exists_disjoint_edges {V : Type u} [Nonempty V] {G : SimpleGraph V} (hG : IsCubic G)
    (hg : 4 ≤ G.egirth) :
    ∃ s : Fin 4 → V, Function.Injective s ∧ ∀ i, G.Adj (s i) (s (mate i)) := by
  obtain ⟨v⟩ := ‹Nonempty V›
  have h1 : ∀ x, 1 < (G.neighborSet x).ncard := fun x => by rw [hG x]; decide
  obtain ⟨y, x, hy, hx, hyx⟩ := (Set.one_lt_ncard_iff (finite_nbr hG v)).1 (h1 v)
  obtain ⟨w, hw, hwv⟩ := Set.exists_ne_of_one_lt_ncard (h1 x) v
  rw [mem_neighborSet] at hy hx hw
  have hyw : y ≠ w := by
    rintro rfl; exact four_le_egirth_iff.1 hg v x y hx hw hy.symm
  have n1 : v ≠ y := G.ne_of_adj hy
  have n2 : v ≠ x := G.ne_of_adj hx
  have n3 : x ≠ w := G.ne_of_adj hw
  refine ⟨![v, y, x, w], ?_, ?_⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;> first
      | rfl
      | exact absurd hij n1
      | exact absurd hij n2
      | exact absurd hij n3
      | exact absurd hij hyx
      | exact absurd hij hyw
      | exact absurd hij hwv
      | exact absurd hij.symm n1
      | exact absurd hij.symm n2
      | exact absurd hij.symm n3
      | exact absurd hij.symm hyx
      | exact absurd hij.symm hyw
      | exact absurd hij.symm hwv
  · intro i
    fin_cases i
    · exact hy
    · exact hy.symm
    · exact hw
    · exact hw.symm

/-- For every `n` there is such a snark with `10 + 8 n` vertices, so `PetersenDot` is an infinite
class. (These orders already occur in arXiv:2612.37965, through the two Blanuša families.) -/
theorem exists_good_snark (n : ℕ) : ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V),
    PetersenDot V G ∧ GoodSnark G ∧ Fintype.card V = 10 + 8 * n := by
  induction n with
  | zero => exact ⟨Fin 10, inferInstance, petersen, .petersen, petersen_good, by simp⟩
  | succ n ih =>
    obtain ⟨V, _, G, hG, hgood, hcard⟩ := ih
    have := hgood.snark.connected.nonempty
    obtain ⟨s, hs, hadj⟩ := exists_disjoint_edges hgood.snark.cubic hgood.girth
    refine ⟨V ⊕ Fin 8, inferInstance, _, .dot s hs hadj hG, hgood.dotPetersen hs hadj, ?_⟩
    rw [Fintype.card_sum, hcard, Fintype.card_fin]; ring

/-! ### The hypotheses "connected" and "bridgeless" cannot be dropped -/

/-- A triangle-free cubic graph of order 10 without a locally irregular 2-colouring. -/
def o10Edges : List (Fin 10 × Fin 10) :=
  [(0, 1), (0, 2), (0, 3), (1, 4), (1, 5), (2, 4), (2, 6), (3, 5), (3, 7), (4, 8), (5, 9),
  (6, 7), (6, 8), (7, 9), (8, 9)]

/-- The obstruction of order 10. -/
def o10 : SimpleGraph (Fin 10) := ofList o10Edges

instance : DecidableRel o10.Adj := inferInstanceAs (DecidableRel (ofList o10Edges).Adj)

lemma o10_key :
    ∀ x0_1 : Bool, ∀ x0_2 : Bool, ∀ x0_3 : Bool, ∀ x1_4 : Bool, ∀ x1_5 : Bool,
    x0_1.toNat + x0_2.toNat + x0_3.toNat ≠ x0_1.toNat + x1_4.toNat + x1_5.toNat → ∀ x2_4 : Bool,
    ∀ x2_6 : Bool, x0_1.toNat + x0_2.toNat + x0_3.toNat ≠ x0_2.toNat + x2_4.toNat + x2_6.toNat →
    ∀ x4_8 : Bool, x0_1.toNat + x1_4.toNat + x1_5.toNat ≠ x1_4.toNat + x2_4.toNat + x4_8.toNat →
    x0_2.toNat + x2_4.toNat + x2_6.toNat ≠ x1_4.toNat + x2_4.toNat + x4_8.toNat → ∀ x3_5 : Bool,
    ∀ x3_7 : Bool, x0_1.toNat + x0_2.toNat + x0_3.toNat ≠ x0_3.toNat + x3_5.toNat + x3_7.toNat →
    ∀ x5_9 : Bool, x0_1.toNat + x1_4.toNat + x1_5.toNat ≠ x1_5.toNat + x3_5.toNat + x5_9.toNat →
    x0_3.toNat + x3_5.toNat + x3_7.toNat ≠ x1_5.toNat + x3_5.toNat + x5_9.toNat → ∀ x6_7 : Bool,
    ∀ x6_8 : Bool, x0_2.toNat + x2_4.toNat + x2_6.toNat ≠ x2_6.toNat + x6_7.toNat + x6_8.toNat →
    ∀ x7_9 : Bool, x0_3.toNat + x3_5.toNat + x3_7.toNat ≠ x3_7.toNat + x6_7.toNat + x7_9.toNat →
    x2_6.toNat + x6_7.toNat + x6_8.toNat ≠ x3_7.toNat + x6_7.toNat + x7_9.toNat → ∀ x8_9 : Bool,
    x1_4.toNat + x2_4.toNat + x4_8.toNat ≠ x4_8.toNat + x6_8.toNat + x8_9.toNat →
    x2_6.toNat + x6_7.toNat + x6_8.toNat ≠ x4_8.toNat + x6_8.toNat + x8_9.toNat →
    x1_5.toNat + x3_5.toNat + x5_9.toNat ≠ x5_9.toNat + x7_9.toNat + x8_9.toNat →
    x3_7.toNat + x6_7.toNat + x7_9.toNat ≠ x5_9.toNat + x7_9.toNat + x8_9.toNat →
    x4_8.toNat + x6_8.toNat + x8_9.toNat ≠ x5_9.toNat + x7_9.toNat + x8_9.toNat →
    False := by
  have h :
      (allBool fun x0_1 : Bool => allBool fun x0_2 : Bool => allBool fun x0_3 : Bool =>
      allBool fun x1_4 : Bool => allBool fun x1_5 : Bool =>
      imp (x0_1.toNat + x0_2.toNat + x0_3.toNat ≠ x0_1.toNat + x1_4.toNat + x1_5.toNat) <|
      allBool fun x2_4 : Bool => allBool fun x2_6 : Bool =>
      imp (x0_1.toNat + x0_2.toNat + x0_3.toNat ≠ x0_2.toNat + x2_4.toNat + x2_6.toNat) <|
      allBool fun x4_8 : Bool =>
      imp (x0_1.toNat + x1_4.toNat + x1_5.toNat ≠ x1_4.toNat + x2_4.toNat + x4_8.toNat) <|
      imp (x0_2.toNat + x2_4.toNat + x2_6.toNat ≠ x1_4.toNat + x2_4.toNat + x4_8.toNat) <|
      allBool fun x3_5 : Bool => allBool fun x3_7 : Bool =>
      imp (x0_1.toNat + x0_2.toNat + x0_3.toNat ≠ x0_3.toNat + x3_5.toNat + x3_7.toNat) <|
      allBool fun x5_9 : Bool =>
      imp (x0_1.toNat + x1_4.toNat + x1_5.toNat ≠ x1_5.toNat + x3_5.toNat + x5_9.toNat) <|
      imp (x0_3.toNat + x3_5.toNat + x3_7.toNat ≠ x1_5.toNat + x3_5.toNat + x5_9.toNat) <|
      allBool fun x6_7 : Bool => allBool fun x6_8 : Bool =>
      imp (x0_2.toNat + x2_4.toNat + x2_6.toNat ≠ x2_6.toNat + x6_7.toNat + x6_8.toNat) <|
      allBool fun x7_9 : Bool =>
      imp (x0_3.toNat + x3_5.toNat + x3_7.toNat ≠ x3_7.toNat + x6_7.toNat + x7_9.toNat) <|
      imp (x2_6.toNat + x6_7.toNat + x6_8.toNat ≠ x3_7.toNat + x6_7.toNat + x7_9.toNat) <|
      allBool fun x8_9 : Bool =>
      imp (x1_4.toNat + x2_4.toNat + x4_8.toNat ≠ x4_8.toNat + x6_8.toNat + x8_9.toNat) <|
      imp (x2_6.toNat + x6_7.toNat + x6_8.toNat ≠ x4_8.toNat + x6_8.toNat + x8_9.toNat) <|
      imp (x1_5.toNat + x3_5.toNat + x5_9.toNat ≠ x5_9.toNat + x7_9.toNat + x8_9.toNat) <|
      imp (x3_7.toNat + x6_7.toNat + x7_9.toNat ≠ x5_9.toNat + x7_9.toNat + x8_9.toNat) <|
      imp (x4_8.toNat + x6_8.toNat + x8_9.toNat ≠ x5_9.toNat + x7_9.toNat + x8_9.toNat) <|
      decide (False)) = true := by
    decide +kernel
  simpa only [allFin_iff, allBool_iff, imp_iff, decide_eq_true_eq] using h

theorem o10_not_splits : ¬ ∃ R, Splits o10 R := by
  classical
  rintro ⟨R, hR, hd⟩
  let b : Fin 10 → Fin 10 → Bool := fun i j => decide (R.Adj i j)
  have d0 : deg R 0 = (b 0 1).toNat + (b 0 2).toNat + (b 0 3).toNat :=
    deg_three hR (a := 1) (b := 2) (c := 3) (by decide +kernel) (by decide)
      (by decide) (by decide)
      decide_eq_true_iff.symm decide_eq_true_iff.symm decide_eq_true_iff.symm
  have d1 : deg R 1 = (b 0 1).toNat + (b 1 4).toNat + (b 1 5).toNat :=
    deg_three hR (a := 0) (b := 4) (c := 5) (by decide +kernel) (by decide)
      (by decide) (by decide)
      ((R.adj_comm _ _).trans decide_eq_true_iff.symm) decide_eq_true_iff.symm
      decide_eq_true_iff.symm
  have d2 : deg R 2 = (b 0 2).toNat + (b 2 4).toNat + (b 2 6).toNat :=
    deg_three hR (a := 0) (b := 4) (c := 6) (by decide +kernel) (by decide)
      (by decide) (by decide)
      ((R.adj_comm _ _).trans decide_eq_true_iff.symm) decide_eq_true_iff.symm
      decide_eq_true_iff.symm
  have d3 : deg R 3 = (b 0 3).toNat + (b 3 5).toNat + (b 3 7).toNat :=
    deg_three hR (a := 0) (b := 5) (c := 7) (by decide +kernel) (by decide)
      (by decide) (by decide)
      ((R.adj_comm _ _).trans decide_eq_true_iff.symm) decide_eq_true_iff.symm
      decide_eq_true_iff.symm
  have d4 : deg R 4 = (b 1 4).toNat + (b 2 4).toNat + (b 4 8).toNat :=
    deg_three hR (a := 1) (b := 2) (c := 8) (by decide +kernel) (by decide)
      (by decide) (by decide)
      ((R.adj_comm _ _).trans decide_eq_true_iff.symm)
      ((R.adj_comm _ _).trans decide_eq_true_iff.symm) decide_eq_true_iff.symm
  have d5 : deg R 5 = (b 1 5).toNat + (b 3 5).toNat + (b 5 9).toNat :=
    deg_three hR (a := 1) (b := 3) (c := 9) (by decide +kernel) (by decide)
      (by decide) (by decide)
      ((R.adj_comm _ _).trans decide_eq_true_iff.symm)
      ((R.adj_comm _ _).trans decide_eq_true_iff.symm) decide_eq_true_iff.symm
  have d6 : deg R 6 = (b 2 6).toNat + (b 6 7).toNat + (b 6 8).toNat :=
    deg_three hR (a := 2) (b := 7) (c := 8) (by decide +kernel) (by decide)
      (by decide) (by decide)
      ((R.adj_comm _ _).trans decide_eq_true_iff.symm) decide_eq_true_iff.symm
      decide_eq_true_iff.symm
  have d7 : deg R 7 = (b 3 7).toNat + (b 6 7).toNat + (b 7 9).toNat :=
    deg_three hR (a := 3) (b := 6) (c := 9) (by decide +kernel) (by decide)
      (by decide) (by decide)
      ((R.adj_comm _ _).trans decide_eq_true_iff.symm)
      ((R.adj_comm _ _).trans decide_eq_true_iff.symm) decide_eq_true_iff.symm
  have d8 : deg R 8 = (b 4 8).toNat + (b 6 8).toNat + (b 8 9).toNat :=
    deg_three hR (a := 4) (b := 6) (c := 9) (by decide +kernel) (by decide)
      (by decide) (by decide)
      ((R.adj_comm _ _).trans decide_eq_true_iff.symm)
      ((R.adj_comm _ _).trans decide_eq_true_iff.symm) decide_eq_true_iff.symm
  have d9 : deg R 9 = (b 5 9).toNat + (b 7 9).toNat + (b 8 9).toNat :=
    deg_three hR (a := 5) (b := 7) (c := 8) (by decide +kernel) (by decide)
      (by decide) (by decide)
      ((R.adj_comm _ _).trans decide_eq_true_iff.symm)
      ((R.adj_comm _ _).trans decide_eq_true_iff.symm)
      ((R.adj_comm _ _).trans decide_eq_true_iff.symm)
  exact o10_key
    _ _ _ _ _ (by have := hd 0 1 (by decide); rwa [d0, d1] at this) _ _
    (by have := hd 0 2 (by decide); rwa [d0, d2] at this) _
    (by have := hd 1 4 (by decide); rwa [d1, d4] at this)
    (by have := hd 2 4 (by decide); rwa [d2, d4] at this) _ _
    (by have := hd 0 3 (by decide); rwa [d0, d3] at this) _
    (by have := hd 1 5 (by decide); rwa [d1, d5] at this)
    (by have := hd 3 5 (by decide); rwa [d3, d5] at this) _ _
    (by have := hd 2 6 (by decide); rwa [d2, d6] at this) _
    (by have := hd 3 7 (by decide); rwa [d3, d7] at this)
    (by have := hd 6 7 (by decide); rwa [d6, d7] at this) _
    (by have := hd 4 8 (by decide); rwa [d4, d8] at this)
    (by have := hd 6 8 (by decide); rwa [d6, d8] at this)
    (by have := hd 5 9 (by decide); rwa [d5, d9] at this)
    (by have := hd 7 9 (by decide); rwa [d7, d9] at this)
    (by have := hd 8 9 (by decide); rwa [d8, d9] at this)

lemma o10_cubic : IsCubic o10 := fun x => by
  have : ∀ x, (Finset.univ.filter fun y => o10.Adj x y).card = 3 := by decide +kernel
  exact (deg_eq_card o10 x).trans (this x)

lemma o10_bridgeless : Bridgeless o10 := bridgeless_iff.2 fun x y h => detour (d :=
    [[2, 4, 1], [1, 4, 2], [1, 5, 3], [0, 2, 4], [0, 3, 5], [0, 1, 4], [4, 8, 6], [0, 1, 5],
    [5, 9, 7], [2, 6, 8], [3, 7, 9], [8, 9, 7], [2, 4, 8], [3, 5, 9], [6, 7, 9]])
    (by decide) (by decide +kernel) x y h

lemma o10_triangle_free : ∀ x y z, o10.Adj x y → o10.Adj y z → ¬ o10.Adj z x := by
  decide +kernel

/-- **Connectedness is needed.** The disjoint union of the Petersen graph and `o10` has 20
vertices, is cubic, bridgeless, of girth at least 4 and not 3-edge-colourable, but its locally
irregular chromatic index is not 2. (arXiv:2612.37965 does not mention connectedness in its
definition of a snark; this is a remark on the wording, not a counterexample to the intended
conjecture.) -/
theorem disconnected_counterexample :
    IsCubic (petersen ⊕g o10) ∧ Bridgeless (petersen ⊕g o10) ∧
    ¬ ThreeEdgeColorable (petersen ⊕g o10) ∧ 4 ≤ (petersen ⊕g o10).egirth ∧
    ¬ LIColorable (petersen ⊕g o10) 2 ∧ chiIrr (petersen ⊕g o10) ≠ 2 := by
  have nl : ∀ x, (petersen ⊕g o10).neighborSet (.inl x) = Sum.inl '' petersen.neighborSet x := by
    intro x; ext (y | y) <;> simp
  have nr : ∀ x, (petersen ⊕g o10).neighborSet (.inr x) = Sum.inr '' o10.neighborSet x := by
    intro x; ext (y | y) <;> simp
  have hcub : IsCubic (petersen ⊕g o10) := by
    rintro (x | x)
    · rw [nl, Set.ncard_image_of_injective _ Sum.inl_injective]; exact petersen_isSnark.cubic x
    · rw [nr, Set.ncard_image_of_injective _ Sum.inr_injective]; exact o10_cubic x
  have hnot : ¬ LIColorable (petersen ⊕g o10) 2 := by
    rw [liColorable_two_iff hcub]
    rintro ⟨R, hR, hd⟩
    refine o10_not_splits ⟨R.comap Sum.inr, fun x y h => by simpa using hR h, fun x y h => ?_⟩
    have hdeg : ∀ x, deg R (.inr x) = deg (R.comap Sum.inr) x := by
      intro x
      have : R.neighborSet (.inr x) = Sum.inr '' (R.comap Sum.inr).neighborSet x := by
        ext (y | y)
        · simp only [mem_neighborSet, Set.mem_image, reduceCtorEq, and_false, exists_false,
            iff_false]
          intro h'; simpa using hR h'
        · simp
      unfold deg; rw [this, Set.ncard_image_of_injective _ Sum.inr_injective]
    rw [← hdeg, ← hdeg]; exact hd _ _ (by simpa using h)
  refine ⟨hcub, ?_, ?_, ?_, hnot, fun h => hnot ((chiIrr_eq_two_iff hcub).1 h)⟩
  · rw [bridgeless_iff]
    rintro (x | x) (y | y) h
    · refine reachable_lift Sum.inl (fun a b h1 => Adj.reachable ?_)
        (bridgeless_iff.1 petersen_isSnark.bridgeless x y (by simpa using h))
      rw [deleteEdges_adj] at h1 ⊢
      exact ⟨by simpa using h1.1, fun h2 => h1.2 (by simpa using h2)⟩
    · simp at h
    · simp at h
    · refine reachable_lift Sum.inr (fun a b h1 => Adj.reachable ?_)
        (bridgeless_iff.1 o10_bridgeless x y (by simpa using h))
      rw [deleteEdges_adj] at h1 ⊢
      exact ⟨by simpa using h1.1, fun h2 => h1.2 (by simpa using h2)⟩
  · rintro ⟨c, hc⟩
    exact petersen_not_colorable ⟨fun e => c (e.map Sum.inl), fun x y z h1 h2 h3 =>
      hc (.inl x) (.inl y) (.inl z) (by simpa using h1) (by simpa using h2) (by simpa using h3)⟩
  · rw [four_le_egirth_iff]
    rintro (x | x) (y | y) (z | z) h1 h2 h3 <;> simp at h1 h2 h3
    · exact four_le_egirth_iff.1 petersen_girth x y z h1 h2 h3
    · exact o10_triangle_free x y z h1 h2 h3

/-- An 11-vertex triangle-free graph in which `0` has degree two and all others three. -/
def q11Edges : List (Fin 11 × Fin 11) :=
  [(0, 1), (0, 2), (1, 3), (1, 4), (2, 5), (2, 6), (3, 5), (3, 7), (4, 6), (4, 8), (5, 9),
  (6, 10), (7, 8), (7, 10), (8, 9), (9, 10)]

/-- The 11-vertex end block. -/
def q11 : SimpleGraph (Fin 11) := ofList q11Edges

instance : DecidableRel q11.Adj := inferInstanceAs (DecidableRel (ofList q11Edges).Adj)

/-- Two copies of `q11` joined by a bridge between the vertices `0`. -/
def bridged : SimpleGraph (Fin 11 ⊕ Fin 11) where
  Adj
    | .inl x, .inl y => q11.Adj x y
    | .inr x, .inr y => q11.Adj x y
    | .inl x, .inr y => x = 0 ∧ y = 0
    | .inr x, .inl y => x = 0 ∧ y = 0
  symm := ⟨by
    rintro (x | x) (y | y) h
    · exact q11.symm.symm _ _ h
    · exact ⟨h.2, h.1⟩
    · exact ⟨h.2, h.1⟩
    · exact q11.symm.symm _ _ h⟩
  loopless := ⟨by
    rintro (x | x) h
    · exact q11.loopless.irrefl x h
    · exact q11.loopless.irrefl x h⟩

instance : DecidableRel bridged.Adj
  | .inl x, .inl y => inferInstanceAs (Decidable (q11.Adj x y))
  | .inr x, .inr y => inferInstanceAs (Decidable (q11.Adj x y))
  | .inl x, .inr y => inferInstanceAs (Decidable (x = 0 ∧ y = 0))
  | .inr x, .inl y => inferInstanceAs (Decidable (x = 0 ∧ y = 0))

/-- In a good labelling of the end block, the degree at its terminal is determined by the
bridge. -/
lemma q11_key :
    ∀ l : Bool, ∀ x0_1 : Bool, ∀ x0_2 : Bool, ∀ x1_3 : Bool, ∀ x1_4 : Bool,
    x0_1.toNat + x0_2.toNat + l.toNat ≠ x0_1.toNat + x1_3.toNat + x1_4.toNat → ∀ x2_5 : Bool,
    ∀ x2_6 : Bool, x0_1.toNat + x0_2.toNat + l.toNat ≠ x0_2.toNat + x2_5.toNat + x2_6.toNat →
    ∀ x3_5 : Bool, ∀ x3_7 : Bool,
    x0_1.toNat + x1_3.toNat + x1_4.toNat ≠ x1_3.toNat + x3_5.toNat + x3_7.toNat → ∀ x5_9 : Bool,
    x0_2.toNat + x2_5.toNat + x2_6.toNat ≠ x2_5.toNat + x3_5.toNat + x5_9.toNat →
    x1_3.toNat + x3_5.toNat + x3_7.toNat ≠ x2_5.toNat + x3_5.toNat + x5_9.toNat → ∀ x4_6 : Bool,
    ∀ x4_8 : Bool, x0_1.toNat + x1_3.toNat + x1_4.toNat ≠ x1_4.toNat + x4_6.toNat + x4_8.toNat →
    ∀ x6_10 : Bool,
    x0_2.toNat + x2_5.toNat + x2_6.toNat ≠ x2_6.toNat + x4_6.toNat + x6_10.toNat →
    x1_4.toNat + x4_6.toNat + x4_8.toNat ≠ x2_6.toNat + x4_6.toNat + x6_10.toNat → ∀ x7_8 : Bool,
    ∀ x7_10 : Bool,
    x1_3.toNat + x3_5.toNat + x3_7.toNat ≠ x3_7.toNat + x7_8.toNat + x7_10.toNat → ∀ x8_9 : Bool,
    x1_4.toNat + x4_6.toNat + x4_8.toNat ≠ x4_8.toNat + x7_8.toNat + x8_9.toNat →
    x3_7.toNat + x7_8.toNat + x7_10.toNat ≠ x4_8.toNat + x7_8.toNat + x8_9.toNat →
    ∀ x9_10 : Bool,
    x2_5.toNat + x3_5.toNat + x5_9.toNat ≠ x5_9.toNat + x8_9.toNat + x9_10.toNat →
    x4_8.toNat + x7_8.toNat + x8_9.toNat ≠ x5_9.toNat + x8_9.toNat + x9_10.toNat →
    x2_6.toNat + x4_6.toNat + x6_10.toNat ≠ x6_10.toNat + x7_10.toNat + x9_10.toNat →
    x3_7.toNat + x7_8.toNat + x7_10.toNat ≠ x6_10.toNat + x7_10.toNat + x9_10.toNat →
    x5_9.toNat + x8_9.toNat + x9_10.toNat ≠ x6_10.toNat + x7_10.toNat + x9_10.toNat →
    x0_1.toNat + x0_2.toNat + l.toNat = 1 + l.toNat := by
  have h :
      (allBool fun l : Bool => allBool fun x0_1 : Bool => allBool fun x0_2 : Bool =>
      allBool fun x1_3 : Bool => allBool fun x1_4 : Bool =>
      imp (x0_1.toNat + x0_2.toNat + l.toNat ≠ x0_1.toNat + x1_3.toNat + x1_4.toNat) <|
      allBool fun x2_5 : Bool => allBool fun x2_6 : Bool =>
      imp (x0_1.toNat + x0_2.toNat + l.toNat ≠ x0_2.toNat + x2_5.toNat + x2_6.toNat) <|
      allBool fun x3_5 : Bool => allBool fun x3_7 : Bool =>
      imp (x0_1.toNat + x1_3.toNat + x1_4.toNat ≠ x1_3.toNat + x3_5.toNat + x3_7.toNat) <|
      allBool fun x5_9 : Bool =>
      imp (x0_2.toNat + x2_5.toNat + x2_6.toNat ≠ x2_5.toNat + x3_5.toNat + x5_9.toNat) <|
      imp (x1_3.toNat + x3_5.toNat + x3_7.toNat ≠ x2_5.toNat + x3_5.toNat + x5_9.toNat) <|
      allBool fun x4_6 : Bool => allBool fun x4_8 : Bool =>
      imp (x0_1.toNat + x1_3.toNat + x1_4.toNat ≠ x1_4.toNat + x4_6.toNat + x4_8.toNat) <|
      allBool fun x6_10 : Bool =>
      imp (x0_2.toNat + x2_5.toNat + x2_6.toNat ≠ x2_6.toNat + x4_6.toNat + x6_10.toNat) <|
      imp (x1_4.toNat + x4_6.toNat + x4_8.toNat ≠ x2_6.toNat + x4_6.toNat + x6_10.toNat) <|
      allBool fun x7_8 : Bool => allBool fun x7_10 : Bool =>
      imp (x1_3.toNat + x3_5.toNat + x3_7.toNat ≠ x3_7.toNat + x7_8.toNat + x7_10.toNat) <|
      allBool fun x8_9 : Bool =>
      imp (x1_4.toNat + x4_6.toNat + x4_8.toNat ≠ x4_8.toNat + x7_8.toNat + x8_9.toNat) <|
      imp (x3_7.toNat + x7_8.toNat + x7_10.toNat ≠ x4_8.toNat + x7_8.toNat + x8_9.toNat) <|
      allBool fun x9_10 : Bool =>
      imp (x2_5.toNat + x3_5.toNat + x5_9.toNat ≠ x5_9.toNat + x8_9.toNat + x9_10.toNat) <|
      imp (x4_8.toNat + x7_8.toNat + x8_9.toNat ≠ x5_9.toNat + x8_9.toNat + x9_10.toNat) <|
      imp (x2_6.toNat + x4_6.toNat + x6_10.toNat ≠ x6_10.toNat + x7_10.toNat + x9_10.toNat) <|
      imp (x3_7.toNat + x7_8.toNat + x7_10.toNat ≠ x6_10.toNat + x7_10.toNat + x9_10.toNat) <|
      imp (x5_9.toNat + x8_9.toNat + x9_10.toNat ≠ x6_10.toNat + x7_10.toNat + x9_10.toNat) <|
      decide (x0_1.toNat + x0_2.toNat + l.toNat = 1 + l.toNat)) = true := by
    decide +kernel
  simpa only [allFin_iff, allBool_iff, imp_iff, decide_eq_true_eq] using h

lemma deg_bridged_inl {R : SimpleGraph (Fin 11 ⊕ Fin 11)} (h : Splits bridged R)
    [Decidable (R.Adj (.inl 0) (.inr 0))] :
    deg R (.inl 0) = 1 + (decide (R.Adj (.inl 0) (.inr 0))).toNat := by
  classical
  obtain ⟨hR, hd⟩ := h
  let b : Fin 11 → Fin 11 → Bool := fun i j => decide (R.Adj (.inl i) (.inl j))
  have d0 : deg R (.inl 0) =
      (b 0 1).toNat + (b 0 2).toNat + (decide (R.Adj (.inl 0) (.inr 0))).toNat :=
    deg_three hR (a := .inl 1) (b := .inl 2) (c := .inr 0) (by decide +kernel)
      (by decide) (by decide) (by decide)
      decide_eq_true_iff.symm decide_eq_true_iff.symm decide_eq_true_iff.symm
  have d1 : deg R (.inl 1) =
      (b 0 1).toNat + (b 1 3).toNat + (b 1 4).toNat :=
    deg_three hR (a := .inl 0) (b := .inl 3) (c := .inl 4) (by decide +kernel)
      (by decide) (by decide) (by decide)
      ((R.adj_comm _ _).trans decide_eq_true_iff.symm) decide_eq_true_iff.symm
      decide_eq_true_iff.symm
  have d2 : deg R (.inl 2) =
      (b 0 2).toNat + (b 2 5).toNat + (b 2 6).toNat :=
    deg_three hR (a := .inl 0) (b := .inl 5) (c := .inl 6) (by decide +kernel)
      (by decide) (by decide) (by decide)
      ((R.adj_comm _ _).trans decide_eq_true_iff.symm) decide_eq_true_iff.symm
      decide_eq_true_iff.symm
  have d3 : deg R (.inl 3) =
      (b 1 3).toNat + (b 3 5).toNat + (b 3 7).toNat :=
    deg_three hR (a := .inl 1) (b := .inl 5) (c := .inl 7) (by decide +kernel)
      (by decide) (by decide) (by decide)
      ((R.adj_comm _ _).trans decide_eq_true_iff.symm) decide_eq_true_iff.symm
      decide_eq_true_iff.symm
  have d4 : deg R (.inl 4) =
      (b 1 4).toNat + (b 4 6).toNat + (b 4 8).toNat :=
    deg_three hR (a := .inl 1) (b := .inl 6) (c := .inl 8) (by decide +kernel)
      (by decide) (by decide) (by decide)
      ((R.adj_comm _ _).trans decide_eq_true_iff.symm) decide_eq_true_iff.symm
      decide_eq_true_iff.symm
  have d5 : deg R (.inl 5) =
      (b 2 5).toNat + (b 3 5).toNat + (b 5 9).toNat :=
    deg_three hR (a := .inl 2) (b := .inl 3) (c := .inl 9) (by decide +kernel)
      (by decide) (by decide) (by decide)
      ((R.adj_comm _ _).trans decide_eq_true_iff.symm)
      ((R.adj_comm _ _).trans decide_eq_true_iff.symm) decide_eq_true_iff.symm
  have d6 : deg R (.inl 6) =
      (b 2 6).toNat + (b 4 6).toNat + (b 6 10).toNat :=
    deg_three hR (a := .inl 2) (b := .inl 4) (c := .inl 10) (by decide +kernel)
      (by decide) (by decide) (by decide)
      ((R.adj_comm _ _).trans decide_eq_true_iff.symm)
      ((R.adj_comm _ _).trans decide_eq_true_iff.symm) decide_eq_true_iff.symm
  have d7 : deg R (.inl 7) =
      (b 3 7).toNat + (b 7 8).toNat + (b 7 10).toNat :=
    deg_three hR (a := .inl 3) (b := .inl 8) (c := .inl 10) (by decide +kernel)
      (by decide) (by decide) (by decide)
      ((R.adj_comm _ _).trans decide_eq_true_iff.symm) decide_eq_true_iff.symm
      decide_eq_true_iff.symm
  have d8 : deg R (.inl 8) =
      (b 4 8).toNat + (b 7 8).toNat + (b 8 9).toNat :=
    deg_three hR (a := .inl 4) (b := .inl 7) (c := .inl 9) (by decide +kernel)
      (by decide) (by decide) (by decide)
      ((R.adj_comm _ _).trans decide_eq_true_iff.symm)
      ((R.adj_comm _ _).trans decide_eq_true_iff.symm) decide_eq_true_iff.symm
  have d9 : deg R (.inl 9) =
      (b 5 9).toNat + (b 8 9).toNat + (b 9 10).toNat :=
    deg_three hR (a := .inl 5) (b := .inl 8) (c := .inl 10) (by decide +kernel)
      (by decide) (by decide) (by decide)
      ((R.adj_comm _ _).trans decide_eq_true_iff.symm)
      ((R.adj_comm _ _).trans decide_eq_true_iff.symm) decide_eq_true_iff.symm
  have d10 : deg R (.inl 10) =
      (b 6 10).toNat + (b 7 10).toNat + (b 9 10).toNat :=
    deg_three hR (a := .inl 6) (b := .inl 7) (c := .inl 9) (by decide +kernel)
      (by decide) (by decide) (by decide)
      ((R.adj_comm _ _).trans decide_eq_true_iff.symm)
      ((R.adj_comm _ _).trans decide_eq_true_iff.symm)
      ((R.adj_comm _ _).trans decide_eq_true_iff.symm)
  rw [d0]
  exact q11_key
    _ _ _ _ _ (by have := hd (.inl 0) (.inl 1) (by decide); rwa [d0, d1] at this) _ _
    (by have := hd (.inl 0) (.inl 2) (by decide); rwa [d0, d2] at this) _ _
    (by have := hd (.inl 1) (.inl 3) (by decide); rwa [d1, d3] at this) _
    (by have := hd (.inl 2) (.inl 5) (by decide); rwa [d2, d5] at this)
    (by have := hd (.inl 3) (.inl 5) (by decide); rwa [d3, d5] at this) _ _
    (by have := hd (.inl 1) (.inl 4) (by decide); rwa [d1, d4] at this) _
    (by have := hd (.inl 2) (.inl 6) (by decide); rwa [d2, d6] at this)
    (by have := hd (.inl 4) (.inl 6) (by decide); rwa [d4, d6] at this) _ _
    (by have := hd (.inl 3) (.inl 7) (by decide); rwa [d3, d7] at this) _
    (by have := hd (.inl 4) (.inl 8) (by decide); rwa [d4, d8] at this)
    (by have := hd (.inl 7) (.inl 8) (by decide); rwa [d7, d8] at this) _
    (by have := hd (.inl 5) (.inl 9) (by decide); rwa [d5, d9] at this)
    (by have := hd (.inl 8) (.inl 9) (by decide); rwa [d8, d9] at this)
    (by have := hd (.inl 6) (.inl 10) (by decide); rwa [d6, d10] at this)
    (by have := hd (.inl 7) (.inl 10) (by decide); rwa [d7, d10] at this)
    (by have := hd (.inl 9) (.inl 10) (by decide); rwa [d9, d10] at this)

lemma deg_bridged_inr {R : SimpleGraph (Fin 11 ⊕ Fin 11)} (h : Splits bridged R)
    [Decidable (R.Adj (.inl 0) (.inr 0))] :
    deg R (.inr 0) = 1 + (decide (R.Adj (.inl 0) (.inr 0))).toNat := by
  classical
  obtain ⟨hR, hd⟩ := h
  let b : Fin 11 → Fin 11 → Bool := fun i j => decide (R.Adj (.inr i) (.inr j))
  have d0 : deg R (.inr 0) =
      (b 0 1).toNat + (b 0 2).toNat + (decide (R.Adj (.inl 0) (.inr 0))).toNat :=
    deg_three hR (a := .inr 1) (b := .inr 2) (c := .inl 0) (by decide +kernel)
      (by decide) (by decide) (by decide)
      decide_eq_true_iff.symm decide_eq_true_iff.symm
      ((R.adj_comm _ _).trans decide_eq_true_iff.symm)
  have d1 : deg R (.inr 1) =
      (b 0 1).toNat + (b 1 3).toNat + (b 1 4).toNat :=
    deg_three hR (a := .inr 0) (b := .inr 3) (c := .inr 4) (by decide +kernel)
      (by decide) (by decide) (by decide)
      ((R.adj_comm _ _).trans decide_eq_true_iff.symm) decide_eq_true_iff.symm
      decide_eq_true_iff.symm
  have d2 : deg R (.inr 2) =
      (b 0 2).toNat + (b 2 5).toNat + (b 2 6).toNat :=
    deg_three hR (a := .inr 0) (b := .inr 5) (c := .inr 6) (by decide +kernel)
      (by decide) (by decide) (by decide)
      ((R.adj_comm _ _).trans decide_eq_true_iff.symm) decide_eq_true_iff.symm
      decide_eq_true_iff.symm
  have d3 : deg R (.inr 3) =
      (b 1 3).toNat + (b 3 5).toNat + (b 3 7).toNat :=
    deg_three hR (a := .inr 1) (b := .inr 5) (c := .inr 7) (by decide +kernel)
      (by decide) (by decide) (by decide)
      ((R.adj_comm _ _).trans decide_eq_true_iff.symm) decide_eq_true_iff.symm
      decide_eq_true_iff.symm
  have d4 : deg R (.inr 4) =
      (b 1 4).toNat + (b 4 6).toNat + (b 4 8).toNat :=
    deg_three hR (a := .inr 1) (b := .inr 6) (c := .inr 8) (by decide +kernel)
      (by decide) (by decide) (by decide)
      ((R.adj_comm _ _).trans decide_eq_true_iff.symm) decide_eq_true_iff.symm
      decide_eq_true_iff.symm
  have d5 : deg R (.inr 5) =
      (b 2 5).toNat + (b 3 5).toNat + (b 5 9).toNat :=
    deg_three hR (a := .inr 2) (b := .inr 3) (c := .inr 9) (by decide +kernel)
      (by decide) (by decide) (by decide)
      ((R.adj_comm _ _).trans decide_eq_true_iff.symm)
      ((R.adj_comm _ _).trans decide_eq_true_iff.symm) decide_eq_true_iff.symm
  have d6 : deg R (.inr 6) =
      (b 2 6).toNat + (b 4 6).toNat + (b 6 10).toNat :=
    deg_three hR (a := .inr 2) (b := .inr 4) (c := .inr 10) (by decide +kernel)
      (by decide) (by decide) (by decide)
      ((R.adj_comm _ _).trans decide_eq_true_iff.symm)
      ((R.adj_comm _ _).trans decide_eq_true_iff.symm) decide_eq_true_iff.symm
  have d7 : deg R (.inr 7) =
      (b 3 7).toNat + (b 7 8).toNat + (b 7 10).toNat :=
    deg_three hR (a := .inr 3) (b := .inr 8) (c := .inr 10) (by decide +kernel)
      (by decide) (by decide) (by decide)
      ((R.adj_comm _ _).trans decide_eq_true_iff.symm) decide_eq_true_iff.symm
      decide_eq_true_iff.symm
  have d8 : deg R (.inr 8) =
      (b 4 8).toNat + (b 7 8).toNat + (b 8 9).toNat :=
    deg_three hR (a := .inr 4) (b := .inr 7) (c := .inr 9) (by decide +kernel)
      (by decide) (by decide) (by decide)
      ((R.adj_comm _ _).trans decide_eq_true_iff.symm)
      ((R.adj_comm _ _).trans decide_eq_true_iff.symm) decide_eq_true_iff.symm
  have d9 : deg R (.inr 9) =
      (b 5 9).toNat + (b 8 9).toNat + (b 9 10).toNat :=
    deg_three hR (a := .inr 5) (b := .inr 8) (c := .inr 10) (by decide +kernel)
      (by decide) (by decide) (by decide)
      ((R.adj_comm _ _).trans decide_eq_true_iff.symm)
      ((R.adj_comm _ _).trans decide_eq_true_iff.symm) decide_eq_true_iff.symm
  have d10 : deg R (.inr 10) =
      (b 6 10).toNat + (b 7 10).toNat + (b 9 10).toNat :=
    deg_three hR (a := .inr 6) (b := .inr 7) (c := .inr 9) (by decide +kernel)
      (by decide) (by decide) (by decide)
      ((R.adj_comm _ _).trans decide_eq_true_iff.symm)
      ((R.adj_comm _ _).trans decide_eq_true_iff.symm)
      ((R.adj_comm _ _).trans decide_eq_true_iff.symm)
  rw [d0]
  exact q11_key
    _ _ _ _ _ (by have := hd (.inr 0) (.inr 1) (by decide); rwa [d0, d1] at this) _ _
    (by have := hd (.inr 0) (.inr 2) (by decide); rwa [d0, d2] at this) _ _
    (by have := hd (.inr 1) (.inr 3) (by decide); rwa [d1, d3] at this) _
    (by have := hd (.inr 2) (.inr 5) (by decide); rwa [d2, d5] at this)
    (by have := hd (.inr 3) (.inr 5) (by decide); rwa [d3, d5] at this) _ _
    (by have := hd (.inr 1) (.inr 4) (by decide); rwa [d1, d4] at this) _
    (by have := hd (.inr 2) (.inr 6) (by decide); rwa [d2, d6] at this)
    (by have := hd (.inr 4) (.inr 6) (by decide); rwa [d4, d6] at this) _ _
    (by have := hd (.inr 3) (.inr 7) (by decide); rwa [d3, d7] at this) _
    (by have := hd (.inr 4) (.inr 8) (by decide); rwa [d4, d8] at this)
    (by have := hd (.inr 7) (.inr 8) (by decide); rwa [d7, d8] at this) _
    (by have := hd (.inr 5) (.inr 9) (by decide); rwa [d5, d9] at this)
    (by have := hd (.inr 8) (.inr 9) (by decide); rwa [d8, d9] at this)
    (by have := hd (.inr 6) (.inr 10) (by decide); rwa [d6, d10] at this)
    (by have := hd (.inr 7) (.inr 10) (by decide); rwa [d7, d10] at this)
    (by have := hd (.inr 9) (.inr 10) (by decide); rwa [d9, d10] at this)

lemma q11_colour_key :
    ∀ x0_1 : Fin 3, ∀ x0_2 : Fin 3, x0_1 ≠ x0_2 → ∀ x1_3 : Fin 3, x0_1 ≠ x1_3 → ∀ x1_4 : Fin 3,
    x0_1 ≠ x1_4 → x1_3 ≠ x1_4 → ∀ x2_5 : Fin 3, x0_2 ≠ x2_5 → ∀ x2_6 : Fin 3, x0_2 ≠ x2_6 →
    x2_5 ≠ x2_6 → ∀ x3_5 : Fin 3, x1_3 ≠ x3_5 → x2_5 ≠ x3_5 → ∀ x3_7 : Fin 3, x1_3 ≠ x3_7 →
    x3_5 ≠ x3_7 → ∀ x5_9 : Fin 3, x2_5 ≠ x5_9 → x3_5 ≠ x5_9 → ∀ x4_6 : Fin 3, x1_4 ≠ x4_6 →
    x2_6 ≠ x4_6 → ∀ x4_8 : Fin 3, x1_4 ≠ x4_8 → x4_6 ≠ x4_8 → ∀ x6_10 : Fin 3, x2_6 ≠ x6_10 →
    x4_6 ≠ x6_10 → ∀ x7_8 : Fin 3, x3_7 ≠ x7_8 → x4_8 ≠ x7_8 → ∀ x7_10 : Fin 3, x3_7 ≠ x7_10 →
    x6_10 ≠ x7_10 → x7_8 ≠ x7_10 → ∀ x8_9 : Fin 3, x5_9 ≠ x8_9 → x4_8 ≠ x8_9 → x7_8 ≠ x8_9 →
    ∀ x9_10 : Fin 3, x5_9 ≠ x9_10 → x6_10 ≠ x9_10 → x7_10 ≠ x9_10 → x8_9 ≠ x9_10 →
    False := by
  have h :
      (allFin fun x0_1 : Fin 3 => allFin fun x0_2 : Fin 3 => imp (x0_1 ≠ x0_2) <|
      allFin fun x1_3 : Fin 3 => imp (x0_1 ≠ x1_3) <| allFin fun x1_4 : Fin 3 =>
      imp (x0_1 ≠ x1_4) <| imp (x1_3 ≠ x1_4) <| allFin fun x2_5 : Fin 3 => imp (x0_2 ≠ x2_5) <|
      allFin fun x2_6 : Fin 3 => imp (x0_2 ≠ x2_6) <| imp (x2_5 ≠ x2_6) <|
      allFin fun x3_5 : Fin 3 => imp (x1_3 ≠ x3_5) <| imp (x2_5 ≠ x3_5) <|
      allFin fun x3_7 : Fin 3 => imp (x1_3 ≠ x3_7) <| imp (x3_5 ≠ x3_7) <|
      allFin fun x5_9 : Fin 3 => imp (x2_5 ≠ x5_9) <| imp (x3_5 ≠ x5_9) <|
      allFin fun x4_6 : Fin 3 => imp (x1_4 ≠ x4_6) <| imp (x2_6 ≠ x4_6) <|
      allFin fun x4_8 : Fin 3 => imp (x1_4 ≠ x4_8) <| imp (x4_6 ≠ x4_8) <|
      allFin fun x6_10 : Fin 3 => imp (x2_6 ≠ x6_10) <| imp (x4_6 ≠ x6_10) <|
      allFin fun x7_8 : Fin 3 => imp (x3_7 ≠ x7_8) <| imp (x4_8 ≠ x7_8) <|
      allFin fun x7_10 : Fin 3 => imp (x3_7 ≠ x7_10) <| imp (x6_10 ≠ x7_10) <|
      imp (x7_8 ≠ x7_10) <| allFin fun x8_9 : Fin 3 => imp (x5_9 ≠ x8_9) <| imp (x4_8 ≠ x8_9) <|
      imp (x7_8 ≠ x8_9) <| allFin fun x9_10 : Fin 3 => imp (x5_9 ≠ x9_10) <|
      imp (x6_10 ≠ x9_10) <| imp (x7_10 ≠ x9_10) <| imp (x8_9 ≠ x9_10) <|
      decide (False)) = true := by
    decide +kernel
  simpa only [allFin_iff, allBool_iff, imp_iff, decide_eq_true_eq] using h

/-- The edge joining the two halves of `bridged` is a bridge. -/
theorem bridged_not_bridgeless : ¬ Bridgeless bridged := by
  intro h
  have h1 := bridgeless_iff.1 h (.inl 0) (.inr 0) ⟨rfl, rfl⟩
  have key : ∀ x y, (bridged.deleteEdges {s(.inl 0, .inr 0)}).Reachable x y →
      x.isLeft = y.isLeft := by
    rintro x y ⟨p⟩
    induction p with
    | nil => rfl
    | cons h' _ ih =>
      rw [← ih]
      rename_i a b _ _
      rw [deleteEdges_adj] at h'
      rcases a with a | a <;> rcases b with b | b
      · rfl
      · obtain ⟨⟨rfl, rfl⟩, h2⟩ := h'; simp at h2
      · obtain ⟨⟨rfl, rfl⟩, h2⟩ := h'; simp at h2
      · rfl
  simpa using key _ _ h1

/-- **Bridgelessness is needed.** `bridged` is a connected cubic graph on 22 vertices of girth at
least 4 that has a bridge and is not 3-edge-colourable, and its locally irregular chromatic index
is not 2. -/
theorem bridged_counterexample :
    bridged.Connected ∧ IsCubic bridged ∧ ¬ Bridgeless bridged ∧
    ¬ ThreeEdgeColorable bridged ∧ 4 ≤ bridged.egirth ∧ ¬ LIColorable bridged 2 ∧
    chiIrr bridged ≠ 2 := by
  classical
  have hcub : IsCubic bridged := fun x => by
    have : ∀ x, (Finset.univ.filter fun y => bridged.Adj x y).card = 3 := by decide +kernel
    exact (deg_eq_card bridged x).trans (this x)
  have hnot : ¬ LIColorable bridged 2 := by
    rw [liColorable_two_iff hcub]
    rintro ⟨R, h⟩
    exact h.2 (.inl 0) (.inr 0) ⟨rfl, rfl⟩ ((deg_bridged_inl h).trans (deg_bridged_inr h).symm)
  refine ⟨?_, hcub, bridged_not_bridgeless, ?_, ?_, hnot,
    fun h => hnot ((chiIrr_eq_two_iff (V := Fin 11 ⊕ Fin 11) hcub).1 h)⟩
  · have hq : q11.Connected := connected_of_paths
      ![[], [1], [2], [1, 3], [1, 4], [2, 5], [2, 6], [1, 3, 7], [1, 4, 8], [2, 5, 9],
      [2, 6, 10]]
      (by decide +kernel)
    have hl : ∀ x, bridged.Reachable (.inl 0) (.inl x) := fun x =>
      reachable_lift (K := q11) Sum.inl (fun a b h => Adj.reachable (G := bridged) h)
        (hq.preconnected 0 x)
    have hr : ∀ x, bridged.Reachable (.inl 0) (.inr x) := fun x =>
      (Adj.reachable (G := bridged) (u := .inl 0) (v := .inr 0) ⟨rfl, rfl⟩).trans
        (reachable_lift (K := q11) Sum.inr (fun a b h => Adj.reachable (G := bridged) h)
          (hq.preconnected 0 x))
    have h0 : ∀ x, bridged.Reachable (.inl 0) x := by rintro (x | x); exacts [hl x, hr x]
    have : Nonempty (Fin 11 ⊕ Fin 11) := ⟨.inl 0⟩
    exact ⟨fun x y => (h0 x).symm.trans (h0 y)⟩
  · rintro ⟨c, hc⟩
    let c' : Sym2 (Fin 11) → Fin 3 := fun e => c (e.map Sum.inl)
    have hc' : ∀ x y z, q11.Adj x y → q11.Adj x z → y ≠ z → c' s(x, y) ≠ c' s(x, z) :=
      fun x y z h1 h2 h3 => hc (.inl x) (.inl y) (.inl z) h1 h2 (by simpa using h3)
    have H := fun x y z {e f} => ne_of_proper hc' x y z (e := e) (f := f)
    exact q11_colour_key
      _ _ (H 0 1 2 rfl rfl (by decide) (by decide) (by decide)) _
      (H 1 0 3 Sym2.eq_swap rfl (by decide) (by decide) (by decide)) _
      (H 1 0 4 Sym2.eq_swap rfl (by decide) (by decide) (by decide))
      (H 1 3 4 rfl rfl (by decide) (by decide) (by decide)) _
      (H 2 0 5 Sym2.eq_swap rfl (by decide) (by decide) (by decide)) _
      (H 2 0 6 Sym2.eq_swap rfl (by decide) (by decide) (by decide))
      (H 2 5 6 rfl rfl (by decide) (by decide) (by decide)) _
      (H 3 1 5 Sym2.eq_swap rfl (by decide) (by decide) (by decide))
      (H 5 2 3 Sym2.eq_swap Sym2.eq_swap (by decide) (by decide) (by decide)) _
      (H 3 1 7 Sym2.eq_swap rfl (by decide) (by decide) (by decide))
      (H 3 5 7 rfl rfl (by decide) (by decide) (by decide)) _
      (H 5 2 9 Sym2.eq_swap rfl (by decide) (by decide) (by decide))
      (H 5 3 9 Sym2.eq_swap rfl (by decide) (by decide) (by decide)) _
      (H 4 1 6 Sym2.eq_swap rfl (by decide) (by decide) (by decide))
      (H 6 2 4 Sym2.eq_swap Sym2.eq_swap (by decide) (by decide) (by decide)) _
      (H 4 1 8 Sym2.eq_swap rfl (by decide) (by decide) (by decide))
      (H 4 6 8 rfl rfl (by decide) (by decide) (by decide)) _
      (H 6 2 10 Sym2.eq_swap rfl (by decide) (by decide) (by decide))
      (H 6 4 10 Sym2.eq_swap rfl (by decide) (by decide) (by decide)) _
      (H 7 3 8 Sym2.eq_swap rfl (by decide) (by decide) (by decide))
      (H 8 4 7 Sym2.eq_swap Sym2.eq_swap (by decide) (by decide) (by decide)) _
      (H 7 3 10 Sym2.eq_swap rfl (by decide) (by decide) (by decide))
      (H 10 6 7 Sym2.eq_swap Sym2.eq_swap (by decide) (by decide) (by decide))
      (H 7 8 10 rfl rfl (by decide) (by decide) (by decide)) _
      (H 9 5 8 Sym2.eq_swap Sym2.eq_swap (by decide) (by decide) (by decide))
      (H 8 4 9 Sym2.eq_swap rfl (by decide) (by decide) (by decide))
      (H 8 7 9 Sym2.eq_swap rfl (by decide) (by decide) (by decide)) _
      (H 9 5 10 Sym2.eq_swap rfl (by decide) (by decide) (by decide))
      (H 10 6 9 Sym2.eq_swap Sym2.eq_swap (by decide) (by decide) (by decide))
      (H 10 7 9 Sym2.eq_swap Sym2.eq_swap (by decide) (by decide) (by decide))
      (H 9 8 10 Sym2.eq_swap rfl (by decide) (by decide) (by decide))
  · rw [four_le_egirth_iff]
    decide +kernel

end Finite

end PmS01Fix

#print axioms PmS01Fix.splits_splice
#print axioms PmS01Fix.isSnark_splice
#print axioms PmS01Fix.p4_absorbs
#print axioms PmS01Fix.chiIrr_dotPetersen
#print axioms PmS01Fix.GoodSnark.dotPetersen
#print axioms PmS01Fix.counterexample_descends
#print axioms PmS01Fix.counterexample_descends_in_class
#print axioms PmS01Fix.petersen_good
#print axioms PmS01Fix.PetersenDot.good
#print axioms PmS01Fix.exists_good_snark
#print axioms PmS01Fix.p4_eq_petersen_minus_edge
#print axioms PmS01Fix.disconnected_counterexample
#print axioms PmS01Fix.bridged_counterexample
