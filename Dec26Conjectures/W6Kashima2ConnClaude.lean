import Mathlib.Analysis.Real.Sqrt
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Tactic.IntervalCases

/-!
# Kashima's conjecture on `2`-connected subgraphs of all orders

`kashima_conjecture`: a `2`-connected graph on `n` vertices with minimum degree at least `√(3n)` has
a `2`-connected subgraph of every order `4, 5, …, n`. This is Conjecture 1.3 of arXiv:2612.39670
(Tian and Ye), who prove it with `(1 + √7) √n`; it was first recorded in arXiv:2608.17478.

Outline, with `d` the minimum degree and `3 n ≤ d ^ 2`. Work by induction on the order.

* Let `Z` be a `2`-connected set of order `l - 1` and suppose order `l` is missing. Then every vertex
  outside `Z` has at most one neighbour in `Z` (`hcl` in `main_step`).
* `exists_gadget`: averaging over the neighbours `v` of a vertex `u` outside `Z` gives an edge `u v`
  such that all but a few neighbours of `v` lie on a triangle or a `4`-cycle through `u v`.
  `flex_all`: they can be added to a `2`-connected set containing `u, v` so that all orders in a long
  interval occur.
* `exists_start`, `exists_frame`: choose `u` adjacent to `x ∈ Z` and as far as possible from the
  rest of `Z`. Then some cycle uses the edge `u v`, a geodesic from `v` to `Z`, and a geodesic
  inside `Z` back to `x`. Any vertex other than `u, x` is in at most three closed
  neighbourhoods of the geodesic part, so the cycle has at most `d + 2` vertices.
* If the cycle has fewer than `l` vertices, extend it by shortest ears inside `Z`. The same count
  bounds the next ear, and the neighbours of `v` fill the gap. If it has more than `l` vertices,
  then `u` and `x` have many chords to it, and a chord gives a shorter cycle through `u v`.
-/

namespace W6Kashima

open Finset

variable {V : Type*}

/-- `S` is connected: a nonempty subset closed under adjacency inside `S` is all of `S`. -/
def Con (G : SimpleGraph V) (S : Finset V) : Prop :=
  S.Nonempty ∧ ∀ A ⊆ S, A.Nonempty → (∀ a ∈ A, ∀ b ∈ S, G.Adj a b → b ∈ A) → A = S

section Con

variable [DecidableEq V] {G : SimpleGraph V}

/-- `S` has at least two vertices and no cut vertex (a single edge is allowed). -/
def NS (G : SimpleGraph V) (S : Finset V) : Prop :=
  2 ≤ S.card ∧ ∀ w, Con G (S.erase w)

omit [DecidableEq V] in
lemma con_singleton (a : V) : Con G {a} := by
  refine ⟨singleton_nonempty a, fun A hA hne _ => ?_⟩
  exact (Finset.subset_singleton_iff.1 hA).resolve_left hne.ne_empty

lemma con_union {S T : Finset V} (hS : Con G S) (hT : Con G T) {s t : V} (hs : s ∈ S)
    (ht : t ∈ T) (h : G.Adj s t) : Con G (S ∪ T) := by
  refine ⟨hS.1.mono subset_union_left, fun A hA hne hcl => ?_⟩
  have key : ∀ X : Finset V, Con G X → X ⊆ S ∪ T → (A ∩ X).Nonempty → X ⊆ A := by
    intro X hX hXs hn
    have := hX.2 (A ∩ X) inter_subset_right hn (fun a ha b hb hab => by
      rw [mem_inter] at ha ⊢
      exact ⟨hcl a ha.1 b (hXs hb) hab, hb⟩)
    exact inter_eq_right.1 this
  obtain ⟨a, ha⟩ := hne
  refine subset_antisymm hA (union_subset_iff.2 ?_)
  rcases mem_union.1 (hA ha) with h1 | h1
  · have hSA := key S hS subset_union_left ⟨a, mem_inter.2 ⟨ha, h1⟩⟩
    have htA := hcl s (hSA hs) t (mem_union_right _ ht) h
    exact ⟨hSA, key T hT subset_union_right ⟨t, mem_inter.2 ⟨htA, ht⟩⟩⟩
  · have hTA := key T hT subset_union_right ⟨a, mem_inter.2 ⟨ha, h1⟩⟩
    have hsA := hcl t (hTA ht) s (mem_union_left _ hs) h.symm
    exact ⟨key S hS subset_union_left ⟨s, mem_inter.2 ⟨hsA, hs⟩⟩, hTA⟩

lemma con_path {S : Finset V} (hS : Con G S) {s : V} (hs : s ∈ S) (g : ℕ → V)
    (h0 : G.Adj s (g 0)) (j : ℕ) (hg : ∀ i, i + 1 < j → G.Adj (g i) (g (i + 1))) :
    Con G (S ∪ (range j).image g) := by
  induction j with
  | zero => simpa using hS
  | succ j ih =>
    have h1 := ih (fun i hi => hg i (by omega))
    have h2 : S ∪ (range (j + 1)).image g = (S ∪ (range j).image g) ∪ {g j} := by
      rw [range_add_one, image_insert, union_assoc, union_comm _ {g j}, insert_eq]
    rw [h2]
    rcases j with _ | j
    · exact con_union h1 (con_singleton _) (mem_union_left _ hs) (mem_singleton_self _) h0
    · exact con_union h1 (con_singleton _)
        (mem_union_right _ (mem_image_of_mem g (mem_range.2 (Nat.lt_succ_self j))))
        (mem_singleton_self _) (hg j (by omega))

/-- Adding an ear keeps the absence of cut vertices. -/
lemma ns_ear {S : Finset V} (hS : NS G S) {s t : V} (hs : s ∈ S) (ht : t ∈ S) (hst : s ≠ t)
    (g : ℕ → V) (q : ℕ) (hg : ∀ i < q, G.Adj (g i) (g (i + 1)))
    (hinj : ∀ i ≤ q, ∀ j ≤ q, g i = g j → i = j) (hgS : ∀ i ≤ q, g i ∉ S)
    (h0 : G.Adj s (g 0)) (hq : G.Adj (g q) t) : NS G (S ∪ (range (q + 1)).image g) := by
  refine ⟨hS.1.trans (card_le_card subset_union_left), fun w => ?_⟩
  have hSc : Con G S ∨ w ∈ S := by
    by_cases hw : w ∈ S
    · exact Or.inr hw
    · left; have := hS.2 w; rwa [erase_eq_of_notMem hw] at this
  have hrev : ∀ i, i < q → G.Adj (g (q - i)) (g (q - (i + 1))) := fun i hi => by
    have := (hg (q - (i + 1)) (by omega)).symm
    rwa [show q - (i + 1) + 1 = q - i by omega] at this
  by_cases hw : ∃ j ≤ q, g j = w
  · obtain ⟨j, hj, rfl⟩ := hw
    have hS' := hSc.resolve_right (hgS j hj)
    have h1 := con_path hS' hs g h0 j (fun i hi => hg i (by omega))
    have h2 := con_path h1 (mem_union_left _ ht) (fun i => g (q - i)) (by simpa using hq.symm)
      (q - j) (fun i hi => hrev i (by omega))
    convert h2 using 1
    ext x
    simp only [mem_erase, mem_union, mem_image, mem_range]
    constructor
    · rintro ⟨hx, hx' | ⟨i, hi, rfl⟩⟩
      · exact Or.inl (Or.inl hx')
      · rcases lt_trichotomy i j with h | h | h
        · exact Or.inl (Or.inr ⟨i, h, rfl⟩)
        · exact absurd (by rw [h]) hx
        · exact Or.inr ⟨q - i, by omega, by congr 1; omega⟩
    · rintro ((hx | ⟨i, hi, rfl⟩) | ⟨i, hi, rfl⟩)
      · exact ⟨fun h => hgS j hj (h ▸ hx), Or.inl hx⟩
      · exact ⟨fun h => by have := hinj i (by omega) j hj h; omega, Or.inr ⟨i, by omega, rfl⟩⟩
      · exact ⟨fun h => by have := hinj (q - i) (by omega) j hj h; omega,
          Or.inr ⟨q - i, by omega, rfl⟩⟩
  · have hE : (S ∪ (range (q + 1)).image g).erase w = S.erase w ∪ (range (q + 1)).image g := by
      rw [erase_union_distrib, erase_eq_of_notMem (s := (range (q + 1)).image g)]
      simp only [mem_image, mem_range, not_exists, not_and]
      exact fun i hi h => hw ⟨i, by omega, h⟩
    rw [hE]
    by_cases hsw : s = w
    · have h2 := con_path (hS.2 w) (mem_erase.2 ⟨fun h => hst (hsw.trans h.symm), ht⟩)
        (fun i => g (q - i)) (by simpa using hq.symm) (q + 1) (fun i hi => hrev i (by omega))
      convert h2 using 2
      ext x
      simp only [mem_image, mem_range]
      constructor <;> rintro ⟨i, hi, rfl⟩ <;> exact ⟨q - i, by omega, congrArg g (by omega)⟩
    · exact con_path (hS.2 w) (mem_erase.2 ⟨hsw, hs⟩) g h0 (q + 1) (fun i hi => hg i (by omega))

lemma ns_insert {S : Finset V} (hS : NS G S) {s t x : V} (hs : s ∈ S) (ht : t ∈ S) (hst : s ≠ t)
    (hx : x ∉ S) (h1 : G.Adj x s) (h2 : G.Adj x t) : NS G (insert x S) := by
  have := ns_ear hS hs ht hst (fun _ => x) 0 (by simp) (fun _ _ _ _ _ => by omega)
    (fun _ _ => hx) h1.symm h2
  convert this using 1
  ext z
  simp

lemma ns_insert_two {S : Finset V} (hS : NS G S) {s t x y : V} (hs : s ∈ S) (ht : t ∈ S)
    (hst : s ≠ t) (hx : x ∉ S) (hy : y ∉ S) (h1 : G.Adj s x) (h2 : G.Adj x y) (h3 : G.Adj y t) :
    NS G (insert x (insert y S)) := by
  have := ns_ear hS hs ht hst (fun i => if i = 0 then x else y) 1
    (fun i hi => by obtain rfl : i = 0 := by omega
                    simpa using h2)
    (fun i hi j hj h => by
      have hne := h2.ne
      by_cases hi0 : i = 0 <;> by_cases hj0 : j = 0
      · omega
      · exact absurd (by simpa [hi0, hj0] using h) hne
      · exact absurd (by simpa [hi0, hj0] using h.symm) hne
      · omega)
    (fun i _ => by split <;> assumption) (by simpa using h1) (by simpa using h3)
  convert this using 1
  ext z
  simp only [mem_insert, mem_union, mem_image, mem_range]
  constructor
  · rintro (rfl | rfl | h)
    · exact Or.inr ⟨0, by omega, by simp⟩
    · exact Or.inr ⟨1, by omega, by simp⟩
    · exact Or.inl h
  · rintro (h | ⟨i, _, rfl⟩)
    · exact Or.inr (Or.inr h)
    · split <;> simp

lemma ns_edge {a b : V} (h : G.Adj a b) : NS G {a, b} := by
  refine ⟨(card_pair h.ne).ge, fun w => ?_⟩
  by_cases ha : a = w
  · subst ha
    rw [erase_insert (by simpa using h.ne)]
    exact con_singleton b
  by_cases hb : b = w
  · subst hb
    rw [pair_comm, erase_insert (by simpa using h.ne.symm)]
    exact con_singleton a
  · rw [erase_eq_of_notMem (by simp [Ne.symm ha, Ne.symm hb])]
    have := con_union (con_singleton (G := G) a) (con_singleton b) (mem_singleton_self a)
      (mem_singleton_self b) h
    rwa [← insert_eq] at this

/-- Some vertex set of size `k` has no cut vertex. -/
def Has (G : SimpleGraph V) (k : ℕ) : Prop := ∃ T : Finset V, NS G T ∧ T.card = k

/-- Vertices reachable from the edge `u v` by an ear with one or two inner vertices through `v`. -/
def Flex (G : SimpleGraph V) (u v x : V) : Prop :=
  x ≠ u ∧ G.Adj v x ∧ (G.Adj u x ∨ ∃ y, y ≠ v ∧ G.Adj x y ∧ G.Adj u y)

/-- Flexible vertices that also break parity. -/
def Par (G : SimpleGraph V) (u v x : V) : Prop :=
  x ≠ u ∧ G.Adj v x ∧ (G.Adj u x ∨ ∃ y y', y ≠ y' ∧ y ≠ v ∧ y' ≠ v ∧
    G.Adj x y ∧ G.Adj u y ∧ G.Adj x y' ∧ G.Adj u y')

omit [DecidableEq V] in
lemma Par.flex {u v x : V} (h : Par G u v x) : Flex G u v x := by
  obtain ⟨h1, h2, h3 | ⟨y, _, _, hy, _, h4, h5, _⟩⟩ := h
  · exact ⟨h1, h2, Or.inl h3⟩
  · exact ⟨h1, h2, Or.inr ⟨y, hy, h4, h5⟩⟩

lemma flex_aux {u v : V} (huv : u ≠ v) (F : Finset V) (hF : ∀ x ∈ F, Flex G u v x) :
    ∀ (N : ℕ) (S : Finset V) (z : V), (F \ insert z S).card ≤ N → NS G S → NS G (insert z S) →
      z ∉ S → u ∈ S → v ∈ S → ∀ k, S.card ≤ k → k ≤ (insert z S ∪ F).card → Has G k := by
  intro N
  induction N with
  | zero =>
    intro S z hN hS hzS hz _ _ k hk1 hk2
    have hsub : F ⊆ insert z S := sdiff_eq_empty_iff_subset.1 (card_eq_zero.1 (by omega))
    rw [union_eq_left.2 hsub] at hk2
    have := card_insert_of_notMem hz
    rcases (by omega : k = S.card ∨ k = (insert z S).card) with rfl | rfl
    exacts [⟨S, hS, rfl⟩, ⟨_, hzS, rfl⟩]
  | succ N ih =>
    intro S z hN hS hzS hz hu hv k hk1 hk2
    have hc := card_insert_of_notMem hz
    by_cases hsub : F ⊆ insert z S
    · rw [union_eq_left.2 hsub] at hk2
      rcases (by omega : k = S.card ∨ k = (insert z S).card) with rfl | rfl
      exacts [⟨S, hS, rfl⟩, ⟨_, hzS, rfl⟩]
    obtain ⟨x, hxF, hx⟩ := not_subset.1 hsub
    by_cases h0 : k = S.card
    · exact ⟨S, hS, h0.symm⟩
    by_cases h1 : k = (insert z S).card
    · exact ⟨_, hzS, h1.symm⟩
    have hdec : ∀ T : Finset V, insert z S ⊆ T → x ∈ T → (F \ T).card ≤ N := by
      intro T hT hxT
      have : F \ T ⊂ F \ insert z S := by
        refine (ssubset_iff_of_subset (sdiff_subset_sdiff subset_rfl hT)).2 ⟨x, ?_, ?_⟩
        · exact mem_sdiff.2 ⟨hxF, hx⟩
        · simp [hxT]
      have := card_lt_card this
      omega
    obtain ⟨hxu, hvx, hor⟩ := hF x hxF
    have one : ∀ s ∈ insert z S, s ≠ v → G.Adj x s → Has G k := by
      intro s hs hsv hxs
      have hn := ns_insert hzS hs (mem_insert_of_mem hv) hsv hx hxs hvx.symm
      refine ih (insert z S) x (hdec _ (subset_insert _ _) (mem_insert_self _ _)) hzS hn hx
        (mem_insert_of_mem hu) (mem_insert_of_mem hv) k (by omega) (hk2.trans (card_le_card ?_))
      exact union_subset_union_left (subset_insert _ _)
    rcases hor with hux | ⟨y, hyv, hxy, huy⟩
    · exact one u (mem_insert_of_mem hu) huv hux.symm
    by_cases hy : y ∈ insert z S
    · exact one y hy hyv hxy
    have hxS : x ∉ S := fun h => hx (mem_insert_of_mem h)
    have hyS : y ∉ S := fun h => hy (mem_insert_of_mem h)
    have hn1 := ns_insert_two hS hv hu huv.symm hxS hyS hvx hxy huy.symm
    have hn2 := ns_insert_two hzS (mem_insert_of_mem hv) (mem_insert_of_mem hu) huv.symm hx hy hvx
      hxy huy.symm
    have he : insert z (insert x (insert y S)) = insert x (insert y (insert z S)) := by
      rw [insert_comm z x, insert_comm z y]
    have hzn : z ∉ insert x (insert y S) := by
      simp only [mem_insert, not_or]
      exact ⟨fun h => hx (h ▸ mem_insert_self _ _), fun h => hy (h ▸ mem_insert_self _ _), hz⟩
    have hc2 : (insert x (insert y S)).card = S.card + 2 := by
      rw [card_insert_of_notMem, card_insert_of_notMem hyS]
      simp only [mem_insert, not_or]
      exact ⟨hxy.ne, hxS⟩
    have hsub2 : insert z S ⊆ insert z (insert x (insert y S)) :=
      insert_subset_insert _ ((subset_insert _ _).trans (subset_insert _ _))
    refine ih (insert x (insert y S)) z
      (hdec _ hsub2 (mem_insert_of_mem (mem_insert_self _ _))) hn1 (he ▸ hn2) hzn
      (by simp [hu]) (by simp [hv]) k (by omega) (hk2.trans (card_le_card ?_))
    exact union_subset_union_left hsub2

/-- The interpolation step: all orders from `|S| + 2` to `|S ∪ F|` occur. -/
lemma flex_all {u v xs : V} (huv : u ≠ v) {F S : Finset V} (hF : ∀ x ∈ F, Flex G u v x)
    (hS : NS G S) (hu : u ∈ S) (hv : v ∈ S) (hxs : xs ∉ S) (hp : Par G u v xs)
    {k : ℕ} (h1 : S.card + 2 ≤ k) (h2 : k ≤ (S ∪ F).card) : Has G k := by
  obtain ⟨hxu, hvx, hor⟩ := hp
  have mono : ∀ T : Finset V, S ⊆ T → k ≤ (T ∪ F).card := fun T hT =>
    h2.trans (card_le_card (union_subset_union_left hT))
  have one : ∀ s ∈ S, s ≠ v → G.Adj xs s → Has G k := fun s hs hsv h =>
    flex_aux huv F hF _ S xs le_rfl hS (ns_insert hS hs hv hsv hxs h hvx.symm) hxs hu hv k
      (by omega) (mono _ (subset_insert _ _))
  rcases hor with hux | ⟨y, y', hyy, hyv, hyv', hxy, huy, hxy', huy'⟩
  · exact one u hu huv hux.symm
  by_cases hy : y ∈ S
  · exact one y hy hyv hxy
  by_cases hy' : y' ∈ S
  · exact one y' hy' hyv' hxy'
  have hn1 := ns_insert_two hS hv hu huv.symm hxs hy hvx hxy huy.symm
  have hyn : y' ∉ insert xs (insert y S) := by
    simp only [mem_insert, not_or]
    exact ⟨hxy'.ne.symm, hyy.symm, hy'⟩
  have hn2 := ns_insert hn1 (s := xs) (t := u) (x := y') (by simp) (by simp [hu]) hxu hyn
    hxy'.symm huy'.symm
  have hc2 : (insert xs (insert y S)).card = S.card + 2 := by
    rw [card_insert_of_notMem, card_insert_of_notMem hy]
    simp only [mem_insert, not_or]
    exact ⟨hxy.ne, hxs⟩
  exact flex_aux huv F hF _ _ y' le_rfl hn1 hn2 hyn (by simp [hu]) (by simp [hv]) k (by omega)
    (mono _ (((subset_insert _ _).trans (subset_insert _ _)).trans (subset_insert _ _)))

end Con

/-! ## Geodesics for a (possibly directed) step relation -/

section Geo

/-- A target in `B` can be reached from the vertex in exactly `n` steps. -/
def Rch (r : V → V → Prop) (B : V → Prop) : ℕ → V → Prop
  | 0, x => B x
  | n + 1, x => ∃ y, r x y ∧ Rch r B n y

/-- `f 0, …, f m` is a shortest route from `f 0` to the target `B`. -/
structure Geo (r : V → V → Prop) (B : V → Prop) (m : ℕ) (f : ℕ → V) : Prop where
  step : ∀ i < m, r (f i) (f (i + 1))
  last : B (f m)
  short : ∀ i ≤ m, ∀ t, Rch r B t (f i) → m ≤ i + t

variable {r : V → V → Prop} {B : V → Prop}

lemma rch_route : ∀ (n : ℕ) (x : V), Rch r B n x →
    ∃ f : ℕ → V, f 0 = x ∧ (∀ i < n, r (f i) (f (i + 1))) ∧ B (f n)
  | 0, x, h => ⟨fun _ => x, rfl, by simp, h⟩
  | n + 1, x, ⟨y, hxy, hy⟩ => by
    obtain ⟨f, h0, h1, h2⟩ := rch_route n y hy
    refine ⟨fun i => i.casesOn x f, rfl, fun i hi => ?_, h2⟩
    rcases i with _ | i
    · change r x (f 0); rwa [h0]
    · exact h1 i (by omega)

lemma exists_geo {x : V} (h : ∃ n, Rch r B n x) : ∃ m f, f 0 = x ∧ Geo r B m f := by
  classical
  obtain ⟨f, h0, h1, h2⟩ := rch_route _ _ (Nat.find_spec h)
  refine ⟨Nat.find h, f, h0, h1, h2, fun i hi t ht => ?_⟩
  have : ∀ j ≤ i, Rch r B (j + t) (f (i - j)) := by
    intro j
    induction j with
    | zero => intro _; simpa using ht
    | succ j ih =>
      intro hj
      have hs := h1 (i - (j + 1)) (by omega)
      rw [show i - (j + 1) + 1 = i - j by omega] at hs
      rw [show j + 1 + t = (j + t) + 1 by omega]
      exact ⟨_, hs, ih (by omega)⟩
  have h3 := this i le_rfl
  rw [Nat.sub_self, h0] at h3
  exact Nat.find_min' h h3

variable {m : ℕ} {f : ℕ → V}

lemma Geo.rch (h : Geo r B m f) {i : ℕ} (hi : i ≤ m) : Rch r B (m - i) (f i) := by
  have : ∀ j ≤ m, Rch r B j (f (m - j)) := by
    intro j
    induction j with
    | zero => intro _; exact h.last
    | succ j ih =>
      intro hj
      have hs := h.step (m - (j + 1)) (by omega)
      rw [show m - (j + 1) + 1 = m - j by omega] at hs
      exact ⟨_, hs, ih (by omega)⟩
  have h1 := this (m - i) (by omega)
  rwa [show m - (m - i) = i by omega] at h1

lemma Geo.one (h : Geo r B m f) {i j : ℕ} (hi : i ≤ m) (hj : j ≤ m) (hr : r (f i) (f j)) :
    j ≤ i + 1 := by
  have := h.short i hi (m - j + 1) ⟨_, hr, h.rch hj⟩
  omega

lemma Geo.inj (h : Geo r B m f) {i j : ℕ} (hi : i ≤ m) (hj : j ≤ m) (hf : f i = f j) : i = j := by
  have h1 := h.short i hi (m - j) (hf ▸ h.rch hj)
  have h2 := h.short j hj (m - i) (hf ▸ h.rch hi)
  omega

lemma Geo.two (h : Geo r B m f) {i j : ℕ} (hi : i ≤ m) (hj : j ≤ m) {z : V}
    (h1 : f i = z ∨ r (f i) z) (h2 : f j = z ∨ r z (f j)) : j ≤ i + 2 := by
  rcases h1 with rfl | h1 <;> rcases h2 with h2 | h2
  · have := h.inj hi hj h2.symm; omega
  · have := h.one hi hj h2; omega
  · subst h2; have := h.one hi hj h1; omega
  · have := h.short i hi (m - j + 1 + 1) ⟨_, h1, _, h2, h.rch hj⟩
    omega

/-- Reachability follows from connectedness. -/
lemma Con.rch {G : SimpleGraph V} {S : Finset V} (hS : Con G S)
    (hr : ∀ a ∈ S, ∀ b ∈ S, G.Adj a b → ¬ B b → r b a)
    {y : V} (hy : y ∈ S) (hyB : B y) {x : V} (hx : x ∈ S) : ∃ n, Rch r B n x := by
  classical
  have := hS.2 (S.filter fun x => ∃ n, Rch r B n x) (filter_subset _ _)
    ⟨y, mem_filter.2 ⟨hy, 0, hyB⟩⟩ (fun a ha b hb hab => by
      rw [mem_filter] at ha ⊢
      refine ⟨hb, ?_⟩
      by_cases hbB : B b
      · exact ⟨0, hbB⟩
      · obtain ⟨n, hn⟩ := ha.2
        exact ⟨n + 1, a, hr a ha.1 b hb hab hbB, hn⟩)
  rw [← this] at hx
  exact (mem_filter.1 hx).2

lemma card_le_three_of_window {I : Finset ℕ} (h : ∀ i ∈ I, ∀ j ∈ I, j ≤ i + 2) : I.card ≤ 3 := by
  rcases I.eq_empty_or_nonempty with rfl | hne
  · simp
  · have : I ⊆ Icc (I.min' hne) (I.min' hne + 2) := fun i hi =>
      mem_Icc.2 ⟨min'_le _ _ hi, h _ (min'_mem _ _) _ hi⟩
    have h3 := card_le_card this
    rw [Nat.card_Icc] at h3
    omega

end Geo

/-! ## Averaging: a vertex `u` always has a good neighbour `v` -/

section Count

open scoped Classical

variable [Fintype V] {G : SimpleGraph V} {d : ℕ}

/-- Double counting of closed neighbourhoods. -/
lemma count_idx (hdeg : ∀ v, d ≤ (univ.filter fun w => G.Adj v w).card) (J : Finset ℕ)
    (c : ℕ → V) :
    J.card * (d + 1) ≤ ∑ z, (J.filter fun i => c i = z ∨ G.Adj z (c i)).card := by
  simp_rw [card_filter]
  rw [sum_comm, ← smul_eq_mul]
  refine card_nsmul_le_sum _ _ _ fun i _ => ?_
  rw [← card_filter]
  have : insert (c i) (univ.filter fun w => G.Adj (c i) w) ⊆
      univ.filter fun z => c i = z ∨ G.Adj z (c i) := by
    intro z hz
    simp only [mem_insert, mem_filter, mem_univ, true_and] at hz ⊢
    exact hz.imp Eq.symm fun h => h.symm
  refine le_trans ?_ (card_le_card this)
  rw [card_insert_of_notMem (by simp)]
  exact Nat.add_le_add_right (hdeg _) 1

lemma exists_gadget (hdeg : ∀ v, d ≤ (univ.filter fun w => G.Adj v w).card)
    (hn : 3 * Fintype.card V ≤ d ^ 2) (hd : 4 ≤ d) (Q : Finset V)
    (hQ : ∀ q ∈ Q, (univ.filter fun w => G.Adj q w ∧ w ∉ Q).card ≤ 1) {u : V} (hu : u ∈ Q) :
    ∃ v ∈ Q, G.Adj u v ∧ ∃ b, d + b * (d - 1) ≤ Q.card ∧
      (univ.filter fun x => x ∈ Q ∧ G.Adj v x ∧ x ≠ u ∧ ¬ Flex G u v x).card ≤ b ∧
      2 ≤ (univ.filter fun x => x ∈ Q ∧ Par G u v x).card := by
  set c : V → ℕ := fun x => (univ.filter fun y => G.Adj x y ∧ G.Adj u y).card with hc
  set L := univ.filter fun x => x ∈ Q ∧ x ≠ u ∧ ¬ G.Adj u x with hL
  set N := univ.filter fun v => v ∈ Q ∧ G.Adj u v with hN
  set wt : V → ℕ := fun x => if c x = 1 then 2 else if c x = 2 then 1 else 0 with hwt
  set W : V → ℕ := fun v => ∑ x ∈ L, if G.Adj v x then wt x else 0 with hW
  have hsum : ∑ v ∈ N, W v ≤ L.card * 2 := by
    rw [hW, sum_comm, ← smul_eq_mul]
    refine sum_le_card_nsmul _ _ _ fun x _ => ?_
    rw [← sum_filter, sum_const, smul_eq_mul]
    have h1 : (N.filter fun v => G.Adj v x).card ≤ c x := card_le_card fun v hv => by
      simp only [hN, mem_filter, mem_univ, true_and] at hv ⊢
      exact ⟨hv.2.symm, hv.1.2⟩
    simp only [hwt]
    split_ifs with h2 h3 <;> omega
  have hNc : d ≤ N.card + 1 := by
    have : (univ.filter fun w => G.Adj u w) ⊆ N ∪ univ.filter fun w => G.Adj u w ∧ w ∉ Q := by
      intro w hw
      simp only [hN, mem_union, mem_filter, mem_univ, true_and] at hw ⊢
      tauto
    have h1 := (card_le_card this).trans (card_union_le _ _)
    have := hdeg u
    have := hQ u hu
    omega
  have hQc : 1 + N.card + L.card ≤ Q.card := by
    have h1 : Disjoint N L := disjoint_left.2 fun x hx hx' => by
      simp only [hN, hL, mem_filter, mem_univ, true_and] at hx hx'
      exact hx'.2.2 hx.2
    have h2 : u ∉ N ∪ L := by simp [hN, hL]
    have h3 : insert u (N ∪ L) ⊆ Q := by
      intro x hx
      simp only [hN, hL, mem_insert, mem_union, mem_filter, mem_univ, true_and] at hx
      rcases hx with rfl | hx | hx
      exacts [hu, hx.1, hx.1]
    have h4 := card_le_card h3
    rw [card_insert_of_notMem h2, card_union_of_disjoint h1] at h4
    omega
  obtain ⟨v, hv, hmin⟩ := exists_min_image N W (card_pos.1 (by omega))
  have hNW : N.card * W v ≤ L.card * 2 := by
    rw [← smul_eq_mul]
    exact (card_nsmul_le_sum _ _ _ hmin).trans hsum
  have hvQ : v ∈ Q ∧ G.Adj u v := by simpa [hN] using hv
  set b1 := (L.filter fun x => G.Adj v x ∧ c x = 1).card with hb1
  set b2 := (L.filter fun x => G.Adj v x ∧ c x = 2).card with hb2
  have hb : 2 * b1 + b2 ≤ W v := by
    rw [hb1, hb2, card_filter, card_filter, mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun x _ => ?_
    simp only [hwt]
    split_ifs <;> first | omega | tauto
  have hvc : ∀ x, G.Adj v x → v ∈ univ.filter fun y => G.Adj x y ∧ G.Adj u y := fun x hx => by
    simpa using ⟨hx.symm, hvQ.2⟩
  have hLQ : Q.card ≤ Fintype.card V := card_le_univ Q
  refine ⟨v, hvQ.1, hvQ.2, b1, ?_, card_le_card fun x hx => ?_, ?_⟩
  · have h1 : N.card * b1 ≤ L.card := by nlinarith
    obtain ⟨e, rfl⟩ : ∃ e, d = e + 1 := ⟨d - 1, by omega⟩
    have h2 : e * b1 ≤ N.card * b1 := Nat.mul_le_mul_right _ (by omega)
    rw [Nat.add_sub_cancel, mul_comm b1 e]
    omega
  · simp only [mem_filter, mem_univ, true_and, hL] at hx ⊢
    obtain ⟨hxQ, hvx, hxu, hf⟩ := hx
    refine ⟨⟨hxQ, hxu, fun h => hf ⟨hxu, hvx, Or.inl h⟩⟩, hvx, ?_⟩
    refine card_eq_one.2 ⟨v, eq_singleton_iff_unique_mem.2 ⟨hvc x hvx, fun y hy => ?_⟩⟩
    by_contra hyv
    simp only [mem_filter, mem_univ, true_and] at hy
    exact hf ⟨hxu, hvx, Or.inr ⟨y, hyv, hy.1, hy.2⟩⟩
  · set P := univ.filter fun x => x ∈ Q ∧ Par G u v x with hP
    have hsub : (univ.filter fun x => G.Adj v x) ⊆ {u} ∪ ((univ.filter fun w => G.Adj v w ∧ w ∉ Q) ∪
        (P ∪ ((L.filter fun x => G.Adj v x ∧ c x = 1) ∪
          (L.filter fun x => G.Adj v x ∧ c x = 2)))) := by
      intro x hx
      simp only [hP, hL, mem_union, mem_filter, mem_univ, true_and, mem_singleton] at hx ⊢
      by_cases hxu : x = u
      · exact Or.inl hxu
      by_cases hxQ : x ∉ Q
      · exact Or.inr (Or.inl ⟨hx, hxQ⟩)
      rw [not_not] at hxQ
      by_cases hux : G.Adj u x
      · exact Or.inr (Or.inr (Or.inl ⟨hxQ, hxu, hx, Or.inl hux⟩))
      have hpos : 0 < c x := card_pos.2 ⟨v, hvc x hx⟩
      by_cases h3 : 3 ≤ c x
      · have h4 : 1 < ((univ.filter fun y => G.Adj x y ∧ G.Adj u y).erase v).card := by
          rw [card_erase_of_mem (hvc x hx)]
          change 1 < c x - 1
          omega
        obtain ⟨y, hy, y', hy', hyy⟩ := one_lt_card.1 h4
        simp only [mem_erase, mem_filter, mem_univ, true_and] at hy hy'
        exact Or.inr (Or.inr (Or.inl ⟨hxQ, hxu, hx,
          Or.inr ⟨y, y', hyy, hy.1, hy'.1, hy.2.1, hy.2.2, hy'.2.1, hy'.2.2⟩⟩))
      · rcases (by omega : c x = 1 ∨ c x = 2) with h | h
        · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨hxQ, hxu, hux⟩, hx, h⟩)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨⟨hxQ, hxu, hux⟩, hx, h⟩)))
    have h1 := card_le_card hsub
    have h2 := hdeg v
    have h3 := hQ v hvQ.1
    have h4 : d ≤ 1 + (1 + (P.card + (b1 + b2))) := by
      refine h2.trans (h1.trans ?_)
      refine (card_union_le _ _).trans (Nat.add_le_add (card_singleton u).le ?_)
      refine (card_union_le _ _).trans (Nat.add_le_add h3 ?_)
      exact (card_union_le _ _).trans (Nat.add_le_add le_rfl (card_union_le _ _))
    by_contra hlt
    obtain ⟨e, rfl⟩ : ∃ e, d = e + 4 := ⟨d - 4, by omega⟩
    have h5 : (e + 3) * (e + 1) ≤ N.card * W v := Nat.mul_le_mul (by omega) (by omega)
    nlinarith

end Count

/-! ## Arithmetic -/

section Arith

lemma ar_b {d b z n : ℕ} (h1 : d + b * (d - 1) + z ≤ n) (hz : 4 ≤ z) (hn : 3 * n ≤ d ^ 2) :
    6 ≤ d ∧ 3 * b + 3 ≤ d := by
  have hd : 6 ≤ d := by
    by_contra h
    have : 3 * d + 12 ≤ d ^ 2 := by
      have := Nat.zero_le (b * (d - 1)); omega
    have h5 : d ≤ 5 := by omega
    interval_cases d <;> omega
  refine ⟨hd, ?_⟩
  obtain ⟨e, rfl⟩ : ∃ e, d = e + 6 := ⟨d - 6, by omega⟩
  simp only [show e + 6 - 1 = e + 5 by omega] at h1
  by_contra h
  have h2 : e + 4 ≤ 3 * b := by omega
  nlinarith [Nat.mul_le_mul_right (e + 5) h2]

lemma ar_closed {d b z n j : ℕ} (h1 : d + b * (d - 1) + z ≤ n) (hz : 4 ≤ z)
    (hn : 3 * n ≤ d ^ 2) (hj : d ≤ j + 2 + b) (h2 : j * (d + 1) + 2 ≤ n + 4 * j) : False := by
  obtain ⟨hd, hb⟩ := ar_b h1 hz hn
  obtain ⟨e, rfl⟩ : ∃ e, d = e + 6 := ⟨d - 6, by omega⟩
  simp only [show e + 6 - 1 = e + 5 by omega] at h1
  have h3 : (e + 4) * (e + 3) ≤ (j + b) * (e + 3) := Nat.mul_le_mul_right _ (by omega)
  rcases b with _ | b
  · nlinarith
  · obtain ⟨g, rfl⟩ : ∃ g, e = 3 * b + g := ⟨e - 3 * b, by omega⟩
    nlinarith [Nat.zero_le (b * g), Nat.zero_le (b * b), Nat.zero_le (g * g)]

lemma ar_len {d n m k : ℕ} (hd : 6 ≤ d) (hn : 3 * n ≤ d ^ 2)
    (h : (m + k) * (d + 1) + 6 ≤ 3 * n + m + (m + 1)) : m + k ≤ d := by
  by_contra hc
  obtain ⟨e, rfl⟩ : ∃ e, d = e + 6 := ⟨d - 6, by omega⟩
  obtain ⟨g, hg⟩ : ∃ g, m + k = e + 7 + g := ⟨m + k - (e + 7), by omega⟩
  have : m ≤ e + 7 + g := by omega
  rw [hg] at h
  nlinarith [Nat.zero_le (e * g)]

/-- Too few chords contradict the volume bound when the order is at most `d + 1`. -/
lemma ar_chord {d b n t j a N : ℕ} (hd : 6 ≤ d) (hb : 3 * b + 3 ≤ d) (hn : 3 * n ≤ d ^ 2)
    (htd : t + 1 ≤ d) (hJ : t ≤ j + 1) (hN : t * d ≤ N + t * t)
    (hc : j * (d + 1) + 6 + 2 * N ≤ 3 * n + a + (a + 1))
    (ha : (d ≤ t + b ∧ a ≤ b + 2) ∨ (d ≤ t + b + 1 ∧ a ≤ 1)) : False := by
  obtain ⟨i, rfl⟩ : ∃ i, d = t + (i + 1) := ⟨d - t - 1, by omega⟩
  have h1 : t * (t + (i + 1) + 1) ≤ (j + 1) * (t + (i + 1) + 1) := Nat.mul_le_mul_right _ hJ
  have h2 : (i + 1) * (t + i) ≤ 2 * a + (i + 1) * (2 * (i + 1)) := by nlinarith
  rcases ha with ⟨h3, h4⟩ | ⟨h3, h4⟩
  · obtain ⟨g, rfl⟩ : ∃ g, b = i + 1 + g := ⟨b - (i + 1), by omega⟩
    obtain ⟨f, hf⟩ : ∃ f, t = 2 * i + 5 + 3 * g + f := ⟨t - (2 * i + 5 + 3 * g), by omega⟩
    subst hf
    nlinarith [Nat.zero_le (i * g), Nat.zero_le (i * f)]
  · obtain ⟨g, hg⟩ : ∃ g, b = i + g := ⟨b - i, by omega⟩
    subst hg
    obtain ⟨f, hf⟩ : ∃ f, t = 2 * i + 2 + 3 * g + f := ⟨t - (2 * i + 2 + 3 * g), by omega⟩
    subst hf
    nlinarith [Nat.zero_le (i * g), Nat.zero_le (i * f)]

lemma ar_ear {d b n q w t z : ℕ} (hd : 6 ≤ d) (hn : 3 * n ≤ d ^ 2) (hq : d + b * (d - 1) ≤ q)
    (hz : q + z = n) (ht : 2 ≤ t) (h : w * (d + 1) + 3 * t ≤ 3 * z + q + 2) :
    w + 1 + b + 3 ≤ d := by
  by_contra hc
  obtain ⟨e, rfl⟩ : ∃ e, d = e + 6 := ⟨d - 6, by omega⟩
  simp only [show e + 6 - 1 = e + 5 by omega] at hq
  have h1 : (e + 3) * (e + 7) ≤ (w + b) * (e + 7) := Nat.mul_le_mul_right _ (by omega)
  nlinarith [Nat.zero_le (b * e)]

end Arith

/-! ## The frame: a closed set `Z`, an edge `u v` outside it and a geodesic cycle through both -/

section Frame

open scoped Classical

variable {G : SimpleGraph V}

/-- `x, u, c 0 = v, …, c (m + k) = x` is a cycle; `c i` lies outside `Z` exactly for `i < m`. -/
structure Frame (G : SimpleGraph V) (Z : Finset V) (x u v : V) (m k : ℕ) (c : ℕ → V) : Prop where
  hm : 1 ≤ m
  hk : 1 ≤ k
  zero : c 0 = v
  last : c (m + k) = x
  adj : ∀ i < m + k, G.Adj (c i) (c (i + 1))
  inj : ∀ i ≤ m + k, ∀ j ≤ m + k, c i = c j → i = j
  out : ∀ i < m, c i ∉ Z ∧ c i ≠ u
  inn : ∀ i, m ≤ i → i ≤ m + k → c i ∈ Z
  three : ∀ z, z ≠ u → z ≠ x →
    ((range (m + k)).filter fun i => c i = z ∨ G.Adj z (c i)).card ≤ 3
  far : ∀ z, z ∉ Z → z ≠ u → ∀ y ∈ Z, y ≠ x → G.Adj z y → ∀ i < m,
    (c i = z ∨ G.Adj z (c i)) → m ≤ i + 2
  nbr : ∀ i < m, G.Adj v (c i) → i = 1
  short : 2 ≤ m → ∀ y ∈ Z, G.Adj v y → y = x
  end_nbr : ∀ i, m ≤ i → i < m + k → (c i = x ∨ G.Adj x (c i)) → i + 1 = m + k

lemma exists_start [Fintype V] (hG : NS G univ) {Z : Finset V} (hZ : 2 ≤ Z.card)
    (hq : ∃ q, q ∉ Z) : ∃ x ∈ Z, ∃ u, u ∉ Z ∧ G.Adj x u ∧ ∀ v, v ∉ Z → G.Adj u v →
      ∃ n, Rch (fun a b => G.Adj a b ∧ b ≠ u ∧ b ≠ x) (fun y => y ∈ Z ∧ y ≠ x) n v := by
  obtain ⟨w, hw, w', hw', hww⟩ := one_lt_card.1 (by omega : 1 < Z.card)
  obtain ⟨q, hq⟩ := hq
  have hedge : ∃ x ∈ Z, ∃ u, u ∉ Z ∧ G.Adj x u := by
    by_contra hno
    push Not at hno
    have := (hG.2 w).2 (Z.erase w) (erase_subset_erase _ (subset_univ _))
      ⟨w', mem_erase.2 ⟨hww.symm, hw'⟩⟩ (fun a ha b hb hab => by
        rw [mem_erase] at ha hb ⊢
        refine ⟨hb.1, ?_⟩
        by_contra hbZ
        exact hno a ha.2 b hbZ hab)
    have hqm : q ∈ univ.erase w := mem_erase.2 ⟨fun h => hq (h ▸ hw), mem_univ _⟩
    rw [← this] at hqm
    exact hq (mem_erase.1 hqm).2
  obtain ⟨x, hx, u₀, hu₀, hxu₀⟩ := hedge
  set r : V → V → Prop := fun a b => G.Adj a b ∧ b ≠ x with hr
  set B : V → Prop := fun y => y ∈ Z ∧ y ≠ x with hB
  obtain ⟨y₀, hy₀, hy₀x⟩ : ∃ y ∈ Z, y ≠ x := by
    by_cases h : w = x
    · exact ⟨w', hw', fun h' => hww (h.trans h'.symm)⟩
    · exact ⟨w, hw, h⟩
  have hreach : ∀ a, a ≠ x → ∃ n, Rch r B n a := fun a ha =>
    (hG.2 x).rch (fun a ha b _ hab _ => ⟨hab.symm, (mem_erase.1 ha).1⟩)
      (mem_erase.2 ⟨hy₀x, mem_univ y₀⟩) ⟨hy₀, hy₀x⟩ (mem_erase.2 ⟨ha, mem_univ _⟩)
  set D : V → ℕ := fun a => sInf {n | Rch r B n a} with hD
  obtain ⟨u, hu, hmax⟩ := exists_max_image (univ.filter fun a => a ∉ Z ∧ G.Adj x a) D
    ⟨u₀, by simp [hu₀, hxu₀]⟩
  simp only [mem_filter, mem_univ, true_and] at hu hmax
  refine ⟨x, hx, u, hu.1, hu.2, fun v hv huv => ?_⟩
  by_contra hno
  set r' : V → V → Prop := fun a b => G.Adj a b ∧ b ≠ u ∧ b ≠ x with hr'
  set A := univ.filter fun a => a ≠ u ∧ a ≠ x ∧ ¬ ∃ n, Rch r' B n a with hA
  have hvA : v ∈ A := by
    simp only [hA, mem_filter, mem_univ, true_and]
    exact ⟨huv.ne.symm, fun h => hv (h ▸ hx), hno⟩
  have hpull : ∀ a ∈ A, ∀ b, G.Adj a b → b ≠ u → b ≠ x → b ∈ A := by
    intro a ha b hab hbu hbx
    simp only [hA, mem_filter, mem_univ, true_and] at ha ⊢
    exact ⟨hbu, hbx, fun ⟨n, hn⟩ => ha.2.2 ⟨n + 1, b, ⟨hab, hbu, hbx⟩, hn⟩⟩
  have hexit : ∃ a ∈ A, G.Adj a x := by
    by_contra hnx
    push Not at hnx
    have := (hG.2 u).2 A (fun a ha => mem_erase.2
      ⟨by simp only [hA, mem_filter] at ha; exact ha.2.1, mem_univ _⟩) ⟨v, hvA⟩
      (fun a ha b hb hab => hpull a ha b hab (mem_erase.1 hb).1 fun h => hnx a ha (h ▸ hab))
    have hxm : x ∈ univ.erase u := mem_erase.2 ⟨hu.2.ne, mem_univ _⟩
    rw [← this] at hxm
    simp [hA] at hxm
  obtain ⟨a, haA, hax⟩ := hexit
  have haZ : a ∉ Z := fun h => by
    simp only [hA, mem_filter, mem_univ, true_and] at haA
    exact haA.2.2 ⟨0, h, haA.2.1⟩
  have hthrough : ∀ t, ∀ a ∈ A, Rch r B t a → ∃ t' < t, Rch r B t' u := by
    intro t
    induction t with
    | zero =>
      intro a ha h
      simp only [hA, mem_filter, mem_univ, true_and] at ha
      exact absurd ⟨0, h⟩ ha.2.2
    | succ t ih =>
      rintro a ha ⟨y, ⟨hay, hyx⟩, hy⟩
      by_cases hyu : y = u
      · exact ⟨t, by omega, hyu ▸ hy⟩
      · obtain ⟨t', ht', h⟩ := ih y (hpull a ha y hay hyu hyx) hy
        exact ⟨t', by omega, h⟩
  have hax' : a ≠ x := hax.ne
  obtain ⟨t', ht', h⟩ := hthrough (D a) a haA (Nat.sInf_mem (s := {n | Rch r B n a}) (hreach a hax'))
  have h1 : D u ≤ t' := Nat.sInf_le h
  have h2 := hmax a ⟨haZ, hax.symm⟩
  omega

lemma exists_frame {Z : Finset V} (hZ : NS G Z)
    (hcl : ∀ q, q ∉ Z → ∀ y ∈ Z, ∀ y' ∈ Z, G.Adj q y → G.Adj q y' → y = y')
    {x u v : V} (hx : x ∈ Z) (hv : v ∉ Z) (huv : G.Adj u v) (hu : u ∉ Z)
    (hreach : ∃ n, Rch (fun a b => G.Adj a b ∧ b ≠ u ∧ b ≠ x) (fun y => y ∈ Z ∧ y ≠ x) n v) :
    ∃ m k c, Frame G Z x u v m k c := by
  obtain ⟨m, r, hr0, hr⟩ := exists_geo hreach
  have hZc : Con G Z := by have := hZ.2 u; rwa [erase_eq_of_notMem hu] at this
  obtain ⟨k, p, hp0, hp⟩ := exists_geo
    (hZc.rch (r := fun a b => G.Adj a b ∧ b ∈ Z) (B := fun y => y = x)
      (fun a ha b _ hab _ => ⟨hab.symm, ha⟩) hx rfl hr.last.1)
  have hrout : ∀ i < m, r i ∉ Z ∧ r i ≠ u ∧ r i ≠ x := by
    intro i hi
    have hne : r i ≠ u ∧ r i ≠ x := by
      rcases i with _ | i
      · rw [hr0]; exact ⟨huv.ne.symm, fun h => hv (h ▸ hx)⟩
      · exact (hr.step i (by omega)).2
    refine ⟨fun h => ?_, hne⟩
    have := hr.short i hi.le 0 ⟨h, hne.2⟩
    omega
  have hm : 1 ≤ m := by
    rcases Nat.eq_zero_or_pos m with h | h
    · exact absurd hr.last.1 (by rw [h, hr0]; exact hv)
    · exact h
  have hk : 1 ≤ k := by
    rcases Nat.eq_zero_or_pos k with h | h
    · exact absurd hp.last (by rw [h, hp0]; exact hr.last.2)
    · exact h
  have hpin : ∀ i ≤ k, p i ∈ Z := by
    intro i hi
    rcases i with _ | i
    · rw [hp0]; exact hr.last.1
    · exact (hp.step i (by omega)).2
  have hpx : ∀ i < k, p i ≠ x := fun i hi h => by
    have := hp.short i hi.le 0 h; omega
  have hfar : ∀ z, z ∉ Z → z ≠ u → ∀ y ∈ Z, y ≠ x → G.Adj z y → ∀ i < m,
      (r i = z ∨ G.Adj z (r i)) → m ≤ i + 2 := by
    intro z hz hzu y hy hyx hzy i hi h
    have hyu : y ≠ u := fun h => hu (h ▸ hy)
    rcases h with h | h
    · have := hr.short i hi.le 1 ⟨y, ⟨h ▸ hzy, hyu, hyx⟩, hy, hyx⟩
      omega
    · exact hr.short i hi.le 2
        ⟨z, ⟨h.symm, hzu, fun h => hz (h ▸ hx)⟩, y, ⟨hzy, hyu, hyx⟩, hy, hyx⟩
  refine ⟨m, k, fun i => if i < m then r i else p (i - m), hm, hk, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_⟩
  · simp only [show 0 < m by omega, ite_true, hr0]
  · simp only [show ¬ m + k < m by omega, ite_false, Nat.add_sub_cancel_left]; exact hp.last
  · intro i hi
    by_cases h1 : i + 1 < m
    · rw [ite_eq_left (by omega), ite_eq_left h1]; exact (hr.step i (by omega)).1
    by_cases h2 : i < m
    · rw [ite_eq_left h2, ite_eq_right h1, show i + 1 - m = 0 by omega, hp0]
      have := (hr.step i h2).1
      rwa [show i + 1 = m by omega] at this
    · rw [ite_eq_right h2, ite_eq_right h1, show i + 1 - m = i - m + 1 by omega]
      exact (hp.step (i - m) (by omega)).1
  · intro i hi j hj h
    split_ifs at h with h1 h2 h2
    · exact hr.inj h1.le h2.le h
    · exact absurd (hpin (j - m) (by omega)) (h ▸ (hrout i h1).1)
    · exact absurd (hpin (i - m) (by omega)) (h ▸ (hrout j h2).1)
    · have := hp.inj (by omega) (by omega) h; omega
  · intro i hi
    simp only [ite_eq_left hi]
    exact ⟨(hrout i hi).1, (hrout i hi).2.1⟩
  · intro i hi hi'
    simp only [show ¬ i < m by omega, ite_false]
    exact hpin _ (by omega)
  · intro z hzu hzx
    by_cases hzZ : z ∈ Z
    · by_cases hex : ∃ i < m, G.Adj z (r i)
      · obtain ⟨i, hi, hzi⟩ := hex
        have h1 : ∀ i < m, G.Adj z (r i) → m = i + 1 := fun i hi h => by
          have := hr.short i hi.le 1 ⟨z, ⟨h.symm, hzu, hzx⟩, hzZ, hzx⟩
          omega
        have hz0 : z = p 0 := by
          have h2 := (hr.step i hi).1
          rw [← h1 i hi hzi] at h2
          rw [hp0]
          exact hcl _ (hrout i hi).1 z hzZ _ hr.last.1 hzi.symm h2
        refine le_trans (card_le_card (t := {m - 1, m, m + 1}) fun j hj => ?_) card_le_three
        simp only [mem_filter, mem_range, mem_insert, mem_singleton] at hj ⊢
        by_cases hjm : j < m
        · simp only [ite_eq_left hjm] at hj
          have := h1 j hjm (hj.2.resolve_left fun h => (hrout j hjm).1 (h ▸ hzZ))
          omega
        · simp only [ite_eq_right hjm] at hj
          have h3 : j - m ≤ 1 := by
            rcases hj.2 with h | h
            · have := hp.inj (i := j - m) (j := 0) (by omega) (by omega) (h.trans hz0); omega
            · exact hp.one (i := 0) (by omega) (by omega) ⟨hz0 ▸ h, hpin _ (by omega)⟩
          omega
      · push Not at hex
        refine card_le_three_of_window fun i hi j hj => ?_
        simp only [mem_filter, mem_range] at hi hj
        have h1 : ∀ i, (((if i < m then r i else p (i - m)) = z) ∨
            G.Adj z (if i < m then r i else p (i - m))) → ¬ i < m := by
          intro i hi him
          simp only [ite_eq_left him] at hi
          exact hi.elim (fun h => (hrout i him).1 (h ▸ hzZ)) (hex i him)
        have hi1 := h1 i hi.2
        have hj1 := h1 j hj.2
        simp only [ite_eq_right hi1, ite_eq_right hj1] at hi hj
        have := hp.two (i := i - m) (j := j - m) (z := z) (by omega) (by omega)
          (hi.2.imp id fun h => ⟨h.symm, hzZ⟩) (hj.2.imp id fun h => ⟨h, hpin _ (by omega)⟩)
        omega
    · by_cases hex : ∃ j < k, G.Adj z (p j)
      · obtain ⟨j, hj, hzj⟩ := hex
        refine le_trans (card_le_card (t := {m - 2, m - 1, m + j}) fun i hi => ?_) card_le_three
        simp only [mem_filter, mem_range, mem_insert, mem_singleton] at hi ⊢
        by_cases him : i < m
        · simp only [ite_eq_left him] at hi
          have := hfar z hzZ hzu _ (hpin j hj.le) (hpx j hj) hzj i him hi.2
          omega
        · simp only [ite_eq_right him] at hi
          have h1 := hi.2.resolve_left fun h => hzZ (h ▸ hpin _ (by omega))
          have := hp.inj (by omega) hj.le
            (hcl z hzZ _ (hpin (i - m) (by omega)) _ (hpin j hj.le) h1 hzj)
          omega
      · push Not at hex
        refine card_le_three_of_window fun i hi j hj => ?_
        simp only [mem_filter, mem_range] at hi hj
        have h1 : ∀ i < m + k, (((if i < m then r i else p (i - m)) = z) ∨
            G.Adj z (if i < m then r i else p (i - m))) → i < m := by
          intro i hi h
          by_contra him
          simp only [ite_eq_right him] at h
          exact h.elim (fun h => hzZ (h ▸ hpin _ (by omega))) (hex (i - m) (by omega))
        have hi1 := h1 i hi.1 hi.2
        have hj1 := h1 j hj.1 hj.2
        simp only [ite_eq_left hi1, ite_eq_left hj1] at hi hj
        exact hr.two hi1.le hj1.le (hi.2.imp id fun h => ⟨h.symm, hzu, hzx⟩)
          (hj.2.imp id fun h => ⟨h, (hrout j hj1).2⟩)
  · intro z hz hzu y hy hyx hzy i hi h
    simp only [ite_eq_left hi] at h
    exact hfar z hz hzu y hy hyx hzy i hi h
  · intro i hi h
    simp only [ite_eq_left hi] at h
    have h1 := hr.one (i := 0) (j := i) (by omega) hi.le ⟨hr0 ▸ h, (hrout i hi).2⟩
    rcases i with _ | i
    · exact absurd h (by rw [hr0]; exact G.loopless.irrefl v)
    · omega
  · intro h2 y hy hvy
    by_contra hyx
    have := hr.short 0 (by omega) 1
      ⟨y, ⟨hr0 ▸ hvy, fun h => hu (h ▸ hy), hyx⟩, hy, hyx⟩
    omega
  · intro i hi hi' h
    simp only [show ¬ i < m by omega, ite_false] at h
    have h1 := h.resolve_left (hpx _ (by omega))
    have := hp.one (i := i - m) (j := k) (by omega) le_rfl
      ⟨by rw [show p k = x from hp.last]; exact h1.symm, hpin k le_rfl⟩
    omega

lemma ns_cycle {u v : V} (huv : G.Adj u v) (g : ℕ → V) (q : ℕ) (hq : 1 ≤ q) (h0 : g 0 = v)
    (hg : ∀ i < q, G.Adj (g i) (g (i + 1))) (hinj : ∀ i ≤ q, ∀ j ≤ q, g i = g j → i = j)
    (hu : ∀ i ≤ q, g i ≠ u) (hl : G.Adj (g q) u) :
    NS G (insert u ((range (q + 1)).image g)) ∧
      (insert u ((range (q + 1)).image g)).card = q + 2 := by
  constructor
  · have := ns_ear (ns_edge huv) (s := v) (t := u) (by simp) (by simp) huv.ne.symm
      (fun i => g (i + 1)) (q - 1) (fun i hi => hg _ (by omega))
      (fun i hi j hj h => by have := hinj _ (by omega) _ (by omega) h; omega)
      (fun i hi h => by
        rcases mem_insert.1 h with h | h
        · exact hu _ (by omega) h
        · have := hinj _ (by omega) 0 (by omega) ((mem_singleton.1 h).trans h0.symm); omega)
      (by have := hg 0 hq; rwa [h0] at this) (by rwa [show q - 1 + 1 = q by omega])
    convert this using 1
    ext z
    simp only [mem_insert, mem_image, mem_range, mem_union, mem_singleton]
    constructor
    · rintro (h | ⟨i, hi, rfl⟩)
      · exact Or.inl (Or.inl h)
      · rcases i with _ | i
        · exact Or.inl (Or.inr h0)
        · exact Or.inr ⟨i, by omega, rfl⟩
    · rintro ((h | h) | ⟨i, hi, rfl⟩)
      · exact Or.inl h
      · exact Or.inr ⟨0, by omega, h0.trans h.symm⟩
      · exact Or.inr ⟨i + 1, by omega, rfl⟩
  · rw [card_insert_of_notMem, card_image_of_injOn, card_range]
    · intro i hi j hj h
      simp only [coe_range, Set.mem_Iio] at hi hj
      exact hinj i (by omega) j (by omega) h
    · simp only [mem_image, mem_range, not_exists, not_and]
      exact fun i hi => hu i (by omega)

end Frame

/-! ## The main step: from order `|Z|` to order `|Z| + 1` -/

section Main

open scoped Classical

variable [Fintype V] {G : SimpleGraph V} {d : ℕ}

lemma main_step (hdeg : ∀ v, d ≤ (univ.filter fun w => G.Adj v w).card)
    (hn : 3 * Fintype.card V ≤ d ^ 2) (hG : NS G univ) {Z : Finset V} (hZ : NS G Z)
    (hZ4 : 4 ≤ Z.card) (hq : ∃ q, q ∉ Z) : Has G (Z.card + 1) := by
  by_contra hno
  have hcl : ∀ q, q ∉ Z → ∀ y ∈ Z, ∀ y' ∈ Z, G.Adj q y → G.Adj q y' → y = y' := by
    intro q hq y hy y' hy' h1 h2
    by_contra hne
    exact hno ⟨_, ns_insert hZ hy hy' hne hq h1 h2, card_insert_of_notMem hq⟩
  set Q := univ \ Z with hQdef
  have hmQ : ∀ a, a ∈ Q ↔ a ∉ Z := by simp [hQdef]
  have hQ : ∀ q ∈ Q, (univ.filter fun w => G.Adj q w ∧ w ∉ Q).card ≤ 1 := by
    intro q hq
    refine card_le_one.2 fun a ha a' ha' => ?_
    simp only [mem_filter, mem_univ, true_and, hmQ, not_not] at ha ha' hq
    exact hcl q hq a ha.2 a' ha'.2 ha.1 ha'.1
  have hcard : Q.card + Z.card = Fintype.card V := card_sdiff_add_card_eq_card (subset_univ Z)
  have hlt : Z.card < Fintype.card V := by
    obtain ⟨q, hq⟩ := hq
    have := card_pos.2 ⟨q, (hmQ q).2 hq⟩
    omega
  have hd4 : 4 ≤ d := by
    by_contra h
    have : d ≤ 3 := by omega
    interval_cases d <;> omega
  obtain ⟨x, hx, u, hu, hxu, hstart⟩ := exists_start hG (by omega) hq
  obtain ⟨v, hvQ, huv, b, hbQ, hbB, hbP⟩ := exists_gadget hdeg hn hd4 Q hQ ((hmQ u).2 hu)
  have hv : v ∉ Z := (hmQ v).1 hvQ
  obtain ⟨m, k, c, F⟩ := exists_frame hZ hcl hx hv huv hu (hstart v hv huv)
  obtain ⟨hd, hb⟩ := ar_b (b := b) (n := Fintype.card V) (z := Z.card) (by omega) hZ4 hn
  have hm := F.hm
  have hk := F.hk
  have hux : ∀ y ∈ Z, G.Adj u y → y = x := fun y hy h => hcl u hu y hy x hx h hxu.symm
  have hux' : u ≠ x := hxu.ne.symm
  have hcu : ∀ i ≤ m + k, c i ≠ u := by
    intro i hi
    by_cases him : i < m
    · exact (F.out i him).2
    · exact fun h => hu (h ▸ F.inn i (by omega) hi)
  set Fl := univ.filter fun y => Flex G u v y with hFl
  have hFl' : ∀ y ∈ Fl, Flex G u v y := fun y hy => (mem_filter.1 hy).2
  have hfin : ∀ S, NS G S → u ∈ S → v ∈ S → (∀ y ∈ S, y ∈ Z ∨ y = u ∨ ∃ i < m, y = c i) →
      S.card + 2 ≤ Z.card + 1 → Z.card + b + 4 ≤ S.card + d → False := by
    intro S hS huS hvS hst h1 h2
    have hc1 : ∀ y ∈ S, y ∉ Z → y ≠ u → G.Adj v y → y = c 1 := by
      intro y hy hyZ hyu hvy
      rcases hst y hy with h | h | ⟨i, hi, rfl⟩
      · exact absurd h hyZ
      · exact absurd h hyu
      · rw [F.nbr i hi hvy]
    have hsub : (univ.filter fun y => G.Adj v y) ⊆ {u} ∪ ((univ.filter fun w => G.Adj v w ∧ w ∉ Q) ∪
        ({c 1} ∪ ((univ.filter fun y => y ∈ Q ∧ G.Adj v y ∧ y ≠ u ∧ ¬ Flex G u v y) ∪
          (Fl \ S)))) := by
      intro y hy
      simp only [hFl, hmQ, mem_union, mem_filter, mem_univ, true_and, mem_singleton, mem_sdiff,
        not_not] at hy ⊢
      by_cases hyu : y = u
      · exact Or.inl hyu
      by_cases hyZ : y ∈ Z
      · exact Or.inr (Or.inl ⟨hy, hyZ⟩)
      by_cases hyf : Flex G u v y
      · by_cases hyS : y ∈ S
        · exact Or.inr (Or.inr (Or.inl (hc1 y hyS hyZ hyu hy)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨hyf, hyS⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hyZ, hy, hyu, hyf⟩)))
    have h3 : d ≤ 1 + (1 + (1 + (b + (Fl \ S).card))) := by
      refine (hdeg v).trans ((card_le_card hsub).trans ?_)
      refine (card_union_le _ _).trans (Nat.add_le_add (card_singleton u).le ?_)
      refine (card_union_le _ _).trans (Nat.add_le_add (hQ v hvQ) ?_)
      refine (card_union_le _ _).trans (Nat.add_le_add (card_singleton _).le ?_)
      exact (card_union_le _ _).trans (Nat.add_le_add hbB le_rfl)
    have h4 : (S ∪ Fl).card = S.card + (Fl \ S).card := by
      rw [← union_sdiff_self_eq_union, card_union_of_disjoint disjoint_sdiff]
    obtain ⟨p, hp, hpS⟩ : ∃ p, Par G u v p ∧ p ∉ S := by
      by_contra hcon
      push Not at hcon
      have : (univ.filter fun y => y ∈ Q ∧ Par G u v y) ⊆ {c 1} := fun y hy => by
        simp only [mem_filter, mem_univ, true_and, hmQ] at hy
        exact mem_singleton.2 (hc1 y (hcon y hy.2) hy.1 hy.2.1 hy.2.2.1)
      have := card_le_card this
      rw [card_singleton] at this
      omega
    exact hno (flex_all huv.ne hFl' hS huS hvS hpS hp h1 (by omega))
  -- the gadget alone
  have hFlc : Fl.card + 2 ≤ Z.card := by
    by_contra hcon
    obtain ⟨p, hp⟩ := card_pos.1 (by omega : 0 < (univ.filter fun y => y ∈ Q ∧ Par G u v y).card)
    have hp : Par G u v p := (mem_filter.1 hp).2.2
    have h1 : Disjoint {u, v} Fl := by
      refine disjoint_left.2 fun y hy hy' => ?_
      have := hFl' y hy'
      rcases mem_insert.1 hy with h | h
      · exact this.1 h
      · exact this.2.1.ne (mem_singleton.1 h).symm
    refine hno (flex_all huv.ne hFl' (ns_edge huv) (by simp) (by simp) (xs := p) ?_ hp ?_ ?_)
    · simp only [mem_insert, mem_singleton, not_or]
      exact ⟨hp.1, hp.2.1.ne.symm⟩
    · rw [card_pair huv.ne]; omega
    · rw [card_union_of_disjoint h1, card_pair huv.ne]; omega
  have hlow : d ≤ Z.card + b ∧ (2 ≤ m → d + 1 ≤ Z.card + b) := by
    have hsub : (univ.filter fun y => G.Adj v y) ⊆ {u} ∪
        ((univ.filter fun y => y ∈ Q ∧ G.Adj v y ∧ y ≠ u ∧ ¬ Flex G u v y) ∪
          (Fl ∪ univ.filter fun w => (G.Adj v w ∧ w ∉ Q) ∧ ¬ Flex G u v w)) := by
      intro y hy
      simp only [hFl, mem_union, mem_filter, mem_univ, true_and, mem_singleton] at hy ⊢
      tauto
    have h1 : d ≤ 1 + (b + (Fl.card +
        (univ.filter fun w => (G.Adj v w ∧ w ∉ Q) ∧ ¬ Flex G u v w).card)) := by
      refine (hdeg v).trans ((card_le_card hsub).trans ?_)
      refine (card_union_le _ _).trans (Nat.add_le_add (card_singleton u).le ?_)
      exact (card_union_le _ _).trans (Nat.add_le_add hbB (card_union_le _ _))
    constructor
    · have h2 : (univ.filter fun w => (G.Adj v w ∧ w ∉ Q) ∧ ¬ Flex G u v w).card ≤ 1 := by
        refine le_trans (card_le_card fun w hw => ?_) (hQ v hvQ)
        simp only [mem_filter] at hw ⊢
        exact ⟨hw.1, hw.2.1⟩
      omega
    · intro h2m
      have h2 : (univ.filter fun w => (G.Adj v w ∧ w ∉ Q) ∧ ¬ Flex G u v w) = ∅ := by
        refine filter_eq_empty_iff.2 fun w _ hw => ?_
        have hwZ : w ∈ Z := by simpa [hmQ] using hw.1.2
        have hwx := F.short h2m w hwZ hw.1.1
        exact hw.2 ⟨fun h => hu (h ▸ hwZ), hw.1.1, Or.inl (hwx ▸ hxu.symm)⟩
      rw [h2, card_empty] at h1
      omega
  -- a cycle-like set of order `|Z|` would be closed, which is impossible by volume
  have hclosed : ∀ j S, j ≤ m + k → NS G S → (∀ i < j, c i ∈ S) →
      (∀ y ∈ S, y = u ∨ y = x ∨ ∃ i < j, y = c i) → S.card = Z.card → False := by
    intro j S hj hS hcS hSc hSZ
    have h1 := count_idx hdeg (range j) c
    have h2 : ∀ z, ((range j).filter fun i => c i = z ∨ G.Adj z (c i)).card +
        ((if z = u then 1 else 0) + (if z = x then 1 else 0)) ≤
        (1 + (if z ∈ (range j).image c then 2 else 0)) +
          ((if z = u then j else 0) + (if z = x then j else 0)) := by
      intro z
      have hle : ((range j).filter fun i => c i = z ∨ G.Adj z (c i)).card ≤ j :=
        (card_filter_le _ _).trans (card_range j).le
      by_cases hzu : z = u
      · subst hzu
        simp only [ite_true, hux', ite_false]
        omega
      by_cases hzx : z = x
      · subst hzx
        simp only [ite_true, hzu, ite_false]
        omega
      simp only [hzu, hzx, ite_false]
      by_cases hz : z ∈ (range j).image c
      · rw [ite_eq_left hz]
        simp only [add_zero]
        refine le_trans (card_le_card (filter_subset_filter _ ?_)) (F.three z hzu hzx)
        exact range_subset_range.2 hj
      · rw [ite_eq_right hz]
        simp only [add_zero]
        refine card_le_one.2 fun i hi i' hi' => ?_
        simp only [mem_filter, mem_range] at hi hi'
        have hzS : z ∉ S := fun h => by
          rcases hSc z h with h | h | ⟨i, hi, h⟩
          · exact hzu h
          · exact hzx h
          · exact hz (mem_image.2 ⟨i, mem_range.2 hi, h.symm⟩)
        have g1 := hi.2.resolve_left fun h => hzS (h ▸ hcS i hi.1)
        have g2 := hi'.2.resolve_left fun h => hzS (h ▸ hcS i' hi'.1)
        by_contra hne
        refine hno ⟨_, ns_insert hS (hcS i hi.1) (hcS i' hi'.1) (fun h => hne ?_) hzS g1 g2, ?_⟩
        · exact F.inj i (by omega) i' (by omega) h
        · rw [card_insert_of_notMem hzS, hSZ]
    have h3 := sum_le_sum fun z (_ : z ∈ (univ : Finset V)) => h2 z
    simp only [sum_add_distrib, sum_ite_eq', mem_univ, ite_true, sum_const, card_univ, smul_eq_mul,
      mul_one, ← sum_filter, filter_mem_eq_inter, univ_inter] at h3
    have h4 : ((range j).image c).card ≤ j := card_image_le.trans (card_range j).le
    have h5 : S.card ≤ j + 2 := by
      have : S ⊆ insert u (insert x ((range j).image c)) := fun y hy => by
        simp only [mem_insert, mem_image, mem_range]
        exact (hSc y hy).imp id (Or.imp id fun ⟨i, hi, h⟩ => ⟨i, hi, h.symm⟩)
      have := card_le_card this
      have := card_insert_le u (insert x ((range j).image c))
      have := card_insert_le x ((range j).image c)
      omega
    rw [card_range] at h1
    exact ar_closed (b := b) (n := Fintype.card V) (z := Z.card) (j := j) (by omega) hZ4 hn (by omega)
      (by omega)
  -- the neighbours of `u` and `x` on the cycle
  set I := (range m).filter fun i => G.Adj u (c i) ∨ G.Adj x (c i) with hI
  have hIu : ∀ i < m + k, (c i = u ∨ G.Adj u (c i)) → i ∈ I := by
    intro i hi h
    have h := h.resolve_left (hcu i hi.le)
    have him : i < m := by
      by_contra him
      have h1 := hux _ (F.inn i (by omega) hi.le) h
      have := F.inj i hi.le (m + k) le_rfl (h1.trans F.last.symm)
      omega
    exact mem_filter.2 ⟨mem_range.2 him, Or.inl h⟩
  have hIx : ∀ i < m + k, (c i = x ∨ G.Adj x (c i)) → i ∈ insert (m + k - 1) I := by
    intro i hi h
    by_cases him : i < m
    · have h := h.resolve_left fun h => (F.out i him).1 (h ▸ hx)
      exact mem_insert_of_mem (mem_filter.2 ⟨mem_range.2 him, Or.inr h⟩)
    · have := F.end_nbr i (by omega) hi h
      exact mem_insert.2 (Or.inl (by omega))
  have hIm : I.card ≤ m := (card_filter_le _ _).trans (card_range m).le
  have hlen : m + k ≤ d := by
    have h1 := count_idx hdeg (range (m + k)) c
    have h2 : ∀ z, ((range (m + k)).filter fun i => c i = z ∨ G.Adj z (c i)).card +
        ((if z = u then 3 else 0) + (if z = x then 3 else 0)) ≤
        3 + ((if z = u then m else 0) + (if z = x then m + 1 else 0)) := by
      intro z
      by_cases hzu : z = u
      · subst hzu
        simp only [ite_true, hux', ite_false]
        have : ((range (m + k)).filter fun i => c i = z ∨ G.Adj z (c i)) ⊆ I := fun i hi => by
          simp only [mem_filter, mem_range] at hi
          exact hIu i hi.1 hi.2
        have := card_le_card this
        omega
      by_cases hzx : z = x
      · subst hzx
        simp only [ite_true, hzu, ite_false]
        have : ((range (m + k)).filter fun i => c i = z ∨ G.Adj z (c i)) ⊆
            insert (m + k - 1) I := fun i hi => by
          simp only [mem_filter, mem_range] at hi
          exact hIx i hi.1 hi.2
        have := card_le_card this
        have := card_insert_le (m + k - 1) I
        omega
      simp only [hzu, hzx, ite_false]
      exact F.three z hzu hzx
    have h3 := sum_le_sum fun z (_ : z ∈ (univ : Finset V)) => h2 z
    simp only [sum_add_distrib, sum_ite_eq', mem_univ, ite_true, sum_const, card_univ,
      smul_eq_mul] at h3
    rw [card_range] at h1
    exact ar_len hd hn (by omega)
  -- the full cycle
  obtain ⟨hC, hCc⟩ := ns_cycle huv c (m + k) (by omega) F.zero F.adj F.inj hcu
    (by rw [F.last]; exact hxu)
  set C := insert u ((range (m + k + 1)).image c) with hCdef
  have huC : u ∈ C := mem_insert_self _ _
  have hcC : ∀ i ≤ m + k, c i ∈ C := fun i hi =>
    mem_insert_of_mem (mem_image_of_mem c (mem_range.2 (by omega)))
  have hvC : v ∈ C := by have := hcC 0 (by omega); rwa [F.zero] at this
  have hCst : ∀ y ∈ C, y = u ∨ ∃ i ≤ m + k, y = c i := fun y hy => by
    simp only [hCdef, mem_insert, mem_image, mem_range] at hy
    exact hy.imp id fun ⟨i, hi, h⟩ => ⟨i, by omega, h.symm⟩
  rcases (by omega : m + k + 2 = Z.card + 1 ∨ m + k + 2 = Z.card ∨ m + k + 3 ≤ Z.card ∨
    Z.card ≤ m + k) with h | h | hlong | hshort
  · exact hno ⟨C, hC, by omega⟩
  · refine hclosed (m + k) C le_rfl hC (fun i hi => hcC i hi.le) (fun y hy => ?_) (by omega)
    rcases hCst y hy with h | ⟨i, hi, rfl⟩
    · exact Or.inl h
    · rcases Nat.lt_or_ge i (m + k) with h | h
      · exact Or.inr (Or.inr ⟨i, h, rfl⟩)
      · exact Or.inr (Or.inl (by rw [show i = m + k by omega, F.last]))
  · -- grow the cycle inside `Z` as long as possible
    obtain ⟨S, hS, hSmax⟩ := exists_max_image
      ((univ : Finset (Finset V)).filter fun S => NS G S ∧ C ⊆ S ∧ S ⊆ Z ∪ C ∧ S.card + 1 ≤ Z.card)
      card ⟨C, by
        simp only [mem_filter, mem_univ, true_and]
        exact ⟨hC, subset_rfl, subset_union_right, by omega⟩⟩
    simp only [mem_filter, mem_univ, true_and] at hS hSmax
    obtain ⟨hSn, hCS, hSZ, hSc⟩ := hS
    have hSst : ∀ y ∈ S, y ∈ Z ∨ y = u ∨ ∃ i < m, y = c i := by
      intro y hy
      rcases mem_union.1 (hSZ hy) with h | h
      · exact Or.inl h
      rcases hCst y h with h | ⟨i, hi, rfl⟩
      · exact Or.inr (Or.inl h)
      · by_cases him : i < m
        · exact Or.inr (Or.inr ⟨i, him, rfl⟩)
        · exact Or.inl (F.inn i (by omega) hi)
    have hbad : ¬ Z.card + b + 4 ≤ S.card + d := fun h =>
      hfin S hSn (hCS huC) (hCS hvC) hSst (by omega) h
    have hSc2 : S.card + 2 ≤ Z.card := by omega
    set T := S ∩ Z with hT
    have hTS : T ⊆ S := inter_subset_left
    have hTZ : T ⊆ Z := inter_subset_right
    have hTc : T.card + 2 ≤ S.card := by
      have h1 : Disjoint {u, v} T := by
        refine disjoint_left.2 fun y hy hy' => ?_
        rcases mem_insert.1 hy with h | h
        · exact hu (h ▸ hTZ hy')
        · exact hv (mem_singleton.1 h ▸ hTZ hy')
      have h2 : {u, v} ∪ T ⊆ S := by
        refine union_subset (fun y hy => ?_) hTS
        rcases mem_insert.1 hy with h | h
        · exact h ▸ hCS huC
        · exact mem_singleton.1 h ▸ hCS hvC
      have := card_le_card h2
      rw [card_union_of_disjoint h1, card_pair huv.ne] at this
      omega
    have hxT : x ∈ T := mem_inter.2 ⟨by have := hCS (hcC (m + k) le_rfl); rwa [F.last] at this, hx⟩
    have hyT : c (m + k - 1) ∈ T :=
      mem_inter.2 ⟨hCS (hcC _ (by omega)), F.inn _ (by omega) (by omega)⟩
    have hyx : c (m + k - 1) ≠ x := fun h => by
      have := F.inj _ (by omega) (m + k) le_rfl (h.trans F.last.symm); omega
    have hT2 : 2 ≤ T.card := one_lt_card.2 ⟨_, hyT, _, hxT, hyx⟩
    have hone : ∀ a ∈ Z, a ∉ T → ∀ y ∈ T, ∀ y' ∈ T, G.Adj a y → G.Adj a y' → y = y' := by
      intro a ha haT y hy y' hy' h1 h2
      by_contra hne
      have haS : a ∉ S := fun h => haT (mem_inter.2 ⟨h, ha⟩)
      have hc := card_insert_of_notMem haS
      have := hSmax (insert a S) ⟨ns_insert hSn (hTS hy) (hTS hy') hne haS h1 h2,
        hCS.trans (subset_insert _ _), insert_subset (mem_union_left _ ha) hSZ, by omega⟩
      omega
    have hZc : Con G Z := by have := hZ.2 u; rwa [erase_eq_of_notMem hu] at this
    obtain ⟨s, hs, a, haZ, haT, hsa⟩ : ∃ s ∈ T, ∃ a ∈ Z, a ∉ T ∧ G.Adj s a := by
      by_contra hcon
      push Not at hcon
      have := hZc.2 T hTZ ⟨x, hxT⟩ fun s hs a ha hsa => by
        by_contra haT; exact hcon s hs a ha haT hsa
      rw [this] at hTc
      omega
    obtain ⟨y₁, hy₁, hy₁s⟩ : ∃ y ∈ T, y ≠ s := by
      by_cases h : x = s
      · exact ⟨_, hyT, h ▸ hyx⟩
      · exact ⟨x, hxT, h⟩
    set r : V → V → Prop := fun a b => G.Adj a b ∧ b ∈ Z ∧ ¬ (a ∈ T ∧ b ∈ T) with hr
    have hreach : ∃ n, Rch r (fun y => y ∈ T ∧ y ≠ s) n s := by
      obtain ⟨n, hn⟩ := (hZ.2 s).rch (r := r) (B := fun y => y ∈ T ∧ y ≠ s)
        (fun p hp q hq hpq hqB => ⟨hpq.symm, (mem_erase.1 hp).2,
          fun h => hqB ⟨h.1, (mem_erase.1 hq).1⟩⟩)
        (mem_erase.2 ⟨hy₁s, hTZ hy₁⟩) ⟨hy₁, hy₁s⟩
        (mem_erase.2 ⟨hsa.ne.symm, haZ⟩ : a ∈ Z.erase s)
      exact ⟨n + 1, a, ⟨hsa, haZ, fun h => haT h.2⟩, hn⟩
    obtain ⟨M, f, hf0, hf⟩ := exists_geo hreach
    have hM0 : M ≠ 0 := fun h => by
      have := hf.last.2; rw [h, hf0] at this; exact this rfl
    have hM1 : M ≠ 1 := fun h => by
      have h1 := (hf.step 0 (by omega)).2.2
      have h2 := hf.last.1
      rw [h] at h2
      exact h1 ⟨hf0 ▸ hs, h2⟩
    have hfZ : ∀ i ≤ M, f i ∈ Z := by
      intro i hi
      rcases i with _ | i
      · rw [hf0]; exact hTZ hs
      · exact (hf.step i (by omega)).2.1
    have hfT : ∀ i, 0 < i → i < M → f i ∉ T := by
      intro i h0 hi h
      by_cases hfs : f i = s
      · have := hf.inj hi.le (by omega) (hfs.trans hf0.symm); omega
      · have := hf.short i hi.le 0 ⟨h, hfs⟩; omega
    have hfS : ∀ i, 0 < i → i < M → f i ∉ S := fun i h0 hi h =>
      hfT i h0 hi (mem_inter.2 ⟨h, hfZ i hi.le⟩)
    have hear := ns_ear hSn (hTS hs) (hTS hf.last.1) (Ne.symm hf.last.2) (fun i => f (i + 1)) (M - 2)
      (fun i hi => (hf.step _ (by omega)).1)
      (fun i hi j hj h => by have := hf.inj (by omega) (by omega) h; omega)
      (fun i hi => hfS _ (by omega) (by omega))
      (by have := (hf.step 0 (by omega)).1; rwa [hf0] at this)
      (by have := (hf.step (M - 2 + 1) (by omega)).1; rwa [show M - 2 + 1 + 1 = M by omega] at this)
    have hearc : (S ∪ (range (M - 2 + 1)).image fun i => f (i + 1)).card = S.card + (M - 1) := by
      rw [card_union_of_disjoint, card_image_of_injOn, card_range]
      · omega
      · intro i hi j hj h
        simp only [coe_range, Set.mem_Iio] at hi hj
        have := hf.inj (by omega) (by omega) h
        omega
      · refine disjoint_left.2 fun y hy hy' => ?_
        obtain ⟨i, hi, rfl⟩ := mem_image.1 hy'
        exact hfS _ (by omega) (by have := mem_range.1 hi; omega) hy
    have hMS : Z.card + 1 ≤ S.card + M := by
      by_contra hcon
      have := hSmax _ ⟨hear, hCS.trans subset_union_left, union_subset hSZ fun y hy => by
        obtain ⟨i, hi, rfl⟩ := mem_image.1 hy
        exact mem_union_left _ (hfZ _ (by have := mem_range.1 hi; omega)), by omega⟩
      omega
    have h1 := count_idx hdeg (Ioo 0 M) f
    have h2 : ∀ z, ((Ioo 0 M).filter fun i => f i = z ∨ G.Adj z (f i)).card +
        (if z ∈ T then 3 else 0) ≤ ((if z ∈ Z then 3 else 0) + (if z ∈ Q then 1 else 0)) +
          ((if z = s then 1 else 0) + (if z = f M then 1 else 0)) := by
      intro z
      by_cases hzZ : z ∈ Z
      · have hzQ : z ∉ Q := fun h => (hmQ z).1 h hzZ
        by_cases hzT : z ∈ T
        · simp only [hzZ, hzT, hzQ, ite_true, ite_false]
          have hadj : ∀ i ∈ (Ioo 0 M).filter fun i => f i = z ∨ G.Adj z (f i),
              0 < i ∧ i < M ∧ G.Adj z (f i) := fun i hi => by
            simp only [mem_filter, mem_Ioo] at hi
            exact ⟨hi.1.1, hi.1.2, hi.2.resolve_left fun h => hfT i hi.1.1 hi.1.2 (h ▸ hzT)⟩
          by_cases hzs : z = s
          · have : ((Ioo 0 M).filter fun i => f i = z ∨ G.Adj z (f i)) ⊆ {1} := fun i hi => by
              obtain ⟨g1, g2, g3⟩ := hadj i hi
              have := hf.one (i := 0) (by omega) g2.le
                ⟨by rw [hf0, ← hzs]; exact g3, hfZ i g2.le, fun h => hfT i g1 g2 h.2⟩
              exact mem_singleton.2 (by omega)
            have := card_le_card this
            rw [card_singleton] at this
            rw [ite_eq_left hzs]
            omega
          · have hlast : ∀ i, 0 < i → i < M → G.Adj z (f i) → i = M - 1 := fun i g1 g2 g3 => by
              have := hf.short i g2.le 1
                ⟨z, ⟨g3.symm, hzZ, fun h => hfT i g1 g2 h.1⟩, hzT, hzs⟩
              omega
            by_cases hzM : z = f M
            · have : ((Ioo 0 M).filter fun i => f i = z ∨ G.Adj z (f i)) ⊆ {M - 1} := fun i hi => by
                obtain ⟨g1, g2, g3⟩ := hadj i hi
                exact mem_singleton.2 (hlast i g1 g2 g3)
              have := card_le_card this
              rw [card_singleton] at this
              rw [ite_eq_left hzM]
              omega
            · have : ((Ioo 0 M).filter fun i => f i = z ∨ G.Adj z (f i)) = ∅ := by
                refine eq_empty_of_forall_notMem fun i hi => ?_
                obtain ⟨g1, g2, g3⟩ := hadj i hi
                have g4 := (hf.step i g2).1
                have g5 := hlast i g1 g2 g3
                rw [show i + 1 = M by omega] at g4
                exact hzM (hone _ (hfZ i g2.le) (hfT i g1 g2) z hzT _ hf.last.1 g3.symm g4)
              rw [this, card_empty]
              omega
        · simp only [hzZ, hzT, hzQ, ite_true, ite_false, add_zero]
          refine le_trans (card_le_three_of_window fun i hi j hj => ?_) (Nat.le_add_right _ _)
          simp only [mem_filter, mem_Ioo] at hi hj
          exact hf.two hi.1.2.le hj.1.2.le
            (hi.2.imp id fun h => ⟨h.symm, hzZ, fun h => hzT h.2⟩)
            (hj.2.imp id fun h => ⟨h, hfZ j hj.1.2.le, fun h => hzT h.1⟩)
      · have hzT : z ∉ T := fun h => hzZ (hTZ h)
        simp only [hzZ, hzT, (hmQ z).2 hzZ, ite_true, ite_false, add_zero, zero_add]
        refine le_trans (card_le_one.2 fun i hi j hj => ?_) (Nat.le_add_right _ _)
        simp only [mem_filter, mem_Ioo] at hi hj
        have g1 := hi.2.resolve_left fun h => hzZ (h ▸ hfZ i hi.1.2.le)
        have g2 := hj.2.resolve_left fun h => hzZ (h ▸ hfZ j hj.1.2.le)
        exact hf.inj hi.1.2.le hj.1.2.le
          (hcl z hzZ _ (hfZ i hi.1.2.le) _ (hfZ j hj.1.2.le) g1 g2)
    have h3 := sum_le_sum fun z (_ : z ∈ (univ : Finset V)) => h2 z
    simp only [sum_add_distrib, sum_ite_eq', mem_univ, ite_true, sum_const, smul_eq_mul,
      ← sum_filter, filter_mem_eq_inter, univ_inter] at h3
    rw [Nat.card_Ioo] at h1
    have h4 := ar_ear (w := M - 0 - 1) (t := T.card) hd hn hbQ hcard hT2 (by omega)
    omega
  · -- the cycle is too long: shorten it along a chord at `u` or `x`
    by_cases hgood : ∃ i ∈ I, Z.card + b + 2 ≤ i + d ∧ i + 2 ≤ Z.card
    · obtain ⟨i, hiI, hi1, hi2⟩ := hgood
      simp only [hI, mem_filter, mem_range] at hiI
      obtain ⟨him, hor⟩ := hiI
      have hi0 : 2 ≤ i := by omega
      by_cases hui : G.Adj u (c i)
      · obtain ⟨hS, hSc⟩ := ns_cycle huv c i (by omega) F.zero (fun j hj => F.adj j (by omega))
          (fun j hj j' hj' => F.inj j (by omega) j' (by omega)) (fun j hj => hcu j (by omega))
          hui.symm
        have hmem : ∀ j < i + 1, c j ∈ insert u ((range (i + 1)).image c) := fun j hj =>
          mem_insert_of_mem (mem_image_of_mem c (mem_range.2 hj))
        have hst : ∀ y ∈ insert u ((range (i + 1)).image c), y = u ∨ ∃ j < i + 1, y = c j :=
          fun y hy => by
            simp only [mem_insert, mem_image, mem_range] at hy
            exact hy.imp id fun ⟨j, hj, h⟩ => ⟨j, hj, h.symm⟩
        by_cases heq : i + 2 = Z.card
        · exact hclosed (i + 1) _ (by omega) hS hmem
            (fun y hy => (hst y hy).imp id Or.inr) (by omega)
        · exact hfin _ hS (mem_insert_self _ _) (by have := hmem 0 (by omega); rwa [F.zero] at this)
            (fun y hy => Or.inr ((hst y hy).imp id fun ⟨j, hj, h⟩ => ⟨j, by omega, h⟩))
            (by omega) (by omega)
      · have hxi := hor.resolve_left hui
        set g : ℕ → V := fun j => if j ≤ i then c j else x with hg
        have hg1 : ∀ j ≤ i, g j = c j := fun j hj => by simp only [hg, hj, ite_true]
        have hg2 : g (i + 1) = x := by
          simp only [hg, show ¬ i + 1 ≤ i by omega, ite_false]
        have hcx : ∀ j ≤ i, c j ≠ x := fun j hj h => (F.out j (by omega)).1 (h ▸ hx)
        obtain ⟨hS, hSc⟩ := ns_cycle huv g (i + 1) (by omega) ((hg1 0 (by omega)).trans F.zero)
          (fun j hj => by
            rcases Nat.lt_or_ge j i with h | h
            · rw [hg1 j h.le, hg1 (j + 1) h]; exact F.adj j (by omega)
            · obtain rfl : j = i := by omega
              rw [hg1 j le_rfl, hg2]; exact hxi.symm)
          (fun j hj j' hj' h => by
            rcases Nat.lt_or_ge i j with h1 | h1 <;> rcases Nat.lt_or_ge i j' with h2 | h2
            · omega
            · obtain rfl : j = i + 1 := by omega
              rw [hg2, hg1 j' h2] at h; exact absurd h.symm (hcx j' h2)
            · obtain rfl : j' = i + 1 := by omega
              rw [hg2, hg1 j h1] at h; exact absurd h (hcx j h1)
            · rw [hg1 j h1, hg1 j' h2] at h
              exact F.inj j (by omega) j' (by omega) h)
          (fun j hj => by
            rcases Nat.lt_or_ge i j with h1 | h1
            · obtain rfl : j = i + 1 := by omega
              rw [hg2]; exact hux'.symm
            · rw [hg1 j h1]; exact hcu j (by omega))
          (by rw [hg2]; exact hxu)
        have hmem : ∀ j < i + 1, c j ∈ insert u ((range (i + 1 + 1)).image g) := fun j hj => by
          rw [← hg1 j (by omega)]
          exact mem_insert_of_mem (mem_image_of_mem g (mem_range.2 (by omega)))
        have hst : ∀ y ∈ insert u ((range (i + 1 + 1)).image g),
            y = u ∨ y = x ∨ ∃ j < i + 1, y = c j := fun y hy => by
          simp only [mem_insert, mem_image, mem_range] at hy
          rcases hy with h | ⟨j, hj, rfl⟩
          · exact Or.inl h
          · rcases Nat.lt_or_ge i j with h1 | h1
            · obtain rfl : j = i + 1 := by omega
              exact Or.inr (Or.inl hg2)
            · exact Or.inr (Or.inr ⟨j, by omega, hg1 j h1⟩)
        by_cases heq : i + 2 = Z.card
        · exact hno ⟨_, hS, by omega⟩
        by_cases heq' : i + 3 = Z.card
        · exact hclosed (i + 1) _ (by omega) hS hmem hst (by omega)
        · refine hfin _ hS (mem_insert_self _ _)
            (by have := hmem 0 (by omega); rwa [F.zero] at this) (fun y hy => ?_)
            (by omega) (by omega)
          rcases hst y hy with h | h | ⟨j, hj, h⟩
          · exact Or.inr (Or.inl h)
          · exact Or.inl (h ▸ hx)
          · exact Or.inr (Or.inr ⟨j, by omega, h⟩)
    · push Not at hgood
      set J := (range (m + k)).filter fun i => i + 2 < m ∨ m ≤ i with hJ
      set N := univ.filter fun z => z ∉ Z ∧ ∃ y ∈ Z, y ≠ x ∧ G.Adj z y with hN
      have hJc : m + k ≤ J.card + 2 := by
        have : range (m + k) ⊆ J ∪ {m - 2, m - 1} := fun i hi => by
          simp only [hJ, mem_union, mem_filter, mem_insert, mem_singleton, mem_range] at hi ⊢
          omega
        have := (card_le_card this).trans (card_union_le _ _)
        rw [card_range] at this
        have h2 : ({m - 2, m - 1} : Finset ℕ).card ≤ 2 := card_le_two
        omega
      have h1 := count_idx hdeg J c
      have h2 : ∀ z, (J.filter fun i => c i = z ∨ G.Adj z (c i)).card +
          (((if z = u then 3 else 0) + (if z = x then 3 else 0)) + (if z ∈ N then 2 else 0)) ≤
          3 + ((if z = u then I.card else 0) + (if z = x then I.card + 1 else 0)) := by
        intro z
        by_cases hzu : z = u
        · subst hzu
          have hzN : z ∉ N := fun h => by
            obtain ⟨y, hy, hyx, h⟩ := (mem_filter.1 h).2.2
            exact hyx (hux y hy h)
          simp only [ite_true, hux', ite_false, hzN]
          have : (J.filter fun i => c i = z ∨ G.Adj z (c i)) ⊆ I := fun i hi => by
            simp only [hJ, mem_filter, mem_range] at hi
            exact hIu i hi.1.1 hi.2
          have := card_le_card this
          omega
        by_cases hzx : z = x
        · subst hzx
          have hzN : z ∉ N := fun h => (mem_filter.1 h).2.1 hx
          simp only [ite_true, hzu, ite_false, hzN]
          have : (J.filter fun i => c i = z ∨ G.Adj z (c i)) ⊆ insert (m + k - 1) I :=
            fun i hi => by
              simp only [hJ, mem_filter, mem_range] at hi
              exact hIx i hi.1.1 hi.2
          have := card_le_card this
          have := card_insert_le (m + k - 1) I
          omega
        simp only [hzu, hzx, ite_false]
        by_cases hzN : z ∈ N
        · rw [ite_eq_left hzN]
          obtain ⟨hzZ, y, hy, hyx, hzy⟩ := (mem_filter.1 hzN).2
          have hbig : ∀ i ∈ J.filter fun i => c i = z ∨ G.Adj z (c i),
              m ≤ i ∧ i < m + k ∧ G.Adj z (c i) := fun i hi => by
            simp only [hJ, mem_filter, mem_range] at hi
            have hmi : m ≤ i := by
              by_contra hlt
              have := F.far z hzZ hzu y hy hyx hzy i (by omega) hi.2
              omega
            exact ⟨hmi, hi.1.1, hi.2.resolve_left fun h => hzZ (h ▸ F.inn i hmi hi.1.1.le)⟩
          have : (J.filter fun i => c i = z ∨ G.Adj z (c i)).card ≤ 1 := by
            refine card_le_one.2 fun i hi j hj => ?_
            obtain ⟨g1, g2, g3⟩ := hbig i hi
            obtain ⟨g4, g5, g6⟩ := hbig j hj
            exact F.inj i g2.le j g5.le
              (hcl z hzZ _ (F.inn i g1 g2.le) _ (F.inn j g4 g5.le) g3 g6)
          omega
        · rw [ite_eq_right hzN]
          simp only [add_zero]
          refine le_trans (card_le_card (filter_subset_filter _ (filter_subset _ _))) ?_
          exact F.three z hzu hzx
      have h3 := sum_le_sum fun z (_ : z ∈ (univ : Finset V)) => h2 z
      simp only [sum_add_distrib, sum_ite_eq', mem_univ, ite_true, sum_const, card_univ, smul_eq_mul,
        ← sum_filter, filter_mem_eq_inter, univ_inter] at h3
      have hNc : (Z.card - 1) * d ≤ N.card + (Z.card - 1) * (Z.card - 1) := by
        have g1 : ∀ y ∈ Z.erase x, d ≤ (univ.filter fun w => G.Adj y w ∧ w ∉ Z).card +
            (Z.card - 1) := by
          intro y hy
          have hyZ := (mem_erase.1 hy).2
          have : (univ.filter fun w => G.Adj y w) ⊆
              (univ.filter fun w => G.Adj y w ∧ w ∉ Z) ∪ Z.erase y := fun w hw => by
            simp only [mem_union, mem_filter, mem_univ, true_and, mem_erase] at hw ⊢
            by_cases hwZ : w ∈ Z
            · exact Or.inr ⟨hw.ne.symm, hwZ⟩
            · exact Or.inl ⟨hw, hwZ⟩
          have := (hdeg y).trans ((card_le_card this).trans (card_union_le _ _))
          rwa [card_erase_of_mem hyZ] at this
        have g2 := card_nsmul_le_sum (Z.erase x) _ _ g1
        rw [sum_add_distrib, sum_const, card_erase_of_mem hx, smul_eq_mul, smul_eq_mul] at g2
        refine g2.trans (Nat.add_le_add_right ?_ _)
        rw [← card_biUnion]
        · refine card_le_card fun w hw => ?_
          simp only [mem_biUnion, mem_erase, mem_filter, mem_univ, true_and, hN] at hw ⊢
          obtain ⟨y, ⟨hyx, hy⟩, hyw, hwZ⟩ := hw
          exact ⟨hwZ, y, hy, hyx, hyw.symm⟩
        · intro y hy y' hy' hne
          refine disjoint_left.2 fun w hw hw' => hne ?_
          simp only [mem_filter, mem_univ, true_and] at hw hw'
          exact hcl w hw.2 y (mem_erase.1 hy).2 y' (mem_erase.1 hy').2 hw.1.symm hw'.1.symm
      have hIc : I.card ≤ b + 2 := by
        have : I ⊆ range (Z.card + b + 2 - d) ∪ Ico (Z.card - 1) m := fun i hi => by
          have g1 := hgood i hi
          have g2 := mem_range.1 (mem_filter.1 hi).1
          simp only [mem_union, mem_range, mem_Ico]
          omega
        have := (card_le_card this).trans (card_union_le _ _)
        rw [card_range, Nat.card_Ico] at this
        omega
      refine ar_chord (t := Z.card - 1) (j := J.card) (N := N.card) (a := I.card) hd hb hn
        (by omega) (by omega) hNc (by omega) ?_
      by_cases h2m : 2 ≤ m
      · exact Or.inl ⟨by have := hlow.2 h2m; omega, hIc⟩
      · exact Or.inr ⟨by have := hlow.1; omega, by omega⟩

/-- Finset form of the theorem. -/
theorem has_all (hdeg : ∀ v, d ≤ (univ.filter fun w => G.Adj v w).card)
    (hn : 3 * Fintype.card V ≤ d ^ 2) (hG : NS G univ) {l : ℕ} (h4 : 4 ≤ l)
    (hl : l ≤ Fintype.card V) : Has G l := by
  induction l, h4 using Nat.le_induction with
  | base =>
    have hd4 : 4 ≤ d := by
      by_contra h
      have : d ≤ 3 := by omega
      interval_cases d <;> omega
    obtain ⟨u⟩ : Nonempty V := Fintype.card_pos_iff.1 (by omega)
    obtain ⟨v, -, huv, b, -, -, hP⟩ := exists_gadget hdeg hn hd4 univ (by simp) (mem_univ u)
    set P := univ.filter fun y => y ∈ univ ∧ Par G u v y with hPdef
    have hPp : ∀ y ∈ P, Par G u v y := fun y hy => (mem_filter.1 hy).2.2
    obtain ⟨p, hp⟩ := card_pos.1 (by omega : 0 < P.card)
    have hpe : ∀ y ∈ P, y ∉ ({u, v} : Finset V) := fun y hy => by
      simp only [mem_insert, mem_singleton, not_or]
      exact ⟨(hPp y hy).1, (hPp y hy).2.1.ne.symm⟩
    refine flex_all huv.ne (F := P) (fun y hy => (hPp y hy).flex) (ns_edge huv) (by simp) (by simp)
      (hpe p hp) (hPp p hp) (by rw [card_pair huv.ne]) ?_
    rw [card_union_of_disjoint (disjoint_right.2 hpe), card_pair huv.ne]
    omega
  | succ l h4 ih =>
    obtain ⟨Z, hZ, hZc⟩ := ih (by omega)
    rw [← hZc]
    refine main_step hdeg hn hG hZ (by omega) ?_
    by_contra hcon
    push Not at hcon
    have := card_le_card (fun y _ => hcon y : (univ : Finset V) ⊆ Z)
    rw [card_univ] at this
    omega

end Main

/-! ## Standard formulation -/

section Final

/-- `G` is `2`-connected: at least three vertices, and deleting any one vertex leaves a connected
graph. -/
def Is2Connected {V : Type*} (G : SimpleGraph V) : Prop :=
  3 ≤ Nat.card V ∧ ∀ v, (G.induce {v}ᶜ).Connected

/-- A `2`-connected graph is connected, so `Is2Connected` agrees with the textbook notion. -/
theorem Is2Connected.connected {V : Type*} {G : SimpleGraph V} (h : Is2Connected G) :
    G.Connected := by
  have hfin : Finite V := Nat.finite_of_card_ne_zero (by have := h.1; omega)
  have := Fintype.ofFinite V
  classical
  have h3 : 3 ≤ (univ : Finset V).card := by rw [card_univ, ← Nat.card_eq_fintype_card]; exact h.1
  have hne : Nonempty V := by
    obtain ⟨a, _⟩ := card_pos.1 (by omega : 0 < (univ : Finset V).card)
    exact ⟨a⟩
  refine ⟨fun a b => ?_⟩
  obtain ⟨w, hw⟩ : ∃ w, w ∉ ({a, b} : Finset V) := by
    by_contra hcon
    push Not at hcon
    have h1 := card_le_card (fun y _ => hcon y : (univ : Finset V) ⊆ {a, b})
    have h2 : ({a, b} : Finset V).card ≤ 2 := card_le_two
    omega
  simp only [mem_insert, mem_singleton, not_or] at hw
  have := (h.2 w).preconnected ⟨a, Ne.symm hw.1⟩ ⟨b, Ne.symm hw.2⟩
  exact this.map (SimpleGraph.Embedding.induce _).toHom

lemma connected_of_closed {W : Type*} {K : SimpleGraph W} [Nonempty W]
    (h : ∀ A : Set W, A.Nonempty → (∀ a ∈ A, ∀ b, K.Adj a b → b ∈ A) → A = Set.univ) :
    K.Connected := by
  refine ⟨fun a b => ?_⟩
  have := h {c | K.Reachable a c} ⟨a, SimpleGraph.Reachable.refl a⟩
    (fun c hc e hce => SimpleGraph.Reachable.trans hc hce.reachable)
  have hb : b ∈ {c | K.Reachable a c} := this ▸ Set.mem_univ b
  exact hb

lemma ns_univ [Fintype V] [DecidableEq V] {G : SimpleGraph V} (h : Is2Connected G) :
    NS G univ := by
  refine ⟨by have := h.1; rw [Nat.card_eq_fintype_card] at this; rw [card_univ]; omega,
    fun w => ?_⟩
  have hc := h.2 w
  obtain ⟨p⟩ := hc.nonempty
  refine ⟨⟨p.1, mem_erase.2 ⟨p.2, mem_univ _⟩⟩, fun A hA ⟨a, ha⟩ hcl => ?_⟩
  refine subset_antisymm hA fun b hb => ?_
  have haw : a ≠ w := (mem_erase.1 (hA ha)).1
  have hbw : b ≠ w := (mem_erase.1 hb).1
  obtain ⟨q⟩ := hc.preconnected ⟨a, haw⟩ ⟨b, hbw⟩
  have key : ∀ (s t : ({w}ᶜ : Set V)), (G.induce {w}ᶜ).Walk s t → s.1 ∈ A → t.1 ∈ A := by
    intro s t q
    induction q with
    | nil => exact id
    | @cons _ t' _ hadj _ ih =>
      exact fun hs => ih (hcl _ hs t'.1 (mem_erase.2 ⟨t'.2, mem_univ _⟩) hadj)
  exact key _ _ q ha

lemma NS.subgraph [DecidableEq V] {G : SimpleGraph V} {S : Finset V} (h : NS G S)
    (h3 : 3 ≤ S.card) : Is2Connected ((⊤ : G.Subgraph).induce (S : Set V)).coe := by
  refine ⟨?_, fun w => ?_⟩
  · have : Nat.card ((⊤ : G.Subgraph).induce (S : Set V)).verts = S.card := by
      rw [SimpleGraph.Subgraph.induce_verts, Nat.card_coe_set_eq, Set.ncard_coe_finset]
    omega
  · have hc := h.2 w.1
    obtain ⟨p, hp⟩ := hc.1
    have hpS := mem_erase.1 hp
    have hne : Nonempty ({w}ᶜ : Set ((⊤ : G.Subgraph).induce (S : Set V)).verts) :=
      ⟨⟨⟨p, hpS.2⟩, fun h => hpS.1 (congrArg Subtype.val h)⟩⟩
    refine connected_of_closed fun A ⟨a, ha⟩ hcl => ?_
    classical
    have hA := hc.2 ((S.erase w.1).filter fun y => ∃ e ∈ A, e.1.1 = y) (filter_subset _ _)
      ⟨a.1.1, mem_filter.2 ⟨mem_erase.2 ⟨fun h => a.2 (Subtype.ext h), a.1.2⟩, a, ha, rfl⟩⟩
      (by
        intro y hy z hz hyz
        obtain ⟨hy, e, he, rfl⟩ := mem_filter.1 hy
        have hz' := mem_erase.1 hz
        refine mem_filter.2 ⟨hz, ⟨⟨z, hz'.2⟩, fun h => hz'.1 (congrArg Subtype.val h)⟩,
          hcl e he _ ?_, rfl⟩
        exact ⟨e.1.2, hz'.2, hyz⟩)
    refine Set.eq_univ_of_forall fun e => ?_
    have he : e.1.1 ∈ S.erase w.1 := mem_erase.2 ⟨fun h => e.2 (Subtype.ext h), e.1.2⟩
    rw [← hA] at he
    obtain ⟨-, e', he', heq⟩ := mem_filter.1 he
    rwa [Subtype.ext (Subtype.ext heq) (a1 := e') (a2 := e)] at he'

/-- **Kashima's conjecture**, integer form: if `3 n ≤ δ(G)²` then a `2`-connected graph `G` on `n`
vertices has a `2`-connected subgraph of every order `l` with `4 ≤ l ≤ n`. -/
theorem kashima_nat {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : Is2Connected G) (hdeg : 3 * Fintype.card V ≤ G.minDegree ^ 2) :
    ∀ l, 4 ≤ l → l ≤ Fintype.card V →
      ∃ H : G.Subgraph, H.verts.ncard = l ∧ Is2Connected H.coe := by
  classical
  intro l h4 hl
  obtain ⟨T, hT, hTc⟩ := has_all (d := G.minDegree) (fun v => by
    refine (G.minDegree_le_degree v).trans (le_of_eq ?_)
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    congr 1
    ext w
    simp) hdeg (ns_univ hG) h4 hl
  refine ⟨(⊤ : G.Subgraph).induce (T : Set V), ?_, hT.subgraph (by omega)⟩
  rw [SimpleGraph.Subgraph.induce_verts, Set.ncard_coe_finset, hTc]

/-- **Kashima's conjecture** (arXiv:2612.39670, Conjecture 1.3): every `2`-connected graph `G` on
`n` vertices with `δ(G) ≥ √(3n)` contains a `2`-connected subgraph of order `l` for every
`l ∈ {4, 5, …, n}`. -/
theorem kashima_conjecture {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : Is2Connected G) (hdeg : √(3 * (Fintype.card V : ℝ)) ≤ (G.minDegree : ℝ)) :
    ∀ l, 4 ≤ l → l ≤ Fintype.card V →
      ∃ H : G.Subgraph, H.verts.ncard = l ∧ Is2Connected H.coe := by
  refine kashima_nat G hG ?_
  have := (Real.sqrt_le_left (Nat.cast_nonneg _)).1 hdeg
  exact_mod_cast this

end Final

end W6Kashima

#print axioms W6Kashima.kashima_conjecture
#print axioms W6Kashima.kashima_nat
#print axioms W6Kashima.Is2Connected.connected
