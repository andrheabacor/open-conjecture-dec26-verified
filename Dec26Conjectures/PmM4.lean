import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.Bipartite
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# When does the isolated-vertex product bound the all-terminal reliability?

Side result found while working on MathOverflow 516850 (exactly half of the spanning subgraphs
connected). That question itself is NOT settled here.

Keep each edge of a finite simple graph `G` independently with probability `p`, and let
`R_p(G)` be the probability that all vertices are connected. The product
`∏ (1 - (1-p)^deg v)` treats "vertex `v` keeps an edge" as independent events. It is not an
upper bound for `R_p(G)` in general (the triangle is a counterexample).

* `reliability_lt_prod_linear`: it is a strict upper bound for every `G` of minimum degree at
  least two with at least `7/p - 4` vertices.
* `reliability_lt_prod`: the same with at least `3 + 2(1-p)/p²` vertices (better for large `p`).
* `product_fails`: for the complete bipartite graph `K_{2,m}` with `p m ≤ 1/2` it is not a strict
  upper bound, so the order `1/p` of the size condition cannot be improved.
* `star_fails`: vertices of degree one cannot be allowed, at any size and any `p`.
* `product_bound_threshold`: the two sides of the size condition in one statement.
-/

open Finset SimpleGraph
open scoped Classical
noncomputable section

namespace PmM4

/-- `reliability G p`: keep each edge of `G` independently with probability `p`.
This is the probability that the kept edges connect all the vertices of `G`.
It is written as the sum, over the edge sets `F` that connect the whole vertex set,
of `p ^ (kept edges) * (1 - p) ^ (deleted edges)`. -/
def reliability {V : Type} [Fintype V] (G : SimpleGraph V) (p : ℝ) : ℝ :=
  ∑ F ∈ G.edgeFinset.powerset.filter fun F : Finset (Sym2 V) =>
      (SimpleGraph.fromEdgeSet (F : Set (Sym2 V))).Connected,
    p ^ F.card * (1 - p) ^ (G.edgeFinset.card - F.card)

/-! ### Biased independent bits -/

section Coin

variable {I : Type} [Fintype I]

abbrev World (I : Type) := I → Bool

def mark (P : Prop) : ℝ := if P then 1 else 0

def u (p : ℝ) (b : Bool) : ℝ := if b then p else 1 - p

def wt (p : ℝ) (w : World I) : ℝ := ∏ i, u p (w i)

/-- Probability of an event when every bit is `true` with probability `p`. -/
def prob (p : ℝ) (P : World I → Prop) : ℝ := ∑ w, mark (P w) * wt p w

lemma mark_mono {P Q : Prop} (h : P → Q) : mark P ≤ mark Q := by
  by_cases hp : P
  · simp [mark, hp, h hp]
  · by_cases hq : Q <;> simp [mark, hp, hq]

lemma mark_nonneg (P : Prop) : 0 ≤ mark P := by unfold mark; split <;> norm_num

variable {p : ℝ}

lemma u_nonneg (h0 : 0 ≤ p) (h1 : p ≤ 1) (b : Bool) : 0 ≤ u p b := by
  cases b <;> simp [u] <;> linarith

lemma wt_nonneg (h0 : 0 ≤ p) (h1 : p ≤ 1) (w : World I) : 0 ≤ wt p w :=
  prod_nonneg fun _ _ => u_nonneg h0 h1 _

lemma mono (h0 : 0 ≤ p) (h1 : p ≤ 1) {P Q : World I → Prop} (h : ∀ w, P w → Q w) :
    prob p P ≤ prob p Q :=
  sum_le_sum fun w _ => mul_le_mul_of_nonneg_right (mark_mono (h w)) (wt_nonneg h0 h1 w)

lemma congr {P Q : World I → Prop} (h : ∀ w, P w ↔ Q w) : prob p P = prob p Q := by
  rw [show P = Q from funext fun w => propext (h w)]

lemma nonneg (h0 : 0 ≤ p) (h1 : p ≤ 1) (P : World I → Prop) : 0 ≤ prob p P :=
  sum_nonneg fun w _ => mul_nonneg (mark_nonneg _) (wt_nonneg h0 h1 w)

lemma split_prob (P Q : World I → Prop) :
    prob p (fun w => P w ∧ Q w) + prob p (fun w => P w ∧ ¬ Q w) = prob p P := by
  simp only [prob, ← sum_add_distrib]
  exact sum_congr rfl fun w _ => by
    by_cases h : Q w <;> by_cases h' : P w <;> simp [mark, h, h']

lemma pattern (s : Finset I) (β : I → Bool) :
    prob p (fun w => ∀ i ∈ s, w i = β i) = ∏ i ∈ s, u p (β i) := by
  let g : I → Bool → ℝ := fun i b => if i ∈ s ∧ b ≠ β i then 0 else u p b
  have h : ∀ w : World I, mark (∀ i ∈ s, w i = β i) * wt p w = ∏ i, g i (w i) := by
    intro w
    by_cases hw : ∀ i ∈ s, w i = β i
    · rw [mark, ite_eq_left hw, one_mul]
      refine prod_congr rfl fun i _ => ?_
      simp only [g]
      rw [ite_eq_right]
      exact fun h => h.2 (hw i h.1)
    · rw [mark, ite_eq_right hw, zero_mul]
      push Not at hw
      obtain ⟨i, hi, hn⟩ := hw
      exact (prod_eq_zero (mem_univ i) (by simp [g, hi, hn])).symm
  unfold prob
  simp_rw [h]
  have hs := Finset.prod_univ_sum (fun _ : I => (univ : Finset Bool)) g
  rw [Fintype.piFinset_univ] at hs
  rw [← hs, ← prod_subset (subset_univ s)]
  · refine prod_congr rfl fun i hi => ?_
    cases hb : β i <;> simp [g, hi, hb]
  · intro i _ hi
    simp [g, hi, u]

lemma sure : prob p (fun _ : World I => True) = 1 := by
  simpa using pattern (p := p) (∅ : Finset I) (fun _ => true)

lemma sum_wt : ∑ w : World I, wt p w = 1 := by
  simpa [prob, mark] using sure (p := p) (I := I)

lemma le_one (h0 : 0 ≤ p) (h1 : p ≤ 1) (P : World I → Prop) : prob p P ≤ 1 :=
  (mono h0 h1 fun _ _ => True.intro).trans_eq (sure (I := I))

lemma compl_prob (P : World I → Prop) : prob p (fun w => ¬ P w) = 1 - prob p P := by
  have h := split_prob (p := p) (fun _ : World I => True) P
  simp only [true_and, sure] at h
  linarith

/-- A permutation of the bits preserves the measure. -/
lemma avg_pair {P Q : World I → Prop} (t : Equiv.Perm I)
    (h : ∀ w : World I, mark (P w) + mark (P (w ∘ t)) = mark (Q w) + mark (Q (w ∘ t))) :
    prob p P = prob p Q := by
  have hw : ∀ w : World I, wt p (w ∘ t) = wt p w := fun w =>
    Equiv.prod_comp t fun i => u p (w i)
  let e : Equiv.Perm (World I) := ⟨fun w => w ∘ t, fun w => w ∘ t.symm,
    fun w => by ext i; simp, fun w => by ext i; simp⟩
  have key : ∀ R : World I → Prop,
      2 * prob p R = ∑ w, (mark (R w) + mark (R (w ∘ t))) * wt p w := by
    intro R
    have h2 := Equiv.sum_comp e fun w => mark (R w) * wt p w
    simp only [add_mul, sum_add_distrib]
    have h3 : ∑ w : World I, mark (R (w ∘ t)) * wt p w = prob p R := by
      rw [prob, ← h2]
      exact sum_congr rfl fun w _ => by
        change _ = mark (R (w ∘ t)) * wt p (w ∘ t)
        rw [hw]
    rw [h3, prob]; ring
  have : 2 * prob p P = 2 * prob p Q := by
    rw [key, key]
    exact sum_congr rfl fun w _ => by rw [h w]
  linarith

/-- The event reads only the bits in `s`. -/
def Uses (s : Finset I) (P : World I → Prop) : Prop :=
  ∀ w w' : World I, (∀ i ∈ s, w i = w' i) → (P w ↔ P w')

omit [Fintype I] in
lemma Uses.mono' {s t : Finset I} {P : World I → Prop} (h : Uses s P) (hst : s ⊆ t) :
    Uses t P := fun w v he => h w v fun i hi => he i (hst hi)

omit [Fintype I] in
lemma Uses.and' {s : Finset I} {P Q : World I → Prop} (h : Uses s P) (h' : Uses s Q) :
    Uses s (fun w => P w ∧ Q w) := fun w v he => and_congr (h w v he) (h' w v he)

omit [Fintype I] in
lemma Uses.not' {s : Finset I} {P : World I → Prop} (h : Uses s P) :
    Uses s (fun w => ¬ P w) := fun w v he => not_congr (h w v he)

private def exchange (s : Finset I) : Equiv.Perm (World I × World I) where
  toFun z := (fun i => if i ∈ s then z.1 i else z.2 i,
              fun i => if i ∈ s then z.2 i else z.1 i)
  invFun z := (fun i => if i ∈ s then z.1 i else z.2 i,
               fun i => if i ∈ s then z.2 i else z.1 i)
  left_inv z := by ext i <;> by_cases h : i ∈ s <;> simp [h]
  right_inv z := by ext i <;> by_cases h : i ∈ s <;> simp [h]

/-- Independence of events that read disjoint sets of bits. -/
lemma indep {s t : Finset I} {P Q : World I → Prop}
    (hp : Uses s P) (hq : Uses t Q) (hd : Disjoint s t) :
    prob p (fun w => P w ∧ Q w) = prob p P * prob p Q := by
  let f : World I × World I → ℝ := fun z => mark (P z.1 ∧ Q z.1) * wt p z.1 * wt p z.2
  have hh : ∀ z : World I × World I, f (exchange s z) =
      (mark (P z.1) * wt p z.1) * (mark (Q z.2) * wt p z.2) := by
    intro z
    have h₁ : P (exchange s z).1 ↔ P z.1 :=
      hp _ _ fun i hi => by simp [exchange, hi]
    have h₂ : Q (exchange s z).1 ↔ Q z.2 :=
      hq _ _ fun i hi => by
        have hn : i ∉ s := fun h => disjoint_left.mp hd h hi
        simp [exchange, hn]
    have h₃ : wt p (exchange s z).1 * wt p (exchange s z).2 = wt p z.1 * wt p z.2 := by
      simp only [wt, ← prod_mul_distrib]
      refine prod_congr rfl fun i _ => ?_
      by_cases h : i ∈ s <;> simp [exchange, h, mul_comm]
    have h₄ : mark (P z.1 ∧ Q z.2) = mark (P z.1) * mark (Q z.2) := by
      by_cases hp : P z.1 <;> simp [mark, hp]
    simp only [f, h₁, h₂, h₄]
    rw [mul_assoc, h₃]; ring
  have h := Equiv.sum_comp (exchange s) f
  simp_rw [hh] at h
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type] at h
  simp only [f, ← mul_sum, ← sum_mul, sum_wt, mul_one] at h
  exact h.symm

/-- Independence for a whole family of events reading pairwise disjoint sets of bits. -/
lemma indep_all {J : Type} (S : Finset J) (T : J → Finset I) (E : J → World I → Prop)
    (use : ∀ j ∈ S, Uses (T j) (E j))
    (dis : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → Disjoint (T a) (T b)) :
    prob p (fun w => ∀ j ∈ S, E j w) = ∏ j ∈ S, prob p (E j) := by
  induction S using Finset.induction_on with
  | empty => simp [sure]
  | @insert a s ha ih =>
    have sub : s ⊆ insert a s := subset_insert _ _
    rw [prod_insert ha, ← ih (fun j hj => use j (sub hj))
      (fun i hi j hj => dis i (sub hi) j (sub hj)),
      ← indep (use a (mem_insert_self _ _)) (t := s.biUnion T)]
    · exact congr fun w => by simp
    · intro w v h
      exact forall_congr' fun j => forall_congr' fun hj => use j (sub hj) w v
        fun i hi => h i (mem_biUnion.mpr ⟨j, hj, hi⟩)
    · rw [disjoint_biUnion_right]
      intro b hb
      exact dis a (mem_insert_self _ _) b (sub hb) (by rintro rfl; exact ha hb)

end Coin

/-! ### Splitting each edge into two independent arcs -/

section Proof

variable {V : Type}

/-- Every nonempty set missing the root has a directed exit. -/
def Rooted (r : V) (A : V → V → Prop) : Prop :=
  ∀ X : Set V, X.Nonempty → r ∉ X → ∃ i ∈ X, ∃ j ∉ X, A i j

lemma connected_iff_rooted (G : SimpleGraph V) (r : V) :
    G.Connected ↔ Rooted r G.Adj := by
  constructor
  · intro h X hX hr
    obtain ⟨u, hu⟩ := hX
    by_contra H
    have step : ∀ i ∈ X, ∀ j, G.Adj i j → j ∈ X := by
      intro i hi j hij
      by_contra hn
      exact H ⟨i, hi, j, hn, hij⟩
    apply hr
    have path := (G.reachable_iff_reflTransGen u r).mp (h.preconnected u r)
    clear hr
    induction path with
    | refl => exact hu
    | tail _ hxy ih => exact step _ ih _ hxy
  · intro h
    apply (G.connected_iff_exists_forall_reachable).mpr
    refine ⟨r, fun u => ?_⟩
    by_contra hn
    obtain ⟨i, hi, j, hj, hij⟩ := h {x | ¬ G.Reachable r x} ⟨u, hn⟩
      (fun H => H (Reachable.refl r))
    exact hi ((not_not.mp hj).trans hij.symm.reachable)

private def Except (x y : V) (A C : V → V → Prop) : Prop :=
  ∀ i j, (i, j) ≠ (x, y) → (A i j ↔ C i j)

private lemma Except.rev {x y : V} {A C : V → V → Prop}
    (h : Except x y A C) : Except x y C A :=
  fun i j hij => (h i j hij).symm

private lemma cut_forces {r x y : V} {A C : V → V → Prop}
    (h : Except x y A C) (ha : Rooted r A) {X : Set V} (hx : X.Nonempty)
    (hr : r ∉ X) (closed : ¬ ∃ i ∈ X, ∃ j ∉ X, C i j) :
    x ∈ X ∧ y ∉ X := by
  obtain ⟨i, hi, j, hj, a⟩ := ha X hx hr
  have eq : (i, j) = (x, y) := by
    by_contra hn
    exact closed ⟨i, hi, j, hj, (h i j hn).mp a⟩
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
  exact ⟨hi, hj⟩

private lemma cross_one {x y r : V} {A C D : V → V → Prop}
    (hc : Except x y A C) (hd : Except y x A D) (ha : Rooted r A) :
    Rooted r C ∨ Rooted r D := by
  by_contra! h
  obtain ⟨hC, hD⟩ := h
  unfold Rooted at hC hD
  simp only [not_forall, exists_prop] at hC hD
  obtain ⟨X, hX, rx, cx⟩ := hC
  obtain ⟨Y, hY, ry, cy⟩ := hD
  have h₁ := cut_forces hc ha hX rx cx
  have h₂ := cut_forces hd ha hY ry cy
  obtain ⟨i, hi, j, hj, hij⟩ := ha (X ∪ Y) (hX.mono Set.subset_union_left)
    (by simp [rx, ry])
  rcases hi with hi|hi
  · have hjy : j ≠ y := by rintro rfl; exact hj (Or.inr h₂.1)
    exact cx ⟨i, hi, j, fun e => hj (Or.inl e), (hc i j (by simp [hjy])).mp hij⟩
  · have hjx : j ≠ x := by rintro rfl; exact hj (Or.inl h₁.1)
    exact cy ⟨i, hi, j, fun e => hj (Or.inr e), (hd i j (by simp [hjx])).mp hij⟩

private lemma cross_both {x y r : V} {A B C : V → V → Prop}
    (h₁ : Except x y A C) (h₂ : Except y x B C)
    (ha : Rooted r A) (hb : Rooted r B) : Rooted r C := by
  intro X hX hr
  by_contra hc
  exact (cut_forces h₁ ha hX hr hc).2 (cut_forces h₂ hb hX hr hc).1

private lemma cross_le {x y r : V} {A B C D : V → V → Prop}
    (ac : Except x y A C) (ad : Except y x A D)
    (bc : Except y x B C) (bd : Except x y B D) :
    mark (Rooted r A) + mark (Rooted r B) ≤ mark (Rooted r C) + mark (Rooted r D) := by
  by_cases ha : Rooted r A
  · by_cases hb : Rooted r B
    · simp [mark, ha, hb, cross_both ac bc ha hb, cross_both ad bd ha hb]
    · rcases cross_one ac ad ha with h|h <;> simp [mark, ha, hb, h] <;>
        split <;> norm_num
  · by_cases hb : Rooted r B
    · rcases cross_one bc bd hb with h|h <;> simp [mark, ha, hb, h] <;>
        split <;> norm_num
    · simp [mark, ha, hb]; split_ifs <;> norm_num

/- One private bit for each ordered pair, and one shared bit for each unordered pair. -/
abbrev Bits (V : Type) := (V × V) ⊕ Sym2 V

def mixed (G : SimpleGraph V) (S : Finset (V × V)) (w : World (Bits V)) (i j : V) : Prop :=
  G.Adj i j ∧ w (if (i, j) ∈ S then Sum.inl (i, j) else Sum.inr s(i, j)) = true

private def arcSwap (x y : V) : Equiv.Perm (Bits V) :=
  Equiv.swap (Sum.inl (x, y) : Bits V) (Sum.inr s(x,y))

private lemma arcSwap_twice (x y : V) (w : World (Bits V)) :
    (w ∘ arcSwap x y) ∘ arcSwap x y = w := by
  ext i; simp [arcSwap]

private lemma except_forward (G : SimpleGraph V) (S : Finset (V × V)) (x y : V)
    (w : World (Bits V)) :
    Except x y (mixed G S w) (mixed G (insert (x,y) S) w) := by
  intro i j hij
  simp only [mixed, mem_insert, hij, false_or]

private lemma except_backward (G : SimpleGraph V) (S : Finset (V × V)) (x y : V)
    (hs : (x,y) ∉ S) (w : World (Bits V)) :
    Except y x (mixed G S w) (mixed G (insert (x,y) S) (w ∘ arcSwap x y)) := by
  intro i j hij
  change _ ↔ (G.Adj i j ∧
    w (Equiv.swap (Sum.inl (x,y) : Bits V) (Sum.inr s(x,y))
      (if (i,j) ∈ insert (x,y) S then Sum.inl (i,j) else Sum.inr s(i,j))) = true)
  by_cases ht : (i,j) = (x,y)
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj ht
    simp [mixed, hs]
  · have he : s(i,j) ≠ s(x,y) := by
      rw [ne_eq, Sym2.eq_iff]
      exact fun h => h.elim (fun h => ht (Prod.ext h.1 h.2)) (fun h => hij (Prod.ext h.1 h.2))
    simp only [mixed, mem_insert, ht, false_or]
    split <;> simp only [Equiv.swap_apply_def, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq,
      ht, he, ite_false]

variable [Fintype V] {p : ℝ}

lemma separate_arcs (G : SimpleGraph V) (r : V) (S : Finset (V × V)) :
    prob p (fun w => Rooted r (mixed G ∅ w)) =
    prob p (fun w => Rooted r (mixed G S w)) := by
  induction S using Finset.induction_on with
  | empty => rfl
  | @insert e S he ih =>
    obtain ⟨x,y⟩ := e
    rw [ih]
    apply avg_pair (arcSwap x y)
    intro w
    have ac := except_forward G S x y w
    have ad := except_backward G S x y he w
    have bc := except_backward G S x y he (w ∘ arcSwap x y)
    rw [arcSwap_twice] at bc
    have bd := except_forward G S x y (w ∘ arcSwap x y)
    exact le_antisymm (cross_le ac ad bc bd) (cross_le ac.rev bc.rev ad.rev bd.rev)

def selected (G : SimpleGraph V) (w : World (Bits V)) : Finset (Sym2 V) :=
  G.edgeFinset.filter fun e => w (Sum.inr e) = true

lemma prob_selected (G : SimpleGraph V) (F : Finset (Sym2 V)) (hf : F ⊆ G.edgeFinset) :
    prob p (fun w => selected G w = F) =
      p ^ F.card * (1 - p) ^ (G.edgeFinset.card - F.card) := by
  let β : Bits V → Bool := fun b => match b with
    | Sum.inl _ => false
    | Sum.inr e => decide (e ∈ F)
  have hc : prob p (fun w => selected G w = F) =
      prob p (fun w => ∀ i ∈ G.edgeFinset.image (Sum.inr : Sym2 V → Bits V), w i = β i) := by
    apply congr
    intro w
    simp only [mem_image, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂, β]
    constructor
    · rintro rfl e he
      simp only [selected, mem_filter, he, true_and]
      cases w (Sum.inr e) <;> simp
    · intro hw
      ext e
      by_cases he : e ∈ G.edgeFinset
      · simp only [selected, mem_filter, he, true_and, hw e he, decide_eq_true_eq]
      · have hn : e ∉ F := fun h => he (hf h)
        simp only [selected, mem_filter, he, false_and, hn]
  rw [hc, pattern, prod_image (fun a _ b _ h => Sum.inr_injective h)]
  simp only [β, u, decide_eq_true_eq]
  rw [prod_ite, prod_const, prod_const, filter_mem_eq_inter, inter_eq_right.mpr hf,
    filter_notMem_eq_sdiff, card_sdiff_of_subset hf]

lemma mixed_empty (G : SimpleGraph V) (w : World (Bits V)) :
    mixed G ∅ w = (fromEdgeSet (selected G w : Set (Sym2 V))).Adj := by
  funext i j
  apply propext
  simp only [mixed, notMem_empty, ite_false, fromEdgeSet_adj, selected, mem_coe,
    mem_filter, mem_edgeFinset, mem_edgeSet]
  exact ⟨fun h => ⟨h, h.1.ne⟩, fun h => h.1⟩

/-- The reliability equals the chance that independent arcs lead from everywhere to `r`. -/
theorem reliability_eq_rooted (G : SimpleGraph V) (r : V) :
    reliability G p = prob p (fun w => Rooted r (mixed G univ w)) := by
  rw [← separate_arcs]
  let good := G.edgeFinset.powerset.filter fun F : Finset (Sym2 V) =>
    (fromEdgeSet (F : Set (Sym2 V))).Connected
  calc
    _ = ∑ F ∈ good, prob p (fun w => selected G w = F) :=
        sum_congr rfl fun F hF =>
          (prob_selected G F (mem_powerset.mp (mem_filter.mp hF).1)).symm
    _ = _ := by
        unfold prob
        rw [sum_comm]
        refine sum_congr rfl fun w _ => ?_
        rw [← sum_mul]
        congr 1
        have hs : selected G w ∈ G.edgeFinset.powerset :=
          mem_powerset.mpr (filter_subset _ _)
        beta_reduce
        rw [mixed_empty, ← connected_iff_rooted]
        by_cases h : (fromEdgeSet (selected G w : Set (Sym2 V))).Connected
        · rw [sum_eq_single (selected G w)]
          · simp [mark, h]
          · exact fun x _ hx => by simp [mark, Ne.symm hx]
          · exact fun hn => (hn (mem_filter.mpr ⟨hs, h⟩)).elim
        · rw [sum_eq_zero]
          · simp [mark, h]
          · intro x hx
            have hn : selected G w ≠ x := by
              rintro rfl; exact h (mem_filter.mp hx).2
            simp [mark, hn]

/-! ### Rows of arcs, and two-vertex traps -/

/-- The bits of the arcs leaving `i`. -/
def row (i : V) : Finset (Bits V) := univ.image fun k : V => Sum.inl (i,k)

lemma mem_row (i k : V) : (Sum.inl (i,k) : Bits V) ∈ row i := mem_image_of_mem _ (mem_univ k)

lemma row_disjoint {i j : V} (h : i ≠ j) : Disjoint (row i) (row j) := by
  apply Finset.disjoint_left.mpr
  intro e hi hj
  obtain ⟨a, _, rfl⟩ := mem_image.mp hi
  obtain ⟨b, _, he⟩ := mem_image.mp hj
  exact h (Prod.mk.inj (Sum.inl.inj he)).1.symm

/-- Isolation probability of `i`. -/
def z (G : SimpleGraph V) (p : ℝ) (i : V) : ℝ := (1 - p) ^ G.degree i

/-- Some arc leaves `i`. -/
def Act (G : SimpleGraph V) (i : V) (w : World (Bits V)) : Prop :=
  ∃ k, G.Adj i k ∧ w (Sum.inl (i,k)) = true

/-- The arc from `i` to `k` is present. -/
def To (i k : V) (w : World (Bits V)) : Prop := w (Sum.inl (i,k)) = true

/-- The only arc leaving `i` goes to `j`. -/
def Sole (G : SimpleGraph V) (i j : V) (w : World (Bits V)) : Prop :=
  ∀ k, G.Adj i k → w (Sum.inl (i,k)) = decide (k = j)

/-- The two ends of `e` have no arcs except those to each other. -/
def Both (G : SimpleGraph V) (e : V × V) (w : World (Bits V)) : Prop :=
  Sole G e.1 e.2 w ∧ Sole G e.2 e.1 w

lemma uses_act (G : SimpleGraph V) (i : V) : Uses (row i) (Act G i) := by
  intro w v h
  unfold Act
  exact exists_congr fun k => by rw [h _ (mem_row i k)]

lemma uses_to (i k : V) : Uses (row i) (To i k) := by
  intro w v h
  unfold To
  rw [h _ (mem_row i k)]

lemma uses_sole (G : SimpleGraph V) (i j : V) : Uses (row i) (Sole G i j) := by
  intro w v h
  unfold Sole
  exact forall_congr' fun k => by rw [h _ (mem_row i k)]

lemma prob_row (G : SimpleGraph V) (i : V) (β : V → Bool) :
    prob p (fun w : World (Bits V) => ∀ k, G.Adj i k → w (Sum.inl (i,k)) = β k) =
      ∏ k ∈ G.neighborFinset i, u p (β k) := by
  let γ : Bits V → Bool := fun b => match b with
    | Sum.inl e => β e.2
    | Sum.inr _ => false
  have h := pattern (p := p) ((G.neighborFinset i).image fun k => (Sum.inl (i,k) : Bits V)) γ
  rw [prod_image (fun a _ b _ h => (Prod.mk.inj (Sum.inl.inj h)).2)] at h
  rw [← h]
  exact congr fun w => by simp [γ]

lemma prob_none (G : SimpleGraph V) (i : V) :
    prob p (fun w => ¬ Act G i w) = z G p i := by
  have h := prob_row (p := p) G i fun _ => false
  simp only [u, Bool.false_eq_true, ite_false, prod_const, card_neighborFinset_eq_degree] at h
  rw [z, ← h]
  exact congr fun w => by simp [Act]

lemma prob_act (G : SimpleGraph V) (i : V) : prob p (Act G i) = 1 - z G p i := by
  have h := compl_prob (p := p) (Act G i)
  rw [prob_none] at h
  linarith

lemma prob_sole (G : SimpleGraph V) {i j : V} (hij : G.Adj i j) :
    prob p (Sole G i j) * (1 - p) = p * z G p i := by
  have h := prob_row (p := p) G i fun k => decide (k = j)
  have hj : j ∈ G.neighborFinset i := (G.mem_neighborFinset i j).mpr hij
  have h2 : ∏ k ∈ (G.neighborFinset i).erase j, u p (decide (k = j)) =
      (1 - p) ^ ((G.neighborFinset i).erase j).card := by
    rw [← prod_const]
    exact prod_congr rfl fun k hk => by simp [u, ne_of_mem_erase hk]
  rw [← mul_prod_erase _ _ hj, h2] at h
  have hc := card_erase_add_one hj
  rw [card_neighborFinset_eq_degree] at hc
  rw [show prob p (Sole G i j) = _ from h, z, ← hc, pow_succ]
  simp [u]; ring

lemma prob_to (i k : V) : prob p (To i k) = p := by
  have h := pattern (p := p) {(Sum.inl (i,k) : Bits V)} fun _ => true
  simp only [prod_singleton, u, ite_true] at h
  conv_rhs => rw [← h]
  exact congr fun w => by simp [To]

lemma prob_miss (G : SimpleGraph V) {i r : V} (h : G.Adj i r) :
    prob p (fun w => Act G i w ∧ ¬ To i r w) = (1 - p) - z G p i := by
  have h₁ := split_prob (p := p) (fun w => ¬ To i r w) (Act G i)
  have h₂ : prob p (fun w => ¬ To i r w ∧ ¬ Act G i w) = z G p i := by
    rw [← prob_none]
    exact congr fun w => ⟨fun h => h.2, fun hn => ⟨fun ht => hn ⟨r, h, ht⟩, hn⟩⟩
  rw [h₂, compl_prob, prob_to] at h₁
  rw [← h₁, add_sub_cancel_right]
  exact congr fun w => and_comm

/-- Conditional chance, given a nonempty row at `i`, that it is one prescribed arc. -/
def t (G : SimpleGraph V) (p : ℝ) (i : V) : ℝ := p / (1 - p) * z G p i / (1 - z G p i)

section Facts
variable (G : SimpleGraph V) (h0 : 0 < p) (h1 : p < 1)
include h0 h1

omit h0 in
lemma z_pos (i : V) : 0 < z G p i := pow_pos (by linarith) _

lemma z_lt (hd : ∀ v, 2 ≤ G.degree v) (i : V) : z G p i < 1 :=
  pow_lt_one₀ (by linarith) (by linarith) (by have := hd i; omega)

lemma t_pos (hd : ∀ v, 2 ≤ G.degree v) (i : V) : 0 < t G p i := by
  have := z_pos G h1 i
  have := z_lt G h0 h1 hd i
  have : 0 < 1 - p := by linarith
  unfold t
  apply div_pos _ (by linarith)
  positivity

lemma prob_both (hd : ∀ v, 2 ≤ G.degree v) {e : V × V} (he : G.Adj e.1 e.2) :
    prob p (Both G e) =
      t G p e.1 * t G p e.2 * ((1 - z G p e.1) * (1 - z G p e.2)) := by
  unfold Both
  rw [indep (uses_sole G e.1 e.2) (uses_sole G e.2 e.1) (row_disjoint he.ne)]
  have hq : 0 < 1 - p := by linarith
  have a := prob_sole (p := p) G he
  have b := prob_sole (p := p) G he.symm
  have c := z_lt G h0 h1 hd e.1
  have d := z_lt G h0 h1 hd e.2
  rw [← eq_div_iff hq.ne'] at a b
  rw [a, b]
  unfold t
  have : 1 - z G p e.1 ≠ 0 := by linarith
  have : 1 - z G p e.2 ≠ 0 := by linarith
  field_simp
end Facts

/-! ### The combined events -/

def Live (G : SimpleGraph V) (T : Finset V) (w : World (Bits V)) : Prop := ∀ i ∈ T, Act G i w

def Quiet (G : SimpleGraph V) (S : Finset (V × V)) (w : World (Bits V)) : Prop :=
  ∀ e ∈ S, ¬ Both G e w

/-- Some arc enters `r`. -/
def Hit (G : SimpleGraph V) (r : V) (w : World (Bits V)) : Prop :=
  ∃ k, G.Adj k r ∧ To k r w

def Calm (G : SimpleGraph V) (T : Finset V) (S : Finset (V × V)) (w : World (Bits V)) : Prop :=
  Live G T w ∧ Quiet G S w

/-- Pairs avoiding the vertex set `B`. -/
def away (S : Finset (V × V)) (B : Finset V) : Finset (V × V) :=
  S.filter fun e => e.1 ∉ B ∧ e.2 ∉ B

lemma uses_calm (G : SimpleGraph V) (T : Finset V) (S : Finset (V × V)) (B : Finset V) :
    Uses (univ \ B.biUnion row) (Calm G (T \ B) (away S B)) := by
  have sub : ∀ i ∉ B, row i ⊆ univ \ B.biUnion row := by
    intro i hi x hx
    refine mem_sdiff.mpr ⟨mem_univ _, fun h => ?_⟩
    obtain ⟨j, hj, hx'⟩ := mem_biUnion.mp h
    exact disjoint_left.mp (row_disjoint (by rintro rfl; exact hi hj)) hx hx'
  intro w v h
  refine and_congr ?_ ?_
  · exact forall_congr' fun i => forall_congr' fun hi =>
      (uses_act G i).mono' (sub i (mem_sdiff.mp hi).2) w v h
  · refine forall_congr' fun e => forall_congr' fun he => not_congr ?_
    have := (mem_filter.mp he).2
    exact and_congr ((uses_sole G _ _).mono' (sub _ this.1) w v h)
      ((uses_sole G _ _).mono' (sub _ this.2) w v h)

omit [Fintype V] in
lemma calm_sub (G : SimpleGraph V) (T : Finset V) (S : Finset (V × V)) (B : Finset V)
    (w : World (Bits V)) (h : Calm G T S w) : Calm G (T \ B) (away S B) w :=
  ⟨fun i hi => h.1 i (mem_sdiff.mp hi).1, fun e he => h.2 e (mem_filter.mp he).1⟩

/-- The pairs used in the estimate: edges missing `r`, each listed in one direction,
and such that `r` has a neighbour outside the pair. -/
def Good (G : SimpleGraph V) (r : V) (S : Finset (V × V)) : Prop :=
  ∀ e ∈ S, G.Adj e.1 e.2 ∧ e.1 ≠ r ∧ e.2 ≠ r ∧ (e.2,e.1) ∉ S ∧
    ∃ k, G.Adj k r ∧ k ≠ e.1 ∧ k ≠ e.2

omit [Fintype V] in
lemma sole_unique {G : SimpleGraph V} {i j k : V} {w : World (Bits V)}
    (hj : G.Adj i j) (sj : Sole G i j w) (sk : Sole G i k w) : j = k := by
  have h := (sj j hj).symm.trans (sk j hj)
  simpa using h

omit [Fintype V] in
/-- Two different good pairs cannot be traps together when they share a vertex. -/
lemma both_away {G : SimpleGraph V} {S : Finset (V × V)} {e f : V × V}
    (he : G.Adj e.1 e.2) (hf : G.Adj f.1 f.2) (hfS : f ∈ S) (hes : e ∉ S)
    (hes' : (e.2,e.1) ∉ S) {w : World (Bits V)} (be : Both G e w) (bf : Both G f w) :
    f ∈ away S {e.1, e.2} := by
  refine mem_filter.mpr ⟨hfS, ?_⟩
  obtain ⟨i,j⟩ := e
  obtain ⟨k,l⟩ := f
  simp only [mem_insert, mem_singleton, not_or]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rintro rfl
    cases sole_unique he be.1 bf.1
    exact hes hfS
  · rintro rfl
    cases sole_unique he.symm be.2 bf.1
    exact hes' hfS
  · rintro rfl
    cases sole_unique he be.1 bf.2
    exact hes' hfS
  · rintro rfl
    cases sole_unique he.symm be.2 bf.2
    exact hes hfS

lemma row_sub {i : V} {B : Finset V} (h : i ∈ B) : row i ⊆ B.biUnion row :=
  subset_biUnion_of_mem row h

omit [Fintype V] in
lemma act_of_sole {G : SimpleGraph V} {i j : V} (h : G.Adj i j) {w : World (Bits V)}
    (s : Sole G i j w) : Act G i w := ⟨j, h, by simpa using s j h⟩

/-- An arc from `k` to `r` settles the row of `k`. -/
lemma calm_to (G : SimpleGraph V) {r k : V} (hk : G.Adj k r) (T : Finset V)
    (S : Finset (V × V)) (hs : ∀ e ∈ S, e.1 ≠ r ∧ e.2 ≠ r) :
    prob p (fun w => Calm G T S w ∧ To k r w) =
      p * prob p (Calm G (T \ {k}) (away S {k})) := by
  have hu : Uses (({k} : Finset V).biUnion row) (To k r) :=
    (uses_to k r).mono' (row_sub (mem_singleton_self k))
  have h := indep (p := p) hu (uses_calm G T S {k}) disjoint_sdiff
  rw [prob_to] at h
  rw [← h]
  refine congr fun w => ⟨fun h => ⟨h.2, calm_sub G T S {k} w h.1⟩, fun h => ⟨⟨?_, ?_⟩, h.1⟩⟩
  · intro i hi
    by_cases hik : i = k
    · subst hik; exact ⟨r, hk, h.1⟩
    · exact h.2.1 i (mem_sdiff.mpr ⟨hi, by simpa using hik⟩)
  · intro e he b
    have no : ∀ j, j ≠ r → ¬ Sole G k j w := by
      intro j hj s
      have := s r hk
      have h' : w (Sum.inl (k,r)) = true := h.1
      rw [h'] at this
      exact hj (by simpa using this : r = j).symm
    refine h.2.2 e (mem_filter.mpr ⟨he, ?_, ?_⟩) b
    · intro hm
      have hm := mem_singleton.mp hm
      exact no e.2 (hs e he).2 (hm ▸ b.1)
    · intro hm
      have hm := mem_singleton.mp hm
      exact no e.1 (hs e he).1 (hm ▸ b.2)

lemma calm_not_to (G : SimpleGraph V) {r k : V} (T : Finset V) (S : Finset (V × V))
    (h0 : 0 ≤ p) (h1 : p ≤ 1) :
    prob p (fun w => Calm G T S w ∧ ¬ To k r w) ≤
      (1 - p) * prob p (Calm G (T \ {k}) (away S {k})) := by
  have hu : Uses (({k} : Finset V).biUnion row) (fun w => ¬ To k r w) :=
    ((uses_to k r).mono' (row_sub (mem_singleton_self k))).not'
  have h := indep (p := p) hu (uses_calm G T S {k}) disjoint_sdiff
  rw [compl_prob, prob_to] at h
  rw [← h]
  exact mono h0 h1 fun w h => ⟨h.2, calm_sub G T S {k} w h.1⟩

/-! ### The cost of one trap -/

section Step
variable (G : SimpleGraph V) (h0 : 0 < p) (h1 : p < 1) (hd : ∀ v, 2 ≤ G.degree v)
include h0 h1 hd

omit hd in
/-- Forcing a trap at `e` leaves the rows away from `e` free. -/
lemma trap_lower {r : V} {S : Finset (V × V)} {e : V × V} (hS : Good G r (insert e S))
    (he : e ∉ S) :
    prob p (Both G e) * prob p (fun w =>
      Calm G (univ.erase r \ {e.1,e.2}) (away S {e.1,e.2}) w ∧
        ∃ k, G.Adj k r ∧ k ≠ e.1 ∧ k ≠ e.2 ∧ To k r w) ≤
    prob p (fun w => (Calm G (univ.erase r) S w ∧ Hit G r w) ∧ Both G e w) := by
  have ge := hS e (mem_insert_self _ _)
  let B : Finset V := {e.1,e.2}
  have ub : Uses (B.biUnion row) (Both G e) :=
    ((uses_sole G _ _).mono' (row_sub (by simp [B]))).and'
      ((uses_sole G _ _).mono' (row_sub (by simp [B])))
  have ur : Uses (univ \ B.biUnion row) (fun w => Calm G (univ.erase r \ B) (away S B) w ∧
        ∃ k, G.Adj k r ∧ k ≠ e.1 ∧ k ≠ e.2 ∧ To k r w) := by
    refine (uses_calm G _ S B).and' ?_
    intro w v h
    refine exists_congr fun k => and_congr_right fun _ => and_congr_right fun a =>
      and_congr_right fun b => ?_
    refine (uses_to k r).mono' (fun x hx => mem_sdiff.mpr ⟨mem_univ _, fun hn => ?_⟩) w v h
    obtain ⟨j, hj, hx'⟩ := mem_biUnion.mp hn
    refine disjoint_left.mp (row_disjoint ?_) hx hx'
    rintro rfl
    simp [B, a, b] at hj
  rw [← indep ub ur disjoint_sdiff]
  refine mono h0.le h1.le ?_
  rintro w ⟨b, c, k, hk, k1, k2, tk⟩
  refine ⟨⟨⟨?_, ?_⟩, k, hk, tk⟩, b⟩
  · intro i hi
    by_cases hB : i ∈ B
    · rcases mem_insert.mp hB with h | h
      · rw [h]; exact act_of_sole ge.1 b.1
      · rw [mem_singleton.mp h]; exact act_of_sole ge.1.symm b.2
    · exact c.1 i (mem_sdiff.mpr ⟨hi, hB⟩)
  · intro f hf bf
    have gf := hS f (mem_insert_of_mem hf)
    exact c.2 f (both_away ge.1 gf.1 hf he
      (fun h => ge.2.2.2.1 (mem_insert_of_mem h)) b bf) bf

/-- Simple cost of a trap. -/
lemma step_simple {r : V} {S : Finset (V × V)} {e : V × V} (hS : Good G r (insert e S))
    (he : e ∉ S) :
    p * (t G p e.1 * t G p e.2) *
        prob p (fun w => Calm G (univ.erase r) S w ∧ Hit G r w) ≤
      prob p (fun w => (Calm G (univ.erase r) S w ∧ Hit G r w) ∧ Both G e w) := by
  refine le_trans ?_ (trap_lower G h0 h1 hS he)
  have ge := hS e (mem_insert_self _ _)
  obtain ⟨k, hk, k1, k2⟩ := ge.2.2.2.2
  set B : Finset V := {e.1,e.2} with hB
  set T := univ.erase r \ B
  set S' := away S B
  have hs' : ∀ f ∈ S', f.1 ≠ r ∧ f.2 ≠ r := fun f hf =>
    have := hS f (mem_insert_of_mem (mem_filter.mp hf).1)
    ⟨this.2.1, this.2.2.1⟩
  have low : p * prob p (Calm G T S') ≤ prob p (fun w => Calm G T S' w ∧
      ∃ k, G.Adj k r ∧ k ≠ e.1 ∧ k ≠ e.2 ∧ To k r w) := by
    refine le_trans ?_ (mono h0.le h1.le (P := fun w => Calm G T S' w ∧ To k r w)
      fun w h => ⟨h.1, k, hk, k1, k2, h.2⟩)
    rw [calm_to G hk T S' hs']
    exact mul_le_mul_of_nonneg_left (mono h0.le h1.le (calm_sub G T S' {k})) h0.le
  have up : prob p (fun w => Calm G (univ.erase r) S w ∧ Hit G r w) ≤
      ((1 - z G p e.1) * (1 - z G p e.2)) * prob p (Calm G T S') := by
    have ua : Uses (B.biUnion row) (fun w => Act G e.1 w ∧ Act G e.2 w) :=
      ((uses_act G _).mono' (row_sub (by simp [B]))).and'
        ((uses_act G _).mono' (row_sub (by simp [B])))
    have h := indep (p := p) (uses_act G e.1) (uses_act G e.2) (row_disjoint ge.1.ne)
    rw [prob_act, prob_act] at h
    rw [← h, ← indep ua (uses_calm G (univ.erase r) S B) disjoint_sdiff]
    exact mono h0.le h1.le fun w h =>
      ⟨⟨h.1.1 _ (by simp [ge.2.1]), h.1.1 _ (by simp [ge.2.2.1])⟩, calm_sub G _ S B w h.1⟩
  have t1 := t_pos G h0 h1 hd e.1
  have t2 := t_pos G h0 h1 hd e.2
  rw [prob_both G h0 h1 hd ge.1]
  have z1 := z_lt G h0 h1 hd e.1
  have z2 := z_lt G h0 h1 hd e.2
  have hz : 0 < (1 - z G p e.1) * (1 - z G p e.2) := mul_pos (by linarith) (by linarith)
  calc _ ≤ p * (t G p e.1 * t G p e.2) *
        (((1 - z G p e.1) * (1 - z G p e.2)) * prob p (Calm G T S')) :=
        mul_le_mul_of_nonneg_left up (by positivity)
    _ = t G p e.1 * t G p e.2 * ((1 - z G p e.1) * (1 - z G p e.2)) *
        (p * prob p (Calm G T S')) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left low (by positivity)

omit hd in
/-- Removing the traps one at a time, at cost `c e` each. -/
lemma avoid_all {r : V} (c : V × V → ℝ) (S : Finset (V × V)) (hS : Good G r S)
    (step : ∀ (S : Finset (V × V)) (e : V × V), Good G r (insert e S) → e ∉ S →
      c e * prob p (fun w => Calm G (univ.erase r) S w ∧ Hit G r w) ≤
      prob p (fun w => (Calm G (univ.erase r) S w ∧ Hit G r w) ∧ Both G e w)) :
    prob p (fun w => Calm G (univ.erase r) S w ∧ Hit G r w) ≤
      prob p (fun w => Live G (univ.erase r) w ∧ Hit G r w) *
        Real.exp (-∑ e ∈ S, c e) := by
  induction S using Finset.induction_on with
  | empty =>
    simp only [sum_empty, neg_zero, Real.exp_zero, mul_one]
    exact mono h0.le h1.le fun w h => ⟨h.1.1, h.2⟩
  | @insert e S he ih =>
    have hS' : Good G r S := fun f hf =>
      have := hS f (mem_insert_of_mem hf)
      ⟨this.1, this.2.1, this.2.2.1, fun h => this.2.2.2.1 (mem_insert_of_mem h),
        this.2.2.2.2⟩
    have ih := ih hS'
    have st := step S e hS he
    have sp := split_prob (p := p)
      (fun w => Calm G (univ.erase r) S w ∧ Hit G r w) (Both G e)
    have eq : prob p (fun w => Calm G (univ.erase r) (insert e S) w ∧ Hit G r w) =
        prob p (fun w => (Calm G (univ.erase r) S w ∧ Hit G r w) ∧ ¬ Both G e w) :=
      congr fun w => by
        simp only [Calm, Quiet, mem_insert, forall_eq_or_imp]; tauto
    rw [eq, sum_insert he, neg_add, Real.exp_add]
    set X := prob p (fun w => Calm G (univ.erase r) S w ∧ Hit G r w)
    have hX : 0 ≤ X := nonneg h0.le h1.le _
    have e1 := Real.add_one_le_exp (-c e)
    calc _ ≤ (1 - c e) * X := by linarith
      _ ≤ Real.exp (-c e) * X := mul_le_mul_of_nonneg_right (by linarith) hX
      _ ≤ Real.exp (-c e) * _ := mul_le_mul_of_nonneg_left ih (Real.exp_pos _).le
      _ = _ := by ring

end Step

/-! ### No arc into the root -/

omit [Fintype V] in
lemma one_sub_sum_le (N : Finset V) (f : V → ℝ) (h : ∀ i ∈ N, 0 ≤ f i ∧ f i ≤ 1) :
    1 - ∑ i ∈ N, f i ≤ ∏ i ∈ N, (1 - f i) := by
  induction N using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have ih := ih fun i hi => h i (mem_insert_of_mem hi)
    have ha' := h a (mem_insert_self _ _)
    have hs : 0 ≤ ∑ i ∈ s, f i := sum_nonneg fun i hi => (h i (mem_insert_of_mem hi)).1
    rw [sum_insert ha, prod_insert ha]
    nlinarith [mul_le_mul_of_nonneg_left ih (sub_nonneg.mpr ha'.2), mul_nonneg ha'.1 hs]

section Root
variable (G : SimpleGraph V) (h0 : 0 < p) (h1 : p < 1) (hd : ∀ v, 2 ≤ G.degree v)
include h0 h1 hd

omit hd in
lemma geom_low (d : ℕ) : p * d * (1-p)^d ≤ (1-p) * (1 - (1-p)^d) := by
  induction d with
  | zero => simp
  | succ d ih =>
    have hq : 0 < 1 - p := by linarith
    have a : 0 < (1-p)^d := by positivity
    have b : (1-p)^d ≤ 1 := pow_le_one₀ hq.le (by linarith)
    rw [pow_succ]
    push_cast
    nlinarith [mul_le_mul_of_nonneg_left ih hq.le,
      mul_nonneg (mul_nonneg h0.le hq.le) (sub_nonneg.mpr b)]

/-- `degree * t ≤ 1`. -/
lemma degree_t (i : V) : G.degree i * t G p i ≤ 1 := by
  have a := geom_low h0 h1 (G.degree i)
  have b := z_lt G h0 h1 hd i
  have hq : 0 < 1 - p := by linarith
  unfold t
  rw [← mul_div_assoc, div_le_one (by linarith), div_mul_eq_mul_div, ← mul_div_assoc,
    div_le_iff₀ hq]
  unfold z at *
  linarith

lemma t_le_one (i : V) : t G p i ≤ 1 := by
  have a := degree_t G h0 h1 hd i
  have b := t_pos G h0 h1 hd i
  have : (2 : ℝ) ≤ G.degree i := by exact_mod_cast hd i
  nlinarith

lemma live_hit (r : V) :
    prob p (fun w => Live G (univ.erase r) w ∧ Hit G r w) ≤
      (∏ v, (1 - z G p v)) *
        (1 + (1 - p) / p * (t G p r * ∑ i ∈ G.neighborFinset r, t G p i)) := by
  have hq : 0 < 1 - p := by linarith
  set T := univ.erase r with hT
  set N := G.neighborFinset r with hN
  have hz := z_lt G h0 h1 hd
  have hsub : N ⊆ T := fun i hi =>
    mem_erase.mpr ⟨((G.mem_neighborFinset r i).mp hi).ne', mem_univ _⟩
  have live : prob p (Live G T) = ∏ i ∈ T, (1 - z G p i) := by
    have h := indep_all (p := p) T row (fun i => Act G i) (fun i _ => uses_act G i)
      (fun a _ b _ h => row_disjoint h)
    simp only [prob_act] at h
    exact h
  have miss : prob p (fun w => Live G T w ∧ ¬ Hit G r w) =
      (∏ i ∈ T, (1 - z G p i)) * ((1-p)^G.degree r * ∏ i ∈ N, (1 - t G p i)) := by
    have h := indep_all (p := p) T row
      (fun i w => Act G i w ∧ ¬ (G.Adj i r ∧ To i r w)) (fun i _ => (uses_act G i).and'
        (Uses.not' fun w v h => and_congr_right fun _ => uses_to i r w v h))
      (fun a _ b _ h => row_disjoint h)
    have e : prob p (fun w => Live G T w ∧ ¬ Hit G r w) =
        prob p (fun w => ∀ i ∈ T, Act G i w ∧ ¬ (G.Adj i r ∧ To i r w)) := by
      refine congr fun w => ⟨fun h i hi => ⟨h.1 i hi, fun a => h.2 ⟨i, a⟩⟩, fun h => ?_⟩
      exact ⟨fun i hi => (h i hi).1, fun ⟨i, a⟩ =>
        (h i (mem_erase.mpr ⟨a.1.ne, mem_univ _⟩)).2 a⟩
    rw [e, h, ← card_neighborFinset_eq_degree, ← hN, ← prod_const, ← prod_mul_distrib,
      ← prod_sdiff hsub, ← prod_sdiff hsub, mul_assoc, ← prod_mul_distrib]
    congr 1
    · refine prod_congr rfl fun i hi => ?_
      have hn : ¬ G.Adj i r := fun a =>
        (mem_sdiff.mp hi).2 ((G.mem_neighborFinset r i).mpr a.symm)
      rw [← prob_act]
      exact congr fun w => by simp [hn]
    · refine prod_congr rfl fun i hi => ?_
      have ha : G.Adj i r := ((G.mem_neighborFinset r i).mp hi).symm
      have := prob_miss (p := p) G ha
      simp only [ha, true_and]
      rw [this, t]
      have : 1 - z G p i ≠ 0 := by have := hz i; linarith
      field_simp
      ring
  have sp := split_prob (p := p) (Live G T) (Hit G r)
  rw [live, miss] at sp
  set Q := ∏ i ∈ T, (1 - z G p i) with hQ
  have Qpos : 0 < Q := prod_pos fun i _ => by have := hz i; linarith
  have low := one_sub_sum_le N (t G p) fun i _ =>
    ⟨(t_pos G h0 h1 hd i).le, t_le_one G h0 h1 hd i⟩
  have hall : ∏ v, (1 - z G p v) = (1 - z G p r) * Q := by
    rw [hQ, hT, mul_prod_erase univ (fun v => 1 - z G p v) (mem_univ r)]
  have zr : (1-p)^G.degree r = z G p r := rfl
  have zp := z_pos G h1 r
  have hr := hz r
  have ht : (1 - z G p r) * ((1-p)/p * (t G p r * ∑ i ∈ N, t G p i)) =
      z G p r * ∑ i ∈ N, t G p i := by
    rw [t]
    have : 1 - z G p r ≠ 0 := by linarith
    field_simp
  rw [zr] at sp
  rw [hall]
  calc _ = Q * (1 - z G p r * ∏ i ∈ N, (1 - t G p i)) := by linarith
    _ ≤ Q * (1 - z G p r * (1 - ∑ i ∈ N, t G p i)) := by gcongr
    _ = Q * ((1 - z G p r) + (1 - z G p r) * ((1-p)/p * (t G p r * ∑ i ∈ N, t G p i))) := by
        rw [ht]; ring
    _ = _ := by ring

omit h0 h1 hd in
lemma rooted_events (hn : 2 ≤ Fintype.card V) (r : V) {S : Finset (V × V)}
    (hS : Good G r S) (w : World (Bits V)) (h : Rooted r (mixed G univ w)) :
    Calm G (univ.erase r) S w ∧ Hit G r w := by
  have arc : ∀ {i j}, mixed G univ w i j → G.Adj i j ∧ w (Sum.inl (i,j)) = true := by
    intro i j h; simpa [mixed] using h
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro i hi
    obtain ⟨a, ha, b, _, hab⟩ := h {i} ⟨i, rfl⟩ (fun e => (mem_erase.mp hi).1 e.symm)
    rw [Set.mem_singleton_iff] at ha
    subst ha
    exact ⟨b, arc hab⟩
  · intro e he b
    have g := hS e he
    obtain ⟨x, hx, y, hy, hxy⟩ := h {e.1, e.2} ⟨e.1, Or.inl rfl⟩ (by
      rintro (h | h)
      · exact g.2.1 h.symm
      · exact g.2.2.1 (Set.mem_singleton_iff.mp h).symm)
    obtain ⟨hadj, hw⟩ := arc hxy
    rcases hx with rfl | hx
    · have := b.1 y hadj
      rw [hw] at this
      exact hy (Or.inr (by simpa using this))
    · rw [Set.mem_singleton_iff] at hx
      subst hx
      have := b.2 y hadj
      rw [hw] at this
      exact hy (Or.inl (by simpa using this))
  · have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp hn
    obtain ⟨s, hs⟩ := exists_ne r
    obtain ⟨x, _, y, hy, hxy⟩ := h {v | v ≠ r} ⟨s, hs⟩ (fun h => h rfl)
    have : y = r := by simpa using hy
    subst this
    exact ⟨x, arc hxy⟩

/-- **Root criterion.** If at some root the traps outweigh the root correction, the product
bound holds strictly. -/
lemma criterion (hn : 2 ≤ Fintype.card V) (r : V) (S : Finset (V × V)) (hS : Good G r S)
    (c : V × V → ℝ)
    (step : ∀ (S : Finset (V × V)) (e : V × V), Good G r (insert e S) → e ∉ S →
      c e * prob p (fun w => Calm G (univ.erase r) S w ∧ Hit G r w) ≤
      prob p (fun w => (Calm G (univ.erase r) S w ∧ Hit G r w) ∧ Both G e w))
    (hc : (1 - p) / p * (t G p r * ∑ i ∈ G.neighborFinset r, t G p i) ≤ ∑ e ∈ S, c e) :
    reliability G p < ∏ v, (1 - (1 - p) ^ G.degree v) := by
  rw [reliability_eq_rooted G r]
  have hz := z_lt G h0 h1 hd
  have Qpos : 0 < ∏ v, (1 - z G p v) := prod_pos fun i _ => by have := hz i; linarith
  refine lt_of_le_of_lt (mono h0.le h1.le (rooted_events G hn r hS)) ?_
  refine lt_of_le_of_lt (avoid_all G h0 h1 c S hS step) ?_
  set x := (1 - p) / p * (t G p r * ∑ i ∈ G.neighborFinset r, t G p i) with hx
  have xpos : 0 < x := by
    have hq : 0 < 1 - p := by linarith
    have : 0 < ∑ i ∈ G.neighborFinset r, t G p i := by
      refine sum_pos (fun i _ => t_pos G h0 h1 hd i) (card_pos.mp ?_)
      rw [card_neighborFinset_eq_degree]
      have := hd r; omega
    have := t_pos G h0 h1 hd r
    positivity
  have e1 : (1 + x) * Real.exp (-∑ e ∈ S, c e) < 1 := by
    have h : 1 + x < Real.exp (∑ e ∈ S, c e) := by
      have := Real.add_one_lt_exp (x := x) xpos.ne'
      have := Real.exp_le_exp.mpr hc
      linarith
    rw [Real.exp_neg, ← div_eq_mul_inv, div_lt_one (Real.exp_pos _)]
    exact h
  calc _ ≤ ((∏ v, (1 - z G p v)) * (1 + x)) * Real.exp (-∑ e ∈ S, c e) :=
        mul_le_mul_of_nonneg_right (live_hit G h0 h1 hd r) (Real.exp_pos _).le
    _ = (∏ v, (1 - z G p v)) * ((1 + x) * Real.exp (-∑ e ∈ S, c e)) := by ring
    _ < (∏ v, (1 - z G p v)) * 1 := mul_lt_mul_of_pos_left e1 Qpos
    _ = _ := by simp [z]
end Root

/-! ### Choosing the root -/

/-- Edges, listed in both directions. -/
def arcs (G : SimpleGraph V) : Finset (V × V) := univ.filter fun e => G.Adj e.1 e.2

def Usable (G : SimpleGraph V) (r : V) (e : V × V) : Prop :=
  G.Adj e.1 e.2 ∧ e.1 ≠ r ∧ e.2 ≠ r ∧ ∃ k, G.Adj k r ∧ k ≠ e.1 ∧ k ≠ e.2

def usable (G : SimpleGraph V) (r : V) : Finset (V × V) := univ.filter (Usable G r)

/-- One direction of every usable edge. -/
def oneWay (G : SimpleGraph V) (r : V) : Finset (V × V) :=
  (usable G r).filter fun e => Fintype.equivFin V e.1 < Fintype.equivFin V e.2

lemma good_oneWay (G : SimpleGraph V) (r : V) : Good G r (oneWay G r) := by
  intro e he
  obtain ⟨h1, h2⟩ := mem_filter.mp he
  have h := (mem_filter.mp h1).2
  exact ⟨h.1, h.2.1, h.2.2.1, fun h' => lt_asymm h2 (mem_filter.mp h').2, h.2.2.2⟩

lemma sum_oneWay (G : SimpleGraph V) (r : V) (f : V × V → ℝ) (hf : ∀ i j, f (i,j) = f (j,i)) :
    ∑ e ∈ usable G r, f e = 2 * ∑ e ∈ oneWay G r, f e := by
  rw [← sum_filter_add_sum_filter_not (usable G r)
    fun e => Fintype.equivFin V e.1 < Fintype.equivFin V e.2, two_mul]
  congr 1
  have us : ∀ i j, (i,j) ∈ usable G r → (j,i) ∈ usable G r := by
    intro i j h
    obtain ⟨a, b, c, k, d, e, f⟩ := (mem_filter.mp h).2
    exact mem_filter.mpr ⟨mem_univ _, a.symm, c, b, k, d, f, e⟩
  refine sum_nbij' (fun e => (e.2,e.1)) (fun e => (e.2,e.1)) ?_ ?_ ?_ ?_ ?_
  · intro e he
    obtain ⟨a, b⟩ := mem_filter.mp he
    refine mem_filter.mpr ⟨us _ _ a, lt_of_le_of_ne (not_lt.mp b) fun h => ?_⟩
    exact (mem_filter.mp a).2.1.ne ((Fintype.equivFin V).injective h).symm
  · intro e he
    obtain ⟨a, b⟩ := mem_filter.mp he
    exact mem_filter.mpr ⟨us _ _ a, not_lt.mpr b.le⟩
  · intro e _; rfl
  · intro e _; rfl
  · intro e _; exact hf _ _

/-- Weight of the edges at `v`. -/
def load (G : SimpleGraph V) (p : ℝ) (v : V) : ℝ := t G p v * ∑ i ∈ G.neighborFinset v, t G p i

lemma sum_arcs (G : SimpleGraph V) (f : V → V → ℝ) :
    ∑ e ∈ arcs G, f e.1 e.2 = ∑ v, ∑ i ∈ G.neighborFinset v, f v i := by
  rw [arcs, sum_filter, Fintype.sum_prod_type]
  refine sum_congr rfl fun v _ => ?_
  rw [← sum_filter]
  exact sum_congr (by ext; simp) fun _ _ => rfl

lemma sum_load (G : SimpleGraph V) :
    ∑ e ∈ arcs G, t G p e.1 * t G p e.2 = ∑ v, load G p v := by
  rw [sum_arcs G fun a b => t G p a * t G p b]
  exact sum_congr rfl fun v _ => (mul_sum _ _ _).symm

section Main
variable (G : SimpleGraph V) (h0 : 0 < p) (h1 : p < 1) (hd : ∀ v, 2 ≤ G.degree v)
include h0 h1 hd

lemma t_anti {i r : V} (h : G.degree r ≤ G.degree i) : t G p i ≤ t G p r := by
  have hz : z G p i ≤ z G p r := pow_le_pow_of_le_one (by linarith) (by linarith) h
  have a := z_lt G h0 h1 hd r
  have b := z_pos G h1 i
  have hq : 0 < 1 - p := by linarith
  unfold t
  exact div_le_div₀ (by have := z_pos G h1 r; positivity) (by gcongr) (by linarith) (by linarith)

/-- Discarding the edges at `r`, and an edge joining the only two neighbours of `r`,
costs at most three times the load of `r`. -/
lemma usable_low (r : V) :
    ∑ v, load G p v - 3 * load G p r ≤ ∑ e ∈ usable G r, t G p e.1 * t G p e.2 := by
  let τ : V × V → ℝ := fun e => t G p e.1 * t G p e.2
  have tp := t_pos G h0 h1 hd
  have τ0 : ∀ e, 0 ≤ τ e := fun e => (mul_pos (tp _) (tp _)).le
  set N := G.neighborFinset r with hN
  let A := N.image fun i => (r,i)
  let B := N.image fun i => (i,r)
  let C := (arcs G).filter fun e => ∀ k, G.Adj k r → k = e.1 ∨ k = e.2
  have sA : ∑ e ∈ A, τ e = load G p r := by
    rw [sum_image (fun a _ b _ h => (Prod.mk.inj h).2), load, mul_sum]
  have sB : ∑ e ∈ B, τ e = load G p r := by
    rw [sum_image (fun a _ b _ h => (Prod.mk.inj h).1), load, mul_sum]
    exact sum_congr rfl fun i _ => mul_comm _ _
  have full : ∀ e ∈ C, N = {e.1,e.2} := by
    intro e he
    have h := (mem_filter.mp he).2
    refine eq_of_subset_of_card_le (fun k hk => ?_) ?_
    · have := h k ((G.mem_neighborFinset r k).mp hk).symm
      simpa using this
    · rw [card_neighborFinset_eq_degree]
      exact card_le_two.trans (hd r)
  have inj : Set.InjOn Prod.fst (C : Set (V × V)) := by
    intro e he f hf h
    have a := full e he
    rw [full f hf] at a
    have m : f.2 ∈ ({e.1,e.2} : Finset V) := by rw [← a]; simp
    have ne := (mem_filter.mp (mem_filter.mp hf).1).2.ne
    rcases mem_insert.mp m with m | m
    · exact (ne (h.symm.trans m.symm)).elim
    · exact Prod.ext h (mem_singleton.mp m).symm
  have sC : ∑ e ∈ C, τ e ≤ load G p r := by
    calc _ ≤ ∑ e ∈ C, t G p r * t G p e.1 := by
          refine sum_le_sum fun e he => ?_
          have c : G.degree r ≤ G.degree e.2 := by
            rw [← card_neighborFinset_eq_degree, ← hN, full e he]
            exact card_le_two.trans (hd _)
          change t G p e.1 * t G p e.2 ≤ _
          rw [mul_comm (t G p e.1)]
          exact mul_le_mul_of_nonneg_right (t_anti G h0 h1 hd c) (tp _).le
      _ = t G p r * ∑ i ∈ C.image Prod.fst, t G p i := by
          rw [sum_image inj, mul_sum]
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg ?_
            fun i _ _ => (tp i).le) (tp r).le
          intro i hi
          obtain ⟨e, he, rfl⟩ := mem_image.mp hi
          change e.1 ∈ N
          rw [full e he]; simp
  have cover : arcs G ⊆ usable G r ∪ (A ∪ (B ∪ C)) := by
    rintro ⟨i,j⟩ he
    have a : G.Adj i j := (mem_filter.mp he).2
    simp only [mem_union]
    by_cases hi : i = r
    · subst hi
      exact Or.inr (Or.inl (mem_image.mpr ⟨j, (G.mem_neighborFinset i j).mpr a, rfl⟩))
    by_cases hj : j = r
    · subst hj
      exact Or.inr (Or.inr (Or.inl
        (mem_image.mpr ⟨i, (G.mem_neighborFinset j i).mpr a.symm, rfl⟩)))
    by_cases hk : ∃ k, G.Adj k r ∧ k ≠ i ∧ k ≠ j
    · exact Or.inl (mem_filter.mpr ⟨mem_univ _, a, hi, hj, hk⟩)
    · push Not at hk
      refine Or.inr (Or.inr (Or.inr (mem_filter.mpr ⟨he, fun k h => ?_⟩)))
      by_cases h' : k = i
      · exact Or.inl h'
      · exact Or.inr (hk k h h')
  have un : ∀ X Y : Finset (V × V), ∑ e ∈ X ∪ Y, τ e ≤ ∑ e ∈ X, τ e + ∑ e ∈ Y, τ e := by
    intro X Y
    rw [← sum_union_inter]
    exact le_add_of_nonneg_right (sum_nonneg fun e _ => τ0 e)
  have h := sum_le_sum_of_subset_of_nonneg cover fun e _ _ => τ0 e
  have a := un (usable G r) (A ∪ (B ∪ C))
  have b := un A (B ∪ C)
  have c := un B C
  have s : ∑ e ∈ arcs G, τ e = ∑ v, load G p v := sum_load G
  change _ ≤ ∑ e ∈ usable G r, τ e
  linarith

end Main

/-- **Product bound, quadratic range.** Let every vertex of `G` have at least two neighbours,
keep each edge independently with probability `0 < p < 1`, and suppose that the number of
vertices is at least `3 + 2(1-p)/p²`. Then the chance that the kept edges connect all vertices
is strictly below the product, over the vertices, of the chance that the vertex keeps an edge. -/
theorem reliability_lt_prod (G : SimpleGraph V) (h0 : 0 < p) (h1 : p < 1)
    (hd : ∀ v, 2 ≤ G.degree v) (hn : 3 + 2 * (1 - p) / p ^ 2 ≤ Fintype.card V) :
    reliability G p < ∏ v, (1 - (1 - p) ^ G.degree v) := by
  have hq : 0 < 1 - p := by linarith
  have hn3 : (3 : ℝ) ≤ Fintype.card V := le_trans (by
    have : 0 ≤ 2 * (1 - p) / p ^ 2 := by positivity
    linarith) hn
  have hn3' : 3 ≤ Fintype.card V := by exact_mod_cast hn3
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨r, _, hr⟩ := exists_min_image univ (load G p) univ_nonempty
  have tp := t_pos G h0 h1 hd
  refine criterion G h0 h1 hd (by omega) r (oneWay G r) (good_oneWay G r)
    (fun e => p * (t G p e.1 * t G p e.2)) (fun S e a b => step_simple G h0 h1 hd a b) ?_
  have low := usable_low G h0 h1 hd r
  rw [sum_oneWay G r (fun e => t G p e.1 * t G p e.2) (fun i j => mul_comm _ _)] at low
  have avg : Fintype.card V * load G p r ≤ ∑ v, load G p v := by
    have := card_nsmul_le_sum univ (load G p) (load G p r) fun i hi => hr i hi
    simpa [nsmul_eq_mul] using this
  have lp : 0 ≤ load G p r := mul_nonneg (tp r).le (sum_nonneg fun i _ => (tp i).le)
  rw [← mul_sum]
  change (1 - p) / p * load G p r ≤ _
  have key : (1 - p) / p ≤ p * ((Fintype.card V - 3) / 2) := by
    have h : 2 * (1 - p) / p ^ 2 ≤ Fintype.card V - 3 := by linarith
    rw [div_le_iff₀ (by positivity)] at h
    rw [div_le_iff₀ h0]
    linarith
  calc _ ≤ p * ((Fintype.card V - 3) / 2) * load G p r := mul_le_mul_of_nonneg_right key lp
    _ = p * ((Fintype.card V * load G p r - 3 * load G p r) / 2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) h0.le

/-! ### The linear range: a finer cost, averaged over all roots -/

/-- `t v` if `v` is a neighbour of the root, else `0`. -/
def near (G : SimpleGraph V) (p : ℝ) (r v : V) : ℝ := if G.Adj v r then t G p v else 0

/-- A lower estimate for the cost of the trap `e` when the root is `r`. -/
def fine (G : SimpleGraph V) (p : ℝ) (r : V) (e : V × V) : ℝ :=
  t G p e.1 * t G p e.2 *
    (1 / 3 - (1 - p) ^ 2 / (9 * p) * (near G p r e.1 + near G p r e.2))

section Fine
variable (G : SimpleGraph V) (h0 : 0 < p) (h1 : p < 1) (hd : ∀ v, 2 ≤ G.degree v)
include h0 h1 hd

/-- Chance of an arc `i → r` together with a nonempty row at `j`. -/
lemma to_act_le {r i j : V} (hij : i ≠ j) :
    prob p (fun w => (G.Adj i r ∧ To i r w) ∧ Act G j w) ≤
      (1 - z G p i) * (1 - z G p j) * ((if G.Adj i r then p else 0) +
        (1 - p) * near G p r i) := by
  by_cases h : G.Adj i r
  · have e := indep (p := p) (uses_to i r) (uses_act G j) (row_disjoint hij)
    simp only [h, true_and, ite_true, near]
    rw [e, prob_to, prob_act]
    have hz := z_lt G h0 h1 hd i
    have : 1 - z G p i ≠ 0 := by linarith
    have hq : 1 - p ≠ 0 := by linarith
    refine le_of_eq ?_
    unfold t
    field_simp
    ring
  · simp [h, near, prob, mark]

/-- Finer cost of a trap: only arcs from the trap into the root are lost. -/
lemma step_fine {r : V} {S : Finset (V × V)} {e : V × V} (hS : Good G r (insert e S))
    (he : e ∉ S) :
    fine G p r e * prob p (fun w => Calm G (univ.erase r) S w ∧ Hit G r w) ≤
      prob p (fun w => (Calm G (univ.erase r) S w ∧ Hit G r w) ∧ Both G e w) := by
  refine le_trans ?_ (trap_lower G h0 h1 hS he)
  have ge := hS e (mem_insert_self _ _)
  obtain ⟨k, hk, k1, k2⟩ := ge.2.2.2.2
  have hq : 0 < 1 - p := by linarith
  set B : Finset V := {e.1,e.2} with hB
  set T := univ.erase r \ B
  set S' := away S B
  let H : World (Bits V) → Prop := fun w => ∃ k, G.Adj k r ∧ k ≠ e.1 ∧ k ≠ e.2 ∧ To k r w
  have hs' : ∀ f ∈ S', f.1 ≠ r ∧ f.2 ≠ r := fun f hf =>
    have := hS f (mem_insert_of_mem (mem_filter.mp hf).1)
    ⟨this.2.1, this.2.2.1⟩
  set g := prob p (fun w => Calm G T S' w ∧ H w) with hg
  set b := prob p (fun w => Calm G T S' w ∧ ¬ H w) with hb
  have g0 : 0 ≤ g := nonneg h0.le h1.le _
  have low : p * prob p (Calm G (T \ {k}) (away S' {k})) ≤ g := by
    rw [← calm_to G hk T S' hs']
    exact mono h0.le h1.le fun w h => ⟨h.1, k, hk, k1, k2, h.2⟩
  have high : b ≤ (1 - p) * prob p (Calm G (T \ {k}) (away S' {k})) :=
    le_trans (mono h0.le h1.le fun w h => ⟨h.1, fun hw => h.2 ⟨k, hk, k1, k2, hw⟩⟩)
      (calm_not_to G (r := r) T S' h0.le h1.le)
  have ratio : p * b ≤ (1 - p) * g := by
    nlinarith [mul_le_mul_of_nonneg_left high h0.le, mul_le_mul_of_nonneg_left low hq.le]
  -- the rows outside the pair
  have ur : Uses (univ \ B.biUnion row) H := by
    intro w v h
    refine exists_congr fun k => and_congr_right fun _ => and_congr_right fun a =>
      and_congr_right fun b => ?_
    refine (uses_to k r).mono' (fun x hx => mem_sdiff.mpr ⟨mem_univ _, fun hn => ?_⟩) w v h
    obtain ⟨j, hj, hx'⟩ := mem_biUnion.mp hn
    refine disjoint_left.mp (row_disjoint ?_) hx hx'
    rintro rfl
    simp [hB, a, b] at hj
  have r1 : row e.1 ⊆ B.biUnion row := row_sub (by simp [hB])
  have r2 : row e.2 ⊆ B.biUnion row := row_sub (by simp [hB])
  have a1 := (uses_act G e.1).mono' r1
  have a2 := (uses_act G e.2).mono' r2
  have uc := uses_calm G (univ.erase r) S B
  let D₁ : World (Bits V) → Prop := fun w => (G.Adj e.1 r ∧ To e.1 r w) ∧ Act G e.2 w
  let D₂ : World (Bits V) → Prop := fun w => (G.Adj e.2 r ∧ To e.2 r w) ∧ Act G e.1 w
  have u1 : Uses (B.biUnion row) D₁ :=
    Uses.and' (fun w v h => and_congr_right fun _ => (uses_to e.1 r).mono' r1 w v h) a2
  have u2 : Uses (B.biUnion row) D₂ :=
    Uses.and' (fun w v h => and_congr_right fun _ => (uses_to e.2 r).mono' r2 w v h) a1
  have i0 := indep (p := p) (a1.and' a2) (uc.and' ur) disjoint_sdiff
  have i1 := indep (p := p) u1 (uc.and' ur.not') disjoint_sdiff
  have i2 := indep (p := p) u2 (uc.and' ur.not') disjoint_sdiff
  have ha := indep (p := p) (uses_act G e.1) (uses_act G e.2) (row_disjoint ge.1.ne)
  rw [prob_act, prob_act] at ha
  rw [ha] at i0
  have d1 := to_act_le G h0 h1 hd (r := r) ge.1.ne
  have d2 := to_act_le G h0 h1 hd (r := r) ge.1.ne'
  set Z := (1 - z G p e.1) * (1 - z G p e.2) with hZ
  have z1 := z_lt G h0 h1 hd e.1
  have z2 := z_lt G h0 h1 hd e.2
  have Zpos : 0 < Z := mul_pos (by linarith) (by linarith)
  have un : ∀ P Q R : World (Bits V) → Prop, prob p (fun w => P w ∨ Q w ∨ R w) ≤
      prob p P + prob p Q + prob p R := by
    intro P Q R
    simp only [prob, ← sum_add_distrib, ← add_mul]
    refine sum_le_sum fun w _ => mul_le_mul_of_nonneg_right ?_ (wt_nonneg h0.le h1.le w)
    by_cases h : P w <;> by_cases h' : Q w <;> by_cases h'' : R w <;>
      norm_num [mark, h, h', h'']
  have b0 : 0 ≤ b := nonneg h0.le h1.le _
  have nn : ∀ v, 0 ≤ near G p r v := fun v => by
    unfold near; split
    · exact (t_pos G h0 h1 hd v).le
    · exact le_rfl
  have ap : ∀ v, (if G.Adj v r then p else 0) ≤ p := fun v => by split <;> linarith
  set n₁ := near G p r e.1
  set n₂ := near G p r e.2
  have total : prob p (fun w => Calm G (univ.erase r) S w ∧ Hit G r w) ≤
      Z * g + Z * (p + (1 - p) * n₁) * b + Z * (p + (1 - p) * n₂) * b := by
    refine le_trans (mono h0.le h1.le ?_) ((un
      (fun w => (Act G e.1 w ∧ Act G e.2 w) ∧ (Calm G T S' w ∧ H w))
      (fun w => D₁ w ∧ (Calm G T S' w ∧ ¬ H w))
      (fun w => D₂ w ∧ (Calm G T S' w ∧ ¬ H w))).trans ?_)
    · intro w h
      have c := calm_sub G _ S B w h.1
      have A1 := h.1.1 e.1 (by simp [ge.2.1])
      have A2 := h.1.1 e.2 (by simp [ge.2.2.1])
      by_cases hH : H w
      · exact Or.inl ⟨⟨A1, A2⟩, c, hH⟩
      · obtain ⟨j, hj, tj⟩ := h.2
        by_cases j1 : j = e.1
        · subst j1; exact Or.inr (Or.inl ⟨⟨⟨hj, tj⟩, A2⟩, c, hH⟩)
        by_cases j2 : j = e.2
        · subst j2; exact Or.inr (Or.inr ⟨⟨⟨hj, tj⟩, A1⟩, c, hH⟩)
        exact (hH ⟨j, hj, j1, j2, tj⟩).elim
    · rw [i0, i1, i2]
      refine add_le_add (add_le_add le_rfl ?_) ?_
      · refine mul_le_mul_of_nonneg_right (d1.trans ?_) b0
        exact mul_le_mul_of_nonneg_left (by linarith [ap e.1]) Zpos.le
      · refine mul_le_mul_of_nonneg_right (d2.trans ?_) b0
        rw [mul_comm (1 - z G p e.2)]
        exact mul_le_mul_of_nonneg_left (by linarith [ap e.2]) Zpos.le
  have n1 := nn e.1
  have n2 := nn e.2
  set y := (1 - p) ^ 2 / p * (n₁ + n₂) with hy
  have y0 : 0 ≤ y := by positivity
  have total' : prob p (fun w => Calm G (univ.erase r) S w ∧ Hit G r w) ≤ Z * g * (3 + y) := by
    refine total.trans ?_
    have m : 0 ≤ 2 * p + (1 - p) * (n₁ + n₂) := by positivity
    have h := mul_le_mul_of_nonneg_left ratio m
    have h' : (2 * p + (1 - p) * (n₁ + n₂)) * b ≤ g * (2 * (1 - p) + y) := by
      have : (2 * p + (1 - p) * (n₁ + n₂)) * ((1 - p) * g) = p * (g * (2 * (1 - p) + y)) := by
        rw [hy]; field_simp
      rw [this] at h
      nlinarith
    have h'' : g * (2 * (1 - p) + y) ≤ g * (2 + y) :=
      mul_le_mul_of_nonneg_left (by linarith) g0
    have := mul_le_mul_of_nonneg_left (h'.trans h'') Zpos.le
    linarith
  rw [prob_both G h0 h1 hd ge.1]
  have t1 := t_pos G h0 h1 hd e.1
  have t2 := t_pos G h0 h1 hd e.2
  have fe : fine G p r e = t G p e.1 * t G p e.2 * (1 / 3 - y / 9) := by
    have k : (1 - p) ^ 2 / (9 * p) = (1 - p) ^ 2 / p / 9 := by field_simp
    change t G p e.1 * t G p e.2 * (1 / 3 - (1 - p) ^ 2 / (9 * p) * (n₁ + n₂)) = _
    rw [hy, k]; ring
  rw [fe]
  set X := prob p (fun w => Calm G (univ.erase r) S w ∧ Hit G r w)
  have X0 : 0 ≤ X := nonneg h0.le h1.le _
  have main : (1 / 3 - y / 9) * X ≤ Z * g := by
    have zg : 0 ≤ Z * g := by positivity
    by_cases hs : 1 / 3 - y / 9 ≤ 0
    · exact (mul_nonpos_of_nonpos_of_nonneg hs X0).trans zg
    · push Not at hs
      refine (mul_le_mul_of_nonneg_left total' hs.le).trans ?_
      nlinarith [mul_nonneg zg (sq_nonneg y)]
  calc _ = t G p e.1 * t G p e.2 * ((1 / 3 - y / 9) * X) := by ring
    _ ≤ t G p e.1 * t G p e.2 * (Z * g) := mul_le_mul_of_nonneg_left main (by positivity)
    _ = _ := by rw [hg]; ring

lemma sum_near (v : V) : ∑ r, near G p r v ≤ 1 := by
  have : ∑ r, near G p r v = G.degree v * t G p v := by
    simp only [near]
    rw [← sum_filter, sum_const, nsmul_eq_mul, ← card_neighborFinset_eq_degree]
    congr 3
    ext; simp
  rw [this]
  exact degree_t G h0 h1 hd v

/-- The finer costs, added up over all roots. -/
lemma sum_fine :
    (∑ v, load G p v) * ((Fintype.card V - 3) / 3 - 2 * (1 - p) ^ 2 / (9 * p)) ≤
      ∑ r, 2 * ∑ e ∈ oneWay G r, fine G p r e := by
  have tp := t_pos G h0 h1 hd
  have hq : 0 < 1 - p := by linarith
  set κ := (1 - p) ^ 2 / (9 * p) with hκ
  have κ0 : 0 ≤ κ := by positivity
  let τ : V × V → ℝ := fun e => t G p e.1 * t G p e.2
  have τ0 : ∀ e, 0 ≤ τ e := fun e => (mul_pos (tp _) (tp _)).le
  have nn : ∀ r v, 0 ≤ near G p r v := fun r v => by
    unfold near; split
    · exact (tp v).le
    · exact le_rfl
  set Λ := ∑ v, load G p v with hΛ
  have each : ∀ r, (Λ - 3 * load G p r) / 3 -
      κ * ∑ e ∈ arcs G, τ e * (near G p r e.1 + near G p r e.2) ≤
      2 * ∑ e ∈ oneWay G r, fine G p r e := by
    intro r
    rw [← sum_oneWay G r (fine G p r) (fun i j => by unfold fine; ring)]
    have low := usable_low G h0 h1 hd r
    have sub : usable G r ⊆ arcs G := fun e he =>
      mem_filter.mpr ⟨mem_univ _, (mem_filter.mp he).2.1⟩
    have m := sum_le_sum_of_subset_of_nonneg (f := fun e =>
      τ e * (near G p r e.1 + near G p r e.2)) sub
      fun e _ _ => mul_nonneg (τ0 e) (add_nonneg (nn _ _) (nn _ _))
    have eq : ∑ e ∈ usable G r, fine G p r e = (∑ e ∈ usable G r, τ e) / 3 -
        κ * ∑ e ∈ usable G r, τ e * (near G p r e.1 + near G p r e.2) := by
      rw [sum_div, mul_sum, ← sum_sub_distrib]
      exact sum_congr rfl fun e _ => by simp only [fine, τ]; ring
    rw [eq]
    have := mul_le_mul_of_nonneg_left m κ0
    change Λ - _ ≤ ∑ e ∈ usable G r, τ e at low
    linarith
  refine le_trans ?_ (sum_le_sum fun r _ => each r)
  rw [sum_sub_distrib, ← mul_sum, sum_comm]
  have A : ∑ r, (Λ - 3 * load G p r) / 3 = Λ * ((Fintype.card V - 3) / 3) := by
    rw [← sum_div, sum_sub_distrib, ← mul_sum, sum_const, nsmul_eq_mul, card_univ, ← hΛ]
    ring
  have B : ∑ e ∈ arcs G, ∑ r, τ e * (near G p r e.1 + near G p r e.2) ≤ Λ * 2 := by
    rw [hΛ, ← sum_load, sum_mul]
    refine sum_le_sum fun e _ => ?_
    rw [← mul_sum, sum_add_distrib]
    exact mul_le_mul_of_nonneg_left
      (by linarith [sum_near G h0 h1 hd e.1, sum_near G h0 h1 hd e.2]) (τ0 e)
  rw [A]
  have := mul_le_mul_of_nonneg_left B κ0
  have e : 2 * (1 - p) ^ 2 / (9 * p) = 2 * κ := by rw [hκ]; ring
  rw [e]
  linarith

end Fine

/-- **Product bound, linear range.** Let every vertex of `G` have at least two neighbours and
keep each edge independently with probability `0 < p < 1`. If the number `n` of vertices
satisfies `n ≥ 7/p - 4`, then the chance that the kept edges connect all vertices is strictly
below the product, over the vertices, of the chance that the vertex keeps an edge. -/
theorem reliability_lt_prod_linear (G : SimpleGraph V) (h0 : 0 < p) (h1 : p < 1)
    (hd : ∀ v, 2 ≤ G.degree v) (hn : 7 / p - 4 ≤ Fintype.card V) :
    reliability G p < ∏ v, (1 - (1 - p) ^ G.degree v) := by
  have hq : 0 < 1 - p := by linarith
  have hn' : 7 * ((1 - p) / p) ≤ Fintype.card V - 3 := by
    have : 7 * ((1 - p) / p) = 7 / p - 7 := by field_simp
    linarith
  have hn3 : (3 : ℝ) ≤ Fintype.card V := by
    have : 0 < (1 - p) / p := by positivity
    linarith
  have hn3' : 3 ≤ Fintype.card V := by exact_mod_cast hn3
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have tp := t_pos G h0 h1 hd
  have l0 : ∀ v, 0 ≤ load G p v := fun v =>
    mul_nonneg (tp v).le (sum_nonneg fun i _ => (tp i).le)
  have ex : ∃ r, (1 - p) / p * load G p r ≤ ∑ e ∈ oneWay G r, fine G p r e := by
    by_contra! h
    have s := sum_lt_sum_of_nonempty (univ_nonempty (α := V)) fun r _ =>
      mul_lt_mul_of_pos_left (h r) (two_pos (α := ℝ))
    have a := sum_fine G h0 h1 hd
    have b : ∑ r, 2 * ((1 - p) / p * load G p r) =
        (∑ v, load G p v) * (2 * ((1 - p) / p)) := by
      rw [sum_mul]; exact sum_congr rfl fun r _ => by ring
    rw [b] at s
    have c : 2 * ((1 - p) / p) ≤ (Fintype.card V - 3) / 3 - 2 * (1 - p) ^ 2 / (9 * p) := by
      have d : 2 * (1 - p) ^ 2 / (9 * p) ≤ 2 / 9 * ((1 - p) / p) := by
        have : 2 * (1 - p) ^ 2 / (9 * p) = 2 / 9 * ((1 - p) / p) * (1 - p) := by
          field_simp
        rw [this]
        exact mul_le_of_le_one_right (by positivity) (by linarith)
      have : 0 < (1 - p) / p := by positivity
      linarith
    have e := mul_le_mul_of_nonneg_left c (sum_nonneg fun v (_ : v ∈ univ) => l0 v)
    linarith
  obtain ⟨r, hr⟩ := ex
  exact criterion G h0 h1 hd (by omega) r (oneWay G r) (good_oneWay G r) (fine G p r)
    (fun S e a b => step_fine G h0 h1 hd a b) hr

end Proof

/-! ### The hypotheses cannot be dropped -/

section Examples

lemma degree_left (A : Type) [Fintype A] (m : ℕ) (a : A) :
    (completeBipartiteGraph A (Fin m)).degree (Sum.inl a) = m := by
  rw [← card_neighborFinset_eq_degree, show (completeBipartiteGraph A (Fin m)).neighborFinset
    (Sum.inl a) = univ.map Function.Embedding.inr from by
      ext x; rw [mem_neighborFinset]; cases x <;> simp [completeBipartiteGraph]]
  simp

lemma degree_right (A : Type) [Fintype A] (m : ℕ) (i : Fin m) :
    (completeBipartiteGraph A (Fin m)).degree (Sum.inr i) = Fintype.card A := by
  rw [← card_neighborFinset_eq_degree, show (completeBipartiteGraph A (Fin m)).neighborFinset
    (Sum.inr i) = univ.map Function.Embedding.inl from by
      ext x; rw [mem_neighborFinset]; cases x <;> simp [completeBipartiteGraph]]
  simp

variable {p : ℝ}

/-- The edge bit joining side vertex `b` to middle vertex `i`. -/
def link (m : ℕ) (b : Bool) (i : Fin m) : Bits (Bool ⊕ Fin m) :=
  Sum.inr s(Sum.inl b, Sum.inr i)

lemma link_inj {m : ℕ} {b c : Bool} {i j : Fin m} (h : link m b i = link m c j) :
    b = c ∧ i = j := by
  have := Sum.inr.inj h
  rw [Sym2.eq_iff] at this
  rcases this with ⟨a, b⟩ | ⟨a, b⟩
  · exact ⟨Sum.inl.inj a, Sum.inr.inj b⟩
  · cases a

/-- Each middle vertex is attached, and one of them is attached to both sides. -/
lemma theta_rooted {m : ℕ} (w : World (Bits (Bool ⊕ Fin m)))
    (h : ∀ i, w (link m false i) = true ∨ w (link m true i) = true)
    (h' : ∃ i, w (link m false i) = true ∧ w (link m true i) = true) :
    Rooted (Sum.inl false) (mixed (completeBipartiteGraph Bool (Fin m)) ∅ w) := by
  intro X hX hr
  by_contra hn
  push Not at hn
  have up : ∀ b i, w (link m b i) = true → Sum.inl b ∈ X → Sum.inr i ∈ X := by
    intro b i hw hb
    by_contra hx
    exact hn _ hb _ hx ⟨by simp [completeBipartiteGraph], by simpa [link] using hw⟩
  have down : ∀ b i, w (link m b i) = true → Sum.inr i ∈ X → Sum.inl b ∈ X := by
    intro b i hw hb
    by_contra hx
    refine hn _ hb _ hx ⟨by simp [completeBipartiteGraph], ?_⟩
    simpa [link, Sym2.eq_swap] using hw
  have notrue : Sum.inl true ∉ X := by
    intro ht
    obtain ⟨i, a, b⟩ := h'
    exact hr (down false i a (up true i b ht))
  obtain ⟨x, hx⟩ := hX
  rcases x with b | i
  · cases b
    · exact hr hx
    · exact notrue hx
  · rcases h i with a | a
    · exact hr (down _ _ a hx)
    · exact notrue (down _ _ a hx)

lemma theta_low (h0 : 0 < p) (h1 : p < 1) (m : ℕ) :
    (1 - (1 - p) ^ 2) ^ m - (2 * p * (1 - p)) ^ m ≤
      reliability (completeBipartiteGraph Bool (Fin m)) p := by
  rw [reliability_eq_rooted _ (Sum.inl false), ← separate_arcs]
  let bits : Fin m → Finset (Bits (Bool ⊕ Fin m)) := fun i => {link m false i, link m true i}
  let E : Fin m → World (Bits (Bool ⊕ Fin m)) → Prop := fun i w =>
    w (link m false i) = true ∨ w (link m true i) = true
  let F : Fin m → World (Bits (Bool ⊕ Fin m)) → Prop := fun i w =>
    w (link m false i) = true ∧ w (link m true i) = true
  have uE : ∀ i, Uses (bits i) (E i) := fun i w v h => by
    simp only [E]; rw [h _ (by simp [bits]), h (link m true i) (by simp [bits])]
  have uF : ∀ i, Uses (bits i) (F i) := fun i w v h => by
    simp only [F]; rw [h _ (by simp [bits]), h (link m true i) (by simp [bits])]
  have dis : ∀ i ∈ (univ : Finset (Fin m)), ∀ j ∈ (univ : Finset (Fin m)), i ≠ j →
      Disjoint (bits i) (bits j) := by
    intro i _ j _ hij
    refine Finset.disjoint_left.mpr fun x hx hy => hij ?_
    simp only [bits, mem_insert, mem_singleton] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with h | h <;> exact (link_inj h).2
  have pat : ∀ (i : Fin m) (c : Bool), prob p (fun w : World (Bits (Bool ⊕ Fin m)) =>
      w (link m false i) = c ∧ w (link m true i) = c) = u p c ^ 2 := by
    intro i c
    have h := pattern (p := p) (bits i) fun _ => c
    have ne : link m false i ≠ link m true i := fun h => by simpa using (link_inj h).1
    rw [prod_const, card_pair ne] at h
    rw [← h]
    exact congr fun w => by simp [bits]
  have pF : ∀ i, prob p (F i) = p ^ 2 := fun i => by simpa [u] using pat i true
  have pE : ∀ i, prob p (E i) = 1 - (1 - p) ^ 2 := fun i => by
    have h := compl_prob (p := p) (E i)
    have h' : prob p (fun w => ¬ E i w) = (1 - p) ^ 2 := by
      rw [show (1 - p) ^ 2 = u p false ^ 2 from by simp [u], ← pat i false]
      exact congr fun w => by simp [E]
    linarith
  have pX : ∀ i, prob p (fun w => E i w ∧ ¬ F i w) = 2 * p * (1 - p) := fun i => by
    have h := split_prob (p := p) (E i) (F i)
    have h' : prob p (fun w => E i w ∧ F i w) = p ^ 2 := by
      rw [← pF i]
      exact congr fun w => ⟨fun h => h.2, fun h => ⟨Or.inl h.1, h⟩⟩
    rw [h', pE] at h
    linarith
  have a := indep_all (p := p) univ bits E (fun i _ => uE i) dis
  have b := indep_all (p := p) univ bits (fun i w => E i w ∧ ¬ F i w)
    (fun i _ => (uE i).and' (uF i).not') dis
  simp only [pE, pX, prod_const, card_univ, Fintype.card_fin, mem_univ, forall_const] at a b
  have sp := split_prob (p := p) (fun w => ∀ i, E i w) (fun w => ∃ i, F i w)
  have e : prob p (fun w => (∀ i, E i w) ∧ ¬ ∃ i, F i w) = (2 * p * (1 - p)) ^ m := by
    rw [← b]
    exact congr fun w => by push Not; exact ⟨fun h i => ⟨h.1 i, h.2 i⟩,
      fun h => ⟨fun i => (h i).1, fun i => (h i).2⟩⟩
  rw [a, e] at sp
  have := mono (p := p) h0.le h1.le (P := fun w => (∀ i, E i w) ∧ ∃ i, F i w)
    fun w h => theta_rooted w h.1 h.2
  linarith

/-- **The linear range has the right order.** The complete bipartite graph with sides `2` and
`m` has `m + 2` vertices, and minimum degree two once `m ≥ 2`. As soon as `p * m ≤ 1/2`,
its reliability is at least the product, so the strict bound fails. -/
theorem product_fails (h0 : 0 < p) (h1 : p < 1) (m : ℕ) (hm : p * m ≤ 1 / 2) :
    ∏ v, (1 - (1 - p) ^ (completeBipartiteGraph Bool (Fin m)).degree v) ≤
      reliability (completeBipartiteGraph Bool (Fin m)) p := by
  refine le_trans (b := (1 - (1 - p) ^ 2) ^ m * (1 - (1 - p) ^ m) ^ 2) (le_of_eq ?_)
    (le_trans ?_ (theta_low h0 h1 m))
  · rw [Fintype.prod_sum_type]
    simp only [degree_left, degree_right, prod_const, card_univ, Fintype.card_bool,
      Fintype.card_fin]
    ring
  · have hq : 0 < 1 - p := by linarith
    set x := p * m with hx
    have x0 : 0 ≤ x := by positivity
    set Q := (1 - p) ^ m with hQ
    have Q0 : 0 < Q := by positivity
    have Q1 : Q * (1 + x) ≤ 1 := by
      have a := one_add_mul_le_pow (a := p) (by linarith) m
      have b : Q * (1 + p) ^ m ≤ 1 := by
        rw [hQ, ← mul_pow]; exact pow_le_one₀ (by nlinarith) (by nlinarith)
      have c : (1 : ℝ) + x ≤ (1 + p) ^ m := by rw [hx]; linarith
      exact (mul_le_mul_of_nonneg_left c Q0.le).trans b
    set R := (1 - p / 2) ^ m with hR
    have R1 : 1 - x / 2 ≤ R := by
      have a := one_add_mul_le_pow (a := -(p / 2)) (by linarith) m
      rw [hR, hx]
      calc _ = 1 + (m : ℝ) * -(p / 2) := by ring
        _ ≤ (1 + -(p / 2)) ^ m := a
        _ = _ := by ring
    -- the key scalar inequality `1 ≤ (2 - Q) R`
    have key : 1 ≤ (2 - Q) * R := by
      have a : 0 < 1 + x := by linarith
      have b : Q ≤ 1 / (1 + x) := by rw [le_div_iff₀ a]; exact Q1
      have c : 1 ≤ (2 - 1 / (1 + x)) * (1 - x / 2) := by
        have : (2 - 1 / (1 + x)) * (1 - x / 2) - 1 = x * (1 / 2 - x) / (1 + x) := by
          field_simp; ring
        have : 0 ≤ x * (1 / 2 - x) / (1 + x) :=
          div_nonneg (mul_nonneg x0 (by linarith)) a.le
        linarith
      have d : 0 ≤ 2 - 1 / (1 + x) := by
        have : 1 / (1 + x) ≤ 1 := by rw [div_le_one a]; linarith
        linarith
      calc (1 : ℝ) ≤ _ := c
        _ ≤ (2 - 1 / (1 + x)) * R := mul_le_mul_of_nonneg_left R1 d
        _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (le_trans (by linarith) R1)
    have e1 : (1 - (1 - p) ^ 2) ^ m = (2 * p) ^ m * R := by
      rw [hR, ← mul_pow]; ring
    have e2 : (2 * p * (1 - p)) ^ m = (2 * p) ^ m * Q := by rw [mul_pow]
    rw [e1, e2]
    have P0 : 0 < (2 * p) ^ m := by positivity
    have f : R * (1 - Q) ^ 2 ≤ R - Q := by nlinarith [mul_le_mul_of_nonneg_left key Q0.le]
    calc _ = (2 * p) ^ m * (R * (1 - Q) ^ 2) := by ring
      _ ≤ (2 * p) ^ m * (R - Q) := mul_le_mul_of_nonneg_left f P0.le
      _ = _ := by ring

/-- **The degree condition matters at every size and every `p`.** A star with `m` leaves
has reliability strictly above the product. -/
theorem star_fails (h0 : 0 < p) (h1 : p < 1) (m : ℕ) :
    ∏ v, (1 - (1 - p) ^ (completeBipartiteGraph Unit (Fin m)).degree v) <
      reliability (completeBipartiteGraph Unit (Fin m)) p := by
  have hq : 0 < 1 - p := by linarith
  have e : (completeBipartiteGraph Unit (Fin m)).edgeFinset.card = m := by
    have h := (completeBipartiteGraph Unit (Fin m)).sum_degrees_eq_twice_card_edges
    rw [Fintype.sum_sum_type] at h
    simp only [degree_left, degree_right, sum_const, card_univ, Fintype.card_fin,
      Fintype.card_unit, smul_eq_mul, one_mul, mul_one] at h
    omega
  have con : (completeBipartiteGraph Unit (Fin m)).Connected := by
    rw [connected_iff_rooted (completeBipartiteGraph Unit (Fin m)) (Sum.inl ())]
    intro X ⟨x, hx⟩ hr
    refine ⟨x, hx, Sum.inl (), hr, ?_⟩
    rcases x with a | i
    · exact (hr hx).elim
    · simp [completeBipartiteGraph]
  have low : p ^ m ≤ reliability (completeBipartiteGraph Unit (Fin m)) p := by
    unfold reliability
    refine le_trans (le_of_eq ?_) (single_le_sum
      (f := fun F : Finset (Sym2 (Unit ⊕ Fin m)) =>
        p ^ F.card * (1 - p) ^ ((completeBipartiteGraph Unit (Fin m)).edgeFinset.card - F.card))
      (fun F _ => by positivity) (mem_filter.mpr ⟨mem_powerset_self (completeBipartiteGraph Unit (Fin m)).edgeFinset, ?_⟩))
    · simp [e]
    · rw [coe_edgeFinset, fromEdgeSet_edgeSet]; exact con
  refine lt_of_lt_of_le ?_ low
  rw [Fintype.prod_sum_type]
  simp only [degree_left, degree_right, prod_const, card_univ, Fintype.card_unit,
    Fintype.card_fin, pow_one, sub_sub_cancel]
  have : 0 < (1 - p) ^ m := by positivity
  have : 0 < p ^ m := by positivity
  nlinarith

end Examples

/-! ### Summary -/

/-- **Main theorem.** The product bound `R_p(G) < ∏ (1 - (1-p)^deg v)` holds for every graph of
minimum degree at least two with at least `7/p - 4` vertices, and this size condition is best
possible up to a constant factor: whenever `p ≤ 1/4` there is a graph of minimum degree at
least two, with more than `1/(2p) + 1` vertices, for which the bound fails. -/
theorem product_bound_threshold (p : ℝ) (h0 : 0 < p) (h1 : p < 1) :
    (∀ (V : Type) [Fintype V] (G : SimpleGraph V), (∀ v, 2 ≤ G.degree v) →
      7 / p - 4 ≤ Fintype.card V →
      reliability G p < ∏ v, (1 - (1 - p) ^ G.degree v)) ∧
    (p ≤ 1 / 4 → ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V), (∀ v, 2 ≤ G.degree v) ∧
      1 / (2 * p) + 1 < Fintype.card V ∧
      ∏ v, (1 - (1 - p) ^ G.degree v) ≤ reliability G p) := by
  refine ⟨fun V _ G hd hn => reliability_lt_prod_linear G h0 h1 hd hn, fun hp => ?_⟩
  set x := 1 / (2 * p) with hx
  have x2 : 2 ≤ x := by rw [hx, le_div_iff₀ (by positivity)]; linarith
  have m2 : 2 ≤ ⌊x⌋₊ := Nat.le_floor (by exact_mod_cast x2)
  have up := Nat.lt_floor_add_one x
  have lo := Nat.floor_le (show 0 ≤ x by linarith)
  refine ⟨Bool ⊕ Fin ⌊x⌋₊, inferInstance, completeBipartiteGraph Bool (Fin ⌊x⌋₊), ?_, ?_,
    product_fails h0 h1 _ ?_⟩
  · rintro (b | i)
    · rw [degree_left]; exact m2
    · rw [degree_right]; simp
  · simp only [Fintype.card_sum, Fintype.card_bool, Fintype.card_fin]
    push_cast
    linarith
  · calc p * (⌊x⌋₊ : ℝ) ≤ p * x := mul_le_mul_of_nonneg_left lo h0.le
      _ = 1 / 2 := by rw [hx]; field_simp

/-! ### Checks on the definition, and a corollary -/

/-- The weights in `reliability` really form a probability distribution on edge sets. -/
theorem weights_sum_one {V : Type} [Fintype V] (G : SimpleGraph V) (p : ℝ) :
    ∑ F ∈ G.edgeFinset.powerset, p ^ F.card * (1 - p) ^ (G.edgeFinset.card - F.card) = 1 := by
  rw [sum_pow_mul_eq_add_pow]; simp

/-- At `p = 1/2`, reliability is the proportion of edge sets that connect all vertices. This is
the quantity in MathOverflow 516850. -/
theorem reliability_half {V : Type} [Fintype V] (G : SimpleGraph V) :
    reliability G (1 / 2) = ((G.edgeFinset.powerset.filter fun F : Finset (Sym2 V) =>
      (SimpleGraph.fromEdgeSet (F : Set (Sym2 V))).Connected).card : ℝ) /
        2 ^ G.edgeFinset.card := by
  have key : ∀ F ∈ G.edgeFinset.powerset.filter (fun F : Finset (Sym2 V) =>
      (SimpleGraph.fromEdgeSet (F : Set (Sym2 V))).Connected),
      (1 / 2 : ℝ) ^ F.card * (1 - 1 / 2) ^ (G.edgeFinset.card - F.card) =
        (2 ^ G.edgeFinset.card)⁻¹ := by
    intro F hF
    have h := card_le_card (mem_powerset.mp (mem_filter.mp hF).1)
    rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, ← pow_add, Nat.add_sub_cancel' h]
    simp
  unfold reliability
  rw [sum_congr rfl key, sum_const, nsmul_eq_mul, ← div_eq_mul_inv]

/-- In the linear range the reliability is below `exp (-μ)`, where `μ` is the expected number of
isolated vertices. -/
theorem reliability_lt_exp {V : Type} [Fintype V] {p : ℝ} (G : SimpleGraph V) (h0 : 0 < p)
    (h1 : p < 1) (hd : ∀ v, 2 ≤ G.degree v) (hn : 7 / p - 4 ≤ Fintype.card V) :
    reliability G p < Real.exp (-∑ v, (1 - p) ^ G.degree v) := by
  refine (reliability_lt_prod_linear G h0 h1 hd hn).trans_le ?_
  rw [← sum_neg_distrib, Real.exp_sum]
  have low : ∀ v ∈ (univ : Finset V), 0 ≤ 1 - (1 - p) ^ G.degree v := fun v _ => by
    have := z_lt G h0 h1 hd v
    unfold z at this
    linarith
  have up : ∀ v ∈ (univ : Finset V),
      1 - (1 - p) ^ G.degree v ≤ Real.exp (-(1 - p) ^ G.degree v) := fun v _ => by
    have := Real.add_one_le_exp (-(1 - p) ^ G.degree v)
    linarith
  exact prod_le_prod₀ low up

end PmM4

#print axioms PmM4.reliability_eq_rooted
#print axioms PmM4.reliability_lt_prod
#print axioms PmM4.reliability_lt_prod_linear
#print axioms PmM4.product_fails
#print axioms PmM4.star_fails
#print axioms PmM4.product_bound_threshold
#print axioms PmM4.weights_sum_one
#print axioms PmM4.reliability_half
#print axioms PmM4.reliability_lt_exp
