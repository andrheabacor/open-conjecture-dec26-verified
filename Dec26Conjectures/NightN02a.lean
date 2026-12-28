import Mathlib.Combinatorics.SimpleGraph.Hamiltonian
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Basic.Real.Basic
import Mathlib.Data.ENat.Lattice
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.IntervalCases
import Mathlib.Data.Nat.Log
import Mathlib.Data.Fin.Tuple.Sort

/-!
# Oriented diameter of Hamiltonian graphs with large minimum degree

Source: conjecture at the end of Section 6 of arXiv 2612.40225.
"For every simple Hamiltonian graph `G` of order `n` and minimum degree `δ`,
the oriented diameter is at most `⌊3 n / (δ + 1)⌋`."
The statement is recorded below as `HamiltonianConjecture`. **It is not proved here in full.**

What is proved.

* `conjecture_of_large_minDegree`: the conjecture whenever `(δ + 1)² ≥ 20 n (⌊log₂ n⌋ + 1)`.
* `conjecture_of_dense`: the conjecture whenever `δ + 1 ≥ ε n` and `n ≥ 1600 / ε⁴`.
* `conjecture_of_dirac`: the conjecture whenever `δ ≥ n / 2` and `n ≥ 54`.
* `orientedDiameter_le_five`, `orientedDiameter_le_four`, `conjecture_of_dirac_band`: bounds in the
  range `δ ≥ n / 2`, the first and third of them for every `n ≥ 3`. None of the results in this range
  needs a Hamilton cycle as a hypothesis.
* `orientedDiameter_le_three_mul_sub_one` and `max_orientedDiameter_eq`: the sharper bound `3 k - 1`
  and a matching family of Hamiltonian graphs.
* `bridgeless_of_large_minDegree`: the same bound for every connected bridgeless graph, with no
  Hamilton cycle, whenever `(δ + 1)² ≥ 100 n (⌊log₂ n⌋ + 1)`.

Method. Direct the Hamilton cycle cyclically and every other edge by a fair coin. If some directed
distance is too long, then every third vertex of a shortest path gives a tuple of vertices with
pairwise directed distance at least three. Counting common neighbours shows that a fixed tuple has
this property with probability at most `(3/4) ^ E`, where `E` is large when `δ` is large, and a
union bound over all tuples finishes the proof. "Probability" is a finite count of coin vectors.
-/

namespace NightN02a
open Finset
open scoped Classical

section Coins
variable {X : Type*} [Fintype X]

/-- The proportion of coin vectors `X → Bool` that satisfy `A`. -/
noncomputable def prob (A : (X → Bool) → Prop) : ℝ :=
  ((univ.filter A).card : ℝ) / (Fintype.card (X → Bool) : ℝ)

lemma prob_eq (A : (X → Bool) → Prop) [DecidablePred A] :
    prob A = ((univ.filter A).card : ℝ) / (Fintype.card (X → Bool) : ℝ) := by
  unfold prob; congr!

/-- The event `A` depends only on the coins in `T`. -/
def DepOn (T : Set X) (A : (X → Bool) → Prop) : Prop :=
  ∀ a b : X → Bool, (∀ x ∈ T, a x = b x) → (A a → A b)

lemma card_pos' : (0 : ℝ) < (Fintype.card (X → Bool) : ℝ) := by
  exact_mod_cast Fintype.card_pos

lemma prob_nonneg (A : (X → Bool) → Prop) : 0 ≤ prob A := by
  unfold prob; positivity

lemma prob_mono {A B : (X → Bool) → Prop} (h : ∀ a, A a → B a) : prob A ≤ prob B := by
  unfold prob
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  exact_mod_cast card_le_card (fun a ha => by
    rw [mem_filter] at ha ⊢; exact ⟨ha.1, h a ha.2⟩)

lemma prob_or_le (A B : (X → Bool) → Prop) : prob (fun a => A a ∨ B a) ≤ prob A + prob B := by
  rw [prob_eq (fun a => A a ∨ B a), prob_eq A, prob_eq B, ← add_div, filter_or]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  exact_mod_cast card_union_le _ _

lemma prob_true : prob (fun _ : X → Bool => True) = 1 := by
  rw [prob_eq, filter_true_of_mem (by simp), card_univ]
  exact div_self (ne_of_gt card_pos')

lemma prob_and {T : Set X} {A B : (X → Bool) → Prop} (hA : DepOn T A) (hB : DepOn Tᶜ B) :
    prob (fun a => A a ∧ B a) = prob A * prob B := by
  have key : (univ.filter (fun a => A a ∧ B a)).card * (univ : Finset (X → Bool)).card
      = (univ.filter A).card * (univ.filter B).card := by
    rw [← card_product, ← card_product]
    let φ : (X → Bool) × (X → Bool) → (X → Bool) × (X → Bool) := fun p =>
      (fun x => if x ∈ T then p.1 x else p.2 x, fun x => if x ∈ T then p.2 x else p.1 x)
    have hφ : ∀ p, φ (φ p) = p := by
      intro p
      apply Prod.ext <;> funext x <;> by_cases hx : x ∈ T <;> simp [φ, hx]
    refine card_nbij' φ φ ?_ ?_ (fun p _ => hφ p) (fun p _ => hφ p)
    · intro p hp
      simp only [coe_product, coe_filter, mem_univ, true_and, coe_univ, Set.mem_prod,
        Set.mem_ofPred_eq, Set.mem_univ, and_true] at hp ⊢
      refine ⟨hA _ _ (fun x hx => ?_) hp.1, hB _ _ (fun x hx => ?_) hp.2⟩
      · simp [φ, hx]
      · simp [φ, show x ∉ T from hx]
    · intro p hp
      simp only [coe_product, coe_filter, mem_univ, true_and, coe_univ, Set.mem_prod,
        Set.mem_ofPred_eq, Set.mem_univ, and_true] at hp ⊢
      refine ⟨hA _ _ (fun x hx => ?_) hp.1, hB _ _ (fun x hx => ?_) hp.2⟩
      · simp [φ, hx]
      · simp [φ, show x ∉ T from hx]
  have h2 : ((univ.filter (fun a => A a ∧ B a)).card : ℝ) * (Fintype.card (X → Bool) : ℝ)
      = (univ.filter A).card * (univ.filter B).card := by
    rw [← card_univ]; exact_mod_cast key
  have h0 := ne_of_gt (card_pos' (X := X))
  rw [prob_eq (fun a => A a ∧ B a), prob_eq A, prob_eq B, div_mul_div_comm,
    div_eq_div_iff h0 (mul_ne_zero h0 h0), ← h2]
  ring

lemma prob_forall_le {κ : Type*} (K : Finset κ) (T : κ → Set X) (A : κ → (X → Bool) → Prop)
    (q : κ → ℝ) (hA : ∀ k ∈ K, DepOn (T k) (A k))
    (hT : ∀ k ∈ K, ∀ l ∈ K, k ≠ l → Disjoint (T k) (T l))
    (hq : ∀ k ∈ K, prob (A k) ≤ q k) :
    prob (fun a => ∀ k ∈ K, A k a) ≤ ∏ k ∈ K, q k := by
  induction K using Finset.induction_on with
  | empty => simp [prob_true]
  | insert k K hk ih =>
    rw [prod_insert hk]
    have h1 : prob (fun a => ∀ l ∈ insert k K, A l a)
        = prob (A k) * prob (fun a => ∀ l ∈ K, A l a) := by
      rw [← prob_and (hA k (mem_insert_self _ _))]
      · congr 1; funext a; simp
      · intro a b hab h l hl
        refine hA l (mem_insert_of_mem hl) a b (fun x hx => hab x ?_) (h l hl)
        have := hT k (mem_insert_self _ _) l (mem_insert_of_mem hl) (by rintro rfl; exact hk hl)
        exact fun hx' => Set.disjoint_left.1 this hx' hx
    rw [h1]
    exact mul_le_mul (hq k (mem_insert_self _ _))
      (ih (fun l hl => hA l (mem_insert_of_mem hl))
        (fun l hl m hm => hT l (mem_insert_of_mem hl) m (mem_insert_of_mem hm))
        (fun l hl => hq l (mem_insert_of_mem hl)))
      (prob_nonneg _) ((prob_nonneg _).trans (hq k (mem_insert_self _ _)))

lemma prob_single (x : X) (b : Bool) : prob (fun a => a x = b) = 1 / 2 := by
  have h1 : (univ.filter (fun a : X → Bool => a x = b)).card
      = (univ.filter (fun a : X → Bool => ¬ a x = b)).card := by
    refine card_nbij' (fun a => Function.update a x (!a x)) (fun a => Function.update a x (!a x))
      ?_ ?_ ?_ ?_
    · intro a ha; simp at ha ⊢; simp [ha]
    · intro a ha; simp at ha ⊢; cases b <;> simp_all
    · intro a _; simp
    · intro a _; simp
  have h2 := card_filter_add_card_filter_not (s := (univ : Finset (X → Bool))) (fun a => a x = b)
  have h0 := card_pos' (X := X)
  rw [prob_eq (fun a : X → Bool => a x = b), div_eq_div_iff h0.ne' two_ne_zero]
  rw [card_univ] at h2
  have : ((univ.filter (fun a : X → Bool => a x = b)).card : ℝ) * 2
      = (Fintype.card (X → Bool) : ℝ) := by
    rw [← h2]; push_cast; rw [← h1]; ring
  linarith

/-- Monotone patterns on `S` have probability at most `(|S|+1)/2^|S|`. -/
lemma prob_monotone_le {ι : Type*} [LinearOrder ι] (S : Finset ι) (e : ι → X) (c : ι → Bool)
    (he : Set.InjOn e S) :
    prob (fun a => ∀ i ∈ S, ∀ j ∈ S, i < j → a (e i) = c i → a (e j) = c j)
      ≤ ((S.card : ℝ) + 1) / 2 ^ S.card := by
  induction S using Finset.induction_on_min with
  | empty => simp [prob_true]
  | insert i0 S hmin ih =>
    have hi0 : i0 ∉ S := fun h => lt_irrefl _ (hmin i0 h)
    have h1 : prob (fun a => ∀ i ∈ insert i0 S, ∀ j ∈ insert i0 S, i < j →
        a (e i) = c i → a (e j) = c j)
        ≤ prob (fun a => a (e i0) = (!c i0) ∧
            ∀ i ∈ S, ∀ j ∈ S, i < j → a (e i) = c i → a (e j) = c j)
          + prob (fun a => ∀ i ∈ insert i0 S, a (e i) = c i) := by
      refine (prob_mono ?_).trans (prob_or_le _ _)
      intro a ha
      by_cases h : a (e i0) = c i0
      · right
        intro i hi
        rcases mem_insert.1 hi with rfl | hi
        · exact h
        · exact ha i0 (mem_insert_self _ _) i (mem_insert_of_mem hi) (hmin i hi) h
      · left
        refine ⟨by revert h; cases a (e i0) <;> cases c i0 <;> simp, fun i hi j hj => ?_⟩
        exact ha i (mem_insert_of_mem hi) j (mem_insert_of_mem hj)
    have h2 : prob (fun a => a (e i0) = (!c i0) ∧
            ∀ i ∈ S, ∀ j ∈ S, i < j → a (e i) = c i → a (e j) = c j)
        ≤ 1 / 2 * (((S.card : ℝ) + 1) / 2 ^ S.card) := by
      rw [prob_and (T := {e i0}), prob_single]
      · have := ih (he.mono (by simp))
        linarith
      · intro a b hab h; rw [← hab _ rfl]; exact h
      · intro a b hab h i hi j hj hij
        have hne : ∀ k ∈ S, e k ∈ ({e i0} : Set X)ᶜ := by
          intro k hk hk'
          have := he (by simp [hk]) (by simp) (Set.mem_singleton_iff.1 hk')
          exact hi0 (this ▸ hk)
        rw [← hab _ (hne i hi), ← hab _ (hne j hj)]
        exact h i hi j hj hij
    have h3 : prob (fun a => ∀ i ∈ insert i0 S, a (e i) = c i) ≤ (1 / 2) ^ (S.card + 1) := by
      refine (prob_forall_le (insert i0 S) (fun i => {e i}) (fun i a => a (e i) = c i)
        (fun _ => 1 / 2) ?_ ?_ ?_).trans ?_
      · intro i _ a b hab h; rw [← hab _ rfl]; exact h
      · intro i hi j hj hij
        rw [Set.disjoint_singleton]
        exact fun h => hij (he hi hj h)
      · intro i _; exact (prob_single _ _).le
      · rw [prod_const, card_insert_of_notMem hi0]
    rw [card_insert_of_notMem hi0]
    refine h1.trans ((add_le_add h2 h3).trans (le_of_eq ?_))
    push_cast
    rw [one_div, inv_pow, pow_succ]
    field_simp

lemma add_one_div_two_pow_le (r : ℕ) : ((r : ℝ) + 1) / 2 ^ r ≤ (3 / 4) ^ (r - 1) := by
  rcases r with _ | r
  · norm_num
  · rw [Nat.add_sub_cancel]
    induction r with
    | zero => norm_num
    | succ r ih =>
      calc ((r + 1 + 1 : ℕ) + 1 : ℝ) / 2 ^ (r + 1 + 1)
          ≤ 3 / 4 * (((r + 1 : ℕ) + 1 : ℝ) / 2 ^ (r + 1)) := by
            rw [pow_succ, ← sub_nonneg]
            have : (3 / 4 * (((r + 1 : ℕ) + 1 : ℝ) / 2 ^ (r + 1))
              - ((r + 1 + 1 : ℕ) + 1 : ℝ) / (2 ^ (r + 1) * 2)) = (r / 4) / 2 ^ (r + 1) := by
              push_cast; field_simp; ring
            rw [this]; positivity
        _ ≤ 3 / 4 * (3 / 4) ^ r := by gcongr
        _ = _ := by rw [pow_succ]; ring

lemma prob_exists_le {κ : Type*} (K : Finset κ) (A : κ → (X → Bool) → Prop) :
    prob (fun a => ∃ k ∈ K, A k a) ≤ ∑ k ∈ K, prob (A k) := by
  induction K using Finset.induction_on with
  | empty =>
    rw [prob_eq]; simp
  | insert k K hk ih =>
    rw [sum_insert hk]
    refine (prob_mono ?_).trans ((prob_or_le (A k) (fun a => ∃ l ∈ K, A l a)).trans ?_)
    · rintro a ⟨l, hl, h⟩
      rcases mem_insert.1 hl with rfl | hl
      · exact Or.inl h
      · exact Or.inr ⟨l, hl, h⟩
    · linarith

lemma exists_of_prob_lt_one {A : (X → Bool) → Prop} (h : prob A < 1) : ∃ a, ¬ A a := by
  by_contra hc
  push Not at hc
  have : prob A = 1 := by
    rw [← prob_true (X := X)]
    exact le_antisymm (prob_mono (fun _ _ => trivial)) (prob_mono (fun a _ => hc a))
  linarith

end Coins

section Graph
variable {V : Type*}

/-- `D` is an orientation of `G`: every edge gets exactly one direction. -/
def IsOrientation (G : SimpleGraph V) (D : V → V → Prop) : Prop :=
  (∀ u v, G.Adj u v ↔ (D u v ∨ D v u)) ∧ ∀ u v, D u v → ¬ D v u

/-- There is a directed walk of length exactly `k` from `u` to `v`. -/
def DiWalk (D : V → V → Prop) : ℕ → V → V → Prop
  | 0, u, v => u = v
  | k + 1, u, v => ∃ w, D u w ∧ DiWalk D k w v

/-- Directed distance, `⊤` if there is no directed walk. -/
noncomputable def diDist (D : V → V → Prop) (u v : V) : ℕ∞ :=
  ⨅ (k : ℕ) (_ : DiWalk D k u v), (k : ℕ∞)

/-- The oriented diameter: the least diameter of an orientation of `G`
(`⊤` if no orientation is strongly connected). -/
noncomputable def orientedDiameter (G : SimpleGraph V) : ℕ∞ :=
  ⨅ (D : V → V → Prop) (_ : IsOrientation G D), ⨆ (u : V) (v : V), diDist D u v

/-- The full conjecture of arXiv 2612.40225, Section 6 (stated only, not proved here). -/
def HamiltonianConjecture : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    G.IsHamiltonian → orientedDiameter G ≤ (3 * Fintype.card V / (G.minDegree + 1) : ℕ)

lemma orientedDiameter_le {G : SimpleGraph V} {D : V → V → Prop} (hD : IsOrientation G D) {k : ℕ}
    (h : ∀ u v, ∃ m ≤ k, DiWalk D m u v) : orientedDiameter G ≤ k := by
  refine (iInf₂_le D hD).trans (iSup₂_le fun u v => ?_)
  obtain ⟨m, hm, hw⟩ := h u v
  exact (iInf₂_le m hw).trans (by exact_mod_cast hm)

lemma DiWalk.append {D : V → V → Prop} : ∀ {a b : ℕ} {u v w : V},
    DiWalk D a u v → DiWalk D b v w → DiWalk D (a + b) u w
  | 0, b, u, v, w, h1, h2 => by
      have : u = v := h1
      subst this; simpa using h2
  | a + 1, b, u, v, w, ⟨x, hx, h1⟩, h2 => by
      rw [Nat.add_right_comm]
      exact ⟨x, hx, h1.append h2⟩

lemma DiWalk.seq {D : V → V → Prop} : ∀ {m : ℕ} {x y : V}, DiWalk D m x y →
    ∃ p : ℕ → V, p 0 = x ∧ p m = y ∧ ∀ i < m, D (p i) (p (i + 1))
  | 0, x, y, h => ⟨fun _ => x, rfl, h, fun i hi => absurd hi (Nat.not_lt_zero i)⟩
  | m + 1, x, y, ⟨w, hw, h⟩ => by
      obtain ⟨p, h0, h1, h2⟩ := h.seq
      refine ⟨fun i => Nat.casesOn i x p, rfl, h1, fun i hi => ?_⟩
      cases i with
      | zero => simpa [h0] using hw
      | succ i => exact h2 i (by omega)

lemma diWalk_of_seq {D : V → V → Prop} {p : ℕ → V} {m : ℕ} (h : ∀ i < m, D (p i) (p (i + 1))) :
    ∀ d i, i + d ≤ m → DiWalk D d (p i) (p (i + d))
  | 0, i, _ => rfl
  | d + 1, i, hi => ⟨p (i + 1), h i (by omega), by
      have := diWalk_of_seq h d (i + 1) (by omega)
      rwa [show i + 1 + d = i + (d + 1) by omega] at this⟩

/-- Along a shortest directed path of length more than `k`, every third vertex. -/
lemma exists_far_tuple {D : V → V → Prop} {x y : V} (hr : ∃ m, DiWalk D m x y) {k R : ℕ}
    (hk : ∀ m ≤ k, ¬ DiWalk D m x y) (hR : 3 * R ≤ k + 4) :
    ∃ u : Fin R → V, Function.Injective u ∧ ∀ i j, i < j →
      ∀ t < 3, ¬ DiWalk D t (u i) (u j) := by
  have hm := Nat.find_spec hr
  have hmin : ∀ t < Nat.find hr, ¬ DiWalk D t x y := fun t ht => Nat.find_min hr ht
  set m := Nat.find hr
  have hkm : k < m := by
    by_contra h
    exact hk m (by omega) hm
  obtain ⟨p, h0, h1, h2⟩ := hm.seq
  have far : ∀ i j : Fin R, i < j → ∀ t < 3, ¬ DiWalk D t (p (3 * i)) (p (3 * j)) := by
    intro i j hij t ht hw
    have hij' : (i : ℕ) < j := hij
    have hj := j.2
    have w1 := diWalk_of_seq h2 (3 * i) 0 (by omega)
    have w3 := diWalk_of_seq h2 (m - 3 * j) (3 * j) (by omega)
    rw [show 0 + 3 * (i : ℕ) = 3 * i by omega, h0] at w1
    rw [show 3 * (j : ℕ) + (m - 3 * j) = m by omega, h1] at w3
    exact hmin _ (by omega) ((w1.append hw).append w3)
  refine ⟨fun i => p (3 * i), ?_, far⟩
  intro i j hij
  rcases lt_trichotomy i j with h | h | h
  · exact absurd hij (far i j h 0 (by omega))
  · exact h
  · exact absurd hij.symm (far j i h 0 (by omega))

/-- A Hamiltonian cycle as a cyclic successor function. -/
lemma exists_succ [Fintype V] [DecidableEq V] {G : SimpleGraph V} (hG : G.IsHamiltonian)
    (h3 : 3 ≤ Fintype.card V) :
    ∃ σ : Equiv.Perm V, (∀ v, G.Adj v (σ v)) ∧ (∀ v, σ (σ v) ≠ v) ∧
      ∀ u v, ∃ k : ℕ, (σ ^ k) u = v := by
  obtain ⟨f⟩ := (SimpleGraph.isHamiltonian_iff_cycleGraph_isContained h3).1 hG
  obtain ⟨m, hm⟩ : ∃ m, Fintype.card V = m + 3 := ⟨Fintype.card V - 3, by omega⟩
  rw [hm] at f
  have hbij : Function.Bijective f :=
    (Fintype.bijective_iff_injective_and_card f).2 ⟨f.injective, by simp [hm]⟩
  let e : Fin (m + 3) ≃ V := Equiv.ofBijective f hbij
  let σ : Equiv.Perm V := (e.symm.trans (Equiv.addRight 1)).trans e
  have hσ : ∀ i, σ (e i) = e (i + 1) := by intro i; simp [σ]
  have hpow : ∀ (k : ℕ) i, (σ ^ k) (e i) = e (i + Fin.ofNat (m + 3) k) := by
    intro k
    induction k with
    | zero => intro i; simp
    | succ k ih =>
      intro i
      rw [pow_succ', Equiv.Perm.mul_apply, ih, hσ]
      congr 1
      apply Fin.ext
      simp [Fin.val_add, Fin.ofNat, Nat.add_assoc]
  refine ⟨σ, ?_, ?_, ?_⟩
  · intro v
    obtain ⟨i, rfl⟩ := e.surjective v
    rw [hσ]
    exact f.toHom.map_adj (SimpleGraph.cycleGraph_adj.2 (Or.inr (by simp)))
  · intro v
    obtain ⟨i, rfl⟩ := e.surjective v
    rw [hσ, hσ]
    intro h
    have h' := e.injective h
    rw [add_assoc] at h'
    have h2 : (1 + 1 : Fin (m + 3)) = 0 := by simpa using h'
    have := congrArg Fin.val h2
    have h3' : 2 % (m + 3) = 2 := Nat.mod_eq_of_lt (by omega)
    simp [Fin.val_add, h3'] at this
  · intro u v
    obtain ⟨i, rfl⟩ := e.surjective u
    obtain ⟨j, rfl⟩ := e.surjective v
    refine ⟨(j - i).val, ?_⟩
    rw [hpow]
    congr 1
    rw [Fin.ofNat_val_eq_self, add_sub_cancel]

end Graph

section Tuples
variable {V : Type*} {n : ℕ}

/-- The random orientation of `H`: the edge `u v` is directed by the coin `a s(u, v)`, compared
with a fixed numbering `ρ` of the vertices. -/
def coinOri (H : SimpleGraph V) (ρ : V ≃ Fin n) (a : Sym2 V → Bool) (u v : V) : Prop :=
  H.Adj u v ∧ a s(u, v) = decide (ρ u < ρ v)

/-- No directed walk of length at most two from an earlier to a later vertex of the tuple. -/
def Far {R : ℕ} (D : V → V → Prop) (u : Fin R → V) : Prop :=
  ∀ i j, i < j → ∀ t < 3, ¬ DiWalk D t (u i) (u j)

lemma DiWalk.mono {D D' : V → V → Prop} (h : ∀ u v, D u v → D' u v) :
    ∀ {t : ℕ} {u v : V}, DiWalk D t u v → DiWalk D' t u v
  | 0, _, _, hw => hw
  | _ + 1, _, _, ⟨w, h1, h2⟩ => ⟨w, h _ _ h1, h2.mono h⟩

lemma Far.mono {R : ℕ} {D D' : V → V → Prop} (h : ∀ u v, D u v → D' u v) {u : Fin R → V}
    (hu : Far D' u) : Far D u :=
  fun i j hij t ht hw => hu i j hij t ht (hw.mono h)

variable {ρ : V ≃ Fin n}

lemma decide_lt_flip {u v : V} (h : u ≠ v) : decide (ρ v < ρ u) = !decide (ρ u < ρ v) := by
  have h' : ρ u ≠ ρ v := fun e => h (ρ.injective e)
  rcases lt_or_gt_of_ne h' with h1 | h1
  · simp [h1, h1.le]
  · simp [h1, h1.le]

lemma coinOri_flip {H : SimpleGraph V} {a : Sym2 V → Bool} {u v : V} (h : H.Adj u v)
    (hn : ¬ a s(u, v) = decide (ρ u < ρ v)) : coinOri H ρ a v u := by
  refine ⟨h.symm, ?_⟩
  rw [Sym2.eq_swap, decide_lt_flip h.ne]
  revert hn
  cases a s(u, v) <;> cases decide (ρ u < ρ v) <;> simp

lemma coinOri_asymm {H : SimpleGraph V} {a : Sym2 V → Bool} {u v : V} (h : coinOri H ρ a u v) :
    ¬ coinOri H ρ a v u := by
  rintro ⟨_, h'⟩
  rw [Sym2.eq_swap, h.2, decide_lt_flip h.1.ne] at h'
  revert h'
  cases decide (ρ u < ρ v) <;> simp

lemma isOrientation_coinOri (H : SimpleGraph V) (a : Sym2 V → Bool) :
    IsOrientation H (coinOri H ρ a) := by
  refine ⟨fun u v => ⟨fun h => ?_, ?_⟩, fun u v => coinOri_asymm⟩
  · by_cases hb : a s(u, v) = decide (ρ u < ρ v)
    · exact Or.inl ⟨h, hb⟩
    · exact Or.inr (coinOri_flip h hb)
  · rintro (h | h)
    · exact h.1
    · exact h.1.symm

variable [Fintype V]

/-- The main estimate: a tuple whose degrees exceed `n` by a total of `E` is far with probability at
most `(3/4)^E`. -/
lemma prob_far (H : SimpleGraph V) {R E : ℕ} (u : Fin R → V) (hu : Function.Injective u)
    (hE : Fintype.card V + E ≤ ∑ i, (univ.filter (fun w => H.Adj (u i) w)).card + R) :
    prob (fun a => Far (coinOri H ρ a) u) ≤ (3 / 4) ^ E := by
  let S : V → Finset (Fin R) := fun w => univ.filter (fun i => H.Adj (u i) w)
  let K1 : Finset V := univ.filter (fun w => ∀ i, u i ≠ w)
  let K2 : Finset (Fin R × Fin R) := univ.filter (fun p => p.1 < p.2 ∧ H.Adj (u p.1) (u p.2))
  let T : V ⊕ (Fin R × Fin R) → Set (Sym2 V) := Sum.elim
    (fun w => {e | ∃ i, e = s(u i, w)}) (fun p => {s(u p.1, u p.2)})
  let A : V ⊕ (Fin R × Fin R) → (Sym2 V → Bool) → Prop := Sum.elim
    (fun w a => ∀ i ∈ S w, ∀ j ∈ S w, i < j → a s(u i, w) = decide (ρ (u i) < ρ w) →
      a s(u j, w) = decide (ρ (u j) < ρ w))
    (fun p a => a s(u p.1, u p.2) = !decide (ρ (u p.1) < ρ (u p.2)))
  let q : V ⊕ (Fin R × Fin R) → ℝ := Sum.elim (fun w => (3 / 4) ^ ((S w).card - 1))
    (fun _ => (3 / 4) ^ 2)
  -- the bad event forces every local event
  have step1 : prob (fun a => Far (coinOri H ρ a) u) ≤ prob (fun a => ∀ k ∈ K1.disjSum K2, A k a) := by
    refine prob_mono (fun a ha k hk => ?_)
    rcases k with w | ⟨i, j⟩
    · intro i hi j hj hij hiw
      have hi' : H.Adj (u i) w := (mem_filter.1 hi).2
      have hj' : H.Adj (u j) w := (mem_filter.1 hj).2
      by_contra hjw
      refine ha i j hij 2 (by norm_num) ⟨w, ⟨hi', hiw⟩, u j, coinOri_flip hj' hjw, rfl⟩
    · have hk' := (mem_filter.1 (inr_mem_disjSum.1 hk)).2
      have hc : H.Adj (u i) (u j) := hk'.2
      by_contra hij
      refine ha i j hk'.1 1 (by norm_num) ⟨u j, ⟨hc, ?_⟩, rfl⟩
      change ¬ (a s(u i, u j) = !decide (ρ (u i) < ρ (u j))) at hij
      revert hij
      cases a s(u i, u j) <;> cases decide (ρ (u i) < ρ (u j)) <;> simp
  -- independence
  have step2 : prob (fun a => ∀ k ∈ K1.disjSum K2, A k a) ≤ ∏ k ∈ K1.disjSum K2, q k := by
    refine prob_forall_le _ T A q ?_ ?_ ?_
    · rintro (w | ⟨i, j⟩) _ a b hab h
      · intro i hi j hj hij hiw
        have e1 : a s(u i, w) = b s(u i, w) := hab _ ⟨i, rfl⟩
        have e2 : a s(u j, w) = b s(u j, w) := hab _ ⟨j, rfl⟩
        rw [← e2]
        exact h i hi j hj hij (e1.trans hiw)
      · have e1 : a s(u i, u j) = b s(u i, u j) := hab _ rfl
        exact e1.symm.trans h
    · rintro (w | ⟨i, j⟩) hk (w' | ⟨i', j'⟩) hl hne
      · have hw := (mem_filter.1 (inl_mem_disjSum.1 hk)).2
        rw [Set.disjoint_left]
        rintro e ⟨i, rfl⟩ ⟨j, hj⟩
        rcases Sym2.eq_iff.1 hj with ⟨_, h⟩ | ⟨_, h⟩
        · exact hne (by rw [h])
        · exact hw j h.symm
      · have hw := (mem_filter.1 (inl_mem_disjSum.1 hk)).2
        rw [Set.disjoint_left]
        rintro e ⟨i, rfl⟩ hj
        rcases Sym2.eq_iff.1 (Set.mem_singleton_iff.1 hj) with ⟨_, h⟩ | ⟨_, h⟩
        · exact hw _ h.symm
        · exact hw _ h.symm
      · have hw := (mem_filter.1 (inl_mem_disjSum.1 hl)).2
        rw [Set.disjoint_left]
        rintro e hj ⟨i, rfl⟩
        rcases Sym2.eq_iff.1 (Set.mem_singleton_iff.1 hj) with ⟨_, h⟩ | ⟨_, h⟩
        · exact hw _ h.symm
        · exact hw _ h.symm
      · have hk' := (mem_filter.1 (inr_mem_disjSum.1 hk)).2
        have hl' := (mem_filter.1 (inr_mem_disjSum.1 hl)).2
        change Disjoint ({s(u i, u j)} : Set (Sym2 V)) {s(u i', u j')}
        rw [Set.disjoint_singleton]
        intro h
        rcases Sym2.eq_iff.1 h with ⟨h3, h4⟩ | ⟨h3, h4⟩
        · exact hne (by rw [hu h3, hu h4])
        · have h5 := hu h3
          have h6 := hu h4
          subst h5; subst h6
          exact lt_asymm hk'.1 hl'.1
    · rintro (w | ⟨i, j⟩) hk
      · have hw := (mem_filter.1 (inl_mem_disjSum.1 hk)).2
        refine (prob_monotone_le (S w) (fun i => s(u i, w))
          (fun i => decide (ρ (u i) < ρ w)) ?_).trans (add_one_div_two_pow_le _)
        intro i _ j _ hij
        rcases Sym2.eq_iff.1 hij with ⟨h, _⟩ | ⟨h, _⟩
        · exact hu h
        · exact absurd h (hw i)
      · refine (prob_single (s(u i, u j)) _).le.trans ?_
        change (1 : ℝ) / 2 ≤ (3 / 4) ^ 2
        norm_num
  -- counting
  have c1 : ∑ w, (S w).card = ∑ i, (univ.filter (fun w => H.Adj (u i) w)).card := by
    simp only [S, card_filter]
    exact sum_comm
  have c2 : ∑ w, (S w).card = ∑ w ∈ K1, (S w).card + ∑ j, (S (u j)).card := by
    rw [← sum_filter_add_sum_filter_not univ (fun w => ∀ i, u i ≠ w)]
    congr 1
    rw [← sum_image (s := univ) (g := u) (f := fun w => (S w).card) (fun i _ j _ h => hu h)]
    refine sum_congr ?_ (fun _ _ => rfl)
    ext w; simp
  have c3 : ∑ j, (S (u j)).card = 2 * K2.card := by
    have e1 : ∑ j, (S (u j)).card
        = (univ.filter (fun p : Fin R × Fin R => H.Adj (u p.1) (u p.2))).card := by
      simp only [S, card_filter]
      rw [← univ_product_univ, sum_product_right]
    have e2 : univ.filter (fun p : Fin R × Fin R => H.Adj (u p.1) (u p.2))
        = K2 ∪ K2.image Prod.swap := by
      ext ⟨i, j⟩
      simp only [K2, mem_filter, mem_univ, true_and, mem_union, mem_image, Prod.exists,
        Prod.swap_prod_mk, Prod.mk.injEq]
      constructor
      · intro h
        rcases lt_trichotomy i j with h' | h' | h'
        · exact Or.inl ⟨h', h⟩
        · subst h'; exact absurd h (H.irrefl)
        · exact Or.inr ⟨j, i, ⟨h', h.symm⟩, rfl, rfl⟩
      · rintro (h | ⟨i', j', h, rfl, rfl⟩)
        · exact h.2
        · exact h.2.symm
    have e3 : Disjoint K2 (K2.image Prod.swap) := by
      rw [disjoint_left]
      rintro ⟨i, j⟩ h h'
      obtain ⟨⟨i', j'⟩, h3, h4⟩ := mem_image.1 h'
      simp only [Prod.swap_prod_mk, Prod.mk.injEq] at h4
      obtain ⟨rfl, rfl⟩ := h4
      exact lt_asymm (mem_filter.1 h).2.1 (mem_filter.1 h3).2.1
    rw [e1, e2, card_union_of_disjoint e3, card_image_of_injective _ Prod.swap_injective, two_mul]
  have c4 : ∑ w ∈ K1, (S w).card ≤ ∑ w ∈ K1, ((S w).card - 1) + K1.card := by
    rw [card_eq_sum_ones, ← sum_add_distrib]
    exact sum_le_sum (fun w _ => by omega)
  have c5 : K1.card + R = Fintype.card V := by
    have := card_filter_add_card_filter_not (s := (univ : Finset V)) (fun w => ∀ i, u i ≠ w)
    rw [card_univ] at this
    rw [← this]
    congr 1
    have e : univ.filter (fun w => ¬ ∀ i, u i ≠ w) = univ.image u := by ext w; simp
    rw [e, card_image_of_injective _ hu, card_univ, Fintype.card_fin]
  have hexp : E ≤ ∑ w ∈ K1, ((S w).card - 1) + 2 * K2.card := by omega
  refine step1.trans (step2.trans ?_)
  rw [prod_disjSum]
  change (∏ w ∈ K1, ((3 : ℝ) / 4) ^ ((S w).card - 1)) * ∏ _p ∈ K2, ((3 : ℝ) / 4) ^ 2 ≤ _
  rw [prod_pow_eq_pow_sum, prod_const, ← pow_mul, ← pow_add]
  exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hexp

end Tuples

section Hamiltonian
variable {V : Type*}

/-- The edges of `G` that are not on the cycle given by `σ`. -/
def chordGraph (G : SimpleGraph V) (σ : Equiv.Perm V) : SimpleGraph V where
  Adj u v := G.Adj u v ∧ σ u ≠ v ∧ σ v ≠ u
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun _ h => G.irrefl h.1⟩

/-- The cycle is directed cyclically, and each chord is directed by its own coin. -/
def cycleOri {n : ℕ} (G : SimpleGraph V) (σ : Equiv.Perm V) (ρ : V ≃ Fin n) (a : Sym2 V → Bool)
    (u v : V) : Prop :=
  σ u = v ∨ coinOri (chordGraph G σ) ρ a u v

variable {n : ℕ} {G : SimpleGraph V} {σ : Equiv.Perm V} {ρ : V ≃ Fin n}

lemma isOrientation_cycleOri (h1 : ∀ v, G.Adj v (σ v)) (h2 : ∀ v, σ (σ v) ≠ v)
    (a : Sym2 V → Bool) : IsOrientation G (cycleOri G σ ρ a) := by
  have hc := isOrientation_coinOri (ρ := ρ) (chordGraph G σ) a
  refine ⟨fun u v => ⟨fun h => ?_, ?_⟩, ?_⟩
  · by_cases hu : σ u = v
    · exact Or.inl (Or.inl hu)
    by_cases hv : σ v = u
    · exact Or.inr (Or.inl hv)
    exact ((hc.1 u v).1 ⟨h, hu, hv⟩).imp Or.inr Or.inr
  · rintro ((rfl | h) | (rfl | h))
    · exact h1 u
    · exact h.1.1
    · exact (h1 v).symm
    · exact h.1.1.symm
  · rintro u v (rfl | h) (h' | h')
    · exact h2 u h'
    · exact h'.1.2.2 rfl
    · exact h.1.2.2 h'
    · exact hc.2 u v h h'

variable [Fintype V]

lemma card_chord [DecidableRel G.Adj] (v : V) :
    G.minDegree ≤ (univ.filter (fun w => (chordGraph G σ).Adj v w)).card + 2 := by
  refine (G.minDegree_le_degree v).trans ?_
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  have : G.neighborFinset v ⊆
      univ.filter (fun w => (chordGraph G σ).Adj v w) ∪ {σ v, σ.symm v} := by
    intro w hw
    rw [SimpleGraph.mem_neighborFinset] at hw
    by_cases h : σ v = w
    · simp [h]
    by_cases h' : σ w = v
    · simp [← h']
    · exact mem_union_left _ (mem_filter.2 ⟨mem_univ _, hw, h, h'⟩)
  exact (card_le_card this).trans ((card_union_le _ _).trans (by gcongr; exact card_le_two))

/-- General criterion. -/
theorem orientedDiameter_le_of_count [DecidableEq V] [DecidableRel G.Adj] (hG : G.IsHamiltonian)
    (h3 : 3 ≤ Fintype.card V) {R E k : ℕ}
    (hE : Fintype.card V + E + R ≤ R * G.minDegree)
    (hp : Fintype.card V ^ R * 3 ^ E < 4 ^ E) (hR : 3 * R ≤ k + 4) :
    orientedDiameter G ≤ k := by
  obtain ⟨σ, h1, h2, hr⟩ := exists_succ hG h3
  let ρ := Fintype.equivFin V
  let U : Finset (Fin R → V) := univ.filter (fun u => Function.Injective u)
  have hdeg : ∀ u : Fin R → V, Fintype.card V + E
      ≤ ∑ i, (univ.filter (fun w => (chordGraph G σ).Adj (u i) w)).card + R := by
    intro u
    have : R * G.minDegree
        ≤ ∑ i, (univ.filter (fun w => (chordGraph G σ).Adj (u i) w)).card + 2 * R := by
      calc R * G.minDegree = ∑ _i : Fin R, G.minDegree := by simp
        _ ≤ ∑ i : Fin R, ((univ.filter (fun w => (chordGraph G σ).Adj (u i) w)).card + 2) :=
            sum_le_sum (fun i _ => card_chord (u i))
        _ = _ := by rw [sum_add_distrib]; simp [mul_comm]
    omega
  have hlt : prob (fun a => ∃ u ∈ U, Far (cycleOri G σ ρ a) u) < 1 := by
    calc prob (fun a => ∃ u ∈ U, Far (cycleOri G σ ρ a) u) ≤ ∑ u ∈ U, prob (fun a => Far (cycleOri G σ ρ a) u) :=
          prob_exists_le _ _
      _ ≤ ∑ _u ∈ U, ((3 : ℝ) / 4) ^ E :=
          sum_le_sum (fun u hu =>
            (prob_mono (fun a => Far.mono (fun _ _ => Or.inr))).trans
              (prob_far (ρ := ρ) (chordGraph G σ) u (mem_filter.1 hu).2 (hdeg u)))
      _ = (U.card : ℝ) * (3 / 4) ^ E := by rw [sum_const, nsmul_eq_mul]
      _ ≤ ((Fintype.card V : ℝ) ^ R) * (3 / 4) ^ E := by
          gcongr
          have : U.card ≤ Fintype.card V ^ R := by
            refine (card_filter_le _ _).trans ?_
            rw [card_univ]; simp
          exact_mod_cast this
      _ < 1 := by
          rw [div_pow, ← mul_div_assoc, div_lt_one (by positivity)]
          exact_mod_cast hp
  obtain ⟨a, ha⟩ := exists_of_prob_lt_one hlt
  refine orientedDiameter_le (isOrientation_cycleOri (ρ := ρ) h1 h2 a) (fun x y => ?_)
  by_contra hc
  push Not at hc
  have hreach : ∃ m, DiWalk (cycleOri G σ ρ a) m x y := by
    obtain ⟨m, hm⟩ := hr x y
    refine ⟨m, ?_⟩
    have := diWalk_of_seq (D := cycleOri G σ ρ a) (p := fun i => (σ ^ i) x) (m := m)
      (fun i _ => Or.inl (by rw [pow_succ', Equiv.Perm.mul_apply])) m 0 (by omega)
    simpa [hm] using this
  obtain ⟨u, hu, hbad⟩ := exists_far_tuple hreach hc hR
  exact ha ⟨u, by simp [U, hu], hbad⟩

end Hamiltonian

section Numbers

lemma count_of_log {n R E l : ℕ} (hn : n < 2 ^ l) (hR : 1 ≤ R) (h : 5 * (l * R) ≤ 2 * E) :
    n ^ R * 3 ^ E < 4 ^ E := by
  have h1 : 2 ^ (l * R) * 3 ^ E ≤ 4 ^ E := by
    refine le_of_pow_le_pow_left₀ (n := 5) (by norm_num) (by positivity) ?_
    calc (2 ^ (l * R) * 3 ^ E) ^ 5 = 2 ^ (5 * (l * R)) * (3 ^ 5) ^ E := by
          rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, mul_comm (l * R) 5, mul_comm E 5]
      _ ≤ 2 ^ (2 * E) * (3 ^ 5) ^ E := by gcongr
      _ = (2 ^ 2 * 3 ^ 5) ^ E := by rw [pow_mul, mul_pow]
      _ ≤ (4 ^ 5) ^ E := by gcongr; norm_num
      _ = (4 ^ E) ^ 5 := by rw [← pow_mul, ← pow_mul, mul_comm]
  calc n ^ R * 3 ^ E < (2 ^ l) ^ R * 3 ^ E := by
        have : n ^ R < (2 ^ l) ^ R := Nat.pow_lt_pow_left hn (by omega)
        gcongr
    _ = 2 ^ (l * R) * 3 ^ E := by rw [pow_mul]
    _ ≤ 4 ^ E := h1

lemma sq_le_four_two_pow (m : ℕ) : (m + 1) ^ 2 ≤ 4 * 2 ^ m := by
  induction m with
  | zero => norm_num
  | succ m ih =>
    rcases Nat.lt_or_ge m 2 with h | h
    · interval_cases m <;> norm_num
    · rw [pow_succ 2 m]; nlinarith

end Numbers

section Results
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- **Sharp form.** If `n + (k+1)(3 log₂ n + 5) ≤ (k+1)(δ+1)`, then the oriented diameter is at
most `3k - 1`. (The logarithm is `Nat.log 2 n`, rounded down.) -/
theorem orientedDiameter_le_three_mul_sub_one (hG : G.IsHamiltonian) (h3 : 3 ≤ Fintype.card V)
    {k : ℕ} (h : Fintype.card V + (k + 1) * (3 * Nat.log 2 (Fintype.card V) + 5)
      ≤ (k + 1) * (G.minDegree + 1)) :
    orientedDiameter G ≤ (3 * k - 1 : ℕ) := by
  have : Nonempty V := Fintype.card_pos_iff.1 (by omega)
  have hlt := G.minDegree_lt_card
  have hn := Nat.lt_pow_succ_log_self (b := 2) (by norm_num) (Fintype.card V)
  set n := Fintype.card V
  set l := Nat.log 2 n
  have hk : 1 ≤ k := by
    by_contra hk
    have : k = 0 := by omega
    subst this
    omega
  obtain ⟨E, hE⟩ : ∃ E, n + E + (k + 1) = (k + 1) * G.minDegree := by
    refine ⟨(k + 1) * G.minDegree - n - (k + 1), ?_⟩
    have : (k + 1) * (3 * l + 5) = (k + 1) * (3 * l + 3) + 2 * (k + 1) := by ring
    have : (k + 1) * (G.minDegree + 1) = (k + 1) * G.minDegree + (k + 1) := by ring
    omega
  refine orientedDiameter_le_of_count hG h3 (R := k + 1) (E := E) hE.le
    (count_of_log (l := l + 1) hn (by omega) ?_) (by omega)
  have e1 : (k + 1) * (3 * l + 5) = 3 * ((l + 1) * (k + 1)) + 2 * (k + 1) := by ring
  have e2 : (k + 1) * (G.minDegree + 1) = (k + 1) * G.minDegree + (k + 1) := by ring
  omega

/-- **The conjecture for `δ + 1 ≥ √(20 n (log₂ n + 1))`.** -/
theorem conjecture_of_large_minDegree (hG : G.IsHamiltonian) (h3 : 3 ≤ Fintype.card V)
    (h : 20 * Fintype.card V * (Nat.log 2 (Fintype.card V) + 1) ≤ (G.minDegree + 1) ^ 2) :
    orientedDiameter G ≤ (3 * Fintype.card V / (G.minDegree + 1) : ℕ) := by
  have : Nonempty V := Fintype.card_pos_iff.1 (by omega)
  have hlt := G.minDegree_lt_card
  have hn := Nat.lt_pow_succ_log_self (b := 2) (by norm_num) (Fintype.card V)
  set n := Fintype.card V
  set l := Nat.log 2 n + 1 with hl
  obtain ⟨d, hd⟩ : ∃ d, d = G.minDegree + 1 := ⟨_, rfl⟩
  rw [← hd] at h ⊢
  have hdn : d ≤ n := by omega
  have hd0 : 0 < d := by omega
  have hn20 : 20 * l ≤ n := by
    have : n * (20 * l) ≤ n * n := by nlinarith
    exact Nat.le_of_mul_le_mul_left this (by omega)
  have hl6 : 6 ≤ l := by
    have a1 : 1 ≤ Nat.log 2 n := by
      rw [Nat.le_log_iff_pow_le (by norm_num) (by omega)]
      omega
    have a2 : 5 ≤ Nat.log 2 n := by
      rw [Nat.le_log_iff_pow_le (by norm_num) (by omega)]
      omega
    omega
  obtain ⟨k, hk⟩ : ∃ k, k = 3 * n / d := ⟨_, rfl⟩
  rw [← hk]
  have hk1 : k * d ≤ 3 * n := hk ▸ Nat.div_mul_le_self _ _
  have hk2 : 3 * n < (k + 1) * d := by
    rw [mul_comm (k + 1) d, hk]; exact Nat.lt_mul_div_succ _ hd0
  obtain ⟨R, hR1, hR2⟩ : ∃ R, 3 * R ≤ k + 4 ∧ k + 2 ≤ 3 * R :=
    ⟨(k + 4) / 3, by omega, by omega⟩
  have b1 : 3 * n + d + 1 ≤ 3 * (R * d) := by nlinarith
  have b2 : 3 * (R * d) ≤ 3 * n + 4 * d := by nlinarith
  -- `2 d ≥ R (15 l + 12)`
  have b3 : R * (15 * l + 12) ≤ 2 * d := by
    have : (R * (15 * l + 12)) * (3 * d) ≤ (2 * d) * (3 * d) := by
      have c1 : (R * (15 * l + 12)) * (3 * d) = 3 * (R * d) * (15 * l + 12) := by ring
      have c2 : 3 * (R * d) * (15 * l + 12) ≤ (7 * n) * (15 * l + 12) :=
        Nat.mul_le_mul_right _ (by omega)
      have c3 : (7 * n) * (15 * l + 12) ≤ n * (120 * l) := by
        have : 7 * (15 * l + 12) ≤ 120 * l := by omega
        calc (7 * n) * (15 * l + 12) = n * (7 * (15 * l + 12)) := by ring
          _ ≤ _ := Nat.mul_le_mul_left _ this
      have c4 : n * (120 * l) = 6 * (20 * n * l) := by ring
      have c5 : (2 * d) * (3 * d) = 6 * d ^ 2 := by ring
      omega
    exact Nat.le_of_mul_le_mul_right this (by omega)
  have hdeg : R * d = R * G.minDegree + R := by rw [hd]; ring
  have b4 : R * (15 * l + 12) = 15 * (l * R) + 12 * R := by ring
  obtain ⟨E, hE⟩ : ∃ E, n + E + R = R * G.minDegree :=
    ⟨R * G.minDegree - n - R, by omega⟩
  exact orientedDiameter_le_of_count hG h3 (R := R) (E := E) hE.le
    (count_of_log (l := l) hn (by omega) (by omega)) hR1

/-- **The dense case.** For every `ε > 0` the conjecture holds for all Hamiltonian graphs with
`δ + 1 ≥ ε n` on `n ≥ 1600 / ε⁴` vertices. -/
theorem conjecture_of_dense (hG : G.IsHamiltonian) (h3 : 3 ≤ Fintype.card V) {ε : ℝ} (hε : 0 < ε)
    (hn : 1600 ≤ ε ^ 4 * Fintype.card V)
    (hδ : ε * Fintype.card V ≤ (G.minDegree : ℝ) + 1) :
    orientedDiameter G ≤ (3 * Fintype.card V / (G.minDegree + 1) : ℕ) := by
  refine conjecture_of_large_minDegree hG h3 ?_
  have hl : (Nat.log 2 (Fintype.card V) + 1) ^ 2 ≤ 4 * Fintype.card V :=
    (sq_le_four_two_pow _).trans (Nat.mul_le_mul_left _ (Nat.pow_log_le_self 2 (by omega)))
  have hn0 : (0 : ℝ) < Fintype.card V := by exact_mod_cast (by omega : 0 < Fintype.card V)
  set l := Nat.log 2 (Fintype.card V) + 1
  have hl' : (l : ℝ) ^ 2 ≤ 4 * Fintype.card V := by exact_mod_cast hl
  set n : ℝ := (Fintype.card V : ℝ)
  have key : 20 * (l : ℝ) ≤ ε ^ 2 * n := by
    refine le_of_pow_le_pow_left₀ (n := 2) (by norm_num) (by positivity) ?_
    calc (20 * (l : ℝ)) ^ 2 = 400 * (l : ℝ) ^ 2 := by ring
      _ ≤ 400 * (4 * n) := by linarith
      _ = 1600 * n := by ring
      _ ≤ (ε ^ 4 * n) * n := by gcongr
      _ = (ε ^ 2 * n) ^ 2 := by ring
  have : (20 * n * l : ℝ) ≤ ((G.minDegree : ℝ) + 1) ^ 2 := by
    calc 20 * n * l = n * (20 * l) := by ring
      _ ≤ n * (ε ^ 2 * n) := by gcongr
      _ = (ε * n) ^ 2 := by ring
      _ ≤ _ := by gcongr
  have h' : ((20 * Fintype.card V * l : ℕ) : ℝ) ≤ (((G.minDegree + 1) ^ 2 : ℕ) : ℝ) := by
    push_cast
    exact this
  exact_mod_cast h'

end Results

section Chain

/-- `q` is the block after `p` in the cyclic order of `k` blocks. -/
def NextBlock {k : ℕ} (p q : Fin k) : Prop := q.val = (p.val + 1) % k

/-- The extremal family: `k` copies of `K_m` minus the edge between its first and last vertex, in
cyclic order, with the last vertex of each copy joined to the first vertex of the next copy. -/
def chain (k m : ℕ) (hk : 2 ≤ k) : SimpleGraph (Fin k × Fin m) where
  Adj p q :=
    (p.1 = q.1 ∧ p.2 ≠ q.2 ∧ ¬ (p.2.val = 0 ∧ q.2.val + 1 = m) ∧
      ¬ (q.2.val = 0 ∧ p.2.val + 1 = m)) ∨
    (p.2.val + 1 = m ∧ q.2.val = 0 ∧ NextBlock p.1 q.1) ∨
    (q.2.val + 1 = m ∧ p.2.val = 0 ∧ NextBlock q.1 p.1)
  symm := ⟨fun p q h => by
    rcases h with ⟨h1, h2, h3, h4⟩ | h | h
    · exact Or.inl ⟨h1.symm, h2.symm, h4, h3⟩
    · exact Or.inr (Or.inr h)
    · exact Or.inr (Or.inl h)⟩
  loopless := ⟨fun p h => by
    rcases h with ⟨_, h2, _⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩
    · exact h2 rfl
    all_goals
      have hp := p.1.isLt
      unfold NextBlock at h
      rcases Nat.lt_or_ge (p.1.val + 1) k with h' | h'
      · rw [Nat.mod_eq_of_lt h'] at h; omega
      · rw [show p.1.val + 1 = k by omega, Nat.mod_self] at h; omega⟩

variable {k m : ℕ}

lemma nextBlock_cases {p q : Fin k} (h : NextBlock p q) :
    (q.val = p.val + 1 ∧ p.val + 1 < k) ∨ (q.val = 0 ∧ p.val + 1 = k) := by
  have hp := p.isLt
  unfold NextBlock at h
  rcases Nat.lt_or_ge (p.val + 1) k with h' | h'
  · rw [Nat.mod_eq_of_lt h'] at h; exact Or.inl ⟨h, h'⟩
  · have e : p.val + 1 = k := by omega
    rw [e, Nat.mod_self] at h; exact Or.inr ⟨h, e⟩

lemma exists_next (p : Fin k) : ∃ q, NextBlock p q :=
  ⟨⟨(p.val + 1) % k, Nat.mod_lt _ (by have := p.isLt; omega)⟩, rfl⟩

lemma exists_prev (q : Fin k) : ∃ p, NextBlock p q := by
  have hq := q.isLt
  rcases Nat.eq_zero_or_pos q.val with h | h
  · refine ⟨⟨k - 1, by omega⟩, ?_⟩
    change q.val = (k - 1 + 1) % k
    rw [show k - 1 + 1 = k by omega, Nat.mod_self, h]
  · refine ⟨⟨q.val - 1, by omega⟩, ?_⟩
    change q.val = (q.val - 1 + 1) % k
    rw [show q.val - 1 + 1 = q.val by omega, Nat.mod_eq_of_lt hq]

lemma chain_isHamiltonian (hk : 2 ≤ k) (hm : 3 ≤ m) : (chain k m hk).IsHamiltonian := by
  have hcard : Fintype.card (Fin k × Fin m) = k * m := by simp
  have hkm : 2 * 3 ≤ k * m := Nat.mul_le_mul hk hm
  rw [SimpleGraph.isHamiltonian_iff_cycleGraph_isContained (by omega), hcard]
  have hdiv : ∀ t : Fin (k * m), t.val / m < k := fun t =>
    Nat.div_lt_of_lt_mul (t.isLt.trans_eq (mul_comm k m))
  have hmod : ∀ t : Fin (k * m), t.val % m < m := fun t => Nat.mod_lt _ (by omega)
  let f : Fin (k * m) → Fin k × Fin m := fun t => (⟨t.val / m, hdiv t⟩, ⟨t.val % m, hmod t⟩)
  have key : ∀ s t : Fin (k * m), (t - s).val = 1 → (chain k m hk).Adj (f s) (f t) := by
    intro s t h
    have hs := s.isLt
    have ht := t.isLt
    have hs' := hmod s
    have hst : t.val = (s.val + 1) % (k * m) := by
      rw [Fin.sub_def] at h
      change (k * m - s.val + t.val) % (k * m) = 1 at h
      rcases Nat.lt_or_ge t.val s.val with h1 | h1
      · rw [Nat.mod_eq_of_lt (by omega)] at h
        rw [show s.val + 1 = k * m by omega, Nat.mod_self]; omega
      · rw [show k * m - s.val + t.val = (t.val - s.val) + k * m by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega)] at h
        rw [Nat.mod_eq_of_lt (by omega)]; omega
    have hd := Nat.div_add_mod s.val m
    rcases Nat.lt_or_ge (s.val % m + 1) m with h1 | h1
    · have h2 : s.val + 1 < k * m := by
        have : m * (s.val / m + 1) ≤ m * k := Nat.mul_le_mul_left _ (hdiv s)
        rw [mul_add, mul_one, mul_comm m k] at this
        omega
      rw [Nat.mod_eq_of_lt h2] at hst
      have e : t.val = (s.val % m + 1) + m * (s.val / m) := by omega
      have e1 : t.val / m = s.val / m := by
        rw [e, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt h1, zero_add]
      have e2 : t.val % m = s.val % m + 1 := by
        rw [e, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h1]
      refine Or.inl ⟨Fin.ext e1.symm, fun h => ?_, ?_, ?_⟩
      · have := congrArg Fin.val h
        change s.val % m = t.val % m at this
        omega
      · change ¬ (s.val % m = 0 ∧ t.val % m + 1 = m); omega
      · change ¬ (t.val % m = 0 ∧ s.val % m + 1 = m); omega
    · have h2 : s.val % m + 1 = m := by omega
      have h3 : s.val + 1 = m * (s.val / m + 1) := by rw [mul_add]; omega
      refine Or.inr (Or.inl ⟨h2, ?_, ?_⟩)
      · change t.val % m = 0
        rw [hst, h3, Nat.mod_mod_of_dvd _ (Dvd.intro_left k rfl), Nat.mul_mod_right]
      · change t.val / m = (s.val / m + 1) % k
        have e : ∀ x, m * x % (k * m) = m * (x % k) := fun x => by
          rw [mul_comm k m, Nat.mul_mod_mul_left]
        rw [hst, h3, e, Nat.mul_div_cancel_left _ (by omega)]
  refine ⟨⟨⟨f, ?_⟩, ?_⟩⟩
  · intro s t h
    rw [SimpleGraph.cycleGraph_adj'] at h
    rcases h with h | h
    · exact (key t s h).symm
    · exact key s t h
  · intro s t h
    have h1 : s.val / m = t.val / m := congrArg (fun p => p.1.val) h
    have h2 : s.val % m = t.val % m := congrArg (fun p => p.2.val) h
    apply Fin.ext
    rw [← Nat.div_add_mod s.val m, ← Nat.div_add_mod t.val m, h1, h2]

lemma chain_minDegree (hk : 2 ≤ k) (hm : 3 ≤ m) [DecidableRel (chain k m hk).Adj] :
    (chain k m hk).minDegree = m - 1 := by
  have : Nonempty (Fin k × Fin m) := ⟨(⟨0, by omega⟩, ⟨0, by omega⟩)⟩
  apply le_antisymm
  · refine ((chain k m hk).minDegree_le_degree (⟨0, by omega⟩, ⟨1, by omega⟩)).trans ?_
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    have : (chain k m hk).neighborFinset (⟨0, by omega⟩, ⟨1, by omega⟩)
        ⊆ (univ.erase (⟨1, by omega⟩ : Fin m)).image (fun j => (⟨0, by omega⟩, j)) := by
      rintro ⟨i, j⟩ h
      rw [SimpleGraph.mem_neighborFinset] at h
      rcases h with ⟨h1, h2, _⟩ | ⟨h1, _⟩ | ⟨_, h1, _⟩
      · exact mem_image.2 ⟨j, mem_erase.2 ⟨fun h => h2 h.symm, mem_univ _⟩, Prod.ext h1 rfl⟩
      · change 1 + 1 = m at h1; omega
      · change 1 = 0 at h1; omega
    refine (card_le_card this).trans (card_image_le.trans ?_)
    rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
  · refine (chain k m hk).le_minDegree_of_forall_le_degree _ ?_
    rintro ⟨i, j⟩
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    obtain ⟨i1, hi1⟩ := exists_next i
    obtain ⟨i0, hi0⟩ := exists_prev i
    have hne1 : i1 ≠ i := by
      rintro rfl; rcases nextBlock_cases hi1 with h | h <;> omega
    have hne0 : i0 ≠ i := by
      rintro rfl; rcases nextBlock_cases hi0 with h | h <;> omega
    let g : Fin m → Fin k × Fin m := fun q =>
      if j.val = 0 ∧ q.val + 1 = m then (i0, q)
      else if q.val = 0 ∧ j.val + 1 = m then (i1, q) else (i, q)
    have hg2 : ∀ q, (g q).2 = q := by intro q; simp only [g]; split_ifs <;> rfl
    have h1 : (univ.erase j).card = m - 1 := by
      rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
    rw [← h1]
    refine card_le_card_of_injOn g ?_ (fun q _ q' _ h => by rw [← hg2 q, ← hg2 q', h])
    intro q hq
    have hqj : q ≠ j := (mem_erase.1 (mem_coe.1 hq)).1
    rw [mem_coe, SimpleGraph.mem_neighborFinset]
    simp only [g]
    split_ifs with c1 c2
    · exact Or.inr (Or.inr ⟨c1.2, c1.1, hi0⟩)
    · exact Or.inr (Or.inl ⟨c2.2, c2.1, hi1⟩)
    · exact Or.inl ⟨rfl, hqj.symm, c1, c2⟩

/-- A potential that grows by at most one along every arc bounds directed distances from below. -/
lemma potential_le {V : Type*} {D : V → V → Prop} (φ : V → ℕ)
    (h : ∀ u w, D u w → φ w ≤ φ u + 1) : ∀ (t : ℕ) (u w : V), DiWalk D t u w → φ w ≤ φ u + t
  | 0, u, w, hw => by
      have : u = w := hw
      subst this; omega
  | t + 1, u, w, ⟨x, h1, h2⟩ => by
      have := h u x h1
      have := potential_le φ h t x w h2
      omega

lemma le_diDist {V : Type*} {D : V → V → Prop} {u w : V} {t : ℕ}
    (h : ∀ s, DiWalk D s u w → t ≤ s) : (t : ℕ∞) ≤ diDist D u w :=
  le_iInf₂ fun s hs => by exact_mod_cast h s hs

/-- A directed walk leaving a set uses an arc leaving the set. -/
lemma exists_leaving {V : Type*} {D : V → V → Prop} (S : V → Prop) :
    ∀ (t : ℕ) (u w : V), DiWalk D t u w → S u → ¬ S w → ∃ a b, S a ∧ ¬ S b ∧ D a b
  | 0, u, w, hw, hu, hw' => by
      have : u = w := hw
      subst this; exact absurd hu hw'
  | t + 1, u, w, ⟨x, h1, h2⟩, hu, hw' => by
      by_cases hx : S x
      · exact exists_leaving S t x w h2 hx hw'
      · exact ⟨u, x, hu, hx, h1⟩

/-- Every orientation of the chain has diameter at least `3 k - 1`. -/
theorem le_orientedDiameter_chain (hk : 2 ≤ k) (hm : 3 ≤ m) :
    ((3 * k - 1 : ℕ) : ℕ∞) ≤ orientedDiameter (chain k m hk) := by
  refine le_iInf₂ fun D hD => ?_
  by_cases hs : ∀ u w, ∃ t, DiWalk D t u w
  swap
  · push Not at hs
    obtain ⟨u, w, h⟩ := hs
    exact (le_diDist (fun s hs => absurd hs (h s))).trans
      (le_iSup₂ (f := fun u w => diDist D u w) u w)
  let lo : Fin m := ⟨0, by omega⟩
  let hi : Fin m := ⟨m - 1, by omega⟩
  have hhi : hi.val + 1 = m := by change m - 1 + 1 = m; omega
  have ehi : ∀ x : Fin m, x.val + 1 = m → x = hi := fun x h => Fin.ext (by
    change x.val = m - 1; omega)
  have elo : ∀ x : Fin m, x.val = 0 → x = lo := fun x h => Fin.ext h
  have hedge : ∀ i i', NextBlock i i' → D (i, hi) (i', lo) ∨ D (i', lo) (i, hi) := fun i i' h =>
    (hD.1 _ _).1 (Or.inr (Or.inl ⟨hhi, rfl, h⟩))
  have hne : ∀ i i' : Fin k, NextBlock i i' → i ≠ i' := by
    rintro i i' h rfl
    rcases nextBlock_cases h with h | h <;> omega
  have uniqN : ∀ i a b : Fin k, NextBlock i a → NextBlock i b → a = b := fun i a b h h' =>
    Fin.ext (h.trans h'.symm)
  have uniqP : ∀ i a b : Fin k, NextBlock a i → NextBlock b i → a = b := by
    intro i a b h h'
    apply Fin.ext
    rcases nextBlock_cases h with h1 | h1 <;> rcases nextBlock_cases h' with h2 | h2 <;> omega
  -- consecutive joining edges point the same way
  have hstep : ∀ i0 i1 i2, NextBlock i0 i1 → NextBlock i1 i2 →
      (D (i0, hi) (i1, lo) ↔ D (i1, hi) (i2, lo)) := by
    intro i0 i1 i2 h01 h12
    constructor
    · intro h
      by_contra h'
      obtain ⟨t, ht⟩ := hs (i1, lo) (i0, lo)
      obtain ⟨⟨a1, a2⟩, ⟨b1, b2⟩, h1, h2, h3⟩ :=
        exists_leaving (fun p => p.1 = i1) t _ _ ht rfl (hne _ _ h01)
      change a1 = i1 at h1
      change ¬ b1 = i1 at h2
      subst h1
      rcases (hD.1 _ _).2 (Or.inl h3) with h4 | ⟨h4, h5, h6⟩ | ⟨h4, h5, h6⟩
      · exact h2 h4.1.symm
      · have e1 := ehi _ h4; have e2 := elo _ h5; have e3 := uniqN _ _ _ h6 h12
        simp only at e1 e2 e3
        subst e1; subst e2; subst e3
        exact h' h3
      · have e1 := ehi _ h4; have e2 := elo _ h5; have e3 := uniqP _ _ _ h6 h01
        simp only at e1 e2 e3
        subst e1; subst e2; subst e3
        exact hD.2 _ _ h h3
    · intro h
      by_contra h'
      obtain ⟨t, ht⟩ := hs (i0, lo) (i1, lo)
      obtain ⟨⟨a1, a2⟩, ⟨b1, b2⟩, h1, h2, h3⟩ :=
        exists_leaving (fun p => p.1 ≠ i1) t _ _ ht (hne _ _ h01) (fun h => h rfl)
      change a1 ≠ i1 at h1
      change ¬ b1 ≠ i1 at h2
      rw [not_not] at h2
      subst h2
      rcases (hD.1 _ _).2 (Or.inl h3) with h4 | ⟨h4, h5, h6⟩ | ⟨h4, h5, h6⟩
      · exact h1 h4.1
      · have e1 := ehi _ h4; have e2 := elo _ h5; have e3 := uniqP _ _ _ h6 h01
        simp only at e1 e2 e3
        subst e1; subst e2; subst e3
        exact h' h3
      · have e1 := ehi _ h4; have e2 := elo _ h5; have e3 := uniqN _ _ _ h6 h12
        simp only at e1 e2 e3
        subst e1; subst e2; subst e3
        exact hD.2 _ _ h h3
  let F : Fin k → Prop := fun i => ∀ i', NextBlock i i' → D (i, hi) (i', lo)
  have hF : ∀ i i', NextBlock i i' → (F i ↔ F i') := by
    intro i i' h
    obtain ⟨i'', h'⟩ := exists_next i'
    constructor
    · intro hf j hj
      rw [uniqN _ _ _ hj h']
      exact (hstep i i' i'' h h').1 (hf i' h)
    · intro hf j hj
      rw [uniqN _ _ _ hj h]
      exact (hstep i i' i'' h h').2 (hf i'' h')
  have hall : ∀ (t : ℕ) (ht : t < k), F ⟨t, ht⟩ ↔ F ⟨0, by omega⟩ := by
    intro t
    induction t with
    | zero => exact fun _ => Iff.rfl
    | succ t ih =>
      intro ht
      rw [← ih (by omega)]
      exact (hF ⟨t, by omega⟩ ⟨t + 1, ht⟩ (by
        change t + 1 = (t + 1) % k; rw [Nat.mod_eq_of_lt ht])).symm
  let pos : Fin m → ℕ := fun j => if j.val = 0 then 0 else if j.val + 1 = m then 2 else 1
  have plo : pos lo = 0 := by simp [pos, lo]
  have phi : pos hi = 2 := by
    have : hi.val ≠ 0 := by omega
    simp [pos, this, hhi]
  have ple : ∀ j, pos j ≤ 2 := by intro j; simp only [pos]; split_ifs <;> omega
  -- inside a block one step changes the position by at most one
  have pstep : ∀ j j' : Fin m, ¬ (j.val = 0 ∧ j'.val + 1 = m) → ¬ (j'.val = 0 ∧ j.val + 1 = m) →
      pos j' ≤ pos j + 1 ∧ pos j ≤ pos j' + 1 := by
    intro j j' h1 h2
    simp only [pos]
    split_ifs <;> omega
  let first : Fin k := ⟨0, by omega⟩
  let last : Fin k := ⟨k - 1, by omega⟩
  by_cases h0 : F first
  · have hfw : ∀ i, F i := fun i => (hall i.val i.isLt).2 h0
    let φ : Fin k × Fin m → ℕ := fun p => 3 * p.1.val + pos p.2
    have hφ : ∀ u w, D u w → φ w ≤ φ u + 1 := by
      rintro ⟨i, j⟩ ⟨i', j'⟩ h
      rcases (hD.1 _ _).2 (Or.inl h) with ⟨h1, _, h3, h4⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
      · have := pstep j j' h3 h4
        have e : i = i' := h1
        subst e
        change 3 * i.val + pos j' ≤ 3 * i.val + pos j + 1
        omega
      · have e1 := ehi _ h1; have e2 := elo _ h2
        simp only at e1 e2
        subst e1; subst e2
        change 3 * i'.val + pos lo ≤ 3 * i.val + pos hi + 1
        rw [plo, phi]
        rcases nextBlock_cases h3 with h4 | h4
        · change i'.val = i.val + 1 ∧ _ at h4; omega
        · change i'.val = 0 ∧ _ at h4; omega
      · have e1 := ehi _ h1; have e2 := elo _ h2
        simp only at e1 e2
        subst e1; subst e2
        exact absurd h (hD.2 _ _ (hfw i' i h3))
    refine le_trans (le_diDist (u := (first, lo)) (w := (last, hi)) fun s hs => ?_)
      (le_iSup₂ (f := fun u w => diDist D u w) (first, lo) (last, hi))
    have := potential_le φ hφ s _ _ hs
    change 3 * (k - 1) + pos hi ≤ 3 * 0 + pos lo + s at this
    rw [plo, phi] at this
    omega
  · have hbw : ∀ i i', NextBlock i i' → D (i', lo) (i, hi) := by
      intro i i' h
      refine (hedge i i' h).resolve_left fun h' => h0 ((hall i.val i.isLt).1 ?_)
      intro j hj
      rw [uniqN _ _ _ hj h]; exact h'
    let φ : Fin k × Fin m → ℕ := fun p => 3 * (k - 1 - p.1.val) + (2 - pos p.2)
    have hφ : ∀ u w, D u w → φ w ≤ φ u + 1 := by
      rintro ⟨i, j⟩ ⟨i', j'⟩ h
      rcases (hD.1 _ _).2 (Or.inl h) with ⟨h1, _, h3, h4⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
      · have := pstep j j' h3 h4
        have e : i = i' := h1
        subst e
        change 3 * (k - 1 - i.val) + (2 - pos j') ≤ 3 * (k - 1 - i.val) + (2 - pos j) + 1
        omega
      · have e1 := ehi _ h1; have e2 := elo _ h2
        simp only at e1 e2
        subst e1; subst e2
        exact absurd h (hD.2 _ _ (hbw i i' h3))
      · have e1 := ehi _ h1; have e2 := elo _ h2
        simp only at e1 e2
        subst e1; subst e2
        change 3 * (k - 1 - i'.val) + (2 - pos hi) ≤ 3 * (k - 1 - i.val) + (2 - pos lo) + 1
        rw [plo, phi]
        have hi1 := i.isLt
        rcases nextBlock_cases h3 with h4 | h4
        · change i.val = i'.val + 1 ∧ _ at h4; omega
        · change i.val = 0 ∧ i'.val + 1 = k at h4; omega
    refine le_trans (le_diDist (u := (last, hi)) (w := (first, lo)) fun s hs => ?_)
      (le_iSup₂ (f := fun u w => diDist D u w) (last, hi) (first, lo))
    have := potential_le φ hφ s _ _ hs
    change 3 * (k - 1 - 0) + (2 - pos lo) ≤ 3 * (k - 1 - (k - 1)) + (2 - pos hi) + s at this
    rw [plo, phi] at this
    omega

/-- **Sharpness.** For `k ≥ 2` and `m = δ + 1` large compared with `k log n`, the largest oriented
diameter of a Hamiltonian graph with `n = k m` vertices and minimum degree `m - 1` is exactly
`3 k - 1`, one less than the conjectured bound `3 n / (δ + 1) = 3 k`. -/
theorem max_orientedDiameter_eq (hk : 2 ≤ k)
    (hm : (k + 1) * (3 * Nat.log 2 (k * m) + 5) ≤ m) :
    IsGreatest {d : ℕ∞ | ∃ (G : SimpleGraph (Fin k × Fin m)) (_ : DecidableRel G.Adj),
      G.IsHamiltonian ∧ G.minDegree = m - 1 ∧ orientedDiameter G = d} ((3 * k - 1 : ℕ) : ℕ∞) := by
  have hm3 : 3 ≤ m := by
    have : 3 * 5 ≤ (k + 1) * (3 * Nat.log 2 (k * m) + 5) := Nat.mul_le_mul (by omega) (by omega)
    omega
  have hcard : Fintype.card (Fin k × Fin m) = k * m := by simp
  have hkm : 2 * 3 ≤ k * m := Nat.mul_le_mul hk hm3
  have upper : ∀ (G : SimpleGraph (Fin k × Fin m)) (_ : DecidableRel G.Adj),
      G.IsHamiltonian → G.minDegree = m - 1 → orientedDiameter G ≤ ((3 * k - 1 : ℕ) : ℕ∞) := by
    intro G _ hG hδ
    refine orientedDiameter_le_three_mul_sub_one hG (by omega) ?_
    rw [hcard, hδ, show m - 1 + 1 = m by omega]
    have : (k + 1) * m = k * m + m := by ring
    omega
  constructor
  · refine ⟨chain k m hk, Classical.decRel _, chain_isHamiltonian hk hm3,
      chain_minDegree hk hm3, ?_⟩
    exact le_antisymm (upper _ (Classical.decRel _) (chain_isHamiltonian hk hm3)
      (chain_minDegree hk hm3)) (le_orientedDiameter_chain hk hm3)
  · rintro d ⟨G, inst, hG, hδ, rfl⟩
    exact upper G inst hG hδ

end Chain

section Strong
variable {V : Type*}

/-- `v` can be reached from `u` along directed edges. -/
def Reach (D : V → V → Prop) (u v : V) : Prop := ∃ m, DiWalk D m u v

/-- `u` and `v` lie in the same strong component. -/
def Mut (D : V → V → Prop) (u v : V) : Prop := Reach D u v ∧ Reach D v u

lemma Reach.refl (D : V → V → Prop) (u : V) : Reach D u u := ⟨0, rfl⟩

lemma Reach.trans {D : V → V → Prop} {u v w : V} : Reach D u v → Reach D v w → Reach D u w :=
  fun ⟨_, h1⟩ ⟨_, h2⟩ => ⟨_, h1.append h2⟩

lemma Reach.single {D : V → V → Prop} {u v : V} (h : D u v) : Reach D u v := ⟨1, v, h, rfl⟩

lemma Mut.refl (D : V → V → Prop) (u : V) : Mut D u u := ⟨Reach.refl D u, Reach.refl D u⟩

lemma Mut.symm {D : V → V → Prop} {u v : V} (h : Mut D u v) : Mut D v u := ⟨h.2, h.1⟩

lemma Mut.trans {D : V → V → Prop} {u v w : V} (h : Mut D u v) (h' : Mut D v w) : Mut D u w :=
  ⟨h.1.trans h'.1, h'.2.trans h.2⟩

def mutSetoid (D : V → V → Prop) : Setoid V :=
  ⟨Mut D, Mut.refl D, Mut.symm, Mut.trans⟩

/-- If changing `D` on edges between different components only, components can only grow. -/
lemma reach_of_agree {D D' : V → V → Prop}
    (h : ∀ u v, Mut D u v → D u v → D' u v) :
    ∀ (m : ℕ) (u v : V), DiWalk D m u v → Reach D v u → Reach D' u v
  | 0, u, v, hw, _ => by
      have : u = v := hw
      subst this; exact Reach.refl _ _
  | m + 1, u, v, ⟨w, h1, h2⟩, hv => by
      have hwu : Reach D w u := Reach.trans ⟨m, h2⟩ hv
      exact (Reach.single (h u w ⟨Reach.single h1, hwu⟩ h1)).trans
        (reach_of_agree h m w v h2 (hv.trans (Reach.single h1)))

lemma exists_cross_edge {G : SimpleGraph V} (hG : G.Connected) {D : V → V → Prop}
    (h : ∃ u v, ¬ Mut D u v) : ∃ s v, G.Adj s v ∧ ¬ Mut D s v := by
  by_contra hc
  push Not at hc
  obtain ⟨u, v, huv⟩ := h
  obtain ⟨p⟩ := hG.preconnected u v
  apply huv
  clear huv
  induction p with
  | nil => exact Mut.refl _ _
  | cons h _ ih => exact (hc _ _ h).trans ih

/-- One ear: if `D` is not strong, then reversing at most `2 j` edges merges `j + 1 ≥ 2` strong
components into one and does not split any component. -/
lemma ear_step {G : SimpleGraph V} (hG : G.Connected) (hb : ∀ e ∈ G.edgeSet, ¬ G.IsBridge e)
    {D : V → V → Prop} (hD : IsOrientation G D) (hns : ∃ u v, ¬ Mut D u v) :
    ∃ (j : ℕ) (D' : V → V → Prop) (F : Finset (Sym2 V)) (x : Fin (j + 1) → V), 1 ≤ j ∧
      IsOrientation G D' ∧ F.card ≤ 2 * j ∧ (∀ u v, s(u, v) ∉ F → (D' u v ↔ D u v)) ∧
      (∀ u v, Mut D u v → Mut D' u v) ∧ (∀ i k, i ≠ k → ¬ Mut D (x i) (x k)) ∧
      ∀ i k, Mut D' (x i) (x k) := by
  obtain ⟨s, v, hsv, hcross⟩ := exists_cross_edge hG hns
  let st := mutSetoid D
  let e : Sym2 V := s(s, v)
  let Q : SimpleGraph (Quotient st) :=
    { Adj := fun A B => A ≠ B ∧ ∃ u w, (⟦u⟧ : Quotient st) = A ∧ (⟦w⟧ : Quotient st) = B ∧
        G.Adj u w ∧ s(u, w) ≠ e
      symm := ⟨fun A B ⟨h1, u, w, h2, h3, h4, h5⟩ =>
        ⟨h1.symm, w, u, h3, h2, h4.symm, by rwa [Sym2.eq_swap]⟩⟩
      loopless := ⟨fun _ h => h.1 rfl⟩ }
  have hmk : ∀ u w : V, (⟦u⟧ : Quotient st) = ⟦w⟧ ↔ Mut D u w := fun u w => Quotient.eq
  have hQ : ∀ u w, (G.deleteEdges {e}).Reachable u w → Q.Reachable ⟦u⟧ ⟦w⟧ := by
    rintro u w ⟨p⟩
    induction p with
    | nil => exact SimpleGraph.Reachable.refl _
    | @cons a b c h _ ih =>
      by_cases hab : (⟦a⟧ : Quotient st) = ⟦b⟧
      · rw [hab]; exact ih
      · rw [SimpleGraph.deleteEdges_adj] at h
        have : Q.Adj ⟦a⟧ ⟦b⟧ := ⟨hab, a, b, rfl, rfl, h.1, by simpa using h.2⟩
        exact this.reachable.trans ih
  have hre : (G.deleteEdges {e}).Reachable s v := by
    have := hb e hsv
    rw [SimpleGraph.isBridge_iff, not_not] at this
    exact this
  obtain ⟨p0⟩ := hQ v s hre.symm
  obtain ⟨P, hP⟩ : ∃ P : Q.Walk ⟦v⟧ ⟦s⟧, P.IsPath := ⟨p0.toPath.1, p0.toPath.2⟩
  obtain ⟨j, hj⟩ : ∃ j, j = P.length := ⟨_, rfl⟩
  let A : ℕ → Quotient st := P.getVert
  have hA0 : A 0 = ⟦v⟧ := P.getVert_zero
  have hAj : A j = ⟦s⟧ := by rw [hj]; exact P.getVert_length
  have hAinj : ∀ i ≤ j, ∀ k ≤ j, A i = A k → i = k := by
    intro i hi k hk h
    exact hP.getVert_injOn (by simpa [hj] using hi) (by simpa [hj] using hk) h
  have hj1 : 1 ≤ j := by
    by_contra h
    have h0 : j = 0 := by omega
    rw [h0, hA0] at hAj
    exact hcross ((hmk _ _).1 hAj).symm
  have hstep : ∀ i : ℕ, ∃ q : V × V, i < j → (⟦q.1⟧ : Quotient st) = A i ∧
      (⟦q.2⟧ : Quotient st) = A (i + 1) ∧ G.Adj q.1 q.2 ∧ s(q.1, q.2) ≠ e := by
    intro i
    by_cases hi : i < j
    · obtain ⟨_, u, w, h⟩ := P.adj_getVert_succ (i := i) (by omega)
      exact ⟨(u, w), fun _ => h⟩
    · exact ⟨(s, v), fun h => absurd h hi⟩
  choose q hq using hstep
  let X : ℕ → V := fun i => if i < j then (q i).1 else s
  let Y : ℕ → V := fun i => if i < j then (q i).2 else v
  have hXj : X j = s := by simp [X]
  have hYj : Y j = v := by simp [Y]
  have hXA : ∀ i ≤ j, (⟦X i⟧ : Quotient st) = A i := by
    intro i hi
    rcases Nat.lt_or_ge i j with h | h
    · simpa [X, h] using (hq i h).1
    · have : i = j := by omega
      rw [this, hXj, hAj]
  have hYA : ∀ i < j, (⟦Y i⟧ : Quotient st) = A (i + 1) := by
    intro i h
    simpa [Y, h] using (hq i h).2.1
  have hYA' : (⟦Y j⟧ : Quotient st) = A 0 := by rw [hYj, hA0]
  have hadj : ∀ i ≤ j, G.Adj (X i) (Y i) := by
    intro i hi
    rcases Nat.lt_or_ge i j with h | h
    · simpa [X, Y, h] using (hq i h).2.2.1
    · have : i = j := by omega
      rw [this, hXj, hYj]; exact hsv
  have hne : ∀ i < j, s(X i, Y i) ≠ s(X j, Y j) := by
    intro i h
    have e1 : X i = (q i).1 := by simp [X, h]
    have e2 : Y i = (q i).2 := by simp [Y, h]
    rw [hXj, hYj, e1, e2]
    exact (hq i h).2.2.2
  have hXY : ∀ i ≤ j, ¬ Mut D (X i) (Y i) := by
    intro i hi hm
    rcases Nat.lt_or_ge i j with h | h
    · have h1 := (hmk _ _).2 hm
      rw [hXA i hi, hYA i h] at h1
      have := hAinj i hi (i + 1) h h1
      omega
    · have : i = j := by omega
      rw [this, hXj, hYj] at hm
      exact hcross hm
  let F : Finset (Sym2 V) := (range (j + 1)).image (fun i => s(X i, Y i))
  have hF : ∀ i ≤ j, s(X i, Y i) ∈ F := fun i hi => mem_image_of_mem _ (mem_range.2 (by omega))
  have hFm : ∀ u w, Mut D u w → s(u, w) ∉ F := by
    intro u w hm h
    obtain ⟨i, hi, h1⟩ := mem_image.1 h
    have hi' : i ≤ j := by have := mem_range.1 hi; omega
    rcases Sym2.eq_iff.1 h1 with ⟨h2, h3⟩ | ⟨h2, h3⟩
    · exact hXY i hi' (h2 ▸ h3 ▸ hm)
    · exact hXY i hi' (h2 ▸ h3 ▸ hm.symm)
  let D' : V → V → Prop := fun u w =>
    (∃ i ≤ j, u = X i ∧ w = Y i) ∨ (s(u, w) ∉ F ∧ D u w)
  have hagree : ∀ u w, s(u, w) ∉ F → (D' u w ↔ D u w) := by
    intro u w h
    constructor
    · rintro (⟨i, hi, rfl, rfl⟩ | h')
      · exact absurd (hF i hi) h
      · exact h'.2
    · exact fun h' => Or.inr ⟨h, h'⟩
  have hmono : ∀ u w, Mut D u w → Mut D' u w := by
    have h1 : ∀ u w, Mut D u w → D u w → D' u w := fun u w hm h => Or.inr ⟨hFm u w hm, h⟩
    rintro u w ⟨⟨m, h2⟩, ⟨m', h3⟩⟩
    exact ⟨reach_of_agree h1 m u w h2 ⟨m', h3⟩, reach_of_agree h1 m' w u h3 ⟨m, h2⟩⟩
  have hor : IsOrientation G D' := by
    refine ⟨fun u w => ⟨fun h => ?_, ?_⟩, ?_⟩
    · by_cases hf : s(u, w) ∈ F
      · obtain ⟨i, hi, h1⟩ := mem_image.1 hf
        have hi' : i ≤ j := by have := mem_range.1 hi; omega
        rcases Sym2.eq_iff.1 h1 with ⟨h2, h3⟩ | ⟨h2, h3⟩
        · exact Or.inl (Or.inl ⟨i, hi', h2.symm, h3.symm⟩)
        · exact Or.inr (Or.inl ⟨i, hi', h2.symm, h3.symm⟩)
      · have hf' : s(w, u) ∉ F := by rwa [Sym2.eq_swap]
        exact ((hD.1 u w).1 h).imp (fun h' => Or.inr ⟨hf, h'⟩) (fun h' => Or.inr ⟨hf', h'⟩)
    · rintro ((⟨i, hi, rfl, rfl⟩ | h) | (⟨i, hi, rfl, rfl⟩ | h))
      · exact hadj i hi
      · exact (hD.1 u w).2 (Or.inl h.2)
      · exact (hadj i hi).symm
      · exact (hD.1 u w).2 (Or.inr h.2)
    · rintro u w (⟨i, hi, hu, hw⟩ | h) (⟨k, hk, hw', hu'⟩ | h')
      · have hs : s(X i, Y i) = s(X k, Y k) := by
          rw [← hu, ← hw, ← hw', ← hu', Sym2.eq_swap]
        rcases Nat.lt_or_ge i j with h1 | h1 <;> rcases Nat.lt_or_ge k j with h2 | h2
        · have e1 : A i = A (k + 1) := by rw [← hXA i hi, ← hYA k h2, ← hu, hu']
          have e2 : A (i + 1) = A k := by rw [← hXA k hk, ← hYA i h1, ← hw, hw']
          have := hAinj _ hi _ h2 e1
          have := hAinj _ h1 _ hk e2
          omega
        · have : k = j := by omega
          subst this
          exact hne i h1 hs
        · have : i = j := by omega
          subst this
          exact hne k h2 hs.symm
        · have h3 : i = j := by omega
          have h4 : k = j := by omega
          rw [h3] at hu
          rw [h4] at hu'
          exact (hadj j le_rfl).ne (hu.symm.trans hu')
      · exact h'.1 (by rw [hu, hw, Sym2.eq_swap]; exact hF i hi)
      · exact h.1 (by rw [hu', hw', Sym2.eq_swap]; exact hF k hk)
      · exact hD.2 u w h.2 h'.2
  have harc : ∀ i ≤ j, Reach D' (X i) (Y i) := fun i hi =>
    Reach.single (Or.inl ⟨i, hi, rfl, rfl⟩)
  have hnext : ∀ i < j, Reach D' (X i) (X (i + 1)) := by
    intro i hi
    refine (harc i hi.le).trans (hmono _ _ ((hmk _ _).1 ?_)).1
    rw [hYA i hi, hXA (i + 1) hi]
  have hback : Reach D' (X j) (X 0) := by
    refine (harc j le_rfl).trans (hmono _ _ ((hmk _ _).1 ?_)).1
    rw [hYA', hXA 0 (Nat.zero_le _)]
  have hup : ∀ i ≤ j, Reach D' (X 0) (X i) := by
    intro i
    induction i with
    | zero => exact fun _ => Reach.refl _ _
    | succ i ih => exact fun hi => (ih (by omega)).trans (hnext i hi)
  have hdown : ∀ d i, i + d = j → Reach D' (X i) (X j) := by
    intro d
    induction d with
    | zero => intro i hi; rw [show i = j by omega]; exact Reach.refl _ _
    | succ d ih => intro i hi; exact (hnext i (by omega)).trans (ih (i + 1) (by omega))
  have hall : ∀ i ≤ j, ∀ k ≤ j, Reach D' (X i) (X k) := fun i hi k hk =>
    ((hdown (j - i) i (by omega)).trans hback).trans (hup k hk)
  refine ⟨j, D', F, fun i => X i, hj1, hor, ?_, hagree, hmono, ?_, ?_⟩
  · refine card_image_le.trans ?_
    rw [card_range]; omega
  · intro i k hik hm
    have h1 := (hmk _ _).2 hm
    have hi := i.2
    have hk := k.2
    rw [hXA i (by omega), hXA k (by omega)] at h1
    exact hik (Fin.ext (hAinj _ (by omega) _ (by omega) h1))
  · intro i k
    have hi := i.2
    have hk := k.2
    exact ⟨hall _ (by omega) _ (by omega), hall _ (by omega) _ (by omega)⟩

/-- An orientation with at most `K + 1` strong components becomes strong after changing at most
`2 K` edges. -/
lemma exists_strong {G : SimpleGraph V} (hG : G.Connected)
    (hb : ∀ e ∈ G.edgeSet, ¬ G.IsBridge e) :
    ∀ (K : ℕ) (D : V → V → Prop), IsOrientation G D →
      (∀ S : Finset V, (∀ u ∈ S, ∀ v ∈ S, u ≠ v → ¬ Mut D u v) → S.card ≤ K + 1) →
      ∃ (D' : V → V → Prop) (F : Finset (Sym2 V)), IsOrientation G D' ∧ F.card ≤ 2 * K ∧
        (∀ u v, s(u, v) ∉ F → (D' u v ↔ D u v)) ∧ ∀ u v, Reach D' u v := by
  intro K
  induction K using Nat.strong_induction_on with
  | _ K ih =>
    intro D hD hS
    by_cases hns : ∃ u v, ¬ Mut D u v
    · obtain ⟨j, D1, F1, x, hj, hD1, hF1, hag, hmono, hx, hx'⟩ := ear_step hG hb hD hns
      have hxinj : Function.Injective x := by
        intro i k h
        by_contra hik
        exact hx i k hik (h ▸ Mut.refl _ _)
      have hjK : j ≤ K := by
        have := hS (univ.image x) (by
          intro u hu v hv huv
          obtain ⟨i, _, rfl⟩ := mem_image.1 hu
          obtain ⟨k, _, rfl⟩ := mem_image.1 hv
          exact hx i k (fun h => huv (h ▸ rfl)))
        rw [card_image_of_injective _ hxinj, card_univ, Fintype.card_fin] at this
        omega
      obtain ⟨D2, F2, hD2, hF2, hag2, hst⟩ := ih (K - j) (by omega) D1 hD1 (by
        intro S hSi
        have h1 : (S.filter (fun u => Mut D1 u (x 0))).card ≤ 1 := by
          rw [card_le_one]
          intro a ha b hb'
          by_contra hab
          exact hSi a (mem_filter.1 ha).1 b (mem_filter.1 hb').1 hab
            ((mem_filter.1 ha).2.trans (mem_filter.1 hb').2.symm)
        have h2 := card_filter_add_card_filter_not (s := S) (fun u => Mut D1 u (x 0))
        have hdis : Disjoint (S.filter (fun u => ¬ Mut D1 u (x 0))) (univ.image x) := by
          rw [disjoint_left]
          intro a ha ha'
          obtain ⟨i, _, rfl⟩ := mem_image.1 ha'
          exact (mem_filter.1 ha).2 (hx' i 0)
        have h3 := hS (S.filter (fun u => ¬ Mut D1 u (x 0)) ∪ univ.image x) (by
          intro u hu v hv huv hm
          rcases mem_union.1 hu with hu | hu <;> rcases mem_union.1 hv with hv | hv
          · exact hSi u (mem_filter.1 hu).1 v (mem_filter.1 hv).1 huv (hmono _ _ hm)
          · obtain ⟨k, _, rfl⟩ := mem_image.1 hv
            exact (mem_filter.1 hu).2 ((hmono _ _ hm).trans (hx' k 0))
          · obtain ⟨k, _, rfl⟩ := mem_image.1 hu
            exact (mem_filter.1 hv).2 ((hmono _ _ hm).symm.trans (hx' k 0))
          · obtain ⟨i, _, rfl⟩ := mem_image.1 hu
            obtain ⟨k, _, rfl⟩ := mem_image.1 hv
            exact hx i k (fun h => huv (h ▸ rfl)) hm)
        rw [card_union_of_disjoint hdis, card_image_of_injective _ hxinj, card_univ,
          Fintype.card_fin] at h3
        omega)
      refine ⟨D2, F1 ∪ F2, hD2, (card_union_le _ _).trans (by omega), ?_, hst⟩
      intro u v h
      rw [mem_union, not_or] at h
      exact (hag2 u v h.2).trans (hag u v h.1)
    · push Not at hns
      exact ⟨D, ∅, hD, by simp, fun _ _ _ => Iff.rfl, fun u v => (hns u v).1⟩

/-- Pairwise different strong components can be listed so that no earlier one reaches a later one. -/
lemma exists_unreachable_tuple [Fintype V] {D : V → V → Prop} (S : Finset V) {R : ℕ}
    (hR : S.card = R) (hS : ∀ u ∈ S, ∀ v ∈ S, u ≠ v → ¬ Mut D u v) :
    ∃ u : Fin R → V, Function.Injective u ∧ ∀ i j, i < j → ¬ Reach D (u i) (u j) := by
  let f : Fin R → V := fun i => ((S.equivFinOfCardEq hR).symm i).1
  have hf : Function.Injective f := fun i k h =>
    (S.equivFinOfCardEq hR).symm.injective (Subtype.ext h)
  let h : V → ℕ := fun v => (univ.filter (fun w => Reach D v w)).card
  let π := Tuple.sort (h ∘ f)
  have hmon : Monotone ((h ∘ f) ∘ π) := Tuple.monotone_sort _
  have hinj : Function.Injective (f ∘ π) := hf.comp π.injective
  refine ⟨f ∘ π, hinj, fun i j hij hr => ?_⟩
  have h1 : h (f (π i)) ≤ h (f (π j)) := hmon hij.le
  have h2 : univ.filter (fun w => Reach D (f (π j)) w)
      ⊆ univ.filter (fun w => Reach D (f (π i)) w) := by
    intro w hw
    rw [mem_filter] at hw ⊢
    exact ⟨hw.1, hr.trans hw.2⟩
  have h3 := eq_of_subset_of_card_le h2 h1
  have h4 : f (π i) ∈ univ.filter (fun w => Reach D (f (π j)) w) := by
    rw [h3]; exact mem_filter.2 ⟨mem_univ _, Reach.refl _ _⟩
  exact hS _ ((S.equivFinOfCardEq hR).symm (π i)).2 _ ((S.equivFinOfCardEq hR).symm (π j)).2
    (fun h => hij.ne (hinj h)) ⟨hr, (mem_filter.1 h4).2⟩

end Strong

section Bridgeless
variable {V : Type*} [Fintype V]

lemma exists_cover {α : Type*} [Nonempty α] (F : Finset α) {m : ℕ} (h : F.card ≤ m) :
    ∃ g : Fin m → α, ∀ x ∈ F, ∃ i, g i = x := by
  refine ⟨fun i => if hi : i.1 < F.card then (F.equivFin.symm ⟨i.1, hi⟩).1
    else Classical.arbitrary α, fun x hx => ?_⟩
  refine ⟨⟨(F.equivFin ⟨x, hx⟩).1, (F.equivFin ⟨x, hx⟩).2.trans_le h⟩, ?_⟩
  simp

/-- Deleting `f` edges lowers the degree sum of distinct vertices by at most `2 f`. -/
lemma degree_sum_deleted (G : SimpleGraph V) [DecidableRel G.Adj] {R f : ℕ} (u : Fin R → V)
    (hu : Function.Injective u) (g : Fin f → Sym2 V) :
    R * G.minDegree ≤
      ∑ i, (univ.filter (fun w => (G.deleteEdges (Set.range g)).Adj (u i) w)).card + 2 * f := by
  let B : Fin R → Finset V := fun i => univ.filter (fun w => s(u i, w) ∈ Set.range g)
  have h1 : ∀ i, G.minDegree
      ≤ (univ.filter (fun w => (G.deleteEdges (Set.range g)).Adj (u i) w)).card + (B i).card := by
    intro i
    refine (G.minDegree_le_degree (u i)).trans ?_
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    refine (card_le_card ?_).trans (card_union_le _ _)
    intro w hw
    rw [SimpleGraph.mem_neighborFinset] at hw
    by_cases h : s(u i, w) ∈ Set.range g
    · exact mem_union_right _ (mem_filter.2 ⟨mem_univ _, h⟩)
    · exact mem_union_left _ (mem_filter.2
        ⟨mem_univ _, SimpleGraph.deleteEdges_adj.2 ⟨hw, h⟩⟩)
  have h2 : ∑ i, (B i).card ≤ 2 * f := by
    rw [← card_sigma]
    have h3 : univ.sigma B ⊆ (univ : Finset (Fin f)).biUnion
        (fun k => (univ.sigma B).filter (fun p => s(u p.1, p.2) = g k)) := by
      intro p hp
      obtain ⟨k, hk⟩ := (mem_filter.1 (mem_sigma.1 hp).2).2
      exact mem_biUnion.2 ⟨k, mem_univ _, mem_filter.2 ⟨hp, hk.symm⟩⟩
    refine (card_le_card h3).trans (card_biUnion_le.trans ?_)
    calc ∑ k : Fin f, ((univ.sigma B).filter (fun p => s(u p.1, p.2) = g k)).card
        ≤ ∑ _k : Fin f, 2 := by
          refine sum_le_sum (fun k _ => ?_)
          obtain ⟨⟨x, y⟩, hxy⟩ := Sym2.mk_surjective (g k)
          rw [← hxy]
          refine (card_le_card_of_injOn (fun p => (u p.1, p.2)) (t := {(x, y), (y, x)}) ?_ ?_).trans
            card_le_two
          · intro p hp
            have := (mem_filter.1 hp).2
            rcases Sym2.eq_iff.1 this with ⟨h4, h5⟩ | ⟨h4, h5⟩ <;> simp [h4, h5]
          · rintro ⟨i, w⟩ _ ⟨i', w'⟩ _ h
            simp only [Prod.mk.injEq] at h
            obtain ⟨h4, rfl⟩ := h
            rw [hu h4]
      _ = 2 * f := by simp [mul_comm]
  calc R * G.minDegree = ∑ _i : Fin R, G.minDegree := by simp
    _ ≤ ∑ i, ((univ.filter (fun w => (G.deleteEdges (Set.range g)).Adj (u i) w)).card
          + (B i).card) := sum_le_sum (fun i _ => h1 i)
    _ ≤ _ := by rw [sum_add_distrib]; omega

variable {G : SimpleGraph V} [DecidableRel G.Adj]

/-- General criterion for bridgeless graphs. -/
theorem orientedDiameter_le_of_count_bridgeless (hG : G.Connected)
    (hb : ∀ e ∈ G.edgeSet, ¬ G.IsBridge e) {R E k : ℕ} (hR1 : 1 ≤ R)
    (hE : Fintype.card V + E + 4 * R ≤ R * (G.minDegree + 1))
    (hp : Fintype.card V ^ (5 * R) * 3 ^ E < 4 ^ E) (hR : 3 * R ≤ k + 4) :
    orientedDiameter G ≤ k := by
  have hne : Nonempty V := hG.nonempty
  let ρ := Fintype.equivFin V
  let U : Finset ((Fin R → V) × (Fin (2 * R) → Sym2 V)) :=
    univ.filter (fun p => Function.Injective p.1)
  let H : (Fin (2 * R) → Sym2 V) → SimpleGraph V := fun g => G.deleteEdges (Set.range g)
  have hsym : Fintype.card (Sym2 V) ≤ Fintype.card V ^ 2 := by
    refine (Fintype.card_le_of_surjective _ (Sym2.mk_surjective (α := V))).trans ?_
    rw [Fintype.card_prod, sq]
  have hlt : prob (fun a => ∃ p ∈ U, Far (coinOri (H p.2) ρ a) p.1) < 1 := by
    calc prob (fun a => ∃ p ∈ U, Far (coinOri (H p.2) ρ a) p.1)
        ≤ ∑ p ∈ U, prob (fun a => Far (coinOri (H p.2) ρ a) p.1) := prob_exists_le _ _
      _ ≤ ∑ _p ∈ U, ((3 : ℝ) / 4) ^ E := by
          refine sum_le_sum (fun p hp' => prob_far (H p.2) p.1 (mem_filter.1 hp').2 ?_)
          have h1 := degree_sum_deleted G p.1 (mem_filter.1 hp').2 p.2
          have h2 : R * (G.minDegree + 1) = R * G.minDegree + R := by ring
          have h3 : Fintype.card V + E ≤ ∑ i, (univ.filter
            (fun w => (G.deleteEdges (Set.range p.2)).Adj (p.1 i) w)).card + R := by omega
          convert h3
      _ = (U.card : ℝ) * (3 / 4) ^ E := by rw [sum_const, nsmul_eq_mul]
      _ ≤ ((Fintype.card V : ℝ) ^ (5 * R)) * (3 / 4) ^ E := by
          gcongr
          have : U.card ≤ Fintype.card V ^ (5 * R) := by
            refine (card_filter_le _ _).trans ?_
            rw [card_univ, Fintype.card_prod, Fintype.card_fun, Fintype.card_fun, Fintype.card_fin,
              Fintype.card_fin]
            calc Fintype.card V ^ R * Fintype.card (Sym2 V) ^ (2 * R)
                ≤ Fintype.card V ^ R * (Fintype.card V ^ 2) ^ (2 * R) := by gcongr
              _ = Fintype.card V ^ (5 * R) := by rw [← pow_mul, ← pow_add]; congr 1; ring
          exact_mod_cast this
      _ < 1 := by
          rw [div_pow, ← mul_div_assoc, div_lt_one (by positivity)]
          exact_mod_cast hp
  obtain ⟨a, ha⟩ := exists_of_prob_lt_one hlt
  have good : ∀ u : Fin R → V, Function.Injective u → ∀ g, ¬ Far (coinOri (H g) ρ a) u :=
    fun u hu g hf => ha ⟨(u, g), mem_filter.2 ⟨mem_univ _, hu⟩, hf⟩
  have hsub : ∀ g u v, coinOri (H g) ρ a u v → coinOri G ρ a u v ∧ s(u, v) ∉ Set.range g :=
    fun g u v h => ⟨⟨(SimpleGraph.deleteEdges_adj.1 h.1).1, h.2⟩,
      (SimpleGraph.deleteEdges_adj.1 h.1).2⟩
  -- few strong components
  have hcomp : ∀ S : Finset V, (∀ u ∈ S, ∀ v ∈ S, u ≠ v → ¬ Mut (coinOri G ρ a) u v) →
      S.card ≤ (R - 1) + 1 := by
    intro S hS
    by_contra hc
    obtain ⟨S', hS', hcard⟩ := exists_subset_card_eq (show R ≤ S.card by omega)
    obtain ⟨u, hu, hfar⟩ := exists_unreachable_tuple S' hcard
      (fun u hu v hv => hS u (hS' hu) v (hS' hv))
    obtain ⟨x⟩ := hne
    exact good u hu (fun _ => s(x, x)) (fun i j hij t _ hw => hfar i j hij
      ⟨t, hw.mono (fun u v h => (hsub _ u v h).1)⟩)
  obtain ⟨D', F, hD', hF, hag, hst⟩ :=
    exists_strong hG hb (R - 1) _ (isOrientation_coinOri G a) hcomp
  have hneS : Nonempty (Sym2 V) := hne.map (fun x => s(x, x))
  obtain ⟨g, hg⟩ := exists_cover F (m := 2 * R) (by omega)
  refine orientedDiameter_le hD' (fun x y => ?_)
  by_contra hc
  push Not at hc
  obtain ⟨u, hu, hbad⟩ := exists_far_tuple (hst x y) hc hR
  refine good u hu g (Far.mono (fun v w h => ?_) hbad)
  obtain ⟨h1, h2⟩ := hsub g v w h
  exact (hag v w (fun h3 => h2 (hg _ h3))).2 h1

/-- **All bridgeless graphs with `δ + 1 ≥ √(100 n (log₂ n + 1))`.** -/
theorem bridgeless_of_large_minDegree (hG : G.Connected)
    (hb : ∀ e ∈ G.edgeSet, ¬ G.IsBridge e)
    (h : 100 * Fintype.card V * (Nat.log 2 (Fintype.card V) + 1) ≤ (G.minDegree + 1) ^ 2) :
    orientedDiameter G ≤ (3 * Fintype.card V / (G.minDegree + 1) : ℕ) := by
  have hne : Nonempty V := hG.nonempty
  have hlt := G.minDegree_lt_card
  have hn := Nat.lt_pow_succ_log_self (b := 2) (by norm_num) (Fintype.card V)
  set n := Fintype.card V
  set l := Nat.log 2 n + 1 with hl
  obtain ⟨d, hd⟩ : ∃ d, d = G.minDegree + 1 := ⟨_, rfl⟩
  rw [← hd] at h ⊢
  have hdn : d ≤ n := by omega
  have hd0 : 0 < d := by omega
  have hn100 : 100 * l ≤ n := by
    have : n * (100 * l) ≤ n * n := by nlinarith
    exact Nat.le_of_mul_le_mul_left this (by omega)
  have hl3 : 3 ≤ l := by
    have a2 : 2 ≤ Nat.log 2 n := by
      rw [Nat.le_log_iff_pow_le (by norm_num) (by omega)]
      omega
    omega
  obtain ⟨k, hk⟩ : ∃ k, k = 3 * n / d := ⟨_, rfl⟩
  rw [← hk]
  have hk1 : k * d ≤ 3 * n := hk ▸ Nat.div_mul_le_self _ _
  have hk2 : 3 * n < (k + 1) * d := by
    rw [mul_comm (k + 1) d, hk]; exact Nat.lt_mul_div_succ _ hd0
  obtain ⟨R, hR1, hR2⟩ : ∃ R, 3 * R ≤ k + 4 ∧ k + 2 ≤ 3 * R :=
    ⟨(k + 4) / 3, by omega, by omega⟩
  have b1 : 3 * n + d + 1 ≤ 3 * (R * d) := by nlinarith
  have b2 : 3 * (R * d) ≤ 3 * n + 4 * d := by nlinarith
  have b3 : R * (75 * l + 24) ≤ 2 * d := by
    have : (R * (75 * l + 24)) * (3 * d) ≤ (2 * d) * (3 * d) := by
      have c1 : (R * (75 * l + 24)) * (3 * d) = 3 * (R * d) * (75 * l + 24) := by ring
      have c2 : 3 * (R * d) * (75 * l + 24) ≤ (7 * n) * (75 * l + 24) :=
        Nat.mul_le_mul_right _ (by omega)
      have c3 : (7 * n) * (75 * l + 24) ≤ n * (600 * l) := by
        have : 7 * (75 * l + 24) ≤ 600 * l := by omega
        calc (7 * n) * (75 * l + 24) = n * (7 * (75 * l + 24)) := by ring
          _ ≤ _ := Nat.mul_le_mul_left _ this
      have c4 : n * (600 * l) = 6 * (100 * n * l) := by ring
      have c5 : (2 * d) * (3 * d) = 6 * d ^ 2 := by ring
      omega
    exact Nat.le_of_mul_le_mul_right this (by omega)
  have b4 : R * (75 * l + 24) = 15 * (l * (5 * R)) + 24 * R := by ring
  obtain ⟨E, hE⟩ : ∃ E, n + E + 4 * R = R * d := ⟨R * d - n - 4 * R, by omega⟩
  exact orientedDiameter_le_of_count_bridgeless hG hb (R := R) (E := E) (by omega)
    (by rw [← hd]; exact hE.le) (count_of_log (l := l) hn (by omega) (by omega)) hR1

end Bridgeless

section Dirac
variable {V : Type*} [Fintype V]

/-- Prescribed arcs (at most one direction per edge) extend to an orientation. -/
lemma exists_extension (G : SimpleGraph V) (P : V → V → Prop) (h1 : ∀ u w, P u w → G.Adj u w)
    (h2 : ∀ u w, P u w → ¬ P w u) : ∃ D, IsOrientation G D ∧ ∀ u w, P u w → D u w := by
  let ρ := Fintype.equivFin V
  have hl : ∀ u w, G.Adj u w → ρ u < ρ w ∨ ρ w < ρ u := fun u w h =>
    lt_or_gt_of_ne (fun e => h.ne (ρ.injective e))
  refine ⟨fun u w => P u w ∨ (G.Adj u w ∧ ¬ P w u ∧ ρ u < ρ w), ⟨fun u w => ⟨fun h => ?_, ?_⟩, ?_⟩,
    fun u w h => Or.inl h⟩
  · by_cases hp : P u w
    · exact Or.inl (Or.inl hp)
    by_cases hp' : P w u
    · exact Or.inr (Or.inl hp')
    rcases hl u w h with h3 | h3
    · exact Or.inl (Or.inr ⟨h, hp', h3⟩)
    · exact Or.inr (Or.inr ⟨h.symm, hp, h3⟩)
  · rintro ((h | h) | (h | h))
    · exact h1 _ _ h
    · exact h.1
    · exact (h1 _ _ h).symm
    · exact h.1.symm
  · rintro u w (h | h) (h' | h')
    · exact h2 _ _ h h'
    · exact h'.2.1 h
    · exact h.2.1 h'
    · exact lt_asymm h.2.2 h'.2.2

variable {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Two non-adjacent vertices have two common neighbours when `n ≤ 2 δ`. -/
lemma two_common (h : Fintype.card V ≤ 2 * G.minDegree) {v w : V} (hvw : v ≠ w)
    (hn : ¬ G.Adj v w) (a : V) : ∃ b, b ≠ a ∧ G.Adj v b ∧ G.Adj w b := by
  by_contra hc
  push Not at hc
  have h1 : G.neighborFinset v ∩ G.neighborFinset w ⊆ {a} := by
    intro b hb
    rw [mem_inter, SimpleGraph.mem_neighborFinset, SimpleGraph.mem_neighborFinset] at hb
    by_contra hba
    exact hc b (by simpa using hba) hb.1 hb.2
  have h2 : G.neighborFinset v ∪ G.neighborFinset w ⊆ univ \ {v, w} := by
    intro b hb
    rw [mem_union, SimpleGraph.mem_neighborFinset, SimpleGraph.mem_neighborFinset] at hb
    rw [mem_sdiff]
    refine ⟨mem_univ _, fun hb' => ?_⟩
    rcases mem_insert.1 hb' with rfl | hb'
    · exact hb.elim (fun h => G.irrefl h) (fun h => hn h.symm)
    · rw [mem_singleton] at hb'
      subst hb'
      exact hb.elim (fun h => hn h) (fun h => G.irrefl h)
  have h3 := card_le_card h1
  have h4 := card_le_card h2
  rw [card_sdiff_of_subset (subset_univ _), card_pair hvw, card_univ] at h4
  have h5 := card_union_add_card_inter (G.neighborFinset v) (G.neighborFinset w)
  rw [SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.card_neighborFinset_eq_degree] at h5
  have h6 := G.minDegree_le_degree v
  have h7 := G.minDegree_le_degree w
  have h8 : 2 ≤ Fintype.card V := by
    have := card_le_univ ({v, w} : Finset V)
    rwa [card_pair hvw] at this
  rw [card_singleton] at h3
  omega

/-- A smallest set `A ⊆ S` that dominates `M \ A`. -/
lemma exists_min_dominating (G : SimpleGraph V) (S M : Finset V)
    (hS : ∀ x ∈ M, x ∉ S → ∃ a ∈ S, G.Adj a x) :
    ∃ A ⊆ S, (∀ x ∈ M, x ∉ A → ∃ a ∈ A, G.Adj a x) ∧
      ∀ a ∈ A, (∀ b ∈ A, ¬ G.Adj b a) ∨
        ∃ x ∈ M, x ∉ A ∧ G.Adj a x ∧ ∀ b ∈ A, G.Adj b x → b = a := by
  obtain ⟨A, hA, hmin⟩ := exists_min_image
    (S.powerset.filter (fun A => ∀ x ∈ M, x ∉ A → ∃ a ∈ A, G.Adj a x)) card
    ⟨S, mem_filter.2 ⟨mem_powerset_self S, hS⟩⟩
  obtain ⟨hAS, hAd⟩ := mem_filter.1 hA
  rw [mem_powerset] at hAS
  refine ⟨A, hAS, hAd, fun a ha => ?_⟩
  by_contra hc
  push Not at hc
  obtain ⟨⟨b, hb, hba⟩, hx⟩ := hc
  have hlt := card_erase_lt_of_mem ha
  refine absurd (hmin (A.erase a) (mem_filter.2
    ⟨mem_powerset.2 ((erase_subset _ _).trans hAS), fun x hxM hxA => ?_⟩)) (by omega)
  by_cases hxa : x = a
  · subst hxa
    exact ⟨b, mem_erase.2 ⟨hba.ne, hb⟩, hba⟩
  · have hxA' : x ∉ A := fun h => hxA (mem_erase.2 ⟨hxa, h⟩)
    obtain ⟨c, hc, hcx⟩ := hAd x hxM hxA'
    by_cases hca : c = a
    · subst hca
      obtain ⟨d, hd, hdx, hne⟩ := hx x hxM hxA' hcx
      exact ⟨d, mem_erase.2 ⟨hne, hd⟩, hdx⟩
    · exact ⟨c, mem_erase.2 ⟨hca, hc⟩, hcx⟩

omit [Fintype V] in
lemma asymm_one {u x v : V} {O I : V → Prop} {W : Finset V} (hOI : ∀ x, O x → ¬ I x) (hOv : ¬ O v)
    (hIv : ¬ I v) (hWv : v ∉ W) (hOW : ∀ x, O x → x ∉ W) (hIW : ∀ x, I x → x ∉ W)
    (h : (u = v ∧ O x) ∨ (I u ∧ x = v) ∨ (O u ∧ I x) ∨ (u ∈ W ∧ I x) ∨ (O u ∧ x ∈ W))
    (h' : (x = v ∧ O u) ∨ (I x ∧ u = v) ∨ (O x ∧ I u) ∨ (x ∈ W ∧ I u) ∨ (O x ∧ u ∈ W)) :
    False := by
  have a1 := hOI u; have a2 := hOI x; have a3 := hOW u; have a4 := hOW x
  have a5 := hIW u; have a6 := hIW x
  clear hOI hOW hIW
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
    rcases h' with ⟨h3, h4⟩ | ⟨h3, h4⟩ | ⟨h3, h4⟩ | ⟨h3, h4⟩ | ⟨h3, h4⟩ <;>
    first
    | (subst h1; contradiction)
    | (subst h2; contradiction)
    | (subst h3; contradiction)
    | (subst h4; contradiction)
    | tauto

omit [Fintype V] in
lemma asymm_two {u x v : V} {f : V → V} {B : V → Prop} {A W W0 W1 : Finset V}
    (hBA : ∀ x, B x → x ∉ A) (hvA : v ∉ A) (hBv : ¬ B v) (hWv : v ∉ W) (hAW : ∀ x, x ∈ A → x ∉ W)
    (hBW : ∀ x, B x → x ∉ W) (hW0 : ∀ x ∈ W0, x ∈ W) (hW1 : ∀ x ∈ W1, x ∈ W)
    (hW10 : ∀ x ∈ W1, x ∉ W0)
    (h : (u = v ∧ x ∈ A) ∨ (B u ∧ x = v) ∨ (u ∈ A ∧ B x) ∨ (u ∈ W ∧ B x) ∨
      (u ∈ A ∧ x ∈ W ∧ f x ≠ u) ∨ (u ∈ W ∧ x ∈ A ∧ f u = x) ∨ (u ∈ W0 ∧ x ∈ W1))
    (h' : (x = v ∧ u ∈ A) ∨ (B x ∧ u = v) ∨ (x ∈ A ∧ B u) ∨ (x ∈ W ∧ B u) ∨
      (x ∈ A ∧ u ∈ W ∧ f u ≠ x) ∨ (x ∈ W ∧ u ∈ A ∧ f x = u) ∨ (x ∈ W0 ∧ u ∈ W1)) :
    False := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2, h5⟩ | ⟨h1, h2, h5⟩ |
      ⟨h1, h2⟩ <;>
    rcases h' with ⟨h3, h4⟩ | ⟨h3, h4⟩ | ⟨h3, h4⟩ | ⟨h3, h4⟩ | ⟨h3, h4, h6⟩ | ⟨h3, h4, h6⟩ |
      ⟨h3, h4⟩ <;> grind

/-- Case 1: two neighbours of `v` have no neighbour in `N(v)`. -/
lemma dirac_case_one
    {v : V} {N W T : Finset V} (hδ2 : 2 ≤ G.minDegree)
    (hN : ∀ x, x ∈ N ↔ G.Adj v x) (hW : ∀ x, x ∈ W ↔ x ≠ v ∧ ¬ G.Adj v x)
    (hcase : ∀ x, x = v ∨ x ∈ N ∨ x ∈ W)
    (hTd : ∀ a, a ∈ T ↔ a ∈ N ∧ ∀ b ∈ N, ¬ G.Adj a b)
    (hT : ∀ t ∈ T, (∀ w ∈ W, G.Adj t w) ∧ W.card + 1 = G.minDegree)
    (hT2 : ∃ t1 ∈ T, ∃ t2 ∈ T, t1 ≠ t2) : orientedDiameter G ≤ (5 : ℕ) := by
  obtain ⟨t1, ht1, t2, ht2, h12⟩ := hT2
  obtain ⟨w0, hw0⟩ : W.Nonempty := card_pos.1 (by have := (hT t1 ht1).2; omega)
  obtain ⟨A, hA, hAd, hAm⟩ := exists_min_dominating G (N \ T) (N \ T) (fun x h h' => absurd h h')
  have hAB : ∀ a ∈ A, ∃ b ∈ N \ T, b ∉ A ∧ G.Adj a b := by
    intro a ha
    rcases hAm a ha with h | ⟨x, hx, hxA, hax, _⟩
    · obtain ⟨haN, haT⟩ := mem_sdiff.1 (hA ha)
      have : ∃ b ∈ N, G.Adj a b := by
        by_contra hc
        push Not at hc
        exact haT ((hTd a).2 ⟨haN, hc⟩)
      obtain ⟨b, hb, hab⟩ := this
      refine ⟨b, mem_sdiff.2 ⟨hb, fun hbT => ((hTd b).1 hbT).2 a haN hab.symm⟩,
        fun hbA => h b hbA hab.symm, hab⟩
    · exact ⟨x, hx, hxA, hax⟩
  let O : V → Prop := fun x => x ∈ A ∨ (x ∈ T ∧ x ≠ t2)
  let I : V → Prop := fun x => (x ∈ N \ T ∧ x ∉ A) ∨ x = t2
  have hON : ∀ x, O x → x ∈ N := by
    rintro x (h | h)
    · exact (mem_sdiff.1 (hA h)).1
    · exact ((hTd x).1 h.1).1
  have hIN : ∀ x, I x → x ∈ N := by
    rintro x (h | h)
    · exact (mem_sdiff.1 h.1).1
    · exact h ▸ ((hTd t2).1 ht2).1
  have hOI : ∀ x, O x → ¬ I x := by
    rintro x (h | h) (h' | h')
    · exact h'.2 h
    · exact (mem_sdiff.1 (hA h)).2 (h' ▸ ht2)
    · exact (mem_sdiff.1 h'.1).2 h.1
    · exact h.2 h'
  have hNv : ∀ x ∈ N, x ≠ v := fun x hx h => G.irrefl (h ▸ (hN x).1 hx)
  have hNW : ∀ x ∈ N, x ∉ W := fun x hx h => ((hW x).1 h).2 ((hN x).1 hx)
  have hWv : ∀ x ∈ W, x ≠ v := fun x hx => ((hW x).1 hx).1
  obtain ⟨D, hD, hP⟩ := exists_extension G (fun u x => G.Adj u x ∧
      ((u = v ∧ O x) ∨ (I u ∧ x = v) ∨ (O u ∧ I x) ∨ (u ∈ W ∧ I x) ∨ (O u ∧ x ∈ W)))
    (fun _ _ h => h.1) (by
      rintro u x ⟨_, h⟩ ⟨_, h'⟩
      exact asymm_one hOI (fun h => hNv v (hON v h) rfl) (fun h => hNv v (hIN v h) rfl)
        (fun h => hWv v h rfl) (fun x h => hNW x (hON x h)) (fun x h => hNW x (hIN x h)) h h')
  have ht1O : O t1 := Or.inr ⟨ht1, h12⟩
  have ht2I : I t2 := Or.inr rfl
  have vO : ∀ x, O x → D v x := fun x h => hP _ _ ⟨(hN x).1 (hON x h), Or.inl ⟨rfl, h⟩⟩
  have Iv : ∀ x, I x → D x v := fun x h =>
    hP _ _ ⟨((hN x).1 (hIN x h)).symm, Or.inr (Or.inl ⟨h, rfl⟩)⟩
  have OI : ∀ x y, O x → I y → G.Adj x y → D x y := fun x y h h' ha =>
    hP _ _ ⟨ha, Or.inr (Or.inr (Or.inl ⟨h, h'⟩))⟩
  have WI : ∀ x y, x ∈ W → I y → G.Adj x y → D x y := fun x y h h' ha =>
    hP _ _ ⟨ha, Or.inr (Or.inr (Or.inr (Or.inl ⟨h, h'⟩)))⟩
  have OW : ∀ x y, O x → y ∈ W → G.Adj x y → D x y := fun x y h h' ha =>
    hP _ _ ⟨ha, Or.inr (Or.inr (Or.inr (Or.inr ⟨h, h'⟩)))⟩
  have w2 : ∀ w ∈ W, D w t2 := fun w hw => WI w t2 hw ht2I ((hT t2 ht2).1 w hw).symm
  have fromT : ∀ t, t ∈ T → t ≠ t2 → DiWalk D 2 t t2 := fun t ht hne =>
    ⟨w0, OW t w0 (Or.inr ⟨ht, hne⟩) hw0 ((hT t ht).1 w0 hw0), t2, w2 w0 hw0, rfl⟩
  -- distances to and from the root
  have toRoot : ∀ x, (∃ m ≤ 2, DiWalk D m x v) ∨ (x ∈ T ∧ x ≠ t2) := by
    intro x
    by_cases hx2 : x = t2
    · subst hx2; exact Or.inl ⟨1, by norm_num, v, Iv _ ht2I, rfl⟩
    rcases hcase x with rfl | h | h
    · exact Or.inl ⟨0, by norm_num, rfl⟩
    · by_cases hxT : x ∈ T
      · exact Or.inr ⟨hxT, hx2⟩
      · by_cases hxA : x ∈ A
        · obtain ⟨b, hb, hbA, hxb⟩ := hAB x hxA
          exact Or.inl ⟨2, le_rfl, b, OI x b (Or.inl hxA) (Or.inl ⟨hb, hbA⟩) hxb, v,
            Iv b (Or.inl ⟨hb, hbA⟩), rfl⟩
        · exact Or.inl ⟨1, by norm_num, v, Iv x (Or.inl ⟨mem_sdiff.2 ⟨h, hxT⟩, hxA⟩), rfl⟩
    · exact Or.inl ⟨2, le_rfl, t2, w2 x h, v, Iv _ ht2I, rfl⟩
  have fromRoot : ∀ x, (∃ m ≤ 2, DiWalk D m v x) ∨ x = t2 := by
    intro x
    by_cases hx2 : x = t2
    · exact Or.inr hx2
    left
    rcases hcase x with rfl | h | h
    · exact ⟨0, by norm_num, rfl⟩
    · by_cases hxT : x ∈ T
      · exact ⟨1, by norm_num, x, vO x (Or.inr ⟨hxT, hx2⟩), rfl⟩
      · by_cases hxA : x ∈ A
        · exact ⟨1, by norm_num, x, vO x (Or.inl hxA), rfl⟩
        · obtain ⟨a, ha, hax⟩ := hAd x (mem_sdiff.2 ⟨h, hxT⟩) hxA
          exact ⟨2, le_rfl, a, vO a (Or.inl ha), x,
            OI a x (Or.inl ha) (Or.inl ⟨mem_sdiff.2 ⟨h, hxT⟩, hxA⟩) hax, rfl⟩
    · exact ⟨2, le_rfl, t1, vO _ ht1O, x, OW t1 x ht1O h ((hT t1 ht1).1 x h), rfl⟩
  have v3 : DiWalk D 3 v t2 := ⟨t1, vO _ ht1O, fromT t1 ht1 h12⟩
  refine orientedDiameter_le hD (fun x y => ?_)
  rcases toRoot x with ⟨m, hm, h1⟩ | ⟨hx, hx2⟩
  · rcases fromRoot y with ⟨m', hm', h2⟩ | rfl
    · exact ⟨m + m', by omega, h1.append h2⟩
    · exact ⟨m + 3, by omega, h1.append v3⟩
  · rcases fromRoot y with ⟨m', hm', h2⟩ | rfl
    · have h1 : DiWalk D 3 x v := (fromT x hx hx2).append (b := 1) ⟨v, Iv _ ht2I, rfl⟩
      exact ⟨3 + m', by omega, h1.append h2⟩
    · exact ⟨2, by norm_num, fromT x hx hx2⟩
/-- Case 2: at most one neighbour of `v` has no neighbour in `N(v)`. -/
lemma dirac_case_two (hd : Fintype.card V ≤ 2 * G.minDegree)
    {v : V} {N W T : Finset V} (hδ2 : 2 ≤ G.minDegree)
    (hN : ∀ x, x ∈ N ↔ G.Adj v x) (hW : ∀ x, x ∈ W ↔ x ≠ v ∧ ¬ G.Adj v x)
    (hcase : ∀ x, x = v ∨ x ∈ N ∨ x ∈ W)
    (hcard : N.card + W.card + 1 = Fintype.card V) (hNd : G.minDegree ≤ N.card)
    (hTd : ∀ a, a ∈ T ↔ a ∈ N ∧ ∀ b ∈ N, ¬ G.Adj a b)
    (hT : ∀ t ∈ T, (∀ w ∈ W, G.Adj t w) ∧ W.card + 1 = G.minDegree)
    (hT2 : ¬ ∃ t1 ∈ T, ∃ t2 ∈ T, t1 ≠ t2) : orientedDiameter G ≤ (5 : ℕ) := by
  have hT1 : T.card ≤ 1 := by
    rw [card_le_one]
    intro a ha b hb
    by_contra hab
    exact hT2 ⟨a, ha, b, hb, hab⟩
  have hcom : ∀ x ∈ W, ∀ a, ∃ b, b ≠ a ∧ b ∈ N ∧ G.Adj x b := by
    intro x hx a
    obtain ⟨b, h1, h2, h4⟩ := two_common hd ((hW x).1 hx).1.symm ((hW x).1 hx).2 a
    exact ⟨b, h1, (hN b).2 h2, h4⟩
  obtain ⟨A, hA, hAd, hAm⟩ := exists_min_dominating G N (N ∪ W) (fun x hx hx' => by
    rcases mem_union.1 hx with h | h
    · exact absurd h hx'
    · obtain ⟨b, _, h1, h2⟩ := hcom x h x
      exact ⟨b, h1, h2.symm⟩)
  let B : V → Prop := fun x => x ∈ N ∧ x ∉ A
  -- `HB x`: `x` has a neighbour in `B`
  let HB : V → Prop := fun x => ∃ b, B b ∧ G.Adj x b
  let W1 : Finset V := W.filter HB
  let W0 : Finset V := W.filter (fun x => ¬ HB x)
  have hW01 : W1.card + W0.card = W.card := card_filter_add_card_filter_not _
  have hpriv : ∀ a ∈ A, a ∉ T → ¬ HB a → ∃ x ∈ W1, G.Adj a x ∧ ∀ b ∈ A, G.Adj b x → b = a := by
    intro a ha haT haB
    rcases hAm a ha with h | ⟨x, hx, hxA, hax, hu⟩
    · exfalso
      apply haT
      refine (hTd a).2 ⟨hA ha, fun b hb hab => ?_⟩
      by_cases hbA : b ∈ A
      · exact h b hbA hab.symm
      · exact haB ⟨b, ⟨hb, hbA⟩, hab⟩
    · rcases mem_union.1 hx with h | h
      · exact absurd ⟨x, ⟨h, hxA⟩, hax⟩ haB
      · refine ⟨x, mem_filter.2 ⟨h, ?_⟩, hax, hu⟩
        obtain ⟨b, hba, hbN, hxb⟩ := hcom x h a
        exact ⟨b, ⟨hbN, fun hbA => hba (hu b hbA hxb.symm)⟩, hxb⟩
  -- every vertex of `A` gets to `B` in two steps
  have goodA : ∀ a ∈ A, HB a ∨ ∃ x ∈ W1, G.Adj a x := by
    intro a ha
    by_contra hc
    push Not at hc
    obtain ⟨hc1, hc2⟩ := hc
    by_cases haT : a ∈ T
    · obtain ⟨h1, h2⟩ := hT a haT
      have hW1 : ∀ x ∈ W, ¬ HB x := fun x hx hx' => hc2 x (mem_filter.2 ⟨hx, hx'⟩) (h1 x hx)
      have hNc : N.card ≤ G.minDegree := by omega
      by_cases hB : ∃ b, B b
      · obtain ⟨b, hb⟩ := hB
        have hab : a ≠ b := fun h => hb.2 (h ▸ ha)
        have h4 : G.neighborFinset b ⊆ insert v ((N.erase b).erase a) := by
          intro x hx
          rw [SimpleGraph.mem_neighborFinset] at hx
          rcases hcase x with h | h | h
          · exact h ▸ mem_insert_self _ _
          · refine mem_insert_of_mem (mem_erase.2 ⟨?_, mem_erase.2 ⟨hx.ne', h⟩⟩)
            rintro rfl
            exact ((hTd x).1 haT).2 b hb.1 hx.symm
          · exact absurd ⟨b, hb, hx.symm⟩ (hW1 x h)
        have h5 := card_le_card h4
        have h6 := card_insert_le v ((N.erase b).erase a)
        rw [card_erase_of_mem (mem_erase.2 ⟨hab, hA ha⟩), card_erase_of_mem hb.1] at h6
        rw [SimpleGraph.card_neighborFinset_eq_degree] at h5
        have h7 := G.minDegree_le_degree b
        omega
      · obtain ⟨a2, ha2, hne⟩ := exists_mem_ne (show 1 < N.card by omega) a
        have ha2A : a2 ∈ A := by
          by_contra h
          exact hB ⟨a2, ha2, h⟩
        have ha2T : a2 ∉ T := fun h => hT2 ⟨a2, h, a, haT, hne⟩
        obtain ⟨x, hx, _⟩ := hpriv a2 ha2A ha2T (fun ⟨b, hb, _⟩ => hB ⟨b, hb⟩)
        exact hW1 x (mem_filter.1 hx).1 (mem_filter.1 hx).2
    · obtain ⟨x, hx, hax, _⟩ := hpriv a ha haT hc1
      exact hc2 x hx hax
  -- so does every vertex of `W`
  have goodW : ∀ w ∈ W0, (∃ x ∈ W1, G.Adj w x) ∨ ∃ a ∈ A, G.Adj w a ∧ HB a := by
    intro w hw
    by_contra hc
    push Not at hc
    obtain ⟨hc1, hc2⟩ := hc
    obtain ⟨hwW, hwB⟩ := mem_filter.1 hw
    let A' : Finset V := A.filter (fun a => a ∉ T ∧ ¬ HB a)
    have hch : ∀ a, ∃ x, a ∈ A' → x ∈ W1 ∧ ∀ b ∈ A, G.Adj b x → b = a := by
      intro a
      by_cases ha : a ∈ A'
      · obtain ⟨h1, h2, h4⟩ := mem_filter.1 ha
        obtain ⟨x, hx, _, hu⟩ := hpriv a h1 h2 h4
        exact ⟨x, fun _ => ⟨hx, hu⟩⟩
      · exact ⟨a, fun h => absurd h ha⟩
    choose φ hφ using hch
    have hadjφ : ∀ a ∈ A', G.Adj a (φ a) := by
      intro a ha
      obtain ⟨h1, h2⟩ := hφ a ha
      have hxW := (mem_filter.1 h1).1
      obtain ⟨b, hb, hbx⟩ := hAd (φ a) (mem_union_right _ hxW)
        (fun h => ((hW _).1 hxW).2 ((hN _).1 (hA h)))
      rw [← h2 b hb hbx]
      rw [h2 b hb hbx]
      exact h2 b hb hbx ▸ hbx
    have hA'c : A'.card ≤ W1.card := by
      refine card_le_card_of_injOn φ (fun a ha => (hφ a ha).1) ?_
      intro a ha b hb hab
      have hb' : G.Adj b (φ a) := by rw [hab]; exact hadjφ b hb
      exact ((hφ a ha).2 b (mem_filter.1 hb).1 hb').symm
    have hsub : G.neighborFinset w ⊆ A' ∪ T ∪ W0.erase w := by
      intro x hx
      rw [SimpleGraph.mem_neighborFinset] at hx
      rcases hcase x with rfl | h | h
      · exact absurd hx.symm ((hW w).1 hwW).2
      · have hxA : x ∈ A := by
          by_contra hxA
          exact hwB ⟨x, ⟨h, hxA⟩, hx⟩
        by_cases hxT : x ∈ T
        · exact mem_union_left _ (mem_union_right _ hxT)
        · exact mem_union_left _ (mem_union_left _
            (mem_filter.2 ⟨hxA, hxT, hc2 x hxA hx⟩))
      · refine mem_union_right _ (mem_erase.2 ⟨hx.ne', mem_filter.2 ⟨h, fun hx' => ?_⟩⟩)
        exact hc1 x (mem_filter.2 ⟨h, hx'⟩) hx
    have h1 := card_le_card hsub
    have h2 := card_union_le (A' ∪ T) (W0.erase w)
    have h4 := card_union_le A' T
    have h5 := card_erase_of_mem hw
    have h6 := card_pos.2 ⟨w, hw⟩
    rw [SimpleGraph.card_neighborFinset_eq_degree] at h1
    have h7 := G.minDegree_le_degree w
    omega
  have hf : ∀ w, ∃ y, (w ∈ W0 ∧ ¬ (∃ x ∈ W1, G.Adj w x) → y ∈ A ∧ G.Adj w y ∧ HB y) ∧
      (¬ (w ∈ W0 ∧ ¬ (∃ x ∈ W1, G.Adj w x)) → y = v) := by
    intro w
    by_cases h : w ∈ W0 ∧ ¬ (∃ x ∈ W1, G.Adj w x)
    · obtain ⟨a, h1, h2⟩ := (goodW w h.1).resolve_left h.2
      exact ⟨a, fun _ => ⟨h1, h2⟩, fun h' => absurd h h'⟩
    · exact ⟨v, fun h' => absurd h' h, fun _ => rfl⟩
  choose f hf1 hf2 using hf
  have hvA : v ∉ A := fun h => G.irrefl ((hN v).1 (hA h))
  have hBN : ∀ x, B x → x ∈ N := fun x h => h.1
  have hBA : ∀ x, B x → x ∉ A := fun x h => h.2
  have hNv : ∀ x ∈ N, x ≠ v := fun x hx h => G.irrefl (h ▸ (hN x).1 hx)
  have hNW : ∀ x ∈ N, x ∉ W := fun x hx h => ((hW x).1 h).2 ((hN x).1 hx)
  have hWv : ∀ x ∈ W, x ≠ v := fun x hx => ((hW x).1 hx).1
  have hW0W : ∀ x ∈ W0, x ∈ W := fun x hx => (mem_filter.1 hx).1
  have hW1W : ∀ x ∈ W1, x ∈ W := fun x hx => (mem_filter.1 hx).1
  have hW10 : ∀ x ∈ W1, x ∉ W0 := fun x hx h => (mem_filter.1 h).2 (mem_filter.1 hx).2
  obtain ⟨D, hD, hP⟩ := exists_extension G (fun u x => G.Adj u x ∧
      ((u = v ∧ x ∈ A) ∨ (B u ∧ x = v) ∨ (u ∈ A ∧ B x) ∨ (u ∈ W ∧ B x) ∨
        (u ∈ A ∧ x ∈ W ∧ f x ≠ u) ∨ (u ∈ W ∧ x ∈ A ∧ f u = x) ∨ (u ∈ W0 ∧ x ∈ W1)))
    (fun _ _ h => h.1) (by
      rintro u x ⟨_, h⟩ ⟨_, h'⟩
      exact asymm_two hBA hvA (fun h => hNv v (hBN v h) rfl) (fun h => hWv v h rfl)
        (fun x h => hNW x (hA h)) (fun x h => hNW x (hBN x h)) hW0W hW1W hW10 h h')
  have vA : ∀ x ∈ A, D v x := fun x h => hP _ _ ⟨(hN x).1 (hA h), Or.inl ⟨rfl, h⟩⟩
  have Bv : ∀ x, B x → D x v := fun x h =>
    hP _ _ ⟨((hN x).1 h.1).symm, Or.inr (Or.inl ⟨h, rfl⟩)⟩
  have hbA : ∀ x ∈ A, HB x → DiWalk D 2 x v := fun x h ⟨b, hb, hxb⟩ =>
    ⟨b, hP _ _ ⟨hxb, Or.inr (Or.inr (Or.inl ⟨h, hb⟩))⟩, v, Bv b hb, rfl⟩
  have hbW : ∀ x ∈ W1, DiWalk D 2 x v := by
    intro x h
    obtain ⟨hxW, b, hb, hxb⟩ := mem_filter.1 h
    exact ⟨b, hP _ _ ⟨hxb, Or.inr (Or.inr (Or.inr (Or.inl ⟨hxW, hb⟩)))⟩, v, Bv b hb, rfl⟩
  have toRoot : ∀ x, ∃ m ≤ 3, DiWalk D m x v := by
    intro x
    rcases hcase x with rfl | h | h
    · exact ⟨0, by norm_num, rfl⟩
    · by_cases hxA : x ∈ A
      · rcases goodA x hxA with h1 | ⟨y, hy, hxy⟩
        · exact ⟨2, by norm_num, hbA x hxA h1⟩
        · refine ⟨3, le_rfl, y, hP _ _ ⟨hxy, ?_⟩, hbW y hy⟩
          refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hxA, hW1W y hy, ?_⟩))))
          rw [hf2 y (fun h => hW10 y hy h.1)]
          rintro rfl
          exact hvA hxA
      · exact ⟨1, by norm_num, v, Bv x ⟨h, hxA⟩, rfl⟩
    · by_cases hx1 : HB x
      · exact ⟨2, by norm_num, hbW x (mem_filter.2 ⟨h, hx1⟩)⟩
      · have hx0 : x ∈ W0 := mem_filter.2 ⟨h, hx1⟩
        by_cases hy : ∃ y ∈ W1, G.Adj x y
        · obtain ⟨y, hy, hxy⟩ := hy
          exact ⟨3, le_rfl, y, hP _ _ ⟨hxy,
              Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hx0, hy⟩)))))⟩, hbW y hy⟩
        · obtain ⟨h1, h2, h4⟩ := hf1 x ⟨hx0, hy⟩
          exact ⟨3, le_rfl, f x, hP _ _ ⟨h2,
              Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h, h1, rfl⟩)))))⟩, hbA _ h1 h4⟩
  have fromRoot : ∀ x, ∃ m ≤ 2, DiWalk D m v x := by
    intro x
    rcases hcase x with rfl | h | h
    · exact ⟨0, by norm_num, rfl⟩
    · by_cases hxA : x ∈ A
      · exact ⟨1, by norm_num, x, vA x hxA, rfl⟩
      · obtain ⟨a, ha, hax⟩ := hAd x (mem_union_left _ h) hxA
        exact ⟨2, le_rfl, a, vA a ha, x,
          hP _ _ ⟨hax, Or.inr (Or.inr (Or.inl ⟨ha, h, hxA⟩))⟩, rfl⟩
    · have : ∃ a ∈ A, G.Adj a x ∧ f x ≠ a := by
        by_cases hx0 : x ∈ W0 ∧ ¬ (∃ y ∈ W1, G.Adj x y)
        · obtain ⟨b, hb, hbN, hxb⟩ := hcom x h (f x)
          refine ⟨b, ?_, hxb.symm, hb.symm⟩
          by_contra hbA
          exact (mem_filter.1 hx0.1).2 ⟨b, ⟨hbN, hbA⟩, hxb⟩
        · obtain ⟨a, ha, hax⟩ := hAd x (mem_union_right _ h) (fun h' => hNW x (hA h') h)
          refine ⟨a, ha, hax, ?_⟩
          rw [hf2 x hx0]
          rintro rfl
          exact hvA ha
      obtain ⟨a, ha, hax, hfa⟩ := this
      exact ⟨2, le_rfl, a, vA a ha, x, hP _ _ ⟨hax,
        Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨ha, h, hfa⟩))))⟩, rfl⟩
  refine orientedDiameter_le hD (fun x y => ?_)
  obtain ⟨m, hm, h1⟩ := toRoot x
  obtain ⟨m', hm', h2⟩ := fromRoot y
  exact ⟨m + m', by omega, h1.append h2⟩

/-- **Dirac range.** Every graph on `n ≥ 3` vertices with minimum degree at least `n / 2` has
oriented diameter at most `5`. -/
theorem orientedDiameter_le_five (h3 : 3 ≤ Fintype.card V)
    (hd : Fintype.card V ≤ 2 * G.minDegree) : orientedDiameter G ≤ (5 : ℕ) := by
  have hne : Nonempty V := Fintype.card_pos_iff.1 (by omega)
  obtain ⟨v⟩ := hne
  have hδ2 : 2 ≤ G.minDegree := by omega
  let N : Finset V := G.neighborFinset v
  let W : Finset V := univ.filter (fun w => w ≠ v ∧ ¬ G.Adj v w)
  have hN : ∀ x, x ∈ N ↔ G.Adj v x := fun x => SimpleGraph.mem_neighborFinset _ _ _
  have hW : ∀ x, x ∈ W ↔ x ≠ v ∧ ¬ G.Adj v x := fun x => by simp [W]
  have hcase : ∀ x, x = v ∨ x ∈ N ∨ x ∈ W := by
    intro x
    rw [hN, hW]
    tauto
  have hcard : N.card + W.card + 1 = Fintype.card V := by
    have e1 : Disjoint N W := by
      rw [disjoint_left]
      intro x h1 h2
      exact ((hW x).1 h2).2 ((hN x).1 h1)
    have e2 : (univ : Finset V) = insert v (N ∪ W) := by
      ext x
      simp only [mem_univ, mem_insert, mem_union, true_iff]
      exact hcase x
    have e3 : v ∉ N ∪ W := by
      rw [mem_union, hN, hW]
      rintro (h | h)
      · exact G.irrefl h
      · exact h.1 rfl
    rw [← card_univ, e2, card_insert_of_notMem e3, card_union_of_disjoint e1]
  have hNd : G.minDegree ≤ N.card := by
    rw [SimpleGraph.card_neighborFinset_eq_degree]; exact G.minDegree_le_degree v
  let T : Finset V := N.filter (fun a => ∀ b ∈ N, ¬ G.Adj a b)
  -- a vertex of `T` is adjacent to all of `W`
  have hT : ∀ t ∈ T, (∀ w ∈ W, G.Adj t w) ∧ W.card + 1 = G.minDegree := by
    intro t ht
    obtain ⟨ht1, ht2⟩ := mem_filter.1 ht
    have h1 : G.neighborFinset t ⊆ insert v W := by
      intro x hx
      rw [SimpleGraph.mem_neighborFinset] at hx
      rcases hcase x with h | h | h
      · exact h ▸ mem_insert_self _ _
      · exact absurd hx (ht2 x h)
      · exact mem_insert_of_mem h
    have hvW : v ∉ W := fun h => ((hW v).1 h).1 rfl
    have h2 := card_le_card h1
    rw [card_insert_of_notMem hvW, SimpleGraph.card_neighborFinset_eq_degree] at h2
    have h4 := G.minDegree_le_degree t
    have h5 : G.neighborFinset t = insert v W := by
      refine eq_of_subset_of_card_le h1 ?_
      rw [card_insert_of_notMem hvW, SimpleGraph.card_neighborFinset_eq_degree]
      omega
    refine ⟨fun w hw => ?_, by omega⟩
    have : w ∈ G.neighborFinset t := by rw [h5]; exact mem_insert_of_mem hw
    exact (SimpleGraph.mem_neighborFinset _ _ _).1 this
  by_cases hT2 : ∃ t1 ∈ T, ∃ t2 ∈ T, t1 ≠ t2
  · exact dirac_case_one hδ2 hN hW hcase (fun a => mem_filter) hT hT2
  · exact dirac_case_two hd hδ2 hN hW hcase hcard hNd (fun a => mem_filter) hT hT2

end Dirac

section DiracFour
variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- If `n ≤ 2 ^ (2 δ - n)`, then the oriented diameter is at most `4`. -/
theorem orientedDiameter_le_four (hd : Fintype.card V ≤ 2 * G.minDegree)
    (hp : Fintype.card V ≤ 2 ^ (2 * G.minDegree - Fintype.card V)) :
    orientedDiameter G ≤ (4 : ℕ) := by
  rcases isEmpty_or_nonempty V with hV | ⟨⟨v⟩⟩
  · obtain ⟨D, hD, _⟩ := exists_extension G (fun _ _ => False) (fun _ _ h => h.elim)
      (fun _ _ h => h.elim)
    exact orientedDiameter_le hD (fun x => hV.elim x)
  have hn0 : 0 < Fintype.card V := Fintype.card_pos_iff.2 ⟨v⟩
  let S : V → Finset V := fun x => univ.filter (fun u => G.Adj v u ∧ (u = x ∨ G.Adj x u))
  have hS : ∀ x, x ≠ v → 2 * G.minDegree - Fintype.card V + 1 ≤ (S x).card := by
    intro x hx
    have h1 : (insert x (G.neighborFinset x)).erase v ∪ G.neighborFinset v ⊆ univ.erase v := by
      intro u hu
      refine mem_erase.2 ⟨?_, mem_univ _⟩
      rintro rfl
      rcases mem_union.1 hu with h | h
      · exact (mem_erase.1 h).1 rfl
      · exact G.irrefl ((SimpleGraph.mem_neighborFinset _ _ _).1 h)
    have h2 : (insert x (G.neighborFinset x)).erase v ∩ G.neighborFinset v ⊆ S x := by
      intro u hu
      obtain ⟨h3, h4⟩ := mem_inter.1 hu
      refine mem_filter.2 ⟨mem_univ _, (SimpleGraph.mem_neighborFinset _ _ _).1 h4, ?_⟩
      rcases mem_insert.1 (mem_erase.1 h3).2 with h | h
      · exact Or.inl h
      · exact Or.inr ((SimpleGraph.mem_neighborFinset _ _ _).1 h)
    have h3 := card_le_card h1
    have h4 := card_le_card h2
    have h5 := card_union_add_card_inter ((insert x (G.neighborFinset x)).erase v)
      (G.neighborFinset v)
    have h6 : (insert x (G.neighborFinset x)).card = G.degree x + 1 := by
      rw [card_insert_of_notMem (by simp), SimpleGraph.card_neighborFinset_eq_degree]
    have h7 : (insert x (G.neighborFinset x)).card - 1
        ≤ ((insert x (G.neighborFinset x)).erase v).card := pred_card_le_card_erase
    rw [card_erase_of_mem (mem_univ _), card_univ] at h3
    rw [SimpleGraph.card_neighborFinset_eq_degree] at h5
    have h8 := G.minDegree_le_degree x
    have h9 := G.minDegree_le_degree v
    omega
  have hmono : ∀ (b : Bool) (x : V), x ≠ v → prob (fun a : V → Bool => ∀ u ∈ S x, a u = b)
      ≤ (1 / 2) ^ (2 * G.minDegree - Fintype.card V + 1) := by
    intro b x hx
    refine (prob_forall_le (S x) (fun u => {u}) (fun u a => a u = b) (fun _ => 1 / 2) ?_ ?_
      (fun u _ => (prob_single u b).le)).trans ?_
    · intro u _ a a' h h'; rw [← h _ rfl]; exact h'
    · intro u _ w _ huw; rw [Set.disjoint_singleton]; exact huw
    · rw [prod_const]
      exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (hS x hx)
  have hlt : prob (fun a : V → Bool => ∃ x ∈ univ.erase v,
      (∀ u ∈ S x, a u = true) ∨ (∀ u ∈ S x, a u = false)) < 1 := by
    set M := 2 * G.minDegree - Fintype.card V
    calc _ ≤ ∑ x ∈ univ.erase v, prob (fun a : V → Bool =>
            (∀ u ∈ S x, a u = true) ∨ (∀ u ∈ S x, a u = false)) := prob_exists_le _ _
      _ ≤ ∑ _x ∈ univ.erase v, ((1 : ℝ) / 2) ^ M := by
          refine sum_le_sum (fun x hx => (prob_or_le _ _).trans ?_)
          have h1 := hmono true x (mem_erase.1 hx).1
          have h2 := hmono false x (mem_erase.1 hx).1
          rw [pow_succ] at h1 h2
          linarith
      _ = ((Fintype.card V - 1 : ℕ) : ℝ) * (1 / 2) ^ M := by
          rw [sum_const, nsmul_eq_mul, card_erase_of_mem (mem_univ _), card_univ]
      _ < 1 := by
          rw [div_pow, one_pow, mul_one_div, div_lt_one (by positivity)]
          exact_mod_cast (show Fintype.card V - 1 < 2 ^ M by omega)
  obtain ⟨a, ha⟩ := exists_of_prob_lt_one hlt
  push Not at ha
  let O : V → Prop := fun x => G.Adj v x ∧ a x = true
  let I : V → Prop := fun x => G.Adj v x ∧ a x = false
  let W : Finset V := univ.filter (fun w => w ≠ v ∧ ¬ G.Adj v w)
  have hW : ∀ x, x ∈ W ↔ x ≠ v ∧ ¬ G.Adj v x := fun x => by simp [W]
  have hcase : ∀ x, x = v ∨ O x ∨ I x ∨ x ∈ W := by
    intro x
    rw [hW]
    by_cases h1 : x = v
    · exact Or.inl h1
    by_cases h2 : G.Adj v x
    · cases h3 : a x
      · exact Or.inr (Or.inr (Or.inl ⟨h2, h3⟩))
      · exact Or.inr (Or.inl ⟨h2, h3⟩)
    · exact Or.inr (Or.inr (Or.inr ⟨h1, h2⟩))
  have toI : ∀ x, x ≠ v → ¬ I x → ∃ b, I b ∧ G.Adj x b := by
    intro x hx hxI
    obtain ⟨u, hu, h1⟩ := (ha x (mem_erase.2 ⟨hx, mem_univ _⟩)).1
    obtain ⟨_, h2, h3⟩ := mem_filter.1 hu
    have h4 : I u := ⟨h2, by simpa using h1⟩
    exact ⟨u, h4, h3.resolve_left (fun h => hxI (h ▸ h4))⟩
  have toO : ∀ x, x ≠ v → ¬ O x → ∃ b, O b ∧ G.Adj x b := by
    intro x hx hxO
    obtain ⟨u, hu, h1⟩ := (ha x (mem_erase.2 ⟨hx, mem_univ _⟩)).2
    obtain ⟨_, h2, h3⟩ := mem_filter.1 hu
    have h4 : O u := ⟨h2, by simpa using h1⟩
    exact ⟨u, h4, h3.resolve_left (fun h => hxO (h ▸ h4))⟩
  have hOI : ∀ x, O x → ¬ I x := fun x h h' => by
    have := h.2.symm.trans h'.2
    exact absurd this (by decide)
  obtain ⟨D, hD, hP⟩ := exists_extension G (fun u x => G.Adj u x ∧
      ((u = v ∧ O x) ∨ (I u ∧ x = v) ∨ (O u ∧ I x) ∨ (u ∈ W ∧ I x) ∨ (O u ∧ x ∈ W)))
    (fun _ _ h => h.1) (by
      rintro u x ⟨_, h⟩ ⟨_, h'⟩
      exact asymm_one hOI (fun h => G.irrefl h.1) (fun h => G.irrefl h.1)
        (fun h => ((hW v).1 h).1 rfl) (fun x h h' => ((hW x).1 h').2 h.1)
        (fun x h h' => ((hW x).1 h').2 h.1) h h')
  have toRoot : ∀ x, ∃ m ≤ 2, DiWalk D m x v := by
    intro x
    by_cases hx : x = v
    · exact ⟨0, by norm_num, hx⟩
    by_cases hxI : I x
    · exact ⟨1, by norm_num, v, hP _ _ ⟨hxI.1.symm, Or.inr (Or.inl ⟨hxI, rfl⟩)⟩, rfl⟩
    obtain ⟨b, hb, hxb⟩ := toI x hx hxI
    refine ⟨2, le_rfl, b, hP _ _ ⟨hxb, ?_⟩, v,
      hP _ _ ⟨hb.1.symm, Or.inr (Or.inl ⟨hb, rfl⟩)⟩, rfl⟩
    rcases hcase x with h | h | h | h
    · exact absurd h hx
    · exact Or.inr (Or.inr (Or.inl ⟨h, hb⟩))
    · exact absurd h hxI
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h, hb⟩)))
  have fromRoot : ∀ x, ∃ m ≤ 2, DiWalk D m v x := by
    intro x
    by_cases hx : x = v
    · exact ⟨0, by norm_num, hx.symm⟩
    by_cases hxO : O x
    · exact ⟨1, by norm_num, x, hP _ _ ⟨hxO.1, Or.inl ⟨rfl, hxO⟩⟩, rfl⟩
    obtain ⟨b, hb, hxb⟩ := toO x hx hxO
    refine ⟨2, le_rfl, b, hP _ _ ⟨hb.1, Or.inl ⟨rfl, hb⟩⟩, x, hP _ _ ⟨hxb.symm, ?_⟩, rfl⟩
    rcases hcase x with h | h | h | h
    · exact absurd h hx
    · exact absurd h hxO
    · exact Or.inr (Or.inr (Or.inl ⟨hb, h⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨hb, h⟩)))
  refine orientedDiameter_le hD (fun x y => ?_)
  obtain ⟨m, hm, h1⟩ := toRoot x
  obtain ⟨m', hm', h2⟩ := fromRoot y
  exact ⟨m + m', by omega, h1.append h2⟩

end DiracFour

section DiracConjecture
variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- The conjecture for all `n` in the band `n / 2 ≤ δ`, `δ + 1 ≤ 3 n / 5`. -/
theorem conjecture_of_dirac_band (h3 : 3 ≤ Fintype.card V)
    (hd : Fintype.card V ≤ 2 * G.minDegree)
    (hd' : 5 * (G.minDegree + 1) ≤ 3 * Fintype.card V) :
    orientedDiameter G ≤ (3 * Fintype.card V / (G.minDegree + 1) : ℕ) := by
  refine (orientedDiameter_le_five h3 hd).trans ?_
  exact_mod_cast (Nat.le_div_iff_mul_le (Nat.succ_pos _)).2 hd'

lemma five_le_two_pow (j : ℕ) : 5 * j + 58 ≤ 2 ^ (j + 9) := by
  induction j with
  | zero => norm_num
  | succ j ih => rw [show j + 1 + 9 = j + 9 + 1 by omega, pow_succ]; omega

lemma sq_mul_three_pow_lt (j : ℕ) : (2 * j + 55) ^ 2 * 3 ^ (j + 28) < 4 ^ (j + 28) := by
  induction j with
  | zero => norm_num
  | succ j ih =>
    have h1 : 3 * (2 * (j + 1) + 55) ^ 2 ≤ 4 * (2 * j + 55) ^ 2 := by
      have h : 4 * (2 * j + 55) ^ 2
          = 3 * (2 * (j + 1) + 55) ^ 2 + (4 * j ^ 2 + 196 * j + 2353) := by ring
      rw [h]; exact Nat.le_add_right _ _
    calc (2 * (j + 1) + 55) ^ 2 * 3 ^ (j + 1 + 28)
        = 3 * (2 * (j + 1) + 55) ^ 2 * 3 ^ (j + 28) := by
          rw [show j + 1 + 28 = j + 28 + 1 by omega, pow_succ]; ring
      _ ≤ 4 * (2 * j + 55) ^ 2 * 3 ^ (j + 28) := Nat.mul_le_mul_right _ h1
      _ = 4 * ((2 * j + 55) ^ 2 * 3 ^ (j + 28)) := by ring
      _ < 4 * 4 ^ (j + 28) := by omega
      _ = 4 ^ (j + 1 + 28) := by rw [show j + 1 + 28 = j + 28 + 1 by omega, pow_succ]; ring

/-- Two steps suffice in very dense graphs: directing every edge by a coin works as soon as
`n² (3/4)^E < 1`, where `E = 2 δ + 2 - n`. -/
theorem orientedDiameter_le_two_of_count {E : ℕ} (hE : Fintype.card V + E ≤ 2 * G.minDegree + 2)
    (hp : Fintype.card V ^ 2 * 3 ^ E < 4 ^ E) : orientedDiameter G ≤ (2 : ℕ) := by
  let ρ := Fintype.equivFin V
  let U : Finset (Fin 2 → V) := univ.filter (fun u => Function.Injective u)
  have hdeg : ∀ u : Fin 2 → V, Fintype.card V + E
      ≤ ∑ i, (univ.filter (fun w => G.Adj (u i) w)).card + 2 := by
    intro u
    have h : ∀ x, G.minDegree ≤ (univ.filter (fun w => G.Adj x w)).card := by
      intro x
      refine (G.minDegree_le_degree x).trans ?_
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      exact card_le_card (fun w hw => mem_filter.2
        ⟨mem_univ _, (SimpleGraph.mem_neighborFinset _ _ _).1 hw⟩)
    have h2 : 2 * G.minDegree ≤ ∑ i, (univ.filter (fun w => G.Adj (u i) w)).card := by
      calc 2 * G.minDegree = ∑ _i : Fin 2, G.minDegree := by simp
        _ ≤ _ := sum_le_sum (fun i _ => h (u i))
    omega
  have hlt : prob (fun a => ∃ u ∈ U, Far (coinOri G ρ a) u) < 1 := by
    calc prob (fun a => ∃ u ∈ U, Far (coinOri G ρ a) u)
        ≤ ∑ u ∈ U, prob (fun a => Far (coinOri G ρ a) u) := prob_exists_le _ _
      _ ≤ ∑ _u ∈ U, ((3 : ℝ) / 4) ^ E :=
          sum_le_sum (fun u hu => prob_far (ρ := ρ) G u (mem_filter.1 hu).2 (by convert hdeg u))
      _ = (U.card : ℝ) * (3 / 4) ^ E := by rw [sum_const, nsmul_eq_mul]
      _ ≤ ((Fintype.card V : ℝ) ^ 2) * (3 / 4) ^ E := by
          gcongr
          have : U.card ≤ Fintype.card V ^ 2 := by
            refine (card_filter_le _ _).trans ?_
            rw [card_univ]; simp
          exact_mod_cast this
      _ < 1 := by
          rw [div_pow, ← mul_div_assoc, div_lt_one (by positivity)]
          exact_mod_cast hp
  obtain ⟨a, ha⟩ := exists_of_prob_lt_one hlt
  refine orientedDiameter_le (isOrientation_coinOri (ρ := ρ) G a) (fun x y => ?_)
  by_contra hc
  push Not at hc
  have hxy : x ≠ y := fun h => hc 0 (by omega) h
  refine ha ⟨fun i => if i = 0 then x else y, mem_filter.2 ⟨mem_univ _, ?_⟩, ?_⟩
  · intro i j hij
    by_cases hi : i = 0 <;> by_cases hj : j = 0
    · rw [hi, hj]
    · exact absurd (by simpa [hi, hj] using hij) hxy
    · exact absurd (by simpa [hi, hj] using hij.symm) hxy
    · omega
  · intro i j hij t ht
    have hi : i = 0 := by omega
    have hj : j ≠ 0 := by omega
    simpa [hi, hj] using hc t (by omega)

/-- **Dirac range.** The bound of the conjecture for all graphs with `δ ≥ n / 2` on at least `54`
vertices. No Hamilton cycle has to be assumed. (By Dirac's theorem there always is one here.) -/
theorem conjecture_of_dirac (h54 : 54 ≤ Fintype.card V)
    (hd : Fintype.card V ≤ 2 * G.minDegree) :
    orientedDiameter G ≤ (3 * Fintype.card V / (G.minDegree + 1) : ℕ) := by
  have hne : Nonempty V := Fintype.card_pos_iff.1 (by omega)
  rcases Nat.lt_or_ge (3 * Fintype.card V) (5 * (G.minDegree + 1)) with h | h
  swap
  · exact conjecture_of_dirac_band (by omega) hd h
  rcases Nat.lt_or_ge (3 * Fintype.card V) (4 * (G.minDegree + 1)) with h' | h'
  · -- two steps
    have hlt := G.minDegree_lt_card
    have hk : 2 ≤ 3 * Fintype.card V / (G.minDegree + 1) :=
      (Nat.le_div_iff_mul_le (Nat.succ_pos _)).2 (by omega)
    obtain ⟨j, hj⟩ : ∃ j, Fintype.card V = 2 * j + 54 ∨ Fintype.card V = 2 * j + 55 :=
      ⟨(Fintype.card V - 54) / 2, by omega⟩
    refine (orientedDiameter_le_two_of_count (E := j + 28) (by omega) ?_).trans
      (by exact_mod_cast hk)
    refine lt_of_le_of_lt ?_ (sq_mul_three_pow_lt j)
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) 2)
  · -- four steps
    refine (orientedDiameter_le_four hd ?_).trans ?_
    · obtain ⟨j, hj1, hj2⟩ : ∃ j, Fintype.card V ≤ 5 * j + 58 ∧ 5 * j + 54 ≤ Fintype.card V :=
        ⟨(Fintype.card V - 54) / 5, by omega, by omega⟩
      exact hj1.trans ((five_le_two_pow j).trans (Nat.pow_le_pow_right (by norm_num) (by omega)))
    · exact_mod_cast (Nat.le_div_iff_mul_le (Nat.succ_pos _)).2 h'

end DiracConjecture

#print axioms orientedDiameter_le_three_mul_sub_one
#print axioms conjecture_of_large_minDegree
#print axioms conjecture_of_dense
#print axioms max_orientedDiameter_eq
#print axioms bridgeless_of_large_minDegree
#print axioms orientedDiameter_le_five
#print axioms orientedDiameter_le_four
#print axioms orientedDiameter_le_two_of_count
#print axioms conjecture_of_dirac_band
#print axioms conjecture_of_dirac
end NightN02a
