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
# Random restrictions for the oriented diameter conjecture
Chang, Dankelmann, Mafunda and Zhang, arXiv 2612.40225, Section 6.
The headline theorem `hamiltonian_log_free` proves od(G) ≤ ⌊3n/(δ+1)⌋ for
simple Hamiltonian graphs with (δ+1)² ≥ 512n. The general case remains open here.

Direct the cycle cyclically and orient chords by independent coins. A second,
independent mask reveals some of the coins. For fixed endpoints select the
first visible walk of a specified length in a fixed order. A shortest walk
which is first before masking stays first whenever all its edges are visible.
Many edge-disjoint shortcuts can be packed away from this walk. A positive
fraction of masks preserving the walk leave enough of the shortcuts hidden.
Conversely, for any fixed mask, the first visible walk is determined entirely
by the revealed bits, and its hidden shortcuts must all fail independently.
This gives an exponential cost in the walk length without a factor log n.

Finite-coin and basic graph lemmas and the fallback for log₂ n < 25 are
adapted from NightN02a. The new argument is in sections Restriction, Packing,
Paths and the final Results section.
-/
namespace D30OD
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

/-- The union bound for finitely many events. -/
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


end Hamiltonian


section Restriction
variable {X : Type*} [Fintype X]

lemma prob_compl (P : (X → Bool) → Prop) :
    prob (fun a => ¬ P a) = 1 - prob P := by
  rw [prob_eq, prob_eq P, eq_sub_iff_add_eq, ← add_div, ← Nat.cast_add, add_comm,
    card_filter_add_card_filter_not, card_univ, div_self (ne_of_gt card_pos')]

/-- All the entries of the coin vector on S have prescribed values. -/
def Fixes (S : Finset X) (b a : X → Bool) : Prop := ∀ x ∈ S, a x = b x

lemma prob_fixes (S : Finset X) (b : X → Bool) :
    prob (Fixes S b) = (1/2 : ℝ) ^ S.card := by
  induction S using Finset.induction_on with
  | empty => rw [show Fixes (∅ : Finset X) b = fun _ => True by funext a; simp [Fixes], prob_true]; simp
  | insert x S hx ih =>
    rw [card_insert_of_notMem hx, pow_succ, mul_comm, ← ih, ← prob_single (X := X) x (b x)]
    rw [← prob_and (T := {x})]
    · congr 1; funext a; simp [Fixes]
    · intro a c h h'; exact (h x rfl).symm.trans h'
    · intro a c h h' y hy
      exact (h y (by simp; exact fun e => hx (e ▸ hy))).symm.trans (h' y hy)

lemma prob_sum {I : Type*} [Fintype I] (A : I → (X → Bool) → Prop) :
    ∑ i, prob (A i) = (∑ a : X → Bool, ((univ.filter (fun i => A i a)).card : ℝ)) /
      (Fintype.card (X → Bool) : ℝ) := by
  simp only [prob, div_eq_mul_inv, ← sum_mul, card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  rw [sum_comm]

lemma prob_split {I : Type*} [Fintype I] (A : I → (X → Bool) → Prop)
    (h : ∀ a i j, A i a → A j a → i = j) : ∑ i, prob (A i) ≤ 1 := by
  rw [prob_sum, div_le_iff₀ card_pos', one_mul]
  calc
    _ ≤ ∑ _a : X → Bool, (1 : ℝ) := by
      refine sum_le_sum (fun a _ => ?_)
      have h1 : (univ.filter (fun i => A i a)).card ≤ 1 :=
        card_le_one.2 fun i hi j hj => h a i j (mem_filter.1 hi).2 (mem_filter.1 hj).2
      exact_mod_cast h1
    _ = _ := by simp

/-- Indices of tests whose two coins are both hidden by the mask. -/
noncomputable def hidden {m : ℕ} (T : Fin m → Finset X) (b : X → Bool) : Finset (Fin m) :=
  univ.filter (fun i => Fixes (T i) (fun _ => false) b)

lemma many_hidden {t : ℕ} (ht : 0 < t) (T : Fin (5*t) → Finset X) (hT : ∀ i, (T i).card ≤ 2) :
    1/20 ≤ prob (fun b => t ≤ (hidden T b).card) := by
  let A := fun i => Fixes (T i) (fun _ => false)
  let U := univ.filter (fun b => t ≤ (hidden T b).card)
  have h1 : (t : ℝ) * (5/4) ≤ ∑ i, prob (A i) := by
    calc
      _ = ∑ _i : Fin (5*t), ((1/2 : ℝ)^2) := by simp; ring
      _ ≤ _ := sum_le_sum fun i _ => by
        unfold A; rw [prob_fixes]; exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (hT i)
  rw [prob_sum, le_div_iff₀ card_pos'] at h1
  have h2 : ∑ b : X → Bool, ((hidden T b).card : ℝ) ≤
      (Fintype.card (X → Bool) : ℝ) * t + U.card * (5 * (t : ℝ)) := by
    calc
      _ ≤ ∑ b : X → Bool, ((t : ℝ) + if t ≤ (hidden T b).card then 5 * (t : ℝ) else 0) := by
        refine sum_le_sum (fun b _ => ?_)
        split
        · have h3 : (hidden T b).card ≤ 5*t := by simpa using card_le_univ (hidden T b)
          exact_mod_cast (show (hidden T b).card ≤ t + 5*t by omega)
        · rename_i h3
          rw [add_zero]; exact_mod_cast (le_of_not_ge h3)
      _ = _ := by rw [sum_add_distrib, ← sum_filter]; simp [U]
  rw [prob_eq, le_div_iff₀ card_pos']
  change _ ≤ (U.card : ℝ)
  change _ ≤ ∑ b : X → Bool, ((hidden T b).card : ℝ) at h1
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < t by exact_mod_cast ht)
  linarith

lemma prob_good_mask {L t : ℕ} (ht : 0 < t) (S : Finset X) (hS : S.card ≤ L)
    (T : Fin (5*t) → Finset X) (hT : ∀ i, (T i).card ≤ 2)
    (hd : ∀ i, Disjoint S (T i)) :
    (1/2 : ℝ)^L * (1/20) ≤ prob (fun b => Fixes S (fun _ => true) b ∧ t ≤ (hidden T b).card) := by
  rw [prob_and (T := (S : Set X))]
  · rw [prob_fixes]
    exact mul_le_mul (pow_le_pow_of_le_one (by norm_num) (by norm_num) hS)
      (many_hidden ht T hT) (by norm_num) (by positivity)
  · intro a b h ha x hx; exact (h x hx).symm.trans (ha x hx)
  · intro a b h ha
    refine le_trans ha (card_le_card ?_)
    intro i hi
    refine mem_filter.2 ⟨mem_univ _, fun x hx => ?_⟩
    exact (h x (fun hs => disjoint_left.1 (hd i) hs hx)).symm.trans ((mem_filter.1 hi).2 x hx)



/-- A finite search with one certificate per candidate. A candidate can only be
bad if all its disjoint two-coin tests fail. -/
lemma restriction_bound {I : Type*} [Fintype I] {L t : ℕ} (ht : 0 < t)
    (S : I → Finset X) (hS : ∀ i, (S i).card ≤ L)
    (A : I → (X → Bool) → Prop) (hA : ∀ i, DepOn (S i) (A i))
    (T : I → Fin (5*t) → Finset X) (c : I → Fin (5*t) → X → Bool)
    (hT : ∀ i j, (T i j).card ≤ 2)
    (hd : ∀ i j, Disjoint (S i) (T i j))
    (hdis : ∀ i j k, j ≠ k → Disjoint (T i j) (T i k))
    (B : (X → Bool) → Prop)
    (hB : ∀ a, B a → (∃ i, A i a) ∧ (∀ i, A i a → ∀ j, ¬ Fixes (T i j) (c i j) a)) :
    prob B * ((1/2 : ℝ)^L * (1/20)) ≤ (3/4 : ℝ)^t := by
  let r := Fintype.equivFin I
  let first := fun (b : X → Bool) (i : I) (a : X → Bool) =>
    Fixes (S i) (fun _ => true) b ∧ A i a ∧
      ∀ j, Fixes (S j) (fun _ => true) b → A j a → r i ≤ r j
  let W := fun b i a => first b i a ∧ t ≤ (hidden (T i) b).card ∧ B a
  have upper : ∀ b, prob (fun a => ∃ i ∈ univ, W b i a) ≤ (3/4 : ℝ)^t := by
    intro b
    refine (prob_exists_le _ _).trans ?_
    have hs := prob_split (first b) (fun a i j hi hj => r.injective
      (le_antisymm (hi.2.2 j hj.1 hj.2.1) (hj.2.2 i hi.1 hi.2.1)))
    refine le_trans (b := ∑ i, prob (first b i) * (3/4 : ℝ)^t) ?_
      (by rw [← sum_mul]; exact mul_le_of_le_one_left (by positivity) hs)
    refine sum_le_sum (fun i _ => ?_)
    let F := fun j a => ¬ Fixes (T i j) (c i j) a
    let K := hidden (T i) b
    by_cases hk : t ≤ K.card
    · have hp : prob (fun a => ∀ j ∈ K, F j a) ≤ (3/4 : ℝ)^t := by
        refine (prob_forall_le K (fun j => (T i j : Set X)) F (fun _ => 3/4) ?_ ?_ ?_).trans ?_
        · intro j _ a a' h ha hc
          exact ha fun x hx => (h x hx).trans (hc x hx)
        · intro j _ k _ hjk; exact Finset.disjoint_coe.2 (hdis i j k hjk)
        · intro j _
          unfold F
          rw [prob_compl, prob_fixes]
          have := pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num) (hT i j)
          linarith
        · rw [prod_const]; exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hk
      refine le_trans (b := prob (fun a => first b i a ∧ ∀ j ∈ K, F j a))
        (prob_mono fun a ha => ⟨ha.1, fun j _ => (hB a ha.2.2).2 i ha.1.2.1 j⟩) ?_
      rw [prob_and (T := {x | b x = true})]
      · exact mul_le_mul_of_nonneg_left hp (prob_nonneg _)
      · intro a a' h ha
        refine ⟨ha.1, hA i a a' (fun x hx => h x (ha.1 x hx)) ha.2.1, fun j hj aj => ?_⟩
        exact ha.2.2 j hj (hA j a' a (fun x hx => (h x (hj x hx)).symm) aj)
      · intro a a' h ha j hj hc
        refine ha j hj (fun x hx => (h x ?_).trans (hc x hx))
        have hb := (mem_filter.1 hj).2 x hx
        exact fun (he : b x = true) => Bool.false_ne_true (hb.symm.trans he)
    · have e : W b i = fun _ => False := by
        funext a; exact propext ⟨fun ha => hk ha.2.1, False.elim⟩
      rw [e, prob_eq]; simp; exact mul_nonneg (prob_nonneg _) (by positivity)
  let E := fun b a => ∃ i ∈ univ, W b i a
  let q := (1/2 : ℝ)^L * (1/20)
  have lower : ∀ a, (if B a then q else 0) ≤ prob (fun b => E b a) := by
    intro a
    split
    · rename_i ha
      obtain ⟨i, hi, hm⟩ := exists_min_image (univ.filter (fun j => A j a)) r
        (by obtain ⟨j,hj⟩ := (hB a ha).1; exact ⟨j, mem_filter.2 ⟨mem_univ _, hj⟩⟩)
      refine (prob_good_mask ht (S i) (hS i) (T i) (hT i) (hd i)).trans
        (prob_mono fun b hb => ⟨i, mem_univ _, ⟨hb.1, (mem_filter.1 hi).2,
          fun j _ hj => hm j (mem_filter.2 ⟨mem_univ _, hj⟩)⟩, hb.2, ha⟩)
    · exact prob_nonneg _
  have exchange : ∑ a, prob (fun b => E b a) = ∑ b, prob (E b) := by
    rw [prob_sum, prob_sum]
    simp only [card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
    rw [sum_comm]
  have bound := (sum_le_sum (s := univ) (fun a _ => lower a)).trans
    (exchange.le.trans (sum_le_sum (fun b _ => upper b)))
  rw [← sum_filter, sum_const, sum_const, card_univ, nsmul_eq_mul, nsmul_eq_mul] at bound
  rw [prob_eq, div_mul_eq_mul_div, div_le_iff₀ card_pos', mul_comm ((3/4:ℝ)^t)]
  exact bound

end Restriction


section Packing
variable {V : Type*} [Fintype V]

lemma degree_sum_deleted (G : SimpleGraph V) {R : ℕ} (u : Fin R → V)
    (hu : Function.Injective u) (B₀ : Finset (Sym2 V)) :
    (∑ i, (univ.filter (fun w => G.Adj (u i) w)).card) ≤
      ∑ i, (univ.filter (fun w => G.Adj (u i) w ∧ s(u i,w) ∉ B₀)).card + 2 * B₀.card := by
  let B : Fin R → Finset V := fun i => univ.filter (fun w => s(u i, w) ∈ B₀)
  have h1 : ∀ i, (univ.filter (fun w => G.Adj (u i) w)).card
      ≤ (univ.filter (fun w => G.Adj (u i) w ∧ s(u i,w) ∉ B₀)).card + (B i).card := by
    intro i
    refine (card_le_card ?_).trans (card_union_le _ _)
    intro w hw
    by_cases h : s(u i, w) ∈ B₀
    · exact mem_union_right _ (mem_filter.2 ⟨mem_univ _, h⟩)
    · exact mem_union_left _ (mem_filter.2 ⟨mem_univ _, (mem_filter.1 hw).2, h⟩)
  have h2 : ∑ i, (B i).card ≤ 2 * B₀.card := by
    rw [← card_sigma]
    have h3 : univ.sigma B ⊆ B₀.biUnion
        (fun k => (univ.sigma B).filter (fun p => s(u p.1, p.2) = k)) := by
      intro p hp
      have hk := (mem_filter.1 (mem_sigma.1 hp).2).2
      exact mem_biUnion.2 ⟨_, hk, mem_filter.2 ⟨hp, rfl⟩⟩
    refine (card_le_card h3).trans (card_biUnion_le.trans ?_)
    calc ∑ k ∈ B₀, ((univ.sigma B).filter (fun p => s(u p.1, p.2) = k)).card
        ≤ ∑ _k ∈ B₀, 2 := by
          refine sum_le_sum (fun k _ => ?_)
          obtain ⟨⟨x, y⟩, hxy⟩ := Sym2.mk_surjective k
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
      _ = 2 * B₀.card := by simp [mul_comm]
  exact (sum_le_sum (fun i _ => h1 i)).trans (by rw [sum_add_distrib]; omega)

/-- A collection of independently testable two-edge shortcuts, avoiding a prescribed edge set. -/
lemma pack {R m n : ℕ} (H : SimpleGraph V) (ρ : V ≃ Fin n)
    (u : Fin R → V) (hu : Function.Injective u) (S : Finset (Sym2 V))
    (h : Fintype.card V + 2 * S.card + 4 * m ≤ ∑ i, (univ.filter (fun w => H.Adj (u i) w)).card) :
    ∃ (T : Fin m → Finset (Sym2 V)) (c : Fin m → Sym2 V → Bool),
      (∀ j, (T j).card ≤ 2) ∧ (∀ j, Disjoint S (T j)) ∧
      (∀ j k, j ≠ k → Disjoint (T j) (T k)) ∧
      ∀ a, Far (coinOri H ρ a) u → ∀ j, ¬ Fixes (T j) (c j) a := by
  induction m generalizing S with
  | zero => exact ⟨Fin.elim0, Fin.elim0, fun j => j.elim0, fun j => j.elim0, fun j => j.elim0, fun _ _ j => j.elim0⟩
  | succ m ih =>
    let W := fun i => univ.filter (fun w => H.Adj (u i) w ∧ s(u i,w) ∉ S)
    have hW : Fintype.card V < ∑ i, (W i).card := by
      have hd := degree_sum_deleted H u hu S
      unfold W; omega
    obtain ⟨i,j,hij,w,hwi,hwj⟩ : ∃ i j, i < j ∧ ∃ w, w ∈ W i ∧ w ∈ W j := by
      by_contra! hno
      have dis : Set.PairwiseDisjoint (↑(univ : Finset (Fin R))) W := by
        intro i _ j _ hn
        refine disjoint_left.2 ?_
        intro w hi hj
        rcases lt_or_gt_of_ne hn with hij | hij
        · exact hno i j hij w hi hj
        · exact hno j i hij w hj hi
      rw [← card_biUnion dis] at hW
      exact (not_lt_of_ge (card_le_univ _)) hW
    let e := s(u i,w)
    let f := s(w,u j)
    let U := ({e,f} : Finset (Sym2 V))
    let b := fun x => if x = e then decide (ρ (u i) < ρ w) else decide (ρ w < ρ (u j))
    have hne : f ≠ e := by
      intro he
      rcases Sym2.eq_iff.1 he with h' | h'
      · exact (mem_filter.1 hwi).2.1.ne h'.1.symm
      · exact hij.ne (hu h'.2.symm)
    have du : Disjoint S U := by
      refine disjoint_left.2 (fun x hx hU => ?_)
      rcases mem_insert.1 hU with rfl | hx'
      · exact (mem_filter.1 hwi).2.2 hx
      · rw [mem_singleton.1 hx', show f = s(u j,w) from Sym2.eq_swap] at hx
        exact (mem_filter.1 hwj).2.2 hx
    have hU : U.card ≤ 2 := card_le_two
    obtain ⟨T,c,hT,hd,hdis,hbad⟩ := ih (S ∪ U) (by have := card_union_le S U; omega)
    refine ⟨Fin.cons U T, Fin.cons b c, ?_, ?_, ?_, ?_⟩
    · intro k; cases k using Fin.cases with
      | zero => exact hU
      | succ k => simpa using hT k
    · intro k; cases k using Fin.cases with
      | zero => exact du
      | succ k => simpa using (disjoint_union_left.1 (hd k)).1
    · intro k l hkl
      cases k using Fin.cases <;> cases l using Fin.cases
      · exact False.elim (hkl rfl)
      · simpa using (disjoint_union_left.1 (hd _)).2
      · simpa using (disjoint_union_left.1 (hd _)).2.symm
      · simp only [Fin.cons_succ]; exact hdis _ _ (fun e' => hkl (congrArg Fin.succ e'))
    · intro a ha k
      cases k using Fin.cases with
      | zero =>
        change ¬ Fixes U b a
        intro hb
        have he : a e = decide (ρ (u i) < ρ w) := by simpa [b] using hb e (by simp [U])
        have hf : a f = decide (ρ w < ρ (u j)) := by simpa [b,hne] using hb f (by simp [U])
        exact ha i j hij 2 (by omega) ⟨w, ⟨(mem_filter.1 hwi).2.1, he⟩,
          u j, ⟨(mem_filter.1 hwj).2.1.symm, hf⟩, rfl⟩
      | succ k => simpa using hbad a ha k

end Packing


section Paths
variable {V : Type*} {L R : ℕ}

/-- The two vertices are at directed distance exactly L. -/
def Exact (D : V → V → Prop) (L : ℕ) (x y : V) : Prop :=
  DiWalk D L x y ∧ ∀ m < L, ¬ DiWalk D m x y

lemma exact_prefix {x y : V} {D : V → V → Prop} (hr : ∃ m, DiWalk D m x y)
    (hl : ∀ m < L, ¬ DiWalk D m x y) : ∃ z, Exact D L x z := by
  have hm := Nat.find_spec hr
  have hmin : ∀ t < Nat.find hr, ¬ DiWalk D t x y := fun t ht => Nat.find_min hr ht
  set m := Nat.find hr
  have hLm : L ≤ m := le_of_not_gt fun h => hl m h hm
  obtain ⟨p,h0,h1,h2⟩ := hm.seq
  refine ⟨p L, ?_, fun r hr' hw => ?_⟩
  · simpa [h0] using diWalk_of_seq h2 L 0 (by omega)
  · have hw' := diWalk_of_seq h2 (m-L) L (by omega)
    rw [Nat.add_sub_of_le hLm,h1] at hw'
    exact hmin _ (by omega) (hw.append hw')

lemma far_of_exact {x y : V} {D : V → V → Prop} (h : Exact D L x y)
    (p : ℕ → V) (h0 : p 0 = x) (h1 : p L = y) (h2 : ∀ i < L, D (p i) (p (i+1)))
    (hR : 3 * R ≤ L + 3) :
    Function.Injective (fun i : Fin R => p (3*i.val)) ∧ Far D (fun i : Fin R => p (3*i.val)) := by
  have far : Far D (fun i : Fin R => p (3*i.val)) := by
    intro i j hij t ht hw
    have hij' : (i : ℕ) < j := hij
    have hj := j.2
    have w1 := diWalk_of_seq h2 (3 * i) 0 (by omega)
    have w3 := diWalk_of_seq h2 (L - 3 * j) (3 * j) (by omega)
    rw [show 0 + 3 * (i : ℕ) = 3 * i by omega, h0] at w1
    rw [show 3 * (j : ℕ) + (L - 3 * j) = L by omega, h1] at w3
    exact h.2 _ (by omega) ((w1.append hw).append w3)
  refine ⟨?_, far⟩
  intro i j hij
  rcases lt_trichotomy i j with h' | h' | h'
  · exact absurd hij (far i j h' 0 (by omega))
  · exact h'
  · exact absurd hij.symm (far j i h' 0 (by omega))

variable [Fintype V] {n : ℕ}

/-- An independently oriented graph with a fixed collection of additional arcs. -/
def mix (H : SimpleGraph V) (ρ : V ≃ Fin n) (F : V → V → Prop) (a : Sym2 V → Bool)
    (v w : V) : Prop := F v w ∨ coinOri H ρ a v w

lemma prob_exact (H : SimpleGraph V) (ρ : V ≃ Fin n) (F : V → V → Prop)
    {d t : ℕ} (hd : ∀ v, d ≤ (univ.filter (fun w => H.Adj v w)).card)
    (ht : 0 < t) (hR : 3 * R ≤ L + 3)
    (hdeg : Fintype.card V + 2 * L + 20 * t ≤ R * d) (x y : V) :
    prob (fun a => Exact (mix H ρ F a) L x y) * ((1/2 : ℝ)^L * (1/20)) ≤ (3/4 : ℝ)^t := by
  let P := Fin (L+1) → V
  let extp := fun (p : P) (i : ℕ) => if h : i ≤ L then p ⟨i,by omega⟩ else x
  let u := fun (p : P) (i : Fin R) => extp p (3*i.val)
  let I := {p : P // Function.Injective (u p)}
  let S := fun (p : I) => (range L).image (fun i => s(extp p.val i,extp p.val (i+1)))
  let A := fun (p : I) a => extp p.val 0 = x ∧ extp p.val L = y ∧
    ∀ i < L, mix H ρ F a (extp p.val i) (extp p.val (i+1))
  have hS : ∀ p, (S p).card ≤ L := fun p => card_image_le.trans (card_range L).le
  have hA : ∀ p, DepOn (S p) (A p) := by
    intro p a b h hp
    refine ⟨hp.1, hp.2.1, fun i hi => ?_⟩
    rcases hp.2.2 i hi with he | he
    · exact Or.inl he
    · exact Or.inr ⟨he.1, (h _ (mem_image_of_mem _ (mem_range.2 hi))).symm.trans he.2⟩
  have hs := fun (p : I) => pack (m := 5*t) H ρ (u p.val) p.property (S p) (by
    have hb := hS p
    have hsum : R * d ≤ ∑ i, (univ.filter (fun w => H.Adj (u p.val i) w)).card := by
      simpa using sum_le_sum (s := (univ : Finset (Fin R))) (fun i _ => hd (u p.val i))
    omega)
  choose T c hc using hs
  refine restriction_bound ht S hS A hA T c (fun i => (hc i).1) (fun i => (hc i).2.1)
    (fun i => (hc i).2.2.1) _ ?_
  intro a h
  have allfar : ∀ p : P, extp p 0 = x → extp p L = y →
      (∀ i < L, mix H ρ F a (extp p i) (extp p (i+1))) →
      Function.Injective (u p) ∧ Far (mix H ρ F a) (u p) :=
    fun p h0 h1 h2 => far_of_exact h (extp p) h0 h1 h2 hR
  constructor
  · obtain ⟨w,h0,h1,h2⟩ := h.1.seq
    let p : P := fun i => w i.val
    have he : ∀ i ≤ L, extp p i = w i := fun i hi => by simp [extp,p,hi]
    have h0' := (he 0 (by omega)).trans h0
    have h1' := (he L le_rfl).trans h1
    have h2' : ∀ i < L, mix H ρ F a (extp p i) (extp p (i+1)) := by
      intro i hi; rw [he i (by omega), he (i+1) (by omega)]; exact h2 i hi
    exact ⟨⟨p,(allfar p h0' h1' h2').1⟩, h0',h1',h2'⟩
  · intro p hp
    apply (hc p).2.2.2 a
    have hf := (allfar p.val hp.1 hp.2.1 hp.2.2).2
    intro i j hij r hr hw
    apply hf i j hij r hr
    match r with
    | 0 => exact hw
    | 1 =>
      obtain ⟨w, hw, h'⟩ := hw
      exact ⟨w,Or.inr hw,h'⟩
    | 2 =>
      obtain ⟨w, hw, z, hz, h'⟩ := hw
      exact ⟨w,Or.inr hw,z,Or.inr hz,h'⟩
    | k+3 => omega

end Paths



-- The earlier tuple bound, used for small orders only (adapted from NightN02a).
section SmallOrder
section Coins
variable {X : Type*} [Fintype X]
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

end Coins
section Graph
variable {V : Type*}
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

end Graph
section Tuples
variable {V : Type*} {n : ℕ}
lemma DiWalk.mono {D D' : V → V → Prop} (h : ∀ u v, D u v → D' u v) :
    ∀ {t : ℕ} {u v : V}, DiWalk D t u v → DiWalk D' t u v
  | 0, _, _, hw => hw
  | _ + 1, _, _, ⟨w, h1, h2⟩ => ⟨w, h _ _ h1, h2.mono h⟩

lemma Far.mono {R : ℕ} {D D' : V → V → Prop} (h : ∀ u v, D u v → D' u v) {u : Fin R → V}
    (hu : Far D' u) : Far D u :=
  fun i j hij t ht hw => hu i j hij t ht (hw.mono h)

variable {ρ : V ≃ Fin n} [Fintype V]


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
variable {V : Type*} [Fintype V] {G : SimpleGraph V}
/-- General criterion. -/
lemma orientedDiameter_le_of_count [DecidableEq V] [DecidableRel G.Adj] (hG : G.IsHamiltonian)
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

end Numbers
section Results
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
lemma conjecture_of_large_minDegree (hG : G.IsHamiltonian) (h3 : 3 ≤ Fintype.card V)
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

end Results
end SmallOrder



section Results

lemma rare {n L l t : ℕ} (hn : n < 2 ^ l) (ht : 5 * (L + 2*l + 5) ≤ 2*t) :
    (n : ℝ)^2 * (3/4 : ℝ)^t < (1/2 : ℝ)^L * (1/20) := by
  have hp : (20*n^2*2^L) * 3^t < 4^t := by
    have h : 20*n^2*2^L < 2^(L + 2*l + 5) := by
      rw [pow_add, pow_add, mul_comm 2 l, pow_mul]
      calc
        _ ≤ 20*(2^l)^2*2^L := by gcongr
        _ < 2^L * (2^l)^2 * 2^5 := by
          have h' : 0 < (2:ℕ)^L * (2^l)^2 := by positivity
          nlinarith
    simpa using count_of_log (R := 1) h le_rfl (by simpa using ht)
  rw [div_pow, div_pow, one_pow, ← mul_div_assoc, div_mul_div_comm, one_mul,
    div_lt_div_iff₀ (by positivity) (by positivity), one_mul]
  have hp' : (20*(n:ℝ)^2*2^L) * 3^t < 4^t := by exact_mod_cast hp
  convert hp' using 1
  ring

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- The random restriction criterion. For a proposed diameter k the overhead
in the neighbourhood count is now linear in k + log n. -/
theorem restriction_criterion (hG : G.IsHamiltonian) (h3 : 3 ≤ Fintype.card V)
    {k R l : ℕ} (hn : Fintype.card V < 2^l) (hR : 3*R ≤ k+4)
    (hdeg : Fintype.card V + 52*(k+1) + 100*l + 260 + 2*R ≤ R * G.minDegree) :
    orientedDiameter G ≤ k := by
  obtain ⟨σ, h1, h2, hr⟩ := exists_succ hG h3
  let ρ := Fintype.equivFin V
  let H := chordGraph G σ
  let F := fun u v => σ u = v
  let t := (5*((k+1)+2*l+5) + 1) / 2
  have ht : 0 < t := by unfold t; omega
  have ht' : 5*((k+1)+2*l+5) ≤ 2*t := by unfold t; omega
  let q := (1/2:ℝ)^(k+1) * (1/20)
  have hq : 0 < q := by unfold q; positivity
  have hd : ∀ v, G.minDegree - 2 ≤ (univ.filter (fun w => H.Adj v w)).card := by
    intro v; exact Nat.sub_le_iff_le_add.2 (card_chord v)
  have he : Fintype.card V + 2*(k+1) + 20*t ≤ R * (G.minDegree - 2) := by
    rw [Nat.mul_sub]; unfold t; omega
  let B := fun (p : V × V) a => Exact (mix H ρ F a) (k+1) p.1 p.2
  have hf : prob (fun a => ∃ p ∈ univ, B p a) < 1 := by
    apply lt_of_mul_lt_mul_right _ hq.le
    rw [one_mul]
    refine (mul_le_mul_of_nonneg_right (prob_exists_le univ B) hq.le).trans_lt ?_
    rw [sum_mul]
    calc
      _ ≤ ∑ _p : V × V, (3/4:ℝ)^t :=
        sum_le_sum fun p _ => prob_exact H ρ F hd ht (by omega : 3*R ≤ k+1+3) he p.1 p.2
      _ = (Fintype.card V : ℝ)^2 * (3/4:ℝ)^t := by
        rw [sum_const, card_univ, nsmul_eq_mul, Fintype.card_prod, Nat.cast_mul, sq]
      _ < q := rare hn ht'
  obtain ⟨a,ha⟩ := exists_of_prob_lt_one hf
  refine orientedDiameter_le (isOrientation_cycleOri (ρ := ρ) h1 h2 a) (fun x y => ?_)
  have hreach : ∃ m, DiWalk (mix H ρ F a) m x y := by
    obtain ⟨m, hm⟩ := hr x y
    refine ⟨m, ?_⟩
    have := diWalk_of_seq (D := mix H ρ F a) (p := fun i => (σ ^ i) x) (m := m)
      (fun i _ => Or.inl (by unfold F; rw [pow_succ', Equiv.Perm.mul_apply])) m 0 (by omega)
    simpa [hm] using this
  by_contra h
  push Not at h
  obtain ⟨z,hz⟩ := exact_prefix (L := k+1) hreach (fun m hm => h m (by omega))
  exact ha ⟨(x,z), mem_univ _, hz⟩

lemma large_log {l d : ℕ} (hl : 26 ≤ l) (hd : 512 * 2^(l-1) ≤ d^2) :
    512 * (300*l+948) ≤ 35*d := by
  have b : (512 * (300*l+948))^2 ≤ 35^2 * (512 * 2^(l-1)) := by
    clear hd
    induction l, hl using Nat.le_induction with
    | base => norm_num
    | succ l hl ih =>
      rw [show l+1-1 = l-1+1 by omega, pow_succ 2 (l-1)]
      nlinarith
  have h : (512 * (300*l+948))^2 ≤ (35*d)^2 :=
    b.trans (by rw [mul_pow]; exact Nat.mul_le_mul_left _ hd)
  nlinarith

/-- **Log-free minimum degree threshold.** The Section 6 conjecture of
Chang, Dankelmann, Mafunda and Zhang holds whenever (δ+1)² ≥ 512n. -/
theorem hamiltonian_log_free (hG : G.IsHamiltonian) (h3 : 3 ≤ Fintype.card V)
    (h : 512 * Fintype.card V ≤ (G.minDegree + 1)^2) :
    orientedDiameter G ≤ (3 * Fintype.card V / (G.minDegree + 1) : ℕ) := by
  have : Nonempty V := Fintype.card_pos_iff.1 (by omega)
  have hlt := G.minDegree_lt_card
  set n := Fintype.card V
  set l := Nat.log 2 n + 1 with hl
  by_cases hsmall : l ≤ 25
  · apply conjecture_of_large_minDegree hG h3
    change 20*n*l ≤ _
    nlinarith
  obtain ⟨d,hd⟩ : ∃ d, d = G.minDegree + 1 := ⟨_, rfl⟩
  rw [← hd] at h ⊢
  have hd0 : 0 < d := by omega
  have hn : n < 2^l := Nat.lt_pow_succ_log_self (by norm_num) _
  have hlo : 2^(l-1) ≤ n := by
    rw [hl,Nat.add_sub_cancel]
    exact Nat.pow_log_le_self 2 (by omega)
  have hlb := large_log (l := l) (d := d) (by omega)
    ((Nat.mul_le_mul_left 512 hlo).trans h)
  have hb : 477*n + (300*l+948)*d ≤ d^2 := by
    have := Nat.mul_le_mul_right d hlb
    nlinarith
  set k := 3*n/d
  have hk1 : k*d ≤ 3*n := Nat.div_mul_le_self _ _
  have hk2 : 3*n < (k+1)*d := by rw [mul_comm (k+1) d]; exact Nat.lt_mul_div_succ _ hd0
  let R := (k+4)/3
  have hR : 3*R ≤ k+4 := by unfold R; omega
  have hR' : k+2 ≤ 3*R := by unfold R; omega
  have b1 : 3*n + d + 1 ≤ 3*(R*d) := by nlinarith
  have b2 : 159*k + 300*l+948 ≤ d := by
    apply Nat.le_of_mul_le_mul_right _ hd0
    nlinarith
  have he : R*d = R*G.minDegree + R := by rw [hd]; ring
  have hc : n + 52*(k+1) + 100*l + 260 + 2*R ≤ R * G.minDegree := by
    linarith only [hR,b1,b2,he]
  exact restriction_criterion hG h3 hn hR hc

#print axioms restriction_criterion
#print axioms hamiltonian_log_free

end Results
end D30OD



