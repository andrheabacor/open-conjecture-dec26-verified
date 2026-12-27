module

public import Mathlib.Combinatorics.SimpleGraph.Circulant
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Paths
public import Mathlib.Combinatorics.SimpleGraph.Tutte
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Combinatorics.Hall.Basic
import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Star edge colourings: `Δ² - Δ + 1` colours suffice

A proper edge colouring is a *star edge colouring* if no path and no cycle with four edges uses only
two colours. The least number of colours is the star chromatic index `st'(G)`.

**Theorem** (`starEdgeColourable_of_maxDegree_le`). If `Δ ≥ 3`, then every finite simple graph of
maximum degree at most `Δ` has a star edge colouring with `Δ (Δ - 1) + 1 = Δ² - Δ + 1` colours.

This gives `13`, `21` and `31` colours for `Δ = 4`, `5` and `6`, and reproves the bound `7` of
Dvořák, Mohar and Šámal for `Δ = 3`. **It does not prove their conjecture that `6` colours suffice
for `Δ = 3`.** The bound `Δ² - Δ + 1` was known for bipartite graphs (Melinder).

## Method

The theorem is proved for loopless multigraphs (`multi`), by induction on `Δ`.

* `glue`: if a small cut separates two edges, contract each side in turn and glue the colourings.
* `dichotomy`: by Tutte's theorem, either there is such a cut, or some matching `M` covers all
  vertices of degree `Δ`, with at most one exception `w`.
* `hi_exists`: `M` can be coloured with `2 (Δ - 1)` colours so that equally coloured edges are not
  joined by an edge; at one place, one further edge has to be recoloured.
* `compose`: the rest has maximum degree at most `Δ - 1`. Colour it by induction with new colours.
  The numbers of colours add up, since `(Δ - 1) (Δ - 2) + 1 + 2 (Δ - 1) = Δ (Δ - 1) + 1`.
* `star_step`: if `M` misses `w`, remove the edges at `w` first and colour them at the end.
* `base_step`: for `Δ = 3` the rest consists of paths and cycles. Three colours suffice for them,
  except that one edge of each `5`-cycle receives a colour of `M`.
-/

@[expose] public section

namespace F8StarEdgeClaude

/-! ### Multigraphs and the composition of two colourings -/

section Multi

variable {V E : Type*}

/-- A star edge colouring of the multigraph with edge set `F` and ends `n`. -/
structure Star (F : Finset E) (n : E → Sym2 V) (c : E → ℕ) : Prop where
  proper : ∀ e ∈ F, ∀ f ∈ F, e ≠ f → ∀ v, v ∈ n e → v ∈ n f → c e ≠ c f
  star : ∀ e₁ ∈ F, ∀ e₂ ∈ F, ∀ e₃ ∈ F, ∀ e₄ ∈ F, ∀ u v w, u ∈ n e₁ → n e₂ = s(u, v) →
    n e₃ = s(v, w) → w ∈ n e₄ → e₁ ≠ e₃ → e₂ ≠ e₄ → c e₁ = c e₃ → c e₂ ≠ c e₄

/-- The edges of `F` at `v`. -/
noncomputable def inc (F : Finset E) (n : E → Sym2 V) (v : V) : Finset E := by
  classical exact F.filter fun e => v ∈ n e

lemma mem_inc {F : Finset E} {n : E → Sym2 V} {v : V} {e : E} :
    e ∈ inc F n v ↔ e ∈ F ∧ v ∈ n e := by
  classical
  simp [inc]

/-- The degree of `v` in the multigraph. -/
noncomputable def deg (F : Finset E) (n : E → Sym2 V) (v : V) : ℕ := (inc F n v).card

/-- `M` is a matching. -/
def Mat (M : Finset E) (n : E → Sym2 V) : Prop :=
  ∀ e ∈ M, ∀ f ∈ M, ∀ v, v ∈ n e → v ∈ n f → e = f

/-- `g` joins `a` to `b`. -/
def Join (n : E → Sym2 V) (g a b : E) : Prop := ∃ u v, n g = s(u, v) ∧ u ∈ n a ∧ v ∈ n b

lemma Join.symm {n : E → Sym2 V} {g a b : E} (h : Join n g a b) : Join n g b a := by
  obtain ⟨u, v, h1, h2, h3⟩ := h
  exact ⟨v, u, by rw [h1, Sym2.eq_swap], h3, h2⟩

variable [DecidableEq E]

/-- A colouring `ψ` with `q` colours of the matching `M` and of a few further edges `X`, in which
equally coloured edges are far apart, except for pairs in `M` joined by an edge of `X`. -/
structure Hi (F M X : Finset E) (n : E → Sym2 V) (q : ℕ) (ψ : E → ℕ) : Prop where
  sub : X ⊆ F \ M
  lt : ∀ a ∈ M ∪ X, ψ a < q
  prop : ∀ a ∈ M ∪ X, ∀ b ∈ M ∪ X, a ≠ b → ψ a = ψ b → ∀ v, v ∈ n a → v ∉ n b
  far : ∀ a ∈ M ∪ X, ∀ b ∈ M ∪ X, a ≠ b → ψ a = ψ b → ∀ g ∈ F, Join n g a b →
    g ∈ X ∧ a ∈ M ∧ b ∈ M
  one : X.card ≤ 1
  cov : ∀ h ∈ X, ∀ v ∈ n h, ∃ m ∈ M, v ∈ n m

lemma compose {F M X : Finset E} {n : E → Sym2 V} {q p : ℕ}
    {ψ c : E → ℕ} (h : Hi F M X n q ψ) (hc : Star (F \ M) n c) (hp : ∀ e ∈ F \ M, c e < p) :
    ∃ c', (∀ e ∈ F, c' e < p + q) ∧ Star F n c' := by
  classical
  refine ⟨fun e => if e ∈ M ∪ X then ψ e else q + c e, ?_, ?_, ?_⟩
  · intro e he
    by_cases hQ : e ∈ M ∪ X
    · have := h.lt e hQ
      simp only [hQ, ite_true]; omega
    · have := hp e (by simp only [Finset.mem_sdiff, Finset.mem_union] at *; tauto)
      simp only [hQ, ite_false]; omega
  · intro e he f hf hne v hve hvf
    by_cases hQ : e ∈ M ∪ X <;> by_cases hR : f ∈ M ∪ X
    · simp only [hQ, hR, ite_true]
      intro h'
      exact h.prop e hQ f hR hne h' v hve hvf
    · have := h.lt e hQ
      simp only [hQ, hR, ite_true, ite_false]; omega
    · have := h.lt f hR
      simp only [hQ, hR, ite_true, ite_false]; omega
    · simp only [hQ, hR, ite_false]
      have := hc.proper e (by simp only [Finset.mem_sdiff, Finset.mem_union] at *; tauto)
        f (by simp only [Finset.mem_sdiff, Finset.mem_union] at *; tauto) hne v hve hvf
      omega
  · intro e₁ h₁ e₂ h₂ e₃ h₃ e₄ h₄ u v w hu h2 h3 hw h13 h24
    have key : ∀ a ∈ F, ∀ b ∈ F, a ≠ b → (if a ∈ M ∪ X then ψ a else q + c a) =
        (if b ∈ M ∪ X then ψ b else q + c b) → ∀ g ∈ F, Join n g a b →
        (g ∈ X ∧ a ∈ M ∧ b ∈ M) ∨ (a ∉ M ∪ X ∧ b ∉ M ∪ X ∧ c a = c b) := by
      intro a ha b hb hab hcol g hg hj
      by_cases hQ : a ∈ M ∪ X <;> by_cases hR : b ∈ M ∪ X
      · simp only [hQ, hR, ite_true] at hcol
        exact Or.inl (h.far a hQ b hR hab hcol g hg hj)
      · have := h.lt a hQ
        simp only [hQ, hR, ite_true, ite_false] at hcol; omega
      · have := h.lt b hR
        simp only [hQ, hR, ite_true, ite_false] at hcol; omega
      · simp only [hQ, hR, ite_false] at hcol
        exact Or.inr ⟨hQ, hR, by omega⟩
    intro hc1 hc2
    have hX := h.sub
    have k1 := key e₁ h₁ e₃ h₃ h13 hc1 e₂ h₂ ⟨u, v, h2, hu, by rw [h3]; simp⟩
    have k2 := key e₂ h₂ e₄ h₄ h24 hc2 e₃ h₃ ⟨v, w, h3, by rw [h2]; simp, hw⟩
    rcases k1 with ⟨a1, a2, a3⟩ | ⟨a1, a2, a3⟩ <;> rcases k2 with ⟨b1, b2, b3⟩ | ⟨b1, b2, b3⟩
    · exact (Finset.mem_sdiff.1 (hX a1)).2 b2
    · exact b1 (Finset.mem_union_right _ a1)
    · exact a2 (Finset.mem_union_right _ b1)
    · have hm : ∀ e ∈ F, e ∉ M ∪ X → e ∈ F \ M := by
        intro e he hn
        simp only [Finset.mem_sdiff, Finset.mem_union] at *; tauto
      exact hc.star e₁ (hm _ h₁ a1) e₂ (hm _ h₂ b1) e₃ (hm _ h₃ a2) e₄ (hm _ h₄ b2) u v w hu h2
        h3 hw h13 h24 a3 b3

/-- The matching edges joined to `e` by an edge outside the matching. -/
noncomputable def nb (F M : Finset E) (n : E → Sym2 V) (K : Finset E) (e : E) : Finset E := by
  classical exact K.filter fun e' => e' ≠ e ∧ ∃ g ∈ F \ M, Join n g e e'

lemma mem_nb {F M K : Finset E} {n : E → Sym2 V} {e e' : E} :
    e' ∈ nb F M n K e ↔ e' ∈ K ∧ e' ≠ e ∧ ∃ g ∈ F \ M, Join n g e e' := by
  classical
  simp [nb]

/-- Greedy colouring of the matching. -/
lemma greedy {F M : Finset E} {n : E → Sym2 V} {q : ℕ} (K : Finset E)
    (hK : ∀ K' ⊆ K, K'.Nonempty → ∃ e ∈ K', (nb F M n K' e).card < q) :
    ∃ ψ : E → ℕ, (∀ e ∈ K, ψ e < q) ∧
      ∀ e ∈ K, ∀ e' ∈ K, e ≠ e' → (∃ g ∈ F \ M, Join n g e e') → ψ e ≠ ψ e' := by
  classical
  induction K using Finset.strongInduction with
  | H K ih =>
    rcases K.eq_empty_or_nonempty with rfl | hne
    · exact ⟨fun _ => 0, by simp, by simp⟩
    obtain ⟨e, he, hlt⟩ := hK K (Finset.Subset.refl _) hne
    obtain ⟨ψ, h1, h2⟩ := ih (K.erase e) (Finset.erase_ssubset he)
      (fun K' hK' => hK K' (hK'.trans (Finset.erase_subset _ _)))
    obtain ⟨x, hx, hx'⟩ : ∃ x ∈ Finset.range q, x ∉ (nb F M n K e).image ψ := by
      by_contra hcon
      push Not at hcon
      have h3 := Finset.card_le_card (show Finset.range q ⊆ _ from hcon)
      have h4 := Finset.card_image_le (s := nb F M n K e) (f := ψ)
      rw [Finset.card_range] at h3
      omega
    have hx2 : ∀ e' ∈ K, e' ≠ e → (∃ g ∈ F \ M, Join n g e e') → ψ e' ≠ x := by
      intro e' h' hne' hj hxe
      exact hx' (Finset.mem_image.2 ⟨e', mem_nb.2 ⟨h', hne', hj⟩, hxe⟩)
    refine ⟨Function.update ψ e x, ?_, ?_⟩
    · intro a ha
      by_cases hae : a = e
      · subst hae; simpa using hx
      · rw [Function.update_of_ne hae]
        exact h1 a (Finset.mem_erase.2 ⟨hae, ha⟩)
    · intro a ha b hb hab hj
      by_cases hae : a = e
      · subst hae
        rw [Function.update_self, Function.update_of_ne hab.symm]
        exact (hx2 b hb hab.symm hj).symm
      · by_cases hbe : b = e
        · subst hbe
          rw [Function.update_self, Function.update_of_ne hab]
          obtain ⟨g, hg, hj⟩ := hj
          exact hx2 a ha hab ⟨g, hg, hj.symm⟩
        · rw [Function.update_of_ne hae, Function.update_of_ne hbe]
          exact h2 a (Finset.mem_erase.2 ⟨hae, ha⟩) b (Finset.mem_erase.2 ⟨hbe, hb⟩) hab hj

/-- The edges outside the matching which touch `e`. -/
noncomputable def touch (F M : Finset E) (n : E → Sym2 V) (e : E) : Finset E := by
  classical exact (F \ M).filter fun g => ∃ v ∈ n e, v ∈ n g

lemma mem_touch {F M : Finset E} {n : E → Sym2 V} {e g : E} :
    g ∈ touch F M n e ↔ g ∈ F \ M ∧ ∃ v, v ∈ n e ∧ v ∈ n g := by
  classical
  simp [touch]

lemma card_side {F M : Finset E} {n : E → Sym2 V} {D : ℕ} (hM : M ⊆ F)
    (hdeg : ∀ v, deg F n v ≤ D) {e : E} (he : e ∈ M) {v : V} (hv : v ∈ n e) :
    (inc (F \ M) n v).card ≤ D - 1 := by
  have h1 : (inc (F \ M) n v) ⊆ (inc F n v).erase e := by
    intro g hg
    simp only [mem_inc, Finset.mem_sdiff, Finset.mem_erase] at *
    exact ⟨by rintro rfl; exact hg.1.2 he, hg.1.1, hg.2⟩
  have h2 := Finset.card_le_card h1
  rw [Finset.card_erase_of_mem (mem_inc.2 ⟨hM he, hv⟩)] at h2
  have := hdeg v
  unfold deg at this
  omega

lemma card_touch {F M : Finset E} {n : E → Sym2 V} {D : ℕ} (hM : M ⊆ F)
    (hdeg : ∀ v, deg F n v ≤ D) {e : E} (he : e ∈ M) : (touch F M n e).card ≤ 2 * (D - 1) := by
  obtain ⟨u, v, huv⟩ : ∃ u v, n e = s(u, v) := by
    induction h : n e using Sym2.ind with | _ u v => exact ⟨u, v, rfl⟩
  have h1 : touch F M n e ⊆ inc (F \ M) n u ∪ inc (F \ M) n v := by
    intro g hg
    obtain ⟨hg1, w, hw, hw2⟩ := mem_touch.1 hg
    rw [huv, Sym2.mem_iff] at hw
    rw [Finset.mem_union, mem_inc, mem_inc]
    rcases hw with rfl | rfl
    · exact Or.inl ⟨hg1, hw2⟩
    · exact Or.inr ⟨hg1, hw2⟩
  have h2 := Finset.card_le_card h1
  have h3 := Finset.card_union_le (inc (F \ M) n u) (inc (F \ M) n v)
  have h4 := card_side hM hdeg he (v := u) (by simp [huv])
  have h5 := card_side hM hdeg he (v := v) (by simp [huv])
  omega

omit [DecidableEq E] in
/-- If `g` joins `e` to `a` and to `b` in the matching, then `a = b`. -/
lemma join_inj {M : Finset E} {n : E → Sym2 V} (hmat : Mat M n) {e a b g : E} (he : e ∈ M)
    (ha : a ∈ M) (hb : b ∈ M) (hae : a ≠ e) (h1 : Join n g e a) (h2 : Join n g e b) :
    a = b := by
  obtain ⟨u, v, g1, u1, v1⟩ := h1
  obtain ⟨u', v', g2, u2, v2⟩ := h2
  rw [g1, Sym2.eq_iff] at g2
  rcases g2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact hmat a ha b hb _ v1 v2
  · exact absurd (hmat a ha e he _ v1 u2) hae

/-- In a set of matching edges with full neighbourhoods, every touching edge joins two of them. -/
lemma full_join {F M K : Finset E} {n : E → Sym2 V} {D : ℕ} (hM : M ⊆ F) (hmat : Mat M n)
    (hdeg : ∀ v, deg F n v ≤ D) (hKM : K ⊆ M) {e : E} (he : e ∈ K)
    (hfull : 2 * (D - 1) ≤ (nb F M n K e).card) {g : E} (hg : g ∈ touch F M n e) :
    ∃ e' ∈ nb F M n K e, Join n g e e' := by
  classical
  have hch : ∀ e' ∈ nb F M n K e, ∃ g ∈ touch F M n e, Join n g e e' := by
    intro e' h'
    obtain ⟨h1, h2, g, h3, h4⟩ := mem_nb.1 h'
    refine ⟨g, mem_touch.2 ⟨h3, ?_⟩, h4⟩
    obtain ⟨u, v, g1, u1, v1⟩ := h4
    exact ⟨u, u1, by simp [g1]⟩
  choose! f hf1 hf2 using hch
  have hinj : Set.InjOn f (nb F M n K e : Set E) := by
    intro a ha b hb hab
    have ha' := mem_nb.1 (Finset.mem_coe.1 ha)
    have hb' := mem_nb.1 (Finset.mem_coe.1 hb)
    exact join_inj hmat (hKM he) (hKM ha'.1) (hKM hb'.1) ha'.2.1 (hf2 a ha)
      (hab ▸ hf2 b hb)
  have h1 : (nb F M n K e).image f = touch F M n e := by
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hx
      exact hf1 a ha
    · rw [Finset.card_image_of_injOn hinj]
      exact (card_touch hM hdeg (hKM he)).trans hfull
  rw [← h1] at hg
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hg
  exact ⟨a, ha, hf2 a ha⟩

/-- A set of matching edges with full neighbourhoods spans a union of components. -/
lemma full_closed {F M K : Finset E} {n : E → Sym2 V} {D : ℕ} (hM : M ⊆ F) (hmat : Mat M n)
    (hdeg : ∀ v, deg F n v ≤ D) (hKM : K ⊆ M)
    (hfull : ∀ e ∈ K, 2 * (D - 1) ≤ (nb F M n K e).card) {e g : E} (he : e ∈ K) (hg : g ∈ F)
    {v : V} (hv : v ∈ n e) (hvg : v ∈ n g) : ∀ w ∈ n g, ∃ e' ∈ K, w ∈ n e' := by
  intro w hw
  by_cases hgM : g ∈ M
  · have := hmat e (hKM he) g hgM v hv hvg
    subst this
    exact ⟨e, he, hw⟩
  · obtain ⟨e', h1, u, x, h3, h4, h5⟩ := full_join hM hmat hdeg hKM he (hfull e he)
      (mem_touch.2 ⟨Finset.mem_sdiff.2 ⟨hg, hgM⟩, v, hv, hvg⟩)
    rw [h3, Sym2.mem_iff] at hw
    rcases hw with rfl | rfl
    · exact ⟨e, he, h4⟩
    · exact ⟨e', (mem_nb.1 h1).1, h5⟩

end Multi

/-! ### Colouring a matching -/

section Hi
variable {V E : Type*} [DecidableEq E]

/-- With a full neighbourhood, `e` and `a` are joined by only one edge. -/
lemma full_unique {F M K : Finset E} {n : E → Sym2 V} {D : ℕ} (hM : M ⊆ F) (hmat : Mat M n)
    (hdeg : ∀ v, deg F n v ≤ D) (hKM : K ⊆ M) {e : E} (he : e ∈ K)
    (hfull : 2 * (D - 1) ≤ (nb F M n K e).card) {g h a : E} (hg : g ∈ touch F M n e)
    (hh : h ∈ touch F M n e) (ha : a ∈ nb F M n K e) (h1 : Join n g e a) (h2 : Join n h e a) :
    g = h := by
  classical
  by_contra hne
  have hch : ∀ b ∈ nb F M n K e, ∃ g' ∈ (touch F M n e).erase g, Join n g' e b := by
    intro b hb
    by_cases hba : b = a
    · subst hba
      exact ⟨h, Finset.mem_erase.2 ⟨Ne.symm hne, hh⟩, h2⟩
    · obtain ⟨b1, b2, g', b3, b4⟩ := mem_nb.1 hb
      have a' := mem_nb.1 ha
      refine ⟨g', Finset.mem_erase.2 ⟨?_, mem_touch.2 ⟨b3, ?_⟩⟩, b4⟩
      · rintro rfl
        exact hba (join_inj hmat (hKM he) (hKM b1) (hKM a'.1) b2 b4 h1)
      · obtain ⟨u, v, g1, u1, v1⟩ := b4
        exact ⟨u, u1, by simp [g1]⟩
  choose! f hf1 hf2 using hch
  have hinj : Set.InjOn f (nb F M n K e : Set E) := by
    intro x hx y hy hxy
    have hx' := mem_nb.1 (Finset.mem_coe.1 hx)
    have hy' := mem_nb.1 (Finset.mem_coe.1 hy)
    exact join_inj hmat (hKM he) (hKM hx'.1) (hKM hy'.1) hx'.2.1 (hf2 x hx) (hxy ▸ hf2 y hy)
  have h3 := Finset.card_le_card_of_injOn f hf1 hinj
  have h4 := card_touch hM hdeg (hKM he)
  rw [Finset.card_erase_of_mem hg] at h3
  have : 0 < (touch F M n e).card := Finset.card_pos.2 ⟨g, hg⟩
  omega

/-- The matching edges at the far ends of the edges at `v` other than `h` and those in `M`. -/
lemma side_set {F M : Finset E} {n : E → Sym2 V} {D : ℕ} (hM : M ⊆ F) (hmat : Mat M n)
    (hdeg : ∀ v, deg F n v ≤ D) {e h : E} (he : e ∈ M) {v : V} (hv : v ∈ n e)
    (hh : h ∈ F \ M) (hvh : v ∈ n h) :
    ∃ S : Finset E, S.card ≤ D - 2 ∧
      ∀ a ∈ M, ∀ g ∈ F \ M, g ≠ h → ∀ w, n g = s(v, w) → w ∈ n a → a ∈ S := by
  classical
  refine ⟨M.filter fun a => ∃ g ∈ (inc (F \ M) n v).erase h, ∃ w, n g = s(v, w) ∧ w ∈ n a, ?_, ?_⟩
  · have hch : ∀ a ∈ M.filter fun a => ∃ g ∈ (inc (F \ M) n v).erase h, ∃ w, n g = s(v, w) ∧
        w ∈ n a, ∃ g ∈ (inc (F \ M) n v).erase h, ∃ w, n g = s(v, w) ∧ w ∈ n a :=
      fun a ha => (Finset.mem_filter.1 ha).2
    have : Nonempty V := ⟨v⟩
    choose! f hf1 w hw1 hw2 using hch
    have h3 := Finset.card_le_card_of_injOn f hf1 (by
      intro a ha b hb hab
      have e1 := hw1 a ha
      have e2 := hw1 b hb
      rw [← hab, e1] at e2
      have e3 : w a = w b := Sym2.congr_right.1 e2
      exact hmat a (Finset.mem_filter.1 ha).1 b (Finset.mem_filter.1 hb).1 _ (hw2 a ha)
        (e3 ▸ hw2 b hb))
    rw [Finset.card_erase_of_mem (mem_inc.2 ⟨hh, hvh⟩)] at h3
    have := card_side hM hdeg he hv
    omega
  · intro a ha g hg hgh w hw hwa
    exact Finset.mem_filter.2 ⟨ha, g, Finset.mem_erase.2 ⟨hgh, mem_inc.2 ⟨hg, by simp [hw]⟩⟩, w,
      hw, hwa⟩

/-- `C` is a union of components. -/
def Closed (F : Finset E) (n : E → Sym2 V) (C : Set V) : Prop :=
  ∀ g ∈ F, ∀ v ∈ n g, v ∈ C → ∀ w ∈ n g, w ∈ C

lemma hi_of_proper {F M : Finset E} {n : E → Sym2 V} {q : ℕ} (hmat : Mat M n) {ψ : E → ℕ}
    (h1 : ∀ e ∈ M, ψ e < q)
    (h2 : ∀ e ∈ M, ∀ e' ∈ M, e ≠ e' → (∃ g ∈ F \ M, Join n g e e') → ψ e ≠ ψ e') :
    Hi F M ∅ n q ψ := by
  refine ⟨by simp, by simpa using h1, ?_, ?_, by simp, by simp⟩
  · intro a ha b hb hab _ v hv hv'
    exact hab (hmat a (by simpa using ha) b (by simpa using hb) v hv hv')
  · intro a ha b hb hab hc g hg hj
    have ha : a ∈ M := by simpa using ha
    have hb : b ∈ M := by simpa using hb
    by_cases hgM : g ∈ M
    · obtain ⟨u, v, g1, u1, v1⟩ := hj
      exact absurd ((hmat a ha g hgM u u1 (by simp [g1])).trans
        (hmat b hb g hgM v v1 (by simp [g1])).symm) hab
    · exact absurd hc (h2 a ha b hb hab ⟨g, Finset.mem_sdiff.2 ⟨hg, hgM⟩, hj⟩)

/-- If no set of matching edges has full neighbourhoods, the matching can be coloured strongly. -/
lemma hi_deficient {F M : Finset E} {n : E → Sym2 V} {q : ℕ} (hmat : Mat M n)
    (hK : ∀ K ⊆ M, K.Nonempty → ∃ e ∈ K, (nb F M n K e).card < q) :
    ∃ ψ, Hi F M ∅ n q ψ := by
  obtain ⟨ψ, h1, h2⟩ := greedy M hK
  exact ⟨ψ, hi_of_proper hmat h1 h2⟩

/-- In a connected multigraph of maximum degree `D`, every matching has a good colouring with
`2 (D - 1)` colours. -/
theorem hi_exists {F M : Finset E} {n : E → Sym2 V} {D : ℕ} (hD : 2 ≤ D) (hM : M ⊆ F)
    (hmat : Mat M n) (hdeg : ∀ v, deg F n v ≤ D)
    (hconn : ∀ C : Set V, Closed F n C → (∃ g ∈ F, ∀ v ∈ n g, v ∈ C) → ∀ g ∈ F, ∀ v ∈ n g, v ∈ C) :
    ∃ X ψ, Hi F M X n (2 * (D - 1)) ψ := by
  classical
  by_cases hK : ∀ K ⊆ M, K.Nonempty → ∃ e ∈ K, (nb F M n K e).card < 2 * (D - 1)
  · obtain ⟨ψ, h⟩ := hi_deficient (F := F) hmat hK
    exact ⟨∅, ψ, h⟩
  have hall : ∀ K ⊆ M, K.Nonempty → (∀ e ∈ K, 2 * (D - 1) ≤ (nb F M n K e).card) → M ⊆ K := by
    intro K hKM ⟨e, he⟩ hfull a ha
    have hcl := hconn {v | ∃ e' ∈ K, v ∈ n e'} (by
      rintro g hg v hv ⟨e', h', hv'⟩ w hw
      exact full_closed hM hmat hdeg hKM hfull h' hg hv' hv w hw) ⟨e, hM (hKM he),
        fun v hv => ⟨e, he, hv⟩⟩ a (hM ha)
    obtain ⟨v, hv⟩ : ∃ v, v ∈ n a := by
      induction h : n a using Sym2.ind with | _ u v => exact ⟨u, by simp⟩
    obtain ⟨e', h', hv'⟩ := hcl v hv
    rw [hmat a ha e' (hKM h') v hv hv']
    exact h'
  push Not at hK
  obtain ⟨K, hKM, hKne, hfull⟩ := hK
  obtain rfl : K = M := Finset.Subset.antisymm hKM (hall K hKM hKne hfull)
  obtain ⟨e₀, he₀⟩ := hKne
  obtain ⟨ψ, p1, p2⟩ := greedy (F := F) (M := K) (n := n) (q := 2 * (D - 1)) (K.erase e₀) (by
    intro K' hK' hne
    by_contra hcon
    push Not at hcon
    exact (Finset.mem_erase.1 (hK' (hall K' (hK'.trans (Finset.erase_subset _ _)) hne hcon he₀))).1
      rfl)
  have hN := hfull e₀ he₀
  have hNc : (nb F K n K e₀).card ≤ 2 * (D - 1) := by
    have hch : ∀ b ∈ nb F K n K e₀, ∃ g ∈ touch F K n e₀, Join n g e₀ b := by
      intro b hb
      obtain ⟨b1, b2, g', b3, b4⟩ := mem_nb.1 hb
      refine ⟨g', mem_touch.2 ⟨b3, ?_⟩, b4⟩
      obtain ⟨u, v, g1, u1, v1⟩ := b4
      exact ⟨u, u1, by simp [g1]⟩
    choose! f hf1 hf2 using hch
    refine (Finset.card_le_card_of_injOn f hf1 ?_).trans (card_touch hM hdeg he₀)
    intro x hx y hy hxy
    have hx' := mem_nb.1 (Finset.mem_coe.1 hx)
    have hy' := mem_nb.1 (Finset.mem_coe.1 hy)
    exact join_inj hmat he₀ hx'.1 hy'.1 hx'.2.1 (hf2 x hx) (hxy ▸ hf2 y hy)
  by_cases hfree : ∃ x < 2 * (D - 1), ∀ b ∈ nb F K n K e₀, ψ b ≠ x
  · obtain ⟨x, hx, hx2⟩ := hfree
    refine ⟨∅, Function.update ψ e₀ x, hi_of_proper hmat ?_ ?_⟩
    · intro e he
      by_cases h0 : e = e₀
      · subst h0; simpa using hx
      · rw [Function.update_of_ne h0]; exact p1 e (Finset.mem_erase.2 ⟨h0, he⟩)
    · intro a ha b hb hab hj
      by_cases h0 : a = e₀
      · subst h0
        rw [Function.update_self, Function.update_of_ne hab.symm]
        exact (hx2 b (mem_nb.2 ⟨hb, hab.symm, hj⟩)).symm
      · by_cases h0' : b = e₀
        · subst h0'
          rw [Function.update_self, Function.update_of_ne hab]
          obtain ⟨g, hg, hj⟩ := hj
          exact hx2 a (mem_nb.2 ⟨ha, hab, g, hg, hj.symm⟩)
        · rw [Function.update_of_ne h0, Function.update_of_ne h0']
          exact p2 a (Finset.mem_erase.2 ⟨h0, ha⟩) b (Finset.mem_erase.2 ⟨h0', hb⟩) hab hj
  push Not at hfree
  have hinj : Set.InjOn ψ (nb F K n K e₀ : Set E) := by
    apply Finset.injOn_of_card_image_eq
    refine le_antisymm Finset.card_image_le (hNc.trans ?_)
    calc 2 * (D - 1) = (Finset.range (2 * (D - 1))).card := by simp
      _ ≤ _ := Finset.card_le_card (by
        intro x hx
        obtain ⟨b, hb, hb'⟩ := hfree x (Finset.mem_range.1 hx)
        exact Finset.mem_image.2 ⟨b, hb, hb'⟩)
  obtain ⟨e₁, he₁, -⟩ := hfree 0 (by omega)
  obtain ⟨e1K, e10, h, hh, hjoin⟩ := mem_nb.1 he₁
  obtain ⟨v, x, hvx, hv, hx⟩ := hjoin
  have hhF := Finset.mem_sdiff.1 hh
  obtain ⟨S, hS, hS'⟩ := side_set hM hmat hdeg he₀ hv hh (by simp [hvx])
  obtain ⟨T, hT, hT'⟩ := side_set hM hmat hdeg e1K hx hh (by simp [hvx])
  set c := Function.update ψ e₀ (ψ e₁) with hc
  have hc0 : c e₀ = ψ e₁ := by simp [hc]
  have hc1 : ∀ a, a ≠ e₀ → c a = ψ a := fun a ha => by rw [hc, Function.update_of_ne ha]
  obtain ⟨m, hm, hm'⟩ : ∃ m ∈ Finset.range (2 * (D - 1)), m ∉ insert (ψ e₁) ((S ∪ T).image c) := by
    by_contra hcon
    push Not at hcon
    have h3 := Finset.card_le_card (show Finset.range (2 * (D - 1)) ⊆ _ from hcon)
    have h4 := Finset.card_image_le (s := S ∪ T) (f := c)
    have h5 := Finset.card_union_le S T
    have h6 := Finset.card_insert_le (ψ e₁) ((S ∪ T).image c)
    rw [Finset.card_range] at h3
    omega
  rw [Finset.mem_insert, not_or] at hm'
  have hmST : ∀ a ∈ S ∪ T, c a ≠ m := fun a ha hh => hm'.2 (Finset.mem_image.2 ⟨a, ha, hh⟩)
  have hKh : ∀ a ∈ K, a ≠ h := by rintro a ha rfl; exact hhF.2 ha
  set c' := Function.update c h m with hc'
  have hch : c' h = m := by simp [hc']
  have hcK : ∀ a ∈ K, c' a = c a := fun a ha => by rw [hc', Function.update_of_ne (hKh a ha)]
  have hceq : c e₁ = ψ e₁ := hc1 _ e10
  -- no matching edge near `h` has colour `m`
  have hnear : ∀ a ∈ K, ∀ g ∈ F, Join n g h a → c a ≠ m := by
    intro a ha g hg ⟨u, w, g1, u1, w1⟩
    have hends : ∀ t ∈ n h, t ∈ n a → c a ≠ m := by
      intro t ht hta
      rw [hvx, Sym2.mem_iff] at ht
      rcases ht with rfl | rfl
      · rw [hmat a ha e₀ he₀ _ hta hv, hc0]; exact Ne.symm hm'.1
      · rw [hmat a ha e₁ e1K _ hta hx, hceq]; exact Ne.symm hm'.1
    by_cases hgK : g ∈ K
    · have := hmat a ha g hgK w w1 (by simp [g1])
      subst this
      exact hends u u1 (by simp [g1])
    by_cases hgh : g = h
    · subst hgh
      exact hends w (by simp [g1]) w1
    have hg' := Finset.mem_sdiff.2 ⟨hg, hgK⟩
    rw [hvx, Sym2.mem_iff] at u1
    apply hmST
    rcases u1 with rfl | rfl
    · exact Finset.mem_union_left _ (hS' a ha g hg' hgh w g1 w1)
    · exact Finset.mem_union_right _ (hT' a ha g hg' hgh w g1 w1)
  have hvtx : ∀ a ∈ K, ∀ t, t ∈ n h → t ∈ n a → c a ≠ m := by
    intro a ha t ht hta
    rw [hvx, Sym2.mem_iff] at ht
    rcases ht with rfl | rfl
    · rw [hmat a ha e₀ he₀ _ hta hv, hc0]; exact Ne.symm hm'.1
    · rw [hmat a ha e₁ e1K _ hta hx, hceq]; exact Ne.symm hm'.1
  have hroot : ∀ b ∈ K, b ≠ e₀ → c b = c e₀ → ∀ g ∈ F, Join n g e₀ b → g = h := by
    intro b hb hb0 hcb g hg hj
    have hgK : g ∉ K := by
      intro hgK
      obtain ⟨u, w, g1, u1, w1⟩ := hj
      exact hb0 ((hmat b hb g hgK w w1 (by simp [g1])).trans
        (hmat e₀ he₀ g hgK u u1 (by simp [g1])).symm)
    have hg' := Finset.mem_sdiff.2 ⟨hg, hgK⟩
    have hbN : b ∈ nb F K n K e₀ := mem_nb.2 ⟨hb, hb0, g, hg', hj⟩
    have : b = e₁ := hinj hbN he₁ (by rw [← hc1 b hb0, hcb, hc0])
    subst this
    refine full_unique hM hmat hdeg (Finset.Subset.refl _) he₀ hN (mem_touch.2 ⟨hg', ?_⟩)
      (mem_touch.2 ⟨hh, v, hv, by simp [hvx]⟩) hbN hj ⟨v, x, hvx, hv, hx⟩
    obtain ⟨u, w, g1, u1, w1⟩ := hj
    exact ⟨u, u1, by simp [g1]⟩
  refine ⟨{h}, c', ?_, ?_, ?_, ?_, by simp, ?_⟩
  · simpa using hhF
  · intro a ha
    rw [Finset.mem_union, Finset.mem_singleton] at ha
    rcases ha with ha | rfl
    · rw [hcK a ha]
      by_cases h0 : a = e₀
      · rw [h0, hc0]; exact p1 _ (Finset.mem_erase.2 ⟨e10, e1K⟩)
      · rw [hc1 a h0]; exact p1 a (Finset.mem_erase.2 ⟨h0, ha⟩)
    · rw [hch]; exact Finset.mem_range.1 hm
  · intro a ha b hb hab hcab t hta htb
    rw [Finset.mem_union, Finset.mem_singleton] at ha hb
    rcases ha with ha | rfl <;> rcases hb with hb | rfl
    · exact hab (hmat a ha b hb t hta htb)
    · rw [hch, hcK a ha] at hcab
      exact hvtx a ha t htb hta hcab
    · rw [hch, hcK b hb] at hcab
      exact hvtx b hb t hta htb hcab.symm
    · exact hab rfl
  · intro a ha b hb hab hcab g hg hj
    rw [Finset.mem_union, Finset.mem_singleton] at ha hb
    rcases ha with ha | rfl <;> rcases hb with hb | rfl
    · refine ⟨?_, ha, hb⟩
      rw [hcK a ha, hcK b hb] at hcab
      rw [Finset.mem_singleton]
      by_cases h0 : a = e₀
      · subst h0
        exact hroot b hb hab.symm hcab.symm g hg hj
      by_cases h0' : b = e₀
      · subst h0'
        exact hroot a ha hab hcab g hg hj.symm
      exfalso
      by_cases hgK : g ∈ K
      · obtain ⟨u, w, g1, u1, w1⟩ := hj
        exact hab ((hmat a ha g hgK u u1 (by simp [g1])).trans
          (hmat b hb g hgK w w1 (by simp [g1])).symm)
      rw [hc1 a h0, hc1 b h0'] at hcab
      exact p2 a (Finset.mem_erase.2 ⟨h0, ha⟩) b (Finset.mem_erase.2 ⟨h0', hb⟩) hab
        ⟨g, Finset.mem_sdiff.2 ⟨hg, hgK⟩, hj⟩ hcab
    · rw [hch, hcK a ha] at hcab
      exact absurd hcab (hnear a ha g hg hj.symm)
    · rw [hch, hcK b hb] at hcab
      exact absurd hcab.symm (hnear b hb g hg hj)
    · exact absurd rfl hab
  · intro h' hh' t ht
    rw [Finset.mem_singleton] at hh'
    subst hh'
    rw [hvx, Sym2.mem_iff] at ht
    rcases ht with rfl | rfl
    · exact ⟨e₀, he₀, hv⟩
    · exact ⟨e₁, e1K, hx⟩

end Hi

/-! ### Matchings covering the vertices of maximum degree -/

section Tutte

open SimpleGraph

/-- Tutte's theorem in terms of vertex sets. -/
lemma tutte_sets {W : Type*} [Fintype W] (Γ : SimpleGraph W) (heven : Even (Fintype.card W))
    (hno : ∀ M : Γ.Subgraph, ¬ M.IsPerfectMatching) :
    ∃ (U : Finset W) (P : Finset (Finset W)), U.card + 2 ≤ P.card ∧
      (∀ C ∈ P, Odd C.card ∧ (∀ w ∈ C, w ∉ U) ∧ ∀ w ∈ C, ∀ w', Γ.Adj w w' → w' ∈ C ∨ w' ∈ U) ∧
      ∀ C ∈ P, ∀ C' ∈ P, ∀ w, w ∈ C → w ∈ C' → C = C' := by
  classical
  obtain ⟨u, hu⟩ : ∃ u, Γ.IsTutteViolator u := by
    by_contra hcon
    push Not at hcon
    obtain ⟨M, hM⟩ := Γ.tutte.2 hcon
    exact hno M hM
  unfold IsTutteViolator at hu
  set H := ((⊤ : Γ.Subgraph).deleteVerts u).coe with hH
  have hmem : ∀ w, w ∈ ((⊤ : Γ.Subgraph).deleteVerts u).verts ↔ w ∉ u := by simp
  let f : H.ConnectedComponent → Finset W :=
    fun c => Finset.univ.filter fun w => ∃ h : w ∈ ((⊤ : Γ.Subgraph).deleteVerts u).verts,
      H.connectedComponentMk ⟨w, h⟩ = c
  have hf : ∀ c w, w ∈ f c ↔ ∃ h : w ∈ ((⊤ : Γ.Subgraph).deleteVerts u).verts,
      H.connectedComponentMk ⟨w, h⟩ = c := by
    intro c w; simp [f]
  have hcard : ∀ c, (f c).card = c.supp.ncard := by
    intro c
    rw [← Set.ncard_coe_finset, ← Set.ncard_image_of_injective c.supp Subtype.val_injective]
    congr 1
    ext w
    rw [Finset.mem_coe, hf]
    constructor
    · rintro ⟨h, h'⟩
      exact ⟨⟨w, h⟩, h', rfl⟩
    · rintro ⟨⟨w', h⟩, h', rfl⟩
      exact ⟨h, h'⟩
  have hdisj : ∀ c c' w, w ∈ f c → w ∈ f c' → c = c' := by
    intro c c' w h h'
    obtain ⟨h1, h2⟩ := (hf _ _).1 h
    obtain ⟨h3, h4⟩ := (hf _ _).1 h'
    rw [← h2, ← h4]
  have hpar := H.odd_ncard_oddComponents
  have hcW : Nat.card ((⊤ : Γ.Subgraph).deleteVerts u).verts + u.ncard = Fintype.card W := by
    have h1 := Set.ncard_add_ncard_compl u
    rw [Nat.card_eq_fintype_card] at h1
    have h2 : ((⊤ : Γ.Subgraph).deleteVerts u).verts = uᶜ := by ext w; simp
    have h3 : Nat.card ((⊤ : Γ.Subgraph).deleteVerts u).verts = (uᶜ).ncard := by
      rw [h2]; rfl
    omega
  have hq : u.ncard + 2 ≤ H.oddComponents.ncard := by
    rcases Nat.even_or_odd H.oddComponents.ncard with h1 | h1
    · have h2 : ¬ Odd (Nat.card ((⊤ : Γ.Subgraph).deleteVerts u).verts) := by
        rw [← hpar]; exact Nat.not_odd_iff_even.2 h1
      obtain ⟨a, ha⟩ := h1
      obtain ⟨b, hb⟩ := Nat.not_odd_iff_even.1 h2
      obtain ⟨d, hd⟩ := heven
      omega
    · obtain ⟨b, hb⟩ := hpar.1 h1
      obtain ⟨a, ha⟩ := h1
      obtain ⟨d, hd⟩ := heven
      omega
  have hfin : H.oddComponents.Finite := Set.toFinite _
  refine ⟨u.toFinset, hfin.toFinset.image f, ?_, ?_, ?_⟩
  · rw [Finset.card_image_of_injOn, ← Set.ncard_eq_toFinset_card _ hfin,
      ← Set.ncard_eq_toFinset_card']
    · exact hq
    · intro c hc c' hc' hcc
      have hodd : Odd (f c).card := by
        rw [hcard]; exact hfin.mem_toFinset.1 (Finset.mem_coe.1 hc)
      obtain ⟨w, hw⟩ := Finset.card_pos.1 hodd.pos
      exact hdisj c c' w hw (hcc ▸ hw)
  · intro C hC
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 hC
    refine ⟨by rw [hcard]; exact hfin.mem_toFinset.1 hc, ?_, ?_⟩
    · intro w hw
      obtain ⟨h, -⟩ := (hf _ _).1 hw
      simpa using (hmem w).1 h
    · intro w hw w' hadj
      obtain ⟨h, h'⟩ := (hf _ _).1 hw
      by_cases hu' : w' ∈ u
      · right; simpa using hu'
      · left
        refine (hf _ _).2 ⟨(hmem w').2 hu', ?_⟩
        rw [← h']
        apply ConnectedComponent.sound
        apply Adj.reachable
        rw [hH]
        simp only [Subgraph.coe_adj, Subgraph.deleteVerts_adj]
        exact ⟨trivial, (hmem w').1 ((hmem w').2 hu'), trivial, (hmem w).1 h, hadj.symm⟩
  · intro C hC C' hC' w hw hw'
    obtain ⟨c, -, rfl⟩ := Finset.mem_image.1 hC
    obtain ⟨c', -, rfl⟩ := Finset.mem_image.1 hC'
    rw [hdisj c c' w hw hw']

variable {V E : Type*}

/-- The edges with exactly one end in `C`. -/
noncomputable def cut (F : Finset E) (n : E → Sym2 V) (C : Finset V) : Finset E := by
  classical exact F.filter fun g => (∃ v ∈ n g, v ∈ C) ∧ ∃ v ∈ n g, v ∉ C

lemma mem_cut {F : Finset E} {n : E → Sym2 V} {C : Finset V} {g : E} :
    g ∈ cut F n C ↔ g ∈ F ∧ (∃ v ∈ n g, v ∈ C) ∧ ∃ v ∈ n g, v ∉ C := by
  classical
  simp [cut]

/-- The auxiliary graph for the matching theorem. -/
def aux (F : Finset E) (n : E → Sym2 V) (T : Finset V) (r : ℕ) : SimpleGraph (V ⊕ Fin r) where
  Adj x y := x ≠ y ∧ ((∃ u v, x = Sum.inl u ∧ y = Sum.inl v ∧ ∃ g ∈ F, n g = s(u, v)) ∨
    ((∀ u, x = Sum.inl u → u ∉ T) ∧ ∀ u, y = Sum.inl u → u ∉ T))
  symm := ⟨by
    rintro x y ⟨h1, h2⟩
    refine ⟨h1.symm, ?_⟩
    rcases h2 with ⟨u, v, h3, h4, g, h5, h6⟩ | ⟨h3, h4⟩
    · exact Or.inl ⟨v, u, h4, h3, g, h5, by rw [h6, Sym2.eq_swap]⟩
    · exact Or.inr ⟨h4, h3⟩⟩
  loopless := ⟨fun x h => h.1 rfl⟩

/-- Either a matching covers `T`, or there is an odd set inside `T` with a small cut. -/
theorem dichotomy [Finite V] {F : Finset E} {n : E → Sym2 V} {D : ℕ} (hD : 1 ≤ D)
    (hloop : ∀ e ∈ F, ¬ (n e).IsDiag) (hdeg : ∀ v, deg F n v ≤ D) (T : Finset V)
    (hT : ∀ v ∈ T, deg F n v = D) :
    (∃ M ⊆ F, Mat M n ∧ ∀ v ∈ T, ∃ e ∈ M, v ∈ n e) ∨
    ∃ C : Finset V, C ⊆ T ∧ Odd C.card ∧ (cut F n C).card < D ∧
      ((cut F n C).card = 0 ∨ ∃ g ∈ F, ∀ v ∈ n g, v ∉ C) := by
  classical
  have := Fintype.ofFinite V
  by_cases hpm : ∃ M : (aux F n T (Fintype.card V)).Subgraph, M.IsPerfectMatching
  · left
    obtain ⟨M, hM1, hM2⟩ := hpm
    rcases T.eq_empty_or_nonempty with rfl | ⟨t, ht⟩
    · exact ⟨∅, by simp, by simp [Mat], by simp⟩
    have hE : Nonempty E := by
      obtain ⟨g, -⟩ := Finset.card_pos.1 (show 0 < (inc F n t).card by
        have := hT t ht
        unfold deg at this; omega)
      exact ⟨g⟩
    have hch : ∀ z : Sym2 V, ∃ g, (∃ g ∈ F, n g = z) → g ∈ F ∧ n g = z := by
      intro z
      by_cases h : ∃ g ∈ F, n g = z
      · obtain ⟨g, h1, h2⟩ := h
        exact ⟨g, fun _ => ⟨h1, h2⟩⟩
      · exact ⟨hE.some, fun h' => absurd h' h⟩
    choose γ hγ using hch
    refine ⟨F.filter fun g => ∃ u v, M.Adj (Sum.inl u) (Sum.inl v) ∧ n g = s(u, v) ∧
      g = γ s(u, v), Finset.filter_subset _ _, ?_, ?_⟩
    · intro e he f hf v hve hvf
      have key : ∀ e, (∃ u v, M.Adj (Sum.inl u) (Sum.inl v) ∧ n e = s(u, v) ∧ e = γ s(u, v)) →
          v ∈ n e → ∃ w, M.Adj (Sum.inl v) (Sum.inl w) ∧ e = γ s(v, w) := by
        rintro e ⟨x, y, h1, h2, h3⟩ hv
        rw [h2, Sym2.mem_iff] at hv
        rcases hv with rfl | rfl
        · exact ⟨y, h1, h3⟩
        · exact ⟨x, h1.symm, by rw [Sym2.eq_swap]; exact h3⟩
      obtain ⟨w, h1, h2⟩ := key e (Finset.mem_filter.1 he).2 hve
      obtain ⟨w', h1', h2'⟩ := key f (Finset.mem_filter.1 hf).2 hvf
      have := (hM1 (hM2 (Sum.inl v))).unique h1 h1'
      rw [h2, h2', Sum.inl.inj this]
    · intro v hv
      obtain ⟨w, hw, -⟩ := hM1 (hM2 (Sum.inl v))
      obtain ⟨-, h | ⟨h, -⟩⟩ := hw.adj_sub
      · obtain ⟨u, w', h1, rfl, g, hg, hg'⟩ := h
        obtain rfl := Sum.inl.inj h1
        have := hγ s(v, w') ⟨g, hg, hg'⟩
        exact ⟨γ s(v, w'), Finset.mem_filter.2 ⟨this.1, v, w', hw, this.2, rfl⟩, by simp [this.2]⟩
      · exact absurd hv (h v rfl)
  · right
    push Not at hpm
    obtain ⟨U, P, hUP, hP, hPd⟩ := tutte_sets _ (by
      rw [Fintype.card_sum, Fintype.card_fin]; exact ⟨_, rfl⟩) hpm
    have hD0 := hD
    -- all but one of the sets lie in `T`
    set P' := P.filter fun C => ∀ x ∈ C, ∃ u ∈ T, x = Sum.inl u with hP'
    have hP'c : U.card + 1 ≤ P'.card := by
      have h1 : (P.filter fun C => ¬ ∀ x ∈ C, ∃ u ∈ T, x = Sum.inl u).card ≤ 1 := by
        rw [Finset.card_le_one]
        intro C hC C' hC'
        rw [Finset.mem_filter] at hC hC'
        obtain ⟨hC, hx⟩ := hC
        obtain ⟨hC', hy⟩ := hC'
        push Not at hx hy
        obtain ⟨x, hxC, hx⟩ := hx
        obtain ⟨y, hyC, hy⟩ := hy
        by_cases hxy : x = y
        · subst hxy; exact hPd C hC C' hC' x hxC hyC
        · rcases (hP C hC).2.2 x hxC y ⟨hxy, Or.inr ⟨fun u h h' => hx u h' h,
            fun u h h' => hy u h' h⟩⟩ with h | h
          · exact hPd C hC C' hC' y h hyC
          · exact absurd h ((hP C' hC').2.1 y hyC)
      have h2 := Finset.card_filter_add_card_filter_not (s := P)
        (fun C => ∀ x ∈ C, ∃ u ∈ T, x = Sum.inl u)
      have h3 : P'.card + _ = P.card := h2
      omega
    let t : Finset (V ⊕ Fin (Fintype.card V)) → Finset V :=
      fun C => Finset.univ.filter fun v => Sum.inl v ∈ C
    have ht : ∀ C v, v ∈ t C ↔ Sum.inl v ∈ C := by intro C v; simp [t]
    have hmemP : ∀ C ∈ P', C ∈ P ∧ ∀ x ∈ C, ∃ u ∈ T, x = Sum.inl u := fun C hC =>
      Finset.mem_filter.1 hC
    have htT : ∀ C ∈ P', t C ⊆ T := by
      intro C hC v hv
      obtain ⟨u, hu, h⟩ := (hmemP C hC).2 _ ((ht C v).1 hv)
      rwa [Sum.inl.inj h]
    have htc : ∀ C ∈ P', (t C).card = C.card := by
      intro C hC
      rw [← Finset.card_map (Function.Embedding.inl : V ↪ V ⊕ Fin (Fintype.card V))]
      congr 1
      ext x
      rw [Finset.mem_map]
      constructor
      · rintro ⟨v, hv, rfl⟩; exact (ht C v).1 hv
      · intro hx
        obtain ⟨u, -, rfl⟩ := (hmemP C hC).2 x hx
        exact ⟨u, (ht C u).2 hx, rfl⟩
    -- an edge at such a set stays inside or goes to `U`
    have hedge : ∀ C ∈ P', ∀ g ∈ F, ∀ v w, n g = s(v, w) → v ∈ t C → w ∈ t C ∨ Sum.inl w ∈ U := by
      intro C hC g hg v w hgvw hv
      have hne : v ≠ w := by
        rintro rfl; exact hloop g hg (by rw [hgvw]; simp)
      rcases (hP C (hmemP C hC).1).2.2 _ ((ht C v).1 hv) (Sum.inl w)
        ⟨fun h => hne (Sum.inl.inj h), Or.inl ⟨v, w, rfl, rfl, g, hg, hgvw⟩⟩ with h | h
      · exact Or.inl ((ht C w).2 h)
      · exact Or.inr h
    have hUV : ∀ C ∈ P', ∀ v ∈ t C, Sum.inl v ∉ U := fun C hC v hv =>
      (hP C (hmemP C hC).1).2.1 _ ((ht C v).1 hv)
    -- cut edges
    have hcut : ∀ C ∈ P', ∀ g ∈ cut F n (t C), ∃ v w, n g = s(v, w) ∧ v ∈ t C ∧ Sum.inl w ∈ U := by
      intro C hC g hg
      obtain ⟨hgF, ⟨v, hv, hvC⟩, w, hw, hwC⟩ := mem_cut.1 hg
      obtain ⟨w', hw'⟩ := hv
      have hww : w = w' := by
        rw [hw', Sym2.mem_iff] at hw
        rcases hw with rfl | rfl
        · exact absurd hvC hwC
        · rfl
      subst hww
      refine ⟨v, w, hw', hvC, ?_⟩
      rcases hedge C hC g hgF v w hw' hvC with h | h
      · exact absurd h hwC
      · exact h
    obtain ⟨C, hC, hCc⟩ : ∃ C ∈ P', (cut F n (t C)).card < D := by
      by_contra hcon
      push Not at hcon
      have h1 : P'.card * D ≤ (P'.biUnion fun C => cut F n (t C)).card := by
        rw [Finset.card_biUnion]
        · calc P'.card * D = ∑ _C ∈ P', D := by simp
            _ ≤ _ := Finset.sum_le_sum hcon
        · intro C hC C' hC' hne
          change Disjoint (cut F n (t C)) (cut F n (t C'))
          rw [Finset.disjoint_left]
          intro g hg hg'
          obtain ⟨v, w, h1, h2, h3⟩ := hcut C hC g hg
          obtain ⟨v', w', h1', h2', h3'⟩ := hcut C' hC' g hg'
          rw [h1, Sym2.eq_iff] at h1'
          rcases h1' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hne (hPd C (hmemP C hC).1 C' (hmemP C' hC').1 _ ((ht _ _).1 h2) ((ht _ _).1 h2'))
          · exact hUV C hC _ h2 h3'
      have h2 : (P'.biUnion fun C => cut F n (t C)) ⊆
          (Finset.univ.filter fun w : V => Sum.inl w ∈ U).biUnion fun w => inc F n w := by
        intro g hg
        obtain ⟨C, hC, hg⟩ := Finset.mem_biUnion.1 hg
        obtain ⟨v, w, h1, h2, h3⟩ := hcut C hC g hg
        exact Finset.mem_biUnion.2 ⟨w, by simpa using h3,
          mem_inc.2 ⟨(mem_cut.1 hg).1, by simp [h1]⟩⟩
      have h3 := (Finset.card_le_card h2).trans (Finset.card_biUnion_le_card_mul _ _ D
        fun w _ => hdeg w)
      have h4 : (Finset.univ.filter fun w : V => Sum.inl w ∈ U).card ≤ U.card :=
        Finset.card_le_card_of_injOn Sum.inl (fun w hw => by simpa using hw)
          (Sum.inl_injective.injOn)
      have h5 := Nat.mul_le_mul_right D h4
      have h6 := Nat.mul_le_mul_right D hP'c
      have h7 := h6.trans (h1.trans (h3.trans h5))
      have h8 := Nat.le_of_mul_le_mul_right h7 (by omega)
      omega
    refine ⟨t C, htT C hC, by rw [htc C hC]; exact (hP C (hmemP C hC).1).1, hCc, ?_⟩
    by_cases h0 : (cut F n (t C)).card = 0
    · exact Or.inl h0
    right
    obtain ⟨g, hg⟩ := Finset.card_pos.1 (Nat.pos_of_ne_zero h0)
    obtain ⟨v, w, -, -, hw⟩ := hcut C hC g hg
    have hU : 0 < U.card := Finset.card_pos.2 ⟨_, hw⟩
    obtain ⟨C', hC', hne⟩ : ∃ C' ∈ P', C' ≠ C := by
      by_contra hcon
      push Not at hcon
      have := Finset.card_le_card
        (show P' ⊆ {C} from fun x hx => Finset.mem_singleton.2 (hcon x hx))
      rw [Finset.card_singleton] at this
      omega
    obtain ⟨x, hx⟩ := Finset.card_pos.1 (hP C' (hmemP C' hC').1).1.pos
    obtain ⟨u, huT, rfl⟩ := (hmemP C' hC').2 x hx
    have hu := hT u huT
    obtain ⟨g', hg'⟩ := Finset.card_pos.1 (show 0 < (inc F n u).card by unfold deg at hu; omega)
    obtain ⟨hgF, y, hy⟩ := mem_inc.1 hg'
    refine ⟨g', hgF, ?_⟩
    have hdis : ∀ z, z ∈ t C → z ∈ t C' → False := fun z h1 h2 =>
      hne (hPd C' (hmemP C' hC').1 C (hmemP C hC).1 _ ((ht _ _).1 h2) ((ht _ _).1 h1))
    intro z hz hzC
    rw [hy, Sym2.mem_iff] at hz
    rcases hz with rfl | rfl
    · exact hdis _ hzC ((ht _ _).2 hx)
    · rcases hedge C' hC' g' hgF _ _ hy ((ht _ _).2 hx) with h | h
      · exact hdis _ hzC h
      · exact hUV C hC _ hzC h

end Tutte

/-! ### Gluing along a small cut -/

section Glue

/-- The arithmetic behind the choice of the permutation. -/
lemma glue_arith {d t m s n : ℕ} (ht : t + 1 ≤ d) (hm : 1 ≤ m) (hmt : m ≤ t)
    (hn : n + t = (d + 1) * d + 1) (h1 : n < s + m * d) (h2 : m * s ≤ t * d) : False := by
  obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le hm
  obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le hmt
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le ht
  have h3 := Nat.mul_le_mul_left (1 + a) (Nat.succ_le_of_lt h1)
  nlinarith [Nat.zero_le (a * b), Nat.zero_le (a * r), Nat.zero_le (b * r), Nat.zero_le (a * a),
    Nat.zero_le (a * b * (1 + a + b + 1 + r)), Nat.zero_le (a * a * r), Nat.zero_le (a * b * r)]

/-- There is a permutation of the colours which matches the colours on the cut edges `X` and
separates the colours `A e` and `B e` at the two ends of every cut edge `e`. -/
lemma exists_perm {E : Type*} {X : Finset E} {D k : ℕ} (hk : k = D * (D - 1) + 1)
    (hX : X.card + 2 ≤ D) (c₁ c₂ : E → ℕ) (h1 : ∀ e ∈ X, c₁ e < k) (h2 : ∀ e ∈ X, c₂ e < k)
    (i1 : Set.InjOn c₁ X) (i2 : Set.InjOn c₂ X) (A B : E → Finset ℕ)
    (hA : ∀ e ∈ X, (A e).card ≤ D - 1) (hB : ∀ e ∈ X, (B e).card ≤ D - 1) :
    ∃ σ : ℕ → ℕ, (∀ x < k, σ x < k) ∧ Set.InjOn σ {x | x < k} ∧ (∀ e ∈ X, σ (c₂ e) = c₁ e) ∧
      ∀ e ∈ X, ∀ b ∈ B e, b < k → σ b ∈ A e → ∃ x ∈ X, c₂ x = b := by
  classical
  set I := Finset.range k \ X.image c₂ with hI
  set J := Finset.range k \ X.image c₁ with hJ
  have hXk : X.card ≤ k := by
    have : D * 1 ≤ D * (D - 1) := Nat.mul_le_mul_left D (by omega)
    omega
  have hIc : I.card + X.card = k := by
    rw [hI, Finset.card_sdiff_of_subset, Finset.card_image_of_injOn i2, Finset.card_range]
    · omega
    · intro x hx
      obtain ⟨e, he, rfl⟩ := Finset.mem_image.1 hx
      exact Finset.mem_range.2 (h2 e he)
  have hJc : J.card + X.card = k := by
    rw [hJ, Finset.card_sdiff_of_subset, Finset.card_image_of_injOn i1, Finset.card_range]
    · omega
    · intro x hx
      obtain ⟨e, he, rfl⟩ := Finset.mem_image.1 hx
      exact Finset.mem_range.2 (h1 e he)
  let N : ℕ → Finset E := fun b => X.filter fun e => b ∈ B e
  let t : I → Finset ℕ := fun b => J \ (N b).biUnion A
  have hall : ∀ s : Finset I, s.card ≤ (s.biUnion t).card := by
    intro s
    rcases s.eq_empty_or_nonempty with rfl | hs
    · simp
    obtain ⟨b, hb, hmin⟩ := s.exists_min_image (fun b => (N b).card) hs
    have ht1 : J.card ≤ (t b).card + (N b).card * (D - 1) := by
      have e1 := Finset.card_le_card_sdiff_add_card (s := J) (t := (N b).biUnion A)
      have e2 := Finset.card_biUnion_le_card_mul (N b) A (D - 1)
        fun e he => hA e (Finset.mem_filter.1 he).1
      exact e1.trans (Nat.add_le_add_left e2 _)
    have ht2 : (t b).card ≤ (s.biUnion t).card :=
      Finset.card_le_card (Finset.subset_biUnion_of_mem t hb)
    have hsI : s.card ≤ I.card := by
      have := Finset.card_le_univ s
      rwa [Fintype.card_coe] at this
    by_contra hcon
    push Not at hcon
    have hcnt : (N b).card * s.card ≤ X.card * (D - 1) := by
      calc (N b).card * s.card = ∑ _x ∈ s, (N b).card := by simp [mul_comm]
        _ ≤ ∑ x ∈ s, (N x).card := Finset.sum_le_sum hmin
        _ = ∑ x ∈ s, ∑ e ∈ X, if (x : ℕ) ∈ B e then 1 else 0 :=
          Finset.sum_congr rfl fun x _ => Finset.card_filter _ _
        _ = ∑ e ∈ X, ∑ x ∈ s, if (x : ℕ) ∈ B e then 1 else 0 := Finset.sum_comm
        _ ≤ ∑ _e ∈ X, (D - 1) := by
          apply Finset.sum_le_sum
          intro e he
          rw [← Finset.card_filter]
          refine le_trans ?_ (hB e he)
          exact Finset.card_le_card_of_injOn Subtype.val (fun x hx => (Finset.mem_filter.1 hx).2)
            Subtype.val_injective.injOn
        _ = X.card * (D - 1) := by simp
    rcases Nat.eq_zero_or_pos (N b).card with h0 | h0
    · rw [h0] at ht1; omega
    · refine glue_arith (d := D - 1) (t := X.card) (m := (N b).card) (s := s.card) (n := J.card)
        (by omega) h0 (Finset.card_filter_le _ _) ?_ (by omega) hcnt
      rw [hJc, hk, Nat.sub_add_cancel (show 1 ≤ D by omega)]
  obtain ⟨f, hf1, hf2⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective t).1 hall
  have hfJ : ∀ b, f b ∈ J := fun b => (Finset.mem_sdiff.1 (hf2 b)).1
  have hinv : ∀ b, ∃ x, (∃ e ∈ X, c₂ e = b) → (∃ e ∈ X, c₂ e = b ∧ c₁ e = x) := by
    intro b
    by_cases h : ∃ e ∈ X, c₂ e = b
    · obtain ⟨e, he, rfl⟩ := h
      exact ⟨c₁ e, fun _ => ⟨e, he, rfl, rfl⟩⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  choose g hg using hinv
  have hgX : ∀ e ∈ X, g (c₂ e) = c₁ e := by
    intro e he
    obtain ⟨e', he', h3, h4⟩ := hg (c₂ e) ⟨e, he, rfl⟩
    rw [← h4, i2 he' he h3]
  let σ : ℕ → ℕ := fun b => if h : b ∈ I then f ⟨b, h⟩ else g b
  have hσI : ∀ b (h : b ∈ I), σ b = f ⟨b, h⟩ := fun b h => by simp [σ, h]
  have hσX : ∀ e ∈ X, σ (c₂ e) = c₁ e := by
    intro e he
    have : c₂ e ∉ I := fun h => (Finset.mem_sdiff.1 h).2 (Finset.mem_image_of_mem _ he)
    simp only [σ, this, dite_false]
    exact hgX e he
  have hsplit : ∀ b < k, b ∈ I ∨ ∃ e ∈ X, c₂ e = b := by
    intro b hb
    by_cases h : b ∈ I
    · exact Or.inl h
    · right
      rw [hI, Finset.mem_sdiff, not_and, not_not] at h
      simpa using h (Finset.mem_range.2 hb)
  refine ⟨σ, ?_, ?_, hσX, ?_⟩
  · intro b hb
    rcases hsplit b hb with h | ⟨e, he, rfl⟩
    · rw [hσI b h]
      exact Finset.mem_range.1 (Finset.mem_sdiff.1 (hfJ _)).1
    · rw [hσX e he]; exact h1 e he
  · intro a ha b hb hab
    rcases hsplit a ha with h | ⟨e, he, rfl⟩ <;> rcases hsplit b hb with h' | ⟨e', he', rfl⟩
    · rw [hσI a h, hσI b h'] at hab
      exact congrArg Subtype.val (hf1 hab)
    · rw [hσI a h, hσX e' he'] at hab
      exact absurd (Finset.mem_image.2 ⟨e', he', hab.symm⟩) (Finset.mem_sdiff.1 (hfJ _)).2
    · rw [hσI b h', hσX e he] at hab
      exact absurd (Finset.mem_image.2 ⟨e, he, hab⟩) (Finset.mem_sdiff.1 (hfJ _)).2
    · rw [hσX e he, hσX e' he'] at hab
      rw [i1 he he' hab]
  · intro e he b hb hbk hbA
    rcases hsplit b hbk with h | h
    · exfalso
      rw [hσI b h] at hbA
      exact (Finset.mem_sdiff.1 (hf2 ⟨b, h⟩)).2
        (Finset.mem_biUnion.2 ⟨e, Finset.mem_filter.2 ⟨he, hb⟩, hbA⟩)
    · exact h

variable {V E : Type*} [DecidableEq V]

/-- The map which contracts the outside of `C` to `z`. -/
def con (C : Finset V) (z v : V) : V := if v ∈ C then v else z

lemma con_in {C : Finset V} {z v : V} (h : v ∈ C) : con C z v = v := by simp [con, h]
lemma con_out {C : Finset V} {z v : V} (h : v ∉ C) : con C z v = z := by simp [con, h]

/-- Colourings of the two contracted multigraphs which agree on the cut, and which use a common
colour at the two ends of a cut edge only if it is the colour of a cut edge, fit together. -/
lemma glue_core {F F₁ F₂ : Finset E} {n : E → Sym2 V} {C C' : Finset V} {z z' : V} {c : E → ℕ}
    (hCC : ∀ v, v ∈ C' ↔ v ∉ C)
    (hF₁ : ∀ g, g ∈ F₁ ↔ g ∈ F ∧ ∃ v ∈ n g, v ∈ C)
    (hF₂ : ∀ g, g ∈ F₂ ↔ g ∈ F ∧ ∃ v ∈ n g, v ∈ C')
    (s₁ : Star F₁ (fun e => (n e).map (con C z)) c)
    (s₂ : Star F₂ (fun e => (n e).map (con C' z')) c)
    (hsep : ∀ a ∈ F₁, ∀ b ∈ F₂, ∀ e ∈ F₁, e ∈ F₂ → ∀ u v, n e = s(u, v) → u ∈ C → v ∈ C' →
      u ∈ n a → v ∈ n b → c a = c b → ∃ x ∈ F₁, x ∈ F₂ ∧ c x = c a) : Star F n c := by
  have m1 : ∀ {e v}, v ∈ n e → con C z v ∈ (n e).map (con C z) := fun h =>
    Sym2.mem_map.2 ⟨_, h, rfl⟩
  have m2 : ∀ {e v}, v ∈ n e → con C' z' v ∈ (n e).map (con C' z') := fun h =>
    Sym2.mem_map.2 ⟨_, h, rfl⟩
  have a1 : ∀ {e v}, e ∈ F → v ∈ n e → v ∈ C → e ∈ F₁ := fun h h' h'' => (hF₁ _).2 ⟨h, _, h', h''⟩
  have a2 : ∀ {e v}, e ∈ F → v ∈ n e → v ∉ C → e ∈ F₂ := fun h h' h'' =>
    (hF₂ _).2 ⟨h, _, h', (hCC _).2 h''⟩
  have x1 : ∀ {x}, x ∈ F₁ → x ∈ F₂ → z ∈ (n x).map (con C z) := by
    intro x _ h
    obtain ⟨v, hv, hv'⟩ := ((hF₂ x).1 h).2
    have := m1 hv
    rwa [con_out ((hCC v).1 hv')] at this
  have x2 : ∀ {x}, x ∈ F₁ → x ∈ F₂ → z' ∈ (n x).map (con C' z') := by
    intro x h _
    obtain ⟨v, hv, hv'⟩ := ((hF₁ x).1 h).2
    have := m2 hv
    rwa [con_out (fun h => (hCC v).1 h hv')] at this
  have all1 : ∀ e₁ ∈ F₁, ∀ e₂ ∈ F₁, ∀ e₃ ∈ F₁, ∀ e₄ ∈ F₁, ∀ u v w, u ∈ n e₁ →
      n e₂ = s(u, v) → n e₃ = s(v, w) → w ∈ n e₄ → e₁ ≠ e₃ → e₂ ≠ e₄ → c e₁ = c e₃ →
      c e₂ ≠ c e₄ := by
    intro e₁ h₁ e₂ h₂ e₃ h₃ e₄ h₄ u v w hu h2 h3 hw
    exact s₁.star e₁ h₁ e₂ h₂ e₃ h₃ e₄ h₄ (con C z u) (con C z v) (con C z w) (m1 hu)
      (by simp [h2]) (by simp [h3]) (m1 hw)
  have all2 : ∀ e₁ ∈ F₂, ∀ e₂ ∈ F₂, ∀ e₃ ∈ F₂, ∀ e₄ ∈ F₂, ∀ u v w, u ∈ n e₁ →
      n e₂ = s(u, v) → n e₃ = s(v, w) → w ∈ n e₄ → e₁ ≠ e₃ → e₂ ≠ e₄ → c e₁ = c e₃ →
      c e₂ ≠ c e₄ := by
    intro e₁ h₁ e₂ h₂ e₃ h₃ e₄ h₄ u v w hu h2 h3 hw
    exact s₂.star e₁ h₁ e₂ h₂ e₃ h₃ e₄ h₄ (con C' z' u) (con C' z' v) (con C' z' w) (m2 hu)
      (by simp [h2]) (by simp [h3]) (m2 hw)
  -- the two mixed cases
  have mix : ∀ e₁ ∈ F, ∀ e₂ ∈ F, ∀ e₃ ∈ F, ∀ e₄ ∈ F, ∀ u v w, u ∈ n e₁ → n e₂ = s(u, v) →
      n e₃ = s(v, w) → w ∈ n e₄ → e₁ ≠ e₃ → e₂ ≠ e₄ → (u ∈ C ↔ v ∈ C) → (v ∈ C ↔ w ∉ C) →
      c e₁ = c e₃ → c e₂ ≠ c e₄ := by
    intro e₁ h₁ e₂ h₂ e₃ h₃ e₄ h₄ u v w hu h2 h3 hw h13 h24 huv hvw c1 c2
    have hu2 : u ∈ n e₂ := by simp [h2]
    have hv2 : v ∈ n e₂ := by simp [h2]
    have hv3 : v ∈ n e₃ := by simp [h3]
    have hw3 : w ∈ n e₃ := by simp [h3]
    by_cases hv : v ∈ C
    · have hw' := hvw.1 hv
      have hu' := huv.2 hv
      obtain ⟨x, hx1, hx2, hx⟩ := hsep e₂ (a1 h₂ hv2 hv) e₄ (a2 h₄ hw hw') e₃ (a1 h₃ hv3 hv)
        (a2 h₃ hw3 hw') v w h3 hv ((hCC w).2 hw') hv2 hw c2
      refine s₁.star e₁ (a1 h₁ hu hu') e₂ (a1 h₂ hu2 hu') e₃ (a1 h₃ hv3 hv) x hx1 (con C z u)
        (con C z v) z (m1 hu) (by simp [h2]) (by simp [h3, con_out hw']) (x1 hx1 hx2) h13 ?_ c1
        hx.symm
      rintro rfl
      obtain ⟨y, hy, hyC⟩ := ((hF₂ _).1 hx2).2
      rw [h2, Sym2.mem_iff] at hy
      rcases hy with rfl | rfl
      · exact (hCC _).1 hyC hu'
      · exact (hCC _).1 hyC hv
    · have hw' : w ∈ C := by by_contra h; exact hv (hvw.2 h)
      have hu' : u ∉ C := fun h => hv (huv.1 h)
      obtain ⟨x, hx1, hx2, hx⟩ := hsep e₄ (a1 h₄ hw hw') e₂ (a2 h₂ hv2 hv) e₃ (a1 h₃ hw3 hw')
        (a2 h₃ hv3 hv) w v (by rw [h3, Sym2.eq_swap]) hw' ((hCC v).2 hv) hw hv2 c2.symm
      refine s₂.star e₁ (a2 h₁ hu hu') e₂ (a2 h₂ hu2 hu') e₃ (a2 h₃ hv3 hv) x hx2 (con C' z' u)
        (con C' z' v) z' (m2 hu) (by simp [h2])
        (by simp [h3, con_out (show w ∉ C' from fun h => (hCC w).1 h hw')]) (x2 hx1 hx2) h13 ?_ c1
        (c2.trans hx.symm)
      rintro rfl
      obtain ⟨y, hy, hyC⟩ := ((hF₁ _).1 hx1).2
      rw [h2, Sym2.mem_iff] at hy
      rcases hy with rfl | rfl
      · exact hu' hyC
      · exact hv hyC
  refine ⟨?_, ?_⟩
  · intro e he f hf hne v hve hvf
    by_cases hv : v ∈ C
    · exact s₁.proper e (a1 he hve hv) f (a1 hf hvf hv) hne _ (m1 hve) (m1 hvf)
    · exact s₂.proper e (a2 he hve hv) f (a2 hf hvf hv) hne _ (m2 hve) (m2 hvf)
  · intro e₁ h₁ e₂ h₂ e₃ h₃ e₄ h₄ u v w hu h2 h3 hw h13 h24 c1 c2
    have hu2 : u ∈ n e₂ := by simp [h2]
    have hw3 : w ∈ n e₃ := by simp [h3]
    by_cases huw : u ∈ C ↔ w ∈ C
    · by_cases hu' : u ∈ C
      · have hw' := huw.1 hu'
        exact all1 e₁ (a1 h₁ hu hu') e₂ (a1 h₂ hu2 hu') e₃ (a1 h₃ hw3 hw') e₄ (a1 h₄ hw hw') u v w
          hu h2 h3 hw h13 h24 c1 c2
      · have hw' : w ∉ C := fun h => hu' (huw.2 h)
        exact all2 e₁ (a2 h₁ hu hu') e₂ (a2 h₂ hu2 hu') e₃ (a2 h₃ hw3 hw') e₄ (a2 h₄ hw hw') u v w
          hu h2 h3 hw h13 h24 c1 c2
    · by_cases huv : u ∈ C ↔ v ∈ C
      · exact mix e₁ h₁ e₂ h₂ e₃ h₃ e₄ h₄ u v w hu h2 h3 hw h13 h24 huv (by tauto) c1 c2
      · exact mix e₄ h₄ e₃ h₃ e₂ h₂ e₁ h₁ w v u hw (by rw [h3, Sym2.eq_swap])
          (by rw [h2, Sym2.eq_swap]) hu h24.symm h13.symm (by tauto) (by tauto) c2.symm c1.symm

omit [DecidableEq V] in
lemma Star.recolor {F : Finset E} {n : E → Sym2 V} {c c' : E → ℕ} (h : Star F n c)
    (h1 : ∀ e ∈ F, ∀ f ∈ F, c' e = c' f → c e = c f) : Star F n c' :=
  ⟨fun e he f hf hne v hv hv' hc => h.proper e he f hf hne v hv hv' (h1 e he f hf hc),
    fun e₁ h₁ e₂ h₂ e₃ h₃ e₄ h₄ u v w a1 a2 a3 a4 a5 a6 a7 a8 =>
      h.star e₁ h₁ e₂ h₂ e₃ h₃ e₄ h₄ u v w a1 a2 a3 a4 a5 a6 (h1 _ h₁ _ h₃ a7) (h1 _ h₂ _ h₄ a8)⟩

/-- Star edge colourings can be glued along a small cut. -/
theorem glue {F F₁ F₂ : Finset E} {n : E → Sym2 V} {C C' : Finset V} {z z' : V}
    {D k : ℕ} (hk : k = D * (D - 1) + 1) (hcut : (cut F n C).card + 2 ≤ D)
    (hdeg : ∀ v, deg F n v ≤ D) (hCC : ∀ v, v ∈ C' ↔ v ∉ C)
    (hF₁ : ∀ g, g ∈ F₁ ↔ g ∈ F ∧ ∃ v ∈ n g, v ∈ C)
    (hF₂ : ∀ g, g ∈ F₂ ↔ g ∈ F ∧ ∃ v ∈ n g, v ∈ C') {c₁ c₂ : E → ℕ}
    (s₁ : Star F₁ (fun e => (n e).map (con C z)) c₁) (h₁ : ∀ e ∈ F₁, c₁ e < k)
    (s₂ : Star F₂ (fun e => (n e).map (con C' z')) c₂) (h₂ : ∀ e ∈ F₂, c₂ e < k) :
    ∃ c, (∀ e ∈ F, c e < k) ∧ Star F n c := by
  classical
  have hX : ∀ g, g ∈ cut F n C ↔ g ∈ F₁ ∧ g ∈ F₂ := by
    intro g
    rw [mem_cut, hF₁, hF₂]
    constructor
    · rintro ⟨a, b, v, hv, hv'⟩
      exact ⟨⟨a, b⟩, a, v, hv, (hCC v).2 hv'⟩
    · rintro ⟨⟨a, b⟩, -, v, hv, hv'⟩
      exact ⟨a, b, v, hv, (hCC v).1 hv'⟩
  have hends : ∀ e, ∃ u v, e ∈ cut F n C → n e = s(u, v) ∧ u ∈ C ∧ v ∉ C := by
    intro e
    by_cases he : e ∈ cut F n C
    · obtain ⟨-, ⟨u, hu, hu'⟩, w, hw, hw'⟩ := mem_cut.1 he
      obtain ⟨v, hv⟩ := hu
      refine ⟨u, v, fun _ => ⟨hv, hu', ?_⟩⟩
      rw [hv, Sym2.mem_iff] at hw
      rcases hw with rfl | rfl
      · exact absurd hu' hw'
      · exact hw'
    · obtain ⟨u, v, -⟩ : ∃ u v, n e = s(u, v) := by
        induction n e using Sym2.ind with | _ u v => exact ⟨u, v, rfl⟩
      exact ⟨u, v, fun h => absurd h he⟩
  choose p r hpr using hends
  have hz1 : ∀ e ∈ cut F n C, z ∈ (n e).map (con C z) := by
    intro e he
    obtain ⟨h1, h2, h3⟩ := hpr e he
    rw [h1, Sym2.map_mk, con_out h3]; simp
  have hz2 : ∀ e ∈ cut F n C, z' ∈ (n e).map (con C' z') := by
    intro e he
    obtain ⟨h1, h2, h3⟩ := hpr e he
    rw [h1, Sym2.map_mk, con_out (show p e ∉ C' from fun h => (hCC _).1 h h2)]; simp
  have hcard : ∀ e v, e ∈ F → v ∈ n e → ((inc F n v).erase e).card ≤ D - 1 := by
    intro e v he hv
    rw [Finset.card_erase_of_mem (mem_inc.2 ⟨he, hv⟩)]
    exact Nat.sub_le_sub_right (hdeg v) 1
  obtain ⟨σ, q1, q2, q3, q4⟩ := exists_perm (X := cut F n C) hk hcut c₁ c₂
    (fun e he => h₁ e ((hX e).1 he).1) (fun e he => h₂ e ((hX e).1 he).2)
    (by
      intro a ha b hb hab
      by_contra hne
      exact s₁.proper a ((hX a).1 ha).1 b ((hX b).1 hb).1 hne z (hz1 a ha) (hz1 b hb) hab)
    (by
      intro a ha b hb hab
      by_contra hne
      exact s₂.proper a ((hX a).1 ha).2 b ((hX b).1 hb).2 hne z' (hz2 a ha) (hz2 b hb) hab)
    (fun e => ((inc F n (p e)).erase e).image c₁) (fun e => ((inc F n (r e)).erase e).image c₂)
    (fun e he => Finset.card_image_le.trans
      (hcard e _ (mem_cut.1 he).1 (by rw [(hpr e he).1]; simp)))
    (fun e he => Finset.card_image_le.trans
      (hcard e _ (mem_cut.1 he).1 (by rw [(hpr e he).1]; simp)))
  let c : E → ℕ := fun g => if g ∈ F₁ then c₁ g else σ (c₂ g)
  have e1 : ∀ g ∈ F₁, c g = c₁ g := fun g hg => by simp [c, hg]
  have e2 : ∀ g ∈ F₂, c g = σ (c₂ g) := by
    intro g hg
    by_cases h : g ∈ F₁
    · rw [e1 g h, q3 g ((hX g).2 ⟨h, hg⟩)]
    · simp [c, h]
  have hcov : ∀ g ∈ F, g ∈ F₁ ∨ g ∈ F₂ := by
    intro g hg
    obtain ⟨v, hv⟩ : ∃ v, v ∈ n g := by
      induction n g using Sym2.ind with | _ u v => exact ⟨u, by simp⟩
    by_cases h : v ∈ C
    · exact Or.inl ((hF₁ g).2 ⟨hg, v, hv, h⟩)
    · exact Or.inr ((hF₂ g).2 ⟨hg, v, hv, (hCC v).2 h⟩)
  refine ⟨c, ?_, glue_core hCC hF₁ hF₂ (s₁.recolor ?_) (s₂.recolor ?_) ?_⟩
  · intro g hg
    rcases hcov g hg with h | h
    · rw [e1 g h]; exact h₁ g h
    · rw [e2 g h]; exact q1 _ (h₂ g h)
  · intro a ha b hb hab
    rwa [e1 a ha, e1 b hb] at hab
  · intro a ha b hb hab
    rw [e2 a ha, e2 b hb] at hab
    exact q2 (h₂ a ha) (h₂ b hb) hab
  · intro a ha b hb e he he' u v huv hu hv hua hvb hab
    have hv := (hCC v).1 hv
    by_cases hae : a = e
    · exact ⟨e, he, he', by rw [hae]⟩
    by_cases hbe : b = e
    · exact ⟨e, he, he', by rw [hab, hbe]⟩
    have hec := (hX e).2 ⟨he, he'⟩
    obtain ⟨h1, h2, h3⟩ := hpr e hec
    have huv' : u = p e ∧ v = r e := by
      rw [huv, Sym2.eq_iff] at h1
      rcases h1 with h | ⟨rfl, rfl⟩
      · exact h
      · exact absurd hu h3
    obtain ⟨rfl, rfl⟩ := huv'
    obtain ⟨x, hx, hx'⟩ := q4 e hec (c₂ b)
      (Finset.mem_image_of_mem _ (Finset.mem_erase.2 ⟨hbe, mem_inc.2 ⟨((hF₂ b).1 hb).1, hvb⟩⟩))
      (h₂ b hb) (by
        rw [← e2 b hb, ← hab, e1 a ha]
        exact Finset.mem_image_of_mem _
          (Finset.mem_erase.2 ⟨hae, mem_inc.2 ⟨((hF₁ a).1 ha).1, hua⟩⟩))
    have hx2 := (hX x).1 hx
    exact ⟨x, hx2.1, hx2.2, by rw [e2 x hx2.2, hx', ← e2 b hb, hab]⟩

end Glue

/-! ### Assigning colours to a star -/

section Assign

variable {ι : Type*} [Fintype ι]

/-- The conclusion of the assignment lemma: colours `f i ∈ P i`, all different and without a swap
`f i = μ j`, `f j = μ i`. One index `s` may be left out, but then `μ s` is not used. -/
def Assign (P : ι → Finset ℕ) (μ : ι → ℕ) : Prop :=
  ∃ (f : ι → ℕ) (s : Option ι), (∀ i, s ≠ some i → f i ∈ P i) ∧
    (∀ i j, s ≠ some i → s ≠ some j → f i = f j → i = j) ∧
    (∀ i j, s ≠ some i → s ≠ some j → f i = μ j → f j ≠ μ i) ∧
    ∀ i j, s = some i → j ≠ i → f j ≠ μ i

/-- The indices which take part in a swap. -/
noncomputable def Sw (f μ : ι → ℕ) : Finset ι := by
  classical exact Finset.univ.filter fun i => ∃ j, f i = μ j ∧ f j = μ i

lemma mem_Sw {f μ : ι → ℕ} {i : ι} : i ∈ Sw f μ ↔ ∃ j, f i = μ j ∧ f j = μ i := by
  classical
  simp [Sw]

/-- A swap is removed if one of its members has an unused colour. -/
lemma improve {P : ι → Finset ℕ} {μ f : ι → ℕ} (hμ : ∀ i, μ i ∉ P i) (hf : Function.Injective f)
    (hfP : ∀ i, f i ∈ P i) {i : ι} (hi : i ∈ Sw f μ) {y : ℕ} (hy : y ∈ P i) (hy' : ∀ j, f j ≠ y) :
    ∃ g : ι → ℕ, Function.Injective g ∧ (∀ i, g i ∈ P i) ∧ (Sw g μ).card < (Sw f μ).card := by
  classical
  obtain ⟨j, h1, h2⟩ := mem_Sw.1 hi
  have hij : j ≠ i := by rintro rfl; exact hμ j (h1 ▸ hfP j)
  refine ⟨Function.update f i y, ?_, ?_, ?_⟩
  · intro a b hab
    by_cases ha : a = i <;> by_cases hb : b = i
    · rw [ha, hb]
    · subst ha; rw [Function.update_self, Function.update_of_ne hb] at hab
      exact absurd hab.symm (hy' b)
    · subst hb; rw [Function.update_self, Function.update_of_ne ha] at hab
      exact absurd hab (hy' a)
    · rw [Function.update_of_ne ha, Function.update_of_ne hb] at hab
      exact hf hab
  · intro a
    by_cases ha : a = i
    · subst ha; simpa using hy
    · rw [Function.update_of_ne ha]; exact hfP a
  · apply Finset.card_lt_card
    have hni : i ∉ Sw (Function.update f i y) μ := by
      intro h
      obtain ⟨k, h3, h4⟩ := mem_Sw.1 h
      rw [Function.update_self] at h3
      by_cases hk : k = i
      · subst hk; exact hμ k (h3 ▸ hy)
      · rw [Function.update_of_ne hk, ← h2] at h4
        have := hf h4
        subst this
        exact hy' i (h1.trans h3.symm)
    refine ⟨?_, fun h => hni (h hi)⟩
    intro a ha
    obtain ⟨k, h3, h4⟩ := mem_Sw.1 ha
    have hai : a ≠ i := fun h => hni (h ▸ ha)
    rw [Function.update_of_ne hai] at h3
    by_cases hk : k = i
    · subst hk
      rw [Function.update_self] at h4
      rw [← h2] at h3
      have := hf h3
      subst this
      exact absurd (h1.trans h4.symm) (hy' _)
    · rw [Function.update_of_ne hk] at h4
      exact mem_Sw.2 ⟨k, h3, h4⟩

omit [Fintype ι] in
/-- A bijection between two finite sets of the same size, as a total function. -/
lemma exists_match {A : Finset ι} {B : Finset ℕ} (h : A.card ≤ B.card) :
    ∃ g : ι → ℕ, (∀ i ∈ A, g i ∈ B) ∧ Set.InjOn g A := by
  classical
  obtain ⟨e⟩ : Nonempty (A ↪ B) := by
    rw [Function.Embedding.nonempty_iff_card_le]; simpa using h
  refine ⟨fun i => if h : i ∈ A then e ⟨i, h⟩ else 0, ?_, ?_⟩
  · intro i hi; simp [hi]
  · intro i hi j hj hij
    have hi : i ∈ A := hi
    have hj : j ∈ A := hj
    simp only [hi, hj, dite_true] at hij
    exact congrArg Subtype.val (e.injective (Subtype.ext hij))

/-- The case in which every list misses at most one element of a set `R` of the right size. -/
lemma assign_tight {P : ι → Finset ℕ} {μ ρ : ι → ℕ} {R : Finset ℕ} (h3 : 3 ≤ R.card)
    (hR : Fintype.card ι = R.card) (hρ : ∀ i, ρ i ∈ R) (hP : ∀ i, R.erase (ρ i) ⊆ P i)
    (hμ : ∀ i, μ i ∈ R → μ i = ρ i) : Assign P μ := by
  classical
  by_cases hV : ∃ r t, r ≠ t ∧ r ∈ R ∧ t ∈ R ∧ ∀ i, ρ i = r ∨ ρ i = t
  · -- two values
    obtain ⟨r, t, hrt, hr, ht, hall, i₀, i₁, hi, h0, h1⟩ : ∃ r t, r ≠ t ∧ r ∈ R ∧ t ∈ R ∧
        (∀ i, ρ i = r ∨ ρ i = t) ∧ ∃ i₀ i₁, i₀ ≠ i₁ ∧ ρ i₀ = r ∧ ρ i₁ = r := by
      obtain ⟨r, t, hrt, hr, ht, hall⟩ := hV
      by_cases hc : 1 < (Finset.univ.filter fun i => ρ i = r).card
      · obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.1 hc
        exact ⟨r, t, hrt, hr, ht, hall, a, b, hab, (Finset.mem_filter.1 ha).2,
          (Finset.mem_filter.1 hb).2⟩
      · have h4 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset ι))
          (fun i => ρ i = r)
        rw [Finset.card_univ] at h4
        obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.1
          (show 1 < (Finset.univ.filter fun i => ¬ ρ i = r).card by omega)
        exact ⟨t, r, hrt.symm, ht, hr, fun i => (hall i).symm, a, b, hab,
          (hall a).resolve_left (Finset.mem_filter.1 ha).2,
          (hall b).resolve_left (Finset.mem_filter.1 hb).2⟩
    obtain ⟨g, g1, g2⟩ := exists_match (A := (Finset.univ.erase i₀).erase i₁)
      (B := (R.erase r).erase t) (by
        rw [Finset.card_erase_of_mem (by simp [hi.symm]), Finset.card_erase_of_mem (by simp),
          Finset.card_erase_of_mem (by simp [hrt.symm, ht]), Finset.card_erase_of_mem hr,
          Finset.card_univ, hR])
    have g1' : ∀ i, i ≠ i₀ → i ≠ i₁ → g i ≠ r ∧ g i ≠ t ∧ g i ∈ R := by
      intro i h h'
      have := g1 i (by simp [h, h'])
      simp only [Finset.mem_erase] at this
      tauto
    have hf1 : ∀ i, i ≠ i₁ → Function.update g i₁ t i = g i := fun i h =>
      Function.update_of_ne h _ _
    have hf2 : Function.update g i₁ t i₁ = t := Function.update_self _ _ _
    have hval : ∀ i, i ≠ i₀ → Function.update g i₁ t i ∈ R ∧ Function.update g i₁ t i ≠ r ∧
        (Function.update g i₁ t i = t → i = i₁) := by
      intro i h
      by_cases h' : i = i₁
      · subst h'; rw [hf2]; exact ⟨ht, hrt.symm, fun _ => rfl⟩
      · rw [hf1 i h']
        have := g1' i h h'
        exact ⟨this.2.2, this.1, fun h => absurd h this.2.1⟩
    have hs : ∀ i, some i₀ ≠ some i → i ≠ i₀ := fun i h h' => h (by rw [h'])
    refine ⟨Function.update g i₁ t, some i₀, ?_, ?_, ?_, ?_⟩
    · intro i hsi
      have h := hval i (hs i hsi)
      apply hP i
      refine Finset.mem_erase.2 ⟨?_, h.1⟩
      intro h'
      rcases hall i with h'' | h''
      · exact h.2.1 (h'.trans h'')
      · have := h.2.2 (h'.trans h'')
        subst this
        exact hrt (h1.symm.trans h'')
    · intro i j hsi hsj hij
      have hi' := hs i hsi
      have hj' := hs j hsj
      by_cases h' : i = i₁
      · subst h'; rw [hf2] at hij
        exact ((hval j hj').2.2 hij.symm).symm
      · by_cases h'' : j = i₁
        · subst h''; rw [hf2] at hij
          exact (hval i hi').2.2 hij
        · rw [hf1 i h', hf1 j h''] at hij
          exact g2 (by simp [hi', h']) (by simp [hj', h'']) hij
    · intro i j hsi hsj hij hji
      have hvi := hval i (hs i hsi)
      have hvj := hval j (hs j hsj)
      have e1 := hμ j (hij ▸ hvi.1)
      have e2 := hμ i (hji ▸ hvj.1)
      rw [e1] at hij
      rw [e2] at hji
      have e3 : i = i₁ := by
        rcases hall j with h | h
        · exact absurd (hij.trans h) hvi.2.1
        · exact hvi.2.2 (hij.trans h)
      subst e3
      exact hvj.2.1 (hji.trans h1)
    · intro i j hsi hji hj
      obtain rfl := Option.some.inj hsi
      have hvj := hval j hji
      exact hvj.2.1 (by rw [hj, hμ i₀ (hj ▸ hvj.1), h0])
  · -- at least three values
    set W := Finset.univ.image ρ with hW
    have hWR : W ⊆ R := by
      intro x hx
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx
      exact hρ i
    have hWm : ∀ i, ρ i ∈ W := fun i => Finset.mem_image_of_mem _ (Finset.mem_univ i)
    have hW3 : 3 ≤ W.card := by
      by_contra hlt
      apply hV
      have h2 : W.card ≤ 2 := by omega
      obtain ⟨W', hW1, hW2, hW3⟩ := Finset.exists_subsuperset_card_eq hWR h2 (by omega)
      obtain ⟨r, t, hrt, rfl⟩ := Finset.card_eq_two.1 hW3
      exact ⟨r, t, hrt, hW2 (by simp), hW2 (by simp), fun i => by simpa using hW1 (hWm i)⟩
    obtain ⟨σ, hσ⟩ : ∃ σ : Equiv.Perm ℕ, σ.IsCycleOn W := by
      refine ⟨W.toList.formPerm, ?_⟩
      have := W.nodup_toList.isCycleOn_formPerm
      simpa using this
    have hrep : ∀ v, ∃ i, v ∈ W → ρ i = v := by
      have : Nonempty ι := Fintype.card_pos_iff.1 (by omega)
      intro v
      by_cases h : v ∈ W
      · obtain ⟨i, -, hi⟩ := Finset.mem_image.1 h
        exact ⟨i, fun _ => hi⟩
      · exact ⟨this.some, fun h' => absurd h' h⟩
    choose rep hrep using hrep
    set A := W.image rep with hA
    have hrepinj : Set.InjOn rep W := by
      intro a ha b hb hab
      rw [← hrep a ha, ← hrep b hb, hab]
    have hAc : A.card = W.card := Finset.card_image_of_injOn hrepinj
    have hAρ : ∀ i ∈ A, ∀ j ∈ A, ρ i = ρ j → i = j := by
      intro i hi j hj hij
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hi
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hj
      rw [hrep a ha, hrep b hb] at hij
      rw [hij]
    obtain ⟨g, g1, g2⟩ := exists_match (A := Finset.univ \ A) (B := R \ W) (by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_sdiff_of_subset hWR,
        Finset.card_univ, hAc, hR])
    have hσW : ∀ v ∈ W, σ v ∈ W := fun v hv => (hσ.1.mapsTo hv)
    have hσ1 : ∀ v ∈ W, σ v ≠ v := by
      intro v hv h
      have := (hσ.pow_apply_eq hv (n := 1)).1 (by simpa using h)
      have := Nat.le_of_dvd (by omega) this
      omega
    have hσ2 : ∀ v ∈ W, σ (σ v) ≠ v := by
      intro v hv h
      have := (hσ.pow_apply_eq hv (n := 2)).1 (by simpa [pow_two] using h)
      have := Nat.le_of_dvd (by omega) this
      omega
    let f : ι → ℕ := fun i => if i ∈ A then σ (ρ i) else g i
    have fA : ∀ i ∈ A, f i = σ (ρ i) := fun i hi => by simp [f, hi]
    have fB : ∀ i, i ∉ A → f i = g i ∧ g i ∈ R ∧ g i ∉ W := by
      intro i hi
      have := g1 i (by simp [hi])
      rw [Finset.mem_sdiff] at this
      exact ⟨by simp [f, hi], this⟩
    have fR : ∀ i, f i ∈ R := by
      intro i
      by_cases hi : i ∈ A
      · rw [fA i hi]; exact hWR (hσW _ (hWm i))
      · rw [(fB i hi).1]; exact (fB i hi).2.1
    have fW : ∀ i, f i ∈ W → i ∈ A := by
      intro i h
      by_contra hi
      rw [(fB i hi).1] at h
      exact (fB i hi).2.2 h
    refine ⟨f, none, ?_, ?_, ?_, by simp⟩
    · intro i _
      apply hP i
      refine Finset.mem_erase.2 ⟨?_, fR i⟩
      intro h
      have hi := fW i (h ▸ hWm i)
      rw [fA i hi] at h
      exact hσ1 _ (hWm i) h
    · intro i j _ _ hij
      by_cases hi : i ∈ A
      · have hj := fW j (by rw [← hij, fA i hi]; exact hσW _ (hWm i))
        rw [fA i hi, fA j hj] at hij
        exact hAρ i hi j hj (σ.injective hij)
      · have hj : j ∉ A := by
          intro hj
          exact hi (fW i (by rw [hij, fA j hj]; exact hσW _ (hWm j)))
        rw [(fB i hi).1, (fB j hj).1] at hij
        exact g2 (by simp [hi]) (by simp [hj]) hij
    · intro i j _ _ hij hji
      rw [hμ j (hij ▸ fR i)] at hij
      rw [hμ i (hji ▸ fR j)] at hji
      have hi := fW i (hij ▸ hWm j)
      have hj := fW j (hji ▸ hWm i)
      rw [fA i hi] at hij
      rw [fA j hj, ← hij] at hji
      exact hσ2 _ (hWm i) hji

/-- The assignment lemma. -/
theorem assign {P : ι → Finset ℕ} {μ : ι → ℕ} {D : ℕ} (h3 : 3 ≤ D) (hD : Fintype.card ι = D)
    (hP : ∀ i, D - 1 ≤ (P i).card) (hμ : ∀ i, μ i ∉ P i) : Assign P μ := by
  classical
  have hne : Nonempty ι := Fintype.card_pos_iff.1 (by omega)
  by_cases hall : ∀ s : Finset ι, s.card ≤ (s.biUnion P).card
  · obtain ⟨f, hf, hfP⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective P).1 hall
    induction hN : (Sw f μ).card using Nat.strong_induction_on generalizing f with
    | _ N ih =>
    subst hN
    by_cases h0 : Sw f μ = ∅
    · refine ⟨f, none, fun i _ => hfP i, fun i j _ _ h => hf h, ?_, by simp⟩
      intro i j _ _ h h'
      have : i ∈ Sw f μ := mem_Sw.2 ⟨j, h, h'⟩
      rw [h0] at this
      simp at this
    obtain ⟨a, ha⟩ := Finset.ne_empty_iff_nonempty.1 h0
    obtain ⟨b, hab, hba⟩ := mem_Sw.1 ha
    have hb : b ∈ Sw f μ := mem_Sw.2 ⟨a, hba, hab⟩
    have hne' : a ≠ b := by rintro rfl; exact hμ a (hab ▸ hfP a)
    set R := Finset.univ.image f with hR
    have hRc : R.card = D := by rw [hR, Finset.card_image_of_injective _ hf, Finset.card_univ, hD]
    have hfR : ∀ i, f i ∈ R := fun i => Finset.mem_image_of_mem _ (Finset.mem_univ i)
    have hstar : ∀ i ∈ Sw f μ, P i ⊆ R ∨ Assign P μ := by
      intro i hi
      by_cases h : P i ⊆ R
      · exact Or.inl h
      · right
        obtain ⟨y, hy, hy'⟩ := Finset.not_subset.1 h
        obtain ⟨g, g1, g2, g3⟩ := improve hμ hf hfP hi hy
          (fun j h => hy' (h ▸ hfR j))
        exact ih _ g3 g g1 g2 rfl
    have hfull : ∀ i j, P i ⊆ R → μ i ∈ R → j ∈ R → j ≠ μ i → j ∈ P i := by
      intro i j h1 h2 h4 h5
      have h6 : P i ⊆ R.erase (μ i) := fun x hx =>
        Finset.mem_erase.2 ⟨fun h => hμ i (h ▸ hx), h1 hx⟩
      have h7 := Finset.eq_of_subset_of_card_le h6 (by
        rw [Finset.card_erase_of_mem h2, hRc]; exact hP i)
      rw [h7]
      exact Finset.mem_erase.2 ⟨h5, h4⟩
    rcases hstar a ha with haR | h
    swap
    · exact h
    rcases hstar b hb with hbR | h
    swap
    · exact h
    -- moving a colour through `a`
    have hmove : ∀ a b, f a = μ b → f b = μ a → a ≠ b → P a ⊆ R → ∀ j, j ∉ Sw f μ → ∀ y ∈ P j,
        y ∉ R → (Assign P μ) ∨ ∃ l, l ≠ j ∧ l ≠ a ∧ l ≠ b ∧ f l = μ j ∧
          ∀ x ∈ P j, x = y ∨ (x ∈ R ∧ x ≠ f a) := by
      intro a b hab hba hne' haR j hj y hy hyR
      have ha : a ∈ Sw f μ := mem_Sw.2 ⟨b, hab, hba⟩
      have hb : b ∈ Sw f μ := mem_Sw.2 ⟨a, hba, hab⟩
      have hja : j ≠ a := fun h => hj (h ▸ ha)
      have hjb : j ≠ b := fun h => hj (h ▸ hb)
      have hyf : ∀ i, f i ≠ y := fun i h => hyR (h ▸ hfR i)
      let g := Function.update (Function.update f a (f j)) j y
      have gj : g j = y := Function.update_self _ _ _
      have ga : g a = f j := by
        change Function.update (Function.update f a (f j)) j y a = _
        rw [Function.update_of_ne hja.symm, Function.update_self]
      have go : ∀ i, i ≠ j → i ≠ a → g i = f i := by
        intro i h h'
        change Function.update (Function.update f a (f j)) j y i = _
        rw [Function.update_of_ne h, Function.update_of_ne h']
      have ginj : Function.Injective g := by
        intro x x' h
        by_cases h1 : x = j <;> by_cases h2 : x' = j
        · rw [h1, h2]
        · subst h1
          rw [gj] at h
          by_cases h4 : x' = a
          · subst h4; rw [ga] at h; exact absurd h.symm (hyf _)
          · rw [go x' h2 h4] at h; exact absurd h.symm (hyf _)
        · subst h2
          rw [gj] at h
          by_cases h4 : x = a
          · subst h4; rw [ga] at h; exact absurd h (hyf _)
          · rw [go x h1 h4] at h; exact absurd h (hyf _)
        · by_cases h4 : x = a <;> by_cases h5 : x' = a
          · rw [h4, h5]
          · subst h4; rw [ga, go x' h2 h5] at h; exact absurd (hf h).symm h2
          · subst h5; rw [ga, go x h1 h4] at h; exact absurd (hf h) h1
          · rw [go x h1 h4, go x' h2 h5] at h; exact hf h
      have gP : ∀ i, g i ∈ P i := by
        intro i
        by_cases h1 : i = j
        · subst h1; rw [gj]; exact hy
        · by_cases h2 : i = a
          · subst h2; rw [ga]
            exact hfull i _ haR (hba ▸ hfR b) (hfR j) (fun h => hjb (hf (h.trans hba.symm)))
          · rw [go i h1 h2]; exact hfP i
      have gb : g b = f b := go b hjb.symm hne'.symm
      have haS : a ∉ Sw g μ := by
        intro h
        obtain ⟨k, h1, h2⟩ := mem_Sw.1 h
        rw [← hba, ← gb] at h2
        rw [ga, ginj h2, ← hab] at h1
        exact hja (hf h1)
      have hbS : b ∉ Sw g μ := by
        intro h
        obtain ⟨k, -, h2⟩ := mem_Sw.1 h
        rw [← hab] at h2
        by_cases h1 : k = j
        · subst h1; rw [gj] at h2; exact hyf a h2.symm
        · by_cases h4 : k = a
          · subst h4; rw [ga] at h2; exact hja (hf h2)
          · rw [go k h1 h4] at h2; exact h4 (hf h2)
      have hother : ∀ i k, g i = μ k → g k = μ i → i ≠ j → k ≠ j → i ∈ Sw f μ := by
        intro i k h1 h2 hij hkj
        have hia : i ≠ a := fun h => haS (h ▸ mem_Sw.2 ⟨k, h1, h2⟩)
        have hka : k ≠ a := fun h => haS (h ▸ mem_Sw.2 ⟨i, h2, h1⟩)
        rw [go i hij hia] at h1
        rw [go k hkj hka] at h2
        exact mem_Sw.2 ⟨k, h1, h2⟩
      by_cases hjS : j ∈ Sw g μ
      · obtain ⟨l, h1, h2⟩ := mem_Sw.1 hjS
        have hlj : l ≠ j := by rintro rfl; exact hμ l (h1 ▸ gP l)
        have hla : l ≠ a := fun h => haS (h ▸ mem_Sw.2 ⟨j, h2, h1⟩)
        have hlb : l ≠ b := fun h => hbS (h ▸ mem_Sw.2 ⟨j, h2, h1⟩)
        by_cases hPj : ∀ x ∈ P j, ∃ i, g i = x
        · right
          refine ⟨l, hlj, hla, hlb, by rw [← go l hlj hla]; exact h2, ?_⟩
          intro x hx
          obtain ⟨i, rfl⟩ := hPj x hx
          by_cases h4 : i = j
          · left; rw [h4, gj]
          · right
            by_cases h5 : i = a
            · subst h5; rw [ga]; exact ⟨hfR j, fun h => hja (hf h)⟩
            · rw [go i h4 h5]; exact ⟨hfR i, fun h => h5 (hf h)⟩
        · left
          push Not at hPj
          obtain ⟨x, hx, hx'⟩ := hPj
          obtain ⟨g', g1, g2, g3⟩ := improve hμ ginj gP hjS hx hx'
          refine ih _ (lt_of_lt_of_le g3 ?_) g' g1 g2 rfl
          have h4 : Sw g μ ⊆ insert j (insert l (((Sw f μ).erase a).erase b)) := by
            intro i hi
            by_cases h5 : i = j
            · simp [h5]
            by_cases h6 : i = l
            · simp [h6]
            obtain ⟨k, k1, k2⟩ := mem_Sw.1 hi
            have h7 := hother i k k1 k2 h5 (fun h => h6 (ginj (by rw [k1, h, h2])))
            have h8 : i ≠ a := fun h => haS (h ▸ hi)
            have h9 : i ≠ b := fun h => hbS (h ▸ hi)
            simp [h7, h8, h9]
          have h5 := Finset.card_le_card h4
          have h6 := Finset.card_insert_le j (insert l (((Sw f μ).erase a).erase b))
          have h7 := Finset.card_insert_le l (((Sw f μ).erase a).erase b)
          rw [Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨hne'.symm, hb⟩),
            Finset.card_erase_of_mem ha] at h7
          have h8 : 1 < (Sw f μ).card := Finset.one_lt_card.2 ⟨a, ha, b, hb, hne'⟩
          omega
      · left
        refine ih _ ?_ g ginj gP rfl
        apply Finset.card_lt_card
        refine ⟨?_, fun h => haS (h ha)⟩
        intro i hi
        obtain ⟨k, k1, k2⟩ := mem_Sw.1 hi
        exact hother i k k1 k2 (fun h => hjS (h ▸ hi)) (fun h => hjS (h ▸ mem_Sw.2 ⟨i, k2, k1⟩))
    have hallR : ∀ j, P j ⊆ R ∨ Assign P μ := by
      intro j
      by_cases hj : j ∈ Sw f μ
      · exact hstar j hj
      by_cases h : P j ⊆ R
      · exact Or.inl h
      right
      obtain ⟨y, hy, hyR⟩ := Finset.not_subset.1 h
      rcases hmove a b hab hba hne' haR j hj y hy hyR with h | ⟨l, l1, l2, l3, l4, l5⟩
      · exact h
      rcases hmove b a hba hab hne'.symm hbR j hj y hy hyR with h | ⟨l', -, -, -, -, l5'⟩
      · exact h
      exfalso
      have h1 : P j ⊆ insert y (((R.erase (f a)).erase (f b)).erase (f l)) := by
        intro x hx
        rcases l5 x hx with h1 | ⟨h1, h2⟩
        · simp [h1]
        rcases l5' x hx with h1' | ⟨-, h2'⟩
        · simp [h1']
        have h4 : x ≠ f l := fun h => hμ j (l4 ▸ h ▸ hx)
        simp [h1, h2, h2', h4]
      have h2 := Finset.card_le_card h1
      have h4 := Finset.card_insert_le y (((R.erase (f a)).erase (f b)).erase (f l))
      rw [Finset.card_erase_of_mem (by simp [hfR, hf.ne l2, hf.ne l3]),
        Finset.card_erase_of_mem (by simp [hfR, hf.ne hne'.symm]),
        Finset.card_erase_of_mem (hfR a), hRc] at h4
      have := hP j
      omega
    by_cases hA : Assign P μ
    · exact hA
    have hallR : ∀ j, P j ⊆ R := fun j => (hallR j).resolve_right hA
    have hρ : ∀ i, ∃ x ∈ R, R.erase x ⊆ P i ∧ (μ i ∈ R → μ i = x) := by
      intro i
      by_cases h : μ i ∈ R
      · refine ⟨μ i, h, ?_, fun _ => rfl⟩
        intro x hx
        obtain ⟨h1, h2⟩ := Finset.mem_erase.1 hx
        exact hfull i x (hallR i) h h2 h1
      · by_cases h' : P i = R
        · exact ⟨f i, hfR i, by rw [h']; exact Finset.erase_subset _ _, fun h' => absurd h' h⟩
        · obtain ⟨x, hx, hx'⟩ := Finset.exists_of_ssubset
            (Finset.ssubset_iff_subset_ne.2 ⟨hallR i, h'⟩)
          refine ⟨x, hx, ?_, fun h' => absurd h' h⟩
          have h1 : P i ⊆ R.erase x := fun z hz =>
            Finset.mem_erase.2 ⟨fun h => hx' (h ▸ hz), hallR i hz⟩
          rw [Finset.eq_of_subset_of_card_le h1 (by
            rw [Finset.card_erase_of_mem hx, hRc]; exact hP i)]
    choose ρ h1 h2 h4 using hρ
    exact assign_tight (by omega) (by omega) h1 h2 h4
  · -- all lists are equal
    push Not at hall
    obtain ⟨s, hs⟩ := hall
    have hsu : s.card ≤ D := hD ▸ Finset.card_le_univ s
    obtain ⟨i, hi⟩ : s.Nonempty := by
      rw [← Finset.card_pos]; omega
    have hge : ∀ j ∈ s, P j ⊆ s.biUnion P := fun j hj => Finset.subset_biUnion_of_mem P hj
    have h1 := Finset.card_le_card (hge i hi)
    have h2 := hP i
    have hsD : s = Finset.univ := by
      rw [← Finset.card_eq_iff_eq_univ, hD]; omega
    have hL : ∀ j, P j = s.biUnion P := fun j =>
      Finset.eq_of_subset_of_card_le (hge j (hsD ▸ Finset.mem_univ j)) (by have := hP j; omega)
    obtain ⟨g, g1, g2⟩ := exists_match (A := Finset.univ.erase i) (B := s.biUnion P) (by
      rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ]; omega)
    have hs' : ∀ j, some i ≠ some j → j ∈ (Finset.univ : Finset ι).erase i := fun j h =>
      Finset.mem_erase.2 ⟨fun h' => h (by rw [h']), Finset.mem_univ j⟩
    refine ⟨g, some i, ?_, ?_, ?_, ?_⟩
    · intro j hj; rw [hL j]; exact g1 j (hs' j hj)
    · intro j k hj hk h; exact g2 (hs' j hj) (hs' k hk) h
    · intro j k hj hk h _
      exact hμ k (by rw [hL k, ← h]; exact g1 j (hs' j hj))
    · intro k j hk hjk h
      obtain rfl := Option.some.inj hk
      exact hμ i (by rw [hL i, ← h]; exact g1 j (Finset.mem_erase.2 ⟨hjk, Finset.mem_univ j⟩))

end Assign

/-! ### Removing a star -/

section StarStep

variable {V E : Type*} [DecidableEq E]

/-- Colouring the star at a vertex `w` which the matching misses. -/
theorem star_step {F F' S M : Finset E} {n : E → Sym2 V} {D : ℕ} (hD : 3 ≤ D) {w : V}
    (hS : S = inc F n w) (hF' : F' = F \ S) (hloop : ∀ e ∈ F, ¬ (n e).IsDiag)
    (hdeg : ∀ v, deg F n v ≤ D) (hw : deg F n w = D) (hM : M ⊆ F') (hmat : Mat M n)
    (hcov : ∀ v, v ≠ w → deg F n v = D → ∃ e ∈ M, v ∈ n e) {ψ cH : E → ℕ}
    (hψ : Hi F' M ∅ n (2 * (D - 1)) ψ) (hH : Star (F' \ M) n cH)
    (hHp : ∀ e ∈ F' \ M, cH e < (D - 1) * (D - 2) + 1) :
    ∃ c, (∀ e ∈ F, c e < D * (D - 1) + 1) ∧ Star F n c := by
  classical
  set q := 2 * (D - 1) with hq
  have hqp : q + ((D - 1) * (D - 2) + 1) = D * (D - 1) + 1 := by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hD
    rw [hq, show 3 + d - 1 = d + 2 by omega, show 3 + d - 2 = d + 1 by omega]
    ring
  have hψlt : ∀ e ∈ M, ψ e < q := fun e he => hψ.lt e (by simpa using he)
  have hψfar : ∀ a ∈ M, ∀ b ∈ M, a ≠ b → ψ a = ψ b → ∀ g ∈ F', ¬ Join n g a b := by
    intro a ha b hb hab h g hg hj
    have := (hψ.far a (by simpa using ha) b (by simpa using hb) hab h g hg hj).1
    simp at this
  have hSF : S ⊆ F := by rw [hS]; exact fun e he => (mem_inc.1 he).1
  have hF'F : F' ⊆ F := by rw [hF']; exact Finset.sdiff_subset
  have hSw : ∀ e, e ∈ F → (e ∈ S ↔ w ∈ n e) := fun e he => by
    rw [hS, mem_inc]; exact ⟨fun h => h.2, fun h => ⟨he, h⟩⟩
  have hF'w : ∀ e, e ∈ F' ↔ e ∈ F ∧ w ∉ n e := by
    intro e
    rw [hF', Finset.mem_sdiff]
    constructor
    · rintro ⟨h, h'⟩; exact ⟨h, fun h'' => h' ((hSw e h).2 h'')⟩
    · rintro ⟨h, h'⟩; exact ⟨h, fun h'' => h' ((hSw e h).1 h'')⟩
  have hother : ∀ e, ∃ v, e ∈ S → n e = s(w, v) ∧ v ≠ w := by
    intro e
    by_cases he : e ∈ S
    · obtain ⟨v, hv⟩ := (hSw e (hSF he)).1 he
      refine ⟨v, fun _ => ⟨hv, ?_⟩⟩
      rintro rfl
      exact hloop e (hSF he) (by rw [hv]; simp)
    · exact ⟨w, fun h => absurd h he⟩
  choose o ho using hother
  have hoe : ∀ e ∈ S, o e ∈ n e := fun e he => by rw [(ho e he).1]; simp
  have hSD : S.card = D := by rw [hS]; exact hw
  -- the matching edges close to `o e`
  let Me : E → Finset E := fun e => M.filter fun m => o e ∈ n m ∨
    ∃ g ∈ F' \ M, ∃ x, n g = s(o e, x) ∧ x ∈ n m
  have hMe : ∀ e ∈ S, (Me e).card ≤ D - 1 := by
    intro e he
    have hch : ∀ m ∈ Me e, ∃ g ∈ (inc F n (o e)).erase e, (g = m ∧ o e ∈ n m) ∨
        (g ∉ M ∧ ∃ x, n g = s(o e, x) ∧ x ∈ n m) := by
      intro m hm
      obtain ⟨hmM, h⟩ := Finset.mem_filter.1 hm
      rcases h with h | ⟨g, hg, x, h1, h2⟩
      · refine ⟨m, Finset.mem_erase.2 ⟨?_, mem_inc.2 ⟨hF'F (hM hmM), h⟩⟩, Or.inl ⟨rfl, h⟩⟩
        rintro rfl
        exact ((hF'w _).1 (hM hmM)).2 ((hSw _ (hSF he)).1 he)
      · obtain ⟨hg, hgM⟩ := Finset.mem_sdiff.1 hg
        refine ⟨g, Finset.mem_erase.2 ⟨?_, mem_inc.2 ⟨hF'F hg, by simp [h1]⟩⟩,
          Or.inr ⟨hgM, x, h1, h2⟩⟩
        rintro rfl
        exact ((hF'w _).1 hg).2 ((hSw _ (hSF he)).1 he)
    choose! γ h1 h2 using hch
    have h3 := Finset.card_le_card_of_injOn γ h1 (by
      intro a ha b hb hab
      have haM := (Finset.mem_filter.1 (Finset.mem_coe.1 ha)).1
      have hbM := (Finset.mem_filter.1 (Finset.mem_coe.1 hb)).1
      rcases h2 a ha with ⟨a1, a2⟩ | ⟨a1, x, a2, a3⟩ <;>
        rcases h2 b hb with ⟨b1, b2⟩ | ⟨b1, y, b2, b3⟩
      · rw [← a1, ← b1, hab]
      · exact absurd (by rw [← hab, a1]; exact haM) b1
      · exact absurd (by rw [hab, b1]; exact hbM) a1
      · rw [hab, b2] at a2
        rw [Sym2.congr_right.1 a2] at b3
        exact hmat a haM b hbM x a3 b3)
    rw [Finset.card_erase_of_mem (mem_inc.2 ⟨hSF he, hoe e he⟩)] at h3
    have := hdeg (o e)
    unfold deg at this
    omega
  let P : S → Finset ℕ := fun e => Finset.range q \ (Me e).image ψ
  have hμ : ∀ e : E, ∃ μ, μ ≤ q ∧ (∀ m ∈ M, o e ∈ n m → μ = ψ m) ∧
      (μ < q → ∃ m ∈ M, o e ∈ n m ∧ μ = ψ m) := by
    intro e
    by_cases h : ∃ m ∈ M, o e ∈ n m
    · obtain ⟨m, h1, h2⟩ := h
      exact ⟨ψ m, (hψlt m h1).le, fun m' h1' h2' => by rw [hmat m h1 m' h1' _ h2 h2'],
        fun _ => ⟨m, h1, h2, rfl⟩⟩
    · exact ⟨q, le_refl _, fun m h1 h2 => absurd ⟨m, h1, h2⟩ h, fun h => absurd h (lt_irrefl _)⟩
  choose μ hμ1 hμ2 hμ3 using hμ
  obtain ⟨f, s, f1, f2, f3, f4⟩ := assign (P := P) (μ := fun e : S => μ e) hD
    (by rw [Fintype.card_coe]; exact hSD)
    (by
      intro e
      have h1 := Finset.card_le_card_sdiff_add_card (s := Finset.range q) (t := (Me e).image ψ)
      have h2 := (Finset.card_image_le (s := Me e) (f := ψ)).trans (hMe e e.property)
      rw [Finset.card_range] at h1
      change D - 1 ≤ (Finset.range q \ (Me e).image ψ).card
      omega)
    (by
      intro e h
      obtain ⟨h1, h2⟩ := Finset.mem_sdiff.1 h
      obtain ⟨m, hm, hm1, hm2⟩ := hμ3 e (Finset.mem_range.1 h1)
      exact h2 (Finset.mem_image.2 ⟨m, Finset.mem_filter.2 ⟨hm, Or.inl hm1⟩, hm2.symm⟩))
  -- a low colour for each edge at `w`
  have hlow : ∀ e : E, ∃ y, e ∈ S → y < (D - 1) * (D - 2) + 1 ∧
      ∀ g ∈ F' \ M, ∀ x, n g = s(o e, x) → ∀ h ∈ F' \ M, x ∈ n h → cH h ≠ y := by
    intro e
    by_cases he : e ∈ S
    swap
    · exact ⟨0, fun h => absurd h he⟩
    have hfe : ∀ g, ∃ x, g ∈ inc (F' \ M) n (o e) → n g = s(o e, x) := by
      intro g
      by_cases hg : g ∈ inc (F' \ M) n (o e)
      · obtain ⟨x, hx⟩ := (mem_inc.1 hg).2
        exact ⟨x, fun _ => hx⟩
      · exact ⟨w, fun h => absurd h hg⟩
    choose x hx using hfe
    let B := (inc (F' \ M) n (o e)).biUnion fun g => inc (F' \ M) n (x g)
    have hsub : ∀ v, inc (F' \ M) n v ⊆ inc F n v := fun v g hg =>
      mem_inc.2 ⟨hF'F (Finset.mem_sdiff.1 (mem_inc.1 hg).1).1, (mem_inc.1 hg).2⟩
    have h1 : ∀ v, v ≠ w → (inc (F' \ M) n v).card ≤ D - 1 := by
      intro v hv
      by_cases h : deg F n v = D
      · obtain ⟨m, hm, hm'⟩ := hcov v hv h
        have h2 : inc (F' \ M) n v ⊆ (inc F n v).erase m := by
          intro g hg
          refine Finset.mem_erase.2 ⟨?_, hsub v hg⟩
          rintro rfl
          exact (Finset.mem_sdiff.1 (mem_inc.1 hg).1).2 hm
        have h3 := Finset.card_le_card h2
        rw [Finset.card_erase_of_mem (mem_inc.2 ⟨hF'F (hM hm), hm'⟩)] at h3
        unfold deg at h; omega
      · have h3 := Finset.card_le_card (hsub v)
        have := hdeg v
        unfold deg at h this; omega
    have h2 : (inc (F' \ M) n (o e)).card ≤ D - 2 := by
      have heN : ∀ g ∈ inc (F' \ M) n (o e), g ≠ e := by
        rintro g hg rfl
        exact ((hF'w _).1 (Finset.mem_sdiff.1 (mem_inc.1 hg).1).1).2 ((hSw _ (hSF he)).1 he)
      have heI : e ∈ inc F n (o e) := mem_inc.2 ⟨hSF he, hoe e he⟩
      by_cases h : deg F n (o e) = D
      · obtain ⟨m, hm, hm'⟩ := hcov _ (ho e he).2 h
        have hme : m ≠ e := by
          rintro rfl
          exact ((hF'w _).1 (hM hm)).2 ((hSw _ (hSF he)).1 he)
        have h2 : inc (F' \ M) n (o e) ⊆ ((inc F n (o e)).erase e).erase m := by
          intro g hg
          refine Finset.mem_erase.2 ⟨?_, Finset.mem_erase.2 ⟨heN g hg, hsub _ hg⟩⟩
          rintro rfl
          exact (Finset.mem_sdiff.1 (mem_inc.1 hg).1).2 hm
        have h3 := Finset.card_le_card h2
        rw [Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨hme, mem_inc.2 ⟨hF'F (hM hm), hm'⟩⟩),
          Finset.card_erase_of_mem heI] at h3
        unfold deg at h; omega
      · have h2 : inc (F' \ M) n (o e) ⊆ (inc F n (o e)).erase e := fun g hg =>
          Finset.mem_erase.2 ⟨heN g hg, hsub _ hg⟩
        have h3 := Finset.card_le_card h2
        rw [Finset.card_erase_of_mem heI] at h3
        have := hdeg (o e)
        unfold deg at h this; omega
    have hB : B.card ≤ (D - 2) * (D - 1) := by
      refine (Finset.card_biUnion_le_card_mul _ _ (D - 1) ?_).trans (Nat.mul_le_mul_right _ h2)
      intro g hg
      apply h1
      rintro h
      apply ((hF'w _).1 (Finset.mem_sdiff.1 (mem_inc.1 hg).1).1).2
      rw [hx g hg, h]; simp
    obtain ⟨y, hy, hy'⟩ : ∃ y ∈ Finset.range ((D - 1) * (D - 2) + 1), y ∉ B.image cH := by
      by_contra hcon
      push Not at hcon
      have h3 := Finset.card_le_card (show Finset.range ((D - 1) * (D - 2) + 1) ⊆ _ from hcon)
      have h4 := Finset.card_image_le (s := B) (f := cH)
      rw [Finset.card_range, mul_comm] at h3
      omega
    refine ⟨y, fun _ => ⟨Finset.mem_range.1 hy, ?_⟩⟩
    intro g hg x' hgx h hh hxh hc
    apply hy'
    have hgi : g ∈ inc (F' \ M) n (o e) := mem_inc.2 ⟨hg, by simp [hgx]⟩
    have hxx := hx g hgi
    rw [hgx] at hxx
    rw [Sym2.congr_right.1 hxx] at hxh
    exact Finset.mem_image.2 ⟨h, Finset.mem_biUnion.2 ⟨g, hgi, mem_inc.2 ⟨hh, hxh⟩⟩, hc⟩
  choose y hy using hlow
  -- the colouring
  let c : E → ℕ := fun e => if h : e ∈ S then (if s = some ⟨e, h⟩ then q + y e else f ⟨e, h⟩)
    else if e ∈ M then ψ e else q + cH e
  have cS : ∀ e (h : e ∈ S), s = some ⟨e, h⟩ → c e = q + y e := fun e h h' => by simp [c, h, h']
  have cS' : ∀ e (h : e ∈ S), s ≠ some ⟨e, h⟩ → c e = f ⟨e, h⟩ := fun e h h' => by simp [c, h, h']
  have hMS : ∀ e ∈ F', e ∉ S := fun e he h => ((hF'w e).1 he).2 ((hSw e (hF'F he)).1 h)
  have cM : ∀ e ∈ M, c e = ψ e := fun e h => by simp [c, h, hMS e (hM h)]
  have cH' : ∀ e ∈ F', e ∉ M → c e = q + cH e := fun e h h' => by simp [c, h', hMS e h]
  have fP : ∀ e (h : e ∈ S), s ≠ some ⟨e, h⟩ → f ⟨e, h⟩ < q ∧ ∀ m ∈ M, (o e ∈ n m ∨
      ∃ g ∈ F' \ M, ∃ x, n g = s(o e, x) ∧ x ∈ n m) → ψ m ≠ f ⟨e, h⟩ := by
    intro e h h'
    obtain ⟨h1, h2⟩ := Finset.mem_sdiff.1 (f1 ⟨e, h⟩ h')
    exact ⟨Finset.mem_range.1 h1, fun m hm hm' hc => h2 (Finset.mem_image.2
      ⟨m, Finset.mem_filter.2 ⟨hm, hm'⟩, hc⟩)⟩
  have cSS : ∀ a ∈ S, ∀ b ∈ S, c a = c b → a = b := by
    intro a ha b hb hab
    by_cases h1 : s = some ⟨a, ha⟩ <;> by_cases h2 : s = some ⟨b, hb⟩
    · rw [h1] at h2
      exact congrArg Subtype.val (Option.some.inj h2)
    · rw [cS a ha h1, cS' b hb h2] at hab
      have := (fP b hb h2).1; omega
    · rw [cS' a ha h1, cS b hb h2] at hab
      have := (fP a ha h1).1; omega
    · rw [cS' a ha h1, cS' b hb h2] at hab
      exact congrArg Subtype.val (f2 _ _ h1 h2 hab)
  have cSF : ∀ a (ha : a ∈ S), ∀ b ∈ F', o a ∈ n b → c a ≠ c b := by
    intro a ha b hb hab hc
    by_cases hbM : b ∈ M
    · rw [cM b hbM] at hc
      by_cases h1 : s = some ⟨a, ha⟩
      · rw [cS a ha h1] at hc
        have := hψlt b hbM; omega
      · rw [cS' a ha h1] at hc
        exact (fP a ha h1).2 b hbM (Or.inl hab) hc.symm
    · rw [cH' b hb hbM] at hc
      by_cases h1 : s = some ⟨a, ha⟩
      · rw [cS a ha h1] at hc
        have hb' := Finset.mem_sdiff.2 ⟨hb, hbM⟩
        obtain ⟨x, hx⟩ := hab
        exact (hy a ha).2 b hb' x hx b hb' (by rw [hx]; simp) (by omega)
      · rw [cS' a ha h1] at hc
        have := (fP a ha h1).1; omega
  -- an edge at `w` can repeat a colour at distance one only through the matching
  have key : ∀ a (ha : a ∈ S), ∀ g ∈ F', ∀ h ∈ F', ∀ x, n g = s(o a, x) → x ∈ n h → c a = c h →
      s = some ⟨a, ha⟩ ∧ g ∈ M ∧ h ∉ M := by
    intro a ha g hg h hh x hgx hxh hc
    by_cases h1 : s = some ⟨a, ha⟩
    · have hhM : h ∉ M := by
        intro hhM
        rw [cS a ha h1, cM h hhM] at hc
        have := hψlt h hhM; omega
      refine ⟨h1, ?_, hhM⟩
      by_contra hgM
      rw [cS a ha h1, cH' h hh hhM] at hc
      exact (hy a ha).2 g (Finset.mem_sdiff.2 ⟨hg, hgM⟩) x hgx h (Finset.mem_sdiff.2 ⟨hh, hhM⟩) hxh
        (by omega)
    · exfalso
      rw [cS' a ha h1] at hc
      by_cases hhM : h ∈ M
      · rw [cM h hhM] at hc
        by_cases hgM : g ∈ M
        · have := hmat g hgM h hhM x (by simp [hgx]) hxh
          subst this
          exact (fP a ha h1).2 g hhM (Or.inl (by simp [hgx])) hc.symm
        · exact (fP a ha h1).2 h hhM (Or.inr ⟨g, Finset.mem_sdiff.2 ⟨hg, hgM⟩, x, hgx, hxh⟩)
            hc.symm
      · rw [cH' h hh hhM] at hc
        have := (fP a ha h1).1; omega
  have hFS : ∀ e ∈ F, e ∈ S ∨ e ∈ F' := by
    intro e he
    by_cases h : e ∈ S
    · exact Or.inl h
    · right; rw [hF']; exact Finset.mem_sdiff.2 ⟨he, h⟩
  have hend : ∀ e ∈ S, ∀ v ∈ n e, v = w ∨ v = o e := by
    intro e he v hv
    rwa [(ho e he).1, Sym2.mem_iff] at hv
  have hFw : ∀ e ∈ F', ∀ v ∈ n e, v ≠ w := by
    rintro e he v hv rfl; exact ((hF'w e).1 he).2 hv
  -- colours of the matching edge at the end of an edge at `w`
  have hsM : ∀ a (ha : a ∈ S), ∀ m ∈ M, s = some ⟨a, ha⟩ → o a ∈ n m → ∀ b ∈ S, b ≠ a →
      c b ≠ c m := by
    intro a ha m hm h1 h2 b hb hba hc
    have h3 : s ≠ some ⟨b, hb⟩ := by
      intro h; rw [h1] at h
      exact hba (congrArg Subtype.val (Option.some.inj h)).symm
    rw [cS' b hb h3, cM m hm] at hc
    exact f4 ⟨a, ha⟩ ⟨b, hb⟩ h1 (fun h => hba (congrArg Subtype.val h))
      (hc.trans (hμ2 a m hm h2).symm)
  have half : ∀ e₁ ∈ F, ∀ e₂ ∈ F, ∀ e₃ ∈ F, ∀ e₄ ∈ F, ∀ u v z, u ∈ n e₁ → n e₂ = s(u, v) →
      n e₃ = s(v, z) → z ∈ n e₄ → e₁ ≠ e₃ → e₂ ≠ e₄ → v ≠ w → e₁ ∈ S → c e₁ = c e₃ →
      c e₂ ≠ c e₄ := by
    intro e₁ h₁ e₂ h₂ e₃ h₃ e₄ h₄ u v z hu h2 h3 hz h13 h24 hv hS1 c1 c2
    have h3' : e₃ ∈ F' := (hFS e₃ h₃).resolve_left fun h => h13 (cSS _ hS1 _ h c1)
    by_cases huw : u = w
    · subst huw
      have hS2 : e₂ ∈ S := (hSw e₂ h₂).2 (by simp [h2])
      have h4' : e₄ ∈ F' := (hFS e₄ h₄).resolve_left fun h => h24 (cSS _ hS2 _ h c2)
      have hov : v = o e₂ := (hend e₂ hS2 v (by simp [h2])).resolve_left hv
      obtain ⟨k1, k2, -⟩ := key e₂ hS2 e₃ h3' e₄ h4' z (by rw [← hov]; exact h3) hz c2
      have h12 : e₁ ≠ e₂ := by
        rintro rfl
        exact cSF e₁ hS1 e₃ h3' (by rw [← hov]; simp [h3]) c1
      exact hsM e₂ hS2 e₃ k2 k1 (by rw [← hov]; simp [h3]) e₁ hS1 h12 c1
    · have hou : u = o e₁ := (hend e₁ hS1 u hu).resolve_left huw
      have h2' : e₂ ∈ F' := (hF'w e₂).2 ⟨h₂, by
        rw [h2, Sym2.mem_iff]; rintro (h | h)
        · exact huw h.symm
        · exact hv h.symm⟩
      obtain ⟨k1, k2, k3⟩ := key e₁ hS1 e₂ h2' e₃ h3' v (by rw [← hou]; exact h2) (by simp [h3]) c1
      rcases hFS e₄ h₄ with hS4 | h4'
      · have hoz : z = o e₄ := (hend e₄ hS4 z hz).resolve_left (hFw e₃ h3' z (by simp [h3]))
        have := key e₄ hS4 e₃ h3' e₂ h2' v (by rw [← hoz, h3, Sym2.eq_swap]) (by simp [h2]) c2.symm
        exact k3 this.2.1
      · by_cases h4M : e₄ ∈ M
        · rw [cM _ k2, cM _ h4M] at c2
          exact hψfar e₂ k2 e₄ h4M h24 c2 e₃ h3' ⟨v, z, h3, by simp [h2], hz⟩
        · rw [cM _ k2, cH' _ h4' h4M] at c2
          have := hψlt _ k2; omega
  refine ⟨c, ?_, ?_, ?_⟩
  · intro e he
    rw [← hqp]
    rcases hFS e he with h | h
    · by_cases h1 : s = some ⟨e, h⟩
      · rw [cS e h h1]
        have := (hy e h).1; omega
      · rw [cS' e h h1]
        have := (fP e h h1).1; omega
    · by_cases h1 : e ∈ M
      · rw [cM e h1]
        have := hψlt e h1; omega
      · rw [cH' e h h1]
        have := hHp e (Finset.mem_sdiff.2 ⟨h, h1⟩); omega
  · intro e he g hg hne v hve hvg hc
    rcases hFS e he with h | h <;> rcases hFS g hg with h' | h'
    · exact hne (cSS e h g h' hc)
    · exact cSF e h g h' ((hend e h v hve).resolve_left (hFw g h' v hvg) ▸ hvg) hc
    · exact cSF g h' e h ((hend g h' v hvg).resolve_left (hFw e h v hve) ▸ hve) hc.symm
    · by_cases h1 : e ∈ M <;> by_cases h2 : g ∈ M
      · exact hne (hmat e h1 g h2 v hve hvg)
      · rw [cM e h1, cH' g h' h2] at hc
        have := hψlt e h1; omega
      · rw [cH' e h h1, cM g h2] at hc
        have := hψlt g h2; omega
      · rw [cH' e h h1, cH' g h' h2] at hc
        exact hH.proper e (Finset.mem_sdiff.2 ⟨h, h1⟩) g (Finset.mem_sdiff.2 ⟨h', h2⟩) hne v hve hvg
          (by omega)
  · intro e₁ h₁ e₂ h₂ e₃ h₃ e₄ h₄ u v z hu h2 h3 hz h13 h24 c1 c2
    by_cases hv : v = w
    · subst hv
      have hS2 : e₂ ∈ S := (hSw e₂ h₂).2 (by simp [h2])
      have hS3 : e₃ ∈ S := (hSw e₃ h₃).2 (by simp [h3])
      have h1' : e₁ ∈ F' := (hFS e₁ h₁).resolve_left fun h => h13 (cSS _ h _ hS3 c1)
      have h4' : e₄ ∈ F' := (hFS e₄ h₄).resolve_left fun h => h24 (cSS _ hS2 _ h c2)
      have hu' : o e₂ ∈ n e₁ := (hend e₂ hS2 u (by simp [h2])).resolve_left (hFw e₁ h1' u hu) ▸ hu
      have hz' : o e₃ ∈ n e₄ := (hend e₃ hS3 z (by simp [h3])).resolve_left (hFw e₄ h4' z hz) ▸ hz
      have h23 : e₂ ≠ e₃ := by
        rintro rfl; exact cSF e₂ hS2 e₁ h1' hu' c1.symm
      by_cases s3 : s = some ⟨e₃, hS3⟩
      · have h4M : e₄ ∈ M := by
          by_contra h
          have s2 : s ≠ some ⟨e₂, hS2⟩ := by
            intro h; rw [s3] at h
            exact h23 (congrArg Subtype.val (Option.some.inj h)).symm
          rw [cS' e₂ hS2 s2, cH' e₄ h4' h] at c2
          have := (fP e₂ hS2 s2).1; omega
        exact hsM e₃ hS3 e₄ h4M s3 hz' e₂ hS2 h23 c2
      · have h1M : e₁ ∈ M := by
          by_contra h
          rw [cS' e₃ hS3 s3, cH' e₁ h1' h] at c1
          have := (fP e₃ hS3 s3).1; omega
        by_cases s2 : s = some ⟨e₂, hS2⟩
        · exact hsM e₂ hS2 e₁ h1M s2 hu' e₃ hS3 h23.symm c1.symm
        · have h4M : e₄ ∈ M := by
            by_contra h
            rw [cS' e₂ hS2 s2, cH' e₄ h4' h] at c2
            have := (fP e₂ hS2 s2).1; omega
          rw [cM e₁ h1M, cS' e₃ hS3 s3, ← hμ2 e₂ e₁ h1M hu'] at c1
          rw [cM e₄ h4M, cS' e₂ hS2 s2, ← hμ2 e₃ e₄ h4M hz'] at c2
          exact f3 _ _ s2 s3 c2 c1.symm
    by_cases hS1 : e₁ ∈ S
    · exact half e₁ h₁ e₂ h₂ e₃ h₃ e₄ h₄ u v z hu h2 h3 hz h13 h24 hv hS1 c1 c2
    by_cases hS4 : e₄ ∈ S
    · exact half e₄ h₄ e₃ h₃ e₂ h₂ e₁ h₁ z v u hz (by rw [h3, Sym2.eq_swap])
        (by rw [h2, Sym2.eq_swap]) hu h24.symm h13.symm hv hS4 c2.symm c1.symm
    have h1' := (hFS e₁ h₁).resolve_left hS1
    have h4' := (hFS e₄ h₄).resolve_left hS4
    have huw := hFw e₁ h1' u hu
    have hzw := hFw e₄ h4' z hz
    have h2' : e₂ ∈ F' := (hF'w e₂).2 ⟨h₂, by
      rw [h2, Sym2.mem_iff]; rintro (h | h)
      · exact huw h.symm
      · exact hv h.symm⟩
    have h3' : e₃ ∈ F' := (hF'w e₃).2 ⟨h₃, by
      rw [h3, Sym2.mem_iff]; rintro (h | h)
      · exact hv h.symm
      · exact hzw h.symm⟩
    have hpair : ∀ a ∈ F', ∀ b ∈ F', a ≠ b → c a = c b → ∀ g ∈ F', Join n g a b →
        a ∉ M ∧ b ∉ M ∧ cH a = cH b := by
      intro a ha b hb hab hc g hg hj
      by_cases h1 : a ∈ M <;> by_cases h2 : b ∈ M
      · rw [cM a h1, cM b h2] at hc
        exact absurd hj (hψfar a h1 b h2 hab hc g hg)
      · rw [cM a h1, cH' b hb h2] at hc
        have := hψlt a h1; omega
      · rw [cH' a ha h1, cM b h2] at hc
        have := hψlt b h2; omega
      · rw [cH' a ha h1, cH' b hb h2] at hc
        exact ⟨h1, h2, by omega⟩
    obtain ⟨a1, a2, a3⟩ := hpair e₁ h1' e₃ h3' h13 c1 e₂ h2' ⟨u, v, h2, hu, by simp [h3]⟩
    obtain ⟨b1, b2, b3⟩ := hpair e₂ h2' e₄ h4' h24 c2 e₃ h3' ⟨v, z, h3, by simp [h2], hz⟩
    exact hH.star e₁ (Finset.mem_sdiff.2 ⟨h1', a1⟩) e₂ (Finset.mem_sdiff.2 ⟨h2', b1⟩) e₃
      (Finset.mem_sdiff.2 ⟨h3', a2⟩) e₄ (Finset.mem_sdiff.2 ⟨h4', b2⟩) u v z hu h2 h3 hz
      h13 h24 a3 b3

end StarStep

/-! ### Paths, cycles and their patterns -/

section Two

variable {V E : Type*}

/-- A trail with `m` edges. -/
def Trail (K : Finset E) (n : E → Sym2 V) (m : ℕ) (e : ℕ → E) (v : ℕ → V) : Prop :=
  (∀ i < m, e i ∈ K ∧ n (e i) = s(v i, v (i + 1))) ∧ ∀ i < m, ∀ j < m, e i = e j → i = j

lemma three_edges {K : Finset E} {n : E → Sym2 V} (hdeg : ∀ v, deg K n v ≤ 2) {a b c : E} {x : V}
    (ha : a ∈ K) (hb : b ∈ K) (hc : c ∈ K) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (h1 : x ∈ n a) (h2 : x ∈ n b) (h3 : x ∈ n c) : False := by
  classical
  have h4 : ({a, b, c} : Finset E) ⊆ inc K n x := by
    intro e he
    simp only [Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl
    · exact mem_inc.2 ⟨ha, h1⟩
    · exact mem_inc.2 ⟨hb, h2⟩
    · exact mem_inc.2 ⟨hc, h3⟩
  have h5 := Finset.card_le_card h4
  rw [Finset.card_eq_three.2 ⟨a, b, c, hab, hac, hbc, rfl⟩] at h5
  have := hdeg x
  unfold deg at this
  omega

/-- A maximal trail in a multigraph of maximum degree two is a component. -/
lemma exists_trail {K : Finset E} {n : E → Sym2 V} (hloop : ∀ e ∈ K, ¬ (n e).IsDiag)
    (hdeg : ∀ v, deg K n v ≤ 2) (hne : K.Nonempty) :
    ∃ m e v, 1 ≤ m ∧ Trail K n m e v ∧ (∀ i j, i < j → j ≤ m → v i = v j → i = 0 ∧ j = m) ∧
      ∀ f ∈ K, ∀ i ≤ m, v i ∈ n f → ∃ j < m, f = e j := by
  classical
  have hdist : ∀ m e v, Trail K n m e v → ∀ i j, i < j → j ≤ m → v i = v j → i = 0 ∧ j = m := by
    intro m e v ht i j hij hjm hv
    have hl : ∀ i < m, v i ≠ v (i + 1) := by
      intro i hi h
      apply hloop _ (ht.1 i hi).1
      rw [(ht.1 i hi).2, h]; simp
    have hmem : ∀ i < m, v i ∈ n (e i) ∧ v (i + 1) ∈ n (e i) := by
      intro i hi; rw [(ht.1 i hi).2]; simp
    have hne' : ∀ i < m, ∀ j < m, i ≠ j → e i ≠ e j := fun i hi j hj h h' => h (ht.2 i hi j hj h')
    have hj1 : j ≠ i + 1 := by rintro rfl; exact hl i (by omega) hv
    have hjm' := hmem (j - 1) (by omega)
    rw [Nat.sub_add_cancel (by omega)] at hjm'
    constructor
    · by_contra hi0
      have hi' := hmem (i - 1) (by omega)
      rw [Nat.sub_add_cancel (by omega)] at hi'
      exact three_edges hdeg (ht.1 (i - 1) (by omega)).1 (ht.1 i (by omega)).1
        (ht.1 (j - 1) (by omega)).1 (hne' _ (by omega) _ (by omega) (by omega))
        (hne' _ (by omega) _ (by omega) (by omega)) (hne' _ (by omega) _ (by omega) (by omega))
        hi'.2 (hmem i (by omega)).1 (hv ▸ hjm'.2)
    · by_contra hjm2
      exact three_edges hdeg (ht.1 i (by omega)).1 (ht.1 (j - 1) (by omega)).1
        (ht.1 j (by omega)).1 (hne' _ (by omega) _ (by omega) (by omega))
        (hne' _ (by omega) _ (by omega) (by omega)) (hne' _ (by omega) _ (by omega) (by omega))
        (hmem i (by omega)).1 (hv ▸ hjm'.2) (hv ▸ (hmem j (by omega)).1)
  have hbd : ∀ m, (∃ e v, Trail K n m e v) → m ≤ K.card := by
    rintro m ⟨e, v, ht⟩
    have := Finset.card_le_card_of_injOn (s := Finset.range m) (t := K) e
      (fun i hi => (ht.1 i (Finset.mem_range.1 hi)).1)
      (fun i hi j hj h => ht.2 i (Finset.mem_range.1 hi) j (Finset.mem_range.1 hj) h)
    rwa [Finset.card_range] at this
  obtain ⟨f, hf⟩ := hne
  have h1 : ∃ e v, Trail K n 1 e v := by
    obtain ⟨a, b, hab⟩ : ∃ a b, n f = s(a, b) := by
      induction n f using Sym2.ind with | _ u v => exact ⟨u, v, rfl⟩
    refine ⟨fun _ => f, fun i => if i = 0 then a else b, ?_, ?_⟩
    · intro i hi
      obtain rfl : i = 0 := by omega
      exact ⟨hf, by simpa using hab⟩
    · intro i hi j hj _; omega
  have h1K := hbd 1 h1
  set m := Nat.findGreatest (fun m => ∃ e v, Trail K n m e v) K.card with hm
  have hm1 : 1 ≤ m := Nat.le_findGreatest h1K h1
  obtain ⟨e, v, ht⟩ : ∃ e v, Trail K n m e v :=
    Nat.findGreatest_spec (P := fun m => ∃ e v, Trail K n m e v) h1K h1
  have hmax : ¬ ∃ e v, Trail K n (m + 1) e v := by
    intro h
    have := Nat.le_findGreatest (P := fun m => ∃ e v, Trail K n m e v) (hbd _ h) h
    omega
  refine ⟨m, e, v, hm1, ht, hdist m e v ht, ?_⟩
  intro g hg i hi hvg
  by_contra hcon
  push Not at hcon
  have hmem : ∀ i < m, v i ∈ n (e i) ∧ v (i + 1) ∈ n (e i) := by
    intro i hi; rw [(ht.1 i hi).2]; simp
  by_cases hi0 : i = 0
  · subst hi0
    obtain ⟨y, hy⟩ := hvg
    apply hmax
    refine ⟨fun k => if k = 0 then g else e (k - 1),
      fun k => if k = 0 then y else v (k - 1), ?_, ?_⟩
    · intro k hk
      by_cases hk0 : k = 0
      · subst hk0
        exact ⟨by simpa using hg, by simpa [Sym2.eq_swap] using hy⟩
      · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk0
        simpa using ht.1 k (by omega)
    · intro k hk l hl hkl
      by_cases hk0 : k = 0 <;> by_cases hl0 : l = 0
      · omega
      · simp only [hk0, hl0, ite_true, ite_false] at hkl
        exact absurd hkl (hcon _ (by omega))
      · simp only [hk0, hl0, ite_true, ite_false] at hkl
        exact absurd hkl.symm (hcon _ (by omega))
      · simp only [hk0, hl0, ite_false] at hkl
        have := ht.2 _ (by omega) _ (by omega) hkl
        omega
  by_cases him : i = m
  · subst him
    obtain ⟨y, hy⟩ := hvg
    apply hmax
    refine ⟨fun k => if k = m then g else e k, fun k => if k = m + 1 then y else v k, ?_, ?_⟩
    · intro k hk
      by_cases hk0 : k = m
      · subst hk0
        exact ⟨by simpa using hg, by simpa using hy⟩
      · have h2 : k ≠ m + 1 := by omega
        simpa [hk0, h2] using ht.1 k (by omega)
    · intro k hk l hl hkl
      by_cases hk0 : k = m <;> by_cases hl0 : l = m
      · omega
      · simp only [hk0, hl0, ite_true, ite_false] at hkl
        exact absurd hkl (hcon _ (by omega))
      · simp only [hk0, hl0, ite_true, ite_false] at hkl
        exact absurd hkl.symm (hcon _ (by omega))
      · simp only [hk0, hl0, ite_false] at hkl
        exact ht.2 _ (by omega) _ (by omega) hkl
  · have h2 := hmem (i - 1) (by omega)
    rw [Nat.sub_add_cancel (by omega)] at h2
    exact three_edges hdeg (ht.1 (i - 1) (by omega)).1 (ht.1 i (by omega)).1 hg
      (fun h => by have := ht.2 _ (by omega) _ (by omega) h; omega)
      (fun h => hcon _ (by omega) h.symm) (fun h => hcon _ (by omega) h.symm)
      h2.2 (hmem i (by omega)).1 hvg

/-- Neighbouring positions on a trail with `m` edges, closed or not. -/
def Nxt (cl : Prop) (m i j : ℕ) : Prop :=
  j = i + 1 ∨ i = j + 1 ∨ (cl ∧ ((i = 0 ∧ j + 1 = m) ∨ (j = 0 ∧ i + 1 = m)))

/-- The pattern `p` is a star edge colouring of the path or cycle. -/
def Pat (cl : Prop) (m : ℕ) (p : ℕ → ℕ) : Prop :=
  (∀ i < m, ∀ j < m, i ≠ j → Nxt cl m i j → p i ≠ p j) ∧
  ∀ i < m, ∀ j < m, ∀ k < m, ∀ l < m, i ≠ j → j ≠ k → k ≠ l → i ≠ k → j ≠ l → Nxt cl m i j →
    Nxt cl m j k → Nxt cl m k l → p i = p k → p j ≠ p l

lemma pat_of {cl : Prop} {m : ℕ} {p : ℕ → ℕ} (h1 : ∀ i, i + 1 < m → p i ≠ p (i + 1))
    (h2 : cl → 2 ≤ m → p (m - 1) ≠ p 0)
    (h3 : ∀ i, i + 3 < m → p i = p (i + 2) → p (i + 1) ≠ p (i + 3))
    (h4 : cl → 4 ≤ m → (p (m - 3) = p (m - 1) → p (m - 2) ≠ p 0) ∧
      (p (m - 2) = p 0 → p (m - 1) ≠ p 1) ∧ (p (m - 1) = p 1 → p 0 ≠ p 2)) : Pat cl m p := by
  have hp : ∀ i < m, ∀ j < m, i ≠ j → Nxt cl m i j → p i ≠ p j := by
    rintro i hi j hj hij (rfl | rfl | ⟨hc, ⟨rfl, h⟩ | ⟨rfl, h⟩⟩)
    · exact h1 i hj
    · exact (h1 j hi).symm
    · obtain rfl : j = m - 1 := by omega
      exact (h2 hc (by omega)).symm
    · obtain rfl : i = m - 1 := by omega
      exact h2 hc (by omega)
  refine ⟨hp, ?_⟩
  -- one direction of travel suffices
  have key : ∀ i < m, ∀ j < m, ∀ k < m, ∀ l < m, i ≠ j → j ≠ k → k ≠ l → i ≠ k → j ≠ l → i ≠ l →
      (j = i + 1 ∨ (cl ∧ j = 0 ∧ i = m - 1)) → (k = j + 1 ∨ (cl ∧ k = 0 ∧ j = m - 1)) →
      (l = k + 1 ∨ (cl ∧ l = 0 ∧ k = m - 1)) → p i = p k → p j ≠ p l := by
    rintro i hi j hj k hk l hl hij hjk hkl hik hjl hil (rfl | ⟨hc, rfl, rfl⟩)
      (rfl | ⟨hc, rfl, h⟩) (rfl | ⟨hc, rfl, h'⟩)
    · exact h3 i hl
    · obtain rfl : i = m - 3 := by omega
      have e1 : m - 3 + 1 = m - 2 := by omega
      have e2 : m - 2 + 1 = m - 1 := by omega
      rw [e1, e2]
      exact (h4 hc (by omega)).1
    · obtain rfl : i = m - 2 := by omega
      have e1 : m - 2 + 1 = m - 1 := by omega
      rw [e1]
      exact (h4 hc (by omega)).2.1
    · omega
    · exact (h4 hc (by omega)).2.2
    · omega
    · omega
    · omega
  intro i hi j hj k hk l hl hij hjk hkl hik hjl a b c hpp
  by_cases hil : i = l
  · subst hil
    exact absurd hpp.symm (hp k hk i hi hkl c)
  have sp : ∀ a b, a < m → b < m → Nxt cl m a b →
      (b = a + 1 ∨ (cl ∧ b = 0 ∧ a = m - 1)) ∨ (a = b + 1 ∨ (cl ∧ a = 0 ∧ b = m - 1)) := by
    rintro a b ha hb (h | h | ⟨hc, ⟨h, h'⟩ | ⟨h, h'⟩⟩)
    · exact .inl (.inl h)
    · exact .inr (.inl h)
    · exact .inr (.inr ⟨hc, h, by omega⟩)
    · exact .inl (.inr ⟨hc, h, by omega⟩)
  rcases sp _ _ hi hj a with a | a <;> rcases sp _ _ hj hk b with b | b
  · rcases sp _ _ hk hl c with c | c
    · exact key i hi j hj k hk l hl hij hjk hkl hik hjl hil a b c hpp
    · exact absurd (show j = l by
        rcases b with b | ⟨-, b, b'⟩ <;> rcases c with c | ⟨-, c, c'⟩ <;> omega) hjl
  · exact absurd (show i = k by
      rcases a with a | ⟨-, a, a'⟩ <;> rcases b with b | ⟨-, b, b'⟩ <;> omega) hik
  · exact absurd (show i = k by
      rcases a with a | ⟨-, a, a'⟩ <;> rcases b with b | ⟨-, b, b'⟩ <;> omega) hik
  · rcases sp _ _ hk hl c with c | c
    · exact absurd (show j = l by
        rcases b with b | ⟨-, b, b'⟩ <;> rcases c with c | ⟨-, c, c'⟩ <;> omega) hjl
    · intro hq
      exact key l hl k hk j hj i hi hkl.symm hjk.symm hij.symm hjl.symm hik.symm (Ne.symm hil)
        c b a hq.symm hpp.symm

lemma pat_open (m : ℕ) {cl : Prop} (h : ¬ cl) : Pat cl m fun i => 4 + i % 3 := by
  refine pat_of (fun i hi => ?_) (fun hc => absurd hc h) (fun i hi => ?_) (fun hc => absurd hc h)
  · omega
  · omega

lemma pat_closed (m : ℕ) {cl : Prop} (h2 : 2 ≤ m) (h5 : m ≠ 5) :
    ∃ p : ℕ → ℕ, (∀ i, p i < 3) ∧ Pat cl m fun i => 4 + p i := by
  have hm : m = 2 ∨ m % 3 = 0 ∨ m % 3 = 1 ∨ (8 ≤ m ∧ m % 3 = 2) := by omega
  rcases hm with rfl | hm | hm | ⟨h8, hm⟩
  · obtain ⟨p, hp⟩ : ∃ p : ℕ → ℕ, ∀ i, p i = i % 3 := ⟨fun i => i % 3, fun _ => rfl⟩
    exact ⟨p, fun i => by rw [hp]; omega, pat_of (fun i hi => by simp only [hp]; omega)
      (fun _ _ => by simp only [hp]; omega) (fun i hi => by simp only [hp]; omega)
      (fun _ h => by simp only [hp]; omega)⟩
  · obtain ⟨p, hp⟩ : ∃ p : ℕ → ℕ, ∀ i, p i = i % 3 := ⟨fun i => i % 3, fun _ => rfl⟩
    exact ⟨p, fun i => by rw [hp]; omega, pat_of (fun i hi => by simp only [hp]; omega)
      (fun _ _ => by simp only [hp]; omega) (fun i hi => by simp only [hp]; omega)
      (fun _ h => by simp only [hp]; omega)⟩
  · obtain ⟨p, hp⟩ : ∃ p : ℕ → ℕ, ∀ i, (i = 3 ∧ p i = 1) ∨ (i < 3 ∧ p i = i) ∨
        (3 < i ∧ p i = (i + 2) % 3) :=
      ⟨fun i => if i = 3 then 1 else if i < 3 then i else (i + 2) % 3, fun i => by
        dsimp only; split_ifs <;> omega⟩
    have p0 := hp 0
    have p1 := hp 1
    have p2 := hp 2
    have m1 := hp (m - 1)
    have m2 := hp (m - 2)
    have m3 := hp (m - 3)
    refine ⟨p, fun i => ?_, pat_of (fun i hi => ?_) (fun _ _ => ?_) (fun i hi => ?_)
      (fun _ h => ⟨?_, ?_, ?_⟩)⟩
    · have := hp i; omega
    · have := hp i; have := hp (i + 1); omega
    · omega
    · have := hp i; have := hp (i + 1); have := hp (i + 2); have := hp (i + 3); omega
    all_goals omega
  · obtain ⟨p, hp⟩ : ∃ p : ℕ → ℕ, ∀ i, (i < 2 ∧ p i = i) ∨ (i = 3 ∧ p i = 2) ∨ (i = 4 ∧ p i = 1) ∨
        ((i = 2 ∨ 4 < i) ∧ p i = (i + 1) % 3) :=
      ⟨fun i => if i < 2 then i else if i = 3 then 2 else if i = 4 then 1 else (i + 1) % 3,
        fun i => by dsimp only; split_ifs <;> omega⟩
    have p0 : p 0 = 0 := by have := hp 0; omega
    have p1 : p 1 = 1 := by have := hp 1; omega
    have p2 : p 2 = 0 := by have := hp 2; omega
    have m1 : p (m - 1) = 2 := by have := hp (m - 1); omega
    have m2 : p (m - 2) = 1 := by have := hp (m - 2); omega
    have m3 : p (m - 3) = 0 := by have := hp (m - 3); omega
    refine ⟨p, fun i => ?_, pat_of (fun i hi => ?_) (fun _ _ => ?_) (fun i hi => ?_)
      (fun _ h => ⟨?_, ?_, ?_⟩)⟩
    · have := hp i; omega
    · have := hp i; have := hp (i + 1); omega
    · omega
    · have := hp i; have := hp (i + 1); have := hp (i + 2); have := hp (i + 3); omega
    all_goals omega

lemma pat_five (cl : Prop) {t i₀ : ℕ} (ht : t < 4) (hi : i₀ < 5) :
    Pat cl 5 fun i => if i = i₀ then t else 4 + (i + 4 - i₀) % 5 % 3 := by
  obtain ⟨p, hp⟩ : ∃ p : ℕ → ℕ, p = fun i => if i = i₀ then t else 4 + (i + 4 - i₀) % 5 % 3 :=
    ⟨_, rfl⟩
  have hq : ∀ i, (i = i₀ ∧ p i = t) ∨ (i ≠ i₀ ∧ p i = 4 + (i + 4 - i₀) % 5 % 3) := by
    intro i; rw [hp]; dsimp only; split_ifs <;> omega
  rw [← hp]
  have p0 := hq 0
  have p1 := hq 1
  have p2 := hq 2
  have p3 := hq 3
  have p4 := hq 4
  clear hq hp
  refine pat_of (fun i hi => ?_) (fun _ _ => ?_) (fun i hi => ?_) (fun _ h => ⟨?_, ?_, ?_⟩)
  · have : i < 4 := by omega
    interval_cases i <;> simp only [Nat.reduceAdd] <;> omega
  · simp only [Nat.reduceSub]; omega
  · have : i < 2 := by omega
    interval_cases i <;> simp only [Nat.reduceAdd] <;> omega
  all_goals simp only [Nat.reduceSub]; omega

/-- Among five slots some colour `t ≠ x` below four occurs at most once. -/
lemma slot (σ : ℕ → ℕ) (x : ℕ) : ∃ t j, t < 4 ∧ t ≠ x ∧ j < 5 ∧ ∀ i < 5, i ≠ j → σ i ≠ t := by
  classical
  by_contra hcon
  push Not at hcon
  have h1 : ∀ t ∈ (Finset.range 4).erase x,
      2 ≤ ((Finset.range 5).filter fun i => σ i = t).card := by
    intro t ht
    obtain ⟨htx, ht⟩ := Finset.mem_erase.1 ht
    have ht := Finset.mem_range.1 ht
    obtain ⟨i, hi, -, hit⟩ := hcon t 0 ht htx (by omega)
    obtain ⟨j, hj, hji, hjt⟩ := hcon t i ht htx hi
    exact Finset.one_lt_card.2 ⟨i, by simp [hi, hit], j, by simp [hj, hjt], hji.symm⟩
  have h2 : (((Finset.range 4).erase x).biUnion fun t =>
      (Finset.range 5).filter fun i => σ i = t).card ≤ 5 := by
    refine (Finset.card_le_card (t := Finset.range 5) ?_).trans (by simp)
    intro i hi
    obtain ⟨t, -, h⟩ := Finset.mem_biUnion.1 hi
    exact (Finset.mem_filter.1 h).1
  rw [Finset.card_biUnion] at h2
  · have h3 := Finset.sum_le_sum h1
    rw [Finset.sum_const, smul_eq_mul] at h3
    have h4 := Finset.pred_card_le_card_erase (s := Finset.range 4) (a := x)
    rw [Finset.card_range] at h4
    omega
  · intro a _ b _ hab
    change Disjoint ((Finset.range 5).filter fun i => σ i = a) _
    rw [Finset.disjoint_left]
    intro i hi hi'
    exact hab ((Finset.mem_filter.1 hi).2.symm.trans (Finset.mem_filter.1 hi').2)

end Two

/-! ### Maximum degree three -/

section Base

variable {V E : Type*}

/-- The colour `t` of the coloured edges `Q` may also be given to the edge `z`. -/
def Free (F Q : Finset E) (n : E → Sym2 V) (ψ : E → ℕ) (z : E) (t : ℕ) : Prop :=
  ∀ a ∈ Q, ψ a = t → (∀ v ∈ n z, v ∉ n a) ∧ ∀ g ∈ F, ¬ Join n g a z

lemma four_edges {F : Finset E} {n : E → Sym2 V} (hdeg : ∀ v, deg F n v ≤ 3) {a b c d : E} {x : V}
    (ha : a ∈ F) (hb : b ∈ F) (hc : c ∈ F) (hd : d ∈ F) (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (h1 : x ∈ n a) (h2 : x ∈ n b) (h3 : x ∈ n c) (h4 : x ∈ n d) : False := by
  classical
  have h5 : ({a, b, c, d} : Finset E) ⊆ inc F n x := by
    intro e he
    simp only [Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl | rfl
    · exact mem_inc.2 ⟨ha, h1⟩
    · exact mem_inc.2 ⟨hb, h2⟩
    · exact mem_inc.2 ⟨hc, h3⟩
    · exact mem_inc.2 ⟨hd, h4⟩
  have h6 := Finset.card_le_card h5
  rw [Finset.card_insert_of_notMem (by simp [hab, hac, had]),
    Finset.card_insert_of_notMem (by simp [hbc, hbd]), Finset.card_pair hcd] at h6
  have := hdeg x
  unfold deg at this
  omega

variable [DecidableEq E]

/-- The middle edge `z` of a path `x₀x₁x₂x₃` can take a colour missing near the path. -/
lemma free_mid {F M X : Finset E} {n : E → Sym2 V} {q : ℕ} {ψ : E → ℕ} (hdeg : ∀ v, deg F n v ≤ 3)
    (hdeg2 : ∀ v, deg (F \ (M ∪ X)) n v ≤ 2)
    (hM : M ⊆ F) (hmat : Mat M n) (h : Hi F M X n q ψ) {p z y : E} {x₀ x₁ x₂ x₃ : V} {t : ℕ}
    (hp : p ∈ F \ (M ∪ X)) (hz : z ∈ F \ (M ∪ X)) (hy : y ∈ F \ (M ∪ X)) (hpz : p ≠ z)
    (hyz : y ≠ z) (np : n p = s(x₀, x₁)) (nz : n z = s(x₁, x₂)) (ny : n y = s(x₂, x₃))
    (hX : ∀ g ∈ X, ψ g ≠ t)
    (hm : ∀ a ∈ M, ψ a = t → x₀ ∉ n a ∧ x₁ ∉ n a ∧ x₂ ∉ n a ∧ x₃ ∉ n a) :
    Free F (M ∪ X) n ψ z t := by
  intro a ha hat
  have haM : a ∈ M := by
    rcases Finset.mem_union.1 ha with h' | h'
    · exact h'
    · exact absurd hat (hX a h')
  obtain ⟨a0, a1, a2, a3⟩ := hm a haM hat
  have hF : ∀ {e}, e ∈ F \ (M ∪ X) → e ∈ F ∧ e ∉ M ∧ e ∉ X := by
    intro e he
    simp only [Finset.mem_sdiff, Finset.mem_union, not_or] at he
    exact he
  obtain ⟨pF, pM, pX⟩ := hF hp
  obtain ⟨zF, zM, zX⟩ := hF hz
  obtain ⟨yF, yM, yX⟩ := hF hy
  have mk : ∀ {e}, e ∈ F → e ∉ M → e ∉ X → e ∈ F \ (M ∪ X) := by
    intro e h1 h2 h3
    simp only [Finset.mem_sdiff, Finset.mem_union, not_or]
    exact ⟨h1, h2, h3⟩
  -- the edges at an end `w` of `z` whose other edge in the path is `r`
  have key : ∀ r ∈ F, r ∉ M → r ∉ X → r ≠ z → ∀ w x, n r = s(w, x) → w ∈ n z → x ∉ n a →
      w ∉ n a → ∀ g ∈ F, ∀ u, n g = s(u, w) → u ∈ n a → False := by
    intro r hr rM rX hrz w x nr wz xa wa g hg u ng ua
    have wr : w ∈ n r := by rw [nr]; simp
    have wg : w ∈ n g := by rw [ng]; simp
    have hgz : g ≠ z := by
      rintro rfl
      rw [nz] at ng
      have : u ∈ s(x₁, x₂) := by rw [ng]; simp
      rcases Sym2.mem_iff.1 this with rfl | rfl
      · exact a1 ua
      · exact a2 ua
    have hgr : g ≠ r := by
      rintro rfl
      have : u ∈ s(w, x) := by rw [← nr, ng]; simp
      rcases Sym2.mem_iff.1 this with rfl | rfl
      · exact wa ua
      · exact xa ua
    by_cases gM : g ∈ M
    · have := hmat a haM g gM u ua (by rw [ng]; simp)
      subst this
      exact wa wg
    · have h3 : ∀ m ∈ M, w ∈ n m → False := by
        intro m hm' wm
        exact four_edges hdeg hr zF hg (hM hm') hrz (Ne.symm hgr) (fun h => rM (h ▸ hm'))
          (Ne.symm hgz) (fun h => zM (h ▸ hm')) (fun h => gM (h ▸ hm')) wr wz wg wm
      by_cases gX : g ∈ X
      · obtain ⟨m, hm', wm⟩ := h.cov g gX w wg
        exact h3 m hm' wm
      · exact three_edges hdeg2 (mk hr rM rX) hz (mk hg gM gX) hrz (Ne.symm hgr) (Ne.symm hgz)
          wr wz wg
  constructor
  · intro v hv hva
    rw [nz] at hv
    rcases Sym2.mem_iff.1 hv with rfl | rfl
    · exact a1 hva
    · exact a2 hva
  · rintro g hg ⟨u, w, ng, ua, wz⟩
    have hw : w ∈ s(x₁, x₂) := by rwa [← nz]
    rcases Sym2.mem_iff.1 hw with rfl | rfl
    · exact key p pF pM pX hpz w x₀ (by rw [np, Sym2.eq_swap]) wz a0 a1 g hg u ng ua
    · exact key y yF yM yX hyz w x₃ ny wz a3 a2 g hg u ng ua

omit [DecidableEq E] in
lemma trail_nxt {K : Finset E} {n : E → Sym2 V} {m : ℕ} {e : ℕ → E} {v : ℕ → V}
    (ht : Trail K n m e v) (hd : ∀ i j, i < j → j ≤ m → v i = v j → i = 0 ∧ j = m)
    {i j : ℕ} (hi : i < m) (hj : j < m) (hij : i ≠ j) {x : V} (h1 : x ∈ n (e i))
    (h2 : x ∈ n (e j)) : Nxt (v 0 = v m) m i j := by
  have hd' : ∀ a b, a ≤ m → b ≤ m → v a = v b → a = b ∨
      (v 0 = v m ∧ ((a = 0 ∧ b = m) ∨ (b = 0 ∧ a = m))) := by
    intro a b ha hb hab
    rcases lt_trichotomy a b with h | h | h
    · obtain ⟨rfl, rfl⟩ := hd a b h hb hab
      exact .inr ⟨hab, .inl ⟨rfl, rfl⟩⟩
    · exact .inl h
    · obtain ⟨rfl, rfl⟩ := hd b a h ha hab.symm
      exact .inr ⟨hab.symm, .inr ⟨rfl, rfl⟩⟩
  rw [(ht.1 i hi).2, Sym2.mem_iff] at h1
  rw [(ht.1 j hj).2, Sym2.mem_iff] at h2
  unfold Nxt
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;>
    rcases hd' _ _ (by omega) (by omega) (h1.symm.trans h2) with h | ⟨h, h'⟩
  · exact absurd h hij
  · omega
  · exact .inr (.inl h)
  · exact .inr (.inr ⟨h, by omega⟩)
  · exact .inl h.symm
  · exact .inr (.inr ⟨h, by omega⟩)
  · omega
  · omega

/-- A colouring of one component. -/
lemma color_trail {F M X K : Finset E} {n : E → Sym2 V} {ψ : E → ℕ} (hdeg : ∀ v, deg F n v ≤ 3)
    (hloop : ∀ e ∈ F, ¬ (n e).IsDiag) (hdeg2 : ∀ v, deg (F \ (M ∪ X)) n v ≤ 2)
    (hM : M ⊆ F) (hmat : Mat M n) (h : Hi F M X n 4 ψ) (hK : K ⊆ F \ (M ∪ X))
    {m : ℕ} {e : ℕ → E} {v : ℕ → V} (hm : 1 ≤ m) (ht : Trail K n m e v) :
    ∃ p : ℕ → ℕ, (∀ i, p i < 7) ∧ Pat (v 0 = v m) m p ∧
      ∀ i < m, p i < 4 → Free F (M ∪ X) n ψ (e i) (p i) := by
  classical
  by_cases hcl : v 0 = v m
  · have hm2 : 2 ≤ m := by
      by_contra hlt
      obtain rfl : m = 1 := by omega
      have h0 := ht.1 0 (by omega)
      apply hloop _ (Finset.mem_sdiff.1 (hK h0.1)).1
      rw [h0.2]
      simpa using hcl
    by_cases h5 : m = 5
    · subst h5
      let σ : ℕ → ℕ := fun i => if h : ∃ a ∈ M, v i ∈ n a then ψ h.choose else 4
      have hσ : ∀ i, ∀ a ∈ M, v i ∈ n a → σ i = ψ a := by
        intro i a ha hia
        have hex : ∃ a ∈ M, v i ∈ n a := ⟨a, ha, hia⟩
        simp only [σ, hex, dite_true]
        rw [hmat _ hex.choose_spec.1 a ha (v i) hex.choose_spec.2 hia]
      obtain ⟨x, hx⟩ : ∃ x, ∀ g ∈ X, ψ g = x := by
        rcases X.eq_empty_or_nonempty with rfl | ⟨g, hg⟩
        · exact ⟨0, by simp⟩
        · exact ⟨ψ g, fun g' hg' => by rw [Finset.card_le_one.1 h.one g' hg' g hg]⟩
      obtain ⟨t, j, ht4, htx, hj, hs⟩ := slot σ x
      have hne : ∀ i < 5, ∀ j < 5, i ≠ j → e i ≠ e j := fun i hi j hj h h' => h (ht.2 i hi j hj h')
      have hsl : ∀ i < 5, i ≠ j → ∀ a ∈ M, ψ a = t → v i ∉ n a := by
        intro i hi hij a ha hat hv
        exact hs i hi hij ((hσ i a ha hv).trans hat)
      have hXt : ∀ g ∈ X, ψ g ≠ t := fun g hg h' => htx (h'.symm.trans (hx g hg))
      have hall : ∀ a b c : ℕ, a < 5 → b < 5 → c < 5 → a ≠ b → c ≠ b → ∀ i₀ i₁ i₂ i₃ : ℕ,
          i₀ < 5 → i₁ < 5 → i₂ < 5 → i₃ < 5 → i₀ ≠ j → i₁ ≠ j → i₂ ≠ j → i₃ ≠ j →
          n (e a) = s(v i₀, v i₁) → n (e b) = s(v i₁, v i₂) → n (e c) = s(v i₂, v i₃) →
          Free F (M ∪ X) n ψ (e b) t := by
        intro a b c ha hb hc hab hcb i₀ i₁ i₂ i₃ l0 l1 l2 l3 k0 k1 k2 k3 na nb nc
        exact free_mid hdeg hdeg2 hM hmat h (hK (ht.1 a ha).1) (hK (ht.1 b hb).1)
          (hK (ht.1 c hc).1) (hne a ha b hb hab) (hne c hc b hb hcb) na nb nc hXt
          fun a' ha' hat => ⟨hsl _ l0 k0 a' ha' hat, hsl _ l1 k1 a' ha' hat,
            hsl _ l2 k2 a' ha' hat, hsl _ l3 k3 a' ha' hat⟩
      have n0 := (ht.1 0 (by omega)).2
      have n1 := (ht.1 1 (by omega)).2
      have n2 := (ht.1 2 (by omega)).2
      have n3 := (ht.1 3 (by omega)).2
      have n4 := (ht.1 4 (by omega)).2
      rw [show 4 + 1 = 5 from rfl, ← hcl] at n4
      have hfree : Free F (M ∪ X) n ψ (e ((j + 2) % 5)) t := by
        interval_cases j
        · exact hall 1 2 3 (by omega) (by omega) (by omega) (by omega) (by omega) 1 2 3 4
            (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
            (by omega) n1 n2 n3
        · exact hall 2 3 4 (by omega) (by omega) (by omega) (by omega) (by omega) 2 3 4 0
            (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
            (by omega) n2 n3 n4
        · exact hall 3 4 0 (by omega) (by omega) (by omega) (by omega) (by omega) 3 4 0 1
            (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
            (by omega) n3 n4 n0
        · exact hall 4 0 1 (by omega) (by omega) (by omega) (by omega) (by omega) 4 0 1 2
            (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
            (by omega) n4 n0 n1
        · exact hall 0 1 2 (by omega) (by omega) (by omega) (by omega) (by omega) 0 1 2 3
            (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
            (by omega) n0 n1 n2
      refine ⟨_, fun i => ?_, pat_five _ ht4 (Nat.mod_lt (j + 2) (by omega)), fun i hi hi4 => ?_⟩
      · split_ifs <;> omega
      · by_cases hi0 : i = (j + 2) % 5
        · rw [ite_eq_left hi0, hi0]
          exact hfree
        · rw [ite_eq_right hi0] at hi4
          omega
    · obtain ⟨p, hp, hP⟩ := pat_closed m (cl := v 0 = v m) hm2 h5
      exact ⟨_, fun i => by have := hp i; omega, hP, fun i _ h' => by omega⟩
  · exact ⟨_, fun i => by omega, pat_open m hcl, fun i _ h' => by omega⟩

/-- A colouring of all components. -/
lemma color_rest {F M X : Finset E} {n : E → Sym2 V} {ψ : E → ℕ} (hdeg : ∀ v, deg F n v ≤ 3)
    (hloop : ∀ e ∈ F, ¬ (n e).IsDiag) (hdeg2 : ∀ v, deg (F \ (M ∪ X)) n v ≤ 2)
    (hM : M ⊆ F) (hmat : Mat M n) (h : Hi F M X n 4 ψ) (k : ℕ) :
    ∀ K ⊆ F \ (M ∪ X), K.card ≤ k → ∃ c : E → ℕ, (∀ e ∈ K, c e < 7) ∧ Star K n c ∧
      ∀ z ∈ K, c z < 4 → Free F (M ∪ X) n ψ z (c z) := by
  classical
  induction k with
  | zero =>
    intro K _ hk
    obtain rfl : K = ∅ := Finset.card_eq_zero.1 (by omega)
    exact ⟨fun _ => 0, by simp, ⟨by simp, by simp⟩, by simp⟩
  | succ k ih =>
    intro K hK hk
    rcases K.eq_empty_or_nonempty with rfl | hne
    · exact ⟨fun _ => 0, by simp, ⟨by simp, by simp⟩, by simp⟩
    have hdegK : ∀ v, deg K n v ≤ 2 := fun v => (Finset.card_le_card fun e he =>
      mem_inc.2 ⟨hK (mem_inc.1 he).1, (mem_inc.1 he).2⟩).trans (hdeg2 v)
    obtain ⟨m, e, v, hm, ht, hd, hmax⟩ := exists_trail
      (fun e he => hloop e (Finset.mem_sdiff.1 (hK he)).1) hdegK hne
    obtain ⟨p, hp7, hP, hfree⟩ := color_trail hdeg hloop hdeg2 hM hmat h hK hm ht
    set T := (Finset.range m).image e with hT
    have hTm : ∀ f, f ∈ T ↔ ∃ i < m, e i = f := by simp [hT]
    have hTK : ∀ f ∈ T, f ∈ K := by
      intro f hf
      obtain ⟨i, hi, rfl⟩ := (hTm f).1 hf
      exact (ht.1 i hi).1
    obtain ⟨c', hc7, hcS, hcF⟩ := ih (K \ T) (Finset.sdiff_subset.trans hK) (by
      have h1 : (K \ T).card < K.card := Finset.card_lt_card (Finset.sdiff_ssubset hTK
        ⟨e 0, (hTm _).2 ⟨0, by omega, rfl⟩⟩)
      omega)
    -- `T` is a component
    have hcomp : ∀ a ∈ T, ∀ b ∈ K, ∀ x, x ∈ n a → x ∈ n b → b ∈ T := by
      intro a ha b hb x hxa hxb
      obtain ⟨i, hi, rfl⟩ := (hTm a).1 ha
      rw [(ht.1 i hi).2, Sym2.mem_iff] at hxa
      rcases hxa with rfl | rfl
      · obtain ⟨j, hj, rfl⟩ := hmax b hb i (by omega) hxb
        exact (hTm _).2 ⟨j, hj, rfl⟩
      · obtain ⟨j, hj, rfl⟩ := hmax b hb (i + 1) (by omega) hxb
        exact (hTm _).2 ⟨j, hj, rfl⟩
    obtain ⟨c, hcT, hcK⟩ : ∃ c : E → ℕ, (∀ i < m, c (e i) = p i) ∧ ∀ f, f ∉ T → c f = c' f := by
      refine ⟨fun f => if h : ∃ i < m, e i = f then p h.choose else c' f, ?_, ?_⟩
      · intro i hi
        have hex : ∃ j < m, e j = e i := ⟨i, hi, rfl⟩
        simp only [hex, dite_true]
        rw [ht.2 _ hex.choose_spec.1 i hi hex.choose_spec.2]
      · intro f hf
        rw [hTm] at hf
        simp only [hf, dite_false]
    have hprop : ∀ a ∈ K, ∀ b ∈ K, a ≠ b → ∀ x, x ∈ n a → x ∈ n b → c a ≠ c b := by
      intro a ha b hb hab x hxa hxb
      by_cases haT : a ∈ T
      · have hbT := hcomp a haT b hb x hxa hxb
        obtain ⟨i, hi, rfl⟩ := (hTm a).1 haT
        obtain ⟨j, hj, rfl⟩ := (hTm b).1 hbT
        have hij : i ≠ j := by rintro rfl; exact hab rfl
        rw [hcT i hi, hcT j hj]
        exact hP.1 i hi j hj hij (trail_nxt ht hd hi hj hij hxa hxb)
      · have hbT : b ∉ T := fun hbT => haT (hcomp b hbT a ha x hxb hxa)
        rw [hcK a haT, hcK b hbT]
        exact hcS.proper a (Finset.mem_sdiff.2 ⟨ha, haT⟩) b (Finset.mem_sdiff.2 ⟨hb, hbT⟩) hab x
          hxa hxb
    refine ⟨c, ?_, ⟨hprop, ?_⟩, ?_⟩
    · intro f hf
      by_cases hfT : f ∈ T
      · obtain ⟨i, hi, rfl⟩ := (hTm f).1 hfT
        rw [hcT i hi]
        exact hp7 i
      · rw [hcK f hfT]
        exact hc7 f (Finset.mem_sdiff.2 ⟨hf, hfT⟩)
    · intro e₁ h₁ e₂ h₂ e₃ h₃ e₄ h₄ u x w hu h2 h3 hw h13 h24 hc1 hc2
      have u2 : u ∈ n e₂ := by rw [h2]; simp
      have x2 : x ∈ n e₂ := by rw [h2]; simp
      have x3 : x ∈ n e₃ := by rw [h3]; simp
      have w3 : w ∈ n e₃ := by rw [h3]; simp
      have h12 : e₁ ≠ e₂ := by
        rintro rfl
        exact hprop e₁ h₁ e₃ h₃ h13 x x2 x3 hc1
      have h23 : e₂ ≠ e₃ := by
        rintro rfl
        exact hprop e₁ h₁ e₂ h₂ h13 u hu u2 hc1
      have h34 : e₃ ≠ e₄ := by
        rintro rfl
        exact hprop e₂ h₂ e₃ h₃ h24 x x2 x3 hc2
      by_cases hT1 : e₁ ∈ T
      · have hT2 := hcomp e₁ hT1 e₂ h₂ u hu u2
        have hT3 := hcomp e₂ hT2 e₃ h₃ x x2 x3
        have hT4 := hcomp e₃ hT3 e₄ h₄ w w3 hw
        obtain ⟨i, hi, rfl⟩ := (hTm _).1 hT1
        obtain ⟨j, hj, rfl⟩ := (hTm _).1 hT2
        obtain ⟨k', hk', rfl⟩ := (hTm _).1 hT3
        obtain ⟨l, hl, rfl⟩ := (hTm _).1 hT4
        have q12 : i ≠ j := by rintro rfl; exact h12 rfl
        have q23 : j ≠ k' := by rintro rfl; exact h23 rfl
        have q34 : k' ≠ l := by rintro rfl; exact h34 rfl
        have q13 : i ≠ k' := by rintro rfl; exact h13 rfl
        have q24 : j ≠ l := by rintro rfl; exact h24 rfl
        rw [hcT i hi, hcT k' hk'] at hc1
        rw [hcT j hj, hcT l hl] at hc2
        exact hP.2 i hi j hj k' hk' l hl q12 q23 q34 q13 q24 (trail_nxt ht hd hi hj q12 hu u2)
          (trail_nxt ht hd hj hk' q23 x2 x3) (trail_nxt ht hd hk' hl q34 w3 hw) hc1 hc2
      · have hT2 : e₂ ∉ T := fun h' => hT1 (hcomp e₂ h' e₁ h₁ u u2 hu)
        have hT3 : e₃ ∉ T := fun h' => hT2 (hcomp e₃ h' e₂ h₂ x x3 x2)
        have hT4 : e₄ ∉ T := fun h' => hT3 (hcomp e₄ h' e₃ h₃ w hw w3)
        rw [hcK _ hT1, hcK _ hT3] at hc1
        rw [hcK _ hT2, hcK _ hT4] at hc2
        exact hcS.star e₁ (Finset.mem_sdiff.2 ⟨h₁, hT1⟩) e₂ (Finset.mem_sdiff.2 ⟨h₂, hT2⟩)
          e₃ (Finset.mem_sdiff.2 ⟨h₃, hT3⟩) e₄ (Finset.mem_sdiff.2 ⟨h₄, hT4⟩) u x w hu h2 h3 hw
          h13 h24 hc1 hc2
    · intro z hz hz4
      by_cases hzT : z ∈ T
      · obtain ⟨i, hi, rfl⟩ := (hTm z).1 hzT
        rw [hcT i hi] at hz4 ⊢
        exact hfree i hi hz4
      · rw [hcK z hzT] at hz4 ⊢
        exact hcF z (Finset.mem_sdiff.2 ⟨hz, hzT⟩) hz4

/-- The case of maximum degree three with a matching covering the vertices of degree three. -/
theorem base_step {F M X : Finset E} {n : E → Sym2 V} {ψ : E → ℕ} (hdeg : ∀ v, deg F n v ≤ 3)
    (hloop : ∀ e ∈ F, ¬ (n e).IsDiag) (hM : M ⊆ F) (hmat : Mat M n)
    (hcov : ∀ v, deg F n v = 3 → ∃ e ∈ M, v ∈ n e) (h : Hi F M X n 4 ψ) :
    ∃ c, (∀ e ∈ F, c e < 7) ∧ Star F n c := by
  classical
  have hdeg2 : ∀ v, deg (F \ (M ∪ X)) n v ≤ 2 := by
    intro v
    have hsub : inc (F \ (M ∪ X)) n v ⊆ inc F n v := fun e he =>
      mem_inc.2 ⟨(Finset.mem_sdiff.1 (mem_inc.1 he).1).1, (mem_inc.1 he).2⟩
    have h1 := Finset.card_le_card hsub
    have h2 := hdeg v
    by_cases h3 : deg F n v = 3
    · obtain ⟨m, hm, hv⟩ := hcov v h3
      have h4 : inc (F \ (M ∪ X)) n v ⊂ inc F n v := by
        refine Finset.ssubset_iff_subset_ne.2 ⟨hsub, fun h5 => ?_⟩
        have h6 : m ∈ inc (F \ (M ∪ X)) n v := by
          rw [h5]; exact mem_inc.2 ⟨hM hm, hv⟩
        exact (Finset.mem_sdiff.1 (mem_inc.1 h6).1).2 (Finset.mem_union_left _ hm)
      have h5 := Finset.card_lt_card h4
      unfold deg at *
      omega
    · unfold deg at *
      omega
  obtain ⟨c, hc7, hcS, hcF⟩ := color_rest hdeg hloop hdeg2 hM hmat h _ _ subset_rfl le_rfl
  have hm : ∀ {e}, e ∈ F → e ∉ M ∪ X → e ∈ F \ (M ∪ X) := fun h h' => Finset.mem_sdiff.2 ⟨h, h'⟩
  refine ⟨fun e => if e ∈ M ∪ X then ψ e else c e, ?_, ?_, ?_⟩
  · intro e he
    by_cases hQ : e ∈ M ∪ X
    · have := h.lt e hQ
      simp only [hQ, ite_true]; omega
    · simp only [hQ, ite_false]
      exact hc7 e (hm he hQ)
  · intro e he f hf hne v hve hvf
    by_cases hQ : e ∈ M ∪ X <;> by_cases hR : f ∈ M ∪ X
    · simp only [hQ, hR, ite_true]
      intro h'
      exact h.prop e hQ f hR hne h' v hve hvf
    · simp only [hQ, hR, ite_true, ite_false]
      intro h'
      exact (hcF f (hm hf hR) (h' ▸ h.lt e hQ) e hQ h').1 v hvf hve
    · simp only [hQ, hR, ite_true, ite_false]
      intro h'
      exact (hcF e (hm he hQ) (h' ▸ h.lt f hR) f hR h'.symm).1 v hve hvf
    · simp only [hQ, hR, ite_false]
      exact hcS.proper e (hm he hQ) f (hm hf hR) hne v hve hvf
  · intro e₁ h₁ e₂ h₂ e₃ h₃ e₄ h₄ u v w hu h2 h3 hw h13 h24
    have key : ∀ a ∈ F, ∀ b ∈ F, a ≠ b → (if a ∈ M ∪ X then ψ a else c a) =
        (if b ∈ M ∪ X then ψ b else c b) → ∀ g ∈ F, Join n g a b →
        (g ∈ X ∧ a ∈ M ∧ b ∈ M) ∨ (a ∉ M ∪ X ∧ b ∉ M ∪ X ∧ c a = c b) := by
      intro a ha b hb hab hcol g hg hj
      by_cases hQ : a ∈ M ∪ X <;> by_cases hR : b ∈ M ∪ X
      · simp only [hQ, hR, ite_true] at hcol
        exact Or.inl (h.far a hQ b hR hab hcol g hg hj)
      · simp only [hQ, hR, ite_true, ite_false] at hcol
        exact absurd hj ((hcF b (hm hb hR) (hcol ▸ h.lt a hQ) a hQ hcol).2 g hg)
      · simp only [hQ, hR, ite_true, ite_false] at hcol
        exact absurd hj.symm ((hcF a (hm ha hQ) (hcol ▸ h.lt b hR) b hR hcol.symm).2 g hg)
      · simp only [hQ, hR, ite_false] at hcol
        exact Or.inr ⟨hQ, hR, hcol⟩
    intro hc1 hc2
    have hX := h.sub
    have k1 := key e₁ h₁ e₃ h₃ h13 hc1 e₂ h₂ ⟨u, v, h2, hu, by rw [h3]; simp⟩
    have k2 := key e₂ h₂ e₄ h₄ h24 hc2 e₃ h₃ ⟨v, w, h3, by rw [h2]; simp, hw⟩
    rcases k1 with ⟨a1, a2, a3⟩ | ⟨a1, a2, a3⟩ <;> rcases k2 with ⟨b1, b2, b3⟩ | ⟨b1, b2, b3⟩
    · exact (Finset.mem_sdiff.1 (hX a1)).2 b2
    · exact b1 (Finset.mem_union_right _ a1)
    · exact a2 (Finset.mem_union_right _ b1)
    · exact hcS.star e₁ (hm h₁ a1) e₂ (hm h₂ b1) e₃ (hm h₃ a2) e₄ (hm h₄ b2) u v w hu h2
        h3 hw h13 h24 a3 b3

end Base

/-! ### The induction -/

section Main

variable {V E : Type*}

/-- The multigraph `F`, `n` has a star edge colouring with `k` colours. -/
def Col (F : Finset E) (n : E → Sym2 V) (k : ℕ) : Prop := ∃ c, (∀ e ∈ F, c e < k) ∧ Star F n c

lemma exists_ends (n : E → Sym2 V) (e : E) : ∃ u v, n e = s(u, v) := by
  induction h : n e using Sym2.ind with | _ u v => exact ⟨u, v, rfl⟩

lemma deg_mono {F F' : Finset E} {n : E → Sym2 V} (h : F' ⊆ F) (v : V) :
    deg F' n v ≤ deg F n v :=
  Finset.card_le_card fun _ he => mem_inc.2 ⟨h (mem_inc.1 he).1, (mem_inc.1 he).2⟩

variable [DecidableEq E] in
/-- Removing a matching which covers the vertices of degree `D` lowers the maximum degree. -/
lemma deg_sdiff {F M : Finset E} {n : E → Sym2 V} {D : ℕ} (hM : M ⊆ F)
    (hdeg : ∀ v, deg F n v ≤ D) {v : V} (hcov : deg F n v = D → ∃ e ∈ M, v ∈ n e) (hD : 1 ≤ D) :
    deg (F \ M) n v ≤ D - 1 := by
  by_cases h : deg F n v = D
  · obtain ⟨e, he, hv⟩ := hcov h
    exact card_side hM hdeg he hv
  · have := hdeg v
    have := deg_mono (n := n) (Finset.sdiff_subset (s := F) (t := M)) v
    omega

/-- Double counting of the edges meeting `C`. -/
lemma sum_deg {F : Finset E} {n : E → Sym2 V} (hloop : ∀ e ∈ F, ¬ (n e).IsDiag) (C : Finset V) :
    ∃ I ⊆ F, (∀ e ∈ I, ∀ v ∈ n e, v ∈ C) ∧
      ∑ v ∈ C, deg F n v = 2 * I.card + (cut F n C).card := by
  classical
  refine ⟨F.filter fun e => ∀ v ∈ n e, v ∈ C, Finset.filter_subset _ _,
    fun e he => (Finset.mem_filter.1 he).2, ?_⟩
  have h1 : ∑ v ∈ C, deg F n v = ∑ e ∈ F, (C.filter fun v => v ∈ n e).card := by
    have := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := C) (t := F)
      (fun v e => v ∈ n e)
    simp only [Finset.bipartiteAbove, Finset.bipartiteBelow] at this
    rw [← this]
    refine Finset.sum_congr rfl fun v _ => ?_
    unfold deg
    congr 1
  have h2 : cut F n C = F.filter fun e => (∃ v ∈ n e, v ∈ C) ∧ ∃ v ∈ n e, v ∉ C := by
    ext e; simp [mem_cut]
  rw [h1, h2, Finset.card_filter, Finset.card_filter, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e he => ?_
  obtain ⟨u, v, huv⟩ := exists_ends n e
  have hne : u ≠ v := by
    intro h; apply hloop e he; rw [huv, h]; simp
  rw [huv]
  have h3 : (C.filter fun x => x ∈ s(u, v)) = ({u, v} : Finset V).filter fun x => x ∈ C := by
    ext x; simp only [Finset.mem_filter, Sym2.mem_iff, Finset.mem_insert, Finset.mem_singleton]
    tauto
  rw [h3, Finset.filter_insert, Finset.filter_singleton]
  by_cases hu : u ∈ C <;> by_cases hv : v ∈ C <;> simp [hu, hv, hne]

/-- Induction step: a small cut with edges on both sides. -/
lemma glue_step [Finite V] {F : Finset E} {n : E → Sym2 V} {D : ℕ}
    (hloop : ∀ e ∈ F, ¬ (n e).IsDiag) (hdeg : ∀ v, deg F n v ≤ D)
    (ih : ∀ (F' : Finset E) (n' : E → Sym2 V), F'.card < F.card → (∀ e ∈ F', ¬ (n' e).IsDiag) →
      (∀ v, deg F' n' v ≤ D) → Col F' n' (D * (D - 1) + 1))
    {C : Finset V} (hcut : (cut F n C).card + 2 ≤ D) (hin : ∃ g ∈ F, ∀ v ∈ n g, v ∈ C)
    (hout : ∃ g ∈ F, ∀ v ∈ n g, v ∉ C) : Col F n (D * (D - 1) + 1) := by
  classical
  have := Fintype.ofFinite V
  have side : ∀ C : Finset V, (cut F n C).card + 2 ≤ D → (∃ g ∈ F, ∀ v ∈ n g, v ∉ C) →
      ∃ z, Col (F.filter fun g => ∃ v ∈ n g, v ∈ C) (fun e => (n e).map (con C z))
        (D * (D - 1) + 1) := by
    rintro C hcut ⟨g, hg, hgC⟩
    obtain ⟨z, y, hz⟩ := exists_ends n g
    have hzC : z ∉ C := hgC z (by simp [hz])
    refine ⟨z, ih _ _ ?_ ?_ ?_⟩
    · refine Finset.card_lt_card (Finset.filter_ssubset.2 ⟨g, hg, ?_⟩)
      rintro ⟨v, hv, hvC⟩
      exact hgC v hv hvC
    · intro e he
      obtain ⟨heF, v, hv, hvC⟩ := Finset.mem_filter.1 he
      obtain ⟨w, hw⟩ := Sym2.mem_iff_exists.1 hv
      have hvw : v ≠ w := by
        intro h; apply hloop e heF; rw [hw, h]; simp
      change ¬ ((n e).map (con C z)).IsDiag
      rw [hw, Sym2.map_mk, Sym2.mk_isDiag_iff, con_in hvC]
      by_cases hwC : w ∈ C
      · rwa [con_in hwC]
      · rw [con_out hwC]
        rintro rfl
        exact hzC hvC
    · intro v
      by_cases hvC : v ∈ C
      · refine (Finset.card_le_card fun e he => ?_).trans (hdeg v)
        obtain ⟨h1, h2⟩ := mem_inc.1 he
        obtain ⟨x, hx, hxv⟩ := Sym2.mem_map.1 h2
        refine mem_inc.2 ⟨(Finset.mem_filter.1 h1).1, ?_⟩
        by_cases hxC : x ∈ C
        · rw [con_in hxC] at hxv
          exact hxv ▸ hx
        · rw [con_out hxC] at hxv
          exact absurd (hxv ▸ hvC) hzC
      · refine (Finset.card_le_card (t := cut F n C) fun e he => ?_).trans (by omega)
        obtain ⟨h1, h2⟩ := mem_inc.1 he
        obtain ⟨x, hx, hxv⟩ := Sym2.mem_map.1 h2
        obtain ⟨h3, h4⟩ := Finset.mem_filter.1 h1
        refine mem_cut.2 ⟨h3, h4, x, hx, fun hxC => ?_⟩
        rw [con_in hxC] at hxv
        exact hvC (hxv ▸ hxC)
  obtain ⟨z, c₁, h₁, s₁⟩ := side C hcut hout
  have hcc : cut F n Cᶜ = cut F n C := by
    ext e
    simp only [mem_cut, Finset.mem_compl, not_not]
    tauto
  obtain ⟨z', c₂, h₂, s₂⟩ := side Cᶜ (by rw [hcc]; exact hcut) (by
    obtain ⟨g, hg, h⟩ := hin
    exact ⟨g, hg, fun v hv => by simpa using h v hv⟩)
  exact glue (C := C) (C' := Cᶜ) rfl hcut hdeg (by simp) (by simp) (by simp) s₁ h₁ s₂ h₂

variable [DecidableEq E] in
/-- The ends of a matching edge with a full neighbourhood have maximum degree. -/
lemma full_deg {F M K : Finset E} {n : E → Sym2 V} {D : ℕ} (hM : M ⊆ F) (hmat : Mat M n)
    (hdeg : ∀ v, deg F n v ≤ D) (hKM : K ⊆ M) {e : E} (he : e ∈ K)
    (hfull : 2 * (D - 1) ≤ (nb F M n K e).card) {v : V} (hv : v ∈ n e) : D ≤ deg F n v := by
  classical
  obtain ⟨u, hu⟩ := Sym2.mem_iff_exists.1 hv
  have h1 : touch F M n e ⊆ inc (F \ M) n v ∪ inc (F \ M) n u := by
    intro g hg
    obtain ⟨hg1, w, hw, hw2⟩ := mem_touch.1 hg
    rw [hu, Sym2.mem_iff] at hw
    rw [Finset.mem_union, mem_inc, mem_inc]
    rcases hw with rfl | rfl
    · exact Or.inl ⟨hg1, hw2⟩
    · exact Or.inr ⟨hg1, hw2⟩
  have hch : ∀ e' ∈ nb F M n K e, ∃ g ∈ touch F M n e, Join n g e e' := by
    intro e' h'
    obtain ⟨h1, h2, g, h3, h4⟩ := mem_nb.1 h'
    refine ⟨g, mem_touch.2 ⟨h3, ?_⟩, h4⟩
    obtain ⟨u, v, g1, u1, v1⟩ := h4
    exact ⟨u, u1, by simp [g1]⟩
  choose! f hf1 hf2 using hch
  have h2 := Finset.card_le_card_of_injOn f hf1 (by
    intro a ha b hb hab
    have ha' := mem_nb.1 (Finset.mem_coe.1 ha)
    have hb' := mem_nb.1 (Finset.mem_coe.1 hb)
    exact join_inj hmat (hKM he) (hKM ha'.1) (hKM hb'.1) ha'.2.1 (hf2 a ha) (hab ▸ hf2 b hb))
  have h3 := (Finset.card_le_card h1).trans (Finset.card_union_le _ _)
  have h4 := card_side hM hdeg (hKM he) (v := u) (by simp [hu])
  have h5 : (inc (F \ M) n v).card + 1 ≤ deg F n v := by
    refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨fun g hg => ?_, fun h => ?_⟩)
    · exact mem_inc.2 ⟨(Finset.mem_sdiff.1 (mem_inc.1 hg).1).1, (mem_inc.1 hg).2⟩
    · have : e ∈ inc (F \ M) n v := by rw [h]; exact mem_inc.2 ⟨hM (hKM he), hv⟩
      exact (Finset.mem_sdiff.1 (mem_inc.1 this).1).2 (hKM he)
  omega

lemma count_colors {D : ℕ} (hD : 3 ≤ D) :
    (D - 1) * (D - 1 - 1) + 1 + 2 * (D - 1) = D * (D - 1) + 1 := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hD
  rw [show 3 + d - 1 = d + 2 by omega, show d + 2 - 1 = d + 1 by omega]
  ring

/-- The induction step when a matching covers all vertices of degree `D` except perhaps `w`. -/
lemma near_step {F M : Finset E} {n : E → Sym2 V} {D : ℕ} (hD : 3 ≤ D)
    (hloop : ∀ e ∈ F, ¬ (n e).IsDiag) (hdeg : ∀ v, deg F n v ≤ D)
    (hconn : ∀ C : Set V, Closed F n C → (∃ g ∈ F, ∀ v ∈ n g, v ∈ C) → ∀ g ∈ F, ∀ v ∈ n g, v ∈ C)
    (ihD : ∀ (F' : Finset E) (n' : E → Sym2 V), (∀ e ∈ F', ¬ (n' e).IsDiag) →
      (∀ v, deg F' n' v ≤ D - 1) → Col F' n' ((D - 1) * (D - 1 - 1) + 1))
    (hM : M ⊆ F) (hmat : Mat M n) {w : V} (hw : deg F n w = D)
    (hcov : ∀ v, v ≠ w → deg F n v = D → ∃ e ∈ M, v ∈ n e) : Col F n (D * (D - 1) + 1) := by
  classical
  by_cases hwM : ∃ e ∈ M, w ∈ n e
  · have hcov' : ∀ v, deg F n v = D → ∃ e ∈ M, v ∈ n e := by
      intro v hv
      by_cases hvw : v = w
      · exact hvw ▸ hwM
      · exact hcov v hvw hv
    obtain ⟨X, ψ, h⟩ := hi_exists (by omega) hM hmat hdeg hconn
    obtain ⟨c, hc, hS⟩ := ihD (F \ M) n (fun e he => hloop e (Finset.mem_sdiff.1 he).1)
      (fun v => deg_sdiff hM hdeg (hcov' v) (by omega))
    have := compose h hS hc
    rwa [count_colors hD] at this
  push Not at hwM
  set F' := F \ inc F n w with hF'
  have hF'm : ∀ e, e ∈ F' ↔ e ∈ F ∧ w ∉ n e := by
    intro e
    rw [hF', Finset.mem_sdiff, mem_inc]
    tauto
  have hsub : F' ⊆ F := Finset.sdiff_subset
  have hMF' : M ⊆ F' := fun e he => (hF'm e).2 ⟨hM he, hwM e he⟩
  have hdeg' : ∀ v, deg F' n v ≤ D := fun v => (deg_mono hsub v).trans (hdeg v)
  obtain ⟨ψ, hψ⟩ : ∃ ψ, Hi F' M ∅ n (2 * (D - 1)) ψ := by
    refine hi_deficient hmat fun K hKM hKne => ?_
    by_contra hcon
    push Not at hcon
    obtain ⟨e, he⟩ := hKne
    have hC := hconn {v | ∃ e' ∈ K, v ∈ n e'} (by
      rintro g hg v hv ⟨e', h', hv'⟩ x hx
      have hwg : w ∉ n g := by
        intro hwg
        have h1 := full_deg hMF' hmat hdeg' hKM h' (hcon e' h') hv'
        have h2 : deg F' n v + 1 ≤ deg F n v := by
          refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨fun f hf => ?_, fun h => ?_⟩)
          · exact mem_inc.2 ⟨hsub (mem_inc.1 hf).1, (mem_inc.1 hf).2⟩
          · have : g ∈ inc F' n v := by rw [h]; exact mem_inc.2 ⟨hg, hv⟩
            exact ((hF'm g).1 (mem_inc.1 this).1).2 hwg
        have := hdeg v
        omega
      exact full_closed hMF' hmat hdeg' hKM hcon h' ((hF'm g).2 ⟨hg, hwg⟩) hv' hv x hx)
      ⟨e, hM (hKM he), fun v hv => ⟨e, he, hv⟩⟩
    obtain ⟨g, hg⟩ : (inc F n w).Nonempty := Finset.card_pos.1 (by unfold deg at hw; omega)
    obtain ⟨e', h', hw'⟩ := hC g (mem_inc.1 hg).1 w (mem_inc.1 hg).2
    exact hwM e' (hKM h') hw'
  obtain ⟨c, hc, hS⟩ := ihD (F' \ M) n
    (fun e he => hloop e (hsub (Finset.mem_sdiff.1 he).1)) (fun v => by
      by_cases hvw : v = w
      · subst hvw
        have : deg (F' \ M) n v = 0 := by
          refine Finset.card_eq_zero.2 (Finset.eq_empty_of_forall_notMem fun f hf => ?_)
          exact ((hF'm f).1 (Finset.mem_sdiff.1 (mem_inc.1 hf).1).1).2 (mem_inc.1 hf).2
        omega
      · refine deg_sdiff hMF' hdeg' (fun h => hcov v hvw ?_) (by omega)
        have := deg_mono (n := n) hsub v
        have := hdeg v
        omega)
  exact star_step hD rfl rfl hloop hdeg hw hMF' hmat hcov hψ hS hc

/-- Either a small cut finishes the induction step, or the multigraph is connected and has a
matching covering all vertices of maximum degree, with at most one exception. -/
lemma cut_or_matching [Finite V] {F : Finset E} {n : E → Sym2 V} {D : ℕ} (hD : 3 ≤ D)
    (hloop : ∀ e ∈ F, ¬ (n e).IsDiag) (hdeg : ∀ v, deg F n v ≤ D)
    (ih : ∀ (F' : Finset E) (n' : E → Sym2 V), F'.card < F.card → (∀ e ∈ F', ¬ (n' e).IsDiag) →
      (∀ v, deg F' n' v ≤ D) → Col F' n' (D * (D - 1) + 1)) :
    Col F n (D * (D - 1) + 1) ∨
    ((∀ C : Set V, Closed F n C → (∃ g ∈ F, ∀ v ∈ n g, v ∈ C) → ∀ g ∈ F, ∀ v ∈ n g, v ∈ C) ∧
      ((∃ M ⊆ F, Mat M n ∧ ∀ v, deg F n v = D → ∃ e ∈ M, v ∈ n e) ∨
      (3 < D ∧ ∃ M ⊆ F, Mat M n ∧ ∃ w, deg F n w = D ∧
        ∀ v, v ≠ w → deg F n v = D → ∃ e ∈ M, v ∈ n e))) := by
  classical
  have := Fintype.ofFinite V
  by_cases hcol : Col F n (D * (D - 1) + 1)
  · exact .inl hcol
  right
  have hno : ∀ C : Finset V, (cut F n C).card + 2 ≤ D → (∃ g ∈ F, ∀ v ∈ n g, v ∈ C) →
      ¬ ∃ g ∈ F, ∀ v ∈ n g, v ∉ C :=
    fun C h1 h2 h3 => hcol (glue_step hloop hdeg ih h1 h2 h3)
  -- the odd sets produced by the matching theorem have small cuts and contain an edge
  have hodd : ∀ C : Finset V, (∀ v ∈ C, deg F n v = D) → Odd C.card → (cut F n C).card < D →
      (∃ g ∈ F, ∀ v ∈ n g, v ∉ C) → False := by
    intro C hC hCodd hCcut hCout
    obtain ⟨I, hI, hI2, hsum⟩ := sum_deg hloop C
    rw [Finset.sum_congr rfl hC, Finset.sum_const, smul_eq_mul] at hsum
    obtain ⟨r, hr⟩ := hCodd
    rw [hr] at hsum
    have e1 : (2 * r + 1) * D = 2 * (r * D) + D := by ring
    rw [e1] at hsum
    obtain ⟨g, hg⟩ : I.Nonempty := Finset.card_pos.1 (by omega)
    exact hno C (by omega) ⟨g, hI hg, hI2 g hg⟩ hCout
  refine ⟨?_, ?_⟩
  · intro C hC hin g hg v hv
    by_contra hvC
    refine hno (Finset.univ.filter fun v => v ∈ C) ?_ (by simpa using hin) ⟨g, hg, ?_⟩
    · have : cut F n (Finset.univ.filter fun v => v ∈ C) = ∅ := by
        refine Finset.eq_empty_of_forall_notMem fun e he => ?_
        obtain ⟨h1, ⟨x, hx, hxC⟩, y, hy, hyC⟩ := mem_cut.1 he
        exact hyC (by simpa using hC e h1 x hx (by simpa using hxC) y hy)
      rw [this, Finset.card_empty]
      omega
    · intro x hx hxC
      exact hvC (hC g hg x hx (by simpa using hxC) v hv)
  have hT : ∀ v, v ∈ Finset.univ.filter (fun v => deg F n v = D) ↔ deg F n v = D := by simp
  rcases dichotomy (by omega) hloop hdeg _ fun v hv => (hT v).1 hv with
    ⟨M, hM, hmat, hcov⟩ | ⟨C, hCT, hCodd, hCcut, hC⟩
  · exact .inl ⟨M, hM, hmat, fun v hv => hcov v ((hT v).2 hv)⟩
  have hCD : ∀ v ∈ C, deg F n v = D := fun v hv => (hT v).1 (hCT hv)
  rcases hC with hC | hC
  swap
  · exact (hodd C hCD hCodd hCcut hC).elim
  right
  obtain ⟨I, hI, hI2, hsum⟩ := sum_deg hloop C
  rw [Finset.sum_congr rfl hCD, Finset.sum_const, smul_eq_mul, hC] at hsum
  have hD3 : D ≠ 3 := by
    rintro rfl
    obtain ⟨r, hr⟩ := hCodd
    omega
  refine ⟨by omega, ?_⟩
  obtain ⟨w, hw⟩ : C.Nonempty := Finset.card_pos.1 hCodd.pos
  have hwD := hCD w hw
  rcases dichotomy (by omega) hloop hdeg ((Finset.univ.filter fun v => deg F n v = D).erase w)
      fun v hv => (hT v).1 (Finset.mem_of_mem_erase hv) with
    ⟨M, hM, hmat, hcov⟩ | ⟨C', hCT', hCodd', hCcut', hC'⟩
  · exact ⟨M, hM, hmat, w, hwD, fun v hvw hv => hcov v (Finset.mem_erase.2 ⟨hvw, (hT v).2 hv⟩)⟩
  exfalso
  refine hodd C' (fun v hv => (hT v).1 (Finset.mem_of_mem_erase (hCT' hv))) hCodd' hCcut' ?_
  rcases hC' with hC' | hC'
  · obtain ⟨g, hg⟩ : (inc F n w).Nonempty := Finset.card_pos.1 (by unfold deg at hwD; omega)
    obtain ⟨hg1, hg2⟩ := mem_inc.1 hg
    refine ⟨g, hg1, fun v hv hvC => ?_⟩
    have : g ∈ cut F n C' := mem_cut.2 ⟨hg1, ⟨v, hv, hvC⟩, w, hg2, fun h =>
      (Finset.mem_erase.1 (hCT' h)).1 rfl⟩
    rw [Finset.card_eq_zero.1 hC'] at this
    simp at this
  · exact hC'

/-- **Main theorem for multigraphs.** Every loopless multigraph of maximum degree at most `D ≥ 3`
has a star edge colouring with `D (D - 1) + 1` colours. -/
theorem multi [Finite V] {D : ℕ} (hD : 3 ≤ D) : ∀ (F : Finset E) (n : E → Sym2 V),
    (∀ e ∈ F, ¬ (n e).IsDiag) → (∀ v, deg F n v ≤ D) → Col F n (D * (D - 1) + 1) := by
  classical
  induction D, hD using Nat.le_induction with
  | base =>
    intro F
    induction hk : F.card using Nat.strong_induction_on generalizing F with
    | _ k ih =>
      subst hk
      intro n hloop hdeg
      rcases cut_or_matching le_rfl hloop hdeg fun F' n' h => ih _ h F' rfl n' with
        h | ⟨hconn, ⟨M, hM, hmat, hcov⟩ | ⟨h, -⟩⟩
      · exact h
      · obtain ⟨X, ψ, h⟩ := hi_exists (by omega) hM hmat hdeg hconn
        exact base_step hdeg hloop hM hmat hcov h
      · omega
  | succ D hD ihD =>
    intro F
    induction hk : F.card using Nat.strong_induction_on generalizing F with
    | _ k ih =>
      subst hk
      intro n hloop hdeg
      rcases cut_or_matching (by omega) hloop hdeg fun F' n' h => ih _ h F' rfl n' with
        h | ⟨hconn, ⟨M, hM, hmat, hcov⟩ | ⟨-, M, hM, hmat, w, hw, hcov⟩⟩
      · exact h
      · by_cases hex : ∃ w, deg F n w = D + 1
        · obtain ⟨w, hw⟩ := hex
          exact near_step (by omega) hloop hdeg hconn ihD hM hmat hw fun v _ => hcov v
        · push Not at hex
          obtain ⟨c, hc, hS⟩ := ihD F n hloop fun v => by
            have := hdeg v
            have := hex v
            omega
          refine ⟨c, fun e he => (hc e he).trans_le ?_, hS⟩
          exact Nat.add_le_add_right (Nat.mul_le_mul (by omega) (by omega)) 1
      · exact near_step (by omega) hloop hdeg hconn ihD hM hmat hw hcov

end Main

/-! ### Simple graphs -/

section Simple

open SimpleGraph

variable {V : Type*}

/-- The walk `p` uses at most two colours. -/
def Bicoloured {G : SimpleGraph V} {k : ℕ} (c : G.edgeSet → Fin k) {a b : V} (p : G.Walk a b) :
    Prop :=
  ∃ i j, ∀ e, ∀ he : e ∈ p.edges,
    c ⟨e, p.edges_subset_edgeSet he⟩ = i ∨ c ⟨e, p.edges_subset_edgeSet he⟩ = j

/-- `c` is a **star edge colouring** of `G`: edges with a common end have different colours, and no
path and no cycle with four edges is coloured with at most two colours. -/
def IsStarEdgeColouring (G : SimpleGraph V) {k : ℕ} (c : G.edgeSet → Fin k) : Prop :=
  (∀ e f : G.edgeSet, e ≠ f → (∃ v, v ∈ e.val ∧ v ∈ f.val) → c e ≠ c f) ∧
  (∀ ⦃a b : V⦄ (p : G.Walk a b), p.IsPath → p.length = 4 → ¬ Bicoloured c p) ∧
  (∀ ⦃a : V⦄ (p : G.Walk a a), p.IsCycle → p.length = 4 → ¬ Bicoloured c p)

/-- `G` has a star edge colouring with `k` colours. -/
def StarEdgeColourable (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∃ c : G.edgeSet → Fin k, IsStarEdgeColouring G c

/-- The star chromatic index `st'(G)`. -/
noncomputable def starChromaticIndex (G : SimpleGraph V) : ℕ := sInf {k | StarEdgeColourable G k}

/-- **Main theorem.** Every finite simple graph of maximum degree at most `Δ`, where `Δ ≥ 3`, has a
star edge colouring with `Δ (Δ - 1) + 1 = Δ² - Δ + 1` colours. -/
theorem starEdgeColourable_of_maxDegree_le [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {Δ : ℕ} (hΔ : 3 ≤ Δ) (h : G.maxDegree ≤ Δ) : StarEdgeColourable G (Δ * (Δ - 1) + 1) := by
  classical
  obtain ⟨c, hc, hS⟩ := multi hΔ G.edgeFinset (fun e => e)
    (fun e he => G.not_isDiag_of_mem_edgeSet (mem_edgeFinset.1 he)) (fun v => by
      refine le_trans ?_ ((G.degree_le_maxDegree v).trans h)
      rw [← G.card_incidenceFinset_eq_degree]
      refine Finset.card_le_card fun e he => ?_
      obtain ⟨h1, h2⟩ := mem_inc.1 he
      exact mem_incidenceFinset.2 ⟨mem_edgeFinset.1 h1, h2⟩)
  have hm : ∀ e : G.edgeSet, e.val ∈ G.edgeFinset := fun e => mem_edgeFinset.2 e.property
  -- a two-coloured trail with four edges is impossible
  have key : ∀ ⦃a b : V⦄ (p : G.Walk a b), p.IsTrail → p.length = 4 →
      ¬ Bicoloured (fun e : G.edgeSet => (⟨c e.val, hc _ (hm e)⟩ : Fin (Δ * (Δ - 1) + 1))) p := by
    rintro a b p hp hl ⟨i, j, hij⟩
    match p, hl with
    | .cons (v := x₁) h₁ (.cons (v := x₂) h₂ (.cons (v := x₃) h₃ (.cons h₄ .nil))), _ =>
      have hnd := hp.edges_nodup
      simp only [Walk.edges_cons, Walk.edges_nil, List.nodup_cons, List.mem_cons,
        List.not_mem_nil, or_false, not_or] at hnd
      obtain ⟨⟨n12, n13, n14⟩, ⟨n23, n24⟩, n34, -⟩ := hnd
      have k1 := hij s(a, x₁) (by simp)
      have k2 := hij s(x₁, x₂) (by simp)
      have k3 := hij s(x₂, x₃) (by simp)
      have k4 := hij s(x₃, b) (by simp)
      have m1 : s(a, x₁) ∈ G.edgeFinset := mem_edgeFinset.2 h₁
      have m2 : s(x₁, x₂) ∈ G.edgeFinset := mem_edgeFinset.2 h₂
      have m3 : s(x₂, x₃) ∈ G.edgeFinset := mem_edgeFinset.2 h₃
      have m4 : s(x₃, b) ∈ G.edgeFinset := mem_edgeFinset.2 h₄
      have p12 := hS.proper _ m1 _ m2 n12 x₁ (by simp) (by simp)
      have p23 := hS.proper _ m2 _ m3 n23 x₂ (by simp) (by simp)
      have p34 := hS.proper _ m3 _ m4 n34 x₃ (by simp) (by simp)
      have hst := hS.star _ m1 _ m2 _ m3 _ m4 x₁ x₂ x₃ (by simp) rfl rfl (by simp) n13 n24
      simp only [Fin.ext_iff] at k1 k2 k3 k4
      omega
  refine ⟨fun e => ⟨c e.val, hc _ (hm e)⟩, ?_, fun a b p hp => key p hp.isTrail,
    fun a p hp => key p hp.isTrail⟩
  rintro e f hef ⟨v, hv, hv'⟩ h'
  exact hS.proper _ (hm e) _ (hm f) (fun h => hef (Subtype.ext h)) v hv hv' (Fin.ext_iff.1 h')

/-- The star chromatic index is at most `Δ² - Δ + 1` whenever the maximum degree `Δ` is at least
three. -/
theorem starChromaticIndex_le [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (h : 3 ≤ G.maxDegree) :
    starChromaticIndex G ≤ G.maxDegree ^ 2 - G.maxDegree + 1 := by
  have h1 : starChromaticIndex G ≤ _ := Nat.sInf_le (s := {k | StarEdgeColourable G k})
    (starEdgeColourable_of_maxDegree_le G h le_rfl)
  rwa [Nat.mul_sub_one, ← sq] at h1

/-- Maximum degree at most three: seven colours (Dvořák, Mohar and Šámal). -/
theorem starEdgeColourable_seven_of_maxDegree_le_three [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (h : G.maxDegree ≤ 3) : StarEdgeColourable G 7 :=
  starEdgeColourable_of_maxDegree_le G le_rfl h

/-- Maximum degree at most four: thirteen colours. -/
theorem starEdgeColourable_thirteen_of_maxDegree_le_four [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (h : G.maxDegree ≤ 4) : StarEdgeColourable G 13 :=
  starEdgeColourable_of_maxDegree_le G (by omega) h

/-- Maximum degree at most five: twenty-one colours. -/
theorem starEdgeColourable_twentyOne_of_maxDegree_le_five [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (h : G.maxDegree ≤ 5) : StarEdgeColourable G 21 :=
  starEdgeColourable_of_maxDegree_le G (by omega) h

/-- Maximum degree at most six: thirty-one colours. -/
theorem starEdgeColourable_thirtyOne_of_maxDegree_le_six [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (h : G.maxDegree ≤ 6) : StarEdgeColourable G 31 :=
  starEdgeColourable_of_maxDegree_le G (by omega) h

end Simple

section Sanity

open SimpleGraph

/-- Three colours do not suffice for the cycle `C₅`, so `Δ² - Δ + 1` fails for `Δ = 2`, and the
hypothesis `3 ≤ Δ` cannot be dropped. -/
theorem cycleGraph_five_not_three : ¬ StarEdgeColourable (cycleGraph 5) 3 := by
  rintro ⟨c, h1, h2, -⟩
  have hadj : ∀ i : Fin 5, (cycleGraph 5).Adj i (i + 1) := by decide
  let f : Fin 5 → Fin 3 := fun i => c ⟨s(i, i + 1), hadj i⟩
  have hp : ∀ i, f i ≠ f (i + 1) := by
    intro i
    refine h1 _ _ (fun h => ?_) ⟨i + 1, by simp, by simp⟩
    have h' : s(i, i + 1) = s(i + 1, i + 1 + 1) := congrArg Subtype.val h
    clear h
    revert i
    decide
  have hs : ∀ i, f i = f (i + 2) → f (i + 1) ≠ f (i + 3) := by
    intro i h13 h24
    have hw : ∀ i : Fin 5, i + 1 + 1 = i + 2 ∧ i + 2 + 1 = i + 3 := by decide
    let p : (cycleGraph 5).Walk i (i + 1 + 1 + 1 + 1) :=
      .cons (hadj i) (.cons (hadj _) (.cons (hadj _) (.cons (hadj _) .nil)))
    refine h2 p ?_ rfl ⟨f i, f (i + 1), ?_⟩
    · rw [Walk.isPath_def]
      change [i, i + 1, i + 1 + 1, i + 1 + 1 + 1, i + 1 + 1 + 1 + 1].Nodup
      clear h13 h24
      revert i
      decide
    · intro e he
      simp only [p, Walk.edges_cons, Walk.edges_nil, List.mem_cons, List.not_mem_nil,
        or_false] at he
      rcases he with rfl | rfl | rfl | rfl
      · exact .inl rfl
      · exact .inr rfl
      · left; rw [h13, ← (hw i).1]
      · right; rw [h24, ← (hw i).2, ← (hw i).1]
  have : ∀ a b c d e : Fin 3, a ≠ b → b ≠ c → c ≠ d → d ≠ e → e ≠ a → (a = c → b ≠ d) →
      (b = d → c ≠ e) → (c = e → d ≠ a) → (d = a → e ≠ b) → (e = b → a ≠ c) → False := by decide
  exact this (f 0) (f 1) (f 2) (f 3) (f 4) (hp 0) (hp 1) (hp 2) (hp 3) (hp 4) (hs 0) (hs 1) (hs 2)
    (hs 3) (hs 4)

/-- If one forbids two-coloured paths with *three* edges, the notion becomes strong edge colouring:
then `K₃,₃` needs nine colours, and no bound below nine can hold for maximum degree three. This is
why the definition above has to speak about four edges. -/
theorem three_edge_version_fails (c : (completeBipartiteGraph (Fin 3) (Fin 3)).edgeSet → Fin 8)
    (h1 : ∀ e f, e ≠ f → (∃ v, v ∈ e.val ∧ v ∈ f.val) → c e ≠ c f)
    (h2 : ∀ ⦃a b⦄ (p : (completeBipartiteGraph (Fin 3) (Fin 3)).Walk a b), p.IsPath →
      p.length = 3 → ¬ Bicoloured c p) : False := by
  have hadj : ∀ x : Fin 3 × Fin 3,
      (completeBipartiteGraph (Fin 3) (Fin 3)).Adj (.inl x.1) (.inr x.2) := by simp
  have hinj : Function.Injective fun x : Fin 3 × Fin 3 => c ⟨s(.inl x.1, .inr x.2), hadj x⟩ := by
    rintro ⟨a, b⟩ ⟨a', b'⟩ h
    by_contra hne
    by_cases ha : a = a'
    · subst ha
      exact h1 _ _ (fun h' => hne (by simpa using congrArg Subtype.val h'))
        ⟨.inl a, by simp, by simp⟩ h
    by_cases hb : b = b'
    · subst hb
      exact h1 _ _ (fun h' => hne (by simpa using congrArg Subtype.val h'))
        ⟨.inr b, by simp, by simp⟩ h
    refine h2 (.cons (hadj (a, b)) (.cons (hadj (a', b)).symm (.cons (hadj (a', b')) .nil))) ?_ rfl
      ⟨c ⟨s(.inl a, .inr b), hadj (a, b)⟩, c ⟨s(.inl a', .inr b), hadj (a', b)⟩, ?_⟩
    · simp [Walk.isPath_def, ha, hb]
    · intro e he
      simp only [Walk.edges_cons, Walk.edges_nil, List.mem_cons, List.not_mem_nil,
        or_false] at he
      rcases he with rfl | rfl | rfl
      · exact .inl rfl
      · right; congr 1; exact Subtype.ext Sym2.eq_swap
      · exact .inl h.symm
  have := Fintype.card_le_of_injective _ hinj
  simp at this

/-- The theorem applies to concrete graphs: `K₄`, `K₅`, `K₆`, `K₇` and `K₃,₃`. -/
example : StarEdgeColourable (⊤ : SimpleGraph (Fin 4)) 7 :=
  starEdgeColourable_seven_of_maxDegree_le_three _ (by decide)

example : StarEdgeColourable (⊤ : SimpleGraph (Fin 5)) 13 :=
  starEdgeColourable_thirteen_of_maxDegree_le_four _ (by decide)

example : StarEdgeColourable (⊤ : SimpleGraph (Fin 6)) 21 :=
  starEdgeColourable_twentyOne_of_maxDegree_le_five _ (by decide)

example : StarEdgeColourable (⊤ : SimpleGraph (Fin 7)) 31 :=
  starEdgeColourable_thirtyOne_of_maxDegree_le_six _ (by decide)

end Sanity

#print axioms multi
#print axioms starEdgeColourable_of_maxDegree_le
#print axioms starChromaticIndex_le
#print axioms starEdgeColourable_seven_of_maxDegree_le_three
#print axioms starEdgeColourable_thirteen_of_maxDegree_le_four
#print axioms starEdgeColourable_twentyOne_of_maxDegree_le_five
#print axioms starEdgeColourable_thirtyOne_of_maxDegree_le_six
#print axioms cycleGraph_five_not_three
#print axioms three_edge_version_fails

end F8StarEdgeClaude
