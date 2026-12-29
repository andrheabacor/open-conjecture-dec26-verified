/-
Y. Goto and Y. Sano, The fashion game on complete multipartite graphs,
arXiv:2612.25267v1, Section 4, all-rebel case. Exact answer for part size 3.

Rows are the parts and columns are actions. The same-action neighbours of
any user of c in row r number the column total minus the entry at (r,c).
For a cap 3t-1 a column larger than 3t must have size 3t+1 with every
nonzero entry at least two. Charging (t+1)x - floor(x/2) to a cell of size
x bounds each column charge above by 3t(t+1) and each row charge below by 3t+2.
The construction realizes every possible saving with pairs and singletons.
-/
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.Ring

open Finset
namespace D30X7

/-- An action profile for the all-rebel game on a complete multipartite graph
with three players per part, up to permuting players within a part.
The entry at r,c counts players in part r taking action c. A player sees
all users of their action outside their part. The cap is on this number. -/
def Profile {R C : Type} [Fintype R] [Fintype C] (x : R → C → ℕ) (h : ℕ) : Prop :=
  (∀ r, ∑ c, x r c = 3) ∧
  ∀ r c, 0 < x r c → ∑ i, x i c ≤ h + x r c

/-- Some profile on m parts with k available actions has maximum defect ≤ h.
This is utility at least 3(m-1) - 2h for every rebel. -/
def Fits (m k h : ℕ) : Prop :=
  ∃ (R C : Type) (_ : Fintype R) (_ : Fintype C),
    Fintype.card R = m ∧ Fintype.card C = k ∧ ∃ x : R → C → ℕ, Profile x h

variable {R : Type} [Fintype R]

private lemma col {x : R → ℕ} {t : ℕ} (ht : 1 ≤ t)
    (hx : ∀ i, x i ≤ 3)
    (hd : ∀ i, 0 < x i → ∑ j, x j ≤ 3*t-1 + x i) :
    (t+1) * (∑ i, x i) ≤ (t+1)*(3*t) + ∑ i, x i / 2 := by
  by_cases h : ∑ i, x i ≤ 3*t
  · exact le_trans (Nat.mul_le_mul_left _ h) (Nat.le_add_right _ _)
  have h2 : ∀ i, x i ≤ 3 * (x i / 2) := by
    intro i
    specialize hd i
    have := hx i
    omega
  have hm := sum_le_sum (s := univ) (fun i _ => h2 i)
  rw [← mul_sum] at hm
  have eq : ∑ i, x i = 3*t+1 := by
    by_contra ne
    have h3 : ∀ i, x i = 3 * (x i / 2) := by
      intro i
      specialize hd i
      have := hx i
      omega
    have e := sum_congr (s₁ := univ) rfl (fun i _ => h3 i)
    rw [← mul_sum] at e
    have b : ∃ i, 0 < x i := by
      by_contra! g
      have z : ∑ i, x i = 0 := sum_eq_zero fun i _ => Nat.eq_zero_of_le_zero (g i)
      omega
    obtain ⟨i, hi⟩ := b
    change (∑ j, x j) = 3 * ∑ j, x j / 2 at e
    specialize hd i hi
    have := hx i
    omega
  rw [eq, mul_add, mul_one]
  exact Nat.add_le_add_left (by omega) _

/-- The upper bound when the allowed defect is one below a multiple of three. -/
theorem capacity_bound {m k t : ℕ} (ht : 1 ≤ t) (h : Fits m k (3*t-1)) :
    (3*t+2)*m ≤ k*(3*t*(t+1)) := by
  obtain ⟨R,C,ir,ic,rfl,rfl,x,hr,hc⟩ := h
  have hx (r : R) (c : C) : x r c ≤ 3 :=
    (single_le_sum (f := x r) (fun _ _ => Nat.zero_le _) (mem_univ c)).trans (hr r).le
  have b (r : R) : ∑ c, x r c / 2 ≤ 1 := by
    have z := sum_le_sum (s := univ) (fun c _ => Nat.div_mul_le_self (x r c) 2)
    rw [← sum_mul, hr] at z
    omega
  have a := sum_le_sum (s := univ) fun c _ =>
    col (x := fun r => x r c) ht (fun r => hx r c) (fun r => hc r c)
  rw [← mul_sum, sum_comm, sum_add_distrib, sum_comm (f := fun c r => x r c / 2)] at a
  simp only [hr, sum_const, card_univ, nsmul_eq_mul, Nat.cast_id] at a
  have d := sum_le_sum (s := univ) (fun r _ => b r)
  simp only [sum_const, card_univ, nsmul_eq_mul, Nat.cast_id, mul_one] at d
  have e := a.trans (Nat.add_le_add_left d _)
  ring_nf at e ⊢
  omega



/- Use 3d heavy colours, each with t-1 whole parts and two pairs.
The remaining singletons are placed in 2d slots of size three among
the b ordinary colours. Fill the other slots with whole parts. -/
private theorem construct (t d b l : ℕ) (ht : 1 ≤ t) (hs : 2*d+l = b*t) :
    Fits ((3*d+b)*t + d) (3*d+b) (3*t-1) := by
  let H := Fin (3*d)
  let B := Fin b
  let P := Fin (2*d)
  let L := Fin l
  let e : H × Fin 2 ≃ P × Fin 3 := Fintype.equivOfCardEq (by
    simp [H, P]
    omega)
  let f : P ⊕ L ≃ B × Fin t := Fintype.equivOfCardEq (by simp [P, L, B, hs])
  let g (u : P ⊕ L) := (f u).1
  let x : (H × Fin (t-1)) ⊕ (H × Fin 2) ⊕ L → H ⊕ B → ℕ
    | .inl a, .inl c => if a.1 = c then 3 else 0
    | .inr (.inl a), .inl c => if a.1 = c then 2 else 0
    | .inr (.inl a), .inr c => if g (.inl (e a).1) = c then 1 else 0
    | .inr (.inr a), .inr c => if g (.inr a) = c then 3 else 0
    | _, _ => 0
  refine ⟨_, _, inferInstance, inferInstance, ?_, ?_, x, ?_, ?_⟩
  · simp only [Fintype.card_sum, Fintype.card_prod, H, L, Fintype.card_fin]
    rw [Nat.mul_sub, mul_one, add_mul, ← hs]
    have := Nat.mul_le_mul_left (3*d) ht
    omega
  · simp [H,B]
  · rintro (a | a | a) <;> simp [Fintype.sum_sum_type, x]
  · intro r c hr
    cases c with
    | inl c =>
      have m : (∑ i, x i (.inl c)) = (t-1)*3 + 2*2 := by
        simp [Fintype.sum_sum_type, Fintype.sum_prod_type_right, x, sum_const, nsmul_eq_mul]
      rw [m]
      rcases r with a | a | a <;> simp [x] at hr ⊢ <;> (split at hr <;> rename_i he <;> simp [he] <;> omega)
    | inr c =>
      have aux : (∑ a : H × Fin 2, if g (.inl (e a).1) = c then 1 else 0) =
          ∑ p : P, if g (.inl p) = c then 3 else 0 := by
        rw [e.sum_comp (fun a => if g (.inl a.1) = c then 1 else (0:ℕ))]
        rw [Fintype.sum_prod_type]
        apply sum_congr rfl
        intro p _
        by_cases hh : g (.inl p) = c <;> simp [hh]
      have m : (∑ i, x i (.inr c)) = 3*t := by
        simp only [Fintype.sum_sum_type, x, sum_const_zero, zero_add]
        rw [aux, ← Fintype.sum_sum_type (fun a => if g a = c then 3 else (0:ℕ))]
        unfold g
        rw [f.sum_comp (fun a => if a.1 = c then 3 else (0:ℕ))]
        simp [Fintype.sum_prod_type_right, sum_const, nsmul_eq_mul, Nat.mul_comm]
      omega

private lemma restrict {m n k h : ℕ} (hm : m ≤ n) (hn : Fits n k h) : Fits m k h := by
  obtain ⟨R,C,ir,ic,rfl,rfl,x,hr,hc⟩ := hn
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α := Fin m) (β := R)
    (by simpa using hm)
  refine ⟨Fin m, C, inferInstance, ic, Fintype.card_fin _, rfl, fun i => x (e i),
    fun i => hr (e i), ?_⟩
  intro i c hpos
  have b := sum_le_sum_of_subset_of_nonneg (f := fun j => x j c)
    (subset_univ (univ.map e)) (fun _ _ _ => Nat.zero_le _)
  rw [sum_map] at b
  exact b.trans (hc (e i) c hpos)

private lemma whole {m k h t : ℕ} (hm : m ≤ k*t) (hh : 3*t ≤ h+3) :
    Fits m k h := by
  apply restrict hm
  let x (i : Fin k × Fin t) (c : Fin k) := if i.1 = c then 3 else 0
  refine ⟨Fin k × Fin t, Fin k, inferInstance, inferInstance, by simp, by simp,
    x, fun i => by simp [x], ?_⟩
  intro i c hp
  have b : ∑ j, x j c = 3*t := by
    simp [Fintype.sum_prod_type_right, x, sum_const, nsmul_eq_mul, Nat.mul_comm]
  rw [b]
  unfold x at hp ⊢
  split at hp <;> rename_i he <;> simp [he] <;> omega

private lemma ordinary {m k h t : ℕ} (hh : h+2 ≤ 3*t) (a : Fits m k h) : m ≤ k*t := by
  obtain ⟨R,C,ir,ic,rfl,rfl,x,hr,hc⟩ := a
  have b (c : C) : ∑ i, x i c ≤ 3*t := by
    by_contra! hn
    have hx (i : R) : x i c ≤ 3 :=
      (single_le_sum (f := x i) (fun _ _ => Nat.zero_le _) (mem_univ c)).trans (hr i).le
    have e : (∑ i, x i c) = 3 * ∑ i, x i c / 2 := by
      rw [mul_sum]
      apply sum_congr rfl
      intro i _
      have := hc i c
      have := hx i
      omega
    have p : ∃ i, 0 < x i c := by
      by_contra! g
      have z : ∑ i, x i c = 0 := sum_eq_zero fun i _ => Nat.eq_zero_of_le_zero (g i)
      omega
    obtain ⟨i,hi⟩ := p
    have := hc i c hi
    have := hx i
    omega
  have z := sum_le_sum (s := univ) fun c _ => b c
  rw [sum_comm] at z
  simp only [hr, sum_const, card_univ, nsmul_eq_mul, Nat.cast_id] at z
  rw [mul_comm 3 t, ← mul_assoc] at z
  omega

private lemma extra {m k t : ℕ} (ht : 1 ≤ t) :
    Fits m k (3*t-1) ↔ m ≤ k*t + k*t / (3*t+2) := by
  constructor
  · intro a
    have z := capacity_bound ht a
    by_cases hm : m ≤ k*t
    · exact hm.trans (Nat.le_add_right _ _)
    obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le (show k*t ≤ m by omega)
    rw [hd, mul_add] at z
    rw [hd, Nat.add_le_add_iff_left, Nat.le_div_iff_mul_le (by omega)]
    ring_nf at z ⊢
    omega
  · intro a
    by_cases hm : m ≤ k*t
    · exact whole hm (by omega)
    obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le (show k*t ≤ m by omega)
    have le : d*(3*t+2) ≤ k*t := (Nat.le_div_iff_mul_le (by omega)).mp (by omega)
    have le' : 3*d*t + 2*d ≤ k*t := by
      rw [show 3*d*t+2*d = d*(3*t+2) by ring]
      exact le
    have hdk : 3*d ≤ k := Nat.le_of_mul_le_mul_right (by omega) ht
    obtain ⟨b,hb⟩ := Nat.exists_eq_add_of_le hdk
    rw [hb, add_mul] at le'
    obtain ⟨l,hl⟩ := Nat.exists_eq_add_of_le (show 2*d ≤ b*t by omega)
    rw [hd, hb]
    exact construct t d b l ht hl.symm

/-- Exact maximum number of three-player parts with k actions and defect at most h. -/
def capacity (k h : ℕ) : ℕ :=
  let t := h / 3 + 1
  k*t + if h % 3 = 2 then k*t / (3*t+2) else 0

/-- Exact all-rebel threshold for arbitrary numbers of size-three parts and actions.
For m ≥ 2 this is equivalent to u_k ≥ 3(m-1)-2h. -/
theorem size_three_threshold (m k h : ℕ) : Fits m k h ↔ m ≤ capacity k h := by
  unfold capacity
  dsimp only
  split
  · have e := extra (m := m) (k := k) (t := h/3+1) (by omega)
    rw [show 3*(h/3+1)-1 = h by omega] at e
    exact e
  · rw [add_zero]
    exact ⟨ordinary (by omega), fun a => whole a (by omega)⟩

#print axioms capacity_bound
#print axioms size_three_threshold
end D30X7
