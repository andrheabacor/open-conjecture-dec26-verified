import Mathlib.Order.Bounds.Basic
import Mathlib.Algebra.Ring.Parity
import Mathlib.Data.Int.Interval
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.IntervalCases

/-!
# Shifted Schur equations with one common addend

Source of the setting: Bakshi, Chandran, Nanoti, arXiv:2612.38934v1, Theorem 1.3, system `S₂`
(eq. (1.3)): two equations `x₁ + z + c = x₀`, `y₁ + z + k = y₀` with `-1 ≤ c ≤ k`; the two-colour
Rado number is `4k+5` when `c ≡ k (mod 2)` and infinite otherwise.
That case is Conjecture 4.2 of Vestal and Glackin (Congressus Numerantium 236, 2025).
The statements below are our extensions (more than two equations, and shifts below `-1`).
They are not questions posed in arXiv:2612.38934. Vestal and Glackin name smaller shifts as a
direction for future work, without stating a conjecture.

* `isRado_of_subset`: any set of shifts in `[-k-2, k]` of the parity of `k`, containing `k`,
  still has Rado number `4k+5`, with a single `z` for all of them (`forces_fullRange`).
* `isRado_iff`: the lower end `-k-2` is exactly right.
* `isRado_pair`: the exact value for two equations for every integer `c ≤ k`, `k ≥ -1`.
* `not_forces_of_parity`: two shifts of opposite parity make the number infinite.
-/

namespace PmA1

/-- `NoPair χ b d M`: no two points of `[0, M]` at distance `d` both have colour `b`. -/
def NoPair (χ : ℤ → Bool) (b : Bool) (d M : ℤ) : Prop :=
  ∀ x, 0 ≤ x → x + d ≤ M → χ x = b → χ (x + d) = b → False

/-- `Shift χ s d M`: on `[0, M]`, moving by `d` changes the colour exactly when `s` is true. -/
def Shift (χ : ℤ → Bool) (s : Bool) (d M : ℤ) : Prop :=
  ∀ x, 0 ≤ x → x + d ≤ M → χ (x + d) = xor (χ x) s

theorem NoPair.step {χ : ℤ → Bool} {b : Bool} {d M : ℤ} (h : NoPair χ b d M) {x y : ℤ}
    (hy : y = x + d) (h0 : 0 ≤ x) (h1 : y ≤ M) (hx : χ x = b) : χ y = !b := by
  subst hy
  have := h x h0 h1 hx
  revert this
  cases χ (x + d) <;> cases b <;> simp

theorem NoPair.back {χ : ℤ → Bool} {b : Bool} {d M : ℤ} (h : NoPair χ b d M) {x y : ℤ}
    (hy : y = x + d) (h0 : 0 ≤ x) (h1 : y ≤ M) (hx : χ y = b) : χ x = !b := by
  subst hy
  have := fun t => h x h0 h1 t hx
  revert this
  cases χ x <;> cases b <;> simp

theorem flip {χ : ℤ → Bool} {b : Bool} {d e M : ℤ} (hd : NoPair χ b d M)
    (he : NoPair χ (!b) e M) (d0 : 0 < d) (e0 : 0 < e) (h : d + 2 * e ≤ M + 1) :
    Shift χ true d M := by
  intro x h0 h1
  by_cases hx : χ x = b
  · rw [hd.step rfl h0 h1 hx, hx]; simp
  · have hx' : χ x = !b := by revert hx; cases χ x <;> cases b <;> simp
    rw [hx']
    by_cases hr : x + e + d ≤ M
    · have a1 : χ (x + e) = b := by simpa using he.step rfl h0 (by omega) hx'
      have a2 : χ (x + e + d) = !b := hd.step rfl (by omega) hr a1
      have a3 := he.back (x := x + d) (y := x + e + d) (by omega) (by omega) hr a2
      simpa using a3
    · have a1 : χ (x - e) = b := by
        simpa using he.back (x := x - e) (y := x) (by omega) (by omega) (by omega) hx'
      have a2 : χ (x - e + d) = !b := hd.step rfl (by omega) (by omega) a1
      have a3 := he.step (x := x - e + d) (y := x + d) (by omega) (by omega) h1 a2
      simpa using a3

/-- Euclid's algorithm on two shifts whose (sign, parity) vectors are independent over `F₂`. -/
theorem euclid (χ : ℤ → Bool) : ∀ (f : ℕ) (a b M : ℤ) (s t : Bool), a + b ≤ f → 0 < a → 0 < b →
    a + b ≤ M + 1 → Shift χ s a M → Shift χ t b M →
    ¬((s = true ∧ b % 2 = 1) ↔ (t = true ∧ a % 2 = 1)) → False := by
  intro f
  induction f with
  | zero => intros; omega
  | succ f ih =>
    intro a b M s t hf ha hb hM hs ht h1
    push_cast at hf
    rcases lt_trichotomy a b with hab | hab | hab
    · refine ih a (b - a) (M - a) s (xor t s) (by omega) ha (by omega) (by omega)
        (fun x x0 x1 => hs x x0 (by omega)) ?_ ?_
      · intro x x0 x1
        have e1 := ht x x0 (by omega)
        have e2 := hs (x + (b - a)) (by omega) (by omega)
        rw [show x + (b - a) + a = x + b by omega, e1] at e2
        revert e2
        cases χ x <;> cases χ (x + (b - a)) <;> cases s <;> cases t <;> simp
      · revert h1; cases s <;> cases t <;> simp <;> omega
    · subst hab
      have e1 := hs 0 le_rfl (by omega)
      have e2 := ht 0 le_rfl (by omega)
      rw [e1] at e2
      have : s = t := by revert e2; cases χ 0 <;> cases s <;> cases t <;> simp
      subst this
      exact h1 Iff.rfl
    · refine ih (a - b) b (M - b) (xor s t) t (by omega) (by omega) hb (by omega)
        ?_ (fun x x0 x1 => ht x x0 (by omega)) ?_
      · intro x x0 x1
        have e1 := hs x x0 (by omega)
        have e2 := ht (x + (a - b)) (by omega) (by omega)
        rw [show x + (a - b) + b = x + a by omega, e1] at e2
        revert e2
        cases χ x <;> cases χ (x + (a - b)) <;> cases s <;> cases t <;> simp
      · revert h1; cases s <;> cases t <;> simp <;> omega

/-- Two colour-reversing shifts of opposite parity cannot coexist on a long enough interval. -/
theorem no_two_flips {χ : ℤ → Bool} {a b M : ℤ} (ha : 0 < a) (hb : 0 < b) (hM : a + b ≤ M + 1)
    (hs : Shift χ true a M) (ht : Shift χ true b M) (hp : (a - b) % 2 = 1) : False :=
  euclid χ (a + b).toNat a b M true true (by omega) ha hb hM hs ht (by simp; omega)

/-- The point `p` works: its colour class has pairs at all distances `p-n, p-n+2, ..., p+n`. -/
def Works (χ : ℤ → Bool) (n p : ℤ) : Prop :=
  ∀ d, p - n ≤ d → d ≤ p + n → (p + n - d) % 2 = 0 →
    ∃ x, 0 ≤ x ∧ x ≤ 4 * n ∧ 0 ≤ x + d ∧ x + d ≤ 4 * n ∧ χ x = χ p ∧ χ (x + d) = χ p

theorem fails {χ : ℤ → Bool} {n p : ℤ} (hp : 0 ≤ p) (hp' : p ≤ 4 * n) (h : ¬ Works χ n p) :
    ∃ d, 0 < d ∧ d ≤ p + n ∧ (p + n - d) % 2 = 0 ∧ NoPair χ (χ p) d (4 * n) := by
  unfold Works at h
  push Not at h
  obtain ⟨d, h1, h2, h3, h4⟩ := h
  rcases lt_trichotomy d 0 with hd | hd | hd
  · refine ⟨-d, by omega, by omega, by omega, ?_⟩
    intro x x0 x1 e1 e2
    exact h4 (x + -d) (by omega) x1 (by omega) (by omega) e2 (by simpa using e1)
  · subst hd
    exact absurd (by simp) (h4 p hp hp' (by omega) (by omega) rfl)
  · refine ⟨d, hd, h2, h3, ?_⟩
    intro x x0 x1 e1 e2
    exact h4 x x0 (by omega) (by omega) x1 e1 e2

/-- **Main lemma** in normalised coordinates (`p = z - 1`, `n = k + 1`). -/
theorem exists_works (χ : ℤ → Bool) (n : ℤ) (hn : 0 ≤ n) :
    ∃ p, 0 ≤ p ∧ p ≤ 4 * n ∧ Works χ n p := by
  by_contra hcon
  have hf : ∀ p, 0 ≤ p → p ≤ 4 * n → ∃ d, 0 < d ∧ d ≤ p + n ∧ (p + n - d) % 2 = 0 ∧
      NoPair χ (χ p) d (4 * n) := fun p h0 h1 => fails h0 h1 fun hw => hcon ⟨p, h0, h1, hw⟩
  obtain ⟨d, d0, d1, d2, hd⟩ := hf 0 le_rfl (by omega)
  have hex : ∃ m : ℕ, χ m = !χ 0 := ⟨d.toNat, by
    rw [Int.toNat_of_nonneg d0.le]
    exact hd.step (x := 0) (by omega) le_rfl (by omega) rfl⟩
  classical
  let m := Nat.find hex
  have hm : χ m = !χ 0 := Nat.find_spec hex
  have hlt : ∀ q : ℤ, 0 ≤ q → q < m → χ q = χ 0 := by
    intro q q0 q1
    have := Nat.find_min hex (m := q.toNat) (by change _ < m; omega)
    rw [Int.toNat_of_nonneg q0] at this
    revert this
    cases χ q <;> cases χ 0 <;> simp
  have hmd : (m : ℤ) ≤ d := by
    by_contra h
    have h1 := hlt d d0.le (by omega)
    exact hd 0 le_rfl (by omega) rfl (by simpa using h1)
  have hm0 : 0 < m := by
    by_contra h
    have : m = 0 := by omega
    rw [this] at hm
    revert hm
    cases χ 0 <;> simp
  obtain ⟨e, e0, e1, e2, he⟩ := hf m (by omega) (by omega)
  rw [hm] at he
  by_cases hm1 : m = 1
  · rw [hm1] at e1 e2
    push_cast at e1 e2
    have f1 := flip hd he d0 e0 (by omega)
    have f2 := flip he (by simpa using hd) e0 d0 (by omega)
    exact no_two_flips d0 e0 (by omega) f1 f2 (by omega)
  obtain ⟨d', d0', d1', d2', hd'⟩ := hf 1 (by omega) (by omega)
  rw [hlt 1 (by omega) (by omega)] at hd'
  by_cases hs : 2 * (m : ℤ) ≤ n
  · have f1 := flip hd he d0 e0 (by omega)
    have f2 := flip hd' he d0' e0 (by omega)
    exact no_two_flips d0 d0' (by omega) f1 f2 (by omega)
  have hmd' : (m : ℤ) ≤ d' := by
    by_contra h
    have h1 := hlt d' d0'.le (by omega)
    exact hd' 0 le_rfl (by omega) rfl (by simpa using h1)
  -- the short chain: `q` red, `q + a` blue, `q + a + e` red, `m + e` blue, but `m` is blue
  have chain : ∀ a b : ℤ, 0 < a → 0 < b → NoPair χ (χ 0) a (4 * n) → NoPair χ (χ 0) b (4 * n) →
      b < a → a ≤ b + m → a ≤ n + 1 → False := by
    intro a b a0 b0 ha hb h1 h2 h3
    have c1 := hlt (m - (a - b)) (by omega) (by omega)
    have c2 := ha.step (y := m + b) (by omega) (by omega) (by omega) c1
    have c3 := he.step (y := m + b + e) rfl (by omega) (by omega) c2
    rw [Bool.not_not] at c3
    have c4 := hb.back (x := m + e) (by omega) (by omega) (by omega) c3
    exact he m (by omega) (by omega) hm c4
  rcases lt_trichotomy d d' with h | h | h
  · exact chain d' d d0' d0 hd' hd h (by omega) (by omega)
  · omega
  · exact chain d d' d0 d0' hd hd' h (by omega) (by omega)

/-! ### The two-equation system, all negative shifts

In normalised coordinates `n = k + 1` and `r = -1 - c`; the point `p` needs a pair of its own
colour at distance `p + n` and one at distance `|p - r|`. -/

/-- `Miss χ n r L p`: the colour class of `p` has no pair at distance `p + n`, or none at `|p - r|`. -/
def Miss (χ : ℤ → Bool) (n r L p : ℤ) : Prop :=
  NoPair χ (χ p) (p + n) L ∨ NoPair χ (χ p) (p - r) L ∧ r ≤ p ∨ NoPair χ (χ p) (r - p) L ∧ p ≤ r

/-- First steps common to the middle and the large range (`r = n + 2 j`). -/
theorem start {χ : ℤ → Bool} {n j L : ℤ} (hn : 0 ≤ n) (hj : 0 ≤ j) (hL : 3 * n + 2 * j ≤ L)
    (H : ∀ p, 0 ≤ p → p ≤ L → Miss χ n (n + 2 * j) L p) :
    χ j = χ 0 ∧ NoPair χ (χ 0) (n + j) L ∧ χ (n + j) = !χ 0 ∧ χ (n + 2 * j) = !χ 0 ∧
      NoPair χ (!χ 0) (2 * n + j) L ∧ NoPair χ (!χ 0) (2 * n + 2 * j) L := by
  have hjj : NoPair χ (χ j) (n + j) L := by
    rcases H j hj (by omega) with h | ⟨h, h'⟩ | ⟨h, -⟩
    · rwa [add_comm] at h
    · have h0 : n + j = 0 := by omega
      exact absurd rfl fun _ : (0 : ℤ) = 0 => h j hj (by omega) rfl (by congr 1; omega)
    · rwa [show n + 2 * j - j = n + j by omega] at h
  have hr : χ (n + 2 * j) = !χ j := hjj.step (by omega) hj (by omega) rfl
  have hrr : NoPair χ (!χ j) (2 * n + 2 * j) L := by
    rw [← hr]
    rcases H (n + 2 * j) (by omega) (by omega) with h | ⟨h, -⟩ | ⟨h, -⟩
    · rwa [show n + 2 * j + n = 2 * n + 2 * j by omega] at h
    · exact (h (n + 2 * j) (by omega) (by omega) rfl (by congr 1; omega)).elim
    · exact (h (n + 2 * j) (by omega) (by omega) rfl (by congr 1; omega)).elim
  have h0j : χ j = χ 0 := by
    by_contra hne
    have h0 : χ 0 = !χ j := by revert hne; cases χ j <;> cases χ 0 <;> simp
    have hN : NoPair χ (!χ j) n L := by
      rw [← h0]
      rcases H 0 le_rfl (by omega) with h | ⟨h, h'⟩ | ⟨h, -⟩
      · rwa [zero_add] at h
      · exact (h 0 le_rfl (by omega) rfl (by congr 1; omega)).elim
      · exact (h 0 le_rfl (by omega) rfl (by rw [h0, ← hr]; congr 1; omega)).elim
    have a1 := hN.step (y := n) (by omega) le_rfl (by omega) h0
    rw [Bool.not_not] at a1
    have a2 := hjj.step (y := 2 * n + j) (by omega) hn (by omega) a1
    have a3 := hN.back (x := n + j) (by omega) (by omega) (by omega) a2
    rw [Bool.not_not] at a3
    have a4 := hjj.step (y := 2 * n + 2 * j) (by omega) (by omega) (by omega) a3
    exact hN (n + 2 * j) (by omega) (by omega) hr (by rw [← a4]; congr 1; omega)
  rw [h0j] at hjj hr hrr
  have b1 := hjj.step (y := n + j) (by omega) le_rfl (by omega) rfl
  refine ⟨h0j, hjj, b1, hr, ?_, hrr⟩
  rw [← b1]
  rcases H (n + j) (by omega) (by omega) with h | ⟨h, h'⟩ | ⟨h, -⟩
  · rwa [show n + j + n = 2 * n + j by omega] at h
  · exact (h (n + j) (by omega) (by omega) rfl (by congr 1; omega)).elim
  · exact (h (n + j) (by omega) (by omega) rfl (by rw [b1, ← hr]; congr 1; omega)).elim

/-- Middle range, upper bound: `0 ≤ j ≤ n`, interval `[0, 4 n + 3 j]`
(in fact `j ≤ n` is not needed). -/
theorem middle (χ : ℤ → Bool) {n j : ℤ} (hn : 0 ≤ n) (hj : 0 ≤ j)
    (H : ∀ p, 0 ≤ p → p ≤ 4 * n + 3 * j → Miss χ n (n + 2 * j) (4 * n + 3 * j) p) : False := by
  obtain ⟨-, r1, b1, b2, B1, B2⟩ := start hn hj (by omega) H
  have a1 := B1.step (y := 3 * n + 2 * j) (by omega) (by omega) (by omega) b1
  rw [Bool.not_not] at a1
  have a2 := r1.back (x := 2 * n + j) (by omega) (by omega) (by omega) a1
  have a3 := r1.step (y := 4 * n + 3 * j) (by omega) (by omega) (by omega) a1
  exact B2 (2 * n + j) (by omega) (by omega) a2 (by rw [← a3]; congr 1; omega)

/-- Large range, upper bound: `n < j`, interval `[0, 3 n + 2 j]`. -/
theorem large (χ : ℤ → Bool) {n j : ℤ} (hn : 0 ≤ n) (hj : n < j)
    (H : ∀ p, 0 ≤ p → p ≤ 3 * n + 2 * j → Miss χ n (n + 2 * j) (3 * n + 2 * j) p) : False := by
  obtain ⟨h0j, r1, b1, b2, B1, B2⟩ := start hn (by omega) le_rfl H
  have hn0 : 0 < n := by
    by_contra h
    obtain rfl : n = 0 := by omega
    rw [zero_add, h0j] at b1
    revert b1
    cases χ 0 <;> simp
  have a1 := B1.back (x := j - n) (by omega) (by omega) (by omega) b2
  rw [Bool.not_not] at a1
  have r2 : NoPair χ (χ 0) (n + 2 * j) (3 * n + 2 * j) := by
    rcases H 0 le_rfl (by omega) with h | ⟨h, h'⟩ | ⟨h, -⟩
    · exact (h (j - n) (by omega) (by omega) a1 (by rw [← h0j]; congr 1; omega)).elim
    · omega
    · rwa [sub_zero] at h
  have hex : ∃ u : ℕ, χ u = !χ 0 := ⟨(n + j).toNat, by
    rw [Int.toNat_of_nonneg (by omega)]; exact b1⟩
  classical
  let u := Nat.find hex
  have hu : χ u = !χ 0 := Nat.find_spec hex
  have hlt : ∀ q : ℤ, 0 ≤ q → q < u → χ q = χ 0 := by
    intro q q0 q1
    have := Nat.find_min hex (m := q.toNat) (by change _ < u; omega)
    rw [Int.toNat_of_nonneg q0] at this
    revert this
    cases χ q <;> cases χ 0 <;> simp
  have huj : (u : ℤ) ≤ n + j := by
    by_contra h
    have h1 := hlt (n + j) (by omega) (by omega)
    rw [b1] at h1
    revert h1
    cases χ 0 <;> simp
  have B3 : NoPair χ (!χ 0) (u + n) (3 * n + 2 * j) := by
    rw [← hu]
    rcases H u (by omega) (by omega) with h | ⟨h, h'⟩ | ⟨h, -⟩
    · exact h
    · omega
    · exact (h u (by omega) (by omega) rfl (by rw [hu, ← b2]; congr 1; omega)).elim
  -- nothing below `u` has the colour of `u`
  have low : ∀ q : ℤ, 0 ≤ q → q < u → χ q = !χ 0 → False := by
    intro q q0 q1 h
    rw [hlt q q0 q1] at h
    revert h
    cases χ 0 <;> simp
  have c1 := B1.step (y := u + 2 * n + j) (by omega) (by omega) (by omega) hu
  rw [Bool.not_not] at c1
  have hu1 : (u : ℤ) < j - n := by
    by_contra h
    exact low (u + n - j) (by omega) (by omega)
      (r2.back (y := u + 2 * n + j) (by omega) (by omega) (by omega) c1)
  have c2 := r1.back (x := u + n) (by omega) (by omega) (by omega) c1
  have hu2 : 2 * (u : ℤ) < j - n := by
    by_contra h
    have c3 := B3.step (y := 2 * u + 2 * n) (by omega) (by omega) (by omega) c2
    rw [Bool.not_not] at c3
    exact low (2 * u + n - j) (by omega) (by omega)
      (r1.back (y := 2 * u + 2 * n) (by omega) (by omega) (by omega) c3)
  have c4 := B3.step (y := 2 * u + n) (by omega) (by omega) (by omega) hu
  rw [Bool.not_not] at c4
  have c5 := r1.step (y := 2 * u + 2 * n + j) (by omega) (by omega) (by omega) c4
  by_cases hun : (u : ℤ) ≤ n
  · have c6 := B2.step (y := u + 2 * n + 2 * j) (by omega) (by omega) (by omega) hu
    rw [Bool.not_not] at c6
    have c7 := r1.back (x := u + n + j) (by omega) (by omega) (by omega) c6
    exact B3 (u + n + j) (by omega) (by omega) c7 (by rw [← c5]; congr 1; omega)
  · have c6 := r1.step (y := u + j) (x := u - n) (by omega) (by omega) (by omega)
      (hlt _ (by omega) (by omega))
    have c7 := B1.back (x := 2 * u) (by omega) (by omega) (by omega) c5
    rw [Bool.not_not] at c7
    have c8 := r1.step (y := 2 * u + n + j) (by omega) (by omega) (by omega) c7
    exact B3 (u + j) (by omega) (by omega) c6 (by rw [← c8]; congr 1; omega)

/-! ### Definitions and headline theorems -/

/-- `Forces C N`: for every two-colouring of `1, ..., N` there is **one** `z` in `[1, N]` such that
for every shift `c` in `C` the equation `x + z + c = x₀` has a solution with `x, x₀` in `[1, N]`
and `x, z, x₀` all of the same colour. (Colours outside `[1, N]` are never looked at.)
So this is monochromatic solvability of the system `xᵢ + z + cᵢ = yᵢ` with a common addend `z`. -/
def Forces (C : Set ℤ) (N : ℕ) : Prop :=
  ∀ χ : ℤ → Bool, ∃ z : ℤ, 1 ≤ z ∧ z ≤ N ∧ ∀ c ∈ C, ∃ x x₀ : ℤ,
    1 ≤ x ∧ x ≤ N ∧ 1 ≤ x₀ ∧ x₀ ≤ N ∧ x + z + c = x₀ ∧ χ x = χ z ∧ χ x₀ = χ z

/-- `N` is the two-colour Rado number of the system with common addend and shift set `C`. -/
def IsRado (C : Set ℤ) (N : ℕ) : Prop := IsLeast {M | Forces C M} N

theorem Forces.mono {C : Set ℤ} {N M : ℕ} (h : Forces C N) (hNM : N ≤ M) : Forces C M := by
  intro χ
  obtain ⟨z, h1, h2, h3⟩ := h χ
  refine ⟨z, h1, by omega, fun c hc => ?_⟩
  obtain ⟨x, y, a1, a2, a3, a4, a5⟩ := h3 c hc
  exact ⟨x, y, a1, by omega, a3, by omega, a5⟩

theorem Forces.subset {C D : Set ℤ} {N : ℕ} (h : Forces C N) (hD : D ⊆ C) : Forces D N :=
  fun χ => let ⟨z, h1, h2, h3⟩ := h χ; ⟨z, h1, h2, fun c hc => h3 c (hD hc)⟩

theorem isRado_of {C : Set ℤ} {N : ℕ} (h : Forces C N) (h' : ∀ M : ℕ, M + 1 = N → ¬ Forces C M) :
    IsRado C N :=
  ⟨h, fun M hM => by
    by_contra hlt
    exact h' (N - 1) (by omega) (Forces.mono hM (by omega))⟩

/-- All shifts of the parity of `k` from `-k-2` to `k`. -/
def fullRange (k : ℤ) : Set ℤ := {c | -k - 2 ≤ c ∧ c ≤ k ∧ (k - c) % 2 = 0}

/-- **Upper bound, every `k ≥ -1`.** One `z` serves all shifts `-k-2, -k, ..., k` at once. -/
theorem forces_fullRange (k : ℤ) (hk : -1 ≤ k) (N : ℕ) (hN : (N : ℤ) = 4 * k + 5) :
    Forces (fullRange k) N := by
  intro χ
  obtain ⟨p, p0, p1, hp⟩ := exists_works (fun t => χ (t + 1)) (k + 1) (by omega)
  refine ⟨p + 1, by omega, by omega, ?_⟩
  rintro c ⟨h1, h2, h3⟩
  obtain ⟨x, a1, a2, a3, a4, a5, a6⟩ := hp (p + 1 + c) (by omega) (by omega) (by omega)
  exact ⟨x + 1, x + (p + 1 + c) + 1, by omega, by omega, by omega, by omega, by omega, a5, a6⟩

/-- The colouring behind every lower bound: `true` exactly on `[a, b]`. -/
def block (a b : ℤ) (x : ℤ) : Bool := decide (a ≤ x ∧ x ≤ b)

theorem block_eq (a b x y : ℤ) :
    block a b x = block a b y ↔ ((a ≤ x ∧ x ≤ b) ↔ (a ≤ y ∧ y ≤ b)) := by
  unfold block
  rw [Bool.eq_iff_iff, decide_eq_true_iff, decide_eq_true_iff]

/-- Burr-Loo colouring: `[1, 4k+4]` can avoid already the single shift `k`. -/
theorem not_forces_single (k : ℤ) (M : ℕ) (hM : (M : ℤ) = 4 * k + 4) :
    ¬ Forces {k} M := by
  intro h
  obtain ⟨z, h1, h2, h3⟩ := h (block (k + 2) (3 * k + 3))
  obtain ⟨x, y, a1, a2, a3, a4, a5, a6, a7⟩ := h3 k rfl
  rw [block_eq] at a6 a7
  omega

/-- **Theorem A.** Let `k ≥ -1` and let `C` be any set of shifts containing `k`, all of the
parity of `k` and all in `[-k-2, k]`. The system `x_c + z + c = y_c` (`c ∈ C`), with one common
addend `z`, has two-colour Rado number exactly `4k + 5`. -/
theorem isRado_of_subset (k : ℤ) (hk : -1 ≤ k) (C : Set ℤ) (hkC : k ∈ C) (hC : C ⊆ fullRange k)
    (N : ℕ) (hN : (N : ℤ) = 4 * k + 5) : IsRado C N :=
  isRado_of ((forces_fullRange k hk N hN).subset hC) fun M hM h =>
    not_forces_single k M (by omega) (h.subset (by simpa using hkC))

/-- Upper bounds for the pair `{c, k}` with `c < -k-2`, from the normalised statements. -/
theorem forces_pair_aux (k c : ℤ) (N : ℕ) (hk : -1 ≤ k)
    (h : ∀ χ : ℤ → Bool, (∀ p : ℤ, 0 ≤ p → p ≤ N - 1 → Miss χ (k + 1) (-1 - c) (N - 1) p) → False) :
    Forces {c, k} N := by
  intro χ
  by_contra hcon
  refine h (fun t => χ (t + 1)) fun p p0 p1 => ?_
  by_contra hM
  unfold Miss at hM
  push Not at hM
  obtain ⟨m1, m2, m3⟩ := hM
  refine hcon ⟨p + 1, by omega, by omega, ?_⟩
  have key : ∀ d, 0 ≤ d → ¬ NoPair (fun t => χ (t + 1)) (χ (p + 1)) d (N - 1) →
      ∃ x, 0 ≤ x ∧ x + d ≤ N - 1 ∧ χ (x + 1) = χ (p + 1) ∧ χ (x + d + 1) = χ (p + 1) := by
    intro d _ hd
    unfold NoPair at hd
    push Not at hd
    obtain ⟨x, x0, x1, x2, x3, -⟩ := hd
    exact ⟨x, x0, x1, x2, x3⟩
  rintro d (rfl | rfl)
  · rcases le_total (-1 - d) p with hp | hp
    · obtain ⟨x, x0, x1, x2, x3⟩ := key (p - (-1 - d)) (by omega) fun hh => by
        have := m2 hh; omega
      exact ⟨x + 1, x + (p - (-1 - d)) + 1, by omega, by omega, by omega, by omega, by omega, x2, x3⟩
    · obtain ⟨x, x0, x1, x2, x3⟩ := key (-1 - d - p) (by omega) fun hh => by
        have := m3 hh; omega
      exact ⟨x + (-1 - d - p) + 1, x + 1, by omega, by omega, by omega, by omega, by omega, x3, x2⟩
  · obtain ⟨x, x0, x1, x2, x3⟩ := key (p + (d + 1)) (by omega) m1
    exact ⟨x + 1, x + (p + (d + 1)) + 1, by omega, by omega, by omega, by omega, by omega, x2, x3⟩

/-- Lower bound for the pair `{-k-2-2j, k}`: the colouring that is `true` exactly on
`[k+2+j, 3k+3+2j]` avoids the pair on `[1, 4k+4+3j]` if `j ≤ k+1`, and on `[1, 3k+3+2j]` always. -/
theorem not_forces_pair (k j : ℤ) (hk : -1 ≤ k) (hj : 0 ≤ j) (M : ℕ)
    (hM : (M : ℤ) = 4 * k + 4 + 3 * j ∧ j ≤ k + 1 ∨ (M : ℤ) = 3 * k + 3 + 2 * j ∧ k + 1 < j) :
    ¬ Forces {-k - 2 - 2 * j, k} M := by
  intro h
  obtain ⟨z, h1, h2, h3⟩ := h (block (k + 2 + j) (3 * k + 3 + 2 * j))
  obtain ⟨x, y, a1, a2, a3, a4, a5, a6, a7⟩ := h3 k (by simp)
  obtain ⟨u, v, b1, b2, b3, b4, b5, b6, b7⟩ := h3 (-k - 2 - 2 * j) (by simp)
  rw [block_eq] at a6 a7 b6 b7
  omega

/-- The value of the two-colour Rado number of the pair `{c, k}` for `c ≤ k`, `k ≥ -1` and
`c ≡ k (mod 2)`. -/
def pairValue (c k : ℤ) : ℤ :=
  if -k - 2 ≤ c then 4 * k + 5
  else if -3 * k - 4 ≤ c then 4 * k + 5 + 3 * ((-k - 2 - c) / 2)
  else 2 * k + 2 - c

/-- **Theorem B.** For all integers `k ≥ -1` and `c ≤ k` with `c ≡ k (mod 2)`, the two equations
`x₁ + z + c = x₀`, `y₁ + z + k = y₀` with common addend `z` have two-colour Rado number
`pairValue c k`: it is `4k+5` for `-k-2 ≤ c`, then `4k+5+3(-k-2-c)/2` down to `c = -3k-4`,
and `2k+2-c` below that. -/
theorem isRado_pair (k c : ℤ) (hk : -1 ≤ k) (hck : c ≤ k) (hpar : (k - c) % 2 = 0)
    (N : ℕ) (hN : (N : ℤ) = pairValue c k) : IsRado {c, k} N := by
  unfold pairValue at hN
  by_cases h1 : -k - 2 ≤ c
  · rw [ite_eq_left h1] at hN
    refine isRado_of_subset k hk _ (by simp) ?_ N hN
    rintro d (rfl | rfl)
    · exact ⟨h1, hck, hpar⟩
    · exact ⟨by omega, le_rfl, by omega⟩
  rw [ite_eq_right h1] at hN
  obtain ⟨j, rfl⟩ : ∃ j, c = -k - 2 - 2 * j := ⟨(-k - 2 - c) / 2, by omega⟩
  have e1 : (-k - 2 - (-k - 2 - 2 * j)) / 2 = j := by omega
  have e2 : -1 - (-k - 2 - 2 * j) = k + 1 + 2 * j := by omega
  rw [e1] at hN
  by_cases h2 : -3 * k - 4 ≤ -k - 2 - 2 * j
  · rw [ite_eq_left h2] at hN
    refine isRado_of (forces_pair_aux k _ N hk fun χ H => ?_) fun M hM =>
      not_forces_pair k j hk (by omega) M (by omega)
    rw [e2, show (N : ℤ) - 1 = 4 * (k + 1) + 3 * j by omega] at H
    exact middle χ (by omega) (by omega) H
  · rw [ite_eq_right h2] at hN
    refine isRado_of (forces_pair_aux k _ N hk fun χ H => ?_) fun M hM =>
      not_forces_pair k j hk (by omega) M (by omega)
    rw [e2, show (N : ℤ) - 1 = 3 * (k + 1) + 2 * j by omega] at H
    exact large χ (by omega) (by omega) H

/-- **Theorem C (the range is exactly right).** Let `C` be any set of shifts with largest element
`k ≥ -1`, all of the parity of `k`. Its common-addend system has two-colour Rado number `4k + 5`
if and only if no shift is below `-k-2`. -/
theorem isRado_iff (k : ℤ) (hk : -1 ≤ k) (C : Set ℤ) (hkC : k ∈ C)
    (hC : ∀ c ∈ C, c ≤ k ∧ (k - c) % 2 = 0) (N : ℕ) (hN : (N : ℤ) = 4 * k + 5) :
    IsRado C N ↔ ∀ c ∈ C, -k - 2 ≤ c := by
  refine ⟨fun h c hc => ?_, fun h =>
    isRado_of_subset k hk C hkC (fun c hc => ⟨h c hc, hC c hc⟩) N hN⟩
  by_contra hlt
  obtain ⟨h1, h2⟩ := hC c hc
  have hpos : (N : ℤ) < pairValue c k := by
    unfold pairValue
    rw [ite_eq_right hlt]
    split <;> omega
  have hP := isRado_pair k c hk h1 h2 (pairValue c k).toNat (by omega)
  have := hP.2 (h.1.subset (D := {c, k}) (by
    rintro d (rfl | rfl)
    · exact hc
    · exact hkC))
  omega

/-- Two shifts of opposite parity: no `N` works (colour by parity). -/
theorem not_forces_of_parity (C : Set ℤ) (c k : ℤ) (hc : c ∈ C) (hk : k ∈ C)
    (hpar : (k - c) % 2 = 1) (N : ℕ) : ¬ Forces C N := by
  intro h
  obtain ⟨z, h1, h2, h3⟩ := h fun x => decide (x % 2 = 0)
  obtain ⟨x, y, a1, a2, a3, a4, a5, a6, a7⟩ := h3 k hk
  obtain ⟨u, v, b1, b2, b3, b4, b5, b6, b7⟩ := h3 c hc
  simp only [decide_eq_decide] at a6 a7 b6 b7
  omega

end PmA1

#print axioms PmA1.forces_fullRange
#print axioms PmA1.isRado_of_subset
#print axioms PmA1.isRado_pair
#print axioms PmA1.isRado_iff
#print axioms PmA1.not_forces_of_parity
