import Mathlib.Order.Bounds.Basic
import Mathlib.Order.Interval.Set.Defs
import Mathlib.Data.Nat.Find
import Mathlib.Algebra.Group.Int.Even
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Two-colour Rado numbers of shifted Schur equations with a common sum

Source: Theorem 1.3 of arXiv:2612.38934 (Bakshi, Chandran, Nanoti, 23 December 2026), which settles
a conjecture of Vestal and Glackin for two shifts `-1 ≤ c ≤ k`. The results here extend it:

* `rado_common_sum`: the value `4k + 5` holds for the longer range `-k ≤ c ≤ k`;
* `rado_common_sum_endpoint`: at the next shift `c = -k - 2` the value is `4k + 6`;
* `rado_common_sum_three`: three equations with shifts `-1 ≤ c₁ ≤ c₂ ≤ k` have value `4k + 5`;
* `not_forces_of_odd`: two shifts of opposite parity are never forced.

The upper bounds are case trees found by computer. Each line `have hN` is one use of the avoidance
hypothesis. The new idea for negative `c = -m` is to use the least element of the colour class of `m`.
-/

set_option Elab.async false

namespace Dec26.PmA2

/-- `χ` has a monochromatic solution on `[1, N]` of the system `x₁ + x₂ + c = z`, `y₁ + y₂ + k = z`:
all five variables lie in `[1, N]`, all have the same colour, and values may be repeated.
Only the values of `χ` on `[1, N]` matter. -/
def HasMonoSolution (χ : ℤ → Bool) (c k : ℤ) (N : ℕ) : Prop :=
  ∃ x₁ x₂ y₁ y₂ z : ℤ,
    x₁ ∈ Set.Icc (1 : ℤ) N ∧ x₂ ∈ Set.Icc (1 : ℤ) N ∧ y₁ ∈ Set.Icc (1 : ℤ) N ∧
    y₂ ∈ Set.Icc (1 : ℤ) N ∧ z ∈ Set.Icc (1 : ℤ) N ∧
    x₁ + x₂ + c = z ∧ y₁ + y₂ + k = z ∧
    χ x₁ = χ z ∧ χ x₂ = χ z ∧ χ y₁ = χ z ∧ χ y₂ = χ z

/-- Every colouring of `[1, N]` with two colours has a monochromatic solution of the system. The
two-colour Rado number of the system is the least `N` with this property. -/
def Forces (c k : ℤ) (N : ℕ) : Prop := ∀ χ : ℤ → Bool, HasMonoSolution χ c k N

/-- Two-colour avoidance on `[1, N]`, in the form used by the certificates. -/
def Avoids (χ : ℤ → Bool) (c k N : ℤ) : Prop :=
  ∀ x₁ x₂ y₁ y₂ z : ℤ,
    ((1 ≤ x₁ ∧ x₁ ≤ N) ∧ (1 ≤ x₂ ∧ x₂ ≤ N) ∧ (1 ≤ y₁ ∧ y₁ ≤ N) ∧ (1 ≤ y₂ ∧ y₂ ≤ N) ∧
      (1 ≤ z ∧ z ≤ N) ∧ x₁ + x₂ + c = z ∧ y₁ + y₂ + k = z) →
    ∀ b : Bool, χ x₁ = b → χ x₂ = b → χ y₁ = b → χ y₂ = b → χ z = b → False

private theorem ff_of {b : Bool} (h : b = true → False) : b = false := by
  cases b with
  | false => rfl
  | true => exact (h rfl).elim

private theorem tt_of {b : Bool} (h : b = false → False) : b = true := by
  cases b with
  | true => rfl
  | false => exact (h rfl).elim

private theorem cert_P0 {χ : ℤ → Bool} (c d : ℤ) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (H : Avoids χ c (c + 2*d) (4*c + 8*d + 5))
    (i0 : χ (1) = true) : False := by
  rcases Bool.eq_false_or_eq_true (χ (c + 2*d + 2)) with h1 | h1
  · have h2 : χ (2*d + 1) = false := ff_of fun e => H (1) (2*d + 1) (1) (1) (c + 2*d + 2) (by omega) true i0 e i0 i0 h1
    have h3 : χ (d + 1) = false := ff_of fun e => H (d + 1) (d + 1) (1) (1) (c + 2*d + 2) (by omega) true e e i0 i0 h1
    have h4 : χ (c + 4*d + 2) = true := tt_of fun e => H (2*d + 1) (2*d + 1) (d + 1) (d + 1) (c + 4*d + 2) (by omega) false h2 h2 h3 h3 e
    have h5 : χ (3*c + 8*d + 4) = false := ff_of fun e => H (c + 4*d + 2) (c + 4*d + 2) (c + 2*d + 2) (c + 4*d + 2) (3*c + 8*d + 4) (by omega) true h4 h4 h1 h4 e
    have h6 : χ (2*c + 4*d + 3) = false := ff_of fun e => H (1) (c + 4*d + 2) (1) (c + 2*d + 2) (2*c + 4*d + 3) (by omega) true i0 h4 i0 h1 e
    have h7 : χ (2*c + 6*d + 3) = true := tt_of fun e => H (2*d + 1) (2*c + 6*d + 3) (2*d + 1) (2*c + 4*d + 3) (3*c + 8*d + 4) (by omega) false h2 e h2 h6 h5
    have h8 : χ (4*d + 1) = true := tt_of fun e => H (4*d + 1) (2*c + 4*d + 3) (2*d + 1) (2*c + 4*d + 3) (3*c + 8*d + 4) (by omega) false e h6 h2 h6 h5
    exact H (4*d + 1) (c + 2*d + 2) (1) (c + 4*d + 2) (2*c + 6*d + 3) (by omega) true h8 h1 i0 h4 h7
  · rcases Bool.eq_false_or_eq_true (χ (c + 4*d + 2)) with h9 | h9
    · have h10 : χ (2*d + 1) = false := ff_of fun e => H (2*d + 1) (2*d + 1) (1) (2*d + 1) (c + 4*d + 2) (by omega) true e e i0 e h9
      rcases Bool.eq_false_or_eq_true (χ (c + 6*d + 2)) with h11 | h11
      · have h12 : χ (2*c + 6*d + 3) = false := ff_of fun e => H (1) (c + 6*d + 2) (1) (c + 4*d + 2) (2*c + 6*d + 3) (by omega) true i0 h11 i0 h9 e
        have h13 : χ (4*d + 1) = true := tt_of fun e => H (4*d + 1) (c + 2*d + 2) (2*d + 1) (c + 2*d + 2) (2*c + 6*d + 3) (by omega) false e h1 h10 h1 h12
        have h14 : χ (d + 1) = false := ff_of fun e => H (1) (4*d + 1) (d + 1) (d + 1) (c + 4*d + 2) (by omega) true i0 h13 e e h9
        have h15 : χ (3*d + 1) = false := ff_of fun e => H (3*d + 1) (3*d + 1) (1) (4*d + 1) (c + 6*d + 2) (by omega) true e e i0 h13 h11
        have h16 : χ (c + 5*d + 2) = true := tt_of fun e => H (2*d + 1) (3*d + 1) (d + 1) (2*d + 1) (c + 5*d + 2) (by omega) false h10 h15 h14 h10 e
        have h17 : χ (2*c + 5*d + 3) = true := tt_of fun e => H (3*d + 1) (c + 2*d + 2) (d + 1) (c + 2*d + 2) (2*c + 5*d + 3) (by omega) false h15 h1 h14 h1 e
        have h18 : χ (c + 3*d + 2) = true := tt_of fun e => H (3*d + 1) (c + 3*d + 2) (d + 1) (c + 3*d + 2) (2*c + 6*d + 3) (by omega) false h15 e h14 e h12
        exact H (1) (c + 5*d + 2) (1) (c + 3*d + 2) (2*c + 5*d + 3) (by omega) true i0 h16 i0 h18 h17
      · have h19 : χ (4*d + 1) = true := tt_of fun e => H (2*d + 1) (4*d + 1) (2*d + 1) (2*d + 1) (c + 6*d + 2) (by omega) false h10 e h10 h10 h11
        have h20 : χ (3*d + 1) = true := tt_of fun e => H (3*d + 1) (3*d + 1) (2*d + 1) (2*d + 1) (c + 6*d + 2) (by omega) false e e h10 h10 h11
        have h21 : χ (d + 1) = false := ff_of fun e => H (1) (4*d + 1) (d + 1) (d + 1) (c + 4*d + 2) (by omega) true i0 h19 e e h9
        have h22 : χ (5*d + 1) = true := tt_of fun e => H (d + 1) (5*d + 1) (2*d + 1) (2*d + 1) (c + 6*d + 2) (by omega) false h21 e h10 h10 h11
        have h23 : χ (c + 5*d + 2) = false := ff_of fun e => H (1) (5*d + 1) (1) (3*d + 1) (c + 5*d + 2) (by omega) true i0 h22 i0 h20 e
        have h24 : χ (c + 7*d + 2) = false := ff_of fun e => H (3*d + 1) (4*d + 1) (1) (5*d + 1) (c + 7*d + 2) (by omega) true h20 h19 i0 h22 e
        have h25 : χ (2*c + 8*d + 3) = true := tt_of fun e => H (d + 1) (c + 7*d + 2) (d + 1) (c + 5*d + 2) (2*c + 8*d + 3) (by omega) false h21 h24 h21 h23 e
        have h26 : χ (2*c + 6*d + 3) = true := tt_of fun e => H (d + 1) (c + 5*d + 2) (2*d + 1) (c + 2*d + 2) (2*c + 6*d + 3) (by omega) false h21 h23 h10 h1 e
        have h27 : χ (c + 3*d + 2) = false := ff_of fun e => H (5*d + 1) (c + 3*d + 2) (3*d + 1) (c + 3*d + 2) (2*c + 8*d + 3) (by omega) true h22 e h20 e h25
        have h28 : χ (3*c + 8*d + 4) = false := ff_of fun e => H (1) (2*c + 8*d + 3) (1) (2*c + 6*d + 3) (3*c + 8*d + 4) (by omega) true i0 h25 i0 h26 e
        exact H (c + 3*d + 2) (c + 5*d + 2) (c + 3*d + 2) (c + 3*d + 2) (3*c + 8*d + 4) (by omega) false h27 h23 h27 h27 h28
    · have h29 : χ (3*c + 6*d + 4) = true := tt_of fun e => H (c + 2*d + 2) (c + 4*d + 2) (c + 2*d + 2) (c + 2*d + 2) (3*c + 6*d + 4) (by omega) false h1 h9 h1 h1 e
      have h30 : χ (3*c + 8*d + 4) = true := tt_of fun e => H (c + 4*d + 2) (c + 4*d + 2) (c + 2*d + 2) (c + 4*d + 2) (3*c + 8*d + 4) (by omega) false h9 h9 h1 h9 e
      have h31 : χ (4*c + 8*d + 5) = false := ff_of fun e => H (1) (3*c + 8*d + 4) (1) (3*c + 6*d + 4) (4*c + 8*d + 5) (by omega) true i0 h30 i0 h29 e
      have h32 : χ (2*c + 4*d + 3) = true := tt_of fun e => H (c + 4*d + 2) (2*c + 4*d + 3) (c + 2*d + 2) (2*c + 4*d + 3) (4*c + 8*d + 5) (by omega) false h9 e h1 e h31
      have h33 : χ (2*c + 6*d + 3) = false := ff_of fun e => H (1) (2*c + 6*d + 3) (1) (2*c + 4*d + 3) (3*c + 6*d + 4) (by omega) true i0 e i0 h32 h29
      have h34 : χ (2*d + 1) = false := ff_of fun e => H (2*d + 1) (2*c + 4*d + 3) (1) (2*c + 4*d + 3) (3*c + 6*d + 4) (by omega) true e h32 i0 h32 h29
      exact H (2*d + 1) (c + 4*d + 2) (2*d + 1) (c + 2*d + 2) (2*c + 6*d + 3) (by omega) false h34 h9 h34 h1 h33

private theorem cert_P1 {χ : ℤ → Bool} (t u : ℤ) (ht : 0 ≤ t) (hu : 0 ≤ u)
    (H : Avoids χ (-(t + 1)) (t + 2*u + 1) (4*t + 8*u + 9))
    (i0 : χ (1) = true)
    (i1 : χ (t + 1) = true) : False := by
  have h1 : χ (t + 2*u + 3) = false := ff_of fun e => H (t + 1) (t + 2*u + 3) (1) (1) (t + 2*u + 3) (by omega) true i1 e i0 i0 e
  have h2 : χ (3*t + 2*u + 3) = false := ff_of fun e => H (t + 1) (3*t + 2*u + 3) (t + 1) (t + 1) (3*t + 2*u + 3) (by omega) true i1 e i1 i1 e
  rcases Bool.eq_false_or_eq_true (χ (t + 4*u + 5)) with h3 | h3
  · have h4 : χ (u + 2) = false := ff_of fun e => H (t + 1) (t + 4*u + 5) (u + 2) (u + 2) (t + 4*u + 5) (by omega) true i1 h3 e e h3
    have h5 : χ (3*t + 6*u + 7) = false := ff_of fun e => H (t + 1) (3*t + 6*u + 7) (t + 1) (t + 4*u + 5) (3*t + 6*u + 7) (by omega) true i1 e i1 h3 e
    have h6 : χ (2*t + 3*u + 4) = true := tt_of fun e => H (2*t + 3*u + 4) (2*t + 3*u + 4) (u + 2) (2*t + 3*u + 4) (3*t + 6*u + 7) (by omega) false e e h4 e h5
    have h7 : χ (4*t + 5*u + 6) = true := tt_of fun e => H (u + 2) (4*t + 5*u + 6) (t + 2*u + 3) (t + 2*u + 3) (3*t + 6*u + 7) (by omega) false h4 e h1 h1 h5
    exact H (t + 1) (4*t + 5*u + 6) (t + 1) (2*t + 3*u + 4) (4*t + 5*u + 6) (by omega) true i1 h7 i1 h6 h7
  · have h8 : χ (u + 2) = true := tt_of fun e => H (t + 2*u + 3) (t + 2*u + 3) (u + 2) (u + 2) (t + 4*u + 5) (by omega) false h1 h1 e e h3
    have h9 : χ (3*t + 6*u + 7) = true := tt_of fun e => H (t + 4*u + 5) (3*t + 2*u + 3) (t + 2*u + 3) (t + 2*u + 3) (3*t + 6*u + 7) (by omega) false h3 h2 h1 h1 e
    have h10 : χ (2*t + 3*u + 4) = false := ff_of fun e => H (2*t + 3*u + 4) (2*t + 3*u + 4) (u + 2) (2*t + 3*u + 4) (3*t + 6*u + 7) (by omega) true e e h8 e h9
    have h11 : χ (2*t + 4*u + 5) = false := ff_of fun e => H (t + 1) (3*t + 6*u + 7) (1) (2*t + 4*u + 5) (3*t + 6*u + 7) (by omega) true i1 h9 i0 e h9
    have h12 : χ (4*t + 8*u + 9) = false := ff_of fun e => H (t + 1) (4*t + 8*u + 9) (1) (3*t + 6*u + 7) (4*t + 8*u + 9) (by omega) true i1 e i0 h9 e
    rcases Bool.eq_false_or_eq_true (χ (t + 2*u + 4)) with h13 | h13
    · have h14 : χ (t + 2*u + 2) = false := ff_of fun e => H (t + 1) (3*t + 6*u + 7) (t + 2*u + 2) (t + 2*u + 4) (3*t + 6*u + 7) (by omega) true i1 h9 e h13 h9
      have h15 : χ (2*t + 4*u + 6) = false := ff_of fun e => H (t + 1) (2*t + 4*u + 6) (1) (t + 2*u + 4) (2*t + 4*u + 6) (by omega) true i1 e i0 h13 e
      have h16 : χ (3*t + 4*u + 4) = true := tt_of fun e => H (2*t + 4*u + 6) (3*t + 4*u + 4) (t + 2*u + 2) (2*t + 4*u + 6) (4*t + 8*u + 9) (by omega) false h15 e h14 h15 h12
      have h17 : χ (2*t + 2*u + 2) = false := ff_of fun e => H (t + 1) (3*t + 4*u + 4) (1) (2*t + 2*u + 2) (3*t + 4*u + 4) (by omega) true i1 h16 i0 e h16
      have h18 : χ (4*t + 6*u + 6) = false := ff_of fun e => H (t + 1) (4*t + 6*u + 6) (1) (3*t + 4*u + 4) (4*t + 6*u + 6) (by omega) true i1 e i0 h16 e
      have h19 : χ (2*t + 4*u + 4) = true := tt_of fun e => H (2*t + 4*u + 4) (3*t + 2*u + 3) (t + 2*u + 3) (2*t + 2*u + 2) (4*t + 6*u + 6) (by omega) false e h2 h1 h17 h18
      have h20 : χ (3*t + 3*u + 3) = true := tt_of fun e => H (2*t + 3*u + 4) (3*t + 3*u + 3) (t + 2*u + 3) (2*t + 2*u + 2) (4*t + 6*u + 6) (by omega) false h10 e h1 h17 h18
      have h21 : χ (2*u + 2) = false := ff_of fun e => H (t + 1) (2*t + 4*u + 4) (2*u + 2) (t + 1) (2*t + 4*u + 4) (by omega) true i1 h19 e i1 h19
      have h22 : χ (4*t + 5*u + 5) = false := ff_of fun e => H (t + 1) (4*t + 5*u + 5) (1) (3*t + 3*u + 3) (4*t + 5*u + 5) (by omega) true i1 e i0 h20 e
      have h23 : χ (t + u + 2) = true := tt_of fun e => H (t + u + 2) (4*t + 5*u + 5) (2*u + 2) (3*t + 2*u + 3) (4*t + 6*u + 6) (by omega) false e h22 h21 h2 h18
      have h24 : χ (u + 1) = false := ff_of fun e => H (t + 1) (2*t + 4*u + 4) (u + 1) (t + u + 2) (2*t + 4*u + 4) (by omega) true i1 h19 e h23 h19
      have h25 : χ (3*t + 7*u + 8) = true := tt_of fun e => H (2*t + 3*u + 4) (2*t + 4*u + 5) (u + 1) (2*t + 4*u + 6) (3*t + 7*u + 8) (by omega) false h10 h11 h24 h15 e
      have h26 : χ (t + 5*u + 6) = false := ff_of fun e => H (t + 1) (3*t + 7*u + 8) (t + 1) (t + 5*u + 6) (3*t + 7*u + 8) (by omega) true i1 h25 i1 e h25
      have h27 : χ (t + 3*u + 3) = false := ff_of fun e => H (t + 1) (3*t + 7*u + 8) (t + 2*u + 4) (t + 3*u + 3) (3*t + 7*u + 8) (by omega) true i1 h25 h13 e h25
      have h28 : χ (2*u + 4) = true := tt_of fun e => H (u + 1) (2*t + 4*u + 6) (u + 1) (2*u + 4) (t + 5*u + 6) (by omega) false h24 h15 h24 e h26
      have h29 : χ (2*t + 7*u + 7) = true := tt_of fun e => H (t + 5*u + 6) (2*t + 2*u + 2) (u + 1) (t + 4*u + 5) (2*t + 7*u + 7) (by omega) false h26 h17 h24 h3 e
      have h30 : χ (4*t + 5*u + 7) = true := tt_of fun e => H (t + 3*u + 3) (4*t + 5*u + 7) (t + 2*u + 2) (2*t + 4*u + 6) (4*t + 8*u + 9) (by omega) false h27 e h14 h15 h12
      have h31 : χ (2*t + u + 2) = false := ff_of fun e => H (t + 1) (4*t + 5*u + 7) (t + 2*u + 4) (2*t + u + 2) (4*t + 5*u + 7) (by omega) true i1 h30 h13 e h30
      have h32 : χ (t + 2) = true := tt_of fun e => H (t + 2*u + 3) (2*t + u + 2) (u + 1) (t + 2) (2*t + 3*u + 4) (by omega) false h1 h31 h24 e h10
      have h33 : χ (3*t + 4*u + 7) = false := ff_of fun e => H (t + 1) (3*t + 4*u + 7) (t + 2) (t + 2*u + 4) (3*t + 4*u + 7) (by omega) true i1 e h32 h13 e
      have h34 : χ (5*u + 4) = false := ff_of fun e => H (t + 1) (2*t + 7*u + 7) (5*u + 4) (t + 2) (2*t + 7*u + 7) (by omega) true i1 h29 e h32 h29
      have h35 : χ (2*t + 7*u + 6) = true := tt_of fun e => H (5*u + 4) (3*t + 2*u + 3) (2*u + 2) (t + 3*u + 3) (2*t + 7*u + 6) (by omega) false h34 h2 h21 h27 e
      have h36 : χ (t + 3*u + 1) = false := ff_of fun e => H (t + 1) (2*t + 7*u + 6) (2*u + 4) (t + 3*u + 1) (2*t + 7*u + 6) (by omega) true i1 h35 h28 e h35
      rcases Bool.eq_false_or_eq_true (χ (u + 6)) with h37 | h37
      · have h38 : χ (2*t + 4*u + 1) = false := ff_of fun e => H (t + 1) (3*t + 7*u + 8) (u + 6) (2*t + 4*u + 1) (3*t + 7*u + 8) (by omega) true i1 h25 h37 e h25
        have h39 : χ (3*t + 4*u + 9) = true := tt_of fun e => H (2*t + 4*u + 1) (3*t + 4*u + 9) (t + 2*u + 2) (2*t + 4*u + 6) (4*t + 8*u + 9) (by omega) false h38 e h14 h15 h12
        have h40 : χ (t + 4) = false := ff_of fun e => H (t + 1) (3*t + 4*u + 9) (t + 4) (t + 2*u + 4) (3*t + 4*u + 9) (by omega) true i1 h39 e h13 h39
        have h41 : χ (4*t + 2*u + 6) = true := tt_of fun e => H (2*u + 2) (4*t + 2*u + 6) (t + 4) (t + 2*u + 2) (3*t + 4*u + 7) (by omega) false h21 e h40 h14 h33
        have h42 : χ (2*t + 3) = true := tt_of fun e => H (2*t + 3) (2*t + 4*u + 5) (t + 4) (t + 2*u + 2) (3*t + 4*u + 7) (by omega) false e h11 h40 h14 h33
        exact H (t + 1) (4*t + 2*u + 6) (t + 2) (2*t + 3) (4*t + 2*u + 6) (by omega) true i1 h41 h32 h42 h41
      · have h43 : χ (2*t + 6*u + 8) = true := tt_of fun e => H (t + 2*u + 3) (2*t + 4*u + 6) (u + 6) (t + 3*u + 1) (2*t + 6*u + 8) (by omega) false h1 h15 h37 h36 e
        have h44 : χ (3*u + 5) = false := ff_of fun e => H (t + 1) (2*t + 6*u + 8) (3*u + 5) (t + u + 2) (2*t + 6*u + 8) (by omega) true i1 h43 e h23 h43
        have h45 : χ (t + 6*u + 7) = true := tt_of fun e => H (t + 2*u + 3) (t + 4*u + 5) (u + 1) (3*u + 5) (t + 6*u + 7) (by omega) false h1 h3 h24 h44 e
        have h46 : χ (2*t + 8*u + 9) = true := tt_of fun e => H (t + 4*u + 5) (2*t + 4*u + 5) (3*u + 5) (t + 3*u + 3) (2*t + 8*u + 9) (by omega) false h3 h11 h44 h27 e
        exact H (t + 1) (2*t + 8*u + 9) (1) (t + 6*u + 7) (2*t + 8*u + 9) (by omega) true i1 h46 i0 h45 h46
    · have h47 : χ (4*t + 6*u + 6) = true := tt_of fun e => H (t + 2*u + 4) (4*t + 6*u + 6) (t + 2*u + 3) (2*t + 4*u + 5) (4*t + 8*u + 9) (by omega) false h13 e h1 h11 h12
      have h48 : χ (2*t + 4*u + 4) = false := ff_of fun e => H (t + 1) (4*t + 6*u + 6) (t + 1) (2*t + 4*u + 4) (4*t + 6*u + 6) (by omega) true i1 h47 i1 e h47
      have h49 : χ (3*t + 4*u + 4) = false := ff_of fun e => H (t + 1) (4*t + 6*u + 6) (1) (3*t + 4*u + 4) (4*t + 6*u + 6) (by omega) true i1 h47 i0 e h47
      have h50 : χ (2*t + 4*u + 6) = true := tt_of fun e => H (2*t + 4*u + 6) (3*t + 4*u + 4) (t + 2*u + 4) (2*t + 4*u + 4) (4*t + 8*u + 9) (by omega) false e h49 h13 h48 h12
      have h51 : χ (2*u + 4) = false := ff_of fun e => H (t + 1) (2*t + 4*u + 6) (2*u + 4) (t + 1) (2*t + 4*u + 6) (by omega) true i1 h50 e i1 h50
      have h52 : χ (2*t + 6*u + 8) = true := tt_of fun e => H (t + 2*u + 4) (2*t + 4*u + 5) (2*u + 4) (t + 2*u + 3) (2*t + 6*u + 8) (by omega) false h13 h11 h51 h1 e
      rcases Bool.eq_false_or_eq_true (χ (3*t + 7*u + 8)) with h53 | h53
      · have h54 : χ (t + 5*u + 6) = false := ff_of fun e => H (t + 1) (3*t + 7*u + 8) (t + 1) (t + 5*u + 6) (3*t + 7*u + 8) (by omega) true i1 h53 i1 e h53
        have h55 : χ (u + 1) = false := ff_of fun e => H (t + 1) (3*t + 7*u + 8) (u + 1) (2*t + 4*u + 6) (3*t + 7*u + 8) (by omega) true i1 h53 e h50 h53
        have h56 : χ (t + 3*u + 3) = true := tt_of fun e => H (t + 2*u + 4) (t + 3*u + 3) (u + 1) (2*u + 4) (t + 5*u + 6) (by omega) false h13 e h55 h51 h54
        have h57 : χ (t + u + 2) = true := tt_of fun e => H (t + u + 2) (t + 4*u + 5) (u + 1) (2*u + 4) (t + 5*u + 6) (by omega) false e h3 h55 h51 h54
        have h58 : χ (2*t + u + 2) = false := ff_of fun e => H (t + 1) (4*t + 6*u + 6) (t + 3*u + 3) (2*t + u + 2) (4*t + 6*u + 6) (by omega) true i1 h47 h56 e h47
        have h59 : χ (3*u + 5) = false := ff_of fun e => H (t + 1) (2*t + 6*u + 8) (3*u + 5) (t + u + 2) (2*t + 6*u + 8) (by omega) true i1 h52 e h57 h52
        have h60 : χ (4*t + 5*u + 5) = true := tt_of fun e => H (2*t + u + 2) (3*t + 4*u + 4) (u + 1) (3*t + 2*u + 3) (4*t + 5*u + 5) (by omega) false h58 h49 h55 h2 e
        have h61 : χ (2*t + 2*u + 2) = true := tt_of fun e => H (3*u + 5) (2*t + 2*u + 2) (u + 1) (2*u + 4) (t + 5*u + 6) (by omega) false h59 e h55 h51 h54
        exact H (t + 1) (4*t + 5*u + 5) (t + u + 2) (2*t + 2*u + 2) (4*t + 5*u + 5) (by omega) true i1 h60 h57 h61 h60
      · have h62 : χ (t + 3*u + 3) = true := tt_of fun e => H (2*t + 3*u + 4) (2*t + 4*u + 5) (t + 2*u + 4) (t + 3*u + 3) (3*t + 7*u + 8) (by omega) false h10 h11 h13 e h53
        have h63 : χ (2*t + u + 2) = true := tt_of fun e => H (2*t + u + 2) (3*t + 7*u + 8) (t + 2*u + 4) (2*t + 4*u + 4) (4*t + 8*u + 9) (by omega) false e h53 h13 h48 h12
        exact H (t + 1) (4*t + 6*u + 6) (t + 3*u + 3) (2*t + u + 2) (4*t + 6*u + 6) (by omega) true i1 h47 h62 h63 h47

private theorem cert_P2 {χ : ℤ → Bool} (s t u : ℤ) (hs : 0 ≤ s) (ht : 0 ≤ t) (hu : 0 ≤ u)
    (H : Avoids χ (-(s + t + 2)) (s + t + 2*u + 2) (4*s + 4*t + 8*u + 13))
    (i0 : χ (s + 2) = true)
    (i1 : χ (s + t + 2) = true)
    (i2 : χ (1) = false)
    (i3 : χ (s + 1) = false) : False := by
  have h1 : χ (3*s + t + 2*u + 6) = false := ff_of fun e => H (s + t + 2) (3*s + t + 2*u + 6) (s + 2) (s + 2) (3*s + t + 2*u + 6) (by omega) true i1 e i0 i0 e
  have h2 : χ (3*s + 3*t + 2*u + 6) = false := ff_of fun e => H (s + t + 2) (3*s + 3*t + 2*u + 6) (s + t + 2) (s + t + 2) (3*s + 3*t + 2*u + 6) (by omega) true i1 e i1 i1 e
  rcases Bool.eq_false_or_eq_true (χ (2*s + 2*t + 2*u + 7)) with h3 | h3
  · have h4 : χ (3) = false := ff_of fun e => H (s + t + 2) (2*s + 2*t + 2*u + 7) (3) (s + t + 2) (2*s + 2*t + 2*u + 7) (by omega) true i1 h3 e i1 h3
    have h5 : χ (4*s + 4*t + 4*u + 11) = false := ff_of fun e => H (s + t + 2) (4*s + 4*t + 4*u + 11) (s + t + 2) (2*s + 2*t + 2*u + 7) (4*s + 4*t + 4*u + 11) (by omega) true i1 e i1 h3 e
    have h6 : χ (t + 3) = false := ff_of fun e => H (s + t + 2) (2*s + 2*t + 2*u + 7) (t + 3) (s + 2) (2*s + 2*t + 2*u + 7) (by omega) true i1 h3 e i0 h3
    have h7 : χ (4*s + 3*t + 4*u + 11) = false := ff_of fun e => H (s + t + 2) (4*s + 3*t + 4*u + 11) (s + 2) (2*s + 2*t + 2*u + 7) (4*s + 3*t + 4*u + 11) (by omega) true i1 e i0 h3 e
    have h8 : χ (4*s + 4*t + 4*u + 12) = true := tt_of fun e => H (s + 1) (4*s + 4*t + 4*u + 12) (t + 3) (3*s + t + 2*u + 6) (4*s + 3*t + 4*u + 11) (by omega) false i3 e h6 h1 h7
    rcases Bool.eq_false_or_eq_true (χ (2*s + t + 6)) with h9 | h9
    · have h10 : χ (4*s + 3*t + 2*u + 10) = false := ff_of fun e => H (s + t + 2) (4*s + 3*t + 2*u + 10) (s + t + 2) (2*s + t + 6) (4*s + 3*t + 2*u + 10) (by omega) true i1 e i1 h9 e
      have h11 : χ (s + t + 2*u + 3) = true := tt_of fun e => H (s + t + 2*u + 3) (4*s + 3*t + 2*u + 10) (t + 3) (3*s + t + 2*u + 6) (4*s + 3*t + 4*u + 11) (by omega) false e h10 h6 h1 h7
      have h12 : χ (3*s + 3*t + 4*u + 7) = false := ff_of fun e => H (s + t + 2) (3*s + 3*t + 4*u + 7) (s + t + 2) (s + t + 2*u + 3) (3*s + 3*t + 4*u + 7) (by omega) true i1 e i1 h11 e
      have h13 : χ (2*s + 2*t + 7) = false := ff_of fun e => H (s + t + 2) (4*s + 4*t + 4*u + 12) (s + t + 2*u + 3) (2*s + 2*t + 7) (4*s + 4*t + 4*u + 12) (by omega) true i1 h8 h11 e h8
      have h14 : χ (3*s + 3*t + 4*u + 6) = true := tt_of fun e => H (2*s + 2*t + 7) (3*s + 3*t + 4*u + 6) (3) (3*s + 3*t + 2*u + 6) (4*s + 4*t + 4*u + 11) (by omega) false h13 e h4 h2 h5
      have h15 : χ (s + t + 2*u + 2) = false := ff_of fun e => H (s + t + 2) (3*s + 3*t + 4*u + 6) (s + t + 2) (s + t + 2*u + 2) (3*s + 3*t + 4*u + 6) (by omega) true i1 h14 i1 e h14
      have h16 : χ (s + t + u + 2) = false := ff_of fun e => H (s + t + 2) (3*s + 3*t + 4*u + 6) (s + t + u + 2) (s + t + u + 2) (3*s + 3*t + 4*u + 6) (by omega) true i1 h14 e e h14
      rcases Bool.eq_false_or_eq_true (χ (2*s + 2*t + 4*u + 7)) with h17 | h17
      · have h18 : χ (4*s + 4*t + 6*u + 11) = false := ff_of fun e => H (s + t + 2) (4*s + 4*t + 6*u + 11) (s + t + 2) (2*s + 2*t + 4*u + 7) (4*s + 4*t + 6*u + 11) (by omega) true i1 e i1 h17 e
        have h19 : χ (2) = false := ff_of fun e => H (s + t + 2) (2*s + 2*t + 4*u + 7) (2) (s + t + 2*u + 3) (2*s + 2*t + 4*u + 7) (by omega) true i1 h17 e h11 h17
        exact H (s + t + 2*u + 2) (4*s + 4*t + 4*u + 11) (2) (3*s + 3*t + 4*u + 7) (4*s + 4*t + 6*u + 11) (by omega) false h15 h5 h19 h12 h18
      · have h20 : χ (s + t + 4*u + 2) = true := tt_of fun e => H (s + t + 4*u + 2) (2*s + 2*t + 7) (3) (s + t + 2*u + 2) (2*s + 2*t + 4*u + 7) (by omega) false e h13 h4 h15 h17
        have h21 : χ (2) = true := tt_of fun e => H (2) (3*s + 3*t + 4*u + 7) (3) (s + t + 2*u + 2) (2*s + 2*t + 4*u + 7) (by omega) false e h12 h4 h15 h17
        have h22 : χ (3*s + 3*t + 8*u + 7) = false := ff_of fun e => H (s + t + 2) (3*s + 3*t + 8*u + 7) (s + t + 2*u + 3) (s + t + 4*u + 2) (3*s + 3*t + 8*u + 7) (by omega) true i1 e h11 h20 e
        have h23 : χ (2*s + 2*t + 6*u + 6) = false := ff_of fun e => H (s + t + 2) (2*s + 2*t + 6*u + 6) (2) (s + t + 4*u + 2) (2*s + 2*t + 6*u + 6) (by omega) true i1 e h21 h20 e
        have h24 : χ (2*s + 2*t + 2*u + 6) = false := ff_of fun e => H (s + t + 2) (2*s + 2*t + 2*u + 6) (2) (s + t + 2) (2*s + 2*t + 2*u + 6) (by omega) true i1 e h21 i1 e
        have h25 : χ (4*s + 4*t + 6*u + 10) = false := ff_of fun e => H (s + t + 2) (4*s + 4*t + 6*u + 10) (2) (3*s + 3*t + 4*u + 6) (4*s + 4*t + 6*u + 10) (by omega) true i1 e h21 h14 e
        have h26 : χ (2*s + 2*t + 2*u + 5) = true := tt_of fun e => H (2*s + 2*t + 2*u + 5) (3*s + 3*t + 4*u + 7) (s + t + 2*u + 2) (2*s + 2*t + 2*u + 6) (4*s + 4*t + 6*u + 10) (by omega) false e h12 h15 h24 h25
        have h27 : χ (3*s + 3*t + 4*u + 9) = false := ff_of fun e => H (s + t + 2) (3*s + 3*t + 4*u + 9) (2) (2*s + 2*t + 2*u + 5) (3*s + 3*t + 4*u + 9) (by omega) true i1 e h21 h26 e
        have h28 : χ (t + 1) = false := ff_of fun e => H (s + t + 2) (2*s + 2*t + 2*u + 5) (t + 1) (s + 2) (2*s + 2*t + 2*u + 5) (by omega) true i1 h26 e i0 h26
        have h29 : χ (4*s + 3*t + 4*u + 8) = true := tt_of fun e => H (t + 3) (4*s + 3*t + 4*u + 8) (1) (2*s + 2*t + 2*u + 6) (3*s + 3*t + 4*u + 9) (by omega) false h6 e i2 h24 h27
        have h30 : χ (4*s + 4*t + 4*u + 8) = true := tt_of fun e => H (3) (4*s + 4*t + 4*u + 8) (1) (2*s + 2*t + 2*u + 6) (3*s + 3*t + 4*u + 9) (by omega) false h4 e i2 h24 h27
        have h31 : χ (2*s + 2*t + 4*u + 4) = true := tt_of fun e => H (2*s + 2*t + 7) (2*s + 2*t + 4*u + 4) (1) (2*s + 2*t + 2*u + 6) (3*s + 3*t + 4*u + 9) (by omega) false h13 e i2 h24 h27
        have h32 : χ (2*s + 2*t + 2*u + 4) = false := ff_of fun e => H (s + 2) (4*s + 4*t + 4*u + 8) (s + 2) (2*s + 2*t + 2*u + 4) (4*s + 3*t + 4*u + 8) (by omega) true i0 h30 i0 e h29
        have h33 : χ (4*s + 4*t + 6*u + 8) = false := ff_of fun e => H (s + t + 2) (4*s + 4*t + 6*u + 8) (s + t + 2) (2*s + 2*t + 4*u + 4) (4*s + 4*t + 6*u + 8) (by omega) true i1 e i1 h31 e
        have h34 : χ (2*s + 2*t + u + 4) = true := tt_of fun e => H (s + t + u + 2) (2*s + 2*t + u + 4) (t + 1) (s + 1) (2*s + 2*t + 2*u + 4) (by omega) false h16 e h28 i3 h32
        have h35 : χ (4*s + 4*t + 7*u + 8) = false := ff_of fun e => H (s + t + 2) (4*s + 4*t + 7*u + 8) (s + t + 4*u + 2) (2*s + 2*t + u + 4) (4*s + 4*t + 7*u + 8) (by omega) true i1 e h20 h34 e
        have h36 : χ (s + u + 2) = false := ff_of fun e => H (s + t + 2) (4*s + 3*t + 4*u + 8) (s + u + 2) (2*s + 2*t + u + 4) (4*s + 3*t + 4*u + 8) (by omega) true i1 h29 e h34 h29
        have h37 : χ (2*s + 3*t + 3*u + 7) = true := tt_of fun e => H (s + u + 2) (2*s + 3*t + 3*u + 7) (3) (s + t + 2*u + 2) (2*s + 2*t + 4*u + 7) (by omega) false h36 e h4 h15 h17
        have h38 : χ (t + u + 3) = false := ff_of fun e => H (s + t + 2) (2*s + 3*t + 3*u + 7) (t + u + 3) (s + t + 2) (2*s + 3*t + 3*u + 7) (by omega) true i1 h37 e i1 h37
        have h39 : χ (4*s + 3*t + 5*u + 11) = true := tt_of fun e => H (s + u + 2) (4*s + 4*t + 4*u + 11) (t + u + 3) (3*s + t + 2*u + 6) (4*s + 3*t + 5*u + 11) (by omega) false h36 h5 h38 h1 e
        have h40 : χ (s + t + 3*u + 3) = false := ff_of fun e => H (s + t + 2) (4*s + 3*t + 5*u + 11) (s + t + 3*u + 3) (2*s + t + 6) (4*s + 3*t + 5*u + 11) (by omega) true i1 h39 e h9 h39
        have h41 : χ (3*s + 3*t + 6*u + 7) = true := tt_of fun e => H (1) (4*s + 4*t + 6*u + 8) (s + t + u + 2) (s + t + 3*u + 3) (3*s + 3*t + 6*u + 7) (by omega) false i2 h33 h16 h40 e
        have h42 : χ (s + t + 4*u + 3) = false := ff_of fun e => H (s + t + 2) (3*s + 3*t + 6*u + 7) (s + t + 2) (s + t + 4*u + 3) (3*s + 3*t + 6*u + 7) (by omega) true i1 h41 i1 e h41
        have h43 : χ (u + 1) = true := tt_of fun e => H (u + 1) (4*s + 4*t + 7*u + 8) (s + t + 2*u + 2) (s + t + 4*u + 3) (3*s + 3*t + 8*u + 7) (by omega) false e h35 h15 h42 h22
        have h44 : χ (2*s + 2*t + 3*u + 5) = true := tt_of fun e => H (s + t + 3*u + 3) (2*s + 2*t + 3*u + 5) (1) (s + t + 4*u + 3) (2*s + 2*t + 6*u + 6) (by omega) false h40 e i2 h42 h23
        exact H (s + t + 2) (2*s + 2*t + 3*u + 5) (u + 1) (s + t + 2) (2*s + 2*t + 3*u + 5) (by omega) true i1 h44 h43 i1 h44
    · have h45 : χ (3*s + 3*t + 4*u + 7) = true := tt_of fun e => H (2*s + t + 6) (3*s + 3*t + 4*u + 7) (t + 3) (3*s + t + 2*u + 6) (4*s + 3*t + 4*u + 11) (by omega) false h9 e h6 h1 h7
      have h46 : χ (s + t + 2*u + 3) = false := ff_of fun e => H (s + t + 2) (3*s + 3*t + 4*u + 7) (s + t + 2) (s + t + 2*u + 3) (3*s + 3*t + 4*u + 7) (by omega) true i1 h45 i1 e h45
      have h47 : χ (4*s + 3*t + 2*u + 10) = true := tt_of fun e => H (s + t + 2*u + 3) (4*s + 3*t + 2*u + 10) (s + t + 2*u + 3) (2*s + t + 6) (4*s + 3*t + 4*u + 11) (by omega) false h46 e h46 h9 h7
      rcases Bool.eq_false_or_eq_true (χ (2*s + 2*t + 2*u + 6)) with h48 | h48
      · have h49 : χ (2) = false := ff_of fun e => H (s + t + 2) (2*s + 2*t + 2*u + 6) (2) (s + t + 2) (2*s + 2*t + 2*u + 6) (by omega) true i1 h48 e i1 h48
        have h50 : χ (4*s + 4*t + 4*u + 10) = false := ff_of fun e => H (s + t + 2) (4*s + 4*t + 4*u + 10) (s + t + 2) (2*s + 2*t + 2*u + 6) (4*s + 4*t + 4*u + 10) (by omega) true i1 e i1 h48 e
        have h51 : χ (s + 2*t + 1) = true := tt_of fun e => H (s + 2*t + 1) (4*s + 3*t + 4*u + 11) (2) (3*s + 3*t + 2*u + 6) (4*s + 4*t + 4*u + 10) (by omega) false e h7 h49 h2 h50
        rcases Bool.eq_false_or_eq_true (χ (s + t + 4*u + 4)) with h52 | h52
        · have h53 : χ (u + 1) = false := ff_of fun e => H (s + t + 2) (s + t + 4*u + 4) (u + 1) (u + 1) (s + t + 4*u + 4) (by omega) true i1 h52 e e h52
          have h54 : χ (3*s + 3*t + 6*u + 8) = false := ff_of fun e => H (s + t + 2) (3*s + 3*t + 6*u + 8) (s + t + 2) (s + t + 4*u + 4) (3*s + 3*t + 6*u + 8) (by omega) true i1 e i1 h52 e
          have h55 : χ (4*s + 4*t + 8*u + 12) = false := ff_of fun e => H (s + t + 2) (4*s + 4*t + 8*u + 12) (s + t + 4*u + 4) (2*s + 2*t + 2*u + 6) (4*s + 4*t + 8*u + 12) (by omega) true i1 e h52 h48 e
          have h56 : χ (4*s + 4*t + 6*u + 8) = true := tt_of fun e => H (2) (4*s + 4*t + 6*u + 8) (s + t + 2*u + 3) (s + t + 2*u + 3) (3*s + 3*t + 6*u + 8) (by omega) false h49 e h46 h46 h54
          have h57 : χ (4*s + 4*t + 6*u + 11) = true := tt_of fun e => H (s + t + 2*u + 3) (4*s + 4*t + 6*u + 11) (2) (3*s + 3*t + 6*u + 8) (4*s + 4*t + 8*u + 12) (by omega) false h46 e h49 h54 h55
          have h58 : χ (s + t + 4*u + 3) = true := tt_of fun e => H (s + t + 4*u + 3) (4*s + 4*t + 4*u + 11) (2) (3*s + 3*t + 6*u + 8) (4*s + 4*t + 8*u + 12) (by omega) false e h5 h49 h54 h55
          have h59 : χ (2*s + 2*t + 4*u + 4) = false := ff_of fun e => H (s + t + 2) (4*s + 4*t + 6*u + 8) (s + t + 2) (2*s + 2*t + 4*u + 4) (4*s + 4*t + 6*u + 8) (by omega) true i1 h56 i1 e h56
          have h60 : χ (2*s + 2*t + 4*u + 7) = false := ff_of fun e => H (s + t + 2) (4*s + 4*t + 6*u + 11) (s + t + 2) (2*s + 2*t + 4*u + 7) (4*s + 4*t + 6*u + 11) (by omega) true i1 h57 i1 e h57
          have h61 : χ (s + t + 2*u + 2) = false := ff_of fun e => H (s + t + 2) (4*s + 4*t + 6*u + 11) (s + t + 2*u + 2) (2*s + 2*t + 2*u + 7) (4*s + 4*t + 6*u + 11) (by omega) true i1 h57 e h3 h57
          have h62 : χ (3*s + 3*t + 6*u + 7) = false := ff_of fun e => H (s + t + 2) (3*s + 3*t + 6*u + 7) (s + t + 2) (s + t + 4*u + 3) (3*s + 3*t + 6*u + 7) (by omega) true i1 e i1 h58 e
          have h63 : χ (2*s + 2*t + 2*u + 5) = true := tt_of fun e => H (2*s + 2*t + 2*u + 5) (2*s + 2*t + 4*u + 4) (1) (2*s + 2*t + 4*u + 4) (3*s + 3*t + 6*u + 7) (by omega) false e h59 i2 h59 h62
          have h64 : χ (3*s + 3*t + 4*u + 6) = true := tt_of fun e => H (s + t + 2*u + 3) (3*s + 3*t + 4*u + 6) (1) (2*s + 2*t + 4*u + 4) (3*s + 3*t + 6*u + 7) (by omega) false h46 e i2 h59 h62
          have h65 : χ (4*s + 4*t + 4*u + 9) = false := ff_of fun e => H (s + t + 2) (4*s + 4*t + 4*u + 9) (s + t + 2) (2*s + 2*t + 2*u + 5) (4*s + 4*t + 4*u + 9) (by omega) true i1 e i1 h63 e
          have h66 : χ (t + 1) = false := ff_of fun e => H (s + t + 2) (2*s + 2*t + 2*u + 5) (t + 1) (s + 2) (2*s + 2*t + 2*u + 5) (by omega) true i1 h63 e i0 h63
          have h67 : χ (s + t + u + 2) = false := ff_of fun e => H (s + t + 2) (3*s + 3*t + 4*u + 6) (s + t + u + 2) (s + t + u + 2) (3*s + 3*t + 4*u + 6) (by omega) true i1 h64 e e h64
          rcases Bool.eq_false_or_eq_true (χ (s + u + 2)) with h68 | h68
          · have h69 : χ (4*s + 3*t + 5*u + 11) = false := ff_of fun e => H (s + t + 2) (4*s + 3*t + 5*u + 11) (s + u + 2) (2*s + 2*t + 2*u + 7) (4*s + 3*t + 5*u + 11) (by omega) true i1 e h68 h3 e
            have h70 : χ (2*s + 3*t + 3*u + 7) = false := ff_of fun e => H (s + t + 2) (4*s + 4*t + 6*u + 11) (s + u + 2) (2*s + 3*t + 3*u + 7) (4*s + 4*t + 6*u + 11) (by omega) true i1 h57 h68 e h57
            have h71 : χ (s + t + 3*u + 3) = true := tt_of fun e => H (2*s + 3*t + 3*u + 7) (3*s + t + 2*u + 6) (s + t + 3*u + 3) (2*s + t + 6) (4*s + 3*t + 5*u + 11) (by omega) false h70 h1 e h9 h69
            rcases Bool.eq_false_or_eq_true (χ (2*s + 2*t + u + 4)) with h72 | h72
            · have h73 : χ (4*s + 3*t + 4*u + 8) = false := ff_of fun e => H (s + t + 2) (4*s + 3*t + 4*u + 8) (s + u + 2) (2*s + 2*t + u + 4) (4*s + 3*t + 4*u + 8) (by omega) true i1 e h68 h72 e
              have h74 : χ (t + 2*u + 2) = true := tt_of fun e => H (t + 2*u + 2) (4*s + 3*t + 4*u + 8) (s + t + 2*u + 3) (s + t + 2*u + 3) (3*s + 3*t + 6*u + 8) (by omega) false e h73 h46 h46 h54
              have h75 : χ (2*s + 3*t + 7*u + 7) = false := ff_of fun e => H (s + t + 2) (2*s + 3*t + 7*u + 7) (t + 2*u + 2) (s + t + 3*u + 3) (2*s + 3*t + 7*u + 7) (by omega) true i1 e h74 h71 e
              rcases Bool.eq_false_or_eq_true (χ (3*s + 3*t + 8*u + 7)) with h76 | h76
              · have h77 : χ (s + 2*t + 5*u + 3) = false := ff_of fun e => H (s + t + 2) (3*s + 3*t + 8*u + 7) (s + u + 2) (s + 2*t + 5*u + 3) (3*s + 3*t + 8*u + 7) (by omega) true i1 h76 h68 e h76
                have h78 : χ (s + t + 4*u + 2) = true := tt_of fun e => H (s + t + 4*u + 2) (2*s + 3*t + 3*u + 7) (2) (s + 2*t + 5*u + 3) (2*s + 3*t + 7*u + 7) (by omega) false e h70 h49 h77 h75
                have h79 : χ (4*s + 4*t + 7*u + 8) = false := ff_of fun e => H (s + t + 2) (4*s + 4*t + 7*u + 8) (s + t + 4*u + 2) (2*s + 2*t + u + 4) (4*s + 4*t + 7*u + 8) (by omega) true i1 e h78 h72 e
                have h80 : χ (s + t + 3*u + 1) = true := tt_of fun e => H (s + t + 3*u + 1) (4*s + 4*t + 4*u + 9) (s + t + u + 2) (2*s + 2*t + 4*u + 4) (4*s + 4*t + 7*u + 8) (by omega) false e h65 h67 h59 h79
                have h81 : χ (s + t + 3*u + 4) = false := ff_of fun e => H (s + t + 2) (3*s + 3*t + 8*u + 7) (s + t + 3*u + 1) (s + t + 3*u + 4) (3*s + 3*t + 8*u + 7) (by omega) true i1 h76 h80 e h76
                have h82 : χ (2*s + 2*t + u + 5) = false := ff_of fun e => H (s + t + 2) (4*s + 4*t + 6*u + 8) (s + t + 3*u + 1) (2*s + 2*t + u + 5) (4*s + 4*t + 6*u + 8) (by omega) true i1 h56 h80 e h56
                exact H (s + t + 3*u + 4) (2*s + 2*t + u + 5) (3) (s + t + 2*u + 2) (2*s + 2*t + 4*u + 7) (by omega) false h81 h82 h4 h61 h60
              · have h83 : χ (s + t + 4*u + 2) = true := tt_of fun e => H (s + t + 2*u + 2) (3*s + 3*t + 6*u + 7) (s + t + 2*u + 3) (s + t + 4*u + 2) (3*s + 3*t + 8*u + 7) (by omega) false h61 h62 h46 e h76
                have h84 : χ (2*s + 2*t + 7) = true := tt_of fun e => H (2*s + 2*t + 7) (3*s + 3*t + 8*u + 7) (s + t + 2*u + 3) (2*s + 2*t + 4*u + 7) (4*s + 4*t + 8*u + 12) (by omega) false e h76 h46 h60 h55
                exact H (s + t + 2) (4*s + 4*t + 6*u + 11) (s + t + 4*u + 2) (2*s + 2*t + 7) (4*s + 4*t + 6*u + 11) (by omega) true i1 h57 h83 h84 h57
            · have h85 : χ (2*s + 2*t + 5*u + 6) = true := tt_of fun e => H (2*s + 2*t + u + 4) (2*s + 2*t + 5*u + 6) (s + t + 2*u + 3) (s + t + 2*u + 3) (3*s + 3*t + 6*u + 8) (by omega) false h72 e h46 h46 h54
              have h86 : χ (2*s + 2*t + 2*u + 4) = true := tt_of fun e => H (s + t + u + 2) (2*s + 2*t + u + 4) (t + 1) (s + 1) (2*s + 2*t + 2*u + 4) (by omega) false h67 h72 h66 i3 e
              have h87 : χ (t + 2*u + 2) = false := ff_of fun e => H (s + t + 2) (2*s + 2*t + 5*u + 6) (t + 2*u + 2) (s + u + 2) (2*s + 2*t + 5*u + 6) (by omega) true i1 h85 e h68 h85
              have h88 : χ (4*s + 3*t + 4*u + 8) = false := ff_of fun e => H (s + t + 2) (4*s + 3*t + 4*u + 8) (s + 2) (2*s + 2*t + 2*u + 4) (4*s + 3*t + 4*u + 8) (by omega) true i1 e i0 h86 e
              exact H (t + 2*u + 2) (4*s + 3*t + 4*u + 8) (s + t + 2*u + 3) (s + t + 2*u + 3) (3*s + 3*t + 6*u + 8) (by omega) false h87 h88 h46 h46 h54
          · have h89 : χ (2*s + 3*t + 3*u + 7) = true := tt_of fun e => H (s + u + 2) (2*s + 3*t + 3*u + 7) (3) (s + t + 2*u + 2) (2*s + 2*t + 4*u + 7) (by omega) false h68 e h4 h61 h60
            have h90 : χ (t + u + 3) = false := ff_of fun e => H (s + t + 2) (2*s + 3*t + 3*u + 7) (t + u + 3) (s + t + 2) (2*s + 3*t + 3*u + 7) (by omega) true i1 h89 e i1 h89
            have h91 : χ (4*s + 3*t + 5*u + 7) = true := tt_of fun e => H (t + u + 3) (4*s + 3*t + 5*u + 7) (s + t + 2*u + 3) (s + t + 2*u + 3) (3*s + 3*t + 6*u + 8) (by omega) false h90 e h46 h46 h54
            have h92 : χ (4*s + 3*t + 5*u + 11) = true := tt_of fun e => H (s + u + 2) (4*s + 4*t + 4*u + 11) (t + u + 3) (3*s + t + 2*u + 6) (4*s + 3*t + 5*u + 11) (by omega) false h68 h5 h90 h1 e
            have h93 : χ (2*s + 2*t + 3*u + 3) = false := ff_of fun e => H (s + t + 2) (4*s + 3*t + 5*u + 7) (s + 2) (2*s + 2*t + 3*u + 3) (4*s + 3*t + 5*u + 7) (by omega) true i1 h91 i0 e h91
            have h94 : χ (s + u + 4) = false := ff_of fun e => H (s + t + 2) (4*s + 3*t + 5*u + 11) (s + u + 4) (2*s + 2*t + 2*u + 5) (4*s + 3*t + 5*u + 11) (by omega) true i1 h92 e h63 h92
            have h95 : χ (s + t + 3*u + 4) = true := tt_of fun e => H (3) (2*s + 2*t + 3*u + 3) (1) (u + 1) (s + t + 3*u + 4) (by omega) false h4 h93 i2 h53 e
            have h96 : χ (3*s + 4*t + 5*u + 6) = true := tt_of fun e => H (s + u + 4) (3*s + 4*t + 5*u + 6) (s + t + 2*u + 3) (s + t + 2*u + 3) (3*s + 3*t + 6*u + 8) (by omega) false h94 e h46 h46 h54
            have h97 : χ (2*s + 2*t + u + 5) = false := ff_of fun e => H (s + t + 2) (4*s + 4*t + 6*u + 11) (s + t + 3*u + 4) (2*s + 2*t + u + 5) (4*s + 4*t + 6*u + 11) (by omega) true i1 h57 h95 e h57
            have h98 : χ (s + t + 3*u + 3) = false := ff_of fun e => H (s + t + 2) (3*s + 4*t + 5*u + 6) (s + t + 3*u + 3) (s + 2*t + 1) (3*s + 4*t + 5*u + 6) (by omega) true i1 h96 e h51 h96
            have h99 : χ (4*s + 4*t + 6*u + 10) = true := tt_of fun e => H (s + t + 2*u + 3) (4*s + 4*t + 4*u + 9) (s + t + 3*u + 3) (2*s + 2*t + u + 5) (4*s + 4*t + 6*u + 10) (by omega) false h46 h65 h98 h97 e
            have h100 : χ (2*s + 2*t + u + 4) = false := ff_of fun e => H (s + t + 2) (4*s + 4*t + 6*u + 10) (s + t + 3*u + 4) (2*s + 2*t + u + 4) (4*s + 4*t + 6*u + 10) (by omega) true i1 h99 h95 e h99
            have h101 : χ (4*s + 3*t + 4*u + 8) = true := tt_of fun e => H (s + 1) (4*s + 4*t + 4*u + 9) (s + u + 2) (2*s + 2*t + u + 4) (4*s + 3*t + 4*u + 8) (by omega) false i3 h65 h68 h100 e
            have h102 : χ (2*s + 2*t + 2*u + 4) = true := tt_of fun e => H (s + t + u + 2) (2*s + 2*t + u + 4) (t + 1) (s + 1) (2*s + 2*t + 2*u + 4) (by omega) false h67 h100 h66 i3 e
            exact H (s + t + 2) (4*s + 3*t + 4*u + 8) (s + 2) (2*s + 2*t + 2*u + 4) (4*s + 3*t + 4*u + 8) (by omega) true i1 h101 i0 h102 h101
        · have h103 : χ (u + 1) = true := tt_of fun e => H (s + t + 2*u + 3) (s + t + 2*u + 3) (u + 1) (u + 1) (s + t + 4*u + 4) (by omega) false h46 h46 e e h52
          have h104 : χ (2*s + 2*t + 3*u + 5) = false := ff_of fun e => H (s + t + 2) (2*s + 2*t + 3*u + 5) (u + 1) (s + t + 2) (2*s + 2*t + 3*u + 5) (by omega) true i1 e h103 i1 e
          have h105 : χ (2*s + 2*t + u + 4) = false := ff_of fun e => H (s + t + 2) (3*s + 3*t + 4*u + 7) (u + 1) (2*s + 2*t + u + 4) (3*s + 3*t + 4*u + 7) (by omega) true i1 h45 h103 e h45
          have h106 : χ (s + t + u + 2) = true := tt_of fun e => H (s + t + 2*u + 3) (2*s + 2*t + u + 4) (1) (s + t + u + 2) (2*s + 2*t + 3*u + 5) (by omega) false h46 h105 i2 e h104
          have h107 : χ (3*s + 3*t + 4*u + 6) = false := ff_of fun e => H (s + t + 2) (3*s + 3*t + 4*u + 6) (s + t + u + 2) (s + t + u + 2) (3*s + 3*t + 4*u + 6) (by omega) true i1 e h106 h106 e
          have h108 : χ (4*s + 4*t + 6*u + 11) = true := tt_of fun e => H (s + t + 2*u + 3) (4*s + 4*t + 4*u + 10) (3) (3*s + 3*t + 4*u + 6) (4*s + 4*t + 6*u + 11) (by omega) false h46 h50 h4 h107 e
          have h109 : χ (2*s + 2*t + 4*u + 7) = true := tt_of fun e => H (3) (3*s + 3*t + 4*u + 6) (2) (s + t + 2*u + 3) (2*s + 2*t + 4*u + 7) (by omega) false h4 h107 h49 h46 e
          exact H (s + t + 2) (4*s + 4*t + 6*u + 11) (s + t + 2) (2*s + 2*t + 4*u + 7) (4*s + 4*t + 6*u + 11) (by omega) true i1 h108 i1 h109 h108
      · have h110 : χ (2) = true := tt_of fun e => H (2) (3*s + 3*t + 2*u + 6) (t + 3) (s + 1) (2*s + 2*t + 2*u + 6) (by omega) false e h2 h6 i3 h48
        have h111 : χ (4*s + 4*t + 6*u + 11) = false := ff_of fun e => H (s + t + 2) (4*s + 4*t + 6*u + 11) (2) (3*s + 3*t + 4*u + 7) (4*s + 4*t + 6*u + 11) (by omega) true i1 e h110 h45 e
        have h112 : χ (3*s + 2*t + 6) = false := ff_of fun e => H (s + t + 2) (4*s + 3*t + 2*u + 10) (2) (3*s + 2*t + 6) (4*s + 3*t + 2*u + 10) (by omega) true i1 h47 h110 e h47
        have h113 : χ (s + t + 2*u + 2) = true := tt_of fun e => H (s + t + 2*u + 2) (4*s + 4*t + 4*u + 11) (s + t + 2*u + 3) (2*s + 2*t + 2*u + 6) (4*s + 4*t + 6*u + 11) (by omega) false e h5 h46 h48 h111
        have h114 : χ (3*s + 2*t + 4*u + 6) = false := ff_of fun e => H (s + t + 2) (3*s + 2*t + 4*u + 6) (s + 2) (s + t + 2*u + 2) (3*s + 2*t + 4*u + 6) (by omega) true i1 e i0 h113 e
        have h115 : χ (s + t + 4*u + 2) = true := tt_of fun e => H (s + t + 4*u + 2) (3*s + 2*t + 6) (s + 1) (s + t + 2*u + 3) (3*s + 2*t + 4*u + 6) (by omega) false e h112 i3 h46 h114
        have h116 : χ (2*s + 2*t + 6*u + 6) = false := ff_of fun e => H (s + t + 2) (2*s + 2*t + 6*u + 6) (2) (s + t + 4*u + 2) (2*s + 2*t + 6*u + 6) (by omega) true i1 e h110 h115 e
        rcases Bool.eq_false_or_eq_true (χ (4*s + 3*t + 4*u + 8)) with h117 | h117
        · have h118 : χ (2*s + 2*t + 2*u + 4) = false := ff_of fun e => H (s + t + 2) (4*s + 3*t + 4*u + 8) (s + 2) (2*s + 2*t + 2*u + 4) (4*s + 3*t + 4*u + 8) (by omega) true i1 h117 i0 e h117
          have h119 : χ (3*s + 3*t + 4*u + 9) = true := tt_of fun e => H (2*s + 2*t + 2*u + 4) (3*s + 3*t + 4*u + 9) (s + t + 2*u + 3) (2*s + 2*t + 2*u + 6) (4*s + 4*t + 6*u + 11) (by omega) false h118 e h46 h48 h111
          have h120 : χ (2*s + 2*t + 2*u + 5) = false := ff_of fun e => H (s + t + 2) (3*s + 3*t + 4*u + 9) (2) (2*s + 2*t + 2*u + 5) (3*s + 3*t + 4*u + 9) (by omega) true i1 h119 h110 e h119
          have h121 : χ (s + t + 4*u + 3) = true := tt_of fun e => H (s + t + 4*u + 3) (2*s + 2*t + 2*u + 5) (1) (s + t + 4*u + 3) (2*s + 2*t + 6*u + 6) (by omega) false e h120 i2 e h116
          have h122 : χ (3*s + 3*t + 6*u + 7) = false := ff_of fun e => H (s + t + 2) (3*s + 3*t + 6*u + 7) (s + t + 2) (s + t + 4*u + 3) (3*s + 3*t + 6*u + 7) (by omega) true i1 e i1 h121 e
          have h123 : χ (4*s + 4*t + 8*u + 12) = false := ff_of fun e => H (s + t + 2) (4*s + 4*t + 8*u + 12) (s + t + 4*u + 3) (2*s + 2*t + 2*u + 7) (4*s + 4*t + 8*u + 12) (by omega) true i1 e h121 h3 e
          exact H (s + t + 2*u + 3) (4*s + 4*t + 6*u + 11) (3) (3*s + 3*t + 6*u + 7) (4*s + 4*t + 8*u + 12) (by omega) false h46 h111 h4 h122 h123
        · have h124 : χ (3*s + 3*t + 4*u + 9) = true := tt_of fun e => H (t + 3) (4*s + 3*t + 4*u + 8) (1) (2*s + 2*t + 2*u + 6) (3*s + 3*t + 4*u + 9) (by omega) false h6 h117 i2 h48 e
          have h125 : χ (2*s + 2*t + 2*u + 5) = false := ff_of fun e => H (s + t + 2) (3*s + 3*t + 4*u + 9) (2) (2*s + 2*t + 2*u + 5) (3*s + 3*t + 4*u + 9) (by omega) true i1 h124 h110 e h124
          have h126 : χ (s + t + 4*u + 3) = true := tt_of fun e => H (s + t + 4*u + 3) (2*s + 2*t + 2*u + 5) (1) (s + t + 4*u + 3) (2*s + 2*t + 6*u + 6) (by omega) false e h125 i2 e h116
          have h127 : χ (3*s + 3*t + 6*u + 7) = false := ff_of fun e => H (s + t + 2) (3*s + 3*t + 6*u + 7) (s + t + 2) (s + t + 4*u + 3) (3*s + 3*t + 6*u + 7) (by omega) true i1 e i1 h126 e
          have h128 : χ (4*s + 4*t + 8*u + 12) = false := ff_of fun e => H (s + t + 2) (4*s + 4*t + 8*u + 12) (s + t + 4*u + 3) (2*s + 2*t + 2*u + 7) (4*s + 4*t + 8*u + 12) (by omega) true i1 e h126 h3 e
          exact H (s + t + 2*u + 3) (4*s + 4*t + 6*u + 11) (3) (3*s + 3*t + 6*u + 7) (4*s + 4*t + 8*u + 12) (by omega) false h46 h111 h4 h127 h128
  · rcases Bool.eq_false_or_eq_true (χ (3*s + 3*t + 6*u + 8)) with h129 | h129
    · have h130 : χ (s + t + 4*u + 4) = false := ff_of fun e => H (s + t + 2) (3*s + 3*t + 6*u + 8) (s + t + 2) (s + t + 4*u + 4) (3*s + 3*t + 6*u + 8) (by omega) true i1 h129 i1 e h129
      have h131 : χ (s + t + 2*u + 3) = false := ff_of fun e => H (s + t + 2) (3*s + 3*t + 6*u + 8) (s + t + 2*u + 3) (s + t + 2*u + 3) (3*s + 3*t + 6*u + 8) (by omega) true i1 h129 e e h129
      have h132 : χ (u + 1) = true := tt_of fun e => H (s + t + 2*u + 3) (s + t + 2*u + 3) (u + 1) (u + 1) (s + t + 4*u + 4) (by omega) false h131 h131 e e h130
      have h133 : χ (2*s + 2*t + 3*u + 5) = false := ff_of fun e => H (s + t + 2) (2*s + 2*t + 3*u + 5) (u + 1) (s + t + 2) (2*s + 2*t + 3*u + 5) (by omega) true i1 e h132 i1 e
      rcases Bool.eq_false_or_eq_true (χ (s + t + u + 2)) with h134 | h134
      · have h135 : χ (3*s + 3*t + 4*u + 6) = false := ff_of fun e => H (s + t + 2) (3*s + 3*t + 4*u + 6) (s + t + u + 2) (s + t + u + 2) (3*s + 3*t + 4*u + 6) (by omega) true i1 e h134 h134 e
        have h136 : χ (s + t + 3*u + 4) = false := ff_of fun e => H (s + t + 2) (3*s + 3*t + 6*u + 8) (s + t + u + 2) (s + t + 3*u + 4) (3*s + 3*t + 6*u + 8) (by omega) true i1 h129 h134 e h129
        rcases Bool.eq_false_or_eq_true (χ (s + t + 2*u + 2)) with h137 | h137
        · have h138 : χ (3*s + 2*t + 4*u + 6) = false := ff_of fun e => H (s + t + 2) (3*s + 2*t + 4*u + 6) (s + 2) (s + t + 2*u + 2) (3*s + 2*t + 4*u + 6) (by omega) true i1 e i0 h137 e
          have h139 : χ (3*s + 3*t + 4*u + 7) = true := tt_of fun e => H (s + 1) (3*s + 3*t + 4*u + 7) (s + 1) (s + t + 2*u + 3) (3*s + 2*t + 4*u + 6) (by omega) false i3 e i3 h131 h138
          have h140 : χ (2*s + 2*t + u + 4) = false := ff_of fun e => H (s + t + 2) (3*s + 3*t + 4*u + 7) (u + 1) (2*s + 2*t + u + 4) (3*s + 3*t + 4*u + 7) (by omega) true i1 h139 h132 e h139
          rcases Bool.eq_false_or_eq_true (χ (4*s + 4*t + 4*u + 9)) with h141 | h141
          · have h142 : χ (2*s + 2*t + u + 5) = false := ff_of fun e => H (s + t + 2) (4*s + 4*t + 4*u + 9) (s + t + u + 2) (2*s + 2*t + u + 5) (4*s + 4*t + 4*u + 9) (by omega) true i1 h141 h134 e h141
            have h143 : χ (4*s + 4*t + 6*u + 11) = true := tt_of fun e => H (2*s + 2*t + 2*u + 7) (3*s + 3*t + 4*u + 6) (s + t + 3*u + 4) (2*s + 2*t + u + 5) (4*s + 4*t + 6*u + 11) (by omega) false h3 h135 h136 h142 e
            have h144 : χ (2*s + 2*t + 4*u + 7) = false := ff_of fun e => H (s + t + 2) (4*s + 4*t + 6*u + 11) (s + t + 2) (2*s + 2*t + 4*u + 7) (4*s + 4*t + 6*u + 11) (by omega) true i1 h143 i1 e h143
            have h145 : χ (2) = false := ff_of fun e => H (s + t + 2) (4*s + 4*t + 6*u + 11) (2) (3*s + 3*t + 4*u + 7) (4*s + 4*t + 6*u + 11) (by omega) true i1 h143 e h139 h143
            exact H (s + t + 3*u + 4) (2*s + 2*t + u + 5) (2) (s + t + 2*u + 3) (2*s + 2*t + 4*u + 7) (by omega) false h136 h142 h145 h131 h144
          · have h146 : χ (2*s + 2*t + 2*u + 5) = true := tt_of fun e => H (2*s + 2*t + 2*u + 5) (3*s + 3*t + 2*u + 6) (1) (3*s + 3*t + 2*u + 6) (4*s + 4*t + 4*u + 9) (by omega) false e h2 i2 h2 h141
            have h147 : χ (4*s + 4*t + 6*u + 10) = true := tt_of fun e => H (s + t + 2*u + 3) (4*s + 4*t + 4*u + 9) (s + t + 3*u + 4) (2*s + 2*t + u + 4) (4*s + 4*t + 6*u + 10) (by omega) false h131 h141 h136 h140 e
            have h148 : χ (2*s + 2*t + 2*u + 6) = false := ff_of fun e => H (2*s + 2*t + 2*u + 5) (3*s + 3*t + 4*u + 7) (s + t + 2*u + 2) (2*s + 2*t + 2*u + 6) (4*s + 4*t + 6*u + 10) (by omega) true h146 h139 h137 e h147
            have h149 : χ (4*s + 4*t + 6*u + 11) = true := tt_of fun e => H (2*s + 2*t + 2*u + 7) (3*s + 3*t + 4*u + 6) (s + t + 2*u + 3) (2*s + 2*t + 2*u + 6) (4*s + 4*t + 6*u + 11) (by omega) false h3 h135 h131 h148 e
            have h150 : χ (2*s + 2*t + 4*u + 7) = false := ff_of fun e => H (s + t + 2) (4*s + 4*t + 6*u + 11) (s + t + 2) (2*s + 2*t + 4*u + 7) (4*s + 4*t + 6*u + 11) (by omega) true i1 h149 i1 e h149
            have h151 : χ (2) = false := ff_of fun e => H (s + t + 2) (4*s + 4*t + 6*u + 11) (2) (3*s + 3*t + 4*u + 7) (4*s + 4*t + 6*u + 11) (by omega) true i1 h149 e h139 h149
            exact H (s + t + 2*u + 3) (2*s + 2*t + 2*u + 6) (2) (s + t + 2*u + 3) (2*s + 2*t + 4*u + 7) (by omega) false h131 h148 h151 h131 h150
        · have h152 : χ (4*s + 4*t + 6*u + 11) = true := tt_of fun e => H (2*s + 2*t + 2*u + 7) (3*s + 3*t + 4*u + 6) (s + t + 2*u + 2) (2*s + 2*t + 2*u + 7) (4*s + 4*t + 6*u + 11) (by omega) false h3 h135 h137 h3 e
          have h153 : χ (3*s + 3*t + 6*u + 7) = true := tt_of fun e => H (s + t + 2*u + 3) (3*s + 3*t + 4*u + 6) (s + t + 2*u + 2) (s + t + 2*u + 3) (3*s + 3*t + 6*u + 7) (by omega) false h131 h135 h137 h131 e
          have h154 : χ (2*s + 2*t + 4*u + 7) = false := ff_of fun e => H (s + t + 2) (4*s + 4*t + 6*u + 11) (s + t + 2) (2*s + 2*t + 4*u + 7) (4*s + 4*t + 6*u + 11) (by omega) true i1 h152 i1 e h152
          have h155 : χ (3) = true := tt_of fun e => H (3) (3*s + 3*t + 4*u + 6) (3) (s + t + 2*u + 2) (2*s + 2*t + 4*u + 7) (by omega) false e h135 e h137 h154
          have h156 : χ (2) = true := tt_of fun e => H (s + t + 2*u + 2) (2*s + 2*t + 2*u + 7) (2) (s + t + 2*u + 3) (2*s + 2*t + 4*u + 7) (by omega) false h137 h3 e h131 h154
          have h157 : χ (4*s + 4*t + 8*u + 12) = false := ff_of fun e => H (s + t + 2) (4*s + 4*t + 8*u + 12) (3) (3*s + 3*t + 6*u + 7) (4*s + 4*t + 8*u + 12) (by omega) true i1 e h155 h153 e
          have h158 : χ (3*s + 3*t + 4*u + 7) = false := ff_of fun e => H (s + t + 2) (4*s + 4*t + 6*u + 11) (2) (3*s + 3*t + 4*u + 7) (4*s + 4*t + 6*u + 11) (by omega) true i1 h152 h156 e h152
          exact H (2*s + 2*t + 4*u + 7) (3*s + 3*t + 4*u + 7) (s + t + 2*u + 3) (2*s + 2*t + 4*u + 7) (4*s + 4*t + 8*u + 12) (by omega) false h154 h158 h131 h154 h157
      · have h159 : χ (2*s + 2*t + 2*u + 5) = true := tt_of fun e => H (s + t + u + 2) (2*s + 2*t + 2*u + 5) (1) (s + t + u + 2) (2*s + 2*t + 3*u + 5) (by omega) false h134 e i2 h134 h133
        have h160 : χ (2*s + 2*t + u + 4) = true := tt_of fun e => H (s + t + 2*u + 3) (2*s + 2*t + u + 4) (1) (s + t + u + 2) (2*s + 2*t + 3*u + 5) (by omega) false h131 e i2 h134 h133
        have h161 : χ (4*s + 4*t + 4*u + 9) = false := ff_of fun e => H (s + t + 2) (4*s + 4*t + 4*u + 9) (s + t + 2) (2*s + 2*t + 2*u + 5) (4*s + 4*t + 4*u + 9) (by omega) true i1 e i1 h159 e
        have h162 : χ (3*s + 3*t + 4*u + 7) = false := ff_of fun e => H (s + t + 2) (3*s + 3*t + 4*u + 7) (u + 1) (2*s + 2*t + u + 4) (3*s + 3*t + 4*u + 7) (by omega) true i1 e h132 h160 e
        have h163 : χ (4*s + 4*t + 6*u + 10) = true := tt_of fun e => H (s + t + 2*u + 3) (4*s + 4*t + 4*u + 9) (1) (3*s + 3*t + 4*u + 7) (4*s + 4*t + 6*u + 10) (by omega) false h131 h161 i2 h162 e
        have h164 : χ (3*s + 2*t + 4*u + 6) = true := tt_of fun e => H (s + 1) (3*s + 3*t + 4*u + 7) (s + 1) (s + t + 2*u + 3) (3*s + 2*t + 4*u + 6) (by omega) false i3 h162 i3 h131 e
        have h165 : χ (s + t + 2*u + 2) = false := ff_of fun e => H (s + t + 2) (3*s + 2*t + 4*u + 6) (s + 2) (s + t + 2*u + 2) (3*s + 2*t + 4*u + 6) (by omega) true i1 h164 i0 e h164
        have h166 : χ (3*s + 3*t + 4*u + 6) = true := tt_of fun e => H (s + t + 2*u + 2) (3*s + 3*t + 2*u + 6) (s + t + u + 2) (s + t + u + 2) (3*s + 3*t + 4*u + 6) (by omega) false h165 h2 h134 h134 e
        have h167 : χ (2) = false := ff_of fun e => H (s + t + 2) (4*s + 4*t + 6*u + 10) (2) (3*s + 3*t + 4*u + 6) (4*s + 4*t + 6*u + 10) (by omega) true i1 h163 e h166 h163
        have h168 : χ (2*s + 2*t + 4*u + 7) = true := tt_of fun e => H (2) (3*s + 3*t + 4*u + 7) (2) (s + t + 2*u + 3) (2*s + 2*t + 4*u + 7) (by omega) false h167 h162 h167 h131 e
        have h169 : χ (4*s + 4*t + 6*u + 11) = false := ff_of fun e => H (s + t + 2) (4*s + 4*t + 6*u + 11) (s + t + 2) (2*s + 2*t + 4*u + 7) (4*s + 4*t + 6*u + 11) (by omega) true i1 e i1 h168 e
        have h170 : χ (2*s + 2*t + 2*u + 6) = true := tt_of fun e => H (2*s + 2*t + 2*u + 6) (3*s + 3*t + 4*u + 7) (s + t + 2*u + 3) (2*s + 2*t + 2*u + 6) (4*s + 4*t + 6*u + 11) (by omega) false e h162 h131 e h169
        have h171 : χ (4*s + 4*t + 4*u + 10) = true := tt_of fun e => H (s + t + 2*u + 3) (4*s + 4*t + 4*u + 10) (2) (3*s + 3*t + 4*u + 7) (4*s + 4*t + 6*u + 11) (by omega) false h131 e h167 h162 h169
        exact H (s + t + 2) (4*s + 4*t + 4*u + 10) (s + t + 2) (2*s + 2*t + 2*u + 6) (4*s + 4*t + 4*u + 10) (by omega) true i1 h171 i1 h170 h171
    · rcases Bool.eq_false_or_eq_true (χ (s + t + 2*u + 3)) with h172 | h172
      · have h173 : χ (3*s + 3*t + 4*u + 7) = false := ff_of fun e => H (s + t + 2) (3*s + 3*t + 4*u + 7) (s + t + 2) (s + t + 2*u + 3) (3*s + 3*t + 4*u + 7) (by omega) true i1 e i1 h172 e
        rcases Bool.eq_false_or_eq_true (χ (2*s + 2*t + 2*u + 6)) with h174 | h174
        · have h175 : χ (2) = false := ff_of fun e => H (s + t + 2) (2*s + 2*t + 2*u + 6) (2) (s + t + 2) (2*s + 2*t + 2*u + 6) (by omega) true i1 h174 e i1 h174
          have h176 : χ (4*s + 4*t + 4*u + 10) = false := ff_of fun e => H (s + t + 2) (4*s + 4*t + 4*u + 10) (s + t + 2) (2*s + 2*t + 2*u + 6) (4*s + 4*t + 4*u + 10) (by omega) true i1 e i1 h174 e
          have h177 : χ (4*s + 4*t + 6*u + 11) = false := ff_of fun e => H (s + t + 2) (4*s + 4*t + 6*u + 11) (s + t + 2*u + 3) (2*s + 2*t + 2*u + 6) (4*s + 4*t + 6*u + 11) (by omega) true i1 e h172 h174 e
          have h178 : χ (3*s + 3*t + 4*u + 6) = true := tt_of fun e => H (2*s + 2*t + 2*u + 7) (3*s + 3*t + 4*u + 6) (2) (3*s + 3*t + 4*u + 7) (4*s + 4*t + 6*u + 11) (by omega) false h3 e h175 h173 h177
          have h179 : χ (2*s + 2*t + 4*u + 7) = true := tt_of fun e => H (2*s + 2*t + 4*u + 7) (3*s + 3*t + 2*u + 6) (2) (3*s + 3*t + 4*u + 7) (4*s + 4*t + 6*u + 11) (by omega) false e h2 h175 h173 h177
          have h180 : χ (s + t + 2*u + 2) = false := ff_of fun e => H (s + t + 2) (3*s + 3*t + 4*u + 6) (s + t + 2) (s + t + 2*u + 2) (3*s + 3*t + 4*u + 6) (by omega) true i1 h178 i1 e h178
          have h181 : χ (4*s + 4*t + 8*u + 12) = false := ff_of fun e => H (s + t + 2) (4*s + 4*t + 8*u + 12) (s + t + 2*u + 3) (2*s + 2*t + 4*u + 7) (4*s + 4*t + 8*u + 12) (by omega) true i1 e h172 h179 e
          have h182 : χ (4*s + 4*t + 6*u + 10) = true := tt_of fun e => H (s + t + 2*u + 2) (4*s + 4*t + 4*u + 10) (1) (3*s + 3*t + 4*u + 7) (4*s + 4*t + 6*u + 10) (by omega) false h180 h176 i2 h173 e
          have h183 : χ (s + t + 4*u + 4) = true := tt_of fun e => H (s + t + 4*u + 4) (4*s + 4*t + 4*u + 10) (2) (3*s + 3*t + 6*u + 8) (4*s + 4*t + 8*u + 12) (by omega) false e h176 h175 h129 h181
          have h184 : χ (2*s + 2*t + 2*u + 5) = false := ff_of fun e => H (s + t + 2) (4*s + 4*t + 6*u + 10) (s + t + 2*u + 3) (2*s + 2*t + 2*u + 5) (4*s + 4*t + 6*u + 10) (by omega) true i1 h182 h172 e h182
          have h185 : χ (u + 1) = false := ff_of fun e => H (s + t + 2) (s + t + 4*u + 4) (u + 1) (u + 1) (s + t + 4*u + 4) (by omega) true i1 h183 e e h183
          have h186 : χ (s + t + 3*u + 4) = true := tt_of fun e => H (u + 1) (2*s + 2*t + 2*u + 5) (1) (u + 1) (s + t + 3*u + 4) (by omega) false h185 h184 i2 h185 e
          have h187 : χ (2*s + 2*t + 2*u + 4) = true := tt_of fun e => H (2*s + 2*t + 2*u + 4) (2*s + 2*t + 2*u + 5) (1) (2*s + 2*t + 2*u + 4) (3*s + 3*t + 4*u + 7) (by omega) false e h184 i2 e h173
          have h188 : χ (2*s + 2*t + u + 4) = false := ff_of fun e => H (s + t + 2) (4*s + 4*t + 6*u + 10) (s + t + 3*u + 4) (2*s + 2*t + u + 4) (4*s + 4*t + 6*u + 10) (by omega) true i1 h182 h186 e h182
          have h189 : χ (4*s + 4*t + 4*u + 8) = false := ff_of fun e => H (s + t + 2) (4*s + 4*t + 4*u + 8) (s + t + 2) (2*s + 2*t + 2*u + 4) (4*s + 4*t + 4*u + 8) (by omega) true i1 e i1 h187 e
          exact H (1) (4*s + 4*t + 4*u + 8) (u + 1) (2*s + 2*t + u + 4) (3*s + 3*t + 4*u + 7) (by omega) false i2 h189 h185 h188 h173
        · rcases Bool.eq_false_or_eq_true (χ (3*s + 3*t + 4*u + 6)) with h190 | h190
          · have h191 : χ (s + t + 2*u + 2) = false := ff_of fun e => H (s + t + 2) (3*s + 3*t + 4*u + 6) (s + t + 2) (s + t + 2*u + 2) (3*s + 3*t + 4*u + 6) (by omega) true i1 h190 i1 e h190
            have h192 : χ (4*s + 4*t + 6*u + 11) = true := tt_of fun e => H (2*s + 2*t + 2*u + 6) (3*s + 3*t + 4*u + 7) (s + t + 2*u + 2) (2*s + 2*t + 2*u + 7) (4*s + 4*t + 6*u + 11) (by omega) false h174 h173 h191 h3 e
            have h193 : χ (2*s + 2*t + 4*u + 7) = false := ff_of fun e => H (s + t + 2) (4*s + 4*t + 6*u + 11) (s + t + 2) (2*s + 2*t + 4*u + 7) (4*s + 4*t + 6*u + 11) (by omega) true i1 h192 i1 e h192
            have h194 : χ (3) = false := ff_of fun e => H (s + t + 2) (4*s + 4*t + 6*u + 11) (3) (3*s + 3*t + 4*u + 6) (4*s + 4*t + 6*u + 11) (by omega) true i1 h192 e h190 h192
            exact H (s + t + 2*u + 2) (2*s + 2*t + 2*u + 7) (3) (s + t + 2*u + 2) (2*s + 2*t + 4*u + 7) (by omega) false h191 h3 h194 h191 h193
          · have h195 : χ (4*s + 4*t + 6*u + 10) = true := tt_of fun e => H (2*s + 2*t + 2*u + 6) (3*s + 3*t + 4*u + 6) (1) (3*s + 3*t + 4*u + 7) (4*s + 4*t + 6*u + 10) (by omega) false h174 h190 i2 h173 e
            have h196 : χ (2*s + 2*t + 2*u + 5) = false := ff_of fun e => H (s + t + 2) (4*s + 4*t + 6*u + 10) (s + t + 2*u + 3) (2*s + 2*t + 2*u + 5) (4*s + 4*t + 6*u + 10) (by omega) true i1 h195 h172 e h195
            have h197 : χ (3*s + 3*t + 4*u + 9) = true := tt_of fun e => H (2*s + 2*t + 2*u + 5) (2*s + 2*t + 2*u + 6) (1) (2*s + 2*t + 2*u + 6) (3*s + 3*t + 4*u + 9) (by omega) false h196 h174 i2 h174 e
            have h198 : χ (2*s + 2*t + 2*u + 4) = true := tt_of fun e => H (2*s + 2*t + 2*u + 4) (2*s + 2*t + 2*u + 5) (1) (2*s + 2*t + 2*u + 4) (3*s + 3*t + 4*u + 7) (by omega) false e h196 i2 e h173
            have h199 : χ (3) = false := ff_of fun e => H (s + t + 2) (3*s + 3*t + 4*u + 9) (3) (2*s + 2*t + 2*u + 4) (3*s + 3*t + 4*u + 9) (by omega) true i1 h197 e h198 h197
            have h200 : χ (4*s + 4*t + 4*u + 8) = false := ff_of fun e => H (s + t + 2) (4*s + 4*t + 4*u + 8) (s + t + 2) (2*s + 2*t + 2*u + 4) (4*s + 4*t + 4*u + 8) (by omega) true i1 e i1 h198 e
            have h201 : χ (4*s + 4*t + 6*u + 11) = true := tt_of fun e => H (2*s + 2*t + 2*u + 7) (3*s + 3*t + 4*u + 6) (3) (3*s + 3*t + 4*u + 6) (4*s + 4*t + 6*u + 11) (by omega) false h3 h190 h199 h190 e
            have h202 : χ (4*s + 4*t + 4*u + 11) = true := tt_of fun e => H (2*s + 2*t + 2*u + 7) (3*s + 3*t + 2*u + 6) (3) (3*s + 3*t + 2*u + 6) (4*s + 4*t + 4*u + 11) (by omega) false h3 h2 h199 h2 e
            have h203 : χ (2*s + 2*t + 4*u + 7) = false := ff_of fun e => H (s + t + 2) (4*s + 4*t + 6*u + 11) (s + t + 2) (2*s + 2*t + 4*u + 7) (4*s + 4*t + 6*u + 11) (by omega) true i1 h201 i1 e h201
            have h204 : χ (s + t + 2*u + 2) = true := tt_of fun e => H (3) (3*s + 3*t + 4*u + 6) (3) (s + t + 2*u + 2) (2*s + 2*t + 4*u + 7) (by omega) false h199 h190 h199 e h203
            rcases Bool.eq_false_or_eq_true (χ (u + 1)) with h205 | h205
            · have h206 : χ (2*s + 2*t + 3*u + 5) = false := ff_of fun e => H (s + t + 2) (2*s + 2*t + 3*u + 5) (u + 1) (s + t + 2) (2*s + 2*t + 3*u + 5) (by omega) true i1 e h205 i1 e
              have h207 : χ (s + t + 4*u + 4) = false := ff_of fun e => H (s + t + 2) (s + t + 4*u + 4) (u + 1) (u + 1) (s + t + 4*u + 4) (by omega) true i1 e h205 h205 e
              have h208 : χ (2*s + 2*t + 5*u + 6) = false := ff_of fun e => H (s + t + 2) (2*s + 2*t + 5*u + 6) (u + 1) (s + t + 2*u + 3) (2*s + 2*t + 5*u + 6) (by omega) true i1 e h205 h172 e
              have h209 : χ (s + t + u + 2) = true := tt_of fun e => H (s + t + u + 2) (2*s + 2*t + 2*u + 5) (1) (s + t + u + 2) (2*s + 2*t + 3*u + 5) (by omega) false e h196 i2 e h206
              have h210 : χ (s + t + 3*u + 3) = true := tt_of fun e => H (s + t + 3*u + 3) (2*s + 2*t + 2*u + 5) (1) (s + t + 3*u + 3) (2*s + 2*t + 5*u + 6) (by omega) false e h196 i2 e h208
              have h211 : χ (2*s + 2*t + 6*u + 6) = false := ff_of fun e => H (s + t + 2) (2*s + 2*t + 6*u + 6) (u + 1) (s + t + 3*u + 3) (2*s + 2*t + 6*u + 6) (by omega) true i1 e h205 h210 e
              rcases Bool.eq_false_or_eq_true (χ (2)) with h212 | h212
              · have h213 : χ (3*s + 3*t + 2*u + 7) = false := ff_of fun e => H (s + t + 2) (4*s + 4*t + 4*u + 11) (2) (3*s + 3*t + 2*u + 7) (4*s + 4*t + 4*u + 11) (by omega) true i1 h202 h212 e h202
                have h214 : χ (t + 3) = true := tt_of fun e => H (1) (3*s + 3*t + 2*u + 7) (t + 3) (s + 1) (2*s + 2*t + 2*u + 6) (by omega) false i2 h213 e i3 h174
                have h215 : χ (s + 2*t + 3*u + 6) = false := ff_of fun e => H (s + t + 2) (s + 2*t + 3*u + 6) (u + 1) (t + 3) (s + 2*t + 3*u + 6) (by omega) true i1 e h205 h214 e
                have h216 : χ (2*s + 3*t + 3*u + 7) = false := ff_of fun e => H (s + t + 2) (2*s + 3*t + 3*u + 7) (t + 3) (s + t + u + 2) (2*s + 3*t + 3*u + 7) (by omega) true i1 e h214 h209 e
                have h217 : χ (t + u + 3) = true := tt_of fun e => H (1) (2*s + 3*t + 3*u + 7) (1) (t + u + 3) (s + 2*t + 3*u + 6) (by omega) false i2 h216 i2 e h215
                have h218 : χ (2*s + 3*t + 5*u + 7) = false := ff_of fun e => H (s + t + 2) (2*s + 3*t + 5*u + 7) (t + u + 3) (s + t + 2*u + 2) (2*s + 3*t + 5*u + 7) (by omega) true i1 e h217 h204 e
                have h219 : χ (s + 2*t + 3*u + 4) = true := tt_of fun e => H (s + 2*t + 3*u + 4) (2*s + 2*t + 2*u + 5) (1) (s + 2*t + 3*u + 4) (2*s + 3*t + 5*u + 7) (by omega) false e h196 i2 e h218
                have h220 : χ (t + 1) = false := ff_of fun e => H (s + t + 2) (s + 2*t + 3*u + 4) (u + 1) (t + 1) (s + 2*t + 3*u + 4) (by omega) true i1 h219 h205 e h219
                have h221 : χ (2*s + 3*t + 6*u + 7) = false := ff_of fun e => H (s + t + 2) (2*s + 3*t + 6*u + 7) (u + 1) (s + 2*t + 3*u + 4) (2*s + 3*t + 6*u + 7) (by omega) true i1 e h205 h219 e
                exact H (t + 1) (3*s + 3*t + 6*u + 8) (t + 1) (s + t + 4*u + 4) (2*s + 3*t + 6*u + 7) (by omega) false h220 h129 h220 h207 h221
              · have h222 : χ (s + t + 4*u + 2) = true := tt_of fun e => H (s + t + 4*u + 2) (2*s + 2*t + 2*u + 6) (2) (s + t + 4*u + 2) (2*s + 2*t + 6*u + 6) (by omega) false e h174 h212 e h211
                have h223 : χ (t + 3) = true := tt_of fun e => H (2) (3*s + 3*t + 2*u + 6) (t + 3) (s + 1) (2*s + 2*t + 2*u + 6) (by omega) false h212 h2 e i3 h174
                have h224 : χ (2*s + 3*t + 6*u + 7) = false := ff_of fun e => H (s + t + 2) (2*s + 3*t + 6*u + 7) (t + 3) (s + t + 4*u + 2) (2*s + 3*t + 6*u + 7) (by omega) true i1 e h223 h222 e
                have h225 : χ (s + 2*t + 3*u + 6) = false := ff_of fun e => H (s + t + 2) (s + 2*t + 3*u + 6) (u + 1) (t + 3) (s + 2*t + 3*u + 6) (by omega) true i1 e h205 h223 e
                have h226 : χ (2*s + 3*t + 3*u + 7) = false := ff_of fun e => H (s + t + 2) (2*s + 3*t + 3*u + 7) (t + 3) (s + t + u + 2) (2*s + 3*t + 3*u + 7) (by omega) true i1 e h223 h209 e
                have h227 : χ (t + 1) = true := tt_of fun e => H (t + 1) (3*s + 3*t + 6*u + 8) (t + 1) (s + t + 4*u + 4) (2*s + 3*t + 6*u + 7) (by omega) false e h129 e h207 h224
                have h228 : χ (t + u + 3) = true := tt_of fun e => H (1) (2*s + 3*t + 3*u + 7) (1) (t + u + 3) (s + 2*t + 3*u + 6) (by omega) false i2 h226 i2 e h225
                have h229 : χ (s + 2*t + 3*u + 4) = false := ff_of fun e => H (s + t + 2) (s + 2*t + 3*u + 4) (u + 1) (t + 1) (s + 2*t + 3*u + 4) (by omega) true i1 e h205 h227 e
                have h230 : χ (2*s + 3*t + 5*u + 7) = false := ff_of fun e => H (s + t + 2) (2*s + 3*t + 5*u + 7) (t + u + 3) (s + t + 2*u + 2) (2*s + 3*t + 5*u + 7) (by omega) true i1 e h228 h204 e
                exact H (s + 2*t + 3*u + 4) (2*s + 2*t + 2*u + 5) (1) (s + 2*t + 3*u + 4) (2*s + 3*t + 5*u + 7) (by omega) false h229 h196 i2 h229 h230
            · have h231 : χ (s + t + 3*u + 4) = true := tt_of fun e => H (u + 1) (2*s + 2*t + 2*u + 5) (1) (u + 1) (s + t + 3*u + 4) (by omega) false h205 h196 i2 h205 e
              have h232 : χ (2*s + 2*t + u + 4) = true := tt_of fun e => H (1) (4*s + 4*t + 4*u + 8) (u + 1) (2*s + 2*t + u + 4) (3*s + 3*t + 4*u + 7) (by omega) false i2 h200 h205 e h173
              exact H (s + t + 2) (4*s + 4*t + 6*u + 10) (s + t + 3*u + 4) (2*s + 2*t + u + 4) (4*s + 4*t + 6*u + 10) (by omega) true i1 h195 h231 h232 h195
      · have h233 : χ (3*s + 3*t + 4*u + 7) = true := tt_of fun e => H (s + t + 2*u + 3) (3*s + 3*t + 4*u + 7) (s + t + 2*u + 3) (s + t + 2*u + 3) (3*s + 3*t + 6*u + 8) (by omega) false h172 e h172 h172 h129
        have h234 : χ (2*s + 2*t + 3*u + 5) = true := tt_of fun e => H (2*s + 2*t + 3*u + 5) (2*s + 2*t + 3*u + 5) (s + t + 2*u + 3) (s + t + 2*u + 3) (3*s + 3*t + 6*u + 8) (by omega) false e e h172 h172 h129
        have h235 : χ (s + t + 4*u + 4) = true := tt_of fun e => H (s + t + 4*u + 4) (3*s + 3*t + 2*u + 6) (s + t + 2*u + 3) (s + t + 2*u + 3) (3*s + 3*t + 6*u + 8) (by omega) false e h2 h172 h172 h129
        rcases Bool.eq_false_or_eq_true (χ (4*s + 4*t + 6*u + 8)) with h236 | h236
        · have h237 : χ (2*s + 2*t + 4*u + 4) = false := ff_of fun e => H (s + t + 2) (4*s + 4*t + 6*u + 8) (s + t + 2) (2*s + 2*t + 4*u + 4) (4*s + 4*t + 6*u + 8) (by omega) true i1 h236 i1 e h236
          have h238 : χ (2*s + 2*t + 2*u + 6) = true := tt_of fun e => H (2*s + 2*t + 2*u + 6) (2*s + 2*t + 4*u + 4) (s + t + 2*u + 3) (s + t + 2*u + 3) (3*s + 3*t + 6*u + 8) (by omega) false e h237 h172 h172 h129
          have h239 : χ (2) = false := ff_of fun e => H (s + t + 2) (2*s + 2*t + 2*u + 6) (2) (s + t + 2) (2*s + 2*t + 2*u + 6) (by omega) true i1 h238 e i1 h238
          have h240 : χ (4*s + 4*t + 8*u + 12) = false := ff_of fun e => H (s + t + 2) (4*s + 4*t + 8*u + 12) (s + t + 4*u + 4) (2*s + 2*t + 2*u + 6) (4*s + 4*t + 8*u + 12) (by omega) true i1 e h235 h238 e
          have h241 : χ (4*s + 4*t + 6*u + 11) = true := tt_of fun e => H (s + t + 2*u + 3) (4*s + 4*t + 6*u + 11) (2) (3*s + 3*t + 6*u + 8) (4*s + 4*t + 8*u + 12) (by omega) false h172 e h239 h129 h240
          have h242 : χ (3*s + 3*t + 6*u + 7) = true := tt_of fun e => H (2*s + 2*t + 2*u + 7) (3*s + 3*t + 6*u + 7) (2) (3*s + 3*t + 6*u + 8) (4*s + 4*t + 8*u + 12) (by omega) false h3 e h239 h129 h240
          have h243 : χ (2*s + 2*t + 4*u + 7) = false := ff_of fun e => H (s + t + 2) (4*s + 4*t + 6*u + 11) (s + t + 2) (2*s + 2*t + 4*u + 7) (4*s + 4*t + 6*u + 11) (by omega) true i1 h241 i1 e h241
          have h244 : χ (s + t + 4*u + 3) = false := ff_of fun e => H (s + t + 2) (3*s + 3*t + 6*u + 7) (s + t + 2) (s + t + 4*u + 3) (3*s + 3*t + 6*u + 7) (by omega) true i1 h242 i1 e h242
          have h245 : χ (s + t + 2*u + 2) = true := tt_of fun e => H (s + t + 2*u + 2) (2*s + 2*t + 2*u + 7) (2) (s + t + 2*u + 3) (2*s + 2*t + 4*u + 7) (by omega) false e h3 h239 h172 h243
          have h246 : χ (4*s + 4*t + 4*u + 11) = true := tt_of fun e => H (s + t + 4*u + 3) (4*s + 4*t + 4*u + 11) (s + t + 2*u + 3) (2*s + 2*t + 4*u + 7) (4*s + 4*t + 8*u + 12) (by omega) false h244 e h172 h243 h240
          have h247 : χ (3*s + 3*t + 4*u + 6) = false := ff_of fun e => H (s + t + 2) (3*s + 3*t + 4*u + 6) (s + t + 2) (s + t + 2*u + 2) (3*s + 3*t + 4*u + 6) (by omega) true i1 e i1 h245 e
          have h248 : χ (4*s + 4*t + 6*u + 10) = false := ff_of fun e => H (s + t + 2) (4*s + 4*t + 6*u + 10) (s + t + 2*u + 2) (2*s + 2*t + 2*u + 6) (4*s + 4*t + 6*u + 10) (by omega) true i1 e h245 h238 e
          have h249 : χ (2*s + 2*t + 7) = false := ff_of fun e => H (s + t + 2) (4*s + 4*t + 4*u + 11) (s + t + 2*u + 2) (2*s + 2*t + 7) (4*s + 4*t + 4*u + 11) (by omega) true i1 h246 h245 e h246
          have h250 : χ (2*s + 2*t + 2*u + 4) = false := ff_of fun e => H (s + t + 2) (4*s + 4*t + 6*u + 8) (s + t + 2*u + 2) (2*s + 2*t + 2*u + 4) (4*s + 4*t + 6*u + 8) (by omega) true i1 h236 h245 e h236
          have h251 : χ (3*s + 2*t + 4*u + 6) = false := ff_of fun e => H (s + t + 2) (3*s + 2*t + 4*u + 6) (s + 2) (s + t + 2*u + 2) (3*s + 2*t + 4*u + 6) (by omega) true i1 e i0 h245 e
          have h252 : χ (s + t + u + 2) = true := tt_of fun e => H (2*s + 2*t + 2*u + 4) (2*s + 2*t + 2*u + 4) (s + t + u + 2) (s + t + u + 2) (3*s + 3*t + 4*u + 6) (by omega) false h250 h250 e e h247
          have h253 : χ (4*s + 4*t + 4*u + 9) = true := tt_of fun e => H (s + t + 2*u + 3) (4*s + 4*t + 4*u + 9) (2) (3*s + 3*t + 4*u + 6) (4*s + 4*t + 6*u + 10) (by omega) false h172 e h239 h247 h248
          have h254 : χ (s + t + 4*u + 2) = true := tt_of fun e => H (s + t + 4*u + 2) (2*s + 2*t + 7) (2) (s + t + 2*u + 3) (2*s + 2*t + 4*u + 7) (by omega) false e h249 h239 h172 h243
          have h255 : χ (t + 3) = true := tt_of fun e => H (t + 3) (3*s + 2*t + 4*u + 6) (2) (s + t + 2*u + 3) (2*s + 2*t + 4*u + 7) (by omega) false e h251 h239 h172 h243
          have h256 : χ (2*s + 3*t + 3*u + 7) = false := ff_of fun e => H (s + t + 2) (2*s + 3*t + 3*u + 7) (t + 3) (s + t + u + 2) (2*s + 3*t + 3*u + 7) (by omega) true i1 e h255 h252 e
          have h257 : χ (2*s + 2*t + u + 5) = false := ff_of fun e => H (s + t + 2) (4*s + 4*t + 4*u + 9) (s + t + u + 2) (2*s + 2*t + u + 5) (4*s + 4*t + 4*u + 9) (by omega) true i1 h253 h252 e h253
          have h258 : χ (s + t + 3*u + 3) = false := ff_of fun e => H (s + t + 2) (3*s + 3*t + 6*u + 7) (s + t + u + 2) (s + t + 3*u + 3) (3*s + 3*t + 6*u + 7) (by omega) true i1 h242 h252 e h242
          have h259 : χ (2*s + 3*t + 6*u + 7) = false := ff_of fun e => H (s + t + 2) (2*s + 3*t + 6*u + 7) (t + 3) (s + t + 4*u + 2) (2*s + 3*t + 6*u + 7) (by omega) true i1 e h255 h254 e
          have h260 : χ (s + u + 2) = true := tt_of fun e => H (s + u + 2) (2*s + 3*t + 3*u + 7) (2) (s + t + 2*u + 3) (2*s + 2*t + 4*u + 7) (by omega) false e h256 h239 h172 h243
          have h261 : χ (2*s + 2*t + 5*u + 6) = true := tt_of fun e => H (s + t + 4*u + 3) (2*s + 2*t + u + 5) (1) (s + t + 3*u + 3) (2*s + 2*t + 5*u + 6) (by omega) false h244 h257 i2 h258 e
          have h262 : χ (t + 2*u + 2) = false := ff_of fun e => H (s + t + 2) (2*s + 2*t + 5*u + 6) (t + 2*u + 2) (s + u + 2) (2*s + 2*t + 5*u + 6) (by omega) true i1 h261 e h260 h261
          have h263 : χ (t + 1) = false := ff_of fun e => H (s + t + 2) (2*s + 2*t + 3*u + 5) (t + 1) (s + u + 2) (2*s + 2*t + 3*u + 5) (by omega) true i1 h234 e h260 h234
          exact H (t + 1) (3*s + 3*t + 6*u + 8) (t + 2*u + 2) (s + t + 2*u + 3) (2*s + 3*t + 6*u + 7) (by omega) false h263 h129 h262 h172 h259
        · have h264 : χ (2) = true := tt_of fun e => H (2) (4*s + 4*t + 6*u + 8) (s + t + 2*u + 3) (s + t + 2*u + 3) (3*s + 3*t + 6*u + 8) (by omega) false e h236 h172 h172 h129
          have h265 : χ (2*s + 2*t + 2*u + 6) = false := ff_of fun e => H (s + t + 2) (2*s + 2*t + 2*u + 6) (2) (s + t + 2) (2*s + 2*t + 2*u + 6) (by omega) true i1 e h264 i1 e
          have h266 : χ (4*s + 4*t + 6*u + 11) = false := ff_of fun e => H (s + t + 2) (4*s + 4*t + 6*u + 11) (2) (3*s + 3*t + 4*u + 7) (4*s + 4*t + 6*u + 11) (by omega) true i1 e h264 h233 e
          have h267 : χ (3*s + 3*t + 4*u + 6) = true := tt_of fun e => H (2*s + 2*t + 2*u + 7) (3*s + 3*t + 4*u + 6) (s + t + 2*u + 3) (2*s + 2*t + 2*u + 6) (4*s + 4*t + 6*u + 11) (by omega) false h3 e h172 h265 h266
          have h268 : χ (s + t + 2*u + 2) = false := ff_of fun e => H (s + t + 2) (3*s + 3*t + 4*u + 6) (s + t + 2) (s + t + 2*u + 2) (3*s + 3*t + 4*u + 6) (by omega) true i1 h267 i1 e h267
          have h269 : χ (4*s + 4*t + 4*u + 11) = true := tt_of fun e => H (s + t + 2*u + 2) (4*s + 4*t + 4*u + 11) (s + t + 2*u + 2) (2*s + 2*t + 2*u + 7) (4*s + 4*t + 6*u + 11) (by omega) false h268 e h268 h3 h266
          have h270 : χ (3*s + 3*t + 6*u + 7) = true := tt_of fun e => H (1) (4*s + 4*t + 6*u + 8) (s + t + 2*u + 2) (s + t + 2*u + 3) (3*s + 3*t + 6*u + 7) (by omega) false i2 h236 h268 h172 e
          have h271 : χ (3*s + 3*t + 2*u + 7) = false := ff_of fun e => H (s + t + 2) (4*s + 4*t + 4*u + 11) (2) (3*s + 3*t + 2*u + 7) (4*s + 4*t + 4*u + 11) (by omega) true i1 h269 h264 e h269
          have h272 : χ (s + t + 4*u + 3) = false := ff_of fun e => H (s + t + 2) (3*s + 3*t + 6*u + 7) (s + t + 2) (s + t + 4*u + 3) (3*s + 3*t + 6*u + 7) (by omega) true i1 h270 i1 e h270
          exact H (s + t + 4*u + 3) (3*s + 3*t + 2*u + 7) (s + t + 2*u + 3) (s + t + 2*u + 3) (3*s + 3*t + 6*u + 8) (by omega) false h272 h271 h172 h172 h129

private theorem cert_Q1 {χ : ℤ → Bool} (t : ℤ) (ht : 0 ≤ t)
    (H : Avoids χ (-(t + 2)) (t) (4*t + 6))
    (i0 : χ (1) = true)
    (i1 : χ (t + 2) = true) : False := by
  exact H (t + 2) (t + 2) (1) (1) (t + 2) (by omega) true i1 i1 i0 i0 i1

private theorem cert_Q2 {χ : ℤ → Bool} (s t : ℤ) (hs : 0 ≤ s) (ht : 0 ≤ t)
    (H : Avoids χ (-(s + t + 2)) (s + t) (4*s + 4*t + 6))
    (i0 : χ (s + 2) = true)
    (i1 : χ (s + t + 2) = true)
    (i2 : χ (1) = false)
    (i3 : χ (s + 1) = false) : False := by
  have h1 : χ (3*s + t + 4) = false := ff_of fun e => H (s + t + 2) (3*s + t + 4) (s + 2) (s + 2) (3*s + t + 4) (by omega) true i1 e i0 i0 e
  rcases Bool.eq_false_or_eq_true (χ (4*s + 2*t + 5)) with h2 | h2
  · have h3 : χ (2*s + 3) = false := ff_of fun e => H (s + t + 2) (4*s + 2*t + 5) (s + t + 2) (2*s + 3) (4*s + 2*t + 5) (by omega) true i1 h2 i1 e h2
    have h4 : χ (2*s + t + 3) = false := ff_of fun e => H (s + t + 2) (4*s + 2*t + 5) (s + 2) (2*s + t + 3) (4*s + 2*t + 5) (by omega) true i1 h2 i0 e h2
    exact H (2*s + t + 3) (2*s + t + 3) (1) (2*s + 3) (3*s + t + 4) (by omega) false h4 h4 i2 h3 h1
  · have h5 : χ (2*s + 2*t + 3) = true := tt_of fun e => H (2*s + 2*t + 3) (3*s + t + 4) (1) (3*s + t + 4) (4*s + 2*t + 5) (by omega) false e h1 i2 h1 h2
    have h6 : χ (4*s + 3*t + 6) = true := tt_of fun e => H (s + 1) (4*s + 3*t + 6) (1) (3*s + t + 4) (4*s + 2*t + 5) (by omega) false i3 e i2 h1 h2
    have h7 : χ (s + 3) = true := tt_of fun e => H (1) (4*s + 2*t + 5) (s + 1) (s + 3) (3*s + t + 4) (by omega) false i2 h2 i3 e h1
    exact H (s + t + 2) (4*s + 3*t + 6) (s + 3) (2*s + 2*t + 3) (4*s + 3*t + 6) (by omega) true i1 h6 h7 h5 h6

private theorem avoids_of_not {χ : ℤ → Bool} {c k : ℤ} {N : ℕ} (h : ¬ HasMonoSolution χ c k N) :
    Avoids χ c k N := by
  intro x₁ x₂ y₁ y₂ z hx b h₁ h₂ h₃ h₄ h₅
  obtain ⟨a₁, a₂, a₃, a₄, a₅, e₁, e₂⟩ := hx
  exact h ⟨x₁, x₂, y₁, y₂, z, a₁, a₂, a₃, a₄, a₅, e₁, e₂, by rw [h₁, h₅], by rw [h₂, h₅],
    by rw [h₃, h₅], by rw [h₄, h₅]⟩

/-- Swapping the two colours keeps avoidance. -/
private theorem avoids_not {χ : ℤ → Bool} {c k N : ℤ} (h : Avoids χ c k N) :
    Avoids (fun x => !χ x) c k N := by
  intro x₁ x₂ y₁ y₂ z hx b h₁ h₂ h₃ h₄ h₅
  exact h x₁ x₂ y₁ y₂ z hx (!b) (by simp [← h₁]) (by simp [← h₂]) (by simp [← h₃])
    (by simp [← h₄]) (by simp [← h₅])

/-- The least element of the colour class of a positive integer `m`. -/
private theorem exists_least (χ : ℤ → Bool) (m : ℤ) (hm : 1 ≤ m) (h : χ m = true) :
    ∃ a : ℤ, 1 ≤ a ∧ a ≤ m ∧ χ a = true ∧ ∀ x, 1 ≤ x → x < a → χ x = false := by
  classical
  have hex : ∃ n : ℕ, χ ((n : ℤ) + 1) = true :=
    ⟨(m - 1).toNat, by rw [show (((m - 1).toNat : ℤ) + 1) = m by omega]; exact h⟩
  refine ⟨(Nat.find hex : ℤ) + 1, by omega, ?_, Nat.find_spec hex, ?_⟩
  · have := Nat.find_min' hex (m := (m - 1).toNat)
      (by rw [show (((m - 1).toNat : ℤ) + 1) = m by omega]; exact h)
    omega
  · intro x h₁ h₂
    have := Nat.find_min hex (m := (x - 1).toNat) (by omega)
    rw [show (((x - 1).toNat : ℤ) + 1) = x by omega] at this
    simpa using this

/-- Upper bound for a negative shift `-m` with `1 ≤ m ≤ k`. -/
private theorem no_avoid_neg {χ : ℤ → Bool} {m k : ℤ} (hm : 1 ≤ m) (hk : m ≤ k)
    (hp : (k - m) % 2 = 0) (h : Avoids χ (-m) k (4 * k + 5)) (hc : χ m = true) : False := by
  obtain ⟨a, h₁, h₂, h₃, h₄⟩ := exists_least χ m hm hc
  obtain ⟨u, rfl⟩ : ∃ u, k = m + 2 * u := ⟨(k - m) / 2, by omega⟩
  obtain ⟨t, rfl⟩ : ∃ t, m = a + t := ⟨m - a, by omega⟩
  rcases eq_or_lt_of_le h₁ with rfl | h₅
  · refine cert_P1 (χ := χ) t u (by omega) (by omega) ?_ h₃ ?_
    · convert h using 1 <;> omega
    · rw [← hc]; congr 1; omega
  · obtain ⟨s, rfl⟩ : ∃ s, a = s + 2 := ⟨a - 2, by omega⟩
    refine cert_P2 (χ := χ) s t u (by omega) (by omega) (by omega) ?_ h₃ ?_
      (h₄ 1 (by omega) (by omega)) (h₄ (s + 1) (by omega) (by omega))
    · convert h using 1 <;> omega
    · rw [← hc]; congr 1; omega

/-- Upper bound at the endpoint `c = -k - 2`. -/
private theorem no_avoid_end {χ : ℤ → Bool} {k : ℤ} (hk : 0 ≤ k)
    (h : Avoids χ (-k - 2) k (4 * k + 6)) (hc : χ (k + 2) = true) : False := by
  obtain ⟨a, h₁, h₂, h₃, h₄⟩ := exists_least χ (k + 2) (by omega) hc
  rcases eq_or_lt_of_le h₁ with rfl | h₅
  · refine cert_Q1 (χ := χ) k hk ?_ h₃ hc
    convert h using 1; omega
  · obtain ⟨s, rfl⟩ : ∃ s, a = s + 2 := ⟨a - 2, by omega⟩
    obtain ⟨t, rfl⟩ : ∃ t, k = s + t := ⟨k - s, by omega⟩
    refine cert_Q2 (χ := χ) s t (by omega) (by omega) ?_ h₃ hc
      (h₄ 1 (by omega) (by omega)) (h₄ (s + 1) (by omega) (by omega))
    convert h using 1 <;> omega

/-- The colouring with one class `[k + 2, 3k + 3]`. -/
private def middle (k : ℤ) (x : ℤ) : Bool := decide (k + 2 ≤ x ∧ x ≤ 3 * k + 3)

private theorem middle_eq {k x z : ℤ} (h : middle k x = middle k z) :
    (k + 2 ≤ x ∧ x ≤ 3 * k + 3) ↔ (k + 2 ≤ z ∧ z ≤ 3 * k + 3) := by
  exact decide_eq_decide.mp h

private theorem lower {c k : ℤ} {N : ℕ} (hN : (N : ℤ) ≤ 4 * k + 4) :
    ¬ Forces c k N := by
  intro h
  obtain ⟨x₁, x₂, y₁, y₂, z, ⟨_, _⟩, ⟨_, _⟩, ⟨_, _⟩, ⟨_, _⟩, ⟨_, _⟩, _, _, _, _, e₃, e₄⟩ :=
    h (middle k)
  have h₃ := middle_eq e₃
  have h₄ := middle_eq e₄
  omega

private theorem lower_end {k : ℤ} {N : ℕ} (hk : 0 ≤ k) (hN : (N : ℤ) ≤ 4 * k + 5) :
    ¬ Forces (-k - 2) k N := by
  intro h
  obtain ⟨x₁, x₂, y₁, y₂, z, ⟨_, _⟩, ⟨_, _⟩, ⟨_, _⟩, ⟨_, _⟩, ⟨_, _⟩, _, _, e₁, e₂, e₃, e₄⟩ :=
    h (middle k)
  have h₁ := middle_eq e₁
  have h₂ := middle_eq e₂
  have h₃ := middle_eq e₃
  have h₄ := middle_eq e₄
  omega

/-- **Main theorem.** Let `k ≥ 0`, `-k ≤ c ≤ k` and `c ≡ k (mod 2)`. Then the two-colour Rado number
of `x₁ + x₂ + c = z`, `y₁ + y₂ + k = z` is exactly `4k + 5`: every two-colouring of `[1, 4k + 5]`
has a monochromatic solution, and no smaller `N` has this property. The range `-1 ≤ c ≤ k` is
Theorem 1.3 of arXiv:2612.38934; the range `-k ≤ c ≤ -2` is the extension. -/
theorem rado_common_sum (k : ℕ) (c : ℤ) (h₁ : -(k : ℤ) ≤ c) (h₂ : c ≤ k)
    (hp : Even ((k : ℤ) - c)) : IsLeast {N : ℕ | Forces c k N} (4 * k + 5) := by
  have hp' : ((k : ℤ) - c) % 2 = 0 := Int.even_iff.mp hp
  constructor
  · intro χ
    by_contra hn
    have h : Avoids χ c k (4 * k + 5) := by simpa using avoids_of_not hn
    rcases le_or_gt 0 c with h₀ | h₀
    · obtain ⟨d, hd⟩ : ∃ d, (k : ℤ) = c + 2 * d := ⟨((k : ℤ) - c) / 2, by omega⟩
      rw [hd] at h
      have h' : Avoids χ c (c + 2 * d) (4 * c + 8 * d + 5) := by convert h using 1; omega
      cases e : χ 1 with
      | true => exact cert_P0 c d h₀ (by omega) h' e
      | false => exact cert_P0 c d h₀ (by omega) (avoids_not h') (by simp [e])
    · obtain ⟨m, rfl⟩ : ∃ m, c = -m := ⟨-c, by omega⟩
      cases e : χ m with
      | true => exact no_avoid_neg (by omega) (by omega) (by omega) h e
      | false => exact no_avoid_neg (by omega) (by omega) (by omega) (avoids_not h) (by simp [e])
  · intro N hN
    by_contra hlt
    exact lower (by omega) hN

/-- **Sharp endpoint.** At `c = -k - 2`, the next shift of the same parity, the two-colour Rado
number is exactly `4k + 6`. So the range `-k ≤ c` in `rado_common_sum` cannot be extended. -/
theorem rado_common_sum_endpoint (k : ℕ) :
    IsLeast {N : ℕ | Forces (-(k : ℤ) - 2) k N} (4 * k + 6) := by
  constructor
  · intro χ
    by_contra hn
    have h : Avoids χ (-(k : ℤ) - 2) k (4 * k + 6) := by simpa using avoids_of_not hn
    cases e : χ ((k : ℤ) + 2) with
    | true => exact no_avoid_end (by omega) h e
    | false => exact no_avoid_end (by omega) (avoids_not h) (by simp [e])
  · intro N hN
    by_contra hlt
    exact lower_end (by omega) (by omega) hN

/-- **Opposite parity.** If `c` and `k` have different parity then no `N` is enough: the colouring
by parity has no monochromatic solution, so the Rado number is infinite. -/
theorem not_forces_of_odd (c k : ℤ) (hp : ¬ Even (k - c)) (N : ℕ) : ¬ Forces c k N := by
  intro h
  have hp' : (k - c) % 2 ≠ 0 := fun e => hp (Int.even_iff.mpr e)
  obtain ⟨x₁, x₂, y₁, y₂, z, _, _, _, _, _, _, _, e₁, e₂, e₃, e₄⟩ :=
    h (fun x => decide (x % 2 = 0))
  have h₁ : x₁ % 2 = 0 ↔ z % 2 = 0 := by simpa using e₁
  have h₂ : x₂ % 2 = 0 ↔ z % 2 = 0 := by simpa using e₂
  have h₃ : y₁ % 2 = 0 ↔ z % 2 = 0 := by simpa using e₃
  have h₄ : y₂ % 2 = 0 ↔ z % 2 = 0 := by simpa using e₄
  omega

/-- `χ` has a monochromatic solution on `[1, N]` of the three-equation system
`x₁ + x₂ + c₁ = z`, `y₁ + y₂ + c₂ = z`, `w₁ + w₂ + c₃ = z` with one common sum `z`: all seven
variables lie in `[1, N]`, all have the same colour, and values may be repeated. -/
def HasMonoSolution₃ (χ : ℤ → Bool) (c₁ c₂ c₃ : ℤ) (N : ℕ) : Prop :=
  ∃ x₁ x₂ y₁ y₂ w₁ w₂ z : ℤ,
    x₁ ∈ Set.Icc (1 : ℤ) N ∧ x₂ ∈ Set.Icc (1 : ℤ) N ∧ y₁ ∈ Set.Icc (1 : ℤ) N ∧
    y₂ ∈ Set.Icc (1 : ℤ) N ∧ w₁ ∈ Set.Icc (1 : ℤ) N ∧ w₂ ∈ Set.Icc (1 : ℤ) N ∧
    z ∈ Set.Icc (1 : ℤ) N ∧
    x₁ + x₂ + c₁ = z ∧ y₁ + y₂ + c₂ = z ∧ w₁ + w₂ + c₃ = z ∧
    χ x₁ = χ z ∧ χ x₂ = χ z ∧ χ y₁ = χ z ∧ χ y₂ = χ z ∧ χ w₁ = χ z ∧ χ w₂ = χ z

/-- Every colouring of `[1, N]` with two colours has a monochromatic solution of the
three-equation system. -/
def Forces₃ (c₁ c₂ c₃ : ℤ) (N : ℕ) : Prop := ∀ χ : ℤ → Bool, HasMonoSolution₃ χ c₁ c₂ c₃ N

/-- Avoidance for the three-equation system, in the form used by the certificate. -/
def Avoids₃ (χ : ℤ → Bool) (c₁ c₂ c₃ N : ℤ) : Prop :=
  ∀ x₁ x₂ y₁ y₂ w₁ w₂ z : ℤ,
    ((1 ≤ x₁ ∧ x₁ ≤ N) ∧ (1 ≤ x₂ ∧ x₂ ≤ N) ∧ (1 ≤ y₁ ∧ y₁ ≤ N) ∧ (1 ≤ y₂ ∧ y₂ ≤ N) ∧
      (1 ≤ w₁ ∧ w₁ ≤ N) ∧ (1 ≤ w₂ ∧ w₂ ≤ N) ∧ (1 ≤ z ∧ z ≤ N) ∧
      x₁ + x₂ + c₁ = z ∧ y₁ + y₂ + c₂ = z ∧ w₁ + w₂ + c₃ = z) →
    ∀ b : Bool, χ x₁ = b → χ x₂ = b → χ y₁ = b → χ y₂ = b → χ w₁ = b → χ w₂ = b → χ z = b → False

/-- Side conditions for the certificate. The code `81a + 9b + c` with `a ≤ 4`, `b ≤ 8`, `c ≤ 8`
stands for the point `a*g + b*d + c*f + 1`; `codeOk` checks that the codes are in range and that the
three equations hold coefficient by coefficient. -/
private def codeOk (x₁ x₂ y₁ y₂ w₁ w₂ z : ℕ) : Bool :=
  Nat.blt x₁ 405 && Nat.blt x₂ 405 && Nat.blt y₁ 405 && Nat.blt y₂ 405 && Nat.blt w₁ 405 &&
  Nat.blt w₂ 405 && Nat.blt z 405 &&
  Nat.beq (x₁ / 81 + x₂ / 81 + 1) (z / 81) && Nat.beq (y₁ / 81 + y₂ / 81 + 1) (z / 81) &&
  Nat.beq (w₁ / 81 + w₂ / 81 + 1) (z / 81) &&
  Nat.beq (x₁ % 81 / 9 + x₂ % 81 / 9) (z % 81 / 9) &&
  Nat.beq (y₁ % 81 / 9 + y₂ % 81 / 9 + 2) (z % 81 / 9) &&
  Nat.beq (w₁ % 81 / 9 + w₂ % 81 / 9 + 2) (z % 81 / 9) &&
  Nat.beq (x₁ % 9 + x₂ % 9) (z % 9) && Nat.beq (y₁ % 9 + y₂ % 9) (z % 9) &&
  Nat.beq (w₁ % 9 + w₂ % 9 + 2) (z % 9)

/-- Avoidance expressed on codes. -/
private def CodeAvoids (ψ : ℕ → Bool) : Prop :=
  ∀ x₁ x₂ y₁ y₂ w₁ w₂ z : ℕ, codeOk x₁ x₂ y₁ y₂ w₁ w₂ z = true →
    ∀ b : Bool, ψ x₁ = b → ψ x₂ = b → ψ y₁ = b → ψ y₂ = b → ψ w₁ = b → ψ w₂ = b → ψ z = b → False

private theorem cert_T_3 {ψ : ℕ → Bool} (H : CodeAvoids ψ)
    (i0 : ψ 0 = true)
    (i1 : ψ 1 = true)
    (i2 : ψ 10 = false)
    (i3 : ψ 19 = false)
    (i4 : ψ 20 = false)
    (i5 : ψ 101 = true)
    (i6 : ψ 121 = true) : False := by
  rcases Bool.eq_false_or_eq_true (ψ 303) with h1 | h1
  · have h2 : ψ 204 = false := ff_of fun e =>
      H 101 121 0 204 101 101 303 rfl true i5 i6 i0 e i5 i5 h1
    have h3 : ψ 203 = false := ff_of fun e =>
      H 101 121 1 203 101 101 303 rfl true i5 i6 i1 e i5 i5 h1
    have h4 : ψ 83 = false := ff_of fun e =>
      H 101 121 83 121 101 101 303 rfl true i5 i6 e i6 i5 i5 h1
    have h5 : ψ 103 = false := ff_of fun e =>
      H 101 121 101 103 101 101 303 rfl true i5 i6 i5 e i5 i5 h1
    have h6 : ψ 102 = false := ff_of fun e =>
      H 101 121 102 102 101 101 303 rfl true i5 i6 e e i5 i5 h1
    have h7 : ψ 305 = true := tt_of fun e =>
      H 20 204 103 103 102 102 305 rfl false i4 h2 h5 h5 h6 h6 e
    have h8 : ψ 2 = true := tt_of fun e =>
      H 19 103 2 102 19 83 203 rfl false i3 h5 e h6 i3 h4 h3
    have h9 : ψ 94 = true := tt_of fun e =>
      H 19 103 10 94 19 83 203 rfl false i3 h5 i2 e i3 h4 h3
    have h10 : ψ 85 = true := tt_of fun e =>
      H 19 103 19 85 19 83 203 rfl false i3 h5 i3 e i3 h4 h3
    have h11 : ψ 84 = true := tt_of fun e =>
      H 19 103 20 84 19 83 203 rfl false i3 h5 i4 e i3 h4 h3
    have h12 : ψ 21 = true := tt_of fun e =>
      H 19 103 21 83 19 83 203 rfl false i3 h5 e h4 i3 h4 h3
    have h13 : ψ 3 = true := tt_of fun e =>
      H 20 103 3 102 20 83 204 rfl false i4 h5 e h6 i4 h4 h2
    have h14 : ψ 86 = true := tt_of fun e =>
      H 20 103 19 86 20 83 204 rfl false i4 h5 i3 e i4 h4 h2
    have h15 : ψ 205 = false := ff_of fun e =>
      H 3 121 21 85 3 101 205 rfl true h13 i6 h12 h10 h13 i5 e
    have h16 : ψ 223 = false := ff_of fun e =>
      H 21 121 3 121 1 121 223 rfl true h12 i6 h13 i6 i1 i6 e
    have h17 : ψ 286 = false := ff_of fun e =>
      H 84 121 86 101 84 101 286 rfl true h11 i6 h14 i5 h11 i5 e
    have h18 : ψ 201 = false := ff_of fun e =>
      H 101 121 3 201 101 101 303 rfl true i5 i6 h13 e i5 i5 h1
    have h19 : ψ 183 = false := ff_of fun e =>
      H 101 121 21 183 101 101 303 rfl true i5 i6 h12 e i5 i5 h1
    have h20 : ψ 304 = true := tt_of fun e =>
      H 19 204 102 103 20 183 304 rfl false i3 h2 h6 h5 i4 h19 e
    have h21 : ψ 314 = true := tt_of fun e =>
      H 10 223 10 205 10 203 314 rfl false i2 h16 i2 h15 i2 h3 e
    have h22 : ψ 212 = false := ff_of fun e =>
      H 21 212 94 121 1 212 314 rfl true h12 e h9 i6 i1 e h21
    have h23 : ψ 323 = true := tt_of fun e =>
      H 19 223 19 205 10 212 323 rfl false i3 h16 i3 h15 i2 h22 e
    have h24 : ψ 221 = false := ff_of fun e =>
      H 121 121 3 221 101 121 323 rfl true i6 i6 h13 e i5 i6 h23
    have h25 : ψ 385 = true := tt_of fun e =>
      H 83 221 83 203 83 201 385 rfl false h4 h24 h4 h3 h4 h18 e
    have h26 : ψ 284 = false := ff_of fun e =>
      H 0 304 2 284 0 284 385 rfl true i0 h20 h8 e i0 e h25
    have h27 : ψ 395 = true := tt_of fun e =>
      H 102 212 10 286 10 284 395 rfl false h6 h22 i2 h17 i2 h26 e
    have h28 : ψ 293 = false := ff_of fun e =>
      H 0 314 3 293 1 293 395 rfl true i0 h21 h13 e i1 e h27
    have h29 : ψ 404 = true := tt_of fun e =>
      H 102 221 19 286 10 293 404 rfl false h6 h24 i3 h17 i2 h28 e
    exact H 0 323 0 305 0 303 404 rfl true i0 h23 i0 h7 i0 h1 h29
  · rcases Bool.eq_false_or_eq_true (ψ 2) with h30 | h30
    · have h31 : ψ 18 = false := ff_of fun e =>
        H 2 18 0 2 0 0 101 rfl true h30 e i0 h30 i0 i0 i5
      have h32 : ψ 202 = false := ff_of fun e =>
        H 0 121 2 101 0 101 202 rfl true i0 i6 h30 i5 i0 i5 e
      have h33 : ψ 184 = true := tt_of fun e =>
        H 20 202 20 184 18 184 303 rfl false i4 h32 i4 e h31 e h1
      have h34 : ψ 83 = false := ff_of fun e =>
        H 2 101 2 83 0 83 184 rfl true h30 i5 h30 e i0 e h33
      have h35 : ψ 111 = true := tt_of fun e =>
        H 10 111 20 83 18 83 202 rfl false i2 e i4 h34 h31 h34 h32
      have h36 : ψ 103 = true := tt_of fun e =>
        H 18 103 20 83 18 83 202 rfl false h31 e i4 h34 h31 h34 h32
      have h37 : ψ 38 = true := tt_of fun e =>
        H 38 83 20 83 18 83 202 rfl false e h34 i4 h34 h31 h34 h32
      have h38 : ψ 204 = false := ff_of fun e =>
        H 2 121 2 103 0 103 204 rfl true h30 i6 h30 h36 i0 h36 e
      have h39 : ψ 222 = false := ff_of fun e =>
        H 38 103 2 121 0 121 222 rfl true h37 h36 h30 i6 i0 i6 e
      have h40 : ψ 313 = true := tt_of fun e =>
        H 10 222 10 204 10 202 313 rfl false i2 h39 i2 h38 i2 h32 e
      exact H 111 121 103 111 101 111 313 rfl true h35 i6 h36 h35 i5 h35 h40
    · rcases Bool.eq_false_or_eq_true (ψ 202) with h41 | h41
      · have h42 : ψ 103 = false := ff_of fun e =>
          H 0 121 0 103 0 101 202 rfl true i0 i6 i0 e i0 i5 h41
        have h43 : ψ 102 = false := ff_of fun e =>
          H 0 121 1 102 0 101 202 rfl true i0 i6 i1 e i0 i5 h41
        rcases Bool.eq_false_or_eq_true (ψ 99) with h44 | h44
        · have h45 : ψ 4 = false := ff_of fun e =>
            H 0 121 4 99 0 101 202 rfl true i0 i6 e h44 i0 i5 h41
          have h46 : ψ 301 = false := ff_of fun e =>
            H 99 121 0 202 99 101 301 rfl true h44 i6 i0 h41 h44 i5 e
          have h47 : ψ 404 = true := tt_of fun e =>
            H 20 303 2 303 2 301 404 rfl false i4 h1 h30 h1 h30 h46 e
          have h48 : ψ 206 = false := ff_of fun e =>
            H 121 202 99 206 101 202 404 rfl true i6 h41 h44 e i5 h41 h47
          have h49 : ψ 204 = false := ff_of fun e =>
            H 121 202 101 204 101 202 404 rfl true i6 h41 i5 e i5 h41 h47
          have h50 : ψ 184 = false := ff_of fun e =>
            H 121 202 121 184 101 202 404 rfl true i6 h41 i6 e i5 h41 h47
          have h51 : ψ 105 = true := tt_of fun e =>
            H 4 20 2 4 2 2 105 rfl false h45 i4 h30 h45 h30 h30 e
          have h52 : ψ 93 = true := tt_of fun e =>
            H 20 103 2 103 10 93 204 rfl false i4 h42 h30 h42 i2 e h49
          have h53 : ψ 83 = true := tt_of fun e =>
            H 20 103 2 103 20 83 204 rfl false i4 h42 h30 h42 i4 e h49
          have h54 : ψ 123 = true := tt_of fun e =>
            H 2 123 4 103 2 103 206 rfl false h30 e h45 h42 h30 h42 h48
          have h55 : ψ 287 = true := tt_of fun e =>
            H 2 204 4 184 2 184 287 rfl false h30 h49 h45 h50 h30 h50 e
          exact H 83 123 83 105 93 93 287 rfl true h53 h54 h53 h51 h52 h52 h55
        · have h56 : ψ 220 = true := tt_of fun e =>
            H 2 220 102 102 99 103 303 rfl false h30 e h43 h43 h44 h42 h1
          have h57 : ψ 203 = true := tt_of fun e =>
            H 19 203 102 102 99 103 303 rfl false i3 e h43 h43 h44 h42 h1
          have h58 : ψ 120 = true := tt_of fun e =>
            H 102 120 102 102 99 103 303 rfl false h43 e h43 h43 h44 h42 h1
          have h59 : ψ 119 = true := tt_of fun e =>
            H 103 119 102 102 99 103 303 rfl false h42 e h43 h43 h44 h42 h1
          have h60 : ψ 111 = true := tt_of fun e =>
            H 111 111 102 102 99 103 303 rfl false e e h43 h43 h44 h42 h1
          have h61 : ψ 104 = false := ff_of fun e =>
            H 1 121 0 104 1 101 203 rfl true i1 i6 i0 e i1 i5 h57
          have h62 : ψ 138 = false := ff_of fun e =>
            H 1 138 0 121 0 119 220 rfl true i1 e i0 i6 i0 h59 h56
          have h63 : ψ 18 = false := ff_of fun e =>
            H 18 121 0 121 0 119 220 rfl true e i6 i0 i6 i0 h59 h56
          have h64 : ψ 221 = true := tt_of fun e =>
            H 2 138 18 104 18 102 221 rfl false h30 h62 h63 h61 h63 h43 e
          have h65 : ψ 29 = false := ff_of fun e =>
            H 29 111 1 121 0 120 221 rfl true e h60 i1 i6 i0 h58 h64
          have h66 : ψ 39 = false := ff_of fun e =>
            H 39 101 1 121 0 120 221 rfl true e i5 i1 i6 i0 h58 h64
          exact H 18 39 10 29 18 19 138 rfl false h63 h66 i2 h65 h63 i3 h62
      · have h67 : ψ 200 = true := tt_of fun e =>
          H 20 202 2 202 2 200 303 rfl false i4 h41 h30 h41 h30 e h1
        have h68 : ψ 183 = true := tt_of fun e =>
          H 20 202 2 202 19 183 303 rfl false i4 h41 h30 h41 i3 e h1
        have h69 : ψ 182 = true := tt_of fun e =>
          H 20 202 2 202 20 182 303 rfl false i4 h41 h30 h41 i4 e h1
        have h70 : ψ 402 = false := ff_of fun e =>
          H 121 200 121 182 101 200 402 rfl true i6 h67 i6 h69 i5 h67 e
        have h71 : ψ 283 = false := ff_of fun e =>
          H 101 101 1 183 0 182 283 rfl true i5 i5 i1 h68 i0 h69 e
        have h72 : ψ 18 = true := tt_of fun e =>
          H 18 303 20 283 18 283 402 rfl false e h1 i4 h71 e h71 h70
        have h73 : ψ 99 = false := ff_of fun e =>
          H 18 101 0 101 0 99 200 rfl true h72 i5 i0 i5 i0 e h67
        have h74 : ψ 81 = false := ff_of fun e =>
          H 18 101 0 101 18 81 200 rfl true h72 i5 i0 i5 h72 e h67
        have h75 : ψ 220 = false := ff_of fun e =>
          H 18 121 0 121 18 101 220 rfl true h72 i6 i0 i6 h72 i5 e
        have h76 : ψ 103 = true := tt_of fun e =>
          H 2 220 2 202 99 103 303 rfl false h30 h75 h30 h41 h73 e h1
        have h77 : ψ 384 = true := tt_of fun e =>
          H 20 283 2 283 81 202 384 rfl false i4 h71 h30 h71 h74 h41 e
        exact H 103 200 103 182 101 182 384 rfl true h76 h67 h76 h69 i5 h69 h77

private theorem cert_T_2 {ψ : ℕ → Bool} (H : CodeAvoids ψ)
    (i0 : ψ 0 = true)
    (i1 : ψ 1 = true)
    (i2 : ψ 101 = true) : False := by
  have h1 : ψ 20 = false := ff_of fun e =>
    H 0 20 1 1 0 0 101 rfl true i0 e i1 i1 i0 i0 i2
  have h2 : ψ 19 = false := ff_of fun e =>
    H 1 19 1 1 0 0 101 rfl true i1 e i1 i1 i0 i0 i2
  have h3 : ψ 10 = false := ff_of fun e =>
    H 10 10 1 1 0 0 101 rfl true e e i1 i1 i0 i0 i2
  rcases Bool.eq_false_or_eq_true (ψ 121) with h4 | h4
  · exact cert_T_3 H i0 i1 h3 h2 h1 i2 h4
  · have h5 : ψ 2 = true := tt_of fun e =>
      H 20 20 2 20 10 10 121 rfl false h1 h1 e h1 h3 h3 h4
    have h6 : ψ 3 = true := tt_of fun e =>
      H 20 20 3 19 10 10 121 rfl false h1 h1 e h2 h3 h3 h4
    have h7 : ψ 12 = true := tt_of fun e =>
      H 20 20 10 12 10 10 121 rfl false h1 h1 h3 e h3 h3 h4
    have h8 : ψ 11 = true := tt_of fun e =>
      H 20 20 11 11 10 10 121 rfl false h1 h1 e e h3 h3 h4
    have h9 : ψ 18 = false := ff_of fun e =>
      H 2 18 0 2 0 0 101 rfl true h5 e i0 h5 i0 i0 i2
    have h10 : ψ 9 = false := ff_of fun e =>
      H 9 11 0 2 0 0 101 rfl true e h8 i0 h5 i0 i0 i2
    have h11 : ψ 103 = false := ff_of fun e =>
      H 11 11 1 3 0 2 103 rfl true h8 h8 i1 h6 i0 h5 e
    have h12 : ψ 105 = false := ff_of fun e =>
      H 12 12 3 3 1 3 105 rfl true h7 h7 h6 h6 i1 h6 e
    have h13 : ψ 119 = true := tt_of fun e =>
      H 18 20 10 10 9 9 119 rfl false h9 h1 h3 h3 h10 h10 e
    have h14 : ψ 4 = true := tt_of fun e =>
      H 20 20 4 18 10 10 121 rfl false h1 h1 e h9 h3 h3 h4
    have h15 : ψ 13 = true := tt_of fun e =>
      H 20 20 9 13 10 10 121 rfl false h1 h1 h10 e h3 h3 h4
    have h16 : ψ 202 = false := ff_of fun e =>
      H 2 119 2 101 0 101 202 rfl true h5 h13 h5 i2 i0 i2 e
    have h17 : ψ 213 = false := ff_of fun e =>
      H 13 119 13 101 11 101 213 rfl true h15 h13 h15 i2 h8 i2 e
    have h18 : ψ 222 = true := tt_of fun e =>
      H 20 121 18 105 18 103 222 rfl false h1 h4 h9 h12 h9 h11 e
    have h19 : ψ 141 = false := ff_of fun e =>
      H 0 141 4 119 2 119 222 rfl true i0 e h14 h13 h5 h13 h18
    have h20 : ψ 137 = false := ff_of fun e =>
      H 4 137 4 119 2 119 222 rfl true h14 e h14 h13 h5 h13 h18
    have h21 : ψ 130 = false := ff_of fun e =>
      H 11 130 4 119 2 119 222 rfl true h8 e h14 h13 h5 h13 h18
    have h22 : ψ 240 = true := tt_of fun e =>
      H 18 141 20 121 9 130 240 rfl false h9 h19 h1 h4 h10 h21 e
    have h23 : ψ 321 = true := tt_of fun e =>
      H 103 137 9 213 18 202 321 rfl false h11 h20 h10 h17 h9 h16 e
    exact H 0 240 0 222 101 119 321 rfl true i0 h22 i0 h18 i2 h13 h23

private theorem cert_T_8 {ψ : ℕ → Bool} (H : CodeAvoids ψ)
    (i0 : ψ 0 = true)
    (i1 : ψ 1 = true)
    (i2 : ψ 2 = true)
    (i3 : ψ 18 = false)
    (i4 : ψ 20 = false)
    (i5 : ψ 38 = true)
    (i6 : ψ 101 = false)
    (i7 : ψ 103 = false)
    (i8 : ψ 121 = true)
    (i9 : ψ 222 = false) : False := by
  have h1 : ψ 123 = true := tt_of fun e =>
    H 18 123 20 103 18 103 222 rfl false i3 e i4 i7 i3 i7 i9
  have h2 : ψ 40 = true := tt_of fun e =>
    H 40 101 20 103 18 103 222 rfl false e i6 i4 i7 i3 i7 i9
  have h3 : ψ 22 = false := ff_of fun e =>
    H 2 40 2 22 0 22 123 rfl true i2 h2 i2 e i0 e h1
  have h4 : ψ 119 = true := tt_of fun e =>
    H 22 119 20 103 18 103 222 rfl false h3 e i4 i7 i3 i7 i9
  rcases Bool.eq_false_or_eq_true (ψ 3) with h5 | h5
  · have h6 : ψ 19 = false := ff_of fun e =>
      H 0 40 3 19 1 19 121 rfl true i0 h2 h5 e i1 e i8
    have h7 : ψ 21 = false := ff_of fun e =>
      H 2 40 3 21 1 21 123 rfl true i2 h2 h5 e i1 e h1
    have h8 : ψ 122 = true := tt_of fun e =>
      H 19 122 20 103 18 103 222 rfl false h6 e i4 i7 i3 i7 i9
    have h9 : ψ 120 = true := tt_of fun e =>
      H 21 120 20 103 18 103 222 rfl false h7 e i4 i7 i3 i7 i9
    rcases Bool.eq_false_or_eq_true (ψ 224) with h10 | h10
    · have h11 : ψ 143 = false := ff_of fun e =>
        H 0 143 2 123 0 123 224 rfl true i0 e i2 h1 i0 h1 h10
      have h12 : ψ 140 = false := ff_of fun e =>
        H 3 140 2 123 0 123 224 rfl true h5 e i2 h1 i0 h1 h10
      have h13 : ψ 23 = false := ff_of fun e =>
        H 23 120 2 123 0 123 224 rfl true e h9 i2 h1 i0 h1 h10
      have h14 : ψ 24 = false := ff_of fun e =>
        H 24 119 2 123 0 123 224 rfl true e h4 i2 h1 i0 h1 h10
      have h15 : ψ 105 = false := ff_of fun e =>
        H 38 105 2 123 0 123 224 rfl true i5 e i2 h1 i0 h1 h10
      have h16 : ψ 39 = true := tt_of fun e =>
        H 20 39 18 23 18 21 140 rfl false i4 e i3 h13 i3 h7 h12
      have h17 : ψ 36 = true := tt_of fun e =>
        H 23 36 18 23 18 21 140 rfl false h13 e i3 h13 i3 h7 h12
      have h18 : ψ 44 = true := tt_of fun e =>
        H 18 44 20 24 18 24 143 rfl false i3 e i4 h14 i3 h14 h11
      have h19 : ψ 31 = true := tt_of fun e =>
        H 31 31 20 24 18 24 143 rfl false e e i4 h14 i3 h14 h11
      have h20 : ψ 118 = true := tt_of fun e =>
        H 23 118 18 105 18 103 222 rfl false h13 e i3 h15 i3 i7 i9
      have h21 : ψ 112 = false := ff_of fun e =>
        H 31 112 2 123 0 123 224 rfl true h19 e i2 h1 i0 h1 h10
      have h22 : ψ 107 = false := ff_of fun e =>
        H 36 107 2 123 0 123 224 rfl true h17 e i2 h1 i0 h1 h10
      have h23 : ψ 104 = false := ff_of fun e =>
        H 39 104 2 123 0 123 224 rfl true h16 e i2 h1 i0 h1 h10
      have h24 : ψ 99 = false := ff_of fun e =>
        H 44 99 2 123 0 123 224 rfl true h18 e i2 h1 i0 h1 h10
      have h25 : ψ 305 = true := tt_of fun e =>
        H 112 112 99 107 99 105 305 rfl false h21 h21 h24 h22 h24 h15 e
      have h26 : ψ 203 = false := ff_of fun e =>
        H 0 224 3 203 1 203 305 rfl true i0 h10 h5 e i1 e h25
      have h27 : ψ 84 = false := ff_of fun e =>
        H 0 224 84 122 84 120 305 rfl true i0 h10 e h8 e h9 h25
      have h28 : ψ 86 = false := ff_of fun e =>
        H 0 224 86 120 86 118 305 rfl true i0 h10 e h9 e h20 h25
      exact H 18 104 18 86 18 84 203 rfl false i3 h23 i3 h28 i3 h27 h26
    · rcases Bool.eq_false_or_eq_true (ψ 29) with h29 | h29
      · have h30 : ψ 139 = false := ff_of fun e =>
          H 29 29 0 40 0 38 139 rfl true h29 h29 i0 h2 i0 i5 e
        have h31 : ψ 4 = true := tt_of fun e =>
          H 4 139 22 103 20 103 224 rfl false e h30 h3 i7 i4 i7 h10
        rcases Bool.eq_false_or_eq_true (ψ 9) with h32 | h32
        · have h33 : ψ 110 = false := ff_of fun e =>
            H 0 29 2 9 0 9 110 rfl true i0 h29 i2 h32 i0 h32 e
          have h34 : ψ 111 = false := ff_of fun e =>
            H 1 29 3 9 1 9 111 rfl true i1 h29 h5 h32 i1 h32 e
          have h35 : ψ 112 = false := ff_of fun e =>
            H 2 29 4 9 2 9 112 rfl true i2 h29 h31 h32 i2 h32 e
          have h36 : ψ 11 = false := ff_of fun e =>
            H 0 38 9 11 9 9 119 rfl true i0 i5 h32 e h32 h32 h4
          have h37 : ψ 10 = false := ff_of fun e =>
            H 0 38 10 10 9 9 119 rfl true i0 i5 e e h32 h32 h4
          have h38 : ψ 130 = false := ff_of fun e =>
            H 9 40 2 29 0 29 130 rfl true h32 h2 i2 h29 i0 h29 e
          have h39 : ψ 221 = true := tt_of fun e =>
            H 10 130 10 112 10 110 221 rfl false h37 h38 h37 h35 h37 h33 e
          have h40 : ψ 131 = false := ff_of fun e =>
            H 9 131 0 122 0 120 221 rfl true h32 e i0 h8 i0 h9 h39
          exact H 10 131 11 112 10 111 222 rfl false h37 h40 h36 h35 h37 h34 i9
        · have h41 : ψ 49 = true := tt_of fun e =>
            H 9 49 18 22 18 20 139 rfl false h32 e i3 h3 i3 i4 h30
          have h42 : ψ 132 = true := tt_of fun e =>
            H 9 132 20 103 18 103 222 rfl false h32 e i4 i7 i3 i7 i9
          exact H 2 49 4 29 2 29 132 rfl true i2 h41 h31 h29 i2 h29 h42
      · have h43 : ψ 139 = true := tt_of fun e =>
          H 29 29 18 22 18 20 139 rfl false h29 h29 i3 h3 i3 i4 e
        have h44 : ψ 58 = false := ff_of fun e =>
          H 0 58 0 40 0 38 139 rfl true i0 e i0 h2 i0 i5 h43
        have h45 : ψ 56 = false := ff_of fun e =>
          H 2 56 0 40 0 38 139 rfl true i2 e i0 h2 i0 i5 h43
        have h46 : ψ 220 = false := ff_of fun e =>
          H 0 139 0 121 0 119 220 rfl true i0 h43 i0 i8 i0 h4 e
        have h47 : ψ 112 = true := tt_of fun e =>
          H 29 112 20 103 18 103 222 rfl false h29 e i4 i7 i3 i7 i9
        have h48 : ψ 85 = true := tt_of fun e =>
          H 56 85 20 103 18 103 222 rfl false h45 e i4 i7 i3 i7 i9
        have h49 : ψ 83 = true := tt_of fun e =>
          H 58 83 20 103 18 103 222 rfl false h44 e i4 i7 i3 i7 i9
        have h50 : ψ 303 = false := ff_of fun e =>
          H 83 139 83 121 83 119 303 rfl true h49 h43 h49 i8 h49 h4 e
        have h51 : ψ 110 = true := tt_of fun e =>
          H 29 110 18 103 18 101 220 rfl false h29 e i3 i7 i3 i6 h46
        have h52 : ψ 193 = true := tt_of fun e =>
          H 29 193 101 103 101 101 303 rfl false h29 e i6 i7 i6 i6 h50
        have h53 : ψ 9 = false := ff_of fun e =>
          H 0 112 9 85 9 83 193 rfl true i0 h47 e h48 e h49 h52
        have h54 : ψ 211 = true := tt_of fun e =>
          H 29 101 9 103 9 101 211 rfl false h29 i6 h53 i7 h53 i6 e
        have h55 : ψ 130 = false := ff_of fun e =>
          H 0 130 0 112 0 110 211 rfl true i0 e i0 h47 i0 h51 h54
        exact H 9 130 18 103 18 101 220 rfl false h53 h55 i3 i7 i3 i6 h46
  · have h56 : ψ 138 = true := tt_of fun e =>
      H 3 138 20 103 18 103 222 rfl false h5 e i4 i7 i3 i7 i9
    have h57 : ψ 220 = false := ff_of fun e =>
      H 1 138 0 121 0 119 220 rfl true i1 h56 i0 i8 i0 h4 e
    have h58 : ψ 117 = true := tt_of fun e =>
      H 22 117 18 103 18 101 220 rfl false h3 e i3 i7 i3 i6 h57
    have h59 : ψ 36 = true := tt_of fun e =>
      H 36 103 18 103 18 101 220 rfl false e i7 i3 i7 i3 i6 h57
    have h60 : ψ 57 = false := ff_of fun e =>
      H 0 57 1 38 1 36 138 rfl true i0 e i1 i5 i1 h59 h56
    have h61 : ψ 56 = false := ff_of fun e =>
      H 1 56 1 38 1 36 138 rfl true i1 e i1 i5 i1 h59 h56
    have h62 : ψ 55 = false := ff_of fun e =>
      H 2 55 1 38 1 36 138 rfl true i2 e i1 i5 i1 h59 h56
    have h63 : ψ 19 = false := ff_of fun e =>
      H 19 38 1 38 1 36 138 rfl true e i5 i1 i5 i1 h59 h56
    have h64 : ψ 21 = false := ff_of fun e =>
      H 21 36 1 38 1 36 138 rfl true e h59 i1 i5 i1 h59 h56
    have h65 : ψ 139 = true := tt_of fun e =>
      H 3 55 18 22 18 20 139 rfl false h5 h62 i3 h3 i3 i4 e
    have h66 : ψ 58 = false := ff_of fun e =>
      H 0 58 0 40 0 38 139 rfl true i0 e i0 h2 i0 i5 h65
    have h67 : ψ 140 = true := tt_of fun e =>
      H 3 56 19 22 18 21 140 rfl false h5 h61 h63 h3 i3 h64 e
    have h68 : ψ 23 = false := ff_of fun e =>
      H 23 36 1 40 1 38 140 rfl true e h59 i1 h2 i1 i5 h67
    have h69 : ψ 141 = true := tt_of fun e =>
      H 3 57 19 23 18 22 141 rfl false h5 h60 h63 h68 i3 h3 e
    have h70 : ψ 219 = false := ff_of fun e =>
      H 0 138 1 119 1 117 219 rfl true i0 h56 i1 h4 i1 h58 e
    have h71 : ψ 81 = true := tt_of fun e =>
      H 58 81 18 103 18 101 220 rfl false h66 e i3 i7 i3 i6 h57
    have h72 : ψ 303 = true := tt_of fun e =>
      H 3 219 101 103 101 101 303 rfl false h5 h70 i6 i7 i6 i6 e
    exact H 81 141 81 123 81 121 303 rfl true h71 h69 h71 h1 h71 i8 h72

private theorem cert_T_7 {ψ : ℕ → Bool} (H : CodeAvoids ψ)
    (i0 : ψ 0 = true)
    (i1 : ψ 1 = true)
    (i2 : ψ 2 = true)
    (i3 : ψ 18 = false)
    (i4 : ψ 20 = false)
    (i5 : ψ 38 = true)
    (i6 : ψ 101 = false)
    (i7 : ψ 103 = false)
    (i8 : ψ 121 = true) : False := by
  rcases Bool.eq_false_or_eq_true (ψ 222) with h1 | h1
  · have h2 : ψ 141 = false := ff_of fun e =>
      H 0 141 2 121 0 121 222 rfl true i0 e i2 i8 i0 i8 h1
    have h3 : ψ 139 = false := ff_of fun e =>
      H 2 139 2 121 0 121 222 rfl true i2 e i2 i8 i0 i8 h1
    have h4 : ψ 323 = false := ff_of fun e =>
      H 121 121 2 222 0 222 323 rfl true i8 i8 i2 h1 i0 h1 e
    have h5 : ψ 29 = true := tt_of fun e =>
      H 29 29 20 20 18 20 139 rfl false e e i4 i4 i3 i4 h3
    have h6 : ψ 112 = false := ff_of fun e =>
      H 29 112 2 121 0 121 222 rfl true h5 e i2 i8 i0 i8 h1
    have h7 : ψ 305 = true := tt_of fun e =>
      H 112 112 103 103 101 103 305 rfl false h6 h6 i7 i7 i6 i7 e
    have h8 : ψ 204 = false := ff_of fun e =>
      H 2 222 2 204 0 204 305 rfl true i2 h1 i2 e i0 e h7
    exact H 101 141 20 204 18 204 323 rfl false i6 h2 i4 h8 i3 h8 h4
  · exact cert_T_8 H i0 i1 i2 i3 i4 i5 i6 i7 i8 h1

private theorem cert_T_6 {ψ : ℕ → Bool} (H : CodeAvoids ψ)
    (i0 : ψ 0 = true)
    (i1 : ψ 1 = true)
    (i2 : ψ 2 = true)
    (i3 : ψ 20 = false)
    (i4 : ψ 38 = true)
    (i5 : ψ 101 = false)
    (i6 : ψ 103 = false)
    (i7 : ψ 121 = true) : False := by
  rcases Bool.eq_false_or_eq_true (ψ 18) with h1 | h1
  · have h2 : ψ 119 = false := ff_of fun e =>
      H 0 38 2 18 0 18 119 rfl true i0 i4 i2 h1 i0 h1 e
    have h3 : ψ 22 = false := ff_of fun e =>
      H 2 38 0 22 2 18 121 rfl true i2 i4 i0 e i2 h1 i7
    have h4 : ψ 4 = false := ff_of fun e =>
      H 2 38 4 18 2 18 121 rfl true i2 i4 e h1 i2 h1 i7
    have h5 : ψ 11 = false := ff_of fun e =>
      H 2 38 11 11 2 18 121 rfl true i2 i4 e e i2 h1 i7
    have h6 : ψ 123 = true := tt_of fun e =>
      H 20 22 4 20 11 11 123 rfl false i3 h3 h4 i3 h5 h5 e
    have h7 : ψ 137 = false := ff_of fun e =>
      H 18 38 0 38 18 18 137 rfl true h1 i4 i0 i4 h1 h1 e
    have h8 : ψ 222 = true := tt_of fun e =>
      H 4 137 4 119 20 101 222 rfl false h4 h7 h4 h2 i3 i5 e
    exact H 18 123 0 123 0 121 222 rfl true h1 h6 i0 h6 i0 i7 h8
  · exact cert_T_7 H i0 i1 i2 h1 i3 i4 i5 i6 i7

private theorem cert_T_5 {ψ : ℕ → Bool} (H : CodeAvoids ψ)
    (i0 : ψ 0 = true)
    (i1 : ψ 1 = true)
    (i2 : ψ 2 = true)
    (i3 : ψ 20 = false)
    (i4 : ψ 101 = false)
    (i5 : ψ 103 = false)
    (i6 : ψ 121 = true) : False := by
  rcases Bool.eq_false_or_eq_true (ψ 38) with h1 | h1
  · exact cert_T_6 H i0 i1 i2 i3 h1 i4 i5 i6
  · have h2 : ψ 222 = true := tt_of fun e =>
      H 38 103 20 103 20 101 222 rfl false h1 i5 i3 i5 i3 i4 e
    have h3 : ψ 141 = false := ff_of fun e =>
      H 0 141 2 121 0 121 222 rfl true i0 e i2 i6 i0 i6 h2
    have h4 : ψ 139 = false := ff_of fun e =>
      H 2 139 2 121 0 121 222 rfl true i2 e i2 i6 i0 i6 h2
    have h5 : ψ 240 = true := tt_of fun e =>
      H 20 139 38 103 38 101 240 rfl false i3 h4 h1 i5 h1 i4 e
    have h6 : ψ 323 = false := ff_of fun e =>
      H 2 240 2 222 0 222 323 rfl true i2 h5 i2 h2 i0 h2 e
    have h7 : ψ 18 = true := tt_of fun e =>
      H 20 38 20 20 18 20 139 rfl false i3 h1 i3 i3 e i3 h4
    have h8 : ψ 22 = true := tt_of fun e =>
      H 22 38 20 22 20 20 141 rfl false e h1 i3 e i3 i3 h3
    have h9 : ψ 123 = false := ff_of fun e =>
      H 18 123 2 121 0 121 222 rfl true h7 e i2 i6 i0 i6 h2
    have h10 : ψ 119 = false := ff_of fun e =>
      H 22 119 2 121 0 121 222 rfl true h8 e i2 i6 i0 i6 h2
    have h11 : ψ 303 = true := tt_of fun e =>
      H 103 119 101 103 101 101 303 rfl false i5 h10 i4 i5 i4 i4 e
    have h12 : ψ 202 = false := ff_of fun e =>
      H 0 222 2 202 0 202 303 rfl true i0 h2 i2 e i0 e h11
    have h13 : ψ 305 = true := tt_of fun e =>
      H 101 123 103 103 101 103 305 rfl false i4 h9 i5 i5 i4 i5 e
    have h14 : ψ 204 = false := ff_of fun e =>
      H 2 222 2 204 0 204 305 rfl true i2 h2 i2 e i0 e h13
    exact H 38 204 20 204 20 202 323 rfl false h1 h14 i3 h14 i3 h12 h6

private theorem cert_T_4 {ψ : ℕ → Bool} (H : CodeAvoids ψ)
    (i0 : ψ 0 = true)
    (i1 : ψ 1 = true)
    (i2 : ψ 2 = true)
    (i3 : ψ 20 = false)
    (i4 : ψ 101 = false)
    (i5 : ψ 103 = false) : False := by
  rcases Bool.eq_false_or_eq_true (ψ 121) with h1 | h1
  · exact cert_T_5 H i0 i1 i2 i3 i4 i5 h1
  · have h2 : ψ 222 = true := tt_of fun e =>
      H 20 121 20 103 20 101 222 rfl false i3 h1 i3 i5 i3 i4 e
    have h3 : ψ 303 = true := tt_of fun e =>
      H 101 121 101 103 101 101 303 rfl false i4 h1 i4 i5 i4 i4 e
    have h4 : ψ 202 = false := ff_of fun e =>
      H 0 222 2 202 0 202 303 rfl true i0 h2 i2 e i0 e h3
    have h5 : ψ 305 = true := tt_of fun e =>
      H 103 121 103 103 101 103 305 rfl false i5 h1 i5 i5 i4 i5 e
    have h6 : ψ 204 = false := ff_of fun e =>
      H 2 222 2 204 0 204 305 rfl true i2 h2 i2 e i0 e h5
    have h7 : ψ 323 = true := tt_of fun e =>
      H 121 121 20 204 20 202 323 rfl false h1 h1 i3 h6 i3 h4 e
    have h8 : ψ 404 = true := tt_of fun e =>
      H 121 202 101 204 101 202 404 rfl false h1 h4 i4 h6 i4 h4 e
    exact H 0 323 0 305 0 303 404 rfl true i0 h7 i0 h5 i0 h3 h8

private theorem cert_T_10 {ψ : ℕ → Bool} (H : CodeAvoids ψ)
    (i0 : ψ 0 = true)
    (i1 : ψ 1 = true)
    (i2 : ψ 2 = false)
    (i3 : ψ 3 = true)
    (i4 : ψ 21 = false)
    (i5 : ψ 101 = false)
    (i6 : ψ 103 = false) : False := by
  rcases Bool.eq_false_or_eq_true (ψ 102) with h1 | h1
  · have h2 : ψ 20 = false := ff_of fun e =>
      H 1 20 0 3 0 1 102 rfl true i1 e i0 i3 i0 i1 h1
    have h3 : ψ 18 = false := ff_of fun e =>
      H 3 18 0 3 0 1 102 rfl true i3 e i0 i3 i0 i1 h1
    have h4 : ψ 121 = true := tt_of fun e =>
      H 20 20 2 20 2 18 121 rfl false h2 h2 i2 h2 i2 h3 e
    have h5 : ψ 204 = true := tt_of fun e =>
      H 20 103 2 103 2 101 204 rfl false h2 i6 i2 i6 i2 i5 e
    have h6 : ψ 122 = false := ff_of fun e =>
      H 1 122 3 102 1 102 204 rfl true i1 e i3 h1 i1 h1 h5
    have h7 : ψ 120 = false := ff_of fun e =>
      H 3 120 3 102 1 102 204 rfl true i3 e i3 h1 i1 h1 h5
    have h8 : ψ 223 = true := tt_of fun e =>
      H 20 122 2 122 2 120 223 rfl false h2 h6 i2 h6 i2 h7 e
    have h9 : ψ 139 = false := ff_of fun e =>
      H 3 139 3 121 1 121 223 rfl true i3 e i3 h4 i1 h4 h8
    have h10 : ψ 40 = false := ff_of fun e =>
      H 40 102 3 121 1 121 223 rfl true e h1 i3 h4 i1 h4 h8
    exact H 18 40 20 20 18 20 139 rfl false h3 h10 h2 h2 h3 h2 h9
  · have h11 : ψ 204 = true := tt_of fun e =>
      H 21 102 2 103 2 101 204 rfl false i4 h1 i2 i6 i2 i5 e
    rcases Bool.eq_false_or_eq_true (ψ 121) with h12 | h12
    · rcases Bool.eq_false_or_eq_true (ψ 223) with h13 | h13
      · have h14 : ψ 141 = false := ff_of fun e =>
          H 1 141 3 121 1 121 223 rfl true i1 e i3 h12 i1 h12 h13
        have h15 : ψ 139 = false := ff_of fun e =>
          H 3 139 3 121 1 121 223 rfl true i3 e i3 h12 i1 h12 h13
        rcases Bool.eq_false_or_eq_true (ψ 19) with h16 | h16
        · have h17 : ψ 40 = false := ff_of fun e =>
            H 0 40 3 19 1 19 121 rfl true i0 e i3 h16 i1 h16 h12
          have h18 : ψ 20 = false := ff_of fun e =>
            H 20 20 3 19 1 19 121 rfl true e e i3 h16 i1 h16 h12
          exact H 20 40 2 40 20 20 141 rfl false h18 h17 i2 h17 h18 h18 h14
        · have h19 : ψ 37 = true := tt_of fun e =>
            H 21 37 19 21 19 19 139 rfl false i4 e h16 i4 h16 h16 h15
          have h20 : ψ 58 = true := tt_of fun e =>
            H 2 58 21 21 19 21 141 rfl false i2 e i4 i4 h16 i4 h14
          have h21 : ψ 41 = true := tt_of fun e =>
            H 19 41 21 21 19 21 141 rfl false h16 e i4 i4 h16 i4 h14
          have h22 : ψ 30 = true := tt_of fun e =>
            H 30 30 21 21 19 21 141 rfl false e e i4 i4 h16 i4 h14
          have h23 : ψ 159 = false := ff_of fun e =>
            H 37 41 30 30 0 58 159 rfl true h19 h21 h22 h22 i0 h20 e
          have h24 : ψ 222 = true := tt_of fun e =>
            H 2 139 21 102 19 102 222 rfl false i2 h15 i4 h1 h16 h1 e
          have h25 : ψ 105 = false := ff_of fun e =>
            H 37 105 3 121 1 121 223 rfl true h19 e i3 h12 i1 h12 h13
          have h26 : ψ 84 = false := ff_of fun e =>
            H 58 84 3 121 1 121 223 rfl true h20 e i3 h12 i1 h12 h13
          have h27 : ψ 242 = true := tt_of fun e =>
            H 2 159 2 141 2 139 242 rfl false i2 h23 i2 h14 i2 h15 e
          have h28 : ψ 286 = true := tt_of fun e =>
            H 102 103 84 103 84 101 286 rfl false h1 i6 h26 i6 h26 i5 e
          have h29 : ψ 184 = false := ff_of fun e =>
            H 1 204 3 184 1 184 286 rfl true i1 h11 i3 e i1 e h28
          have h30 : ψ 304 = true := tt_of fun e =>
            H 84 139 21 184 19 184 304 rfl false h26 h15 i4 h29 h16 h29 e
          have h31 : ψ 203 = false := ff_of fun e =>
            H 0 223 1 204 0 203 304 rfl true i0 h13 i1 h11 i0 e h30
          have h32 : ψ 202 = false := ff_of fun e =>
            H 0 223 1 204 1 202 304 rfl true i0 h13 i1 h11 i1 e h30
          have h33 : ψ 82 = false := ff_of fun e =>
            H 0 223 1 204 82 121 304 rfl true i0 h13 i1 h11 e h12 h30
          have h34 : ψ 305 = true := tt_of fun e =>
            H 21 203 101 105 2 202 305 rfl false i4 h31 i5 h25 i2 h32 e
          have h35 : ψ 205 = false := ff_of fun e =>
            H 1 223 1 205 0 204 305 rfl true i1 h13 i1 e i0 h11 h34
          have h36 : ψ 322 = true := tt_of fun e =>
            H 82 159 21 202 19 202 322 rfl false h33 h23 i4 h32 h16 h32 e
          have h37 : ψ 221 = false := ff_of fun e =>
            H 37 204 0 223 0 221 322 rfl true h19 h11 i0 h13 i0 e h36
          have h38 : ψ 220 = false := ff_of fun e =>
            H 37 204 0 223 1 220 322 rfl true h19 h11 i0 h13 i1 e h36
          have h39 : ψ 323 = true := tt_of fun e =>
            H 21 221 19 205 2 220 323 rfl false i4 h37 h16 h35 i2 h38 e
          exact H 0 242 1 223 0 222 323 rfl true i0 h27 i1 h13 i0 h24 h39
      · have h40 : ψ 140 = true := tt_of fun e =>
          H 2 140 21 103 21 101 223 rfl false i2 e i4 i6 i4 i5 h13
        have h41 : ψ 39 = true := tt_of fun e =>
          H 39 103 21 103 21 101 223 rfl false e i6 i4 i6 i4 i5 h13
        have h42 : ψ 40 = true := tt_of fun e =>
          H 40 102 21 103 21 101 223 rfl false e h1 i4 i6 i4 i5 h13
        have h43 : ψ 41 = true := tt_of fun e =>
          H 41 101 21 103 21 101 223 rfl false e i5 i4 i6 i4 i5 h13
        have h44 : ψ 19 = false := ff_of fun e =>
          H 0 40 3 19 1 19 121 rfl true i0 h42 i3 e i1 e h12
        have h45 : ψ 59 = false := ff_of fun e =>
          H 0 59 0 41 0 39 140 rfl true i0 e i0 h43 i0 h41 h40
        have h46 : ψ 58 = false := ff_of fun e =>
          H 1 58 0 41 0 39 140 rfl true i1 e i0 h43 i0 h41 h40
        have h47 : ψ 18 = false := ff_of fun e =>
          H 18 41 0 41 0 39 140 rfl true e h43 i0 h43 i0 h41 h40
        have h48 : ψ 141 = true := tt_of fun e =>
          H 2 58 21 21 19 21 141 rfl false i2 h46 i4 i4 h44 i4 e
        have h49 : ψ 60 = false := ff_of fun e =>
          H 0 60 1 41 0 40 141 rfl true i0 e i1 h43 i0 h42 h48
        have h50 : ψ 124 = true := tt_of fun e =>
          H 18 124 21 103 19 103 223 rfl false h47 e i4 i6 h44 i6 h13
        have h51 : ψ 123 = true := tt_of fun e =>
          H 19 123 21 103 19 103 223 rfl false h44 e i4 i6 h44 i6 h13
        have h52 : ψ 83 = true := tt_of fun e =>
          H 59 83 21 103 19 103 223 rfl false h45 e i4 i6 h44 i6 h13
        have h53 : ψ 82 = true := tt_of fun e =>
          H 60 82 21 103 19 103 223 rfl false h49 e i4 i6 h44 i6 h13
        have h54 : ψ 305 = false := ff_of fun e =>
          H 83 141 82 124 0 204 305 rfl true h52 h48 h53 h50 i0 h11 e
        have h55 : ψ 222 = false := ff_of fun e =>
          H 0 141 0 123 0 121 222 rfl true i0 h48 i0 h51 i0 h12 e
        exact H 2 222 103 103 101 103 305 rfl false i2 h55 i6 i6 i5 i6 h54
    · have h56 : ψ 223 = true := tt_of fun e =>
        H 21 121 21 103 21 101 223 rfl false i4 h12 i4 i6 i4 i5 e
      have h57 : ψ 303 = true := tt_of fun e =>
        H 101 121 101 103 101 101 303 rfl false i5 h12 i5 i6 i5 i5 e
      have h58 : ψ 304 = true := tt_of fun e =>
        H 102 121 102 103 101 102 304 rfl false h1 h12 h1 i6 i5 h1 e
      have h59 : ψ 203 = false := ff_of fun e =>
        H 0 223 1 204 0 203 304 rfl true i0 h56 i1 h11 i0 e h58
      have h60 : ψ 202 = false := ff_of fun e =>
        H 0 223 1 204 1 202 304 rfl true i0 h56 i1 h11 i1 e h58
      have h61 : ψ 305 = true := tt_of fun e =>
        H 21 203 103 103 2 202 305 rfl false i4 h59 i6 i6 i2 h60 e
      have h62 : ψ 323 = true := tt_of fun e =>
        H 121 121 21 203 101 121 323 rfl false h12 h12 i4 h59 i5 h12 e
      have h63 : ψ 404 = true := tt_of fun e =>
        H 121 202 102 203 101 202 404 rfl false h12 h60 h1 h59 i5 h60 e
      exact H 0 323 0 305 0 303 404 rfl true i0 h62 i0 h61 i0 h57 h63

private theorem cert_T_9 {ψ : ℕ → Bool} (H : CodeAvoids ψ)
    (i0 : ψ 0 = true)
    (i1 : ψ 1 = true)
    (i2 : ψ 2 = false)
    (i3 : ψ 3 = true)
    (i4 : ψ 21 = false)
    (i5 : ψ 101 = false) : False := by
  rcases Bool.eq_false_or_eq_true (ψ 103) with h1 | h1
  · have h2 : ψ 22 = false := ff_of fun e =>
      H 0 22 1 3 1 1 103 rfl true i0 e i1 i3 i1 i1 h1
    have h3 : ψ 19 = false := ff_of fun e =>
      H 3 19 1 3 1 1 103 rfl true i3 e i1 i3 i1 i1 h1
    have h4 : ψ 11 = false := ff_of fun e =>
      H 11 11 1 3 1 1 103 rfl true e e i1 i3 i1 i1 h1
    have h5 : ψ 122 = true := tt_of fun e =>
      H 19 22 2 21 2 19 122 rfl false h3 h2 i2 i4 i2 h3 e
    have h6 : ψ 123 = true := tt_of fun e =>
      H 21 21 2 22 11 11 123 rfl false i4 i4 i2 h2 h4 h4 e
    have h7 : ψ 205 = false := ff_of fun e =>
      H 1 123 3 103 1 103 205 rfl true i1 h6 i3 h1 i1 h1 e
    rcases Bool.eq_false_or_eq_true (ψ 9) with h8 | h8
    · have h9 : ψ 13 = false := ff_of fun e =>
        H 9 13 1 3 1 1 103 rfl true h8 e i1 i3 i1 i1 h1
      have h10 : ψ 114 = true := tt_of fun e =>
        H 11 22 2 13 2 11 114 rfl false h4 h2 i2 h9 i2 h4 e
      have h11 : ψ 213 = false := ff_of fun e =>
        H 9 123 0 114 9 103 213 rfl true h8 h6 i0 h10 h8 h1 e
      have h12 : ψ 130 = true := tt_of fun e =>
        H 2 130 13 101 11 101 213 rfl false i2 e h9 i5 h4 i5 h11
      have h13 : ψ 121 = true := tt_of fun e =>
        H 11 121 13 101 11 101 213 rfl false h4 e h9 i5 h4 i5 h11
      have h14 : ψ 119 = true := tt_of fun e =>
        H 13 119 13 101 11 101 213 rfl false h9 e h9 i5 h4 i5 h11
      have h15 : ψ 110 = true := tt_of fun e =>
        H 22 110 13 101 11 101 213 rfl false h2 e h9 i5 h4 i5 h11
      have h16 : ψ 31 = true := tt_of fun e =>
        H 31 101 13 101 11 101 213 rfl false e i5 h9 i5 h4 i5 h11
      have h17 : ψ 220 = false := ff_of fun e =>
        H 9 130 0 121 0 119 220 rfl true h8 h12 i0 h13 i0 h14 e
      have h18 : ψ 222 = false := ff_of fun e =>
        H 31 110 0 123 0 121 222 rfl true h16 h15 i0 h6 i0 h13 e
      have h19 : ψ 231 = false := ff_of fun e =>
        H 31 119 9 123 0 130 231 rfl true h16 h14 h8 h6 i0 h12 e
      have h20 : ψ 323 = true := tt_of fun e =>
        H 11 231 2 222 2 220 323 rfl false h4 h19 i2 h18 i2 h17 e
      exact H 119 123 103 121 103 119 323 rfl true h14 h6 h1 h13 h1 h14 h20
    · have h21 : ψ 112 = true := tt_of fun e =>
        H 9 22 2 11 2 9 112 rfl false h8 h2 i2 h4 i2 h8 e
      have h22 : ψ 119 = true := tt_of fun e =>
        H 19 19 9 11 9 9 119 rfl false h3 h3 h8 h4 h8 h8 e
      have h23 : ψ 121 = true := tt_of fun e =>
        H 19 21 11 11 9 11 121 rfl false h3 i4 h4 h4 h8 h4 e
      have h24 : ψ 323 = false := ff_of fun e =>
        H 119 123 103 121 103 119 323 rfl true h22 h6 h1 h23 h1 h22 e
      have h25 : ψ 220 = true := tt_of fun e =>
        H 22 220 19 205 2 220 323 rfl false h2 e h3 h7 i2 e h24
      have h26 : ψ 139 = false := ff_of fun e =>
        H 0 139 0 121 0 119 220 rfl true i0 e i0 h23 i0 h22 h25
      have h27 : ψ 138 = false := ff_of fun e =>
        H 1 138 0 121 0 119 220 rfl true i1 e i0 h23 i0 h22 h25
      have h28 : ψ 18 = false := ff_of fun e =>
        H 18 121 0 121 0 119 220 rfl true e h23 i0 h23 i0 h22 h25
      have h29 : ψ 20 = false := ff_of fun e =>
        H 20 119 0 121 0 119 220 rfl true e h22 i0 h23 i0 h22 h25
      have h30 : ψ 27 = false := ff_of fun e =>
        H 27 112 0 121 0 119 220 rfl true e h21 i0 h23 i0 h22 h25
      have h31 : ψ 36 = false := ff_of fun e =>
        H 36 103 0 121 0 119 220 rfl true e h1 i0 h23 i0 h22 h25
      have h32 : ψ 221 = true := tt_of fun e =>
        H 2 138 21 101 19 101 221 rfl false i2 h27 i4 i5 h3 i5 e
      have h33 : ψ 137 = false := ff_of fun e =>
        H 3 137 0 122 1 119 221 rfl true i3 e i0 h5 i1 h22 h32
      have h34 : ψ 222 = true := tt_of fun e =>
        H 2 139 22 101 20 101 222 rfl false i2 h26 h2 i5 h29 i5 e
      have h35 : ψ 38 = false := ff_of fun e =>
        H 38 103 0 123 0 121 222 rfl true e h1 i0 h6 i0 h23 h34
      exact H 18 38 2 36 9 27 137 rfl false h28 h35 i2 h31 h8 h30 h33
  · exact cert_T_10 H i0 i1 i2 i3 i4 i5 h1

private theorem cert_T_14 {ψ : ℕ → Bool} (H : CodeAvoids ψ)
    (i0 : ψ 0 = true)
    (i1 : ψ 1 = true)
    (i2 : ψ 2 = false)
    (i3 : ψ 3 = false)
    (i4 : ψ 4 = true)
    (i5 : ψ 20 = false)
    (i6 : ψ 101 = false)
    (i7 : ψ 103 = false)
    (i8 : ψ 105 = true)
    (i9 : ψ 121 = true) : False := by
  have h1 : ψ 204 = true := tt_of fun e =>
    H 20 103 2 103 2 101 204 rfl false i5 i7 i2 i7 i2 i6 e
  rcases Bool.eq_false_or_eq_true (ψ 6) with h2 | h2
  · have h3 : ψ 24 = false := ff_of fun e =>
      H 0 24 0 6 0 4 105 rfl true i0 e i0 h2 i0 i4 i8
    have h4 : ψ 23 = false := ff_of fun e =>
      H 1 23 0 6 0 4 105 rfl true i1 e i0 h2 i0 i4 i8
    have h5 : ψ 18 = false := ff_of fun e =>
      H 6 18 0 6 0 4 105 rfl true h2 e i0 h2 i0 i4 i8
    have h6 : ψ 12 = false := ff_of fun e =>
      H 12 12 0 6 0 4 105 rfl true e e i0 h2 i0 i4 i8
    have h7 : ψ 123 = true := tt_of fun e =>
      H 18 24 12 12 2 20 123 rfl false h5 h3 h6 h6 i2 i5 e
    have h8 : ψ 124 = true := tt_of fun e =>
      H 20 23 2 23 3 20 124 rfl false i5 h4 i2 h4 i3 i5 e
    have h9 : ψ 125 = true := tt_of fun e =>
      H 20 24 2 24 12 12 125 rfl false i5 h3 i2 h3 h6 h6 e
    have h10 : ψ 102 = false := ff_of fun e =>
      H 0 123 0 105 1 102 204 rfl true i0 h7 i0 i8 i1 e h1
    have h11 : ψ 99 = false := ff_of fun e =>
      H 0 123 0 105 4 99 204 rfl true i0 h7 i0 i8 i4 e h1
    have h12 : ψ 205 = true := tt_of fun e =>
      H 23 101 3 103 2 102 205 rfl false h4 i6 i3 i7 i2 h10 e
    have h13 : ψ 104 = false := ff_of fun e =>
      H 0 124 1 105 0 104 205 rfl true i0 h8 i1 i8 i0 e h12
    have h14 : ψ 100 = false := ff_of fun e =>
      H 0 124 1 105 4 100 205 rfl true i0 h8 i1 i8 i4 e h12
    have h15 : ψ 206 = true := tt_of fun e =>
      H 23 102 3 104 2 103 206 rfl false h4 h10 i3 h13 i2 i7 e
    have h16 : ψ 107 = false := ff_of fun e =>
      H 0 125 0 107 0 105 206 rfl true i0 h9 i0 e i0 i8 h15
    have h17 : ψ 106 = false := ff_of fun e =>
      H 0 125 1 106 0 105 206 rfl true i0 h9 i1 e i0 i8 h15
    have h18 : ψ 5 = true := tt_of fun e =>
      H 2 23 2 5 2 3 106 rfl false i2 h4 i2 e i2 i3 h17
    have h19 : ψ 202 = true := tt_of fun e =>
      H 18 103 2 101 2 99 202 rfl false h5 i7 i2 i6 i2 h11 e
    have h20 : ψ 19 = false := ff_of fun e =>
      H 5 19 0 6 0 4 105 rfl true h18 e i0 h2 i0 i4 i8
    rcases Bool.eq_false_or_eq_true (ψ 9) with h21 | h21
    · have h22 : ψ 15 = false := ff_of fun e =>
        H 9 15 0 6 0 4 105 rfl true h21 e i0 h2 i0 i4 i8
      have h23 : ψ 116 = true := tt_of fun e =>
        H 12 23 2 15 3 12 116 rfl false h6 h4 i2 h22 i3 h6 e
      have h24 : ψ 94 = false := ff_of fun e =>
        H 0 123 0 105 9 94 204 rfl true i0 h7 i0 i8 h21 e h1
      have h25 : ψ 95 = false := ff_of fun e =>
        H 0 124 1 105 9 95 205 rfl true i0 h8 i1 i8 h21 e h12
      have h26 : ψ 215 = false := ff_of fun e =>
        H 9 125 0 116 9 105 215 rfl true h21 h9 i0 h23 h21 i8 e
      have h27 : ψ 197 = true := tt_of fun e =>
        H 12 104 3 95 2 94 197 rfl false h6 h13 i3 h25 i2 h24 e
      have h28 : ψ 92 = false := ff_of fun e =>
        H 0 116 6 92 4 92 197 rfl true i0 h23 h2 e i4 e h27
      have h29 : ψ 119 = true := tt_of fun e =>
        H 15 119 12 104 12 102 215 rfl false h22 e h6 h13 h6 h10 h26
      have h30 : ψ 111 = true := tt_of fun e =>
        H 23 111 12 104 12 102 215 rfl false h4 e h6 h13 h6 h10 h26
      have h31 : ψ 28 = true := tt_of fun e =>
        H 28 106 12 104 12 102 215 rfl false e h17 h6 h13 h6 h10 h26
      have h32 : ψ 220 = false := ff_of fun e =>
        H 28 111 0 121 0 119 220 rfl true h31 h30 i0 i9 i0 h29 e
      have h33 : ψ 285 = true := tt_of fun e =>
        H 100 104 92 94 92 92 285 rfl false h14 h13 h28 h24 h28 h28 e
      have h34 : ψ 180 = false := ff_of fun e =>
        H 0 204 6 180 4 180 285 rfl true i0 h1 h2 e i4 e h33
      have h35 : ψ 287 = true := tt_of fun e =>
        H 99 107 94 94 92 94 287 rfl false h11 h16 h24 h24 h28 h24 e
      have h36 : ψ 182 = false := ff_of fun e =>
        H 0 206 6 182 4 182 287 rfl true i0 h15 h2 e i4 e h35
      have h37 : ψ 303 = true := tt_of fun e =>
        H 2 220 24 180 20 182 303 rfl false i2 h32 h3 h34 i5 h36 e
      exact H 111 111 0 204 0 202 303 rfl true h30 h30 i0 h1 i0 h19 h37
    · have h38 : ψ 113 = true := tt_of fun e =>
        H 9 23 2 12 3 9 113 rfl false h21 h4 i2 h6 i3 h21 e
      have h39 : ψ 119 = true := tt_of fun e =>
        H 18 20 2 18 9 9 119 rfl false h5 i5 i2 h5 h21 h21 e
      have h40 : ψ 305 = false := ff_of fun e =>
        H 105 119 0 206 0 204 305 rfl true i8 h39 i0 h15 i0 h1 e
      have h41 : ψ 222 = true := tt_of fun e =>
        H 2 222 99 107 100 104 305 rfl false i2 e h11 h16 h14 h13 h40
      have h42 : ψ 215 = true := tt_of fun e =>
        H 9 215 99 107 100 104 305 rfl false h21 e h11 h16 h14 h13 h40
      have h43 : ψ 200 = true := tt_of fun e =>
        H 24 200 99 107 100 104 305 rfl false h3 e h11 h16 h14 h13 h40
      have h44 : ψ 117 = true := tt_of fun e =>
        H 107 117 99 107 100 104 305 rfl false h16 e h11 h16 h14 h13 h40
      have h45 : ψ 112 = true := tt_of fun e =>
        H 112 112 99 107 100 104 305 rfl false e e h11 h16 h14 h13 h40
      have h46 : ψ 128 = false := ff_of fun e =>
        H 6 128 4 112 1 113 215 rfl true h2 e i4 h45 i1 h38 h42
      have h47 : ψ 218 = true := tt_of fun e =>
        H 9 128 18 101 18 99 218 rfl false h21 h46 h5 i6 h5 h11 e
      have h48 : ψ 137 = false := ff_of fun e =>
        H 0 137 0 119 0 117 218 rfl true i0 e i0 h39 i0 h44 h47
      have h49 : ψ 220 = true := tt_of fun e =>
        H 2 137 18 103 18 101 220 rfl false i2 h48 h5 i7 h5 i6 e
      have h50 : ψ 139 = false := ff_of fun e =>
        H 0 139 0 121 0 119 220 rfl true i0 e i0 i9 i0 h39 h49
      have h51 : ψ 141 = false := ff_of fun e =>
        H 0 141 0 123 0 121 222 rfl true i0 e i0 h7 i0 i9 h41
      have h52 : ψ 224 = true := tt_of fun e =>
        H 2 141 18 107 19 104 224 rfl false i2 h51 h5 h16 h20 h13 e
      have h53 : ψ 143 = false := ff_of fun e =>
        H 0 143 0 125 0 123 224 rfl true i0 e i0 h9 i0 h7 h52
      have h54 : ψ 240 = true := tt_of fun e =>
        H 18 141 2 139 2 137 240 rfl false h5 h51 i2 h50 i2 h48 e
      have h55 : ψ 242 = true := tt_of fun e =>
        H 18 143 2 141 2 139 242 rfl false h5 h53 i2 h51 i2 h50 e
      have h56 : ψ 301 = false := ff_of fun e =>
        H 0 220 0 202 0 200 301 rfl true i0 h49 i0 h19 i0 h43 e
      have h57 : ψ 303 = false := ff_of fun e =>
        H 0 222 0 204 0 202 303 rfl true i0 h41 i0 h1 i0 h19 e
      have h58 : ψ 81 = true := tt_of fun e =>
        H 81 143 99 107 100 104 305 rfl false e h53 h11 h16 h14 h13 h40
      have h59 : ψ 321 = false := ff_of fun e =>
        H 0 240 0 222 0 220 321 rfl true i0 h54 i0 h41 i0 h49 e
      have h60 : ψ 404 = true := tt_of fun e =>
        H 2 321 2 303 2 301 404 rfl false i2 h59 i2 h57 i2 h56 e
      exact H 81 242 81 224 81 222 404 rfl true h58 h55 h58 h52 h58 h41 h60
  · have h61 : ψ 107 = true := tt_of fun e =>
      H 6 20 2 6 3 3 107 rfl false h2 i5 i2 h2 i3 i3 e
    have h62 : ψ 206 = false := ff_of fun e =>
      H 4 121 0 107 0 105 206 rfl true i4 i9 i0 h61 i0 i8 e
    have h63 : ψ 123 = true := tt_of fun e =>
      H 2 123 6 101 2 103 206 rfl false i2 e h2 i6 i2 i7 h62
    have h64 : ψ 22 = true := tt_of fun e =>
      H 22 103 6 101 2 103 206 rfl false e i7 h2 i6 i2 i7 h62
    have h65 : ψ 24 = true := tt_of fun e =>
      H 24 101 6 101 2 103 206 rfl false e i6 h2 i6 i2 i7 h62
    have h66 : ψ 5 = false := ff_of fun e =>
      H 0 24 1 5 0 4 105 rfl true i0 h65 i1 e i0 i4 i8
    have h67 : ψ 42 = false := ff_of fun e =>
      H 0 42 0 24 0 22 123 rfl true i0 e i0 h65 i0 h64 h63
    have h68 : ψ 21 = false := ff_of fun e =>
      H 21 21 0 24 0 22 123 rfl true e e i0 h65 i0 h64 h63
    have h69 : ψ 125 = true := tt_of fun e =>
      H 2 42 5 21 3 21 125 rfl false i2 h67 h66 h68 i3 h68 e
    exact H 22 22 4 22 0 24 125 rfl true h64 h64 i4 h64 i0 h65 h69

private theorem cert_T_13 {ψ : ℕ → Bool} (H : CodeAvoids ψ)
    (i0 : ψ 0 = true)
    (i1 : ψ 1 = true)
    (i2 : ψ 2 = false)
    (i3 : ψ 3 = false)
    (i4 : ψ 4 = true)
    (i5 : ψ 101 = false)
    (i6 : ψ 103 = false)
    (i7 : ψ 105 = true)
    (i8 : ψ 121 = true) : False := by
  rcases Bool.eq_false_or_eq_true (ψ 20) with h1 | h1
  · have h2 : ψ 5 = false := ff_of fun e =>
      H 4 20 1 5 0 4 105 rfl true i4 h1 i1 e i0 i4 i7
    have h3 : ψ 22 = false := ff_of fun e =>
      H 20 20 0 22 0 20 121 rfl true h1 h1 i0 e i0 h1 i8
    have h4 : ψ 21 = false := ff_of fun e =>
      H 20 20 1 21 0 20 121 rfl true h1 h1 i1 e i0 h1 i8
    have h5 : ψ 11 = false := ff_of fun e =>
      H 20 20 11 11 0 20 121 rfl true h1 h1 e e i0 h1 i8
    have h6 : ψ 123 = true := tt_of fun e =>
      H 21 21 2 22 11 11 123 rfl false h4 h4 i2 h3 h5 h5 e
    have h7 : ψ 124 = true := tt_of fun e =>
      H 21 22 3 22 2 21 124 rfl false h4 h3 i3 h3 i2 h4 e
    have h8 : ψ 125 = true := tt_of fun e =>
      H 22 22 5 21 2 22 125 rfl false h3 h3 h2 h4 i2 h3 e
    have h9 : ψ 204 = true := tt_of fun e =>
      H 22 101 2 103 2 101 204 rfl false h3 i5 i2 i6 i2 i5 e
    have h10 : ψ 102 = false := ff_of fun e =>
      H 0 123 0 105 1 102 204 rfl true i0 h6 i0 i7 i1 e h9
    have h11 : ψ 99 = false := ff_of fun e =>
      H 0 123 0 105 4 99 204 rfl true i0 h6 i0 i7 i4 e h9
    have h12 : ψ 205 = true := tt_of fun e =>
      H 21 103 3 103 2 102 205 rfl false h4 i6 i3 i6 i2 h10 e
    have h13 : ψ 104 = false := ff_of fun e =>
      H 0 124 1 105 0 104 205 rfl true i0 h7 i1 i7 i0 e h12
    have h14 : ψ 100 = false := ff_of fun e =>
      H 0 124 1 105 4 100 205 rfl true i0 h7 i1 i7 i4 e h12
    have h15 : ψ 206 = true := tt_of fun e =>
      H 21 104 3 104 2 103 206 rfl false h4 h13 i3 h13 i2 i6 e
    have h16 : ψ 107 = false := ff_of fun e =>
      H 0 125 0 107 0 105 206 rfl true i0 h8 i0 e i0 i7 h15
    have h17 : ψ 222 = false := ff_of fun e =>
      H 20 121 0 123 0 121 222 rfl true h1 i8 i0 h6 i0 i8 e
    have h18 : ψ 305 = true := tt_of fun e =>
      H 2 222 99 107 100 104 305 rfl false i2 h17 h11 h16 h14 h13 e
    exact H 20 204 0 206 0 204 305 rfl true h1 h9 i0 h15 i0 h9 h18
  · exact cert_T_14 H i0 i1 i2 i3 i4 h1 i5 i6 i7 i8

private theorem cert_T_12 {ψ : ℕ → Bool} (H : CodeAvoids ψ)
    (i0 : ψ 0 = true)
    (i1 : ψ 1 = true)
    (i2 : ψ 2 = false)
    (i3 : ψ 3 = false)
    (i4 : ψ 4 = true)
    (i5 : ψ 101 = false)
    (i6 : ψ 103 = false)
    (i7 : ψ 105 = true) : False := by
  rcases Bool.eq_false_or_eq_true (ψ 121) with h1 | h1
  · exact cert_T_13 H i0 i1 i2 i3 i4 i5 i6 i7 h1
  · have h2 : ψ 204 = true := tt_of fun e =>
      H 2 121 2 103 2 101 204 rfl false i2 h1 i2 i6 i2 i5 e
    have h3 : ψ 205 = true := tt_of fun e =>
      H 3 121 3 103 3 101 205 rfl false i3 h1 i3 i6 i3 i5 e
    have h4 : ψ 305 = true := tt_of fun e =>
      H 103 121 103 103 101 103 305 rfl false i6 h1 i6 i6 i5 i6 e
    have h5 : ψ 220 = false := ff_of fun e =>
      H 4 220 1 205 0 204 305 rfl true i4 e i1 h3 i0 h2 h4
    have h6 : ψ 20 = false := ff_of fun e =>
      H 20 204 1 205 0 204 305 rfl true e h2 i1 h3 i0 h2 h4
    have h7 : ψ 119 = false := ff_of fun e =>
      H 105 119 1 205 0 204 305 rfl true i7 e i1 h3 i0 h2 h4
    have h8 : ψ 18 = true := tt_of fun e =>
      H 20 20 2 20 2 18 121 rfl false h6 h6 i2 h6 i2 e h1
    have h9 : ψ 99 = false := ff_of fun e =>
      H 18 105 0 105 4 99 204 rfl true h8 i7 i0 i7 i4 e h2
    exact H 20 119 2 119 20 99 220 rfl false h6 h7 i2 h7 h6 h9 h5

private theorem cert_T_11 {ψ : ℕ → Bool} (H : CodeAvoids ψ)
    (i0 : ψ 0 = true)
    (i1 : ψ 1 = true)
    (i2 : ψ 2 = false)
    (i3 : ψ 3 = false)
    (i4 : ψ 4 = true)
    (i5 : ψ 101 = false)
    (i6 : ψ 105 = true) : False := by
  rcases Bool.eq_false_or_eq_true (ψ 103) with h1 | h1
  · have h2 : ψ 22 = false := ff_of fun e =>
      H 0 22 0 4 1 1 103 rfl true i0 e i0 i4 i1 i1 h1
    have h3 : ψ 21 = false := ff_of fun e =>
      H 1 21 0 4 1 1 103 rfl true i1 e i0 i4 i1 i1 h1
    have h4 : ψ 18 = false := ff_of fun e =>
      H 4 18 0 4 1 1 103 rfl true i4 e i0 i4 i1 i1 h1
    have h5 : ψ 11 = false := ff_of fun e =>
      H 11 11 0 4 1 1 103 rfl true e e i0 i4 i1 i1 h1
    have h6 : ψ 121 = true := tt_of fun e =>
      H 18 22 11 11 2 18 121 rfl false h4 h2 h5 h5 i2 h4 e
    have h7 : ψ 123 = true := tt_of fun e =>
      H 21 21 2 22 11 11 123 rfl false h3 h3 i2 h2 h5 h5 e
    have h8 : ψ 204 = false := ff_of fun e =>
      H 0 123 0 105 0 103 204 rfl true i0 h7 i0 i6 i0 h1 e
    have h9 : ψ 102 = true := tt_of fun e =>
      H 22 101 3 102 2 101 204 rfl false h2 i5 i3 e i2 i5 h8
    have h10 : ψ 87 = true := tt_of fun e =>
      H 22 101 18 87 2 101 204 rfl false h2 i5 h4 e i2 i5 h8
    have h11 : ψ 84 = true := tt_of fun e =>
      H 22 101 21 84 2 101 204 rfl false h2 i5 h3 e i2 i5 h8
    have h12 : ψ 83 = true := tt_of fun e =>
      H 22 101 22 83 2 101 204 rfl false h2 i5 h2 e i2 i5 h8
    have h13 : ψ 267 = false := ff_of fun e =>
      H 83 103 84 84 83 83 267 rfl true h12 h1 h11 h11 h12 h12 e
    have h14 : ψ 269 = false := ff_of fun e =>
      H 83 105 83 87 84 84 269 rfl true h12 i6 h12 h10 h11 h11 e
    have h15 : ψ 286 = false := ff_of fun e =>
      H 84 121 84 103 83 102 286 rfl true h11 h6 h11 h1 h12 h9 e
    have h16 : ψ 287 = false := ff_of fun e =>
      H 83 123 83 105 83 103 287 rfl true h12 h7 h12 i6 h12 h1 e
    have h17 : ψ 386 = true := tt_of fun e =>
      H 18 287 18 269 18 267 386 rfl false h4 h16 h4 h14 h4 h13 e
    have h18 : ψ 182 = false := ff_of fun e =>
      H 123 182 105 182 103 182 386 rfl true h7 e i6 e h1 e h17
    have h19 : ψ 184 = false := ff_of fun e =>
      H 0 103 1 84 0 83 184 rfl true i0 h1 i1 h11 i0 h12 e
    have h20 : ψ 186 = false := ff_of fun e =>
      H 0 105 0 87 1 84 186 rfl true i0 i6 i0 h10 i1 h11 e
    have h21 : ψ 203 = false := ff_of fun e =>
      H 1 121 1 103 0 102 203 rfl true i1 h6 i1 h1 i0 h9 e
    have h22 : ψ 285 = true := tt_of fun e =>
      H 18 186 2 184 2 182 285 rfl false h4 h20 i2 h19 i2 h18 e
    have h23 : ψ 183 = false := ff_of fun e =>
      H 83 121 83 103 1 183 285 rfl true h12 h6 h12 h1 i1 e h22
    exact H 2 203 3 184 2 183 286 rfl false i2 h21 i3 h19 i2 h23 h15
  · exact cert_T_12 H i0 i1 i2 i3 i4 i5 h1 i6

private theorem cert_T_18 {ψ : ℕ → Bool} (H : CodeAvoids ψ)
    (i0 : ψ 0 = true)
    (i1 : ψ 1 = true)
    (i2 : ψ 2 = false)
    (i3 : ψ 3 = false)
    (i4 : ψ 4 = false)
    (i5 : ψ 20 = false)
    (i6 : ψ 22 = true)
    (i7 : ψ 101 = false)
    (i8 : ψ 105 = true)
    (i9 : ψ 121 = true) : False := by
  rcases Bool.eq_false_or_eq_true (ψ 40) with h1 | h1
  · have h2 : ψ 19 = false := ff_of fun e =>
      H 0 40 0 22 1 19 121 rfl true i0 h1 i0 i6 i1 e i9
    rcases Bool.eq_false_or_eq_true (ψ 21) with h3 | h3
    · have h4 : ψ 122 = false := ff_of fun e =>
        H 1 40 1 22 0 21 122 rfl true i1 h1 i1 i6 i0 h3 e
      have h5 : ψ 39 = true := tt_of fun e =>
        H 2 39 3 20 2 19 122 rfl false i2 e i3 i5 i2 h2 h4
      have h6 : ψ 38 = true := tt_of fun e =>
        H 3 38 3 20 2 19 122 rfl false i3 e i3 i5 i2 h2 h4
      have h7 : ψ 37 = true := tt_of fun e =>
        H 4 37 3 20 2 19 122 rfl false i4 e i3 i5 i2 h2 h4
      have h8 : ψ 139 = false := ff_of fun e =>
        H 21 37 0 40 0 38 139 rfl true h3 h7 i0 h1 i0 h6 e
      have h9 : ψ 141 = false := ff_of fun e =>
        H 21 39 21 21 0 40 141 rfl true h3 h5 h3 h3 i0 h1 e
      have h10 : ψ 159 = false := ff_of fun e =>
        H 38 40 21 39 21 37 159 rfl true h6 h1 h3 h5 h3 h7 e
      have h11 : ψ 242 = true := tt_of fun e =>
        H 2 159 2 141 2 139 242 rfl false i2 h10 i2 h9 i2 h8 e
      have h12 : ψ 120 = false := ff_of fun e =>
        H 40 121 22 121 21 120 242 rfl true h1 i9 i6 i9 h3 e h11
      have h13 : ψ 119 = false := ff_of fun e =>
        H 40 121 22 121 22 119 242 rfl true h1 i9 i6 i9 i6 e h11
      have h14 : ψ 104 = false := ff_of fun e =>
        H 40 121 22 121 37 104 242 rfl true h1 i9 i6 i9 h7 e h11
      have h15 : ψ 103 = false := ff_of fun e =>
        H 40 121 22 121 38 103 242 rfl true h1 i9 i6 i9 h6 e h11
      have h16 : ψ 102 = false := ff_of fun e =>
        H 40 121 22 121 39 102 242 rfl true h1 i9 i6 i9 h5 e h11
      have h17 : ψ 303 = true := tt_of fun e =>
        H 102 120 101 103 101 101 303 rfl false h16 h12 i7 h15 i7 i7 e
      have h18 : ψ 305 = true := tt_of fun e =>
        H 102 122 102 104 101 103 305 rfl false h16 h4 h16 h14 i7 h15 e
      have h19 : ψ 323 = true := tt_of fun e =>
        H 101 141 102 122 102 120 323 rfl false i7 h9 h16 h4 h16 h12 e
      have h20 : ψ 185 = false := ff_of fun e =>
        H 0 242 39 185 37 185 323 rfl true i0 h11 h5 e h7 e h19
      have h21 : ψ 184 = false := ff_of fun e =>
        H 0 242 40 184 38 184 323 rfl true i0 h11 h1 e h6 e h19
      have h22 : ψ 404 = true := tt_of fun e =>
        H 139 184 120 185 119 184 404 rfl false h8 h21 h12 h20 h13 h21 e
      exact H 0 323 0 305 0 303 404 rfl true i0 h19 i0 h18 i0 h17 h22
    · have h23 : ψ 106 = true := tt_of fun e =>
        H 4 21 3 4 2 3 106 rfl false i4 h3 i3 i4 i2 i3 e
      have h24 : ψ 122 = true := tt_of fun e =>
        H 20 21 2 21 2 19 122 rfl false i5 h3 i2 h3 i2 h2 e
      have h25 : ψ 123 = true := tt_of fun e =>
        H 21 21 3 21 2 20 123 rfl false h3 h3 i3 h3 i2 i5 e
      rcases Bool.eq_false_or_eq_true (ψ 23) with h26 | h26
      · have h27 : ψ 42 = false := ff_of fun e =>
          H 0 42 1 23 0 22 123 rfl true i0 e i1 h26 i0 i6 h25
        have h28 : ψ 41 = false := ff_of fun e =>
          H 1 41 1 23 0 22 123 rfl true i1 e i1 h26 i0 i6 h25
        have h29 : ψ 124 = true := tt_of fun e =>
          H 2 41 4 21 2 21 124 rfl false i2 h28 i4 h3 i2 h3 e
        have h30 : ψ 141 = true := tt_of fun e =>
          H 19 41 21 21 19 21 141 rfl false h2 h28 h3 h3 h2 h3 e
        have h31 : ψ 142 = true := tt_of fun e =>
          H 19 42 2 41 20 21 142 rfl false h2 h27 i2 h28 i5 h3 e
        have h32 : ψ 222 = false := ff_of fun e =>
          H 0 141 0 123 0 121 222 rfl true i0 h30 i0 h25 i0 i9 e
        have h33 : ψ 223 = false := ff_of fun e =>
          H 0 142 0 124 0 122 223 rfl true i0 h31 i0 h29 i0 h24 e
        have h34 : ψ 103 = true := tt_of fun e =>
          H 41 101 21 103 21 101 223 rfl false h28 i7 h3 e h3 i7 h33
        have h35 : ψ 83 = true := tt_of fun e =>
          H 41 101 41 83 21 101 223 rfl false h28 i7 h28 e h3 i7 h33
        have h36 : ψ 82 = true := tt_of fun e =>
          H 41 101 42 82 21 101 223 rfl false h28 i7 h27 e h3 i7 h33
        have h37 : ψ 305 = false := ff_of fun e =>
          H 82 142 82 124 82 122 305 rfl true h36 h31 h36 h29 h36 h24 e
        have h38 : ψ 204 = false := ff_of fun e =>
          H 0 123 0 105 0 103 204 rfl true i0 h25 i0 i8 i0 h34 e
        have h39 : ψ 183 = true := tt_of fun e =>
          H 2 222 2 204 21 183 305 rfl false i2 h32 i2 h38 h3 e h37
        have h40 : ψ 102 = true := tt_of fun e =>
          H 2 222 2 204 102 102 305 rfl false i2 h32 i2 h38 e e h37
        exact H 0 102 1 83 0 82 183 rfl true i0 h40 i1 h35 i0 h36 h39
      · have h41 : ψ 107 = true := tt_of fun e =>
          H 3 23 4 4 2 4 107 rfl false i3 h26 i4 i4 i2 i4 e
        have h42 : ψ 124 = true := tt_of fun e =>
          H 20 23 2 23 2 21 124 rfl false i5 h26 i2 h26 i2 h3 e
        have h43 : ψ 125 = true := tt_of fun e =>
          H 21 23 3 23 3 21 125 rfl false h3 h26 i3 h26 i3 h3 e
        have h44 : ψ 206 = false := ff_of fun e =>
          H 0 125 0 107 0 105 206 rfl true i0 h43 i0 h41 i0 i8 e
        have h45 : ψ 104 = true := tt_of fun e =>
          H 21 104 3 104 4 101 206 rfl false h3 e i3 e i4 i7 h44
        have h46 : ψ 205 = false := ff_of fun e =>
          H 0 124 0 106 0 104 205 rfl true i0 h42 i0 h23 i0 h45 e
        have h47 : ψ 103 = true := tt_of fun e =>
          H 23 101 3 103 3 101 205 rfl false h26 i7 i3 e i3 i7 h46
        have h48 : ψ 87 = true := tt_of fun e =>
          H 23 101 19 87 3 101 205 rfl false h26 i7 h2 e i3 i7 h46
        have h49 : ψ 85 = true := tt_of fun e =>
          H 23 101 21 85 3 101 205 rfl false h26 i7 h3 e i3 i7 h46
        have h50 : ψ 83 = true := tt_of fun e =>
          H 23 101 23 83 3 101 205 rfl false h26 i7 h26 e i3 i7 h46
        have h51 : ψ 287 = false := ff_of fun e =>
          H 83 123 83 105 83 103 287 rfl true h50 h25 h50 i8 h50 h47 e
        have h52 : ψ 184 = false := ff_of fun e =>
          H 0 103 0 85 0 83 184 rfl true i0 h47 i0 h49 i0 h50 e
        have h53 : ψ 186 = false := ff_of fun e =>
          H 0 105 0 87 0 85 186 rfl true i0 i8 i0 h48 i0 h49 e
        have h54 : ψ 204 = false := ff_of fun e =>
          H 0 123 0 105 0 103 204 rfl true i0 h25 i0 i8 i0 h47 e
        exact H 2 204 2 186 2 184 287 rfl false i2 h54 i2 h53 i2 h52 h51
  · have h55 : ψ 123 = true := tt_of fun e =>
      H 2 40 4 20 2 20 123 rfl false i2 h1 i4 i5 i2 i5 e
    have h56 : ψ 141 = true := tt_of fun e =>
      H 20 40 2 40 20 20 141 rfl false i5 h1 i2 h1 i5 i5 e
    have h57 : ψ 222 = false := ff_of fun e =>
      H 0 141 0 123 0 121 222 rfl true i0 h56 i0 h55 i0 i9 e
    have h58 : ψ 119 = true := tt_of fun e =>
      H 40 101 4 119 20 101 222 rfl false h1 i7 i4 e i5 i7 h57
    have h59 : ψ 103 = true := tt_of fun e =>
      H 40 101 20 103 20 101 222 rfl false h1 i7 i5 e i5 i7 h57
    have h60 : ψ 83 = true := tt_of fun e =>
      H 40 101 40 83 20 101 222 rfl false h1 i7 h1 e i5 i7 h57
    have h61 : ψ 303 = false := ff_of fun e =>
      H 103 119 83 121 83 119 303 rfl true h59 h58 h60 i9 h60 h58 e
    have h62 : ψ 323 = false := ff_of fun e =>
      H 119 123 83 141 103 119 323 rfl true h58 h55 h60 h56 h59 h58 e
    have h63 : ψ 204 = false := ff_of fun e =>
      H 0 123 0 105 0 103 204 rfl true i0 h55 i0 i8 i0 h59 e
    have h64 : ψ 202 = true := tt_of fun e =>
      H 20 202 2 202 101 101 303 rfl false i5 e i2 e i7 i7 h61
    have h65 : ψ 18 = true := tt_of fun e =>
      H 20 222 2 222 18 204 323 rfl false i5 h57 i2 h57 e h63 h62
    exact H 0 121 0 103 18 83 202 rfl true i0 i9 i0 h59 h65 h60 h64

private theorem cert_T_17 {ψ : ℕ → Bool} (H : CodeAvoids ψ)
    (i0 : ψ 0 = true)
    (i1 : ψ 1 = true)
    (i2 : ψ 2 = false)
    (i3 : ψ 3 = false)
    (i4 : ψ 4 = false)
    (i5 : ψ 20 = false)
    (i6 : ψ 22 = true)
    (i7 : ψ 101 = false)
    (i8 : ψ 105 = true) : False := by
  rcases Bool.eq_false_or_eq_true (ψ 121) with h1 | h1
  · exact cert_T_18 H i0 i1 i2 i3 i4 i5 i6 i7 i8 h1
  · have h2 : ψ 18 = true := tt_of fun e =>
      H 20 20 2 20 2 18 121 rfl false i5 i5 i2 i5 i2 e h1
    have h3 : ψ 204 = true := tt_of fun e =>
      H 2 121 4 101 2 101 204 rfl false i2 h1 i4 i7 i2 i7 e
    have h4 : ψ 103 = false := ff_of fun e =>
      H 18 105 0 105 0 103 204 rfl true h2 i8 i0 i8 i0 e h3
    have h5 : ψ 102 = false := ff_of fun e =>
      H 18 105 0 105 1 102 204 rfl true h2 i8 i0 i8 i1 e h3
    have h6 : ψ 81 = false := ff_of fun e =>
      H 18 105 0 105 22 81 204 rfl true h2 i8 i0 i8 i6 e h3
    have h7 : ψ 205 = true := tt_of fun e =>
      H 3 121 3 103 2 102 205 rfl false i3 h1 i3 h4 i2 h5 e
    have h8 : ψ 206 = true := tt_of fun e =>
      H 4 121 4 103 2 103 206 rfl false i4 h1 i4 h4 i2 h4 e
    have h9 : ψ 222 = true := tt_of fun e =>
      H 20 121 2 121 20 101 222 rfl false i5 h1 i2 h1 i5 i7 e
    have h10 : ψ 303 = true := tt_of fun e =>
      H 101 121 101 103 81 121 303 rfl false i7 h1 i7 h4 h6 h1 e
    have h11 : ψ 202 = false := ff_of fun e =>
      H 0 222 0 204 0 202 303 rfl true i0 h9 i0 h3 i0 e h10
    have h12 : ψ 201 = false := ff_of fun e =>
      H 0 222 0 204 1 201 303 rfl true i0 h9 i0 h3 i1 e h10
    have h13 : ψ 304 = true := tt_of fun e =>
      H 102 121 3 202 2 201 304 rfl false h5 h1 i3 h11 i2 h12 e
    have h14 : ψ 203 = false := ff_of fun e =>
      H 1 222 0 205 0 203 304 rfl true i1 h9 i0 h7 i0 e h13
    have h15 : ψ 305 = true := tt_of fun e =>
      H 103 121 3 203 2 202 305 rfl false h4 h1 i3 h14 i2 h11 e
    exact H 18 206 0 206 0 204 305 rfl true h2 h8 i0 h8 i0 h3 h15

private theorem cert_T_16 {ψ : ℕ → Bool} (H : CodeAvoids ψ)
    (i0 : ψ 0 = true)
    (i1 : ψ 1 = true)
    (i2 : ψ 2 = false)
    (i3 : ψ 3 = false)
    (i4 : ψ 4 = false)
    (i5 : ψ 22 = true)
    (i6 : ψ 101 = false)
    (i7 : ψ 105 = true) : False := by
  rcases Bool.eq_false_or_eq_true (ψ 20) with h1 | h1
  · have h2 : ψ 121 = false := ff_of fun e =>
      H 20 20 0 22 0 20 121 rfl true h1 h1 i0 i5 i0 h1 e
    have h3 : ψ 204 = true := tt_of fun e =>
      H 2 121 4 101 2 101 204 rfl false i2 h2 i4 i6 i2 i6 e
    have h4 : ψ 103 = false := ff_of fun e =>
      H 20 103 0 105 0 103 204 rfl true h1 e i0 i7 i0 e h3
    have h5 : ψ 205 = true := tt_of fun e =>
      H 3 121 3 103 3 101 205 rfl false i3 h2 i3 h4 i3 i6 e
    have h6 : ψ 104 = false := ff_of fun e =>
      H 20 104 1 105 0 104 205 rfl true h1 e i1 i7 i0 e h5
    have h7 : ψ 206 = true := tt_of fun e =>
      H 4 121 3 104 2 103 206 rfl false i4 h2 i3 h6 i2 h4 e
    have h8 : ψ 303 = true := tt_of fun e =>
      H 101 121 101 103 101 101 303 rfl false i6 h2 i6 h4 i6 i6 e
    have h9 : ψ 202 = false := ff_of fun e =>
      H 20 202 0 204 0 202 303 rfl true h1 e i0 h3 i0 e h8
    have h10 : ψ 305 = true := tt_of fun e =>
      H 103 121 4 202 2 202 305 rfl false h4 h2 i4 h9 i2 h9 e
    exact H 20 204 0 206 0 204 305 rfl true h1 h3 i0 h7 i0 h3 h10
  · exact cert_T_17 H i0 i1 i2 i3 i4 h1 i5 i6 i7

private theorem cert_T_15 {ψ : ℕ → Bool} (H : CodeAvoids ψ)
    (i0 : ψ 0 = true)
    (i1 : ψ 1 = true)
    (i2 : ψ 2 = false)
    (i3 : ψ 3 = false)
    (i4 : ψ 4 = false)
    (i5 : ψ 101 = false)
    (i6 : ψ 105 = true) : False := by
  rcases Bool.eq_false_or_eq_true (ψ 22) with h1 | h1
  · exact cert_T_16 H i0 i1 i2 i3 i4 h1 i5 i6
  · have h2 : ψ 107 = true := tt_of fun e =>
      H 4 22 4 4 2 4 107 rfl false i4 h1 i4 i4 i2 i4 e
    have h3 : ψ 125 = true := tt_of fun e =>
      H 22 22 4 22 2 22 125 rfl false h1 h1 i4 h1 i2 h1 e
    have h4 : ψ 204 = true := tt_of fun e =>
      H 22 101 4 101 2 101 204 rfl false h1 i5 i4 i5 i2 i5 e
    have h5 : ψ 206 = false := ff_of fun e =>
      H 0 125 0 107 0 105 206 rfl true i0 h3 i0 h2 i0 i6 e
    have h6 : ψ 103 = true := tt_of fun e =>
      H 22 103 4 103 4 101 206 rfl false h1 e i4 e i4 i5 h5
    have h7 : ψ 123 = false := ff_of fun e =>
      H 0 123 0 105 0 103 204 rfl true i0 e i0 i6 i0 h6 h4
    have h8 : ψ 122 = false := ff_of fun e =>
      H 1 122 0 105 0 103 204 rfl true i1 e i0 i6 i0 h6 h4
    have h9 : ψ 18 = false := ff_of fun e =>
      H 18 105 0 105 0 103 204 rfl true e i6 i0 i6 i0 h6 h4
    have h10 : ψ 20 = false := ff_of fun e =>
      H 20 103 0 105 0 103 204 rfl true e h6 i0 i6 i0 h6 h4
    have h11 : ψ 85 = true := tt_of fun e =>
      H 2 123 22 85 4 101 206 rfl false i2 h7 h1 e i4 i5 h5
    have h12 : ψ 224 = true := tt_of fun e =>
      H 20 123 2 123 22 101 224 rfl false h10 h7 i2 h7 h1 i5 e
    have h13 : ψ 38 = false := ff_of fun e =>
      H 38 105 0 125 38 85 224 rfl true e i6 i0 h3 e h11 h12
    exact H 3 38 3 20 3 18 122 rfl false i3 h13 i3 h10 i3 h9 h8

private theorem cert_T_19 {ψ : ℕ → Bool} (H : CodeAvoids ψ)
    (i0 : ψ 0 = true)
    (i1 : ψ 1 = false)
    (i2 : ψ 2 = true)
    (i3 : ψ 20 = false)
    (i4 : ψ 101 = true) : False := by
  have h1 : ψ 18 = false := ff_of fun e =>
    H 2 18 0 2 0 0 101 rfl true i2 e i0 i2 i0 i0 i4
  have h2 : ψ 10 = false := ff_of fun e =>
    H 10 10 0 2 0 0 101 rfl true e e i0 i2 i0 i0 i4
  rcases Bool.eq_false_or_eq_true (ψ 11) with h3 | h3
  · have h4 : ψ 9 = false := ff_of fun e =>
      H 9 11 0 2 0 0 101 rfl true e h3 i0 i2 i0 i0 i4
    have h5 : ψ 103 = false := ff_of fun e =>
      H 11 11 2 2 0 2 103 rfl true h3 h3 i2 i2 i0 i2 e
    have h6 : ψ 119 = true := tt_of fun e =>
      H 18 20 10 10 9 9 119 rfl false h1 i3 h2 h2 h4 h4 e
    have h7 : ψ 202 = false := ff_of fun e =>
      H 2 119 2 101 0 101 202 rfl true i2 h6 i2 i4 i0 i4 e
    have h8 : ψ 83 = true := tt_of fun e =>
      H 18 103 20 83 18 83 202 rfl false h1 h5 i3 e h1 e h7
    have h9 : ψ 184 = false := ff_of fun e =>
      H 2 101 2 83 0 83 184 rfl true i2 i4 i2 h8 i0 h8 e
    have h10 : ψ 303 = true := tt_of fun e =>
      H 20 202 20 184 18 184 303 rfl false i3 h7 i3 h9 h1 h9 e
    have h11 : ψ 121 = false := ff_of fun e =>
      H 101 121 83 121 83 119 303 rfl true i4 e h8 e h8 h6 h10
    have h12 : ψ 21 = true := tt_of fun e =>
      H 20 20 1 21 10 10 121 rfl false i3 i3 i1 e h2 h2 h11
    have h13 : ψ 4 = true := tt_of fun e =>
      H 20 20 4 18 10 10 121 rfl false i3 i3 e h1 h2 h2 h11
    have h14 : ψ 13 = true := tt_of fun e =>
      H 20 20 9 13 10 10 121 rfl false i3 i3 h4 e h2 h2 h11
    have h15 : ψ 12 = true := tt_of fun e =>
      H 20 20 10 12 10 10 121 rfl false i3 i3 h2 e h2 h2 h11
    have h16 : ψ 123 = false := ff_of fun e =>
      H 21 21 11 13 11 11 123 rfl true h12 h12 h3 h14 h3 h3 e
    have h17 : ψ 204 = false := ff_of fun e =>
      H 4 119 4 101 2 101 204 rfl true h13 h6 h13 i4 i2 i4 e
    have h18 : ψ 213 = false := ff_of fun e =>
      H 13 119 13 101 11 101 213 rfl true h14 h6 h14 i4 h3 i4 e
    have h19 : ψ 222 = true := tt_of fun e =>
      H 18 123 20 103 18 103 222 rfl false h1 h16 i3 h5 h1 h5 e
    have h20 : ψ 141 = false := ff_of fun e =>
      H 0 141 4 119 2 119 222 rfl true i0 e h13 h6 i2 h6 h19
    have h21 : ψ 139 = false := ff_of fun e =>
      H 2 139 4 119 2 119 222 rfl true i2 e h13 h6 i2 h6 h19
    have h22 : ψ 137 = false := ff_of fun e =>
      H 4 137 4 119 2 119 222 rfl true h13 e h13 h6 i2 h6 h19
    have h23 : ψ 130 = false := ff_of fun e =>
      H 11 130 4 119 2 119 222 rfl true h3 e h13 h6 i2 h6 h19
    have h24 : ψ 129 = false := ff_of fun e =>
      H 12 129 4 119 2 119 222 rfl true h15 e h13 h6 i2 h6 h19
    have h25 : ψ 128 = false := ff_of fun e =>
      H 13 128 4 119 2 119 222 rfl true h14 e h13 h6 i2 h6 h19
    have h26 : ψ 22 = false := ff_of fun e =>
      H 22 119 4 119 2 119 222 rfl true e h6 h13 h6 i2 h6 h19
    have h27 : ψ 223 = true := tt_of fun e =>
      H 1 141 1 123 1 121 223 rfl false i1 h20 i1 h16 i1 h11 e
    have h28 : ψ 23 = false := ff_of fun e =>
      H 23 119 23 101 21 101 223 rfl true e h6 e i4 h12 i4 h27
    have h29 : ψ 230 = true := tt_of fun e =>
      H 10 139 1 130 1 128 230 rfl false h2 h21 i1 h23 i1 h25 e
    have h30 : ψ 231 = true := tt_of fun e =>
      H 9 141 9 123 1 129 231 rfl false h4 h20 h4 h16 i1 h24 e
    have h31 : ψ 150 = false := ff_of fun e =>
      H 0 150 13 119 11 119 231 rfl true i0 e h14 h6 h3 h6 h30
    have h32 : ψ 148 = false := ff_of fun e =>
      H 2 148 13 119 11 119 231 rfl true i2 e h14 h6 h3 h6 h30
    have h33 : ψ 138 = false := ff_of fun e =>
      H 12 138 13 119 11 119 231 rfl true h15 e h14 h6 h3 h6 h30
    have h34 : ψ 31 = false := ff_of fun e =>
      H 31 119 13 119 11 119 231 rfl true e h6 h14 h6 h3 h6 h30
    have h35 : ψ 232 = true := tt_of fun e =>
      H 1 150 10 123 1 130 232 rfl false i1 h31 h2 h16 i1 h23 e
    have h36 : ψ 239 = true := tt_of fun e =>
      H 10 148 1 139 1 137 239 rfl false h2 h32 i1 h21 i1 h22 e
    have h37 : ψ 240 = true := tt_of fun e =>
      H 9 150 18 123 1 138 240 rfl false h4 h31 h1 h16 i1 h33 e
    have h38 : ψ 102 = false := ff_of fun e =>
      H 0 222 102 102 83 119 303 rfl true i0 h19 e e h8 h6 h10
    have h39 : ψ 304 = true := tt_of fun e =>
      H 10 213 1 204 1 202 304 rfl false h2 h18 i1 h17 i1 h7 e
    have h40 : ψ 203 = false := ff_of fun e =>
      H 0 223 2 203 0 203 304 rfl true i0 h27 i2 e i0 e h39
    have h41 : ψ 201 = false := ff_of fun e =>
      H 0 223 4 201 2 201 304 rfl true i0 h27 h13 e i2 e h39
    have h42 : ψ 311 = true := tt_of fun e =>
      H 102 128 9 203 9 201 311 rfl false h38 h25 h4 h40 h4 h41 e
    have h43 : ψ 210 = false := ff_of fun e =>
      H 0 230 2 210 0 210 311 rfl true i0 h29 i2 e i0 e h42
    have h44 : ψ 208 = false := ff_of fun e =>
      H 0 230 4 208 2 208 311 rfl true i0 h29 h13 e i2 e h42
    have h45 : ψ 312 = true := tt_of fun e =>
      H 18 213 9 204 1 210 312 rfl false h1 h18 h4 h17 i1 h43 e
    have h46 : ψ 211 = false := ff_of fun e =>
      H 0 231 2 211 0 211 312 rfl true i0 h30 i2 e i0 e h45
    have h47 : ψ 313 = true := tt_of fun e =>
      H 22 210 1 213 1 211 313 rfl false h26 h43 i1 h18 i1 h46 e
    have h48 : ψ 212 = false := ff_of fun e =>
      H 0 232 2 212 0 212 313 rfl true i0 h35 i2 e i0 e h47
    have h49 : ψ 320 = true := tt_of fun e =>
      H 31 208 9 212 9 210 320 rfl false h34 h44 h4 h48 h4 h43 e
    have h50 : ψ 219 = false := ff_of fun e =>
      H 0 239 2 219 0 219 320 rfl true i0 h36 i2 e i0 e h49
    have h51 : ψ 217 = false := ff_of fun e =>
      H 0 239 4 217 2 217 320 rfl true i0 h36 h13 e i2 e h49
    have h52 : ψ 321 = true := tt_of fun e =>
      H 23 217 9 213 1 219 321 rfl false h28 h51 h4 h18 i1 h50 e
    exact H 0 240 0 222 101 119 321 rfl true i0 h37 i0 h19 i4 h6 h52
  · have h53 : ψ 121 = true := tt_of fun e =>
      H 20 20 11 11 10 10 121 rfl false i3 i3 h3 h3 h2 h2 e
    have h54 : ψ 202 = false := ff_of fun e =>
      H 0 121 2 101 0 101 202 rfl true i0 h53 i2 i4 i0 i4 e
    rcases Bool.eq_false_or_eq_true (ψ 83) with h55 | h55
    · have h56 : ψ 184 = false := ff_of fun e =>
        H 2 101 2 83 0 83 184 rfl true i2 i4 i2 h55 i0 h55 e
      have h57 : ψ 303 = true := tt_of fun e =>
        H 20 202 20 184 18 184 303 rfl false i3 h54 i3 h56 h1 h56 e
      exact H 101 121 83 121 101 101 303 rfl true i4 h53 h55 h53 i4 i4 h57
    · have h58 : ψ 111 = true := tt_of fun e =>
        H 10 111 20 83 18 83 202 rfl false h2 e i3 h55 h1 h55 h54
      have h59 : ψ 103 = true := tt_of fun e =>
        H 18 103 20 83 18 83 202 rfl false h1 e i3 h55 h1 h55 h54
      have h60 : ψ 38 = true := tt_of fun e =>
        H 38 83 20 83 18 83 202 rfl false e h55 i3 h55 h1 h55 h54
      have h61 : ψ 204 = false := ff_of fun e =>
        H 2 121 2 103 0 103 204 rfl true i2 h53 i2 h59 i0 h59 e
      have h62 : ψ 222 = false := ff_of fun e =>
        H 38 103 2 121 0 121 222 rfl true h60 h59 i2 h53 i0 h53 e
      have h63 : ψ 313 = true := tt_of fun e =>
        H 10 222 10 204 10 202 313 rfl false h2 h62 h2 h61 h2 h54 e
      exact H 111 121 103 111 101 111 313 rfl true h58 h53 h59 h58 i4 h58 h63

private theorem cert_T_22 {ψ : ℕ → Bool} (H : CodeAvoids ψ)
    (i0 : ψ 0 = true)
    (i1 : ψ 1 = false)
    (i2 : ψ 2 = true)
    (i3 : ψ 3 = true)
    (i4 : ψ 20 = false)
    (i5 : ψ 101 = false)
    (i6 : ψ 103 = false)
    (i7 : ψ 121 = true) : False := by
  rcases Bool.eq_false_or_eq_true (ψ 38) with h1 | h1
  · rcases Bool.eq_false_or_eq_true (ψ 18) with h2 | h2
    · have h3 : ψ 119 = false := ff_of fun e =>
        H 0 38 2 18 0 18 119 rfl true i0 h1 i2 h2 i0 h2 e
      have h4 : ψ 22 = false := ff_of fun e =>
        H 2 38 0 22 2 18 121 rfl true i2 h1 i0 e i2 h2 i7
      have h5 : ψ 19 = false := ff_of fun e =>
        H 2 38 3 19 2 18 121 rfl true i2 h1 i3 e i2 h2 i7
      have h6 : ψ 4 = false := ff_of fun e =>
        H 2 38 4 18 2 18 121 rfl true i2 h1 e h2 i2 h2 i7
      have h7 : ψ 122 = true := tt_of fun e =>
        H 19 22 1 22 1 20 122 rfl false h5 h4 i1 h4 i1 i4 e
      have h8 : ψ 23 = false := ff_of fun e =>
        H 3 38 0 23 3 18 122 rfl true i3 h1 i0 e i3 h2 h7
      have h9 : ψ 21 = false := ff_of fun e =>
        H 3 38 2 21 3 18 122 rfl true i3 h1 i2 e i3 h2 h7
      have h10 : ψ 123 = true := tt_of fun e =>
        H 19 23 1 23 1 21 123 rfl false h5 h8 i1 h8 i1 h9 e
      have h11 : ψ 137 = false := ff_of fun e =>
        H 18 38 0 38 18 18 137 rfl true h2 h1 i0 h1 h2 h2 e
      have h12 : ψ 221 = true := tt_of fun e =>
        H 21 119 19 103 1 119 221 rfl false h9 h3 h5 i6 i1 h3 e
      have h13 : ψ 120 = false := ff_of fun e =>
        H 18 122 0 122 0 120 221 rfl true h2 h7 i0 h7 i0 e h12
      have h14 : ψ 222 = true := tt_of fun e =>
        H 4 137 4 119 1 120 222 rfl false h6 h11 h6 h3 i1 h13 e
      exact H 18 123 0 123 0 121 222 rfl true h2 h10 i0 h10 i0 i7 h14
    · rcases Bool.eq_false_or_eq_true (ψ 222) with h15 | h15
      · have h16 : ψ 141 = false := ff_of fun e =>
          H 0 141 2 121 0 121 222 rfl true i0 e i2 i7 i0 i7 h15
        have h17 : ψ 139 = false := ff_of fun e =>
          H 2 139 2 121 0 121 222 rfl true i2 e i2 i7 i0 i7 h15
        have h18 : ψ 138 = false := ff_of fun e =>
          H 3 138 2 121 0 121 222 rfl true i3 e i2 i7 i0 i7 h15
        have h19 : ψ 323 = false := ff_of fun e =>
          H 121 121 2 222 0 222 323 rfl true i7 i7 i2 h15 i0 h15 e
        have h20 : ψ 57 = true := tt_of fun e =>
          H 1 57 20 20 18 20 139 rfl false i1 e i4 i4 h2 i4 h17
        have h21 : ψ 40 = true := tt_of fun e =>
          H 18 40 20 20 18 20 139 rfl false h2 e i4 i4 h2 i4 h17
        have h22 : ψ 29 = true := tt_of fun e =>
          H 29 29 20 20 18 20 139 rfl false e e i4 i4 h2 i4 h17
        have h23 : ψ 159 = false := ff_of fun e =>
          H 38 40 3 57 29 29 159 rfl true h1 h21 i3 h20 h22 h22 e
        have h24 : ψ 220 = true := tt_of fun e =>
          H 1 138 18 103 18 101 220 rfl false i1 h18 h2 i6 h2 i5 e
        have h25 : ψ 112 = false := ff_of fun e =>
          H 29 112 2 121 0 121 222 rfl true h22 e i2 i7 i0 i7 h15
        have h26 : ψ 84 = false := ff_of fun e =>
          H 57 84 2 121 0 121 222 rfl true h20 e i2 i7 i0 i7 h15
        have h27 : ψ 241 = true := tt_of fun e =>
          H 1 159 1 141 1 139 241 rfl false i1 h23 i1 h16 i1 h17 e
        have h28 : ψ 303 = true := tt_of fun e =>
          H 84 138 101 103 101 101 303 rfl false h26 h18 i5 i6 i5 i5 e
        have h29 : ψ 202 = false := ff_of fun e =>
          H 0 222 2 202 0 202 303 rfl true i0 h15 i2 e i0 e h28
        have h30 : ψ 305 = true := tt_of fun e =>
          H 112 112 103 103 101 103 305 rfl false h25 h25 i6 i6 i5 i6 e
        have h31 : ψ 204 = false := ff_of fun e =>
          H 2 222 2 204 0 204 305 rfl true i2 h15 i2 e i0 e h30
        have h32 : ψ 321 = true := tt_of fun e =>
          H 101 139 18 204 18 202 321 rfl false i5 h17 h2 h31 h2 h29 e
        have h33 : ψ 240 = false := ff_of fun e =>
          H 0 240 0 222 0 220 321 rfl true i0 e i0 h15 i0 h24 h32
        have h34 : ψ 120 = false := ff_of fun e =>
          H 120 120 0 222 0 220 321 rfl true e e i0 h15 i0 h24 h32
        have h35 : ψ 322 = true := tt_of fun e =>
          H 1 240 84 139 101 120 322 rfl false i1 h33 h26 h17 i5 h34 e
        have h36 : ψ 221 = false := ff_of fun e =>
          H 0 241 3 220 0 221 322 rfl true i0 h27 i3 h24 i0 e h35
        exact H 101 141 20 204 1 221 323 rfl false i5 h16 i4 h31 i1 h36 h19
      · have h37 : ψ 140 = true := tt_of fun e =>
          H 1 140 20 103 18 103 222 rfl false i1 e i4 i6 h2 i6 h15
        have h38 : ψ 123 = true := tt_of fun e =>
          H 18 123 20 103 18 103 222 rfl false h2 e i4 i6 h2 i6 h15
        have h39 : ψ 40 = true := tt_of fun e =>
          H 40 101 20 103 18 103 222 rfl false e i5 i4 i6 h2 i6 h15
        have h40 : ψ 224 = false := ff_of fun e =>
          H 3 140 2 123 0 123 224 rfl true i3 h37 i2 h38 i0 h38 e
        have h41 : ψ 22 = false := ff_of fun e =>
          H 2 40 2 22 0 22 123 rfl true i2 h39 i2 e i0 e h38
        have h42 : ψ 119 = true := tt_of fun e =>
          H 22 119 20 103 18 103 222 rfl false h41 e i4 i6 h2 i6 h15
        have h43 : ψ 142 = true := tt_of fun e =>
          H 1 142 22 103 20 103 224 rfl false i1 e h41 i6 i4 i6 h40
        have h44 : ψ 125 = true := tt_of fun e =>
          H 18 125 22 103 20 103 224 rfl false h2 e h41 i6 i4 i6 h40
        have h45 : ψ 42 = true := tt_of fun e =>
          H 42 101 22 103 20 103 224 rfl false e i5 h41 i6 i4 i6 h40
        have h46 : ψ 24 = false := ff_of fun e =>
          H 2 42 2 24 0 24 125 rfl true i2 h45 i2 e i0 e h44
        have h47 : ψ 61 = false := ff_of fun e =>
          H 0 61 3 40 3 38 142 rfl true i0 e i3 h39 i3 h1 h43
        have h48 : ψ 19 = false := ff_of fun e =>
          H 19 42 3 40 3 38 142 rfl true e h45 i3 h39 i3 h1 h43
        have h49 : ψ 143 = true := tt_of fun e =>
          H 1 61 20 24 18 24 143 rfl false i1 h47 i4 h46 h2 h46 e
        have h50 : ψ 60 = false := ff_of fun e =>
          H 2 60 2 42 0 42 143 rfl true i2 e i2 h45 i0 h45 h49
        have h51 : ψ 203 = true := tt_of fun e =>
          H 19 103 1 103 1 101 203 rfl false h48 i6 i1 i6 i1 i5 e
        have h52 : ψ 102 = false := ff_of fun e =>
          H 3 119 2 102 0 102 203 rfl true i3 h42 i2 e i0 e h51
        have h53 : ψ 81 = true := tt_of fun e =>
          H 60 81 20 103 18 103 222 rfl false h50 e i4 i6 h2 i6 h15
        have h54 : ψ 304 = true := tt_of fun e =>
          H 1 222 102 103 101 102 304 rfl false i1 h15 h52 i6 i5 h52 e
        exact H 81 142 2 203 0 203 304 rfl true h53 h43 i2 h51 i0 h51 h54
  · have h55 : ψ 222 = true := tt_of fun e =>
      H 38 103 20 103 20 101 222 rfl false h1 i6 i4 i6 i4 i5 e
    have h56 : ψ 141 = false := ff_of fun e =>
      H 0 141 2 121 0 121 222 rfl true i0 e i2 i7 i0 i7 h55
    have h57 : ψ 139 = false := ff_of fun e =>
      H 2 139 2 121 0 121 222 rfl true i2 e i2 i7 i0 i7 h55
    have h58 : ψ 138 = false := ff_of fun e =>
      H 3 138 2 121 0 121 222 rfl true i3 e i2 i7 i0 i7 h55
    have h59 : ψ 240 = true := tt_of fun e =>
      H 20 139 38 103 1 138 240 rfl false i4 h57 h1 i6 i1 h58 e
    have h60 : ψ 323 = false := ff_of fun e =>
      H 2 240 2 222 0 222 323 rfl true i2 h59 i2 h55 i0 h55 e
    have h61 : ψ 18 = true := tt_of fun e =>
      H 20 38 20 20 18 20 139 rfl false i4 h1 i4 i4 e i4 h57
    have h62 : ψ 19 = true := tt_of fun e =>
      H 20 38 20 20 19 19 139 rfl false i4 h1 i4 i4 e e h57
    have h63 : ψ 22 = true := tt_of fun e =>
      H 22 38 20 22 20 20 141 rfl false e h1 i4 e i4 i4 h56
    have h64 : ψ 123 = false := ff_of fun e =>
      H 18 123 2 121 0 121 222 rfl true h61 e i2 i7 i0 i7 h55
    have h65 : ψ 122 = false := ff_of fun e =>
      H 19 122 2 121 0 121 222 rfl true h62 e i2 i7 i0 i7 h55
    have h66 : ψ 119 = false := ff_of fun e =>
      H 22 119 2 121 0 121 222 rfl true h63 e i2 i7 i0 i7 h55
    have h67 : ψ 241 = true := tt_of fun e =>
      H 38 122 1 141 1 139 241 rfl false h1 h65 i1 h56 i1 h57 e
    have h68 : ψ 142 = false := ff_of fun e =>
      H 18 142 0 142 19 121 241 rfl true h61 e i0 e h62 i7 h67
    have h69 : ψ 303 = true := tt_of fun e =>
      H 103 119 101 103 101 101 303 rfl false i6 h66 i5 i6 i5 i5 e
    have h70 : ψ 202 = false := ff_of fun e =>
      H 0 222 2 202 0 202 303 rfl true i0 h55 i2 e i0 e h69
    have h71 : ψ 305 = true := tt_of fun e =>
      H 101 123 103 103 101 103 305 rfl false i5 h64 i6 i6 i5 i6 e
    have h72 : ψ 204 = false := ff_of fun e =>
      H 2 222 2 204 0 204 305 rfl true i2 h55 i2 e i0 e h71
    have h73 : ψ 321 = true := tt_of fun e =>
      H 38 202 20 202 101 119 321 rfl false h1 h70 i4 h70 i5 h66 e
    have h74 : ψ 220 = false := ff_of fun e =>
      H 0 240 0 222 0 220 321 rfl true i0 h59 i0 h55 i0 e h73
    have h75 : ψ 99 = false := ff_of fun e =>
      H 0 240 0 222 99 121 321 rfl true i0 h59 i0 h55 e i7 h73
    have h76 : ψ 322 = true := tt_of fun e =>
      H 99 142 101 122 1 220 322 rfl false h75 h68 i5 h65 i1 h74 e
    have h77 : ψ 221 = false := ff_of fun e =>
      H 0 241 2 221 0 221 322 rfl true i0 h67 i2 e i0 e h76
    exact H 38 204 20 204 1 221 323 rfl false h1 h72 i4 h72 i1 h77 h60

private theorem cert_T_21 {ψ : ℕ → Bool} (H : CodeAvoids ψ)
    (i0 : ψ 0 = true)
    (i1 : ψ 1 = false)
    (i2 : ψ 2 = true)
    (i3 : ψ 20 = false)
    (i4 : ψ 101 = false)
    (i5 : ψ 103 = false)
    (i6 : ψ 121 = true) : False := by
  rcases Bool.eq_false_or_eq_true (ψ 3) with h1 | h1
  · exact cert_T_22 H i0 i1 i2 h1 i3 i4 i5 i6
  · have h2 : ψ 21 = true := tt_of fun e =>
      H 1 21 1 3 1 1 103 rfl false i1 e i1 h1 i1 i1 i5
    have h3 : ψ 19 = true := tt_of fun e =>
      H 3 19 1 3 1 1 103 rfl false h1 e i1 h1 i1 i1 i5
    have h4 : ψ 11 = true := tt_of fun e =>
      H 11 11 1 3 1 1 103 rfl false e e i1 h1 i1 i1 i5
    have h5 : ψ 18 = false := ff_of fun e =>
      H 19 21 11 11 2 18 121 rfl true h3 h2 h4 h4 i2 e i6
    have h6 : ψ 9 = false := ff_of fun e =>
      H 19 21 11 11 9 11 121 rfl true h3 h2 h4 h4 e h4 i6
    have h7 : ψ 10 = false := ff_of fun e =>
      H 19 21 11 11 10 10 121 rfl true h3 h2 h4 h4 e e i6
    have h8 : ψ 13 = true := tt_of fun e =>
      H 9 13 1 3 1 1 103 rfl false h6 e i1 h1 i1 i1 i5
    have h9 : ψ 12 = true := tt_of fun e =>
      H 10 12 1 3 1 1 103 rfl false h7 e i1 h1 i1 i1 i5
    have h10 : ψ 111 = true := tt_of fun e =>
      H 10 20 3 9 1 9 111 rfl false h7 i3 h1 h6 i1 h6 e
    have h11 : ψ 112 = false := ff_of fun e =>
      H 12 19 0 13 0 11 112 rfl true h9 h3 i0 h8 i0 h4 e
    have h12 : ψ 113 = false := ff_of fun e =>
      H 11 21 2 12 0 12 113 rfl true h4 h2 i2 h9 i0 h9 e
    have h13 : ψ 119 = true := tt_of fun e =>
      H 18 20 10 10 9 9 119 rfl false h5 i3 h7 h7 h6 h6 e
    have h14 : ψ 211 = true := tt_of fun e =>
      H 18 112 9 103 9 101 211 rfl false h5 h11 h6 i5 h6 i4 e
    have h15 : ψ 110 = false := ff_of fun e =>
      H 11 119 2 110 0 110 211 rfl true h4 h13 i2 e i0 e h14
    have h16 : ψ 212 = true := tt_of fun e =>
      H 18 113 1 112 1 110 212 rfl false h5 h12 i1 h11 i1 h15 e
    exact H 12 119 2 111 0 111 212 rfl true h9 h13 i2 h10 i0 h10 h16

private theorem cert_T_20 {ψ : ℕ → Bool} (H : CodeAvoids ψ)
    (i0 : ψ 0 = true)
    (i1 : ψ 1 = false)
    (i2 : ψ 2 = true)
    (i3 : ψ 20 = false)
    (i4 : ψ 101 = false)
    (i5 : ψ 103 = false) : False := by
  rcases Bool.eq_false_or_eq_true (ψ 121) with h1 | h1
  · exact cert_T_21 H i0 i1 i2 i3 i4 i5 h1
  · have h2 : ψ 222 = true := tt_of fun e =>
      H 20 121 20 103 20 101 222 rfl false i3 h1 i3 i5 i3 i4 e
    have h3 : ψ 303 = true := tt_of fun e =>
      H 101 121 101 103 101 101 303 rfl false i4 h1 i4 i5 i4 i4 e
    have h4 : ψ 202 = false := ff_of fun e =>
      H 0 222 2 202 0 202 303 rfl true i0 h2 i2 e i0 e h3
    have h5 : ψ 305 = true := tt_of fun e =>
      H 103 121 103 103 101 103 305 rfl false i5 h1 i5 i5 i4 i5 e
    have h6 : ψ 204 = false := ff_of fun e =>
      H 2 222 2 204 0 204 305 rfl true i2 h2 i2 e i0 e h5
    have h7 : ψ 323 = true := tt_of fun e =>
      H 121 121 20 204 20 202 323 rfl false h1 h1 i3 h6 i3 h4 e
    have h8 : ψ 404 = true := tt_of fun e =>
      H 121 202 101 204 101 202 404 rfl false h1 h4 i4 h6 i4 h4 e
    exact H 0 323 0 305 0 303 404 rfl true i0 h7 i0 h5 i0 h3 h8

private theorem cert_T_28 {ψ : ℕ → Bool} (H : CodeAvoids ψ)
    (i0 : ψ 0 = true)
    (i1 : ψ 1 = false)
    (i2 : ψ 2 = false)
    (i3 : ψ 3 = true)
    (i4 : ψ 4 = true)
    (i5 : ψ 5 = true)
    (i6 : ψ 81 = true)
    (i7 : ψ 100 = false)
    (i8 : ψ 101 = false)
    (i9 : ψ 103 = true)
    (i10 : ψ 104 = false)
    (i11 : ψ 105 = false)
    (i12 : ψ 107 = false)
    (i13 : ψ 206 = true) : False := by
  rcases Bool.eq_false_or_eq_true (ψ 120) with h1 | h1
  · have h2 : ψ 102 = false := ff_of fun e =>
      H 5 120 4 103 3 102 206 rfl true i5 h1 i4 i9 i3 e i13
    have h3 : ψ 24 = false := ff_of fun e =>
      H 5 120 4 103 24 81 206 rfl true i5 h1 i4 i9 e i6 i13
    have h4 : ψ 205 = true := tt_of fun e =>
      H 24 100 1 105 2 102 205 rfl false h3 i7 i1 i11 i2 h2 e
    have h5 : ψ 99 = false := ff_of fun e =>
      H 4 120 3 103 5 99 205 rfl true i4 h1 i3 i9 i5 e h4
    have h6 : ψ 23 = false := ff_of fun e =>
      H 4 120 3 103 23 81 205 rfl true i4 h1 i3 i9 e i6 h4
    have h7 : ψ 203 = true := tt_of fun e =>
      H 23 99 2 102 1 101 203 rfl false h6 h5 i2 h2 i1 i8 e
    have h8 : ψ 304 = false := ff_of fun e =>
      H 103 120 0 205 0 203 304 rfl true i9 h1 i0 h4 i0 h7 e
    have h9 : ψ 222 = true := tt_of fun e =>
      H 1 222 100 105 99 104 304 rfl false i1 e i7 i11 h5 i10 h8
    have h10 : ψ 221 = true := tt_of fun e =>
      H 2 221 100 105 99 104 304 rfl false i2 e i7 i11 h5 i10 h8
    have h11 : ψ 124 = true := tt_of fun e =>
      H 99 124 100 105 99 104 304 rfl false h5 e i7 i11 h5 i10 h8
    have h12 : ψ 123 = true := tt_of fun e =>
      H 100 123 100 105 99 104 304 rfl false i7 e i7 i11 h5 i10 h8
    have h13 : ψ 122 = true := tt_of fun e =>
      H 101 122 100 105 99 104 304 rfl false i8 e i7 i11 h5 i10 h8
    have h14 : ψ 121 = true := tt_of fun e =>
      H 102 121 100 105 99 104 304 rfl false h2 e i7 i11 h5 i10 h8
    have h15 : ψ 118 = true := tt_of fun e =>
      H 105 118 100 105 99 104 304 rfl false i11 e i7 i11 h5 i10 h8
    have h16 : ψ 322 = false := ff_of fun e =>
      H 118 123 103 120 0 221 322 rfl true h15 h12 i9 h1 i0 h10 e
    have h17 : ψ 140 = false := ff_of fun e =>
      H 0 140 0 122 0 120 221 rfl true i0 e i0 h13 i0 h1 h10
    have h18 : ψ 18 = false := ff_of fun e =>
      H 18 122 0 122 0 120 221 rfl true e h13 i0 h13 i0 h1 h10
    have h19 : ψ 19 = false := ff_of fun e =>
      H 19 121 0 122 0 120 221 rfl true e h14 i0 h13 i0 h1 h10
    have h20 : ψ 141 = false := ff_of fun e =>
      H 0 141 0 123 0 121 222 rfl true i0 e i0 h12 i0 h14 h9
    have h21 : ψ 223 = true := tt_of fun e =>
      H 1 141 19 105 18 104 223 rfl false i1 h20 h19 i11 h18 i10 e
    have h22 : ψ 142 = false := ff_of fun e =>
      H 0 142 0 124 0 122 223 rfl true i0 e i0 h11 i0 h13 h21
    have h23 : ψ 224 = true := tt_of fun e =>
      H 1 142 18 107 18 105 224 rfl false i1 h22 h18 i12 h18 i11 e
    have h24 : ψ 143 = false := ff_of fun e =>
      H 0 143 3 122 0 123 224 rfl true i0 e i3 h13 i0 h12 h23
    have h25 : ψ 242 = true := tt_of fun e =>
      H 18 143 1 142 1 140 242 rfl false h18 h24 i1 h22 i1 h17 e
    have h26 : ψ 302 = false := ff_of fun e =>
      H 0 221 0 203 81 120 302 rfl true i0 h10 i0 h7 i6 h1 e
    have h27 : ψ 404 = true := tt_of fun e =>
      H 1 322 1 304 1 302 404 rfl false i1 h16 i1 h8 i1 h26 e
    exact H 81 242 81 224 81 222 404 rfl true i6 h25 i6 h23 i6 h9 h27
  · have h28 : ψ 202 = true := tt_of fun e =>
      H 1 120 2 101 1 100 202 rfl false i1 h1 i2 i8 i1 i7 e
    have h29 : ψ 301 = true := tt_of fun e =>
      H 100 120 101 101 100 100 301 rfl false i7 h1 i8 i8 i7 i7 e
    have h30 : ψ 305 = true := tt_of fun e =>
      H 104 120 101 105 100 104 305 rfl false i10 h1 i8 i11 i7 i10 e
    rcases Bool.eq_false_or_eq_true (ψ 18) with h31 | h31
    · have h32 : ψ 83 = false := ff_of fun e =>
        H 18 103 0 103 18 83 202 rfl true h31 i9 i0 i9 h31 e h28
      have h33 : ψ 20 = false := ff_of fun e =>
        H 18 103 0 103 20 81 202 rfl true h31 i9 i0 i9 e i6 h28
      have h34 : ψ 221 = true := tt_of fun e =>
        H 20 120 2 120 20 100 221 rfl false h33 h1 i2 h1 h33 i7 e
      have h35 : ψ 200 = false := ff_of fun e =>
        H 18 202 0 202 0 200 301 rfl true h31 h28 i0 h28 i0 e h29
      have h36 : ψ 119 = false := ff_of fun e =>
        H 18 202 0 202 81 119 301 rfl true h31 h28 i0 h28 i6 e h29
      have h37 : ψ 302 = true := tt_of fun e =>
        H 101 120 83 120 1 200 302 rfl false i8 h1 h32 h1 i1 h35 e
      have h38 : ψ 198 = false := ff_of fun e =>
        H 0 221 5 198 3 198 302 rfl true i0 h34 i5 e i3 e h37
      have h39 : ψ 304 = true := tt_of fun e =>
        H 104 119 100 105 83 120 304 rfl false i10 h36 i7 i11 h32 h1 e
      have h40 : ψ 201 = false := ff_of fun e =>
        H 3 221 0 206 3 201 305 rfl true i3 h34 i0 i13 i3 e h30
      have h41 : ψ 199 = false := ff_of fun e =>
        H 3 221 0 206 5 199 305 rfl true i3 h34 i0 i13 i5 e h30
      have h42 : ψ 102 = false := ff_of fun e =>
        H 3 221 0 206 102 102 305 rfl true i3 h34 i0 i13 e e h30
      have h43 : ψ 319 = true := tt_of fun e =>
        H 119 119 20 200 20 198 319 rfl false h36 h36 h33 h35 h33 h38 e
      have h44 : ψ 320 = true := tt_of fun e =>
        H 119 120 20 201 20 199 320 rfl false h36 h1 h33 h40 h33 h41 e
      have h45 : ψ 219 = false := ff_of fun e =>
        H 18 221 0 221 0 219 320 rfl true h31 h34 i0 h34 i0 e h44
      have h46 : ψ 138 = false := ff_of fun e =>
        H 18 221 0 221 81 138 320 rfl true h31 h34 i0 h34 i6 e h44
      have h47 : ψ 321 = true := tt_of fun e =>
        H 102 138 102 120 1 219 321 rfl false h42 h46 h42 h1 i1 h45 e
      have h48 : ψ 222 = false := ff_of fun e =>
        H 18 222 0 222 18 202 321 rfl true h31 e i0 e h31 h28 h47
      have h49 : ψ 382 = true := tt_of fun e =>
        H 100 201 83 200 83 198 382 rfl false i7 h40 h32 h35 h32 h38 e
      have h50 : ψ 281 = false := ff_of fun e =>
        H 0 301 81 202 0 281 382 rfl true i0 h29 i6 h28 i0 e h49
      have h51 : ψ 383 = true := tt_of fun e =>
        H 83 219 83 201 1 281 383 rfl false h32 h45 h32 h40 i1 h50 e
      have h52 : ψ 279 = false := ff_of fun e =>
        H 0 302 5 279 3 279 383 rfl true i0 h37 i5 e i3 e h51
      have h53 : ψ 400 = true := tt_of fun e =>
        H 100 219 20 281 20 279 400 rfl false i7 h45 h33 h50 h33 h52 e
      have h54 : ψ 299 = false := ff_of fun e =>
        H 0 319 0 301 0 299 400 rfl true i0 h43 i0 h29 i0 e h53
      have h55 : ψ 401 = true := tt_of fun e =>
        H 101 219 83 219 1 299 401 rfl false i8 h45 h32 h45 i1 h54 e
      have h56 : ψ 300 = false := ff_of fun e =>
        H 0 320 0 302 0 300 401 rfl true i0 h44 i0 h37 i0 e h55
      have h57 : ψ 402 = true := tt_of fun e =>
        H 102 219 102 201 1 300 402 rfl false h42 h45 h42 h40 i1 h56 e
      have h58 : ψ 303 = false := ff_of fun e =>
        H 0 321 0 303 0 301 402 rfl true i0 h47 i0 e i0 h29 h57
      have h59 : ψ 403 = true := tt_of fun e =>
        H 100 222 1 303 2 300 403 rfl false i7 h48 i1 h58 i2 h56 e
      exact H 3 319 0 304 0 302 403 rfl true i3 h43 i0 h39 i0 h37 h59
    · have h60 : ψ 204 = true := tt_of fun e =>
        H 18 105 1 104 2 101 204 rfl false h31 i11 i1 i10 i2 i8 e
      have h61 : ψ 20 = false := ff_of fun e =>
        H 20 204 0 206 0 204 305 rfl true e h60 i0 i13 i0 h60 h30
      have h62 : ψ 22 = false := ff_of fun e =>
        H 22 202 0 206 0 204 305 rfl true e h28 i0 i13 i0 h60 h30
      have h63 : ψ 121 = false := ff_of fun e =>
        H 103 121 0 206 0 204 305 rfl true i9 e i0 i13 i0 h60 h30
      exact H 18 22 2 20 2 18 121 rfl false h31 h62 i2 h61 i2 h31 h63

private theorem cert_T_27 {ψ : ℕ → Bool} (H : CodeAvoids ψ)
    (i0 : ψ 0 = true)
    (i1 : ψ 1 = false)
    (i2 : ψ 2 = false)
    (i3 : ψ 3 = true)
    (i4 : ψ 4 = true)
    (i5 : ψ 5 = true)
    (i6 : ψ 100 = false)
    (i7 : ψ 101 = false)
    (i8 : ψ 103 = true)
    (i9 : ψ 104 = false)
    (i10 : ψ 105 = false)
    (i11 : ψ 107 = false)
    (i12 : ψ 206 = true) : False := by
  rcases Bool.eq_false_or_eq_true (ψ 81) with h1 | h1
  · exact cert_T_28 H i0 i1 i2 i3 i4 i5 h1 i6 i7 i8 i9 i10 i11 i12
  · have h2 : ψ 287 = true := tt_of fun e =>
      H 101 105 81 107 81 105 287 rfl false i7 i10 h1 i11 h1 i10 e
    have h3 : ψ 183 = false := ff_of fun e =>
      H 0 206 5 183 3 183 287 rfl true i0 i12 i5 e i3 e h2
    have h4 : ψ 83 = true := tt_of fun e =>
      H 1 101 1 83 1 81 183 rfl false i1 i7 i1 e i1 h1 h3
    have h5 : ψ 82 = true := tt_of fun e =>
      H 1 101 2 82 1 81 183 rfl false i1 i7 i2 e i1 h1 h3
    have h6 : ψ 184 = false := ff_of fun e =>
      H 0 103 3 82 0 83 184 rfl true i0 i8 i3 h5 i0 h4 e
    have h7 : ψ 187 = false := ff_of fun e =>
      H 3 103 5 83 3 83 187 rfl true i3 i8 i5 h4 i3 h4 e
    have h8 : ψ 22 = false := ff_of fun e =>
      H 22 103 4 103 22 83 206 rfl true e i8 i4 i8 e h4 i12
    have h9 : ψ 283 = true := tt_of fun e =>
      H 101 101 1 183 81 101 283 rfl false i7 i7 i1 h3 h1 i7 e
    have h10 : ψ 285 = true := tt_of fun e =>
      H 100 104 2 184 1 183 285 rfl false i6 i9 i2 h6 i1 h3 e
    have h11 : ψ 102 = false := ff_of fun e =>
      H 102 102 83 103 82 102 285 rfl true e e h4 i8 h5 e h10
    have h12 : ψ 185 = false := ff_of fun e =>
      H 0 206 3 185 83 103 287 rfl true i0 i12 i3 e h4 i8 h2
    have h13 : ψ 367 = true := tt_of fun e =>
      H 101 185 81 187 81 185 367 rfl false i7 h12 h1 h7 h1 h12 e
    have h14 : ψ 263 = false := ff_of fun e =>
      H 3 283 5 263 3 263 367 rfl true i3 h9 i5 e i3 e h13
    have h15 : ψ 84 = true := tt_of fun e =>
      H 1 102 1 84 2 81 184 rfl false i1 h11 i1 e i2 h1 h6
    have h16 : ψ 203 = true := tt_of fun e =>
      H 22 100 2 102 1 101 203 rfl false h8 i6 i2 h11 i1 i7 e
    have h17 : ψ 205 = true := tt_of fun e =>
      H 22 102 1 105 2 102 205 rfl false h8 h11 i1 i10 i2 h11 e
    have h18 : ψ 163 = true := tt_of fun e =>
      H 81 101 1 163 81 81 263 rfl false h1 i7 i1 e h1 h1 h14
    have h19 : ψ 284 = true := tt_of fun e =>
      H 101 102 1 184 81 102 284 rfl false i7 h11 i1 h6 h1 h11 e
    have h20 : ψ 20 = false := ff_of fun e =>
      H 0 203 82 103 20 163 284 rfl true i0 h16 h5 i8 e h18 h19
    have h21 : ψ 286 = true := tt_of fun e =>
      H 20 185 2 185 1 184 286 rfl false h20 h12 i2 h12 i1 h6 e
    exact H 0 205 84 103 82 103 286 rfl true i0 h17 h15 i8 h5 i8 h21

private theorem cert_T_26 {ψ : ℕ → Bool} (H : CodeAvoids ψ)
    (i0 : ψ 0 = true)
    (i1 : ψ 1 = false)
    (i2 : ψ 2 = false)
    (i3 : ψ 3 = true)
    (i4 : ψ 4 = true)
    (i5 : ψ 5 = true)
    (i6 : ψ 100 = false)
    (i7 : ψ 103 = true)
    (i8 : ψ 104 = false)
    (i9 : ψ 105 = false)
    (i10 : ψ 107 = false)
    (i11 : ψ 206 = true) : False := by
  rcases Bool.eq_false_or_eq_true (ψ 101) with h1 | h1
  · have h2 : ψ 125 = false := ff_of fun e =>
      H 0 125 4 103 4 101 206 rfl true i0 e i4 i7 i4 h1 i11
    have h3 : ψ 22 = false := ff_of fun e =>
      H 22 103 4 103 4 101 206 rfl true e i7 i4 i7 i4 h1 i11
    have h4 : ψ 24 = false := ff_of fun e =>
      H 24 101 4 103 4 101 206 rfl true e h1 i4 i7 i4 h1 i11
    exact H 22 22 2 24 2 22 125 rfl false h3 h3 i2 h4 i2 h3 h2
  · exact cert_T_27 H i0 i1 i2 i3 i4 i5 i6 h1 i7 i8 i9 i10 i11

private theorem cert_T_25 {ψ : ℕ → Bool} (H : CodeAvoids ψ)
    (i0 : ψ 0 = true)
    (i1 : ψ 1 = false)
    (i2 : ψ 2 = false)
    (i3 : ψ 3 = true)
    (i4 : ψ 4 = true)
    (i5 : ψ 5 = true)
    (i6 : ψ 103 = true)
    (i7 : ψ 104 = false)
    (i8 : ψ 105 = false)
    (i9 : ψ 107 = false)
    (i10 : ψ 206 = true) : False := by
  rcases Bool.eq_false_or_eq_true (ψ 100) with h1 | h1
  · have h2 : ψ 125 = false := ff_of fun e =>
      H 0 125 4 103 5 100 206 rfl true i0 e i4 i6 i5 h1 i10
    have h3 : ψ 22 = false := ff_of fun e =>
      H 22 103 4 103 5 100 206 rfl true e i6 i4 i6 i5 h1 i10
    have h4 : ψ 25 = false := ff_of fun e =>
      H 25 100 4 103 5 100 206 rfl true e h1 i4 i6 i5 h1 i10
    exact H 22 22 1 25 2 22 125 rfl false h3 h3 i1 h4 i2 h3 h2
  · exact cert_T_26 H i0 i1 i2 i3 i4 i5 h1 i6 i7 i8 i9 i10

private theorem cert_T_24 {ψ : ℕ → Bool} (H : CodeAvoids ψ)
    (i0 : ψ 0 = true)
    (i1 : ψ 1 = false)
    (i2 : ψ 2 = false)
    (i3 : ψ 3 = true)
    (i4 : ψ 4 = true)
    (i5 : ψ 5 = true)
    (i6 : ψ 103 = true)
    (i7 : ψ 104 = false)
    (i8 : ψ 105 = false)
    (i9 : ψ 107 = false) : False := by
  rcases Bool.eq_false_or_eq_true (ψ 206) with h1 | h1
  · exact cert_T_25 H i0 i1 i2 i3 i4 i5 i6 i7 i8 i9 h1
  · have h2 : ψ 123 = true := tt_of fun e =>
      H 2 123 2 105 1 104 206 rfl false i2 e i2 i8 i1 i7 h1
    have h3 : ψ 18 = true := tt_of fun e =>
      H 18 107 2 105 1 104 206 rfl false e i9 i2 i8 i1 i7 h1
    have h4 : ψ 21 = true := tt_of fun e =>
      H 21 104 2 105 1 104 206 rfl false e i7 i2 i8 i1 i7 h1
    exact H 21 21 3 21 4 18 123 rfl true h4 h4 i3 h4 i4 h3 h2

private theorem cert_T_23 {ψ : ℕ → Bool} (H : CodeAvoids ψ)
    (i0 : ψ 0 = true)
    (i1 : ψ 1 = false)
    (i2 : ψ 2 = false)
    (i3 : ψ 3 = true)
    (i4 : ψ 4 = true)
    (i5 : ψ 5 = true)
    (i6 : ψ 103 = true)
    (i7 : ψ 105 = false)
    (i8 : ψ 107 = false) : False := by
  rcases Bool.eq_false_or_eq_true (ψ 104) with h1 | h1
  · have h2 : ψ 23 = false := ff_of fun e =>
      H 0 23 0 5 0 3 104 rfl true i0 e i0 i5 i0 i3 h1
    have h3 : ψ 20 = false := ff_of fun e =>
      H 3 20 0 5 0 3 104 rfl true i3 e i0 i5 i0 i3 h1
    have h4 : ψ 19 = false := ff_of fun e =>
      H 4 19 0 5 0 3 104 rfl true i4 e i0 i5 i0 i3 h1
    have h5 : ψ 18 = false := ff_of fun e =>
      H 5 18 0 5 0 3 104 rfl true i5 e i0 i5 i0 i3 h1
    have h6 : ψ 121 = true := tt_of fun e =>
      H 20 20 2 20 1 19 121 rfl false h3 h3 i2 h3 i1 h4 e
    have h7 : ψ 123 = true := tt_of fun e =>
      H 19 23 1 23 2 20 123 rfl false h4 h2 i1 h2 i2 h3 e
    have h8 : ψ 205 = false := ff_of fun e =>
      H 3 121 3 103 0 104 205 rfl true i3 h6 i3 i6 i0 h1 e
    have h9 : ψ 102 = true := tt_of fun e =>
      H 19 105 1 105 2 102 205 rfl false h4 i7 i1 i7 i2 e h8
    have h10 : ψ 86 = true := tt_of fun e =>
      H 19 105 1 105 18 86 205 rfl false h4 i7 i1 i7 h5 e h8
    have h11 : ψ 85 = true := tt_of fun e =>
      H 19 105 1 105 19 85 205 rfl false h4 i7 i1 i7 h4 e h8
    have h12 : ψ 84 = true := tt_of fun e =>
      H 19 105 1 105 20 84 205 rfl false h4 i7 i1 i7 h3 e h8
    have h13 : ψ 81 = true := tt_of fun e =>
      H 19 105 1 105 23 81 205 rfl false h4 i7 i1 i7 h2 e h8
    have h14 : ψ 266 = false := ff_of fun e =>
      H 81 104 81 86 81 84 266 rfl true h13 h1 h13 h10 h13 h12 e
    have h15 : ψ 268 = false := ff_of fun e =>
      H 84 103 84 85 81 86 268 rfl true h12 i6 h12 h11 h13 h10 e
    have h16 : ψ 285 = false := ff_of fun e =>
      H 81 123 84 102 81 103 285 rfl true h13 h7 h12 h9 h13 i6 e
    have h17 : ψ 286 = false := ff_of fun e =>
      H 84 121 84 103 81 104 286 rfl true h12 h6 h12 i6 h13 h1 e
    have h18 : ψ 368 = true := tt_of fun e =>
      H 1 286 1 268 1 266 368 rfl false i1 h17 i1 h15 i1 h14 e
    have h19 : ψ 183 = false := ff_of fun e =>
      H 104 183 86 183 84 183 368 rfl true h1 e h10 e h12 e h18
    have h20 : ψ 185 = false := ff_of fun e =>
      H 0 104 0 86 0 84 185 rfl true i0 h1 i0 h10 i0 h12 e
    have h21 : ψ 186 = false := ff_of fun e =>
      H 3 102 3 84 0 85 186 rfl true i3 h9 i3 h12 i0 h11 e
    exact H 18 186 1 185 1 183 285 rfl false h5 h21 i1 h20 i1 h19 h16
  · exact cert_T_24 H i0 i1 i2 i3 i4 i5 i6 h1 i7 i8

private theorem cert_T_29 {ψ : ℕ → Bool} (H : CodeAvoids ψ)
    (i0 : ψ 0 = true)
    (i1 : ψ 1 = false)
    (i2 : ψ 2 = false)
    (i3 : ψ 3 = true)
    (i4 : ψ 4 = true)
    (i5 : ψ 5 = false)
    (i6 : ψ 103 = true)
    (i7 : ψ 105 = false)
    (i8 : ψ 107 = false) : False := by
  have h1 : ψ 23 = true := tt_of fun e =>
    H 1 23 1 5 2 2 105 rfl false i1 e i1 i5 i2 i2 i7
  have h2 : ψ 22 = true := tt_of fun e =>
    H 2 22 1 5 2 2 105 rfl false i2 e i1 i5 i2 i2 i7
  have h3 : ψ 19 = true := tt_of fun e =>
    H 5 19 1 5 2 2 105 rfl false i5 e i1 i5 i2 i2 i7
  have h4 : ψ 12 = true := tt_of fun e =>
    H 12 12 1 5 2 2 105 rfl false e e i1 i5 i2 i2 i7
  have h5 : ψ 123 = false := ff_of fun e =>
    H 19 23 12 12 0 22 123 rfl true h3 h1 h4 h4 i0 h2 e
  have h6 : ψ 125 = false := ff_of fun e =>
    H 22 22 3 23 12 12 125 rfl true h2 h2 i3 h1 h4 h4 e
  rcases Bool.eq_false_or_eq_true (ψ 102) with h7 | h7
  · have h8 : ψ 206 = false := ff_of fun e =>
      H 22 103 4 103 3 102 206 rfl true h2 i6 i4 i6 i3 h7 e
    have h9 : ψ 104 = true := tt_of fun e =>
      H 2 123 2 105 1 104 206 rfl false i2 h5 i2 i7 i1 e h8
    have h10 : ψ 100 = true := tt_of fun e =>
      H 2 123 2 105 5 100 206 rfl false i2 h5 i2 i7 i5 e h8
    have h11 : ψ 203 = false := ff_of fun e =>
      H 19 103 0 104 0 102 203 rfl true h3 i6 i0 h9 i0 h7 e
    have h12 : ψ 204 = false := ff_of fun e =>
      H 19 104 3 102 0 103 204 rfl true h3 h9 i3 h7 i0 i6 e
    have h13 : ψ 205 = false := ff_of fun e =>
      H 22 102 3 103 0 104 205 rfl true h2 h7 i3 i6 i0 h9 e
    have h14 : ψ 99 = true := tt_of fun e =>
      H 1 123 1 105 5 99 205 rfl false i1 h5 i1 i7 i5 e h13
    rcases Bool.eq_false_or_eq_true (ψ 112) with h15 | h15
    · have h16 : ψ 305 = false := ff_of fun e =>
        H 112 112 102 104 100 104 305 rfl true h15 h15 h7 h9 h10 h9 e
      have h17 : ψ 18 = true := tt_of fun e =>
        H 18 206 1 205 1 203 305 rfl false e h8 i1 h13 i1 h11 h16
      have h18 : ψ 20 = true := tt_of fun e =>
        H 20 204 1 205 1 203 305 rfl false e h12 i1 h13 i1 h11 h16
      have h19 : ψ 119 = true := tt_of fun e =>
        H 105 119 1 205 1 203 305 rfl false i7 e i1 h13 i1 h11 h16
      exact H 18 20 0 20 0 18 119 rfl true h17 h18 i0 h18 i0 h17 h19
    · have h20 : ψ 305 = true := tt_of fun e =>
        H 112 112 1 205 1 203 305 rfl false h15 h15 i1 h13 i1 h11 e
      have h21 : ψ 224 = false := ff_of fun e =>
        H 0 224 102 104 100 104 305 rfl true i0 e h7 h9 h10 h9 h20
      have h22 : ψ 221 = false := ff_of fun e =>
        H 3 221 102 104 100 104 305 rfl true i3 e h7 h9 h10 h9 h20
      have h23 : ψ 220 = false := ff_of fun e =>
        H 4 220 102 104 100 104 305 rfl true i4 e h7 h9 h10 h9 h20
      have h24 : ψ 202 = false := ff_of fun e =>
        H 22 202 102 104 100 104 305 rfl true h2 e h7 h9 h10 h9 h20
      have h25 : ψ 201 = false := ff_of fun e =>
        H 23 201 102 104 100 104 305 rfl true h1 e h7 h9 h10 h9 h20
      have h26 : ψ 124 = false := ff_of fun e =>
        H 100 124 102 104 100 104 305 rfl true h10 e h7 h9 h10 h9 h20
      have h27 : ψ 122 = false := ff_of fun e =>
        H 102 122 102 104 100 104 305 rfl true h7 e h7 h9 h10 h9 h20
      have h28 : ψ 121 = false := ff_of fun e =>
        H 103 121 102 104 100 104 305 rfl true i6 e h7 h9 h10 h9 h20
      have h29 : ψ 120 = false := ff_of fun e =>
        H 104 120 102 104 100 104 305 rfl true h9 e h7 h9 h10 h9 h20
      have h30 : ψ 322 = true := tt_of fun e =>
        H 120 121 2 221 1 220 322 rfl false h29 h28 i2 h22 i1 h23 e
      have h31 : ψ 323 = true := tt_of fun e =>
        H 120 122 112 112 1 221 323 rfl false h29 h27 h15 h15 i1 h22 e
      have h32 : ψ 142 = true := tt_of fun e =>
        H 1 142 1 124 1 122 224 rfl false i1 e i1 h26 i1 h27 h21
      have h33 : ψ 141 = true := tt_of fun e =>
        H 2 141 1 124 1 122 224 rfl false i2 e i1 h26 i1 h27 h21
      have h34 : ψ 138 = true := tt_of fun e =>
        H 5 138 1 124 1 122 224 rfl false i5 e i1 h26 i1 h27 h21
      have h35 : ψ 18 = true := tt_of fun e =>
        H 18 125 1 124 1 122 224 rfl false e h6 i1 h26 i1 h27 h21
      have h36 : ψ 20 = true := tt_of fun e =>
        H 20 123 1 124 1 122 224 rfl false e h5 i1 h26 i1 h27 h21
      have h37 : ψ 36 = true := tt_of fun e =>
        H 36 107 1 124 1 122 224 rfl false e i8 i1 h26 i1 h27 h21
      have h38 : ψ 239 = false := ff_of fun e =>
        H 20 138 36 104 0 138 239 rfl true h36 h34 h37 h9 i0 h34 e
      have h39 : ψ 240 = false := ff_of fun e =>
        H 18 141 0 141 36 103 240 rfl true h35 h33 i0 h33 h37 i6 e
      have h40 : ψ 241 = false := ff_of fun e =>
        H 18 142 0 142 36 104 241 rfl true h35 h32 i0 h32 h37 h9 e
      have h41 : ψ 303 = true := tt_of fun e =>
        H 1 221 1 203 1 201 303 rfl false i1 h22 i1 h11 i1 h25 e
      have h42 : ψ 222 = false := ff_of fun e =>
        H 0 222 100 104 99 103 303 rfl true i0 e h10 h9 h14 i6 h41
      have h43 : ψ 219 = false := ff_of fun e =>
        H 3 219 100 104 99 103 303 rfl true i3 e h10 h9 h14 i6 h41
      have h44 : ψ 81 = false := ff_of fun e =>
        H 81 141 100 104 99 103 303 rfl true e h33 h10 h9 h14 i6 h41
      have h45 : ψ 304 = true := tt_of fun e =>
        H 1 222 1 204 1 202 304 rfl false i1 h42 i1 h12 i1 h24 e
      have h46 : ψ 223 = false := ff_of fun e =>
        H 0 223 102 103 99 104 304 rfl true i0 e h7 i6 h14 h9 h45
      have h47 : ψ 82 = false := ff_of fun e =>
        H 82 141 102 103 99 104 304 rfl true e h33 h7 i6 h14 h9 h45
      have h48 : ψ 321 = true := tt_of fun e =>
        H 1 239 1 221 1 219 321 rfl false i1 h38 i1 h22 i1 h43 e
      have h49 : ψ 402 = true := tt_of fun e =>
        H 81 240 81 222 81 220 402 rfl false h44 h39 h44 h42 h44 h23 e
      have h50 : ψ 301 = false := ff_of fun e =>
        H 0 321 0 303 0 301 402 rfl true i0 h48 i0 h41 i0 e h49
      have h51 : ψ 403 = true := tt_of fun e =>
        H 81 241 81 223 1 301 403 rfl false h44 h40 h44 h46 i1 h50 e
      have h52 : ψ 302 = false := ff_of fun e =>
        H 0 322 0 304 0 302 403 rfl true i0 h30 i0 h45 i0 e h51
      have h53 : ψ 404 = true := tt_of fun e =>
        H 82 241 81 224 1 302 404 rfl false h47 h40 h44 h21 i1 h52 e
      exact H 0 323 0 305 0 303 404 rfl true i0 h31 i0 h20 i0 h41 h53
  · have h54 : ψ 205 = true := tt_of fun e =>
      H 1 123 1 105 2 102 205 rfl false i1 h5 i1 i7 i2 h7 e
    have h55 : ψ 101 = false := ff_of fun e =>
      H 23 101 3 103 3 101 205 rfl true h1 e i3 i6 i3 e h54
    have h56 : ψ 305 = true := tt_of fun e =>
      H 101 123 101 105 102 102 305 rfl false h55 h5 h55 i7 h7 h7 e
    have h57 : ψ 204 = false := ff_of fun e =>
      H 19 205 103 103 0 204 305 rfl true h3 h54 i6 i6 i0 e h56
    have h58 : ψ 201 = false := ff_of fun e =>
      H 19 205 103 103 3 201 305 rfl true h3 h54 i6 i6 i3 e h56
    have h59 : ψ 200 = false := ff_of fun e =>
      H 19 205 103 103 4 200 305 rfl true h3 h54 i6 i6 i4 e h56
    have h60 : ψ 185 = false := ff_of fun e =>
      H 19 205 103 103 19 185 305 rfl true h3 h54 i6 i6 h3 e h56
    have h61 : ψ 182 = false := ff_of fun e =>
      H 19 205 103 103 22 182 305 rfl true h3 h54 i6 i6 h2 e h56
    have h62 : ψ 181 = false := ff_of fun e =>
      H 19 205 103 103 23 181 305 rfl true h3 h54 i6 i6 h1 e h56
    have h63 : ψ 385 = true := tt_of fun e =>
      H 123 181 101 185 102 182 385 rfl false h5 h62 h55 h60 h7 h61 e
    have h64 : ψ 404 = true := tt_of fun e =>
      H 123 200 101 204 102 201 404 rfl false h5 h59 h55 h57 h7 h58 e
    have h65 : ψ 300 = false := ff_of fun e =>
      H 23 300 0 305 3 300 404 rfl true h1 e i0 h56 i3 e h64
    have h66 : ψ 283 = true := tt_of fun e =>
      H 1 201 2 182 1 181 283 rfl false i1 h58 i2 h61 i1 h62 e
    have h67 : ψ 285 = true := tt_of fun e =>
      H 102 102 1 185 2 182 285 rfl false h7 h7 i1 h60 i2 h61 e
    have h68 : ψ 18 = true := tt_of fun e =>
      H 18 201 1 200 18 181 300 rfl false e h58 i1 h59 e h62 h65
    have h69 : ψ 186 = false := ff_of fun e =>
      H 19 205 103 103 18 186 305 rfl true h3 h54 i6 i6 h68 e h56
    have h70 : ψ 284 = false := ff_of fun e =>
      H 19 285 3 283 0 284 385 rfl true h3 h67 i3 h66 i0 e h63
    have h71 : ψ 386 = true := tt_of fun e =>
      H 5 300 101 186 1 284 386 rfl false i5 h65 h55 h69 i1 h70 e
    exact H 0 305 4 283 0 285 386 rfl true i0 h56 i4 h66 i0 h67 h71

private theorem cert_T_31 {ψ : ℕ → Bool} (H : CodeAvoids ψ)
    (i0 : ψ 0 = true)
    (i1 : ψ 1 = false)
    (i2 : ψ 2 = false)
    (i3 : ψ 3 = true)
    (i4 : ψ 4 = false)
    (i5 : ψ 103 = true)
    (i6 : ψ 105 = true)
    (i7 : ψ 204 = false) : False := by
  rcases Bool.eq_false_or_eq_true (ψ 101) with h1 | h1
  · rcases Bool.eq_false_or_eq_true (ψ 121) with h2 | h2
    · have h3 : ψ 202 = false := ff_of fun e =>
        H 0 121 0 103 0 101 202 rfl true i0 h2 i0 i5 i0 h1 e
      have h4 : ψ 205 = false := ff_of fun e =>
        H 3 121 3 103 3 101 205 rfl true i3 h2 i3 i5 i3 h1 e
      have h5 : ψ 305 = false := ff_of fun e =>
        H 103 121 101 105 101 103 305 rfl true i5 h2 h1 i6 h1 i5 e
      have h6 : ψ 20 = true := tt_of fun e =>
        H 20 204 1 205 2 202 305 rfl false e i7 i1 h4 i2 h3 h5
      have h7 : ψ 22 = true := tt_of fun e =>
        H 22 202 1 205 2 202 305 rfl false e h3 i1 h4 i2 h3 h5
      exact H 20 20 0 22 0 20 121 rfl true h6 h6 i0 h7 i0 h6 h2
    · rcases Bool.eq_false_or_eq_true (ψ 18) with h8 | h8
      · have h9 : ψ 202 = false := ff_of fun e =>
          H 18 103 0 103 0 101 202 rfl true h8 i5 i0 i5 i0 h1 e
        rcases Bool.eq_false_or_eq_true (ψ 112) with h10 | h10
        · have h11 : ψ 305 = false := ff_of fun e =>
            H 112 112 101 105 101 103 305 rfl true h10 h10 h1 i6 h1 i5 e
          have h12 : ψ 223 = true := tt_of fun e =>
            H 1 223 2 204 2 202 305 rfl false i1 e i2 i7 i2 h9 h11
          have h13 : ψ 222 = true := tt_of fun e =>
            H 2 222 2 204 2 202 305 rfl false i2 e i2 i7 i2 h9 h11
          have h14 : ψ 220 = true := tt_of fun e =>
            H 4 220 2 204 2 202 305 rfl false i4 e i2 i7 i2 h9 h11
          have h15 : ψ 20 = true := tt_of fun e =>
            H 20 204 2 204 2 202 305 rfl false e i7 i2 i7 i2 h9 h11
          have h16 : ψ 321 = false := ff_of fun e =>
            H 18 222 0 222 0 220 321 rfl true h8 h13 i0 h13 i0 h14 e
          have h17 : ψ 119 = false := ff_of fun e =>
            H 18 20 0 20 0 18 119 rfl true h8 h15 i0 h15 i0 h8 e
          have h18 : ψ 99 = true := tt_of fun e =>
            H 2 119 4 99 2 99 202 rfl false i2 h17 i4 e i2 e h9
          have h19 : ψ 139 = false := ff_of fun e =>
            H 0 139 18 103 18 101 220 rfl true i0 e h8 i5 h8 h1 h14
          have h20 : ψ 36 = false := ff_of fun e =>
            H 36 103 18 103 18 101 220 rfl true e i5 h8 i5 h8 h1 h14
          have h21 : ψ 221 = true := tt_of fun e =>
            H 1 139 1 121 1 119 221 rfl false i1 h19 i1 h2 i1 h17 e
          have h22 : ψ 141 = false := ff_of fun e =>
            H 0 141 18 105 18 103 222 rfl true i0 e h8 i6 h8 i5 h13
          have h23 : ψ 138 = false := ff_of fun e =>
            H 3 138 18 105 18 103 222 rfl true i3 e h8 i6 h8 i5 h13
          have h24 : ψ 123 = false := ff_of fun e =>
            H 18 123 18 105 18 103 222 rfl true h8 e h8 i6 h8 i5 h13
          have h25 : ψ 224 = true := tt_of fun e =>
            H 2 141 2 123 2 121 224 rfl false i2 h22 i2 h24 i2 h2 e
          have h26 : ψ 143 = false := ff_of fun e =>
            H 0 143 20 105 18 105 224 rfl true i0 e h15 i6 h8 i6 h25
          have h27 : ψ 140 = false := ff_of fun e =>
            H 3 140 20 105 18 105 224 rfl true i3 e h15 i6 h8 i6 h25
          have h28 : ψ 240 = true := tt_of fun e =>
            H 36 123 1 140 1 138 240 rfl false h20 h24 i1 h27 i1 h23 e
          have h29 : ψ 301 = false := ff_of fun e =>
            H 0 220 99 103 99 101 301 rfl true i0 h14 h18 i5 h18 h1 e
          have h30 : ψ 303 = false := ff_of fun e =>
            H 0 222 99 105 99 103 303 rfl true i0 h13 h18 i6 h18 i5 e
          have h31 : ψ 81 = true := tt_of fun e =>
            H 81 143 2 204 2 202 305 rfl false e h26 i2 i7 i2 h9 h11
          have h32 : ψ 82 = true := tt_of fun e =>
            H 36 204 82 140 82 138 321 rfl false h20 i7 e h27 e h23 h16
          have h33 : ψ 403 = true := tt_of fun e =>
            H 1 321 1 303 1 301 403 rfl false i1 h16 i1 h30 i1 h29 e
          exact H 82 240 81 223 81 221 403 rfl true h32 h28 h31 h12 h31 h21 h33
        · have h34 : ψ 305 = true := tt_of fun e =>
            H 112 112 2 204 2 202 305 rfl false h10 h10 i2 i7 i2 h9 e
          have h35 : ψ 224 = false := ff_of fun e =>
            H 0 224 101 105 101 103 305 rfl true i0 e h1 i6 h1 i5 h34
          have h36 : ψ 221 = false := ff_of fun e =>
            H 3 221 101 105 101 103 305 rfl true i3 e h1 i6 h1 i5 h34
          have h37 : ψ 123 = false := ff_of fun e =>
            H 101 123 101 105 101 103 305 rfl true h1 e h1 i6 h1 i5 h34
          have h38 : ψ 119 = false := ff_of fun e =>
            H 105 119 101 105 101 103 305 rfl true i6 e h1 i6 h1 i5 h34
          have h39 : ψ 139 = true := tt_of fun e =>
            H 1 139 1 121 1 119 221 rfl false i1 e i1 h2 i1 h38 h36
          have h40 : ψ 138 = true := tt_of fun e =>
            H 2 138 1 121 1 119 221 rfl false i2 e i1 h2 i1 h38 h36
          have h41 : ψ 19 = true := tt_of fun e =>
            H 19 121 1 121 1 119 221 rfl false e h2 i1 h2 i1 h38 h36
          have h42 : ψ 21 = true := tt_of fun e =>
            H 21 119 1 121 1 119 221 rfl false e h38 i1 h2 i1 h38 h36
          have h43 : ψ 28 = true := tt_of fun e =>
            H 28 112 1 121 1 119 221 rfl false e h10 i1 h2 i1 h38 h36
          have h44 : ψ 20 = true := tt_of fun e =>
            H 20 123 2 123 2 121 224 rfl false e h37 i2 h37 i2 h2 h35
          have h45 : ψ 22 = true := tt_of fun e =>
            H 22 121 2 123 2 121 224 rfl false e h2 i2 h37 i2 h2 h35
          have h46 : ψ 31 = true := tt_of fun e =>
            H 31 112 2 123 2 121 224 rfl false e h10 i2 h37 i2 h2 h35
          have h47 : ψ 38 = false := ff_of fun e =>
            H 19 38 18 21 18 19 138 rfl true h41 e h8 h42 h8 h41 h40
          have h48 : ψ 58 = false := ff_of fun e =>
            H 0 58 18 22 18 20 139 rfl true i0 e h8 h45 h8 h44 h39
          have h49 : ψ 40 = false := ff_of fun e =>
            H 18 40 18 22 18 20 139 rfl true h8 e h8 h45 h8 h44 h39
          have h50 : ψ 140 = true := tt_of fun e =>
            H 1 58 1 40 1 38 140 rfl false i1 h48 i1 h49 i1 h47 e
          exact H 28 31 19 22 18 21 140 rfl true h43 h46 h41 h45 h8 h42 h50
      · have h51 : ψ 39 = true := tt_of fun e =>
          H 1 39 4 18 2 18 121 rfl false i1 e i4 h8 i2 h8 h2
        have h52 : ψ 38 = true := tt_of fun e =>
          H 2 38 4 18 2 18 121 rfl false i2 e i4 h8 i2 h8 h2
        have h53 : ψ 22 = true := tt_of fun e =>
          H 18 22 4 18 2 18 121 rfl false h8 e i4 h8 i2 h8 h2
        have h54 : ψ 20 = true := tt_of fun e =>
          H 20 20 4 18 2 18 121 rfl false e e i4 h8 i2 h8 h2
        have h55 : ψ 141 = false := ff_of fun e =>
          H 22 38 3 39 20 20 141 rfl true h53 h52 i3 h51 h54 h54 e
        have h56 : ψ 224 = true := tt_of fun e =>
          H 2 141 4 121 2 121 224 rfl false i2 h55 i4 h2 i2 h2 e
        exact H 38 105 20 105 20 103 224 rfl true h52 i6 h54 i6 h54 i5 h56
  · have h57 : ψ 122 = true := tt_of fun e =>
      H 1 122 4 101 2 101 204 rfl false i1 e i4 h1 i2 h1 i7
    have h58 : ψ 121 = true := tt_of fun e =>
      H 2 121 4 101 2 101 204 rfl false i2 e i4 h1 i2 h1 i7
    have h59 : ψ 119 = true := tt_of fun e =>
      H 4 119 4 101 2 101 204 rfl false i4 e i4 h1 i2 h1 i7
    have h60 : ψ 22 = true := tt_of fun e =>
      H 22 101 4 101 2 101 204 rfl false e h1 i4 h1 i2 h1 i7
    have h61 : ψ 323 = false := ff_of fun e =>
      H 121 121 103 121 103 119 323 rfl true h58 h58 i5 h58 i5 h59 e
    have h62 : ψ 20 = false := ff_of fun e =>
      H 20 20 0 22 0 20 121 rfl true e e i0 h60 i0 e h58
    rcases Bool.eq_false_or_eq_true (ψ 18) with h63 | h63
    · have h64 : ψ 220 = false := ff_of fun e =>
        H 18 121 0 121 0 119 220 rfl true h63 h58 i0 h58 i0 h59 e
      have h65 : ψ 222 = false := ff_of fun e =>
        H 22 119 18 105 0 121 222 rfl true h60 h59 h63 i6 i0 h58 e
      exact H 20 222 2 222 2 220 323 rfl false h62 h65 i2 h65 i2 h64 h61
    · have h66 : ψ 241 = true := tt_of fun e =>
        H 1 241 20 204 18 204 323 rfl false i1 e h62 i7 h63 i7 h61
      have h67 : ψ 222 = true := tt_of fun e =>
        H 20 222 20 204 18 204 323 rfl false h62 e h62 i7 h63 i7 h61
      have h68 : ψ 38 = true := tt_of fun e =>
        H 38 204 20 204 18 204 323 rfl false e i7 h62 i7 h63 i7 h61
      have h69 : ψ 141 = true := tt_of fun e =>
        H 101 141 20 204 18 204 323 rfl false h1 e h62 i7 h63 i7 h61
      have h70 : ψ 120 = false := ff_of fun e =>
        H 0 141 3 120 0 121 222 rfl true i0 h69 i3 e i0 h58 h67
      have h71 : ψ 37 = false := ff_of fun e =>
        H 38 122 37 105 37 103 241 rfl true h68 h57 e i6 e i5 h66
      exact H 2 37 1 20 1 18 120 rfl false i2 h71 i1 h62 i1 h63 h70

private theorem cert_T_30 {ψ : ℕ → Bool} (H : CodeAvoids ψ)
    (i0 : ψ 0 = true)
    (i1 : ψ 1 = false)
    (i2 : ψ 2 = false)
    (i3 : ψ 3 = true)
    (i4 : ψ 4 = false)
    (i5 : ψ 103 = true)
    (i6 : ψ 105 = true) : False := by
  rcases Bool.eq_false_or_eq_true (ψ 204) with h1 | h1
  · have h2 : ψ 123 = false := ff_of fun e =>
      H 0 123 0 105 0 103 204 rfl true i0 e i0 i6 i0 i5 h1
    have h3 : ψ 120 = false := ff_of fun e =>
      H 3 120 0 105 0 103 204 rfl true i3 e i0 i6 i0 i5 h1
    have h4 : ψ 18 = false := ff_of fun e =>
      H 18 105 0 105 0 103 204 rfl true e i6 i0 i6 i0 i5 h1
    have h5 : ψ 20 = false := ff_of fun e =>
      H 20 103 0 105 0 103 204 rfl true e i5 i0 i6 i0 i5 h1
    have h6 : ψ 21 = true := tt_of fun e =>
      H 18 21 1 20 1 18 120 rfl false h4 e i1 h5 i1 h4 h3
    have h7 : ψ 19 = true := tt_of fun e =>
      H 19 20 1 20 1 18 120 rfl false e h5 i1 h5 i1 h4 h3
    have h8 : ψ 121 = true := tt_of fun e =>
      H 20 20 2 20 2 18 121 rfl false h5 h5 i2 h5 i2 h4 e
    have h9 : ψ 41 = true := tt_of fun e =>
      H 1 41 4 20 2 20 123 rfl false i1 e i4 h5 i2 h5 h2
    have h10 : ψ 40 = true := tt_of fun e =>
      H 2 40 4 20 2 20 123 rfl false i2 e i4 h5 i2 h5 h2
    have h11 : ψ 141 = false := ff_of fun e =>
      H 19 41 21 21 0 40 141 rfl true h7 h9 h6 h6 i0 h10 e
    have h12 : ψ 223 = true := tt_of fun e =>
      H 1 141 1 123 2 120 223 rfl false i1 h11 i1 h2 i2 h3 e
    exact H 21 121 3 121 19 103 223 rfl true h6 h8 i3 h8 h7 i5 h12
  · exact cert_T_31 H i0 i1 i2 i3 i4 i5 i6 h1

private theorem cert_T_32 {ψ : ℕ → Bool} (H : CodeAvoids ψ)
    (i0 : ψ 0 = true)
    (i1 : ψ 1 = false)
    (i2 : ψ 2 = false)
    (i3 : ψ 3 = true)
    (i4 : ψ 4 = false)
    (i5 : ψ 103 = true)
    (i6 : ψ 105 = false) : False := by
  have h1 : ψ 23 = true := tt_of fun e =>
    H 1 23 2 4 2 2 105 rfl false i1 e i2 i4 i2 i2 i6
  have h2 : ψ 22 = true := tt_of fun e =>
    H 2 22 2 4 2 2 105 rfl false i2 e i2 i4 i2 i2 i6
  have h3 : ψ 20 = true := tt_of fun e =>
    H 4 20 2 4 2 2 105 rfl false i4 e i2 i4 i2 i2 i6
  have h4 : ψ 12 = true := tt_of fun e =>
    H 12 12 2 4 2 2 105 rfl false e e i2 i4 i2 i2 i6
  have h5 : ψ 121 = false := ff_of fun e =>
    H 20 20 0 22 0 20 121 rfl true h3 h3 i0 h2 i0 h3 e
  have h6 : ψ 123 = false := ff_of fun e =>
    H 20 22 12 12 0 22 123 rfl true h3 h2 h4 h4 i0 h2 e
  have h7 : ψ 124 = false := ff_of fun e =>
    H 20 23 3 22 0 23 124 rfl true h3 h1 i3 h2 i0 h1 e
  have h8 : ψ 125 = false := ff_of fun e =>
    H 22 22 3 23 12 12 125 rfl true h2 h2 i3 h1 h4 h4 e
  rcases Bool.eq_false_or_eq_true (ψ 38) with h9 | h9
  · have h10 : ψ 139 = false := ff_of fun e =>
      H 20 38 20 20 0 38 139 rfl true h3 h9 h3 h3 i0 h9 e
    have h11 : ψ 141 = false := ff_of fun e =>
      H 22 38 20 22 20 20 141 rfl true h2 h9 h3 h2 h3 h3 e
    have h12 : ψ 142 = false := ff_of fun e =>
      H 23 38 20 23 3 38 142 rfl true h1 h9 h3 h1 i3 h9 e
    have h13 : ψ 223 = true := tt_of fun e =>
      H 1 141 1 123 1 121 223 rfl false i1 h11 i1 h6 i1 h5 e
    have h14 : ψ 224 = true := tt_of fun e =>
      H 1 142 1 124 2 121 224 rfl false i1 h12 i1 h7 i2 h5 e
    have h15 : ψ 143 = false := ff_of fun e =>
      H 0 143 22 103 20 103 224 rfl true i0 e h2 i5 h3 i5 h14
    have h16 : ψ 140 = false := ff_of fun e =>
      H 3 140 22 103 20 103 224 rfl true i3 e h2 i5 h3 i5 h14
    have h17 : ψ 120 = false := ff_of fun e =>
      H 23 120 22 103 20 103 224 rfl true h1 e h2 i5 h3 i5 h14
    have h18 : ψ 40 = false := ff_of fun e =>
      H 40 103 22 103 20 103 224 rfl true e i5 h2 i5 h3 i5 h14
    have h19 : ψ 241 = true := tt_of fun e =>
      H 40 120 1 141 1 139 241 rfl false h18 h17 i1 h11 i1 h10 e
    have h20 : ψ 242 = true := tt_of fun e =>
      H 40 121 1 142 1 140 242 rfl false h18 h5 i1 h12 i1 h16 e
    have h21 : ψ 61 = true := tt_of fun e =>
      H 1 61 4 40 2 40 143 rfl false i1 e i4 h18 i2 h18 h15
    have h22 : ψ 60 = true := tt_of fun e =>
      H 2 60 4 40 2 40 143 rfl false i2 e i4 h18 i2 h18 h15
    have h23 : ψ 58 = true := tt_of fun e =>
      H 4 58 4 40 2 40 143 rfl false i4 e i4 h18 i2 h18 h15
    have h24 : ψ 159 = false := ff_of fun e =>
      H 20 58 0 60 0 58 159 rfl true h3 h23 i0 h22 i0 h23 e
    have h25 : ψ 222 = true := tt_of fun e =>
      H 1 140 2 121 1 120 222 rfl false i1 h16 i2 h5 i1 h17 e
    have h26 : ψ 18 = false := ff_of fun e =>
      H 38 103 20 103 18 103 222 rfl true h9 i5 h3 i5 e i5 h25
    have h27 : ψ 101 = false := ff_of fun e =>
      H 38 103 20 103 20 101 222 rfl true h9 i5 h3 i5 h3 e h25
    have h28 : ψ 99 = false := ff_of fun e =>
      H 38 103 20 103 22 99 222 rfl true h9 i5 h3 i5 h2 e h25
    have h29 : ψ 83 = false := ff_of fun e =>
      H 38 103 20 103 38 83 222 rfl true h9 i5 h3 i5 h9 e h25
    have h30 : ψ 85 = false := ff_of fun e =>
      H 58 85 22 103 20 103 224 rfl true h23 e h2 i5 h3 i5 h14
    have h31 : ψ 82 = false := ff_of fun e =>
      H 61 82 22 103 20 103 224 rfl true h21 e h2 i5 h3 i5 h14
    have h32 : ψ 240 = true := tt_of fun e =>
      H 18 141 1 140 18 121 240 rfl false h26 h11 i1 h16 h26 h5 e
    have h33 : ψ 287 = true := tt_of fun e =>
      H 82 124 83 105 85 101 287 rfl false h31 h7 h29 i6 h30 h27 e
    have h34 : ψ 166 = false := ff_of fun e =>
      H 103 103 22 166 20 166 287 rfl true i5 i5 h2 e h3 e h33
    have h35 : ψ 304 = true := tt_of fun e =>
      H 82 141 82 123 82 121 304 rfl false h31 h11 h31 h6 h31 h5 e
    have h36 : ψ 183 = false := ff_of fun e =>
      H 0 223 22 183 20 183 304 rfl true i0 h13 h2 e h3 e h35
    have h37 : ψ 305 = true := tt_of fun e =>
      H 82 142 40 166 83 121 305 rfl false h31 h12 h18 h34 h29 h5 e
    have h38 : ψ 204 = false := ff_of fun e =>
      H 0 224 103 103 0 204 305 rfl true i0 h14 i5 i5 i0 e h37
    have h39 : ψ 201 = false := ff_of fun e =>
      H 0 224 103 103 3 201 305 rfl true i0 h14 i5 i5 i3 e h37
    have h40 : ψ 321 = true := tt_of fun e =>
      H 99 141 18 204 99 121 321 rfl false h28 h11 h26 h38 h28 h5 e
    have h41 : ψ 220 = false := ff_of fun e =>
      H 0 240 0 222 0 220 321 rfl true i0 h32 i0 h25 i0 e h40
    have h42 : ψ 322 = true := tt_of fun e =>
      H 40 201 40 183 1 220 322 rfl false h18 h39 h18 h36 i1 h41 e
    have h43 : ψ 221 = false := ff_of fun e =>
      H 0 241 0 223 0 221 322 rfl true i0 h19 i0 h13 i0 e h42
    have h44 : ψ 323 = true := tt_of fun e =>
      H 83 159 4 220 1 221 323 rfl false h29 h24 i4 h41 i1 h43 e
    exact H 0 242 0 224 0 222 323 rfl true i0 h20 i0 h14 i0 h25 h44
  · have h45 : ψ 18 = true := tt_of fun e =>
      H 2 38 4 18 2 18 121 rfl false i2 h9 i4 e i2 e h5
    have h46 : ψ 122 = false := ff_of fun e =>
      H 18 23 0 23 3 18 122 rfl true h45 h1 i0 h1 i3 h45 e
    have h47 : ψ 224 = true := tt_of fun e =>
      H 38 105 1 124 1 122 224 rfl false h9 i6 i1 h7 i1 h46 e
    have h48 : ψ 143 = false := ff_of fun e =>
      H 0 143 22 103 20 103 224 rfl true i0 e h2 i5 h3 i5 h47
    have h49 : ψ 140 = false := ff_of fun e =>
      H 3 140 22 103 20 103 224 rfl true i3 e h2 i5 h3 i5 h47
    have h50 : ψ 120 = false := ff_of fun e =>
      H 23 120 22 103 20 103 224 rfl true h1 e h2 i5 h3 i5 h47
    have h51 : ψ 40 = false := ff_of fun e =>
      H 40 103 22 103 20 103 224 rfl true e i5 h2 i5 h3 i5 h47
    have h52 : ψ 242 = true := tt_of fun e =>
      H 38 123 38 105 1 140 242 rfl false h9 h6 h9 i6 i1 h49 e
    have h53 : ψ 19 = true := tt_of fun e =>
      H 1 40 4 19 2 19 122 rfl false i1 h51 i4 e i2 e h46
    have h54 : ψ 58 = true := tt_of fun e =>
      H 1 58 1 40 1 38 140 rfl false i1 e i1 h51 i1 h9 h49
    have h55 : ψ 57 = true := tt_of fun e =>
      H 2 57 1 40 1 38 140 rfl false i2 e i1 h51 i1 h9 h49
    have h56 : ψ 21 = true := tt_of fun e =>
      H 21 38 1 40 1 38 140 rfl false e h9 i1 h51 i1 h9 h49
    have h57 : ψ 141 = false := ff_of fun e =>
      H 3 57 19 23 18 22 141 rfl true i3 h55 h53 h1 h45 h2 e
    have h58 : ψ 60 = true := tt_of fun e =>
      H 2 60 4 40 2 40 143 rfl false i2 e i4 h51 i2 h51 h48
    have h59 : ψ 24 = true := tt_of fun e =>
      H 24 38 4 40 2 40 143 rfl false e h9 i4 h51 i2 h51 h48
    have h60 : ψ 159 = false := ff_of fun e =>
      H 18 60 0 60 0 58 159 rfl true h45 h58 i0 h58 i0 h54 e
    have h61 : ψ 222 = true := tt_of fun e =>
      H 1 140 1 122 1 120 222 rfl false i1 h49 i1 h46 i1 h50 e
    have h62 : ψ 138 = false := ff_of fun e =>
      H 3 138 20 103 18 103 222 rfl true i3 e h3 i5 h45 i5 h61
    have h63 : ψ 83 = false := ff_of fun e =>
      H 58 83 20 103 18 103 222 rfl true h54 e h3 i5 h45 i5 h61
    have h64 : ψ 81 = false := ff_of fun e =>
      H 60 81 20 103 18 103 222 rfl true h58 e h3 i5 h45 i5 h61
    have h65 : ψ 223 = true := tt_of fun e =>
      H 1 141 1 123 1 121 223 rfl false i1 h57 i1 h6 i1 h5 e
    have h66 : ψ 139 = false := ff_of fun e =>
      H 3 139 21 103 19 103 223 rfl true i3 e h56 i5 h53 i5 h65
    have h67 : ψ 39 = false := ff_of fun e =>
      H 39 103 21 103 19 103 223 rfl true e i5 h56 i5 h53 i5 h65
    have h68 : ψ 240 = true := tt_of fun e =>
      H 38 121 1 140 1 138 240 rfl false h9 h5 i1 h49 i1 h62 e
    have h69 : ψ 241 = true := tt_of fun e =>
      H 1 159 1 141 1 139 241 rfl false i1 h60 i1 h57 i1 h66 e
    have h70 : ψ 287 = true := tt_of fun e =>
      H 81 125 83 105 81 105 287 rfl false h64 h8 h63 i6 h64 i6 e
    have h71 : ψ 168 = false := ff_of fun e =>
      H 103 103 20 168 18 168 287 rfl true i5 i5 h3 e h45 e h70
    have h72 : ψ 167 = false := ff_of fun e =>
      H 103 103 21 167 19 167 287 rfl true i5 i5 h56 e h53 e h70
    have h73 : ψ 166 = false := ff_of fun e =>
      H 103 103 22 166 20 166 287 rfl true i5 i5 h2 e h3 e h70
    have h74 : ψ 165 = false := ff_of fun e =>
      H 103 103 23 165 21 165 287 rfl true i5 i5 h1 e h56 e h70
    have h75 : ψ 164 = false := ff_of fun e =>
      H 103 103 24 164 22 164 287 rfl true i5 i5 h59 e h2 e h70
    have h76 : ψ 303 = true := tt_of fun e =>
      H 81 141 38 166 38 164 303 rfl false h64 h57 h9 h73 h9 h75 e
    have h77 : ψ 184 = false := ff_of fun e =>
      H 0 222 20 184 18 184 303 rfl true i0 h61 h3 e h45 e h76
    have h78 : ψ 182 = false := ff_of fun e =>
      H 0 222 22 182 20 182 303 rfl true i0 h61 h2 e h3 e h76
    have h79 : ψ 304 = true := tt_of fun e =>
      H 39 184 38 167 38 165 304 rfl false h67 h77 h9 h72 h9 h74 e
    have h80 : ψ 185 = false := ff_of fun e =>
      H 0 223 20 185 18 185 304 rfl true i0 h65 h3 e h45 e h79
    have h81 : ψ 305 = true := tt_of fun e =>
      H 39 185 38 168 38 166 305 rfl false h67 h80 h9 h71 h9 h73 e
    have h82 : ψ 204 = false := ff_of fun e =>
      H 0 224 103 103 0 204 305 rfl true i0 h47 i5 i5 i0 e h81
    have h83 : ψ 201 = false := ff_of fun e =>
      H 0 224 103 103 3 201 305 rfl true i0 h47 i5 i5 i3 e h81
    have h84 : ψ 321 = true := tt_of fun e =>
      H 39 201 38 184 38 182 321 rfl false h67 h83 h9 h77 h9 h78 e
    have h85 : ψ 220 = false := ff_of fun e =>
      H 0 240 0 222 0 220 321 rfl true i0 h68 i0 h61 i0 e h84
    have h86 : ψ 202 = false := ff_of fun e =>
      H 0 240 0 222 18 202 321 rfl true i0 h68 i0 h61 h45 e h84
    have h87 : ψ 322 = true := tt_of fun e =>
      H 39 202 38 185 1 220 322 rfl false h67 h86 h9 h80 i1 h85 e
    have h88 : ψ 221 = false := ff_of fun e =>
      H 0 241 0 223 0 221 322 rfl true i0 h69 i0 h65 i0 e h87
    have h89 : ψ 323 = true := tt_of fun e =>
      H 38 204 4 220 1 221 323 rfl false h9 h82 i4 h85 i1 h88 e
    exact H 0 242 0 224 0 222 323 rfl true i0 h52 i0 h47 i0 h61 h89

private theorem cert_T_35 {ψ : ℕ → Bool} (H : CodeAvoids ψ)
    (i0 : ψ 0 = true)
    (i1 : ψ 1 = false)
    (i2 : ψ 2 = false)
    (i3 : ψ 3 = false)
    (i4 : ψ 21 = true)
    (i5 : ψ 102 = true)
    (i6 : ψ 103 = true)
    (i7 : ψ 105 = true)
    (i8 : ψ 184 = true)
    (i9 : ψ 204 = false)
    (i10 : ψ 285 = false) : False := by
  rcases Bool.eq_false_or_eq_true (ψ 185) with h1 | h1
  · rcases Bool.eq_false_or_eq_true (ψ 104) with h2 | h2
    · rcases Bool.eq_false_or_eq_true (ψ 203) with h3 | h3
      · have h4 : ψ 122 = false := ff_of fun e =>
          H 0 122 0 104 0 102 203 rfl true i0 e i0 h2 i0 i5 h3
        have h5 : ψ 18 = false := ff_of fun e =>
          H 18 104 0 104 0 102 203 rfl true e h2 i0 h2 i0 i5 h3
        have h6 : ψ 19 = false := ff_of fun e =>
          H 19 103 0 104 0 102 203 rfl true e i6 i0 h2 i0 i5 h3
        have h7 : ψ 20 = false := ff_of fun e =>
          H 20 102 0 104 0 102 203 rfl true e i5 i0 h2 i0 i5 h3
        have h8 : ψ 101 = false := ff_of fun e =>
          H 21 101 0 104 0 102 203 rfl true i4 e i0 h2 i0 i5 h3
        have h9 : ψ 4 = true := tt_of fun e =>
          H 1 122 4 101 2 101 204 rfl false i1 h4 e h8 i2 h8 i9
        have h10 : ψ 85 = true := tt_of fun e =>
          H 1 122 20 85 2 101 204 rfl false i1 h4 h7 e i2 h8 i9
        have h11 : ψ 206 = false := ff_of fun e =>
          H 21 104 4 103 0 105 206 rfl true i4 h2 h9 i6 i0 i7 e
        have h12 : ψ 222 = true := tt_of fun e =>
          H 19 122 1 122 20 101 222 rfl false h6 h4 i1 h4 h7 h8 e
        have h13 : ψ 36 = false := ff_of fun e =>
          H 36 105 21 102 36 85 222 rfl true e i7 i4 i5 e h10 h12
        have h14 : ψ 323 = true := tt_of fun e =>
          H 36 206 18 206 18 204 323 rfl false h13 h11 h5 h11 h5 i9 e
        have h15 : ψ 39 = false := ff_of fun e =>
          H 39 203 21 203 0 222 323 rfl true e h3 i4 h3 i0 h12 h14
        have h16 : ψ 121 = false := ff_of fun e =>
          H 121 121 21 203 0 222 323 rfl true e e i4 h3 i0 h12 h14
        exact H 1 39 2 20 1 19 121 rfl false i1 h15 i2 h7 i1 h6 h16
      · have h17 : ψ 183 = true := tt_of fun e =>
          H 1 203 3 183 1 183 285 rfl false i1 h3 i3 e i1 e i10
        rcases Bool.eq_false_or_eq_true (ψ 112) with h18 | h18
        · have h19 : ψ 305 = false := ff_of fun e =>
            H 112 112 21 185 21 183 305 rfl true h18 h18 i4 h1 i4 h17 e
          have h20 : ψ 223 = true := tt_of fun e =>
            H 1 223 2 204 1 203 305 rfl false i1 e i2 i9 i1 h3 h19
          have h21 : ψ 222 = true := tt_of fun e =>
            H 2 222 2 204 1 203 305 rfl false i2 e i2 i9 i1 h3 h19
          have h22 : ψ 221 = true := tt_of fun e =>
            H 3 221 2 204 1 203 305 rfl false i3 e i2 i9 i1 h3 h19
          have h23 : ψ 20 = true := tt_of fun e =>
            H 20 204 2 204 1 203 305 rfl false e i9 i2 i9 i1 h3 h19
          have h24 : ψ 322 = false := ff_of fun e =>
            H 20 221 0 223 0 221 322 rfl true h23 h22 i0 h20 i0 h22 e
          have h25 : ψ 121 = false := ff_of fun e =>
            H 20 121 20 103 0 121 222 rfl true h23 e h23 i6 i0 e h21
          have h26 : ψ 142 = false := ff_of fun e =>
            H 0 142 20 104 20 102 223 rfl true i0 e h23 h2 h23 i5 h20
          have h27 : ψ 122 = false := ff_of fun e =>
            H 20 122 20 104 20 102 223 rfl true h23 e h23 h2 h23 i5 h20
          have h28 : ψ 37 = false := ff_of fun e =>
            H 37 105 20 104 20 102 223 rfl true e i7 h23 h2 h23 i5 h20
          have h29 : ψ 224 = true := tt_of fun e =>
            H 1 142 3 122 1 122 224 rfl false i1 h26 i3 h27 i1 h27 e
          have h30 : ψ 143 = false := ff_of fun e =>
            H 0 143 20 105 20 103 224 rfl true i0 e h23 i7 h23 i6 h29
          have h31 : ψ 123 = false := ff_of fun e =>
            H 20 123 20 105 20 103 224 rfl true h23 e h23 i7 h23 i6 h29
          have h32 : ψ 284 = false := ff_of fun e =>
            H 20 183 0 185 0 183 284 rfl true h23 h17 i0 h1 i0 h17 e
          have h33 : ψ 304 = false := ff_of fun e =>
            H 0 223 20 185 20 183 304 rfl true i0 h20 h23 h1 h23 h17 e
          have h34 : ψ 187 = true := tt_of fun e =>
            H 37 187 2 204 1 203 305 rfl false h28 e i2 i9 i1 h3 h19
          have h35 : ψ 81 = true := tt_of fun e =>
            H 81 143 2 204 1 203 305 rfl false e h30 i2 i9 i1 h3 h19
          have h36 : ψ 100 = true := tt_of fun e =>
            H 37 204 100 123 100 121 322 rfl false h28 i9 e h31 e h25 h24
          have h37 : ψ 386 = true := tt_of fun e =>
            H 1 304 2 285 1 284 386 rfl false i1 h33 i2 i10 i1 h32 e
          exact H 81 224 100 187 100 185 386 rfl true h35 h29 h36 h34 h36 h1 h37
        · have h38 : ψ 305 = true := tt_of fun e =>
            H 112 112 2 204 1 203 305 rfl false h18 h18 i2 i9 i1 h3 e
          have h39 : ψ 224 = false := ff_of fun e =>
            H 0 224 21 185 21 183 305 rfl true i0 e i4 h1 i4 h17 h38
          have h40 : ψ 39 = false := ff_of fun e =>
            H 39 185 21 185 21 183 305 rfl true e h1 i4 h1 i4 h17 h38
          have h41 : ψ 122 = false := ff_of fun e =>
            H 102 122 21 185 21 183 305 rfl true i5 e i4 h1 i4 h17 h38
          have h42 : ψ 121 = false := ff_of fun e =>
            H 103 121 21 185 21 183 305 rfl true i6 e i4 h1 i4 h17 h38
          have h43 : ψ 386 = false := ff_of fun e =>
            H 0 305 102 185 102 183 386 rfl true i0 h38 i5 h1 i5 h17 e
          have h44 : ψ 19 = true := tt_of fun e =>
            H 1 39 3 19 1 19 121 rfl false i1 h40 i3 e i1 e h42
          have h45 : ψ 31 = true := tt_of fun e =>
            H 31 112 3 122 1 122 224 rfl false e h18 i3 h41 i1 h41 h39
          have h46 : ψ 284 = false := ff_of fun e =>
            H 19 184 0 185 0 183 284 rfl true h44 i8 i0 h1 i0 h17 e
          have h47 : ψ 193 = false := ff_of fun e =>
            H 31 193 21 185 19 185 305 rfl true h45 e i4 h1 h44 h1 h38
          exact H 112 193 2 285 1 284 386 rfl false h18 h47 i2 i10 i1 h46 h43
    · have h48 : ψ 22 = true := tt_of fun e =>
        H 1 22 2 3 1 2 104 rfl false i1 e i2 i3 i1 i2 h2
      have h49 : ψ 20 = true := tt_of fun e =>
        H 3 20 2 3 1 2 104 rfl false i3 e i2 i3 i1 i2 h2
      have h50 : ψ 121 = false := ff_of fun e =>
        H 20 20 0 22 0 20 121 rfl true h49 h49 i0 h48 i0 h49 e
      have h51 : ψ 101 = true := tt_of fun e =>
        H 2 121 1 104 2 101 204 rfl false i2 h50 i1 h2 i2 e i9
      have h52 : ψ 100 = true := tt_of fun e =>
        H 2 121 1 104 3 100 204 rfl false i2 h50 i1 h2 i3 e i9
      have h53 : ψ 201 = false := ff_of fun e =>
        H 20 100 0 102 0 100 201 rfl true h49 h52 i0 i5 i0 h52 e
      have h54 : ψ 202 = false := ff_of fun e =>
        H 20 101 0 103 0 101 202 rfl true h49 h51 i0 i6 i0 h51 e
      have h55 : ψ 183 = true := tt_of fun e =>
        H 2 202 3 183 1 183 285 rfl false i2 h54 i3 e i1 e i10
      have h56 : ψ 284 = false := ff_of fun e =>
        H 20 183 0 185 0 183 284 rfl true h49 h55 i0 h1 i0 h55 e
      have h57 : ψ 386 = true := tt_of fun e =>
        H 104 201 2 285 1 284 386 rfl false h2 h53 i2 i10 i1 h56 e
      have h58 : ψ 305 = false := ff_of fun e =>
        H 0 305 102 185 100 185 386 rfl true i0 e i5 h1 h52 h1 h57
      have h59 : ψ 205 = false := ff_of fun e =>
        H 100 205 102 185 100 185 386 rfl true h52 e i5 h1 h52 h1 h57
      have h60 : ψ 203 = false := ff_of fun e =>
        H 102 203 102 185 100 185 386 rfl true i5 e i5 h1 h52 h1 h57
      have h61 : ψ 120 = false := ff_of fun e =>
        H 120 185 102 185 100 185 386 rfl true e h1 i5 h1 h52 h1 h57
      exact H 104 120 1 205 1 203 305 rfl false h2 h61 i1 h59 i1 h60 h58
  · have h62 : ψ 287 = true := tt_of fun e =>
      H 2 204 3 185 1 185 287 rfl false i2 i9 i3 h1 i1 h1 e
    have h63 : ψ 83 = false := ff_of fun e =>
      H 103 103 83 105 83 103 287 rfl true i6 i6 e i7 e i6 h62
    have h64 : ψ 101 = true := tt_of fun e =>
      H 3 101 3 83 1 83 185 rfl false i3 e i3 h63 i1 h63 h1
    have h65 : ψ 85 = false := ff_of fun e =>
      H 101 105 85 103 85 101 287 rfl true h64 i7 e i6 e h64 h62
    have h66 : ψ 19 = true := tt_of fun e =>
      H 19 85 1 85 1 83 185 rfl false e h65 i1 h65 i1 h63 h1
    have h67 : ψ 202 = false := ff_of fun e =>
      H 19 102 0 103 0 101 202 rfl true h66 i5 i0 i6 i0 h64 e
    have h68 : ψ 267 = true := tt_of fun e =>
      H 1 185 83 85 83 83 267 rfl false i1 h1 h63 h65 h63 h63 e
    have h69 : ψ 269 = true := tt_of fun e =>
      H 3 185 85 85 83 85 269 rfl false i3 h1 h65 h65 h63 h65 e
    have h70 : ψ 183 = true := tt_of fun e =>
      H 2 202 1 185 1 183 285 rfl false i2 h67 i1 h1 i1 e i10
    have h71 : ψ 182 = true := tt_of fun e =>
      H 2 202 1 185 2 182 285 rfl false i2 h67 i1 h1 i2 e i10
    have h72 : ψ 181 = true := tt_of fun e =>
      H 2 202 1 185 3 181 285 rfl false i2 h67 i1 h1 i3 e i10
    have h73 : ψ 99 = true := tt_of fun e =>
      H 2 202 1 185 85 99 285 rfl false i2 h67 i1 h1 h65 e i10
    have h74 : ψ 92 = true := tt_of fun e =>
      H 2 202 1 185 92 92 285 rfl false i2 h67 i1 h1 e e i10
    have h75 : ψ 4 = false := ff_of fun e =>
      H 101 105 4 184 4 182 287 rfl true h64 i7 e i8 e h71 h62
    have h76 : ψ 5 = false := ff_of fun e =>
      H 101 105 5 183 5 181 287 rfl true h64 i7 e h70 e h72 h62
    have h77 : ψ 94 = false := ff_of fun e =>
      H 101 105 94 94 92 94 287 rfl true h64 i7 e e h74 e h62
    have h78 : ψ 368 = false := ff_of fun e =>
      H 0 287 0 269 0 267 368 rfl true i0 h62 i0 h69 i0 h68 e
    have h79 : ψ 100 = true := tt_of fun e =>
      H 4 100 1 85 1 83 185 rfl false h75 e i1 h65 i1 h63 h1
    have h80 : ψ 10 = true := tt_of fun e =>
      H 10 94 1 85 1 83 185 rfl false e h77 i1 h65 i1 h63 h1
    have h81 : ψ 200 = false := ff_of fun e =>
      H 19 100 0 101 0 99 200 rfl true h66 h79 i0 h64 i0 h73 e
    have h82 : ψ 180 = true := tt_of fun e =>
      H 2 202 1 185 4 180 285 rfl false i2 h67 i1 h1 h75 e i10
    have h83 : ψ 90 = true := tt_of fun e =>
      H 2 202 1 185 90 94 285 rfl false i2 h67 i1 h1 e h77 i10
    have h84 : ψ 6 = false := ff_of fun e =>
      H 101 105 6 182 6 180 287 rfl true h64 i7 e h71 e h82 h62
    have h85 : ψ 86 = false := ff_of fun e =>
      H 101 105 86 102 86 100 287 rfl true h64 i7 e i5 e h79 h62
    have h86 : ψ 96 = false := ff_of fun e =>
      H 101 105 92 96 90 96 287 rfl true h64 i7 h74 e h83 e h62
    have h87 : ψ 266 = true := tt_of fun e =>
      H 2 285 3 266 1 266 368 rfl false i2 i10 i3 e i1 e h78
    have h88 : ψ 265 = true := tt_of fun e =>
      H 2 285 4 265 2 265 368 rfl false i2 i10 h75 e i2 e h78
    have h89 : ψ 264 = true := tt_of fun e =>
      H 2 285 5 264 3 264 368 rfl false i2 i10 h76 e i3 e h78
    have h90 : ψ 18 = true := tt_of fun e =>
      H 18 86 1 85 1 83 185 rfl false e h85 i1 h65 i1 h63 h1
    have h91 : ψ 191 = false := ff_of fun e =>
      H 10 100 0 92 0 90 191 rfl true h80 h79 i0 h74 i0 h83 e
    have h92 : ψ 278 = true := tt_of fun e =>
      H 6 191 83 96 83 94 278 rfl false h84 h91 h63 h86 h63 h77 e
    have h93 : ψ 375 = true := tt_of fun e =>
      H 94 200 85 191 83 191 375 rfl false h77 h81 h65 h91 h63 h91 e
    have h94 : ψ 294 = false := ff_of fun e =>
      H 0 294 10 266 10 264 375 rfl true i0 e h80 h87 h80 h89 h93
    have h95 : ψ 276 = false := ff_of fun e =>
      H 18 276 10 266 10 264 375 rfl true h90 e h80 h87 h80 h89 h93
    have h96 : ψ 275 = false := ff_of fun e =>
      H 19 275 10 266 10 264 375 rfl true h66 e h80 h87 h80 h89 h93
    have h97 : ψ 273 = false := ff_of fun e =>
      H 21 273 10 266 10 264 375 rfl true i4 e h80 h87 h80 h89 h93
    have h98 : ψ 376 = true := tt_of fun e =>
      H 1 294 1 276 2 273 376 rfl false i1 h94 i1 h95 i2 h97 e
    have h99 : ψ 295 = false := ff_of fun e =>
      H 0 295 10 267 10 265 376 rfl true i0 e h80 h68 h80 h88 h98
    have h100 : ψ 277 = false := ff_of fun e =>
      H 18 277 10 267 10 265 376 rfl true h90 e h80 h68 h80 h88 h98
    have h101 : ψ 377 = true := tt_of fun e =>
      H 1 295 1 277 1 275 377 rfl false i1 h99 i1 h100 i1 h96 e
    exact H 18 278 0 278 10 266 377 rfl true h90 h92 i0 h92 h80 h87 h101

private theorem cert_T_34 {ψ : ℕ → Bool} (H : CodeAvoids ψ)
    (i0 : ψ 0 = true)
    (i1 : ψ 1 = false)
    (i2 : ψ 2 = false)
    (i3 : ψ 3 = false)
    (i4 : ψ 21 = true)
    (i5 : ψ 102 = true)
    (i6 : ψ 103 = true)
    (i7 : ψ 105 = true)
    (i8 : ψ 184 = true)
    (i9 : ψ 204 = false) : False := by
  rcases Bool.eq_false_or_eq_true (ψ 285) with h1 | h1
  · have h2 : ψ 186 = false := ff_of fun e =>
      H 102 102 0 186 0 184 285 rfl true i5 i5 i0 e i0 i8 h1
    have h3 : ψ 165 = false := ff_of fun e =>
      H 102 102 21 165 0 184 285 rfl true i5 i5 i4 e i0 i8 h1
    have h4 : ψ 81 = false := ff_of fun e =>
      H 102 102 81 105 0 184 285 rfl true i5 i5 e i7 i0 i8 h1
    have h5 : ψ 83 = false := ff_of fun e =>
      H 102 102 83 103 0 184 285 rfl true i5 i5 e i6 i0 i8 h1
    have h6 : ψ 93 = false := ff_of fun e =>
      H 102 102 93 93 0 184 285 rfl true i5 i5 e e i0 i8 h1
    have h7 : ψ 287 = true := tt_of fun e =>
      H 2 204 2 186 93 93 287 rfl false i2 i9 i2 h2 h6 h6 e
    have h8 : ψ 368 = true := tt_of fun e =>
      H 83 204 83 186 81 186 368 rfl false h5 i9 h5 h2 h4 h2 e
    have h9 : ψ 267 = true := tt_of fun e =>
      H 93 93 3 165 1 165 267 rfl false h6 h6 i3 h3 i1 h3 e
    have h10 : ψ 269 = false := ff_of fun e =>
      H 0 287 0 269 0 267 368 rfl true i0 h7 i0 e i0 h9 h8
    have h11 : ψ 167 = false := ff_of fun e =>
      H 0 287 102 167 0 267 368 rfl true i0 h7 i5 e i0 h9 h8
    exact H 2 186 3 167 1 167 269 rfl false i2 h2 i3 h11 i1 h11 h10
  · exact cert_T_35 H i0 i1 i2 i3 i4 i5 i6 i7 i8 i9 h1

private theorem cert_T_33 {ψ : ℕ → Bool} (H : CodeAvoids ψ)
    (i0 : ψ 0 = true)
    (i1 : ψ 1 = false)
    (i2 : ψ 2 = false)
    (i3 : ψ 3 = false)
    (i4 : ψ 21 = true)
    (i5 : ψ 102 = true)
    (i6 : ψ 103 = true)
    (i7 : ψ 105 = true)
    (i8 : ψ 204 = false) : False := by
  rcases Bool.eq_false_or_eq_true (ψ 184) with h1 | h1
  · exact cert_T_34 H i0 i1 i2 i3 i4 i5 i6 i7 h1 i8
  · have h2 : ψ 286 = true := tt_of fun e =>
      H 1 204 3 184 1 184 286 rfl false i1 i8 i3 h1 i1 h1 e
    have h3 : ψ 82 = false := ff_of fun e =>
      H 102 103 82 105 82 103 286 rfl true i5 i6 e i7 e i6 h2
    have h4 : ψ 101 = true := tt_of fun e =>
      H 2 101 3 82 1 82 184 rfl false i2 e i3 h3 i1 h3 h1
    have h5 : ψ 100 = true := tt_of fun e =>
      H 3 100 3 82 1 82 184 rfl false i3 e i3 h3 i1 h3 h1
    have h6 : ψ 84 = false := ff_of fun e =>
      H 100 105 84 103 84 101 286 rfl true h5 i7 e i6 e h4 h2
    have h7 : ψ 367 = true := tt_of fun e =>
      H 82 204 84 184 82 184 367 rfl false h3 i8 h6 h1 h3 h1 e
    have h8 : ψ 166 = false := ff_of fun e =>
      H 0 286 102 166 100 166 367 rfl true i0 h2 i5 e h5 e h7
    have h9 : ψ 163 = false := ff_of fun e =>
      H 0 286 105 163 103 163 367 rfl true i0 h2 i7 e i6 e h7
    have h10 : ψ 266 = true := tt_of fun e =>
      H 1 184 1 166 2 163 266 rfl false i1 h1 i1 h8 i2 h9 e
    have h11 : ψ 268 = true := tt_of fun e =>
      H 3 184 3 166 1 166 268 rfl false i3 h1 i3 h8 i1 h8 e
    exact H 0 286 0 268 0 266 367 rfl true i0 h2 i0 h11 i0 h10 h7

private theorem cert_T_36 {ψ : ℕ → Bool} (H : CodeAvoids ψ)
    (i0 : ψ 0 = true)
    (i1 : ψ 1 = false)
    (i2 : ψ 2 = false)
    (i3 : ψ 3 = false)
    (i4 : ψ 21 = true)
    (i5 : ψ 103 = true)
    (i6 : ψ 105 = false) : False := by
  have h1 : ψ 23 = true := tt_of fun e =>
    H 1 23 3 3 1 3 105 rfl false i1 e i3 i3 i1 i3 i6
  have h2 : ψ 22 = true := tt_of fun e =>
    H 2 22 3 3 1 3 105 rfl false i2 e i3 i3 i1 i3 i6
  have h3 : ψ 12 = true := tt_of fun e =>
    H 12 12 3 3 1 3 105 rfl false e e i3 i3 i1 i3 i6
  have h4 : ψ 123 = false := ff_of fun e =>
    H 21 21 12 12 0 22 123 rfl true i4 i4 h3 h3 i0 h2 e
  rcases Bool.eq_false_or_eq_true (ψ 84) with h5 | h5
  · have h6 : ψ 206 = false := ff_of fun e =>
      H 22 103 23 84 21 84 206 rfl true h2 i5 h1 h5 i4 h5 e
    have h7 : ψ 104 = true := tt_of fun e =>
      H 2 123 2 105 1 104 206 rfl false i2 h4 i2 i6 i1 e h6
    have h8 : ψ 102 = true := tt_of fun e =>
      H 2 123 2 105 3 102 206 rfl false i2 h4 i2 i6 i3 e h6
    have h9 : ψ 287 = false := ff_of fun e =>
      H 102 104 84 104 84 102 287 rfl true h8 h7 h5 h7 h5 h8 e
    have h10 : ψ 204 = false := ff_of fun e =>
      H 21 102 21 84 0 103 204 rfl true i4 h8 i4 h5 i0 i5 e
    have h11 : ψ 205 = false := ff_of fun e =>
      H 21 103 22 84 0 104 205 rfl true i4 i5 h2 h5 i0 h7 e
    have h12 : ψ 185 = true := tt_of fun e =>
      H 1 205 3 185 1 185 287 rfl false i1 h11 i3 e i1 e h9
    have h13 : ψ 86 = false := ff_of fun e =>
      H 0 104 0 86 0 84 185 rfl true i0 h7 i0 e i0 h5 h12
    have h14 : ψ 188 = true := tt_of fun e =>
      H 2 105 3 86 1 86 188 rfl false i2 i6 i3 h13 i1 h13 e
    have h15 : ψ 101 = true := tt_of fun e =>
      H 1 123 1 105 3 101 205 rfl false i1 h4 i1 i6 i3 e h11
    have h16 : ψ 18 = true := tt_of fun e =>
      H 1 123 1 105 18 86 205 rfl false i1 h4 i1 i6 e h13 h11
    have h17 : ψ 19 = true := tt_of fun e =>
      H 2 123 2 105 19 86 206 rfl false i2 h4 i2 i6 e h13 h6
    have h18 : ψ 286 = false := ff_of fun e =>
      H 101 104 84 103 0 185 286 rfl true h15 h7 h5 i5 i0 h12 e
    have h19 : ψ 120 = false := ff_of fun e =>
      H 18 21 0 21 0 19 120 rfl true h16 i4 i0 i4 i0 h17 e
    have h20 : ψ 202 = false := ff_of fun e =>
      H 18 103 0 103 0 101 202 rfl true h16 i5 i0 i5 i0 h15 e
    have h21 : ψ 203 = false := ff_of fun e =>
      H 18 104 0 104 0 102 203 rfl true h16 h7 i0 h7 i0 h8 e
    have h22 : ψ 184 = true := tt_of fun e =>
      H 1 204 3 184 1 184 286 rfl false i1 h10 i3 e i1 e h18
    have h23 : ψ 100 = true := tt_of fun e =>
      H 1 120 3 100 1 100 202 rfl false i1 h19 i3 e i1 e h20
    have h24 : ψ 285 = false := ff_of fun e =>
      H 19 185 84 102 0 184 285 rfl true h17 h12 h5 h8 i0 h22 e
    have h25 : ψ 201 = false := ff_of fun e =>
      H 18 102 0 102 0 100 201 rfl true h16 h8 i0 h8 i0 h23 e
    have h26 : ψ 183 = true := tt_of fun e =>
      H 1 203 3 183 1 183 285 rfl false i1 h21 i3 e i1 e h24
    have h27 : ψ 368 = false := ff_of fun e =>
      H 102 185 84 185 84 183 368 rfl true h8 h12 h5 h12 h5 h26 e
    have h28 : ψ 82 = false := ff_of fun e =>
      H 0 102 0 84 0 82 183 rfl true i0 h8 i0 h5 i0 e h26
    have h29 : ψ 284 = false := ff_of fun e =>
      H 18 185 0 185 0 183 284 rfl true h16 h12 i0 h12 i0 h26 e
    have h30 : ψ 99 = true := tt_of fun e =>
      H 1 204 82 105 86 99 286 rfl false i1 h10 h28 i6 h13 e h18
    have h31 : ψ 266 = true := tt_of fun e =>
      H 1 286 3 266 1 266 368 rfl false i1 h18 i3 e i1 e h27
    have h32 : ψ 200 = false := ff_of fun e =>
      H 18 101 0 101 0 99 200 rfl true h16 h15 i0 h15 i0 h30 e
    have h33 : ψ 386 = true := tt_of fun e =>
      H 105 200 1 286 1 284 386 rfl false i6 h32 i1 h18 i1 h29 e
    have h34 : ψ 221 = false := ff_of fun e =>
      H 84 221 21 266 19 266 386 rfl true h5 e i4 h31 h17 h31 h33
    have h35 : ψ 117 = false := ff_of fun e =>
      H 117 188 21 266 19 266 386 rfl true e h14 i4 h31 h17 h31 h33
    have h36 : ψ 121 = false := ff_of fun e =>
      H 121 184 21 266 19 266 386 rfl true e h22 i4 h31 h17 h31 h33
    have h37 : ψ 138 = true := tt_of fun e =>
      H 2 138 1 121 3 117 221 rfl false i2 e i1 h36 i3 h35 h34
    have h38 : ψ 303 = true := tt_of fun e =>
      H 1 221 1 203 1 201 303 rfl false i1 h34 i1 h21 i1 h25 e
    exact H 84 138 19 185 18 184 303 rfl true h5 h37 h17 h12 h16 h22 h38
  · rcases Bool.eq_false_or_eq_true (ψ 20) with h39 | h39
    · have h40 : ψ 121 = false := ff_of fun e =>
        H 20 20 0 22 0 20 121 rfl true h39 h39 i0 h2 i0 h39 e
      have h41 : ψ 122 = false := ff_of fun e =>
        H 20 21 0 23 0 21 122 rfl true h39 i4 i0 h1 i0 i4 e
      rcases Bool.eq_false_or_eq_true (ψ 38) with h42 | h42
      · have h43 : ψ 139 = false := ff_of fun e =>
          H 20 38 20 20 0 38 139 rfl true h39 h42 h39 h39 i0 h42 e
        have h44 : ψ 141 = false := ff_of fun e =>
          H 22 38 20 22 20 20 141 rfl true h2 h42 h39 h2 h39 h39 e
        have h45 : ψ 142 = false := ff_of fun e =>
          H 23 38 20 23 20 21 142 rfl true h1 h42 h39 h1 h39 i4 e
        have h46 : ψ 223 = true := tt_of fun e =>
          H 1 141 1 123 1 121 223 rfl false i1 h44 i1 h4 i1 h40 e
        have h47 : ψ 224 = true := tt_of fun e =>
          H 1 142 2 123 1 122 224 rfl false i1 h45 i2 h4 i1 h41 e
        have h48 : ψ 120 = false := ff_of fun e =>
          H 23 120 22 103 20 103 224 rfl true h1 e h2 i5 h39 i5 h47
        have h49 : ψ 40 = false := ff_of fun e =>
          H 40 103 22 103 20 103 224 rfl true e i5 h2 i5 h39 i5 h47
        have h50 : ψ 241 = true := tt_of fun e =>
          H 40 120 1 141 1 139 241 rfl false h49 h48 i1 h44 i1 h43 e
        have h51 : ψ 242 = true := tt_of fun e =>
          H 40 121 1 142 2 139 242 rfl false h49 h40 i1 h45 i2 h43 e
        have h52 : ψ 60 = true := tt_of fun e =>
          H 1 60 3 40 1 40 142 rfl false i1 e i3 h49 i1 h49 h45
        have h53 : ψ 58 = true := tt_of fun e =>
          H 3 58 3 40 1 40 142 rfl false i3 e i3 h49 i1 h49 h45
        have h54 : ψ 159 = false := ff_of fun e =>
          H 20 58 0 60 0 58 159 rfl true h39 h53 i0 h52 i0 h53 e
        have h55 : ψ 222 = true := tt_of fun e =>
          H 2 139 1 122 1 120 222 rfl false i2 h43 i1 h41 i1 h48 e
        have h56 : ψ 18 = false := ff_of fun e =>
          H 38 103 20 103 18 103 222 rfl true h42 i5 h39 i5 e i5 h55
        have h57 : ψ 101 = false := ff_of fun e =>
          H 38 103 20 103 20 101 222 rfl true h42 i5 h39 i5 h39 e h55
        have h58 : ψ 99 = false := ff_of fun e =>
          H 38 103 20 103 22 99 222 rfl true h42 i5 h39 i5 h2 e h55
        have h59 : ψ 83 = false := ff_of fun e =>
          H 38 103 20 103 38 83 222 rfl true h42 i5 h39 i5 h42 e h55
        have h60 : ψ 85 = false := ff_of fun e =>
          H 58 85 22 103 20 103 224 rfl true h53 e h2 i5 h39 i5 h47
        have h61 : ψ 240 = true := tt_of fun e =>
          H 18 141 2 139 18 121 240 rfl false h56 h44 i2 h43 h56 h40 e
        have h62 : ψ 287 = true := tt_of fun e =>
          H 83 123 83 105 85 101 287 rfl false h59 h4 h59 i6 h60 h57 e
        have h63 : ψ 166 = false := ff_of fun e =>
          H 103 103 22 166 20 166 287 rfl true i5 i5 h2 e h39 e h62
        have h64 : ψ 305 = true := tt_of fun e =>
          H 83 141 40 166 83 121 305 rfl false h59 h44 h49 h63 h59 h40 e
        have h65 : ψ 204 = false := ff_of fun e =>
          H 0 224 103 103 0 204 305 rfl true i0 h47 i5 i5 i0 e h64
        have h66 : ψ 321 = true := tt_of fun e =>
          H 99 141 18 204 99 121 321 rfl false h58 h44 h56 h65 h58 h40 e
        have h67 : ψ 220 = false := ff_of fun e =>
          H 0 240 0 222 0 220 321 rfl true i0 h61 i0 h55 i0 e h66
        have h68 : ψ 322 = true := tt_of fun e =>
          H 99 142 3 220 1 220 322 rfl false h58 h45 i3 h67 i1 h67 e
        have h69 : ψ 221 = false := ff_of fun e =>
          H 0 241 0 223 0 221 322 rfl true i0 h50 i0 h46 i0 e h68
        have h70 : ψ 323 = true := tt_of fun e =>
          H 83 159 3 221 1 221 323 rfl false h59 h54 i3 h69 i1 h69 e
        exact H 0 242 0 224 0 222 323 rfl true i0 h51 i0 h47 i0 h55 h70
      · have h71 : ψ 224 = true := tt_of fun e =>
          H 38 105 2 123 1 122 224 rfl false h42 i6 i2 h4 i1 h41 e
        have h72 : ψ 120 = false := ff_of fun e =>
          H 23 120 22 103 20 103 224 rfl true h1 e h2 i5 h39 i5 h71
        have h73 : ψ 18 = true := tt_of fun e =>
          H 1 38 3 18 1 18 120 rfl false i1 h42 i3 e i1 e h72
        have h74 : ψ 119 = false := ff_of fun e =>
          H 18 20 0 20 0 18 119 rfl true h73 h39 i0 h39 i0 h73 e
        have h75 : ψ 305 = true := tt_of fun e =>
          H 105 119 84 122 84 120 305 rfl false i6 h74 h5 h41 h5 h72 e
        have h76 : ψ 186 = false := ff_of fun e =>
          H 0 224 103 103 18 186 305 rfl true i0 h71 i5 i5 h73 e h75
        have h77 : ψ 102 = false := ff_of fun e =>
          H 0 224 103 103 102 102 305 rfl true i0 h71 i5 i5 e e h75
        exact H 3 102 3 84 1 84 186 rfl false i3 h77 i3 h5 i1 h5 h76
    · have h78 : ψ 104 = true := tt_of fun e =>
        H 3 20 2 3 1 2 104 rfl false i3 h39 i2 i3 i1 i2 e
      have h79 : ψ 4 = true := tt_of fun e =>
        H 4 20 3 3 1 3 105 rfl false e h39 i3 i3 i1 i3 i6
      have h80 : ψ 124 = false := ff_of fun e =>
        H 21 22 4 21 0 23 124 rfl true i4 h2 h79 i4 i0 h1 e
      have h81 : ψ 205 = true := tt_of fun e =>
        H 1 123 1 105 20 84 205 rfl false i1 h4 i1 i6 h39 h5 e
      have h82 : ψ 106 = false := ff_of fun e =>
        H 21 103 0 106 0 104 205 rfl true i4 i5 i0 e i0 h78 h81
      have h83 : ψ 102 = false := ff_of fun e =>
        H 21 103 4 102 0 104 205 rfl true i4 i5 h79 e i0 h78 h81
      have h84 : ψ 85 = false := ff_of fun e =>
        H 21 103 21 85 0 104 205 rfl true i4 i5 i4 e i0 h78 h81
      have h85 : ψ 83 = false := ff_of fun e =>
        H 21 103 23 83 0 104 205 rfl true i4 i5 h1 e i0 h78 h81
      have h86 : ψ 206 = true := tt_of fun e =>
        H 1 124 1 106 3 102 206 rfl false i1 h80 i1 h82 i3 h83 e
      have h87 : ψ 82 = false := ff_of fun e =>
        H 21 104 4 103 23 82 206 rfl true i4 h78 h79 i5 h1 e h86
      have h88 : ψ 267 = true := tt_of fun e =>
        H 84 102 83 85 82 84 267 rfl false h5 h83 h85 h84 h87 h5 e
      have h89 : ψ 269 = true := tt_of fun e =>
        H 82 106 85 85 83 85 269 rfl false h87 h82 h84 h84 h85 h84 e
      have h90 : ψ 286 = true := tt_of fun e =>
        H 82 123 82 105 83 102 286 rfl false h87 h4 h87 i6 h85 h83 e
      have h91 : ψ 164 = false := ff_of fun e =>
        H 0 205 23 164 21 164 286 rfl true i0 h81 h1 e i4 e h90
      have h92 : ψ 287 = true := tt_of fun e =>
        H 82 124 82 106 84 102 287 rfl false h87 h80 h87 h82 h5 h83 e
      have h93 : ψ 165 = false := ff_of fun e =>
        H 0 206 23 165 21 165 287 rfl true i0 h86 h1 e i4 e h92
      have h94 : ψ 368 = true := tt_of fun e =>
        H 123 164 105 164 102 165 368 rfl false h4 h91 i6 h91 h83 h93 e
      exact H 0 287 0 269 0 267 368 rfl true i0 h92 i0 h89 i0 h88 h94

private theorem cert_T_37 {ψ : ℕ → Bool} (H : CodeAvoids ψ)
    (i0 : ψ 0 = true)
    (i1 : ψ 1 = false)
    (i2 : ψ 2 = false)
    (i3 : ψ 103 = false) : False := by
  have h1 : ψ 21 = true := tt_of fun e =>
    H 1 21 2 2 1 1 103 rfl false i1 e i2 i2 i1 i1 i3
  have h2 : ψ 20 = true := tt_of fun e =>
    H 2 20 2 2 1 1 103 rfl false i2 e i2 i2 i1 i1 i3
  have h3 : ψ 11 = true := tt_of fun e =>
    H 11 11 2 2 1 1 103 rfl false e e i2 i2 i1 i1 i3
  have h4 : ψ 121 = false := ff_of fun e =>
    H 20 20 11 11 0 20 121 rfl true h2 h2 h3 h3 i0 h2 e
  rcases Bool.eq_false_or_eq_true (ψ 4) with h5 | h5
  · have h6 : ψ 123 = false := ff_of fun e =>
      H 21 21 4 20 11 11 123 rfl true h1 h1 h5 h2 h3 h3 e
    rcases Bool.eq_false_or_eq_true (ψ 13) with h7 | h7
    · have h8 : ψ 112 = false := ff_of fun e =>
        H 11 20 0 13 0 11 112 rfl true h3 h2 i0 h7 i0 h3 e
      have h9 : ψ 114 = false := ff_of fun e =>
        H 13 20 4 11 0 13 114 rfl true h7 h2 h5 h3 i0 h7 e
      rcases Bool.eq_false_or_eq_true (ψ 31) with h10 | h10
      · have h11 : ψ 132 = false := ff_of fun e =>
          H 20 31 13 20 0 31 132 rfl true h2 h10 h7 h2 i0 h10 e
        have h12 : ψ 133 = false := ff_of fun e =>
          H 21 31 13 21 11 21 133 rfl true h1 h10 h7 h1 h3 h1 e
        have h13 : ψ 214 = true := tt_of fun e =>
          H 1 132 1 114 1 112 214 rfl false i1 h11 i1 h9 i1 h8 e
        have h14 : ψ 102 = false := ff_of fun e =>
          H 31 102 13 102 11 102 214 rfl true h10 e h7 e h3 e h13
        have h15 : ψ 215 = true := tt_of fun e =>
          H 1 133 2 114 2 112 215 rfl false i1 h12 i2 h9 i2 h8 e
        have h16 : ψ 305 = true := tt_of fun e =>
          H 103 121 103 103 102 102 305 rfl false i3 h4 i3 i3 h14 h14 e
        have h17 : ψ 204 = true := tt_of fun e =>
          H 2 121 2 103 1 102 204 rfl false i2 h4 i2 i3 i1 h14 e
        have h18 : ψ 92 = false := ff_of fun e =>
          H 31 92 13 92 11 92 204 rfl true h10 e h7 e h3 e h17
        have h19 : ψ 202 = false := ff_of fun e =>
          H 20 204 4 202 0 204 305 rfl true h2 h17 h5 e i0 h17 h16
        have h20 : ψ 195 = false := ff_of fun e =>
          H 20 204 11 195 0 204 305 rfl true h2 h17 h3 e i0 h17 h16
        have h21 : ψ 314 = true := tt_of fun e =>
          H 112 121 92 123 92 121 314 rfl false h8 h4 h18 h6 h18 h4 e
        have h22 : ψ 213 = false := ff_of fun e =>
          H 20 213 0 215 0 213 314 rfl true h2 e i0 h15 i0 e h21
        have h23 : ψ 94 = true := tt_of fun e =>
          H 2 112 2 94 2 92 195 rfl false i2 h8 i2 e i2 h18 h20
        have h24 : ψ 9 = true := tt_of fun e =>
          H 9 112 1 102 9 92 202 rfl false e h8 i1 h14 e h18 h19
        have h25 : ψ 110 = false := ff_of fun e =>
          H 13 110 11 94 9 94 204 rfl true h7 e h3 h23 h24 h23 h17
        have h26 : ψ 29 = false := ff_of fun e =>
          H 29 94 11 94 9 94 204 rfl true e h23 h3 h23 h24 h23 h17
        exact H 29 103 2 112 2 110 213 rfl false h26 i3 i2 h8 i2 h25 h22
      · have h27 : ψ 215 = true := tt_of fun e =>
          H 31 103 2 114 2 112 215 rfl false h10 i3 i2 h9 i2 h8 e
        have h28 : ψ 224 = true := tt_of fun e =>
          H 31 112 2 123 2 121 224 rfl false h10 h8 i2 h6 i2 h4 e
        rcases Bool.eq_false_or_eq_true (ψ 9) with h29 | h29
        · have h30 : ψ 110 = false := ff_of fun e =>
            H 9 20 0 11 0 9 110 rfl true h29 h2 i0 h3 i0 h29 e
          have h31 : ψ 314 = true := tt_of fun e =>
            H 110 123 103 112 103 110 314 rfl false h30 h6 i3 h8 i3 h30 e
          have h32 : ψ 213 = false := ff_of fun e =>
            H 9 224 0 215 0 213 314 rfl true h29 h28 i0 h27 i0 e h31
          have h33 : ψ 202 = false := ff_of fun e =>
            H 9 224 0 215 11 202 314 rfl true h29 h28 i0 h27 h3 e h31
          have h34 : ψ 200 = false := ff_of fun e =>
            H 9 224 0 215 13 200 314 rfl true h29 h28 i0 h27 h7 e h31
          have h35 : ψ 193 = false := ff_of fun e =>
            H 9 224 0 215 20 193 314 rfl true h29 h28 i0 h27 h2 e h31
          have h36 : ψ 192 = false := ff_of fun e =>
            H 9 224 0 215 21 192 314 rfl true h29 h28 i0 h27 h1 e h31
          have h37 : ψ 323 = true := tt_of fun e =>
            H 121 121 31 193 110 112 323 rfl false h4 h4 h10 h35 h30 h8 e
          have h38 : ψ 404 = true := tt_of fun e =>
            H 110 213 103 202 103 200 404 rfl false h30 h32 i3 h33 i3 h34 e
          have h39 : ψ 294 = false := ff_of fun e =>
            H 0 323 11 294 9 294 404 rfl true i0 h37 h3 e h29 e h38
          exact H 103 110 2 193 1 192 294 rfl false i3 h30 i2 h35 i1 h36 h39
        · have h40 : ψ 213 = true := tt_of fun e =>
            H 9 123 2 112 9 103 213 rfl false h29 h6 i2 h8 h29 i3 e
          have h41 : ψ 233 = true := tt_of fun e =>
            H 31 121 31 103 9 123 233 rfl false h10 h4 h10 i3 h29 h6 e
          have h42 : ψ 314 = false := ff_of fun e =>
            H 0 233 0 215 0 213 314 rfl true i0 h41 i0 h27 i0 h40 e
          have h43 : ψ 204 = true := tt_of fun e =>
            H 112 121 103 112 9 204 314 rfl false h8 h4 i3 h8 h29 e h42
          have h44 : ψ 99 = true := tt_of fun e =>
            H 112 121 103 112 99 114 314 rfl false h8 h4 i3 h8 e h9 h42
          have h45 : ψ 101 = true := tt_of fun e =>
            H 112 121 103 112 101 112 314 rfl false h8 h4 i3 h8 e h8 h42
          have h46 : ψ 110 = true := tt_of fun e =>
            H 112 121 103 112 103 110 314 rfl false h8 h4 i3 h8 i3 e h42
          exact H 13 110 4 101 4 99 204 rfl true h7 h46 h5 h45 h5 h44 h43
    · have h47 : ψ 9 = true := tt_of fun e =>
        H 9 13 2 2 1 1 103 rfl false e h7 i2 i2 i1 i1 i3
      have h48 : ψ 110 = false := ff_of fun e =>
        H 9 20 0 11 0 9 110 rfl true h47 h2 i0 h3 i0 h47 e
      have h49 : ψ 112 = false := ff_of fun e =>
        H 11 20 4 9 0 11 112 rfl true h3 h2 h5 h47 i0 h3 e
      have h50 : ψ 215 = true := tt_of fun e =>
        H 13 121 13 103 2 112 215 rfl false h7 h4 h7 i3 i2 h49 e
      have h51 : ψ 314 = true := tt_of fun e =>
        H 110 123 103 112 103 110 314 rfl false h48 h6 i3 h49 i3 h48 e
      have h52 : ψ 213 = false := ff_of fun e =>
        H 20 213 0 215 0 213 314 rfl true h2 e i0 h50 i0 e h51
      have h53 : ψ 323 = true := tt_of fun e =>
        H 121 121 103 121 110 112 323 rfl false h4 h4 i3 h4 h48 h49 e
      have h54 : ψ 222 = false := ff_of fun e =>
        H 20 222 9 215 0 222 323 rfl true h2 e h47 h50 i0 e h53
      have h55 : ψ 119 = true := tt_of fun e =>
        H 13 119 2 112 2 110 213 rfl false h7 e i2 h49 i2 h48 h52
      have h56 : ψ 29 = true := tt_of fun e =>
        H 29 103 2 112 2 110 213 rfl false e i3 i2 h49 i2 h48 h52
      have h57 : ψ 18 = true := tt_of fun e =>
        H 18 123 2 121 18 103 222 rfl false e h6 i2 h4 e i3 h54
      exact H 9 29 0 20 0 18 119 rfl true h47 h56 i0 h2 i0 h57 h55
  · have h58 : ψ 18 = true := tt_of fun e =>
      H 4 18 2 2 1 1 103 rfl false h5 e i2 i2 i1 i1 i3
    have h59 : ψ 119 = false := ff_of fun e =>
      H 18 20 0 20 0 18 119 rfl true h58 h2 i0 h2 i0 h58 e
    have h60 : ψ 206 = true := tt_of fun e =>
      H 4 121 4 103 2 103 206 rfl false h5 h4 h5 i3 i2 i3 e
    have h61 : ψ 323 = true := tt_of fun e =>
      H 121 121 103 121 103 119 323 rfl false h4 h4 i3 h4 i3 h59 e
    have h62 : ψ 222 = false := ff_of fun e =>
      H 20 222 18 206 0 222 323 rfl true h2 e h58 h60 i0 e h61
    have h63 : ψ 137 = true := tt_of fun e =>
      H 4 137 2 121 2 119 222 rfl false h5 e i2 h4 i2 h59 h62
    have h64 : ψ 38 = true := tt_of fun e =>
      H 38 103 2 121 2 119 222 rfl false e i3 i2 h4 i2 h59 h62
    exact H 18 38 0 38 18 18 137 rfl true h58 h64 i0 h64 h58 h58 h63

private theorem cert_T {ψ : ℕ → Bool} (H : CodeAvoids ψ)
    (i0 : ψ 0 = true) : False := by
  rcases Bool.eq_false_or_eq_true (ψ 1) with h1 | h1
  · rcases Bool.eq_false_or_eq_true (ψ 101) with h2 | h2
    · exact cert_T_2 H i0 h1 h2
    · rcases Bool.eq_false_or_eq_true (ψ 2) with h3 | h3
      · rcases Bool.eq_false_or_eq_true (ψ 20) with h4 | h4
        · have h5 : ψ 103 = false := ff_of fun e =>
            H 2 20 2 2 0 2 103 rfl true h3 h4 h3 h3 i0 h3 e
          have h6 : ψ 121 = false := ff_of fun e =>
            H 20 20 2 20 0 20 121 rfl true h4 h4 h3 h4 i0 h4 e
          have h7 : ψ 303 = true := tt_of fun e =>
            H 101 121 101 103 101 101 303 rfl false h2 h6 h2 h5 h2 h2 e
          have h8 : ψ 202 = false := ff_of fun e =>
            H 20 202 2 202 0 202 303 rfl true h4 e h3 e i0 e h7
          have h9 : ψ 305 = true := tt_of fun e =>
            H 103 121 103 103 101 103 305 rfl false h5 h6 h5 h5 h2 h5 e
          have h10 : ψ 204 = false := ff_of fun e =>
            H 20 204 2 204 0 204 305 rfl true h4 e h3 e i0 e h9
          have h11 : ψ 323 = true := tt_of fun e =>
            H 121 121 103 121 101 121 323 rfl false h6 h6 h5 h6 h2 h6 e
          have h12 : ψ 222 = false := ff_of fun e =>
            H 20 222 2 222 0 222 323 rfl true h4 e h3 e i0 e h11
          have h13 : ψ 404 = true := tt_of fun e =>
            H 101 222 101 204 101 202 404 rfl false h2 h12 h2 h10 h2 h8 e
          exact H 0 323 0 305 0 303 404 rfl true i0 h11 i0 h9 i0 h7 h13
        · rcases Bool.eq_false_or_eq_true (ψ 103) with h14 | h14
          · have h15 : ψ 22 = false := ff_of fun e =>
              H 0 22 2 2 0 2 103 rfl true i0 e h3 h3 i0 h3 h14
            have h16 : ψ 11 = false := ff_of fun e =>
              H 11 11 2 2 0 2 103 rfl true e e h3 h3 i0 h3 h14
            rcases Bool.eq_false_or_eq_true (ψ 9) with h17 | h17
            · have h18 : ψ 13 = false := ff_of fun e =>
                H 9 13 2 2 0 2 103 rfl true h17 e h3 h3 i0 h3 h14
              have h19 : ψ 123 = true := tt_of fun e =>
                H 20 22 11 13 11 11 123 rfl false h4 h15 h16 h18 h16 h16 e
              have h20 : ψ 125 = true := tt_of fun e =>
                H 22 22 13 13 11 13 125 rfl false h15 h15 h18 h18 h16 h18 e
              have h21 : ψ 204 = false := ff_of fun e =>
                H 0 123 2 103 0 103 204 rfl true i0 h19 h3 h14 i0 h14 e
              have h22 : ψ 92 = true := tt_of fun e =>
                H 22 101 13 92 11 92 204 rfl false h15 h2 h18 e h16 e h21
              have h23 : ψ 83 = true := tt_of fun e =>
                H 22 101 22 83 20 83 204 rfl false h15 h2 h15 e h4 e h21
              have h24 : ψ 184 = false := ff_of fun e =>
                H 0 103 2 83 0 83 184 rfl true i0 h14 h3 h23 i0 h23 e
              have h25 : ψ 193 = false := ff_of fun e =>
                H 9 103 2 92 0 92 193 rfl true h17 h14 h3 h22 i0 h22 e
              have h26 : ψ 296 = true := tt_of fun e =>
                H 11 204 13 184 11 184 296 rfl false h16 h21 h18 h24 h16 h24 e
              have h27 : ψ 197 = false := ff_of fun e =>
                H 92 123 0 197 92 103 296 rfl true h22 h19 i0 e h22 h14 h26
              have h28 : ψ 195 = false := ff_of fun e =>
                H 92 123 2 195 92 103 296 rfl true h22 h19 h3 e h22 h14 h26
              have h29 : ψ 114 = false := ff_of fun e =>
                H 92 123 83 114 92 103 296 rfl true h22 h19 h23 e h22 h14 h26
              have h30 : ψ 105 = false := ff_of fun e =>
                H 92 123 92 105 92 103 296 rfl true h22 h19 h22 e h22 h14 h26
              have h31 : ψ 94 = false := ff_of fun e =>
                H 92 123 94 103 92 103 296 rfl true h22 h19 e h14 h22 h14 h26
              have h32 : ψ 305 = true := tt_of fun e =>
                H 20 204 11 195 11 193 305 rfl false h4 h21 h16 h28 h16 h25 e
              have h33 : ψ 121 = false := ff_of fun e =>
                H 103 121 83 123 83 121 305 rfl true h14 e h23 h19 h23 e h32
              have h34 : ψ 112 = false := ff_of fun e =>
                H 112 112 83 123 92 112 305 rfl true e e h23 h19 h22 e h32
              have h35 : ψ 314 = true := tt_of fun e =>
                H 112 121 11 204 20 193 314 rfl false h34 h33 h16 h21 h4 h25 e
              have h36 : ψ 130 = false := ff_of fun e =>
                H 103 130 92 123 83 130 314 rfl true h14 e h22 h19 h23 e h35
              have h37 : ψ 110 = false := ff_of fun e =>
                H 110 123 92 123 103 110 314 rfl true e h19 h22 h19 h14 e h35
              have h38 : ψ 321 = true := tt_of fun e =>
                H 110 130 101 121 110 110 321 rfl false h37 h36 h2 h33 h37 h37 e
              have h39 : ψ 323 = true := tt_of fun e =>
                H 112 130 20 204 101 121 323 rfl false h34 h36 h4 h21 h2 h33 e
              have h40 : ψ 386 = true := tt_of fun e =>
                H 101 204 94 193 101 184 386 rfl false h2 h21 h31 h25 h2 h24 e
              have h41 : ψ 285 = false := ff_of fun e =>
                H 0 305 2 285 0 285 386 rfl true i0 h32 h3 e i0 e h40
              have h42 : ψ 395 = true := tt_of fun e =>
                H 110 204 11 285 101 193 395 rfl false h37 h21 h16 h41 h2 h25 e
              have h43 : ψ 294 = false := ff_of fun e =>
                H 0 314 0 296 0 294 395 rfl true i0 h35 i0 h26 i0 e h42
              have h44 : ψ 292 = false := ff_of fun e =>
                H 0 314 0 296 2 292 395 rfl true i0 h35 i0 h26 h3 e h42
              have h45 : ψ 211 = false := ff_of fun e =>
                H 0 314 0 296 83 211 395 rfl true i0 h35 i0 h26 h23 e h42
              have h46 : ψ 191 = false := ff_of fun e =>
                H 0 314 0 296 103 191 395 rfl true i0 h35 i0 h26 h14 e h42
              have h47 : ψ 402 = true := tt_of fun e =>
                H 110 211 11 292 110 191 402 rfl false h37 h45 h16 h44 h37 h46 e
              have h48 : ψ 301 = false := ff_of fun e =>
                H 0 321 2 301 0 301 402 rfl true i0 h38 h3 e i0 e h47
              have h49 : ψ 404 = true := tt_of fun e =>
                H 22 301 11 294 11 292 404 rfl false h15 h48 h16 h43 h16 h44 e
              have h50 : ψ 220 = false := ff_of fun e =>
                H 0 323 0 305 83 220 404 rfl true i0 h39 i0 h32 h23 e h49
              have h51 : ψ 85 = true := tt_of fun e =>
                H 11 105 13 85 11 85 197 rfl false h16 h30 h18 e h16 e h27
              have h52 : ψ 206 = true := tt_of fun e =>
                H 11 114 13 94 11 94 206 rfl false h16 h29 h18 h31 h16 h31 e
              have h53 : ψ 4 = false := ff_of fun e =>
                H 0 125 4 103 2 103 206 rfl true i0 h20 e h14 h3 h14 h52
              have h54 : ψ 213 = true := tt_of fun e =>
                H 11 121 4 110 11 101 213 rfl false h16 h33 h53 h37 h16 h2 e
              have h55 : ψ 29 = false := ff_of fun e =>
                H 9 123 29 85 9 103 213 rfl true h17 h19 e h51 h17 h14 h54
              have h56 : ψ 18 = true := tt_of fun e =>
                H 29 110 11 110 18 101 220 rfl false h55 h37 h16 h37 e h2 h50
              have h57 : ψ 222 = true := tt_of fun e =>
                H 11 130 11 112 11 110 222 rfl false h16 h36 h16 h34 h16 h37 e
              exact H 18 123 0 123 18 103 222 rfl true h56 h19 i0 h19 h56 h14 h57
            · have h58 : ψ 121 = true := tt_of fun e =>
                H 20 20 11 11 9 11 121 rfl false h4 h4 h16 h16 h17 h16 e
              have h59 : ψ 204 = false := ff_of fun e =>
                H 2 121 2 103 0 103 204 rfl true h3 h58 h3 h14 i0 h14 e
              have h60 : ψ 83 = true := tt_of fun e =>
                H 22 101 22 83 20 83 204 rfl false h15 h2 h15 e h4 e h59
              have h61 : ψ 305 = false := ff_of fun e =>
                H 103 121 103 103 83 121 305 rfl true h14 h58 h14 h14 h60 h58 e
              have h62 : ψ 184 = false := ff_of fun e =>
                H 0 103 2 83 0 83 184 rfl true i0 h14 h3 h60 i0 h60 e
              exact H 20 204 22 184 20 184 305 rfl false h4 h59 h15 h62 h4 h62 h61
          · exact cert_T_4 H i0 h1 h3 h4 h2 h14
      · rcases Bool.eq_false_or_eq_true (ψ 3) with h63 | h63
        · rcases Bool.eq_false_or_eq_true (ψ 21) with h64 | h64
          · have h65 : ψ 102 = false := ff_of fun e =>
              H 0 21 0 3 0 1 102 rfl true i0 h64 i0 h63 i0 h1 e
            have h66 : ψ 103 = false := ff_of fun e =>
              H 1 21 1 3 1 1 103 rfl true h1 h64 h1 h63 h1 h1 e
            have h67 : ψ 105 = false := ff_of fun e =>
              H 3 21 3 3 1 3 105 rfl true h63 h64 h63 h63 h1 h63 e
            have h68 : ψ 123 = false := ff_of fun e =>
              H 21 21 3 21 1 21 123 rfl true h64 h64 h63 h64 h1 h64 e
            have h69 : ψ 206 = true := tt_of fun e =>
              H 2 123 2 105 2 103 206 rfl false h3 h68 h3 h67 h3 h66 e
            have h70 : ψ 104 = false := ff_of fun e =>
              H 21 104 3 104 1 104 206 rfl true h64 e h63 e h1 e h69
            have h71 : ψ 305 = true := tt_of fun e =>
              H 101 123 101 105 101 103 305 rfl false h2 h68 h2 h67 h2 h66 e
            have h72 : ψ 203 = false := ff_of fun e =>
              H 21 203 0 206 1 203 305 rfl true h64 e i0 h69 h1 e h71
            rcases Bool.eq_false_or_eq_true (ψ 18) with h73 | h73
            · have h74 : ψ 120 = false := ff_of fun e =>
                H 18 21 0 21 1 18 120 rfl true h73 h64 i0 h64 h1 h73 e
              have h75 : ψ 303 = true := tt_of fun e =>
                H 102 120 101 103 101 101 303 rfl false h65 h74 h2 h66 h2 h2 e
              have h76 : ψ 201 = false := ff_of fun e =>
                H 21 201 3 201 1 201 303 rfl true h64 e h63 e h1 e h75
              have h77 : ψ 304 = true := tt_of fun e =>
                H 103 120 2 203 2 201 304 rfl false h66 h74 h3 h72 h3 h76 e
              have h78 : ψ 202 = false := ff_of fun e =>
                H 21 202 3 202 1 202 304 rfl true h64 e h63 e h1 e h77
              have h79 : ψ 204 = false := ff_of fun e =>
                H 18 206 0 206 0 204 305 rfl true h73 h69 i0 h69 i0 e h71
              have h80 : ψ 403 = true := tt_of fun e =>
                H 120 202 101 203 101 201 403 rfl false h74 h78 h2 h72 h2 h76 e
              have h81 : ψ 301 = false := ff_of fun e =>
                H 18 304 0 304 1 301 403 rfl true h73 h77 i0 h77 h1 e h80
              have h82 : ψ 404 = true := tt_of fun e =>
                H 120 203 101 204 2 301 404 rfl false h74 h72 h2 h79 h3 h81 e
              exact H 18 305 0 305 0 303 404 rfl true h73 h71 i0 h71 i0 h75 h82
            · have h83 : ψ 100 = true := tt_of fun e =>
                H 18 104 2 102 2 100 203 rfl false h73 h70 h3 h65 h3 e h72
              have h84 : ψ 84 = true := tt_of fun e =>
                H 18 104 2 102 18 84 203 rfl false h73 h70 h3 h65 h73 e h72
              have h85 : ψ 204 = true := tt_of fun e =>
                H 18 105 2 103 2 101 204 rfl false h73 h67 h3 h66 h3 h2 e
              have h86 : ψ 122 = false := ff_of fun e =>
                H 1 122 21 84 3 100 204 rfl true h1 e h64 h84 h63 h83 h85
              have h87 : ψ 120 = false := ff_of fun e =>
                H 3 120 21 84 3 100 204 rfl true h63 e h64 h84 h63 h83 h85
              have h88 : ψ 23 = false := ff_of fun e =>
                H 23 100 21 84 3 100 204 rfl true e h83 h64 h84 h63 h83 h85
              have h89 : ψ 221 = true := tt_of fun e =>
                H 18 122 2 120 18 102 221 rfl false h73 h86 h3 h87 h73 h65 e
              have h90 : ψ 119 = false := ff_of fun e =>
                H 21 119 3 119 1 119 221 rfl true h64 e h63 e h1 e h89
              have h91 : ψ 223 = true := tt_of fun e =>
                H 23 119 2 122 2 120 223 rfl false h88 h90 h3 h86 h3 h87 e
              have h92 : ψ 121 = false := ff_of fun e =>
                H 21 121 3 121 1 121 223 rfl true h64 e h63 e h1 e h91
              have h93 : ψ 224 = true := tt_of fun e =>
                H 23 120 2 123 2 121 224 rfl false h88 h87 h3 h68 h3 h92 e
              exact H 0 224 0 206 0 204 305 rfl true i0 h93 i0 h69 i0 h85 h71
          · exact cert_T_9 H i0 h1 h3 h63 h64 h2
        · rcases Bool.eq_false_or_eq_true (ψ 105) with h94 | h94
          · rcases Bool.eq_false_or_eq_true (ψ 4) with h95 | h95
            · exact cert_T_11 H i0 h1 h3 h63 h95 h2 h94
            · exact cert_T_15 H i0 h1 h3 h63 h95 h2 h94
          · have h96 : ψ 22 = true := tt_of fun e =>
              H 2 22 3 3 2 2 105 rfl false h3 e h63 h63 h3 h3 h94
            have h97 : ψ 21 = true := tt_of fun e =>
              H 3 21 3 3 2 2 105 rfl false h63 e h63 h63 h3 h3 h94
            have h98 : ψ 12 = true := tt_of fun e =>
              H 12 12 3 3 2 2 105 rfl false e e h63 h63 h3 h3 h94
            have h99 : ψ 123 = false := ff_of fun e =>
              H 21 21 12 12 0 22 123 rfl true h97 h97 h98 h98 i0 h96 e
            rcases Bool.eq_false_or_eq_true (ψ 4) with h100 | h100
            · have h101 : ψ 103 = false := ff_of fun e =>
                H 0 22 0 4 1 1 103 rfl true i0 h96 i0 h100 h1 h1 e
              have h102 : ψ 125 = false := ff_of fun e =>
                H 22 22 4 22 12 12 125 rfl true h96 h96 h100 h96 h98 h98 e
              have h103 : ψ 206 = true := tt_of fun e =>
                H 2 123 2 105 2 103 206 rfl false h3 h99 h3 h94 h3 h101 e
              have h104 : ψ 305 = true := tt_of fun e =>
                H 101 123 101 105 101 103 305 rfl false h2 h99 h2 h94 h2 h101 e
              rcases Bool.eq_false_or_eq_true (ψ 18) with h105 | h105
              · have h106 : ψ 120 = false := ff_of fun e =>
                  H 18 21 0 21 1 18 120 rfl true h105 h97 i0 h97 h1 h105 e
                have h107 : ψ 204 = true := tt_of fun e =>
                  H 3 120 2 103 2 101 204 rfl false h63 h106 h3 h101 h3 h2 e
                exact H 18 206 0 206 0 204 305 rfl true h105 h103 i0 h103 i0 h107 h104
              · have h108 : ψ 204 = true := tt_of fun e =>
                  H 18 105 2 103 2 101 204 rfl false h105 h94 h3 h101 h3 h2 e
                have h109 : ψ 224 = true := tt_of fun e =>
                  H 18 125 2 123 18 105 224 rfl false h105 h102 h3 h99 h105 h94 e
                exact H 0 224 0 206 0 204 305 rfl true i0 h109 i0 h103 i0 h108 h104
            · have h110 : ψ 20 = true := tt_of fun e =>
                H 4 20 2 4 2 2 105 rfl false h100 e h3 h100 h3 h3 h94
              have h111 : ψ 121 = false := ff_of fun e =>
                H 20 20 0 22 0 20 121 rfl true h110 h110 i0 h96 i0 h110 e
              have h112 : ψ 204 = true := tt_of fun e =>
                H 2 121 4 101 2 101 204 rfl false h3 h111 h100 h2 h3 h2 e
              have h113 : ψ 206 = true := tt_of fun e =>
                H 2 123 2 105 4 101 206 rfl false h3 h99 h3 h94 h100 h2 e
              have h114 : ψ 305 = false := ff_of fun e =>
                H 20 204 0 206 0 204 305 rfl true h110 h112 i0 h113 i0 h112 e
              have h115 : ψ 323 = true := tt_of fun e =>
                H 121 121 101 123 101 121 323 rfl false h111 h111 h2 h99 h2 h111 e
              have h116 : ψ 222 = false := ff_of fun e =>
                H 20 222 20 204 0 222 323 rfl true h110 e h110 h112 i0 e h115
              have h117 : ψ 202 = true := tt_of fun e =>
                H 2 222 101 105 2 202 305 rfl false h3 h116 h2 h94 h3 e h114
              have h118 : ψ 200 = true := tt_of fun e =>
                H 2 222 101 105 4 200 305 rfl false h3 h116 h2 h94 h100 e h114
              have h119 : ψ 83 = true := tt_of fun e =>
                H 2 222 101 105 83 121 305 rfl false h3 h116 h2 h94 e h111 h114
              have h120 : ψ 99 = true := tt_of fun e =>
                H 2 222 101 105 99 105 305 rfl false h3 h116 h2 h94 e h94 h114
              have h121 : ψ 38 = false := ff_of fun e =>
                H 38 204 20 204 20 202 323 rfl true e h112 h110 h112 h110 h117 h115
              have h122 : ψ 18 = true := tt_of fun e =>
                H 2 38 4 18 2 18 121 rfl false h3 h121 h100 e h3 e h111
              exact H 20 99 18 83 0 99 200 rfl true h110 h120 h122 h119 i0 h120 h118
  · rcases Bool.eq_false_or_eq_true (ψ 2) with h123 | h123
    · rcases Bool.eq_false_or_eq_true (ψ 20) with h124 | h124
      · have h125 : ψ 101 = false := ff_of fun e =>
          H 0 20 0 2 0 0 101 rfl true i0 h124 i0 h123 i0 i0 e
        have h126 : ψ 103 = false := ff_of fun e =>
          H 2 20 2 2 0 2 103 rfl true h123 h124 h123 h123 i0 h123 e
        have h127 : ψ 121 = false := ff_of fun e =>
          H 20 20 2 20 0 20 121 rfl true h124 h124 h123 h124 i0 h124 e
        have h128 : ψ 203 = true := tt_of fun e =>
          H 1 121 1 103 1 101 203 rfl false h1 h127 h1 h126 h1 h125 e
        have h129 : ψ 102 = false := ff_of fun e =>
          H 20 102 2 102 0 102 203 rfl true h124 e h123 e i0 e h128
        have h130 : ψ 303 = true := tt_of fun e =>
          H 101 121 101 103 101 101 303 rfl false h125 h127 h125 h126 h125 h125 e
        have h131 : ψ 202 = false := ff_of fun e =>
          H 20 202 2 202 0 202 303 rfl true h124 e h123 e i0 e h130
        have h132 : ψ 304 = true := tt_of fun e =>
          H 102 121 102 103 1 202 304 rfl false h129 h127 h129 h126 h1 h131 e
        exact H 20 203 2 203 0 203 304 rfl true h124 h128 h123 h128 i0 h128 h132
      · rcases Bool.eq_false_or_eq_true (ψ 101) with h133 | h133
        · exact cert_T_19 H i0 h1 h123 h124 h133
        · rcases Bool.eq_false_or_eq_true (ψ 103) with h134 | h134
          · have h135 : ψ 22 = false := ff_of fun e =>
              H 0 22 2 2 0 2 103 rfl true i0 e h123 h123 i0 h123 h134
            have h136 : ψ 11 = false := ff_of fun e =>
              H 11 11 2 2 0 2 103 rfl true e e h123 h123 i0 h123 h134
            rcases Bool.eq_false_or_eq_true (ψ 9) with h137 | h137
            · have h138 : ψ 13 = false := ff_of fun e =>
                H 9 13 2 2 0 2 103 rfl true h137 e h123 h123 i0 h123 h134
              have h139 : ψ 123 = true := tt_of fun e =>
                H 20 22 11 13 11 11 123 rfl false h124 h135 h136 h138 h136 h136 e
              have h140 : ψ 204 = false := ff_of fun e =>
                H 0 123 2 103 0 103 204 rfl true i0 h139 h123 h134 i0 h134 e
              have h141 : ψ 92 = true := tt_of fun e =>
                H 22 101 13 92 11 92 204 rfl false h135 h133 h138 e h136 e h140
              have h142 : ψ 83 = true := tt_of fun e =>
                H 22 101 22 83 20 83 204 rfl false h135 h133 h135 e h124 e h140
              have h143 : ψ 184 = false := ff_of fun e =>
                H 0 103 2 83 0 83 184 rfl true i0 h134 h123 h142 i0 h142 e
              have h144 : ψ 193 = false := ff_of fun e =>
                H 9 103 2 92 0 92 193 rfl true h137 h134 h123 h141 i0 h141 e
              have h145 : ψ 296 = true := tt_of fun e =>
                H 11 204 13 184 11 184 296 rfl false h136 h140 h138 h143 h136 h143 e
              have h146 : ψ 195 = false := ff_of fun e =>
                H 92 123 2 195 92 103 296 rfl true h141 h139 h123 e h141 h134 h145
              have h147 : ψ 105 = false := ff_of fun e =>
                H 92 123 92 105 92 103 296 rfl true h141 h139 h141 e h141 h134 h145
              have h148 : ψ 94 = false := ff_of fun e =>
                H 92 123 94 103 92 103 296 rfl true h141 h139 e h134 h141 h134 h145
              have h149 : ψ 305 = true := tt_of fun e =>
                H 20 204 11 195 11 193 305 rfl false h124 h140 h136 h146 h136 h144 e
              have h150 : ψ 121 = false := ff_of fun e =>
                H 103 121 83 123 83 121 305 rfl true h134 e h142 h139 h142 e h149
              have h151 : ψ 112 = false := ff_of fun e =>
                H 112 112 83 123 92 112 305 rfl true e e h142 h139 h141 e h149
              have h152 : ψ 314 = true := tt_of fun e =>
                H 112 121 11 204 20 193 314 rfl false h151 h150 h136 h140 h124 h144 e
              have h153 : ψ 130 = false := ff_of fun e =>
                H 103 130 92 123 83 130 314 rfl true h134 e h141 h139 h142 e h152
              have h154 : ψ 110 = false := ff_of fun e =>
                H 110 123 92 123 103 110 314 rfl true e h139 h141 h139 h134 e h152
              have h155 : ψ 386 = true := tt_of fun e =>
                H 101 204 94 193 101 184 386 rfl false h133 h140 h148 h144 h133 h143 e
              have h156 : ψ 285 = false := ff_of fun e =>
                H 0 305 2 285 0 285 386 rfl true i0 h149 h123 e i0 e h155
              have h157 : ψ 395 = true := tt_of fun e =>
                H 110 204 11 285 101 193 395 rfl false h154 h140 h136 h156 h133 h144 e
              have h158 : ψ 211 = false := ff_of fun e =>
                H 0 314 0 296 83 211 395 rfl true i0 h152 i0 h145 h142 e h157
              have h159 : ψ 3 = true := tt_of fun e =>
                H 11 13 3 3 1 3 105 rfl false h136 h138 e e h1 e h147
              have h160 : ψ 19 = true := tt_of fun e =>
                H 20 20 11 11 1 19 121 rfl false h124 h124 h136 h136 h1 e h150
              have h161 : ψ 10 = true := tt_of fun e =>
                H 20 20 11 11 10 10 121 rfl false h124 h124 h136 h136 e e h150
              have h162 : ψ 21 = false := ff_of fun e =>
                H 21 21 3 21 3 19 123 rfl true e e h159 e h159 h160 h139
              have h163 : ψ 28 = true := tt_of fun e =>
                H 21 28 11 20 1 28 130 rfl false h162 e h136 h124 h1 e h153
              have h164 : ψ 109 = true := tt_of fun e =>
                H 20 110 11 101 1 109 211 rfl false h124 h154 h136 h133 h1 e h158
              have h165 : ψ 212 = true := tt_of fun e =>
                H 1 130 1 112 1 110 212 rfl false h1 h153 h1 h151 h1 h154 e
              exact H 28 103 10 103 2 109 212 rfl true h163 h134 h161 h134 h123 h164 h165
            · have h166 : ψ 121 = true := tt_of fun e =>
                H 20 20 11 11 9 11 121 rfl false h124 h124 h136 h136 h137 h136 e
              have h167 : ψ 204 = false := ff_of fun e =>
                H 2 121 2 103 0 103 204 rfl true h123 h166 h123 h134 i0 h134 e
              have h168 : ψ 83 = true := tt_of fun e =>
                H 22 101 22 83 20 83 204 rfl false h135 h133 h135 e h124 e h167
              have h169 : ψ 305 = false := ff_of fun e =>
                H 103 121 103 103 83 121 305 rfl true h134 h166 h134 h134 h168 h166 e
              have h170 : ψ 184 = false := ff_of fun e =>
                H 0 103 2 83 0 83 184 rfl true i0 h134 h123 h168 i0 h168 e
              exact H 20 204 22 184 20 184 305 rfl false h124 h167 h135 h170 h124 h170 h169
          · exact cert_T_20 H i0 h1 h123 h124 h133 h134
    · rcases Bool.eq_false_or_eq_true (ψ 103) with h171 | h171
      · rcases Bool.eq_false_or_eq_true (ψ 3) with h172 | h172
        · rcases Bool.eq_false_or_eq_true (ψ 4) with h173 | h173
          · rcases Bool.eq_false_or_eq_true (ψ 105) with h174 | h174
            · have h175 : ψ 24 = false := ff_of fun e =>
                H 0 24 3 3 0 4 105 rfl true i0 e h172 h172 i0 h173 h174
              have h176 : ψ 21 = false := ff_of fun e =>
                H 3 21 3 3 0 4 105 rfl true h172 e h172 h172 i0 h173 h174
              have h177 : ψ 20 = false := ff_of fun e =>
                H 4 20 3 3 0 4 105 rfl true h173 e h172 h172 i0 h173 h174
              have h178 : ψ 12 = false := ff_of fun e =>
                H 12 12 3 3 0 4 105 rfl true e e h172 h172 i0 h173 h174
              have h179 : ψ 122 = true := tt_of fun e =>
                H 20 21 2 21 1 20 122 rfl false h177 h176 h123 h176 h1 h177 e
              have h180 : ψ 123 = true := tt_of fun e =>
                H 21 21 12 12 1 21 123 rfl false h176 h176 h178 h178 h1 h176 e
              have h181 : ψ 125 = true := tt_of fun e =>
                H 20 24 2 24 12 12 125 rfl false h177 h175 h123 h175 h178 h178 e
              have h182 : ψ 204 = false := ff_of fun e =>
                H 0 123 0 105 0 103 204 rfl true i0 h180 i0 h174 i0 h171 e
              rcases Bool.eq_false_or_eq_true (ψ 102) with h183 | h183
              · have h184 : ψ 305 = false := ff_of fun e =>
                  H 102 122 103 103 102 102 305 rfl true h183 h179 h171 h171 h183 h183 e
                have h185 : ψ 203 = true := tt_of fun e =>
                  H 20 204 2 204 1 203 305 rfl false h177 h182 h123 h182 h1 e h184
                have h186 : ψ 104 = false := ff_of fun e =>
                  H 0 122 0 104 0 102 203 rfl true i0 h179 i0 e i0 h183 h185
                have h187 : ψ 101 = false := ff_of fun e =>
                  H 0 122 3 101 0 102 203 rfl true i0 h179 h172 e i0 h183 h185
                have h188 : ψ 100 = false := ff_of fun e =>
                  H 0 122 4 100 0 102 203 rfl true i0 h179 h173 e i0 h183 h185
                have h189 : ψ 121 = true := tt_of fun e =>
                  H 2 121 1 104 2 101 204 rfl false h123 e h1 h186 h123 h187 h182
                have h190 : ψ 19 = true := tt_of fun e =>
                  H 19 104 1 104 2 101 204 rfl false e h186 h1 h186 h123 h187 h182
                have h191 : ψ 223 = false := ff_of fun e =>
                  H 19 123 3 121 0 122 223 rfl true h190 h180 h172 h189 i0 h179 e
                exact H 1 223 2 204 100 104 305 rfl false h1 h191 h123 h182 h188 h186 h184
              · have h192 : ψ 104 = true := tt_of fun e =>
                  H 21 102 1 104 1 102 204 rfl false h176 h183 h1 e h1 h183 h182
                have h193 : ψ 85 = true := tt_of fun e =>
                  H 21 102 20 85 1 102 204 rfl false h176 h183 h177 e h1 h183 h182
                have h194 : ψ 81 = true := tt_of fun e =>
                  H 21 102 24 81 1 102 204 rfl false h176 h183 h175 e h1 h183 h182
                have h195 : ψ 305 = true := tt_of fun e =>
                  H 20 204 2 204 102 102 305 rfl false h177 h182 h123 h182 h183 h183 e
                have h196 : ψ 139 = false := ff_of fun e =>
                  H 85 139 81 125 81 123 305 rfl true h193 e h194 h181 h194 h180 h195
                have h197 : ψ 121 = false := ff_of fun e =>
                  H 103 121 81 125 81 123 305 rfl true h171 e h194 h181 h194 h180 h195
                have h198 : ψ 120 = false := ff_of fun e =>
                  H 104 120 81 125 81 123 305 rfl true h192 e h194 h181 h194 h180 h195
                have h199 : ψ 18 = true := tt_of fun e =>
                  H 18 21 1 20 1 18 120 rfl false e h176 h1 h177 h1 e h198
                have h200 : ψ 19 = true := tt_of fun e =>
                  H 20 20 1 21 1 19 121 rfl false h177 h177 h1 h176 h1 e h197
                have h201 : ψ 38 = false := ff_of fun e =>
                  H 3 38 4 19 3 18 122 rfl true h172 e h173 h200 h172 h199 h179
                have h202 : ψ 37 = false := ff_of fun e =>
                  H 4 37 4 19 3 18 122 rfl true h173 e h173 h200 h172 h199 h179
                exact H 20 38 2 38 1 37 139 rfl false h177 h201 h123 h201 h1 h202 h196
            · rcases Bool.eq_false_or_eq_true (ψ 107) with h203 | h203
              · have h204 : ψ 23 = false := ff_of fun e =>
                  H 3 23 4 4 3 3 107 rfl true h172 e h173 h173 h172 h172 h203
                have h205 : ψ 22 = false := ff_of fun e =>
                  H 4 22 4 4 3 3 107 rfl true h173 e h173 h173 h172 h172 h203
                have h206 : ψ 13 = false := ff_of fun e =>
                  H 13 13 4 4 3 3 107 rfl true e e h173 h173 h172 h172 h203
                have h207 : ψ 125 = true := tt_of fun e =>
                  H 22 22 13 13 1 23 125 rfl false h205 h205 h206 h206 h1 h204 e
                have h208 : ψ 5 = true := tt_of fun e =>
                  H 1 23 1 5 2 2 105 rfl false h1 h204 h1 e h123 h123 h174
                have h209 : ψ 21 = false := ff_of fun e =>
                  H 5 21 3 5 3 3 107 rfl true h208 e h172 h208 h172 h172 h203
                have h210 : ψ 123 = true := tt_of fun e =>
                  H 21 21 1 23 1 21 123 rfl false h209 h209 h1 h204 h1 h209 e
                have h211 : ψ 124 = true := tt_of fun e =>
                  H 21 22 2 23 1 22 124 rfl false h209 h205 h123 h204 h1 h205 e
                rcases Bool.eq_false_or_eq_true (ψ 102) with h212 | h212
                · have h213 : ψ 204 = false := ff_of fun e =>
                    H 0 123 3 102 0 103 204 rfl true i0 h210 h172 h212 i0 h171 e
                  have h214 : ψ 206 = false := ff_of fun e =>
                    H 0 125 0 107 3 102 206 rfl true i0 h207 i0 h203 h172 h212 e
                  have h215 : ψ 104 = true := tt_of fun e =>
                    H 21 104 2 105 1 104 206 rfl false h209 e h123 h174 h1 e h214
                  have h216 : ψ 20 = false := ff_of fun e =>
                    H 3 20 0 5 0 3 104 rfl true h172 e i0 h208 i0 h172 h215
                  have h217 : ψ 18 = false := ff_of fun e =>
                    H 5 18 0 5 0 3 104 rfl true h208 e i0 h208 i0 h172 h215
                  have h218 : ψ 122 = true := tt_of fun e =>
                    H 18 23 1 22 1 20 122 rfl false h217 h204 h1 h205 h1 h216 e
                  have h219 : ψ 203 = false := ff_of fun e =>
                    H 0 122 0 104 0 102 203 rfl true i0 h218 i0 h215 i0 h212 e
                  have h220 : ψ 82 = true := tt_of fun e =>
                    H 18 105 23 82 21 82 204 rfl false h217 h174 h204 e h209 e h213
                  have h221 : ψ 205 = false := ff_of fun e =>
                    H 0 124 3 103 0 104 205 rfl true i0 h211 h172 h171 i0 h215 e
                  have h222 : ψ 305 = true := tt_of fun e =>
                    H 18 206 1 205 1 203 305 rfl false h217 h214 h1 h221 h1 h219 e
                  exact H 102 122 82 124 82 122 305 rfl true h212 h218 h220 h211 h220 h218 h222
                · have h223 : ψ 205 = true := tt_of fun e =>
                    H 22 102 1 105 2 102 205 rfl false h205 h212 h1 h174 h123 h212 e
                  have h224 : ψ 104 = false := ff_of fun e =>
                    H 0 124 3 103 0 104 205 rfl true i0 h211 h172 h171 i0 e h223
                  have h225 : ψ 101 = false := ff_of fun e =>
                    H 0 124 3 103 3 101 205 rfl true i0 h211 h172 h171 h172 e h223
                  have h226 : ψ 100 = false := ff_of fun e =>
                    H 0 124 3 103 4 100 205 rfl true i0 h211 h172 h171 h173 e h223
                  have h227 : ψ 99 = false := ff_of fun e =>
                    H 0 124 3 103 5 99 205 rfl true i0 h211 h172 h171 h208 e h223
                  have h228 : ψ 206 = true := tt_of fun e =>
                    H 21 104 2 105 1 104 206 rfl false h209 h224 h123 h174 h1 h224 e
                  have h229 : ψ 202 = true := tt_of fun e =>
                    H 21 100 1 102 1 100 202 rfl false h209 h226 h1 h212 h1 h226 e
                  have h230 : ψ 203 = true := tt_of fun e =>
                    H 21 101 2 102 1 101 203 rfl false h209 h225 h123 h212 h1 h225 e
                  have h231 : ψ 204 = true := tt_of fun e =>
                    H 21 102 1 104 1 102 204 rfl false h209 h212 h1 h224 h1 h212 e
                  rcases Bool.eq_false_or_eq_true (ψ 18) with h232 | h232
                  · have h233 : ψ 8 = false := ff_of fun e =>
                      H 8 18 3 5 3 3 107 rfl true e h232 h172 h208 h172 h172 h203
                    have h234 : ψ 24 = false := ff_of fun e =>
                      H 18 24 0 24 4 18 123 rfl true h232 e i0 e h173 h232 h210
                    have h235 : ψ 83 = false := ff_of fun e =>
                      H 18 103 0 103 18 83 202 rfl true h232 h171 i0 h171 h232 e h229
                    have h236 : ψ 86 = false := ff_of fun e =>
                      H 0 124 3 103 18 86 205 rfl true i0 h211 h172 h171 h232 e h223
                    have h237 : ψ 222 = false := ff_of fun e =>
                      H 18 123 0 123 18 103 222 rfl true h232 h210 i0 h210 h232 h171 e
                    have h238 : ψ 284 = true := tt_of fun e =>
                      H 99 104 83 102 83 100 284 rfl false h227 h224 h235 h212 h235 h226 e
                    have h239 : ψ 180 = false := ff_of fun e =>
                      H 0 203 5 180 3 180 284 rfl true i0 h230 h208 e h172 e h238
                    have h240 : ψ 285 = true := tt_of fun e =>
                      H 24 180 86 100 83 101 285 rfl false h234 h239 h236 h226 h235 h225 e
                    have h241 : ψ 181 = false := ff_of fun e =>
                      H 0 204 5 181 3 181 285 rfl true i0 h231 h208 e h172 e h240
                    have h242 : ψ 286 = true := tt_of fun e =>
                      H 24 181 83 104 83 102 286 rfl false h234 h241 h235 h224 h235 h212 e
                    have h243 : ψ 182 = false := ff_of fun e =>
                      H 0 205 5 182 3 182 286 rfl true i0 h223 h208 e h172 e h242
                    have h244 : ψ 287 = true := tt_of fun e =>
                      H 24 182 8 180 86 100 287 rfl false h234 h243 h233 h239 h236 h226 e
                    have h245 : ψ 183 = false := ff_of fun e =>
                      H 0 206 5 183 3 183 287 rfl true i0 h228 h208 e h172 e h244
                    have h246 : ψ 304 = true := tt_of fun e =>
                      H 1 222 22 183 21 182 304 rfl false h1 h237 h205 h245 h209 h243 e
                    exact H 18 205 0 205 0 203 304 rfl true h232 h223 i0 h223 i0 h230 h246
                  · have h247 : ψ 121 = true := tt_of fun e =>
                      H 18 22 1 21 2 18 121 rfl false h232 h205 h1 h209 h123 h232 e
                    have h248 : ψ 305 = false := ff_of fun e =>
                      H 103 121 0 206 0 204 305 rfl true h171 h247 i0 h228 i0 h231 e
                    have h249 : ψ 223 = true := tt_of fun e =>
                      H 1 223 101 105 99 105 305 rfl false h1 e h225 h174 h227 h174 h248
                    have h250 : ψ 222 = true := tt_of fun e =>
                      H 2 222 101 105 99 105 305 rfl false h123 e h225 h174 h227 h174 h248
                    have h251 : ψ 122 = true := tt_of fun e =>
                      H 102 122 101 105 99 105 305 rfl false h212 e h225 h174 h227 h174 h248
                    have h252 : ψ 137 = false := ff_of fun e =>
                      H 4 137 0 123 0 121 222 rfl true h173 e i0 h210 i0 h247 h250
                    have h253 : ψ 20 = false := ff_of fun e =>
                      H 20 121 0 123 0 121 222 rfl true e h247 i0 h210 i0 h247 h250
                    have h254 : ψ 38 = false := ff_of fun e =>
                      H 38 103 0 123 0 121 222 rfl true e h171 i0 h210 i0 h247 h250
                    have h255 : ψ 142 = false := ff_of fun e =>
                      H 0 142 0 124 0 122 223 rfl true i0 e i0 h211 i0 h251 h249
                    have h256 : ψ 224 = true := tt_of fun e =>
                      H 1 142 20 105 18 105 224 rfl false h1 h255 h253 h174 h232 h174 e
                    have h257 : ψ 36 = false := ff_of fun e =>
                      H 36 107 0 125 0 123 224 rfl true e h203 i0 h207 i0 h210 h256
                    exact H 18 38 2 36 18 18 137 rfl false h232 h254 h123 h257 h232 h232 h252
              · rcases Bool.eq_false_or_eq_true (ψ 5) with h258 | h258
                · exact cert_T_23 H i0 h1 h123 h172 h173 h258 h171 h174 h203
                · exact cert_T_29 H i0 h1 h123 h172 h173 h258 h171 h174 h203
          · rcases Bool.eq_false_or_eq_true (ψ 105) with h259 | h259
            · exact cert_T_30 H i0 h1 h123 h172 h173 h171 h259
            · exact cert_T_32 H i0 h1 h123 h172 h173 h171 h259
        · rcases Bool.eq_false_or_eq_true (ψ 21) with h260 | h260
          · rcases Bool.eq_false_or_eq_true (ψ 105) with h261 | h261
            · rcases Bool.eq_false_or_eq_true (ψ 204) with h262 | h262
              · have h263 : ψ 123 = false := ff_of fun e =>
                  H 0 123 0 105 0 103 204 rfl true i0 e i0 h261 i0 h171 h262
                have h264 : ψ 18 = false := ff_of fun e =>
                  H 18 105 0 105 0 103 204 rfl true e h261 i0 h261 i0 h171 h262
                have h265 : ψ 20 = false := ff_of fun e =>
                  H 20 103 0 105 0 103 204 rfl true e h171 i0 h261 i0 h171 h262
                have h266 : ψ 102 = false := ff_of fun e =>
                  H 21 102 0 105 0 103 204 rfl true h260 e i0 h261 i0 h171 h262
                have h267 : ψ 104 = true := tt_of fun e =>
                  H 3 20 2 3 1 2 104 rfl false h172 h265 h123 h172 h1 h123 e
                have h268 : ψ 121 = true := tt_of fun e =>
                  H 20 20 2 20 2 18 121 rfl false h265 h265 h123 h265 h123 h264 e
                have h269 : ψ 22 = true := tt_of fun e =>
                  H 20 22 2 22 2 20 123 rfl false h265 e h123 e h123 h265 h263
                have h270 : ψ 19 = false := ff_of fun e =>
                  H 19 104 0 105 0 103 204 rfl true e h267 i0 h261 i0 h171 h262
                have h271 : ψ 223 = true := tt_of fun e =>
                  H 19 123 1 123 20 102 223 rfl false h270 h263 h1 h263 h265 h266 e
                have h272 : ψ 122 = false := ff_of fun e =>
                  H 21 121 21 103 0 122 223 rfl true h260 h268 h260 h171 i0 e h271
                have h273 : ψ 120 = true := tt_of fun e =>
                  H 19 20 1 20 1 18 120 rfl false h270 h265 h1 h265 h1 h264 e
                have h274 : ψ 40 = true := tt_of fun e =>
                  H 1 40 3 20 1 20 122 rfl false h1 e h172 h265 h1 h265 h272
                have h275 : ψ 39 = true := tt_of fun e =>
                  H 2 39 3 20 1 20 122 rfl false h123 e h172 h265 h1 h265 h272
                have h276 : ψ 38 = true := tt_of fun e =>
                  H 3 38 3 20 1 20 122 rfl false h172 e h172 h265 h1 h265 h272
                have h277 : ψ 141 = false := ff_of fun e =>
                  H 21 39 21 21 0 40 141 rfl true h260 h275 h260 h260 i0 h274 e
                have h278 : ψ 160 = false := ff_of fun e =>
                  H 39 40 21 40 21 38 160 rfl true h275 h274 h260 h274 h260 h276 e
                have h279 : ψ 241 = true := tt_of fun e =>
                  H 19 141 1 141 18 122 241 rfl false h270 h277 h1 h277 h264 h272 e
                have h280 : ψ 140 = false := ff_of fun e =>
                  H 39 121 21 121 0 140 241 rfl true h275 h268 h260 h268 i0 e h279
                have h281 : ψ 242 = true := tt_of fun e =>
                  H 1 160 2 141 1 140 242 rfl false h1 h278 h123 h277 h1 h280 e
                exact H 40 121 22 121 21 120 242 rfl true h274 h268 h269 h268 h260 h273 h281
              · rcases Bool.eq_false_or_eq_true (ψ 102) with h282 | h282
                · exact cert_T_33 H i0 h1 h123 h172 h260 h282 h171 h261 h262
                · have h283 : ψ 122 = true := tt_of fun e =>
                    H 1 122 3 102 1 102 204 rfl false h1 e h172 h282 h1 h282 h262
                  have h284 : ψ 121 = true := tt_of fun e =>
                    H 2 121 3 102 1 102 204 rfl false h123 e h172 h282 h1 h282 h262
                  have h285 : ψ 120 = true := tt_of fun e =>
                    H 3 120 3 102 1 102 204 rfl false h172 e h172 h282 h1 h282 h262
                  have h286 : ψ 223 = false := ff_of fun e =>
                    H 21 121 21 103 0 122 223 rfl true h260 h284 h260 h171 i0 h283 e
                  have h287 : ψ 305 = true := tt_of fun e =>
                    H 1 223 2 204 102 102 305 rfl false h1 h286 h123 h262 h282 h282 e
                  have h288 : ψ 183 = false := ff_of fun e =>
                    H 103 121 103 103 21 183 305 rfl true h171 h284 h171 h171 h260 e h287
                  have h289 : ψ 82 = false := ff_of fun e =>
                    H 103 121 103 103 82 122 305 rfl true h171 h284 h171 h171 e h283 h287
                  have h290 : ψ 83 = false := ff_of fun e =>
                    H 103 121 103 103 83 121 305 rfl true h171 h284 h171 h171 e h284 h287
                  have h291 : ψ 84 = false := ff_of fun e =>
                    H 103 121 103 103 84 120 305 rfl true h171 h284 h171 h171 e h285 h287
                  have h292 : ψ 101 = false := ff_of fun e =>
                    H 103 121 103 103 101 103 305 rfl true h171 h284 h171 h171 e h171 h287
                  have h293 : ψ 81 = true := tt_of fun e =>
                    H 1 101 1 83 1 81 183 rfl false h1 h292 h1 h290 h1 e h288
                  have h294 : ψ 184 = true := tt_of fun e =>
                    H 1 102 1 84 1 82 184 rfl false h1 h282 h1 h291 h1 h289 e
                  have h295 : ψ 185 = true := tt_of fun e =>
                    H 2 102 2 84 1 83 185 rfl false h123 h282 h123 h291 h1 h290 e
                  have h296 : ψ 186 = true := tt_of fun e =>
                    H 3 102 3 84 1 84 186 rfl false h172 h282 h172 h291 h1 h291 e
                  have h297 : ψ 39 = true := tt_of fun e =>
                    H 39 84 3 102 1 102 204 rfl false e h291 h172 h282 h1 h282 h262
                  have h298 : ψ 285 = true := tt_of fun e =>
                    H 102 102 3 183 1 183 285 rfl false h282 h282 h172 h288 h1 h288 e
                  have h299 : ψ 19 = false := ff_of fun e =>
                    H 19 185 0 186 0 184 285 rfl true e h295 i0 h296 i0 h294 h298
                  have h300 : ψ 20 = false := ff_of fun e =>
                    H 20 184 0 186 0 184 285 rfl true e h294 i0 h296 i0 h294 h298
                  have h301 : ψ 304 = true := tt_of fun e =>
                    H 19 204 1 204 20 183 304 rfl false h299 h262 h1 h262 h300 h288 e
                  exact H 39 184 21 184 81 122 304 rfl true h297 h294 h260 h294 h293 h283 h301
            · exact cert_T_36 H i0 h1 h123 h172 h260 h171 h261
          · have h302 : ψ 104 = true := tt_of fun e =>
              H 2 21 2 3 1 2 104 rfl false h123 h260 h123 h172 h1 h123 e
            have h303 : ψ 105 = true := tt_of fun e =>
              H 3 21 3 3 1 3 105 rfl false h172 h260 h172 h172 h1 h172 e
            have h304 : ψ 123 = true := tt_of fun e =>
              H 21 21 3 21 1 21 123 rfl false h260 h260 h172 h260 h1 h260 e
            have h305 : ψ 204 = false := ff_of fun e =>
              H 0 123 0 105 0 103 204 rfl true i0 h304 i0 h303 i0 h171 e
            have h306 : ψ 102 = true := tt_of fun e =>
              H 21 102 3 102 1 102 204 rfl false h260 e h172 e h1 e h305
            rcases Bool.eq_false_or_eq_true (ψ 10) with h307 | h307
            · have h308 : ψ 214 = false := ff_of fun e =>
                H 10 123 10 105 10 103 214 rfl true h307 h304 h307 h303 h307 h171 e
              have h309 : ψ 112 = true := tt_of fun e =>
                H 21 112 3 112 1 112 214 rfl false h260 e h172 e h1 e h308
              have h310 : ψ 305 = false := ff_of fun e =>
                H 112 112 102 104 102 102 305 rfl true h309 h309 h306 h302 h306 h306 e
              have h311 : ψ 203 = false := ff_of fun e =>
                H 10 112 0 104 0 102 203 rfl true h307 h309 i0 h302 i0 h306 e
              exact H 21 203 2 204 1 203 305 rfl false h260 h311 h123 h305 h1 h311 h310
            · have h312 : ψ 112 = true := tt_of fun e =>
                H 10 21 3 10 1 10 112 rfl false h307 h260 h172 h307 h1 h307 e
              have h313 : ψ 305 = false := ff_of fun e =>
                H 112 112 102 104 102 102 305 rfl true h312 h312 h306 h302 h306 h306 e
              have h314 : ψ 203 = true := tt_of fun e =>
                H 21 203 2 204 1 203 305 rfl false h260 e h123 h305 h1 e h313
              have h315 : ψ 122 = false := ff_of fun e =>
                H 0 122 0 104 0 102 203 rfl true i0 e i0 h302 i0 h306 h314
              have h316 : ψ 18 = false := ff_of fun e =>
                H 18 104 0 104 0 102 203 rfl true e h302 i0 h302 i0 h306 h314
              have h317 : ψ 20 = false := ff_of fun e =>
                H 20 102 0 104 0 102 203 rfl true e h306 i0 h302 i0 h306 h314
              have h318 : ψ 85 = true := tt_of fun e =>
                H 1 122 20 85 18 85 204 rfl false h1 h315 h317 e h316 e h305
              have h319 : ψ 224 = true := tt_of fun e =>
                H 21 122 3 122 1 122 224 rfl false h260 h315 h172 h315 h1 h315 e
              have h320 : ψ 40 = false := ff_of fun e =>
                H 40 103 40 85 0 123 224 rfl true e h171 e h318 i0 h304 h319
              exact H 1 40 2 21 1 20 122 rfl false h1 h320 h123 h260 h1 h317 h315
      · exact cert_T_37 H i0 h1 h123 h171

/-- The point with code `n`. -/
private def point (g d f : ℤ) (n : ℕ) : ℤ :=
  (n / 81 : ℕ) * g + (n % 81 / 9 : ℕ) * d + (n % 9 : ℕ) * f + 1

private theorem point_range {g d f : ℤ} (hg : 0 ≤ g) (hd : 0 ≤ d) (hf : 0 ≤ f) {n : ℕ}
    (hn : n < 405) : 1 ≤ point g d f n ∧ point g d f n ≤ 4 * g + 8 * d + 8 * f + 1 := by
  have a₁ : ((n / 81 : ℕ) : ℤ) ≤ 4 := by omega
  have b₁ : ((n % 81 / 9 : ℕ) : ℤ) ≤ 8 := by omega
  have c₁ : ((n % 9 : ℕ) : ℤ) ≤ 8 := by omega
  have a₂ := mul_le_mul_of_nonneg_right a₁ hg
  have b₂ := mul_le_mul_of_nonneg_right b₁ hd
  have c₂ := mul_le_mul_of_nonneg_right c₁ hf
  have a₃ := mul_nonneg (Int.natCast_nonneg (n / 81)) hg
  have b₃ := mul_nonneg (Int.natCast_nonneg (n % 81 / 9)) hd
  have c₃ := mul_nonneg (Int.natCast_nonneg (n % 9)) hf
  unfold point
  constructor <;> linarith

private theorem point_add {g d f : ℤ} {x y z i j : ℕ} (h₁ : x / 81 + y / 81 + 1 = z / 81)
    (h₂ : x % 81 / 9 + y % 81 / 9 + i = z % 81 / 9) (h₃ : x % 9 + y % 9 + j = z % 9) :
    point g d f x + point g d f y + (g + i * d + j * f - 1) = point g d f z := by
  unfold point
  rw [← h₁, ← h₂, ← h₃]
  push_cast
  ring

private theorem no_avoid₃ {χ : ℤ → Bool} {g d f : ℤ} (hg : 0 ≤ g) (hd : 0 ≤ d) (hf : 0 ≤ f)
    (H : Avoids₃ χ (g - 1) (g + 2 * d - 1) (g + 2 * d + 2 * f - 1) (4 * g + 8 * d + 8 * f + 1))
    (h : χ 1 = true) : False := by
  refine cert_T (ψ := fun n => χ (point g d f n)) ?_ (by simpa [point] using h)
  intro x₁ x₂ y₁ y₂ w₁ w₂ z hc b
  simp only [codeOk, Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨r₁, r₂⟩, r₃⟩, r₄⟩, r₅⟩, r₆⟩, r₇⟩, a₁⟩, a₂⟩, a₃⟩, b₁⟩, b₂⟩, b₃⟩, c₁⟩, c₂⟩, c₃⟩ := hc
  refine H _ _ _ _ _ _ _ ⟨point_range hg hd hf r₁, point_range hg hd hf r₂,
    point_range hg hd hf r₃, point_range hg hd hf r₄, point_range hg hd hf r₅,
    point_range hg hd hf r₆, point_range hg hd hf r₇, ?_, ?_, ?_⟩ b
  · rw [← point_add (i := 0) (j := 0) a₁ b₁ c₁]; push_cast; ring
  · rw [← point_add (i := 2) (j := 0) a₂ b₂ c₂]; push_cast; ring
  · rw [← point_add (i := 2) (j := 2) a₃ b₃ c₃]; push_cast; ring

private theorem avoids₃_of_not {χ : ℤ → Bool} {c₁ c₂ c₃ : ℤ} {N : ℕ}
    (h : ¬ HasMonoSolution₃ χ c₁ c₂ c₃ N) : Avoids₃ χ c₁ c₂ c₃ N := by
  intro x₁ x₂ y₁ y₂ w₁ w₂ z hx b h₁ h₂ h₃ h₄ h₅ h₆ h₇
  obtain ⟨a₁, a₂, a₃, a₄, a₅, a₆, a₇, e₁, e₂, e₃⟩ := hx
  exact h ⟨x₁, x₂, y₁, y₂, w₁, w₂, z, a₁, a₂, a₃, a₄, a₅, a₆, a₇, e₁, e₂, e₃, by rw [h₁, h₇],
    by rw [h₂, h₇], by rw [h₃, h₇], by rw [h₄, h₇], by rw [h₅, h₇], by rw [h₆, h₇]⟩

private theorem avoids₃_not {χ : ℤ → Bool} {c₁ c₂ c₃ N : ℤ} (h : Avoids₃ χ c₁ c₂ c₃ N) :
    Avoids₃ (fun x => !χ x) c₁ c₂ c₃ N := by
  intro x₁ x₂ y₁ y₂ w₁ w₂ z hx b h₁ h₂ h₃ h₄ h₅ h₆ h₇
  exact h x₁ x₂ y₁ y₂ w₁ w₂ z hx (!b) (by simp [← h₁]) (by simp [← h₂]) (by simp [← h₃])
    (by simp [← h₄]) (by simp [← h₅]) (by simp [← h₆]) (by simp [← h₇])

/-- **Three equations with one common sum.** Let `-1 ≤ c₁ ≤ c₂ ≤ k`, all of the same parity. Then
the two-colour Rado number of `x₁ + x₂ + c₁ = z`, `y₁ + y₂ + c₂ = z`, `w₁ + w₂ + k = z` is exactly
`4k + 5`. The hypotheses allow `k = -1` (then the value is `1`), so the value is stated in `ℤ`:
`N` has the forcing property and is least, where `(N : ℤ) = 4k + 5`. -/
theorem rado_common_sum_three (c₁ c₂ k : ℤ) (h₁ : -1 ≤ c₁) (h₂ : c₁ ≤ c₂) (h₃ : c₂ ≤ k)
    (hp₁ : Even (k - c₁)) (hp₂ : Even (k - c₂)) (N : ℕ) (hN : (N : ℤ) = 4 * k + 5) :
    IsLeast {n : ℕ | Forces₃ c₁ c₂ k n} N := by
  have hp₁' := Int.even_iff.mp hp₁
  have hp₂' := Int.even_iff.mp hp₂
  constructor
  · intro χ
    by_contra hn
    have h : Avoids₃ χ c₁ c₂ k (4 * k + 5) := hN ▸ avoids₃_of_not hn
    obtain ⟨g, rfl⟩ : ∃ g, c₁ = g - 1 := ⟨c₁ + 1, by omega⟩
    obtain ⟨d, rfl⟩ : ∃ d, c₂ = g + 2 * d - 1 := ⟨(c₂ - g + 1) / 2, by omega⟩
    obtain ⟨f, rfl⟩ : ∃ f, k = g + 2 * d + 2 * f - 1 := ⟨(k - g - 2 * d + 1) / 2, by omega⟩
    have h' : Avoids₃ χ (g - 1) (g + 2 * d - 1) (g + 2 * d + 2 * f - 1)
        (4 * g + 8 * d + 8 * f + 1) := by convert h using 1; omega
    cases e : χ 1 with
    | true => exact no_avoid₃ (by omega) (by omega) (by omega) h' e
    | false => exact no_avoid₃ (by omega) (by omega) (by omega) (avoids₃_not h') (by simp [e])
  · intro n hn
    by_contra hlt
    obtain ⟨x₁, x₂, y₁, y₂, w₁, w₂, z, ⟨_, _⟩, ⟨_, _⟩, ⟨_, _⟩, ⟨_, _⟩, ⟨_, _⟩, ⟨_, _⟩, ⟨_, _⟩,
      _, _, _, _, _, _, _, e₅, e₆⟩ := hn (middle k)
    have h₅ := middle_eq e₅
    have h₆ := middle_eq e₆
    omega

end Dec26.PmA2

#print axioms Dec26.PmA2.rado_common_sum
#print axioms Dec26.PmA2.rado_common_sum_endpoint
#print axioms Dec26.PmA2.not_forces_of_odd
#print axioms Dec26.PmA2.rado_common_sum_three
