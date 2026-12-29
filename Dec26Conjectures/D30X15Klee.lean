import Mathlib.Data.Fintype.Card
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum

/-!
# The missing words in Bradley Klee's OEIS A379184
https://oeis.org/A379184 and https://oeis.org/A379183
-/

namespace D30X15.Klee

/-- A379183 with the bound needed for the inner recursive call.
Index zero is an unused padding value. -/
def bounded (n : ℕ) : {x : ℕ // x ≤ n} :=
  if h : n ≤ 3 then ⟨if n ≤ 1 then 0 else 1, by split <;> omega⟩
  else
    let u := bounded (n-2)
    let v := bounded u.val
    ⟨n-v.val, Nat.sub_le _ _⟩
termination_by n
decreasing_by
  all_goals
    simp_wf
    first | omega | exact Nat.lt_of_le_of_lt (m := n-2) (Subtype.property (p := fun i : ℕ => i ≤ n-2) _) (by omega)

/-- Klee's integer sequence, indexed from one. -/
def b (n : ℕ) := (bounded n).val

/-- A379184 is the parity of the integer sequence A379183. -/
def bit (n : ℕ) : Fin 2 := ⟨b n % 2, by omega⟩

private theorem small (n : ℕ) (h : n ≤ 3) : b n = if n ≤ 1 then 0 else 1 := by
  unfold b
  rw [bounded, dite_eq_left h]

private theorem le (n : ℕ) : b n ≤ n := (bounded n).property

/-- The recurrence in integer-addition form. In particular there is no underflow. -/
theorem recurrence (n : ℕ) (h : 4 ≤ n) : b n + b (b (n-2)) = n := by
  have hh : b (b (n-2)) ≤ n := (le _).trans ((le _).trans (Nat.sub_le _ _))
  have e : b n = n - b (b (n-2)) := by
    unfold b
    rw [bounded, dite_eq_right (by omega)]
  omega

private theorem pos (n : ℕ) (h : 2 ≤ n) : 1 ≤ b n := by
  by_cases h3 : n ≤ 3
  · rw [small n h3, ite_eq_right (by omega)]
  have := recurrence n (by omega)
  have := (le (b (n-2))).trans (le (n-2))
  omega

/-- Every seven-step change is either zero or exactly seven. -/
theorem seven (n : ℕ) (hn : 1 ≤ n) : b (n+7) = b n ∨ b (n+7) = b n + 7 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases h3 : n ≤ 3
    · have b1 : b 1 = 0 := small 1 (by decide)
      have b2 : b 2 = 1 := small 2 (by decide)
      have b3 : b 3 = 1 := small 3 (by decide)
      have b4 : b 4 = 4 := by have e := recurrence 4 (by decide); norm_num [b2,b1] at e; omega
      have b5 : b 5 = 5 := by have e := recurrence 5 (by decide); norm_num [b3,b1] at e; omega
      have b6 : b 6 = 2 := by have e := recurrence 6 (by decide); norm_num [b4] at e; omega
      have b7 : b 7 = 2 := by have e := recurrence 7 (by decide); norm_num [b5] at e; omega
      have b8 : b 8 = 7 := by have e := recurrence 8 (by decide); norm_num [b6,b2] at e; omega
      have b9 : b 9 = 8 := by have e := recurrence 9 (by decide); norm_num [b7,b2] at e; omega
      have b10 : b 10 = 8 := by have e := recurrence 10 (by decide); norm_num [b8,b7] at e; omega
      interval_cases n <;> norm_num [b1,b2,b3,b8,b9,b10]
    have h0 := recurrence n (by omega)
    have h7 := recurrence (n+7) (by omega)
    rw [show n+7-2=n-2+7 by omega] at h7
    rcases ih (n-2) (by omega) (by omega) with he | he
    · rw [he] at h7
      omega
    rw [he] at h7
    have ht := le (n-2)
    rcases ih (b (n-2)) (by omega) (pos _ (by omega)) with he' | he' <;> omega

/-- A ten-bit word is forbidden when both comparisons seven positions
apart agree, at offsets 0 and 2. Positions are numbered from zero. -/
def Forbidden (w : Fin 10 → Fin 2) : Prop := w 0 = w 7 ∧ w 2 = w 9

/-- The ten consecutive bits starting at position n. -/
def window (n : ℕ) (i : Fin 10) := bit (n+i.val)

/-- No forbidden word can occur, however far the sequence is continued. -/
theorem absent (n : ℕ) (hn : 1 ≤ n) : ¬ Forbidden (window n) := by
  intro h
  have h0 : b n % 2 = b (n+7) % 2 := congrArg Fin.val h.1
  have h2 : b (n+2) % 2 = b (n+9) % 2 := congrArg Fin.val h.2
  have he : b (n+7) = b n := by have := seven n hn; omega
  by_cases hh : n = 1
  · subst n
    change b 8 = b 1 at he
    have ht := pos 8 (by decide)
    have : b 1 = 0 := small 1 (by decide)
    omega
  have e1 := recurrence (n+2) (by omega)
  have e2 := recurrence (n+9) (by omega)
  rw [show n+2-2=n by omega] at e1
  rw [show n+9-2=n+7 by omega, he] at e2
  omega

#print axioms absent

private def freeBits : {w : Fin 10 → Fin 2 // Forbidden w} ≃ (Fin 8 → Fin 2) where
  toFun w := ![w.val 0,w.val 1,w.val 2,w.val 3,w.val 4,w.val 5,w.val 6,w.val 8]
  invFun x := ⟨![x 0,x 1,x 2,x 3,x 4,x 5,x 6,x 0,x 7,x 2], rfl, rfl⟩
  left_inv w := by
    apply Subtype.ext
    funext i
    fin_cases i <;> first | rfl | exact w.property.1 | exact w.property.2
  right_inv x := by
    funext i
    fin_cases i <;> rfl

/-- There are exactly 256 words covered by the exclusion theorem. -/
theorem count : Nat.card {w : Fin 10 → Fin 2 // Forbidden w} = 256 := by
  rw [Nat.card_congr freeBits, Nat.card_eq_fintype_card, Fintype.card_fun]
  simp

#print axioms count
#print axioms seven
#print axioms recurrence

end D30X15.Klee
