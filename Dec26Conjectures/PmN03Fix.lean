import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.IntervalCases

/-!
# Sharp gaps between trailing zeros in decimal reverse-and-add

The gap theorem was first obtained, with a computer-assisted proof, by Dimitar Petkov Dimitrov:
[MathOverflow 519961](https://mathoverflow.net/questions/519961). It is his result; here it is
formalised, and its hypothesis on the number of digits is removed. The sharpness statements below
answer his Question 3.

Write `T m = m + rev m` in base ten. Suppose `n = T m` ends in exactly `k ≥ 1` zeros and has at least
`2k + 2` digits. Then `T^[j] n` does not end in `0` for `1 ≤ j ≤ S k`, where `S k` is `3, 8, 13, 21`
for `k = 1, 2, 3, 4` respectively and `26` for `k ≥ 5`. Question 3 asks whether the bound is sharp
for every `k ≥ 5`.

## Main results

* `gap` proves Dimitrov's bound without the hypothesis on the number of digits, and
  `gap_source` restates it with that hypothesis, exactly as in the question.
* `family` answers Question 3 affirmatively. For every `k ≥ 5` and `a ≥ 1`, the number
  `m = 10 ^ (2k + a) + 8 * 10 ^ k - 1` attains the bound.
* `attained_iff` characterises the digit counts `D` of values `T m` attaining the bound.
  For `k ≥ 1` these are exactly `D ≥ D₀ k`, with `D₀ k = 4, 8, 8, 12` for `k = 1, 2, 3, 4`
  respectively and `D₀ k = 2k + 3` for `k ≥ 5`.
* `question_three` is Question 3 in the words of the question: for every `k ≥ 5` the bound `26` is
  attained by values `T m` with at least `2k + 2` digits, and with as many digits as one likes.
* `sharp` gives the least possible wait `S k + 1` for every `k ≥ 1`.
* `eight_waiting_times` identifies the set of first return times realised for each `k ≥ 28`
  as `{27, 36, 39, 45, 47, 61, 85, 144}`.
* `zero_returns` proves that every `T m` ending in exactly `k ≥ 28` zeros has a first later
  iterate ending in zero at one of those times, hence within `144` further steps.
* `threshold_28` gives the least threshold for the set equality. A wait of `140` occurs at `k = 27`.

## Method

The certificates `safe_1`, …, `safe_5` specify how many digits to watch at each end.
The effect of the unseen middle is a carry. For `family`, words with runs of variable length
cover all `k ≥ 5` and `a ≥ 1`. After ten steps from `T m` the ends have the form `4677 ⋯ 6764`.
A trailing zero follows seventeen steps later for every admissible sequence of middle carries.

For the eight waiting times, a long run of zeros protects both ends, so the end digits follow a fixed
path except where a run of `9`s passes on the carry from the middle.  This happens only a few times
(`p1`, `p4`, `p6`, `p8`), and two exact facts on carries (`carry_forced`, `carry_blocked`) remove the
branches that windows alone cannot exclude. This gives a partial explanation of the constant
`26` in Question 2. The argument still uses a finite computation.

`Elab.async` is switched off only to keep the memory use of the check low.
-/

namespace Dec26.PmN03Fix

set_option Elab.async false

noncomputable section

/-! ## Definitions -/

/-- `rev m` is the number obtained by writing the decimal digits of `m` backwards. -/
def rev (m : ℕ) : ℕ := Nat.ofDigits 10 (Nat.digits 10 m).reverse

/-- Reverse-and-add. -/
def T (m : ℕ) : ℕ := m + rev m

/-- The decimal expansion of `n` ends in exactly `k` zeros. -/
def EndsInExactly (n k : ℕ) : Prop := 10 ^ k ∣ n ∧ ¬ 10 ^ (k + 1) ∣ n

/-- The number of decimal digits of `n`. -/
def numDigits (n : ℕ) : ℕ := (Nat.digits 10 n).length

/-- The length of the forced zero-free gap: `3, 8, 13, 21`, and `26` for all `k ≥ 5`. -/
def S (k : ℕ) : ℕ := if k = 1 then 3 else if k = 2 then 8 else if k = 3 then 13 else
  if k = 4 then 21 else 26

/-- The least number of digits for which the gap `S k` is attained. -/
def D₀ (k : ℕ) : ℕ := if k = 1 then 4 else if k = 2 then 8 else if k = 3 then 8 else
  if k = 4 then 12 else 2 * k + 3

/-! ## Reversal inside a window of fixed width -/

/-- Reversal of the last `w` digits of `x`, padded with zeros to width `w`. -/
def revW : ℕ → ℕ → ℕ
  | 0, _ => 0
  | w + 1, x => (x % 10) * 10 ^ w + revW w (x / 10)

theorem revW_lt (w x : ℕ) : revW w x < 10 ^ w := by
  induction w generalizing x with
  | zero => simp [revW]
  | succ w ih =>
    have h1 := ih (x / 10)
    have h2 : x % 10 < 10 := Nat.mod_lt _ (by norm_num)
    have h3 : x % 10 * 10 ^ w ≤ 9 * 10 ^ w := Nat.mul_le_mul_right _ (by omega)
    simp only [revW, pow_succ]
    omega

theorem revW_append (v u x y : ℕ) (hy : y < 10 ^ v) :
    revW (v + u) (x * 10 ^ v + y) = revW v y * 10 ^ u + revW u x := by
  induction v generalizing y with
  | zero =>
    have : y = 0 := by simpa using hy
    simp [revW, this]
  | succ v ih =>
    have e : v + 1 + u = (v + u) + 1 := by omega
    have h1 : x * 10 ^ (v + 1) + y = 10 * (x * 10 ^ v) + y := by ring
    have hy' : y / 10 < 10 ^ v := by
      rw [pow_succ] at hy; omega
    rw [e]
    simp only [revW]
    rw [h1, show (10 * (x * 10 ^ v) + y) % 10 = y % 10 by omega,
      show (10 * (x * 10 ^ v) + y) / 10 = x * 10 ^ v + y / 10 by omega, ih _ hy', pow_add]
    ring

theorem ofDigits_reverse_eq (l : List ℕ) (hl : ∀ d ∈ l, d < 10) :
    Nat.ofDigits 10 l.reverse = revW l.length (Nat.ofDigits 10 l) := by
  induction l with
  | nil => simp [revW]
  | cons d l ih =>
    have hd : d < 10 := hl d (by simp)
    have h1 := ih (fun e he => hl e (by simp [he]))
    rw [List.reverse_cons, Nat.ofDigits_append, h1, List.length_reverse, List.length_cons,
      Nat.ofDigits_singleton, Nat.ofDigits_cons]
    simp only [revW]
    rw [show (d + 10 * Nat.ofDigits 10 l) % 10 = d by omega,
      show (d + 10 * Nat.ofDigits 10 l) / 10 = Nat.ofDigits 10 l by omega]
    ring

theorem numDigits_eq {x w : ℕ} (h1 : 10 ^ w ≤ x) (h2 : x < 10 ^ (w + 1)) :
    numDigits x = w + 1 := by
  have a := (Nat.lt_digits_length_iff (b := 10) (k := w) (by norm_num) x).2 h1
  have b := (Nat.digits_length_le_iff (b := 10) (k := w + 1) (by norm_num) x).2 h2
  unfold numDigits; omega

theorem rev_eq {x w : ℕ} (h1 : 10 ^ w ≤ x) (h2 : x < 10 ^ (w + 1)) :
    rev x = revW (w + 1) x := by
  have a := numDigits_eq h1 h2
  unfold rev
  rw [ofDigits_reverse_eq _ (fun d hd => Nat.digits_lt_base (by norm_num) hd),
    Nat.ofDigits_digits]
  unfold numDigits at a; rw [a]

/-- Reverse-and-add on a number cut into a leading block `p`, a middle block `mid` and a trailing
block `q`: the three pairs of blocks are added separately. -/
theorem T_blocks {v r p q mid : ℕ} (hp1 : 10 ^ v ≤ p) (hp2 : p < 10 ^ (v + 1))
    (hq : q < 10 ^ (v + 1)) (hmid : mid < 10 ^ r) :
    T ((p * 10 ^ r + mid) * 10 ^ (v + 1) + q) =
      (p + revW (v + 1) q) * 10 ^ (v + 1 + r) + ((mid + revW r mid) * 10 ^ (v + 1)
        + (q + revW (v + 1) p)) := by
  have hlow : p * 10 ^ r + mid < 10 ^ (r + (v + 1)) := by
    calc p * 10 ^ r + mid < p * 10 ^ r + 10 ^ r := by omega
      _ = (p + 1) * 10 ^ r := by ring
      _ ≤ 10 ^ (v + 1) * 10 ^ r := Nat.mul_le_mul_right _ hp2
      _ = 10 ^ (r + (v + 1)) := by rw [← pow_add, add_comm]
  have hlo : 10 ^ (v + r + (v + 1)) ≤ (p * 10 ^ r + mid) * 10 ^ (v + 1) + q := by
    calc 10 ^ (v + r + (v + 1)) = (10 ^ v * 10 ^ r) * 10 ^ (v + 1) := by rw [pow_add, pow_add]
      _ ≤ (p * 10 ^ r) * 10 ^ (v + 1) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hp1)
      _ ≤ _ := by nlinarith
  have hhi : (p * 10 ^ r + mid) * 10 ^ (v + 1) + q < 10 ^ (v + r + (v + 1) + 1) := by
    have : (p * 10 ^ r + mid + 1) * 10 ^ (v + 1) ≤ 10 ^ (r + (v + 1)) * 10 ^ (v + 1) :=
      Nat.mul_le_mul_right _ hlow
    rw [← pow_add] at this
    rw [show v + r + (v + 1) + 1 = r + (v + 1) + (v + 1) by omega]
    nlinarith
  unfold T
  rw [rev_eq hlo hhi, show v + r + (v + 1) + 1 = (v + 1) + (r + (v + 1)) by omega,
    revW_append _ _ _ _ hq, revW_append _ _ _ _ hmid]
  ring

/-! ## Windows -/

/-- `Match x w s`: the first `w` digits of `x` are `s.1`, the last `w` digits are `s.2`,
and the two blocks do not overlap (`x` has `2 * w + r` digits). -/
def Match (x w : ℕ) (s : ℕ × ℕ) : Prop :=
  1 ≤ w ∧ x % 10 ^ w = s.2 ∧ 10 ^ (w - 1) ≤ s.1 ∧ s.1 < 10 ^ w ∧ ∃ r, x / 10 ^ (w + r) = s.1

/-- Drop the last digit if a sum of leading blocks has overflowed. -/
def top (w t : ℕ) : ℕ := if 10 ^ w ≤ t then t / 10 else t

/-- The two possible windows after one step: the carry from the middle is `0` or `1`. -/
def succs (w : ℕ) (s : ℕ × ℕ) : List (ℕ × ℕ) :=
  [(top w (s.1 + revW w s.2), (s.2 + revW w s.1) % 10 ^ w),
   (top w (s.1 + revW w s.2 + 1), (s.2 + revW w s.1) % 10 ^ w)]

theorem match_step {x w : ℕ} {s : ℕ × ℕ} (h : Match x w s) :
    ∃ s' ∈ succs w s, Match (T x) w s' := by
  obtain ⟨hw, hq, hp1, hp2, r, hr⟩ := h
  obtain ⟨p, q⟩ := s
  simp only at hq hp1 hp2 hr
  obtain ⟨v, rfl⟩ : ∃ v, w = v + 1 := ⟨w - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at hp1
  set w := v + 1 with hwv
  have hW : 0 < 10 ^ w := by positivity
  have hR : 0 < 10 ^ r := by positivity
  set mid := x / 10 ^ w % 10 ^ r with hmid
  have hmidlt : mid < 10 ^ r := Nat.mod_lt _ hR
  have hqlt : q < 10 ^ w := by rw [← hq]; exact Nat.mod_lt _ hW
  have hx1 : x / 10 ^ w = p * 10 ^ r + mid := by
    rw [← hr, pow_add 10 w r, ← Nat.div_div_eq_div_mul]
    exact (Nat.div_add_mod' _ _).symm
  have hx : x = (p * 10 ^ r + mid) * 10 ^ w + q := by
    rw [← hx1, ← hq]; exact (Nat.div_add_mod' _ _).symm
  have hTx : T x = (p + revW w q) * 10 ^ (w + r) + ((mid + revW r mid) * 10 ^ w
      + (q + revW w p)) := by
    conv_lhs => rw [hx]
    exact T_blocks hp1 hp2 hqlt hmidlt
  set t := p + revW w q with ht
  set low := (mid + revW r mid) * 10 ^ w + (q + revW w p) with hlowdef
  have hlow2 : low < 2 * 10 ^ (w + r) := by
    have h1 := revW_lt r mid
    have h2 := revW_lt w p
    have h3 : (mid + revW r mid + 2) * 10 ^ w ≤ (2 * 10 ^ r) * 10 ^ w :=
      Nat.mul_le_mul_right _ (by omega)
    rw [pow_add]
    nlinarith
  have hP : 0 < 10 ^ (w + r) := by positivity
  have hmod : T x % 10 ^ w = (q + revW w p) % 10 ^ w := by
    rw [hTx, hlowdef, show t * 10 ^ (w + r) + ((mid + revW r mid) * 10 ^ w + (q + revW w p))
      = (q + revW w p) + (t * 10 ^ r + (mid + revW r mid)) * 10 ^ w by rw [pow_add]; ring,
      Nat.add_mul_mod_self_right]
  have hdiv : T x / 10 ^ (w + r) = t + low / 10 ^ (w + r) := by
    rw [hTx, add_comm, Nat.add_mul_div_right _ _ hP, add_comm]
  have hc : low / 10 ^ (w + r) = 0 ∨ low / 10 ^ (w + r) = 1 := by
    have : low / 10 ^ (w + r) < 2 := Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hlow2)
    revert this
    generalize low / 10 ^ (w + r) = z
    omega
  have hrq := revW_lt w q
  have hWv : 10 ^ w = 10 ^ v * 10 := pow_succ 10 v
  have key : ∀ u, T x / 10 ^ (w + r) = u → p ≤ u → u < 2 * 10 ^ w →
      Match (T x) w (top w u, (q + revW w p) % 10 ^ w) := by
    intro u hu hpu hu2
    refine ⟨hw, hmod, ?_, ?_, ?_⟩
    · simp only [hwv, Nat.add_sub_cancel, top]
      split
      · rename_i h; omega
      · omega
    · simp only [top]
      split
      · have : 0 < 10 ^ w := hW
        omega
      · omega
    · simp only [top]
      split
      · refine ⟨r + 1, ?_⟩
        rw [← add_assoc, pow_succ, ← Nat.div_div_eq_div_mul, hu]
      · exact ⟨r, hu⟩
  rcases hc with hc | hc
  · refine ⟨(top w t, (q + revW w p) % 10 ^ w), List.mem_cons_self,
      key t (by rw [hdiv, hc, add_zero]) (by omega) (by omega)⟩
  · refine ⟨(top w (t + 1), (q + revW w p) % 10 ^ w), List.mem_cons_of_mem _ List.mem_cons_self,
      key (t + 1) (by rw [hdiv, hc]) (by omega) (by omega)⟩

/-- Forget all but the outermost `v` digits of each block of a width-`w` window. -/
def trunc (w v : ℕ) (s : ℕ × ℕ) : ℕ × ℕ := (s.1 / 10 ^ (w - v), s.2 % 10 ^ v)

theorem match_trunc {x w v : ℕ} {s : ℕ × ℕ} (hv : 1 ≤ v) (hvw : v ≤ w) (h : Match x w s) :
    Match x v (trunc w v s) := by
  obtain ⟨hw, hq, hp1, hp2, r, hr⟩ := h
  obtain ⟨d, rfl⟩ : ∃ d, w = v + d := ⟨w - v, by omega⟩
  have hd : v + d - v = d := by omega
  have hD : 0 < 10 ^ d := by positivity
  refine ⟨hv, ?_, ?_, ?_, r + 2 * d, ?_⟩
  · simp only [trunc]
    rw [← hq, pow_add, Nat.mod_mul_right_mod]
  · simp only [trunc, hd]
    rw [Nat.le_div_iff_mul_le hD, ← pow_add]
    rwa [show v - 1 + d = v + d - 1 by omega]
  · simp only [trunc, hd]
    rw [Nat.div_lt_iff_lt_mul hD, ← pow_add]; exact hp2
  · simp only [trunc, hd]
    rw [← hr, Nat.div_div_eq_div_mul, ← pow_add]
    congr 2; omega

theorem match_mod {x w : ℕ} {s : ℕ × ℕ} (h : Match x w s) : x % 10 = s.2 % 10 := by
  obtain ⟨hw, hq, -⟩ := h
  rw [← hq]
  obtain ⟨v, rfl⟩ : ∃ v, w = v + 1 := ⟨w - 1, by omega⟩
  rw [pow_succ', Nat.mod_mul_right_mod]

/-! ## Finite sets of windows, in a form the kernel evaluates quickly

A window `(p, q)` of width `w` is stored as the number `p * 10 ^ w + q`.  Everything below is
written with the raw recursors and raw `Nat` operations, for which the kernel uses its built-in
big-number arithmetic; each function is given its ordinary meaning by the lemma next to it. -/

local infixl:65 " +ₙ " => Nat.add
local infixl:70 " *ₙ " => Nat.mul
local infixl:70 " /ₙ " => Nat.div
local infixl:70 " %ₙ " => Nat.mod
local notation "p10" => Nat.pow (nat_lit 10)

/-- `revW` again, for the kernel. -/
def krev (w : ℕ) : ℕ → ℕ :=
  Nat.rec (fun _ => nat_lit 0)
    (fun w f x => (x %ₙ (nat_lit 10)) *ₙ p10 w +ₙ f (x /ₙ (nat_lit 10))) w

theorem krev_eq (w x : ℕ) : krev w x = revW w x := by
  induction w generalizing x with
  | zero => rfl
  | succ w ih => exact congrArg (x % 10 * 10 ^ w + ·) (ih (x / 10))

/-- Search trees of numbers. -/
inductive WSet : Type
  | nil
  | node (l : WSet) (c : ℕ) (r : WSet)

namespace WSet

/-- Membership. -/
def Mem (a : ℕ) : WSet → Prop
  | nil => False
  | node l c r => a = c ∨ Mem a l ∨ Mem a r

/-- Test all members. -/
def all (f : ℕ → Bool) (t : WSet) : Bool :=
  WSet.rec true (fun _ c _ il ir => Bool.rec false (Bool.rec false ir il) (f c)) t

theorem all_mem {f : ℕ → Bool} {t : WSet} (h : t.all f = true) {a : ℕ} (ha : t.Mem a) :
    f a = true := by
  induction t with
  | nil => exact ha.elim
  | node l c r hl hr =>
    have e : (node l c r).all f = Bool.rec false (Bool.rec false (r.all f) (l.all f)) (f c) := rfl
    rw [e] at h
    cases h1 : f c with
    | false => rw [h1] at h; cases h
    | true =>
      rw [h1] at h
      cases h2 : l.all f with
      | false => rw [h2] at h; cases h
      | true =>
        rw [h2] at h
        rcases ha with rfl | ha | ha
        · exact h1
        · exact hl h2 ha
        · exact hr h ha

end WSet

open WSet

/-- Evaluate the argument before substituting it. -/
def force {α : Type} (f : ℕ → α) (n : ℕ) : α := Nat.rec (f (nat_lit 0)) (fun n _ => f (Nat.succ n)) n

theorem force_eq {α : Type} (f : ℕ → α) (n : ℕ) : force f n = f n := by cases n <;> rfl

/-- Insertion. -/
def ins (c : ℕ) (t : WSet) : WSet :=
  WSet.rec (node nil c nil) (fun l a r il ir =>
    Bool.rec (Bool.rec (node l a ir) (node il a r) (Nat.ble c a)) (node l a r) (Nat.beq c a)) t

theorem mem_ins {c a : ℕ} {t : WSet} (h : a = c ∨ t.Mem a) : (ins c t).Mem a := by
  induction t with
  | nil => rcases h with h | h
           · exact Or.inl h
           · exact h.elim
  | node l b r hl hr =>
    have e : ins c (node l b r) = Bool.rec (Bool.rec (node l b (ins c r)) (node (ins c l) b r)
      (Nat.ble c b)) (node l b r) (Nat.beq c b) := rfl
    rw [e]
    cases h1 : Nat.beq c b with
    | true =>
      rcases h with h | h
      · exact Or.inl (h.trans (Nat.eq_of_beq_eq_true h1))
      · exact h
    | false =>
      cases h2 : Nat.ble c b with
      | true =>
        rcases h with h | h | h | h
        · exact Or.inr (Or.inl (hl (Or.inl h)))
        · exact Or.inl h
        · exact Or.inr (Or.inl (hl (Or.inr h)))
        · exact Or.inr (Or.inr h)
      | false =>
        rcases h with h | h | h | h
        · exact Or.inr (Or.inr (hr (Or.inl h)))
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (hr (Or.inr h)))

/-- `top` for the kernel (`M = 10 ^ w`). -/
def ktop (M t : ℕ) : ℕ := Bool.rec t (t /ₙ (nat_lit 10)) (Nat.ble M t)

theorem ktop_eq (w t : ℕ) : ktop (10 ^ w) t = top w t := by
  unfold ktop top
  cases h : Nat.ble (10 ^ w) t with
  | true => rw [ite_eq_left (Nat.le_of_ble_eq_true h)]; rfl
  | false => rw [ite_eq_right (Nat.not_le_of_not_ble_eq_true (by rw [h]; simp))]

/-- Insert the two successors of the window `c`, truncated to width `v`
(`M = 10 ^ w`, `D = 10 ^ (w - v)`, `V = 10 ^ v`). -/
def kstep (w M D V c : ℕ) (acc : WSet) : WSet :=
  force (fun p => force (fun q => force (fun t => force (fun q' =>
    force (fun a => force (fun b => ins a (ins b acc))
      (ktop M (Nat.succ t) /ₙ D *ₙ V +ₙ q')) (ktop M t /ₙ D *ₙ V +ₙ q'))
     ((q +ₙ krev w p) %ₙ V)) (p +ₙ krev w q)) (c %ₙ M)) (c /ₙ M)

/-- All windows of width `v` that can follow a window of width `w` from the set `t`. -/
def next (w v : ℕ) (t : WSet) : WSet → WSet :=
  force (fun M => force (fun D => force (fun V =>
    WSet.rec (fun acc => acc) (fun _ c _ il ir acc => il (ir (kstep w M D V c acc))) t)
      (p10 v)) (p10 (Nat.sub w v))) (p10 w)

/-- The window with code `c`. -/
def dec (w c : ℕ) : ℕ × ℕ := (c / 10 ^ w, c % 10 ^ w)

/-- The window of `x` of width `w` is in the set. -/
def Cov (x w : ℕ) (t : WSet) : Prop := ∃ c, t.Mem c ∧ Match x w (dec w c)

theorem kstep_eq (w v c : ℕ) (acc : WSet) :
    kstep w (10 ^ w) (10 ^ (w - v)) (10 ^ v) c acc =
      ins (top w (c / 10 ^ w + revW w (c % 10 ^ w)) / 10 ^ (w - v) * 10 ^ v
          + (c % 10 ^ w + revW w (c / 10 ^ w)) % 10 ^ v)
        (ins (top w (c / 10 ^ w + revW w (c % 10 ^ w) + 1) / 10 ^ (w - v) * 10 ^ v
          + (c % 10 ^ w + revW w (c / 10 ^ w)) % 10 ^ v) acc) := by
  unfold kstep
  simp only [force_eq, ktop_eq, krev_eq]
  rfl

theorem kstep_mono {w M D V c a : ℕ} {acc : WSet} (h : acc.Mem a) :
    (kstep w M D V c acc).Mem a := by
  unfold kstep
  simp only [force_eq]
  exact mem_ins (Or.inr (mem_ins (Or.inr h)))

theorem dec_code {v a b : ℕ} (hb : b < 10 ^ v) : dec v (a * 10 ^ v + b) = (a, b) := by
  have hV : 0 < 10 ^ v := by positivity
  unfold dec
  rw [mul_comm, Nat.mul_add_div hV, Nat.div_eq_of_lt hb, Nat.mul_add_mod, Nat.mod_eq_of_lt hb,
    add_zero]

theorem cov_kstep {x w v c : ℕ} {acc : WSet} (hv : 1 ≤ v) (hvw : v ≤ w)
    (h : Match x w (dec w c)) :
    Cov (T x) v (kstep w (10 ^ w) (10 ^ (w - v)) (10 ^ v) c acc) := by
  obtain ⟨s, hs, hm⟩ := match_step h
  have hm' := match_trunc hv hvw hm
  have hmod : ∀ y : ℕ, y % 10 ^ w % 10 ^ v = y % 10 ^ v := fun y =>
    Nat.mod_mod_of_dvd _ (pow_dvd_pow 10 hvw)
  have hlt : ∀ y : ℕ, y % 10 ^ v < 10 ^ v := fun y => Nat.mod_lt _ (by positivity)
  rw [kstep_eq]
  simp only [succs, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl
  · refine ⟨_, mem_ins (Or.inl rfl), ?_⟩
    rw [dec_code (hlt _)]
    simpa only [trunc, hmod, dec] using hm'
  · refine ⟨_, mem_ins (Or.inr (mem_ins (Or.inl rfl))), ?_⟩
    rw [dec_code (hlt _)]
    simpa only [trunc, hmod, dec] using hm'

theorem cov_next {x w v : ℕ} {t : WSet} (hv : 1 ≤ v) (hvw : v ≤ w) (h : Cov x w t) :
    Cov (T x) v (next w v t nil) := by
  have e : ∀ t acc, next w v t acc = WSet.rec (motive := fun _ => WSet → WSet) (fun acc => acc)
      (fun _ c _ il ir acc => il (ir (kstep w (10 ^ w) (10 ^ (w - v)) (10 ^ v) c acc))) t acc := by
    intro t acc; unfold next; simp only [force_eq]; rfl
  have e1 : ∀ l c r acc, next w v (node l c r) acc =
      next w v l (next w v r (kstep w (10 ^ w) (10 ^ (w - v)) (10 ^ v) c acc)) := by
    intro l c r acc; rw [e, e, e]
  have mono : ∀ t acc a, acc.Mem a → (next w v t acc).Mem a := by
    intro t
    induction t with
    | nil => intro acc a h; rw [e]; exact h
    | node l c r hl hr => intro acc a h; rw [e1]; exact hl _ _ (hr _ _ (kstep_mono h))
  suffices H : ∀ t acc c, t.Mem c → Match x w (dec w c) → Cov (T x) v (next w v t acc) by
    obtain ⟨c, hc, hm⟩ := h; exact H t nil c hc hm
  intro t
  induction t with
  | nil => intro acc c hc; exact hc.elim
  | node l b r hl hr =>
    intro acc c hc hm
    rw [e1]
    rcases hc with rfl | hc | hc
    · obtain ⟨c', h1, h2⟩ := cov_kstep (acc := acc) hv hvw hm
      exact ⟨c', mono _ _ _ (mono _ _ _ h1), h2⟩
    · exact hl _ c hc hm
    · obtain ⟨c', h1, h2⟩ := hr (kstep w (10 ^ w) (10 ^ (w - v)) (10 ^ v) b acc) c hc hm
      exact ⟨c', mono _ _ _ h1, h2⟩

/-- Last digit zero, for the kernel. -/
def lz (c : ℕ) : Bool := Nat.beq (c %ₙ (nat_lit 10)) (nat_lit 0)

theorem lz_iff (c : ℕ) : lz c = true ↔ c % 10 = 0 :=
  ⟨Nat.eq_of_beq_eq_true, fun h => by
    unfold lz; rw [show c %ₙ (nat_lit 10) = 0 from h]; rfl⟩

theorem match_lz {x w c : ℕ} (h : Match x w (dec w c)) : lz c = true ↔ 10 ∣ x := by
  have h1 := match_mod h
  obtain ⟨v, hv⟩ : ∃ v, w = v + 1 := ⟨w - 1, by have := h.1; omega⟩
  subst hv
  simp only [dec] at h1
  rw [pow_succ', Nat.mod_mul_right_mod] at h1
  rw [lz_iff, Nat.dvd_iff_mod_eq_zero, h1]

/-- `safe w t vs`: starting from the windows `t` of width `w` and shrinking the window to the
successive widths `vs`, no window ending in `0` ever appears, whatever the middle carries are. -/
def safe (w : ℕ) (t : WSet) : List ℕ → Bool
  | [] => true
  | v :: vs => Nat.ble 1 v && Nat.ble v w &&
      (fun t : WSet => t.all (fun c => !(lz c)) && safe v t vs) (next w v t nil)

theorem safe_sound {vs : List ℕ} : ∀ {x w : ℕ} {t : WSet}, safe w t vs = true → Cov x w t →
    ∀ j, 1 ≤ j → j ≤ vs.length → ¬ 10 ∣ T^[j] x := by
  induction vs with
  | nil => intro x w t _ _ j h1 h2; simp at h2; omega
  | cons v vs ih =>
    intro x w t h hc j h1 h2
    simp only [safe, Bool.and_eq_true] at h
    obtain ⟨⟨hv, hvw⟩, hall, hs⟩ := h
    have hc' := cov_next (Nat.le_of_ble_eq_true hv) (Nat.le_of_ble_eq_true hvw) hc
    obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
    rw [Function.iterate_succ_apply]
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · obtain ⟨c, hc1, hm⟩ := hc'
      have h3 := all_mem hall hc1
      simp only [Function.iterate_zero, id]
      intro hd
      rw [(match_lz hm).2 hd] at h3
      exact absurd h3 (by decide)
    · exact ih hs hc' i hi (by simpa using h2)

/-- `ends w t vs z`: after following the widths `vs`, every window ends in `0` (`z = true`), or
none does (`z = false`). -/
def ends (w : ℕ) (t : WSet) (z : Bool) : List ℕ → Bool
  | [] => t.all (fun c => lz c == z)
  | v :: vs => Nat.ble 1 v && Nat.ble v w && ends v (next w v t nil) z vs

theorem ends_sound {vs : List ℕ} {z : Bool} : ∀ {x w : ℕ} {t : WSet},
    ends w t z vs = true → Cov x w t → (10 ∣ T^[vs.length] x ↔ z = true) := by
  induction vs with
  | nil =>
    intro x w t h ⟨c, hc, hm⟩
    have h1 := all_mem h hc
    have h4 : lz c = z := by simpa using h1
    rw [List.length_nil, Function.iterate_zero, id, ← h4, match_lz hm]
  | cons v vs ih =>
    intro x w t h hc
    simp only [ends, Bool.and_eq_true] at h
    obtain ⟨⟨hv, hvw⟩, ha⟩ := h
    rw [List.length_cons, Function.iterate_succ_apply]
    exact ih ha (cov_next (Nat.le_of_ble_eq_true hv) (Nat.le_of_ble_eq_true hvw) hc)

/-! ## The shape of `T m` when it ends in `k` zeros -/

theorem revW_compl {k : ℕ} : ∀ {u v : ℕ}, u + v + 1 = 10 ^ k →
    revW k u + revW k v + 1 = 10 ^ k := by
  induction k with
  | zero => intro u v _; simp [revW]
  | succ k ih =>
    intro u v h
    have hs : (10 : ℕ) ^ (k + 1) = 10 ^ k * 10 := pow_succ 10 k
    have h1 := ih (u := u / 10) (v := v / 10) (by omega)
    have h2 : u % 10 + v % 10 = 9 := by omega
    have h3 : u % 10 * 10 ^ k + v % 10 * 10 ^ k = 9 * 10 ^ k := by rw [← add_mul, h2]
    simp only [revW]
    omega

theorem revW_split (j P : ℕ) :
    revW (j + 1) P = 10 * revW j (P % 10 ^ j) + P / 10 ^ j % 10 := by
  have h := revW_append j 1 (P / 10 ^ j) (P % 10 ^ j) (Nat.mod_lt _ (by positivity))
  rw [Nat.div_add_mod'] at h
  rw [h]; simp only [revW]; ring

theorem revW_revW {k : ℕ} : ∀ {P : ℕ}, P < 10 ^ k → revW k (revW k P) = P := by
  induction k with
  | zero => intro P h; simp [revW] at *; omega
  | succ k ih =>
    intro P h
    have hK : 0 < 10 ^ k := by positivity
    have h1 := ih (P := P % 10 ^ k) (Nat.mod_lt _ hK)
    have h2 : P / 10 ^ k < 10 := by
      rw [Nat.div_lt_iff_lt_mul hK, ← pow_succ']; exact h
    rw [revW_split k P]
    simp only [revW]
    have h3 : ∀ a b : ℕ, b < 10 → (10 * a + b) % 10 = b ∧ (10 * a + b) / 10 = a := by omega
    rw [Nat.mod_eq_of_lt h2, (h3 _ _ h2).1, (h3 _ _ h2).2, h1]
    exact Nat.div_add_mod' _ _

/-- If the trailing block of `T m` is `0⋯0` with a carry, the leading block of digit sums is
`10, 9, …, 9`, that is `11 * 10 ^ j - 1`. -/
theorem top_sum {j P Q : ℕ} (h1 : 10 ^ j ≤ P) (h2 : P < 10 ^ (j + 1))
    (h : Q + revW (j + 1) P = 10 ^ (j + 1)) : P + revW (j + 1) Q + 1 = 11 * 10 ^ j := by
  have hJ : 0 < 10 ^ j := by positivity
  have hs : (10 : ℕ) ^ (j + 1) = 10 ^ j * 10 := pow_succ 10 j
  have ha : 1 ≤ P / 10 ^ j := (Nat.one_le_div_iff hJ).2 h1
  have hb : P / 10 ^ j < 10 := by rw [Nat.div_lt_iff_lt_mul hJ]; omega
  have hR := revW_split j P
  have hinv := revW_revW h2
  set R := revW (j + 1) P
  have hR1 : 1 ≤ R % 10 := by omega
  have hc := revW_compl (k := j + 1) (u := Q) (v := R - 1) (by omega)
  have hd : revW (j + 1) (R - 1) + 10 ^ j = revW (j + 1) R := by
    simp only [revW]
    rw [show (R - 1) / 10 = R / 10 by omega]
    have : R % 10 * 10 ^ j = (R - 1) % 10 * 10 ^ j + 10 ^ j := by
      rw [show R % 10 = (R - 1) % 10 + 1 by omega]; ring
    omega
  omega

/-- **Shape lemma.**  If `m` has `2k + r` digits (`k = j + 1`) and `10 ^ k ∣ T m`, then `T m` has
leading digit sums `10, 9, …, 9`, trailing zeros, and a middle part `M + rev M + 1`. -/
theorem shape {j r m : ℕ} (h1 : 10 ^ (2 * j + 1 + r) ≤ m) (h2 : m < 10 ^ (2 * j + 2 + r))
    (h : 10 ^ (j + 1) ∣ T m) : ∃ M < 10 ^ r, T m + 10 ^ (j + 1 + r) =
      11 * 10 ^ j * 10 ^ (j + 1 + r) + (M + revW r M + 1) * 10 ^ (j + 1) := by
  have hK : 0 < 10 ^ (j + 1) := by positivity
  have hR : 0 < 10 ^ r := by positivity
  set Q := m % 10 ^ (j + 1) with hQ
  set M := m / 10 ^ (j + 1) % 10 ^ r with hM
  set P := m / 10 ^ (j + 1) / 10 ^ r with hP
  have hQlt : Q < 10 ^ (j + 1) := Nat.mod_lt _ hK
  have hMlt : M < 10 ^ r := Nat.mod_lt _ hR
  have hm : m = (P * 10 ^ r + M) * 10 ^ (j + 1) + Q := by
    rw [hP, hM, Nat.div_add_mod', hQ, Nat.div_add_mod']
  have hP1 : 10 ^ j ≤ P := by
    rw [hP, Nat.div_div_eq_div_mul, Nat.le_div_iff_mul_le (by positivity)]
    calc 10 ^ j * (10 ^ (j + 1) * 10 ^ r) = 10 ^ (2 * j + 1 + r) := by
          rw [← pow_add, ← pow_add]; congr 1; omega
      _ ≤ m := h1
  have hP2 : P < 10 ^ (j + 1) := by
    rw [hP, Nat.div_div_eq_div_mul, Nat.div_lt_iff_lt_mul (by positivity)]
    calc m < 10 ^ (2 * j + 2 + r) := h2
      _ = 10 ^ (j + 1) * (10 ^ (j + 1) * 10 ^ r) := by
          rw [← pow_add, ← pow_add]; congr 1; omega
  have hT := T_blocks hP1 hP2 hQlt hMlt
  rw [← hm] at hT
  have hdvd : 10 ^ (j + 1) ∣ Q + revW (j + 1) P := by
    rw [hT, pow_add 10 (j + 1) r] at h
    have h3 : 10 ^ (j + 1) ∣ (P + revW (j + 1) Q) * (10 ^ (j + 1) * 10 ^ r) :=
      Dvd.dvd.mul_left (Dvd.intro _ rfl) _
    have h4 := (Nat.dvd_add_right h3).1 h
    exact (Nat.dvd_add_right (Dvd.intro_left _ rfl)).1 h4
  have hlt := revW_lt (j + 1) P
  have hpos : 0 < revW (j + 1) P := by
    have ha : 1 ≤ P / 10 ^ j := (Nat.one_le_div_iff (by positivity)).2 hP1
    have hb : P / 10 ^ j < 10 := by
      rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_succ']; exact hP2
    have := revW_split j P
    omega
  have hQR : Q + revW (j + 1) P = 10 ^ (j + 1) := by
    obtain ⟨c, hc⟩ := hdvd
    have : c = 1 := by
      have c1 : c < 2 := by
        by_contra hcon
        have : 10 ^ (j + 1) * 2 ≤ 10 ^ (j + 1) * c := Nat.mul_le_mul_left _ (by omega)
        omega
      have c0 : c ≠ 0 := by rintro rfl; omega
      omega
    rw [hc, this, mul_one]
  have ht := top_sum hP1 hP2 hQR
  refine ⟨M, hMlt, ?_⟩
  rw [hT, hQR, ← ht]; ring

/-! ## The lower bound on the gap -/

/-- The possible windows of width `κ + 1` of a value `T m` ending in `κ` zeros: the leading digits
are `109⋯9` or `110⋯0`, the trailing digits are `d0⋯0`. -/
def init (κ : ℕ) : WSet :=
  Nat.rec nil (fun d t =>
    force (fun a => force (fun b => ins a (ins b t))
      (11 * p10 (κ - 1) * p10 (κ + 1) + d * p10 κ))
      ((11 * p10 (κ - 1) - 1) * p10 (κ + 1) + d * p10 κ)) (nat_lit 10)

theorem mem_init {κ d A : ℕ} (hd : d < 10)
    (hA : A = 11 * 10 ^ (κ - 1) - 1 ∨ A = 11 * 10 ^ (κ - 1)) :
    (init κ).Mem (A * 10 ^ (κ + 1) + d * 10 ^ κ) := by
  have H : ∀ n, d < n → WSet.Mem (A * 10 ^ (κ + 1) + d * 10 ^ κ) (Nat.rec nil (fun d t =>
    force (fun a => force (fun b => ins a (ins b t))
      (11 * p10 (κ - 1) * p10 (κ + 1) + d * p10 κ))
      ((11 * p10 (κ - 1) - 1) * p10 (κ + 1) + d * p10 κ)) n) := by
    intro n
    induction n with
    | zero => intro h; omega
    | succ n ih =>
      intro h
      simp only [force_eq] at ih ⊢
      rcases (by omega : d = n ∨ d < n) with rfl | h
      · rcases hA with rfl | rfl
        · exact mem_ins (Or.inl rfl)
        · exact mem_ins (Or.inr (mem_ins (Or.inl rfl)))
      · exact mem_ins (Or.inr (mem_ins (Or.inr (ih h))))
  exact H 10 hd

theorem cov_init {j i r m : ℕ} (hij : i ≤ j) (hr : 1 ≤ r) (h1 : 10 ^ (2 * j + 1 + r) ≤ m)
    (h2 : m < 10 ^ (2 * j + 2 + r)) (h : 10 ^ (j + 1) ∣ T m) :
    Cov (T m) (i + 2) (init (i + 1)) := by
  obtain ⟨M, hM, hT⟩ := shape h1 h2 h
  obtain ⟨e, rfl⟩ : ∃ e, j = i + e := ⟨j - i, by omega⟩
  have hE : 0 < 10 ^ e := by positivity
  have hI : 0 < 10 ^ i := by positivity
  have hJ : (10 : ℕ) ^ (i + e) = 10 ^ i * 10 ^ e := pow_add 10 i e
  have hrev := revW_lt r M
  set x := T m with hx
  set Y := (M + revW r M + 1) * 10 ^ (i + e + 1) with hY
  set B := 10 ^ (i + e + 1 + r) with hB
  have hBpos : 0 < B := by positivity
  have hYlt : Y < 2 * B := by
    have : (M + revW r M + 1) * 10 ^ (i + e + 1) < (2 * 10 ^ r) * 10 ^ (i + e + 1) :=
      Nat.mul_lt_mul_of_pos_right (by omega) (by positivity)
    rw [hB, pow_add]; rw [hY]; nlinarith
  -- the leading block is one of two values
  have hlead : x / B / 10 ^ e = 11 * 10 ^ i - 1 ∨ x / B / 10 ^ e = 11 * 10 ^ i := by
    have hA : 1 ≤ 11 * 10 ^ (i + e) := by have : 0 < 10 ^ (i + e) := by positivity
                                          omega
    by_cases hc : Y < B
    · left
      have hxB : x / B = 11 * 10 ^ (i + e) - 1 := by
        have : x = B * (11 * 10 ^ (i + e) - 1) + Y := by
          obtain ⟨a, ha⟩ : ∃ a, 11 * 10 ^ (i + e) = a + 1 := ⟨_, (Nat.sub_add_cancel hA).symm⟩
          rw [ha] at hT ⊢
          rw [Nat.add_sub_cancel]; nlinarith
        rw [this, Nat.mul_add_div hBpos, Nat.div_eq_of_lt hc, add_zero]
      rw [hxB]
      have : 11 * 10 ^ (i + e) - 1 = 10 ^ e * (11 * 10 ^ i - 1) + (10 ^ e - 1) := by
        obtain ⟨a, ha⟩ : ∃ a, 11 * 10 ^ i = a + 1 := ⟨11 * 10 ^ i - 1, by omega⟩
        have : 11 * 10 ^ (i + e) = (a + 1) * 10 ^ e := by rw [← ha, hJ]; ring
        rw [this, ha, Nat.add_sub_cancel]
        have : (a + 1) * 10 ^ e = 10 ^ e * a + 10 ^ e := by ring
        omega
      rw [this, Nat.mul_add_div hE, Nat.div_eq_of_lt (by omega), add_zero]
    · right
      have hxB : x / B = 11 * 10 ^ (i + e) := by
        have : x = B * (11 * 10 ^ (i + e)) + (Y - B) := by
          have : B * (11 * 10 ^ (i + e)) = 11 * 10 ^ (i + e) * B := by ring
          omega
        rw [this, Nat.mul_add_div hBpos, Nat.div_eq_of_lt (by omega), add_zero]
      rw [hxB, hJ, ← mul_assoc, Nat.mul_div_cancel _ hE]
  -- the trailing block
  have hdvd : 10 ^ (i + 1) ∣ x := dvd_trans (pow_dvd_pow 10 (by omega)) h
  obtain ⟨z, hz⟩ := hdvd
  have hq : x % 10 ^ (i + 2) = z % 10 * 10 ^ (i + 1) := by
    rw [hz, show i + 2 = (i + 1) + 1 by omega, pow_succ 10 (i + 1), Nat.mul_mod_mul_left,
      mul_comm]
  have hs1 : (10 : ℕ) ^ (i + 1) = 10 ^ i * 10 := pow_succ 10 i
  have hs2 : (10 : ℕ) ^ (i + 2) = 10 ^ i * 100 := by rw [pow_add]; norm_num
  have hexp : x / 10 ^ (i + 2 + (2 * e + r - 1)) = x / B / 10 ^ e := by
    rw [Nat.div_div_eq_div_mul, hB, ← pow_add]; congr 2; omega
  have hz10 : z % 10 < 10 := Nat.mod_lt _ (by norm_num)
  have hzlt : z % 10 * 10 ^ (i + 1) < 10 ^ (i + 2) := by
    rw [hs1, hs2]
    calc z % 10 * (10 ^ i * 10) ≤ 9 * (10 ^ i * 10) := Nat.mul_le_mul_right _ (by omega)
      _ < _ := by omega
  refine ⟨x / B / 10 ^ e * 10 ^ (i + 2) + z % 10 * 10 ^ (i + 1), mem_init hz10 hlead, ?_⟩
  rw [dec_code hzlt]
  refine ⟨by omega, hq, ?_, ?_, _, hexp⟩
  · rw [show i + 2 - 1 = i + 1 by omega]; simp only; omega
  · simp only; omega

/-- **The finite certificates.**  The window widths that are enough at each step.  For `k ≥ 5`:
`6` digits at each end for two steps, `5` digits up to step 14, then `4`, `3`, `2`, `1`. -/
theorem safe_1 : safe 2 (init 1) [1, 1, 1] = true := by decide +kernel
theorem safe_2 : safe 3 (init 2) [2, 2, 1, 1, 1, 1, 1, 1] = true := by decide +kernel
theorem safe_3 : safe 4 (init 3) [4, 4, 4, 4, 4, 3, 3, 3, 3, 2, 1, 1, 1] = true := by
  decide +kernel
theorem safe_4 : safe 5 (init 4) [5, 5, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 3, 3, 2, 1, 1, 1, 1]
    = true := by decide +kernel
theorem safe_5 : safe 6 (init 5) [6, 6, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 4, 4, 4, 3, 3, 3, 3,
    2, 2, 1, 1, 1] = true := by decide +kernel

/-- Every number whose window of width `6` is in `init 5` has a zero-free run of `26` steps. -/
theorem gap_26 {x : ℕ} (h : Cov x 6 (init 5)) : ∀ j, 1 ≤ j → j ≤ 26 → ¬ 10 ∣ T^[j] x :=
  safe_sound safe_5 h

/-- The gap theorem when `m` has at least `2k + 1` digits. -/
theorem gap_long {k r m : ℕ} (hk : 1 ≤ k) (hr : 1 ≤ r) (h1 : 10 ^ (2 * k - 1 + r) ≤ m)
    (h2 : m < 10 ^ (2 * k + r)) (h : 10 ^ k ∣ T m) :
    ∀ j, 1 ≤ j → j ≤ S k → ¬ 10 ∣ T^[j] (T m) := by
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
  rw [show 2 * (n + 1) - 1 + r = 2 * n + 1 + r by omega] at h1
  rw [show 2 * (n + 1) + r = 2 * n + 2 + r by omega] at h2
  have H : ∀ i, i ≤ n → Cov (T m) (i + 2) (init (i + 1)) := fun i hi => cov_init hi hr h1 h2 h
  rcases (by omega : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ 4 ≤ n) with rfl | rfl | rfl | rfl | hn
  · exact safe_sound safe_1 (H 0 le_rfl)
  · exact safe_sound safe_2 (H 1 le_rfl)
  · exact safe_sound safe_3 (H 2 le_rfl)
  · exact safe_sound safe_4 (H 3 le_rfl)
  · have : S (n + 1) = 26 := by unfold S; split_ifs <;> omega
    rw [this]; exact gap_26 (H 4 hn)

/-! ## Reverse-and-add on words with runs of variable length

A word is a little-endian list of pairs `(d, i)`: the digit `d` written once (`i = 0`), `K` times
(`i = 1`) or `A` times (`i = 2`).  One symbolic computation then covers all `K` and `A`. -/

/-- A digit word with runs. -/
abbrev Word := List (ℕ × ℕ)

/-- The length of a run of kind `i`. -/
def env (K A : ℕ) : ℕ → ℕ
  | 0 => 1
  | 1 => K
  | _ => A

/-- The digit list of a word. -/
def ev (K A : ℕ) : Word → List ℕ
  | [] => []
  | s :: u => List.replicate (env K A s.2) s.1 ++ ev K A u

/-- The number written by a word. -/
def val (K A : ℕ) (W : Word) : ℕ := Nat.ofDigits 10 (ev K A W)

theorem ev_append (K A : ℕ) (U V : Word) : ev K A (U ++ V) = ev K A U ++ ev K A V := by
  induction U with
  | nil => rfl
  | cons s U ih => simp [ev, ih]

theorem ev_reverse (K A : ℕ) (U : Word) : ev K A U.reverse = (ev K A U).reverse := by
  induction U with
  | nil => rfl
  | cons s U ih => simp [ev, ev_append, ih]

/-- Take a run of kind `i` of the digit `a` out of the leading constant part of a word. -/
def pull (i a : ℕ) : Word → Option Word
  | [] => none
  | s :: u => bif Nat.beq s.1 a then
      (bif Nat.beq s.2 i then some u else (pull i a u).map (s :: ·)) else none

theorem pull_spec {K A i a : ℕ} {U u : Word} (h : pull i a U = some u) :
    ev K A U = List.replicate (env K A i) a ++ ev K A u := by
  induction U generalizing u with
  | nil => simp [pull] at h
  | cons s U ih =>
    obtain ⟨b, j⟩ := s
    simp only [pull] at h
    cases h1 : Nat.beq b a with
    | false => simp [h1] at h
    | true =>
      obtain rfl := Nat.eq_of_beq_eq_true h1
      cases h2 : Nat.beq j i with
      | true =>
        obtain rfl := Nat.eq_of_beq_eq_true h2
        simp only [h1, h2, Bool.cond_true, Option.some.injEq] at h
        subst h; rfl
      | false =>
        simp only [h1, h2, Bool.cond_true, Bool.cond_false, Option.map_eq_some_iff] at h
        obtain ⟨v, hv, rfl⟩ := h
        simp only [ev, ih hv]
        rw [← List.append_assoc, ← List.append_assoc, List.replicate_append_replicate,
          List.replicate_append_replicate, add_comm]

/-- Choose a run that can be removed from both words, and across which the carry is constant. -/
def pick (U V : Word) (a b c s : ℕ) : List ℕ → Option (ℕ × Word × Word)
  | [] => none
  | i :: is => match pull i a U, pull i b V with
    | some u, some v => bif (Nat.beq i 0 || Nat.beq (s /ₙ (nat_lit 10)) c) then some (i, u, v)
        else pick U V a b c s is
    | _, _ => pick U V a b c s is

theorem pick_spec {U V u v : Word} {a b c s i : ℕ} {is : List ℕ}
    (h : pick U V a b c s is = some (i, u, v)) :
    pull i a U = some u ∧ pull i b V = some v ∧ (i = 0 ∨ s / 10 = c) := by
  induction is with
  | nil => simp [pick] at h
  | cons i' is ih =>
    simp only [pick] at h
    split at h
    · rename_i u' v' h1 h2
      cases h3 : (Nat.beq i' 0 || Nat.beq (s /ₙ (nat_lit 10)) c) with
      | false => rw [h3] at h; exact ih h
      | true =>
        rw [h3] at h
        simp only [Bool.cond_true, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        refine ⟨h1, h2, ?_⟩
        rcases Bool.or_eq_true_iff.1 h3 with h4 | h4
        · exact Or.inl (Nat.eq_of_beq_eq_true h4)
        · exact Or.inr (Nat.eq_of_beq_eq_true h4)
    · exact ih h

/-- Addition of two words with incoming carry `c`; the first argument is fuel. -/
def addW : ℕ → ℕ → Word → Word → Option Word
  | 0, _, _, _ => none
  | f + 1, c, U, V => match U, V with
    | [], [] => some (bif Nat.beq c 0 then [] else [(c, 0)])
    | x :: _, y :: _ => force (fun s => match pick U V x.1 y.1 c s [0, 1, 2] with
        | some (i, u, v) => force (fun d => (addW f (s /ₙ (nat_lit 10)) u v).map ((d, i) :: ·))
            (s %ₙ (nat_lit 10))
        | none => none) (x.1 +ₙ y.1 +ₙ c)
    | _, _ => none

theorem ofDigits_run {a b c d : ℕ} (hs : a + b + c = d + 10 * c) {X Y Z : List ℕ}
    (h : c + Nat.ofDigits 10 X + Nat.ofDigits 10 Y = Nat.ofDigits 10 Z) (n : ℕ) :
    c + Nat.ofDigits 10 (List.replicate n a ++ X) + Nat.ofDigits 10 (List.replicate n b ++ Y) =
      Nat.ofDigits 10 (List.replicate n d ++ Z) := by
  induction n with
  | zero => simpa using h
  | succ n ih =>
    simp only [List.replicate_succ, List.cons_append, Nat.ofDigits_cons]
    omega

theorem addW_spec {K A f : ℕ} : ∀ {c : ℕ} {U V W : Word}, addW f c U V = some W →
    c + val K A U + val K A V = val K A W := by
  induction f with
  | zero => intro c U V W h; simp [addW] at h
  | succ f ih =>
    intro c U V W h
    match U, V with
    | [], [] =>
      simp only [addW, Option.some.injEq] at h
      subst h
      cases hc : Nat.beq c 0 with
      | true => rw [Nat.eq_of_beq_eq_true hc]; rfl
      | false => simp [val, ev, env]
    | x :: U', y :: V' =>
      simp only [addW, force_eq] at h
      split at h
      · rename_i i u v hp
        obtain ⟨h1, h2, h3⟩ := pick_spec hp
        simp only [Option.map_eq_some_iff] at h
        obtain ⟨Z, hZ, rfl⟩ := h
        have h4 := ih hZ
        have e1 := pull_spec (K := K) (A := A) h1
        have e2 := pull_spec (K := K) (A := A) h2
        have hsum : x.1 + y.1 + c = (x.1 + y.1 + c) % 10 + 10 * ((x.1 + y.1 + c) / 10) := by omega
        change (x.1 + y.1 + c) / 10 + _ + _ = _ at h4
        change i = 0 ∨ (x.1 + y.1 + c) / 10 = c at h3
        unfold val at h4 ⊢
        rw [e1, e2]
        change _ = Nat.ofDigits 10 (List.replicate (env K A i) ((x.1 + y.1 + c) % 10) ++ ev K A Z)
        rcases h3 with rfl | h3
        · simp only [env, List.replicate_one, List.singleton_append, Nat.ofDigits_cons]
          omega
        · rw [h3] at h4 hsum
          exact ofDigits_run hsum h4 _
      · simp at h
    | [], _ :: _ => simp [addW] at h
    | _ :: _, [] => simp [addW] at h

/-- All entries are digits. -/
def dig (W : Word) : Bool := W.all (fun s => Nat.blt s.1 10)

theorem dig_spec {K A : ℕ} {W : Word} (h : dig W = true) : ∀ d ∈ ev K A W, d < 10 := by
  induction W with
  | nil => intro d hd; simp [ev] at hd
  | cons s W ih =>
    intro d hd
    simp only [dig, List.all_cons, Bool.and_eq_true] at h
    rcases List.mem_append.1 hd with h3 | h3
    · rw [(List.mem_replicate.1 h3).2]; simpa using h.1
    · exact ih h.2 d h3

/-- The digits are digits and the leading one is a single nonzero digit. -/
def wf (W : Word) : Bool :=
  dig W && match W.reverse with
    | s :: _ => Nat.beq s.2 0 && Nat.ble 1 s.1
    | [] => false

theorem digits_val {K A : ℕ} {W : Word} (h : wf W = true) :
    Nat.digits 10 (val K A W) = ev K A W := by
  simp only [wf, Bool.and_eq_true] at h
  obtain ⟨h1, h2⟩ := h
  refine Nat.digits_ofDigits 10 (by norm_num) _ ?_ ?_
  · exact dig_spec h1
  · intro hne
    split at h2
    · rename_i s R hR
      obtain ⟨d, i⟩ := s
      simp only [Bool.and_eq_true] at h2
      obtain rfl := Nat.eq_of_beq_eq_true h2.1
      have hd := Nat.le_of_ble_eq_true h2.2
      have hW : W = R.reverse ++ [(d, 0)] := by
        rw [← List.reverse_reverse W, hR, List.reverse_cons]
      have : ev K A W = ev K A R.reverse ++ [d] := by
        rw [hW, ev_append]; simp [ev, env]
      simp only [this, List.getLast_append_singleton]
      omega
    · simp at h2

/-- One symbolic reverse-and-add step. -/
def stepW (W : Word) : Option Word := bif wf W then addW 200 0 W W.reverse else none

theorem stepW_spec {K A : ℕ} {W V : Word} (h : stepW W = some V) :
    T (val K A W) = val K A V := by
  unfold stepW at h
  cases hw : wf W with
  | false => simp [hw] at h
  | true =>
    simp only [hw, Bool.cond_true] at h
    have h1 := addW_spec (K := K) (A := A) h
    unfold T rev
    rw [digits_val hw, ← ev_reverse]
    unfold val at h1 ⊢
    omega

/-- `n` symbolic steps. -/
def iterW : ℕ → Word → Option Word
  | 0, W => some W
  | n + 1, W => match stepW W with
    | some V => iterW n V
    | none => none

theorem iterW_spec {K A n : ℕ} : ∀ {W V : Word}, iterW n W = some V →
    T^[n] (val K A W) = val K A V := by
  induction n with
  | zero => intro W V h; simp only [iterW, Option.some.injEq] at h; rw [h]; rfl
  | succ n ih =>
    intro W V h
    simp only [iterW] at h
    split at h
    · rename_i U hU
      rw [Function.iterate_succ_apply, stepW_spec hU]; exact ih h
    · simp at h

/-- The number written by a word all of whose runs have length one. -/
def lval : Word → ℕ
  | [] => 0
  | s :: u => s.1 +ₙ (nat_lit 10) *ₙ lval u

/-- All entries are single digits. -/
def lit (W : Word) : Bool := W.all (fun s => Nat.beq s.2 0)

theorem lit_spec {K A : ℕ} {W : Word} (h : lit W = true) :
    val K A W = lval W ∧ (ev K A W).length = W.length := by
  induction W with
  | nil => exact ⟨rfl, rfl⟩
  | cons s W ih =>
    simp only [lit, List.all_cons, Bool.and_eq_true] at h
    obtain ⟨h1, h2⟩ := ih h.2
    have h3 := Nat.eq_of_beq_eq_true h.1
    unfold val at h1 ⊢
    simp only [ev, h3, env, List.replicate_one, List.singleton_append, Nat.ofDigits_cons,
      List.length_cons, h1, h2]
    exact ⟨rfl, trivial⟩

/-- `reach n w p q W`: after `n` symbolic steps the first `w` digits are `p` and the last are `q`. -/
def reach (n w p q : ℕ) (W : Word) : Bool :=
  match iterW n W with
  | none => false
  | some V =>
      Nat.ble 1 w && lit (V.take w) && Nat.beq (V.take w).length w &&
      lit ((V.drop w).drop (V.length - 2 * w)) && dig V &&
      Nat.ble (p10 (Nat.sub w 1)) p && Nat.blt p (p10 w) && Nat.blt q (p10 w) &&
      Nat.beq (lval (V.take w)) q && Nat.beq (lval ((V.drop w).drop (V.length - 2 * w))) p

theorem reach_spec {K A n w p q : ℕ} {W : Word} (h : reach n w p q W = true) :
    Match (T^[n] (val K A W)) w (p, q) := by
  unfold reach at h
  split at h
  · simp at h
  · rename_i V hV
    rw [iterW_spec hV]
    simp only [Bool.and_eq_true] at h
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, hd⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩ := h
    set X := V.take w
    set Y := (V.drop w).take (V.length - 2 * w)
    set Z := (V.drop w).drop (V.length - 2 * w)
    have hVX : V = X ++ (Y ++ Z) := by
      rw [List.take_append_drop, List.take_append_drop]
    obtain ⟨x1, x2⟩ := lit_spec (K := K) (A := A) h2
    obtain ⟨z1, z2⟩ := lit_spec (K := K) (A := A) h4
    rw [Nat.eq_of_beq_eq_true h8] at x1
    rw [Nat.eq_of_beq_eq_true h9] at z1
    have hXl : (ev K A X).length = w := x2.trans (Nat.eq_of_beq_eq_true h3)
    have h5' : 10 ^ (w - 1) ≤ p := Nat.le_of_ble_eq_true h5
    have h6' : p < 10 ^ w := by simpa using h6
    have h7' : q < 10 ^ w := by simpa using h7
    have hW : 0 < 10 ^ w := by positivity
    have hval : val K A V = q + 10 ^ w * (val K A Y + 10 ^ (ev K A Y).length * p) := by
      rw [hVX]
      unfold val at x1 z1 ⊢
      rw [ev_append, ev_append, Nat.ofDigits_append, Nat.ofDigits_append, hXl, x1, z1]
    have hYlt : val K A Y < 10 ^ (ev K A Y).length := by
      refine Nat.ofDigits_lt_base_pow_length (by norm_num) (fun d hd' => ?_)
      refine dig_spec (K := K) (A := A) hd d ?_
      rw [hVX, ev_append, ev_append]
      exact List.mem_append_right _ (List.mem_append_left _ hd')
    refine ⟨Nat.le_of_ble_eq_true h1, ?_, h5', h6', (ev K A Y).length, ?_⟩
    · rw [hval, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h7']
    · rw [hval, pow_add, ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ hW,
        Nat.div_eq_of_lt h7', zero_add, Nat.add_mul_div_left _ _ (by positivity),
        Nat.div_eq_of_lt hYlt, zero_add]

/-- The set with the single window `(p, q)`. -/
def one (w p q : ℕ) : WSet := node nil (p *ₙ p10 w +ₙ q) nil

theorem cov_one {x w p q : ℕ} (h : Match x w (p, q)) : Cov x w (one w p q) := by
  have hq : q < 10 ^ w := by
    have h2 : x % 10 ^ w = q := h.2.1
    rw [← h2]; exact Nat.mod_lt _ (by positivity)
  refine ⟨_, Or.inl rfl, ?_⟩
  change Match x w (dec w (p * 10 ^ w + q))
  rwa [dec_code hq]

/-- `cert n w vs z p q W`: `n` symbolic steps lead to the window `(p, q)` of width `w`; then, along
the widths `vs`, all windows end in `0` (`z = true`) or none does (`z = false`). -/
def cert (n w : ℕ) (vs : List ℕ) (z : Bool) (p q : ℕ) (W : Word) : Bool :=
  reach n w p q W && ends w (one w p q) z vs

theorem cert_spec {K A n w p q : ℕ} {vs : List ℕ} {z : Bool} {W : Word}
    (h : cert n w vs z p q W = true) : 10 ∣ T^[vs.length + n] (val K A W) ↔ z = true := by
  simp only [cert, Bool.and_eq_true] at h
  rw [Function.iterate_add_apply]
  exact ends_sound h.2 (cov_one (reach_spec h.1))

/-- `free n W`: the first `n` iterates of `W` all have a nonzero last digit. -/
def free : ℕ → Word → Bool
  | 0, _ => true
  | n + 1, W => match stepW W with
    | some (s :: V) => Nat.ble 1 s.1 && Nat.blt s.1 10 && Nat.beq s.2 0 && free n (s :: V)
    | _ => false

theorem free_spec {K A n : ℕ} : ∀ {W : Word}, free n W = true →
    ∀ j, 1 ≤ j → j ≤ n → ¬ 10 ∣ T^[j] (val K A W) := by
  induction n with
  | zero => intro W _ j h1 h2; omega
  | succ n ih =>
    intro W h j h1 h2
    simp only [free] at h
    split at h
    · rename_i s V hV
      simp only [Bool.and_eq_true] at h
      obtain ⟨⟨⟨h3, h4⟩, h5⟩, h6⟩ := h
      obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
      rw [Function.iterate_succ_apply, stepW_spec hV]
      rcases Nat.eq_zero_or_pos i with rfl | hi
      · have h3' : 1 ≤ s.1 := Nat.le_of_ble_eq_true h3
        have h4' : s.1 < 10 := by simpa using h4
        simp only [Function.iterate_zero, id, val, ev, Nat.eq_of_beq_eq_true h5, env,
          List.replicate_one, List.singleton_append, Nat.ofDigits_cons]
        omega
      · exact ih h6 i hi (by omega)
    · simp at h

/-- The numbers of single digits, of `K`-runs and of `A`-runs in a word. -/
def cnt : Word → ℕ × ℕ × ℕ
  | [] => (0, 0, 0)
  | (_, 0) :: u => ((cnt u).1 + 1, (cnt u).2)
  | (_, 1) :: u => ((cnt u).1, (cnt u).2.1 + 1, (cnt u).2.2)
  | (_, _ + 2) :: u => ((cnt u).1, (cnt u).2.1, (cnt u).2.2 + 1)

/-- The length described by a count. -/
def len (K A : ℕ) (c : ℕ × ℕ × ℕ) : ℕ := c.1 + c.2.1 * K + c.2.2 * A

theorem cnt_spec (K A : ℕ) (W : Word) : (ev K A W).length = len K A (cnt W) := by
  induction W with
  | nil => simp [ev, cnt, len]
  | cons s W ih =>
    obtain ⟨d, i⟩ := s
    simp only [ev, List.length_append, List.length_replicate, ih]
    match i with
    | 0 => simp only [cnt, env, len]; ring
    | 1 => simp only [cnt, env, len]; ring
    | i + 2 => simp only [cnt, env, len]; ring

/-- `info nz z l W`: after one step from `W`, the word starts (at the units end) with `nz` runs of
zeros of total length `z`, followed by a nonzero digit, and has total length `l`. -/
def info (nz : ℕ) (z l : ℕ × ℕ × ℕ) (W : Word) : Bool :=
  match stepW W with
  | none => false
  | some V => wf V && (V.take nz).all (fun s => Nat.beq s.1 0) && decide (cnt (V.take nz) = z) &&
      decide (cnt V = l) && match V.drop nz with
        | s :: _ => Nat.ble 1 s.1 && Nat.blt s.1 10 && Nat.beq s.2 0
        | [] => false

theorem ofDigits_zeros {K A : ℕ} {W : Word} (h : W.all (fun s => Nat.beq s.1 0) = true) :
    Nat.ofDigits 10 (ev K A W) = 0 := by
  induction W with
  | nil => rfl
  | cons s W ih =>
    simp only [List.all_cons, Bool.and_eq_true] at h
    have h0 := Nat.eq_of_beq_eq_true h.1
    have : ∀ n, Nat.ofDigits 10 (List.replicate n 0) = 0 := by
      intro n
      induction n with
      | zero => rfl
      | succ n ih => rw [List.replicate_succ, Nat.ofDigits_cons, ih]
    simp only [ev, h0, Nat.ofDigits_append, this, ih h.2, mul_zero, add_zero]

theorem info_spec {K A nz : ℕ} {z l : ℕ × ℕ × ℕ} {W : Word} (h : info nz z l W = true) :
    EndsInExactly (T (val K A W)) (len K A z) ∧ numDigits (T (val K A W)) = len K A l := by
  unfold info at h
  split at h
  · simp at h
  · rename_i V hV
    rw [stepW_spec hV]
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨h1, h2⟩, rfl⟩, rfl⟩, h5⟩ := h
    refine ⟨?_, by unfold numDigits; rw [digits_val h1, cnt_spec]⟩
    split at h5
    · rename_i s R hR
      simp only [Bool.and_eq_true] at h5
      obtain ⟨⟨h6, h7⟩, h8⟩ := h5
      have h6' : 1 ≤ s.1 := Nat.le_of_ble_eq_true h6
      have h7' : s.1 < 10 := by simpa using h7
      have hval : val K A V = 10 ^ len K A (cnt (V.take nz)) * (s.1 + 10 * val K A R) := by
        conv_lhs => rw [← List.take_append_drop nz V, hR]
        unfold val
        rw [ev_append, Nat.ofDigits_append, ofDigits_zeros h2, cnt_spec, zero_add]
        simp only [ev, Nat.eq_of_beq_eq_true h8, env, List.replicate_one, List.singleton_append,
          Nat.ofDigits_cons]
      rw [hval]
      refine ⟨Dvd.intro _ rfl, fun hd => ?_⟩
      rw [pow_succ] at hd
      have := Nat.dvd_of_mul_dvd_mul_left (by positivity) hd
      omega
    · simp at h5

/-! ## The witnesses, and the numbers with too few digits -/

/-- The word of `1 0⋯0 (mid) 9⋯9`, with `k₀` nines and `k₀ - 1` zeros, and `K` more of each if
`u = true`. -/
def mword (k₀ : ℕ) (u : Bool) (mid : Word) : Word :=
  List.replicate k₀ (9, 0) ++ (bif u then [(9, 1)] else []) ++ mid ++
    List.replicate (k₀ - 1) (0, 0) ++ (bif u then [(0, 1)] else []) ++ [(1, 0)]

/-- The number `1 0⋯0 M 9⋯9` with `k` nines, `k - 1` zeros and `r` digits for `M`. -/
def canon (k r M : ℕ) : ℕ := (10 ^ (k - 1) * 10 ^ r + M) * 10 ^ k + (10 ^ k - 1)

theorem ev_single (K A n d : ℕ) : ev K A (List.replicate n (d, 0)) = List.replicate n d := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, ev, env, ih]

theorem ofDigits_nines (n : ℕ) : Nat.ofDigits 10 (List.replicate n 9) = 10 ^ n - 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have : 0 < 10 ^ n := by positivity
    rw [List.replicate_succ, Nat.ofDigits_cons, ih, pow_succ]; omega

theorem ofDigits_zeros' (n : ℕ) : Nat.ofDigits 10 (List.replicate n 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.replicate_succ, Nat.ofDigits_cons, ih]

theorem val_mword {K A k₀ r M : ℕ} (hk : 1 ≤ k₀) (u : Bool) (mid : Word)
    (hr : (ev K A mid).length = r) (hM : val K A mid = M) :
    val K A (mword k₀ u mid) = canon (k₀ + bif u then K else 0) r M := by
  have h9 : ev K A (List.replicate k₀ (9, 0) ++ (bif u then [(9, 1)] else [])) =
      List.replicate (k₀ + bif u then K else 0) 9 := by
    cases u <;> simp [ev_append, ev_single, ev, env, List.replicate_append_replicate]
  have h0 : ev K A (List.replicate (k₀ - 1) (0, 0) ++ (bif u then [(0, 1)] else [])) =
      List.replicate (k₀ + (bif u then K else 0) - 1) 0 := by
    cases u
    · simp [ev_single]
    · simp only [Bool.cond_true, ev_append, ev_single, ev, env, List.append_nil,
        List.replicate_append_replicate]
      congr 1; omega
  have e : mword k₀ u mid = (List.replicate k₀ (9, 0) ++ (bif u then [(9, 1)] else [])) ++
      (mid ++ ((List.replicate (k₀ - 1) (0, 0) ++ (bif u then [(0, 1)] else [])) ++ [(1, 0)])) := by
    simp only [mword, List.append_assoc]
  unfold val at hM ⊢
  rw [e, ev_append, ev_append K A mid, ev_append K A _ [(1, 0)], h9, h0]
  simp only [Nat.ofDigits_append, ofDigits_nines, ofDigits_zeros', List.length_replicate, hr, hM,
    ev, env, List.replicate_one, List.append_nil, Nat.ofDigits_singleton, canon]
  ring

theorem revW_one_zeros : ∀ j : ℕ, revW (j + 1) (10 ^ j) = 1
  | j => by
    have h := revW_append j 1 1 0 (by positivity)
    have h0 : ∀ n, revW n 0 = 0 := by
      intro n; induction n with
      | zero => rfl
      | succ n ih => simp [revW, ih]
    rw [h0] at h
    simpa [revW] using h

theorem revW_nines : ∀ j : ℕ, revW j (10 ^ j - 1) = 10 ^ j - 1
  | 0 => rfl
  | j + 1 => by
    have hs : (10 : ℕ) ^ (j + 1) = 10 ^ j * 10 := pow_succ 10 j
    have hJ : 0 < 10 ^ j := by positivity
    simp only [revW]
    rw [show (10 ^ (j + 1) - 1) % 10 = 9 by omega,
      show (10 ^ (j + 1) - 1) / 10 = 10 ^ j - 1 by omega, revW_nines j]
    omega

/-- `n` steps on an explicit number `x` with `L + 1` digits. -/
def kit (n : ℕ) : ℕ → ℕ → ℕ :=
  Nat.rec (fun _ x => x) (fun _ f L x => force (fun y =>
    Bool.rec (f L y) (f (Nat.succ L) y) (Nat.ble (p10 (Nat.succ L)) y))
      (x +ₙ krev (Nat.succ L) x)) n

theorem kit_eq (n : ℕ) : ∀ {L x : ℕ}, 10 ^ L ≤ x → x < 10 ^ (L + 1) → kit n L x = T^[n] x := by
  induction n with
  | zero => intro L x _ _; rfl
  | succ n ih =>
    intro L x h1 h2
    have e : kit (n + 1) L x = force (fun y =>
      Bool.rec (kit n L y) (kit n (Nat.succ L) y) (Nat.ble (p10 (Nat.succ L)) y))
        (x +ₙ krev (Nat.succ L) x) := rfl
    have hT : x +ₙ krev (Nat.succ L) x = T x := by
      rw [krev_eq]; unfold T; rw [rev_eq h1 h2]; rfl
    have hlt := revW_lt (L + 1) x
    have hx : T x = x + revW (L + 1) x := by unfold T; rw [rev_eq h1 h2]
    have hs : (10 : ℕ) ^ (L + 1 + 1) = 10 ^ (L + 1) * 10 := pow_succ 10 _
    rw [e, force_eq, hT, Function.iterate_succ_apply]
    cases h : Nat.ble (p10 (Nat.succ L)) (T x) with
    | true =>
      have h' : 10 ^ (L + 1) ≤ T x := Nat.le_of_ble_eq_true h
      exact ih h' (by omega)
    | false =>
      have h' : ¬ 10 ^ (L + 1) ≤ T x := Nat.not_le_of_not_ble_eq_true
        (fun h2 => absurd (h.symm.trans h2) (by decide))
      exact ih (by omega) (by omega)

theorem kit_canon {n k r M : ℕ} (hk : 1 ≤ k) (hM : M < 10 ^ r)
    (h : lz (kit n (2 * k + r - 1) (canon k r M)) = false) : ¬ 10 ∣ T^[n] (canon k r M) := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  have hJ : 0 < 10 ^ j := by positivity
  have hR : 0 < 10 ^ r := by positivity
  have hs : (10 : ℕ) ^ (j + 1) = 10 ^ j * 10 := pow_succ 10 j
  have e1 : 10 ^ (2 * (j + 1) + r - 1) = 10 ^ j * 10 ^ r * 10 ^ (j + 1) := by
    rw [← pow_add, ← pow_add]; congr 1; omega
  have e2 : 10 ^ (2 * (j + 1) + r - 1 + 1) = 10 * (10 ^ j * 10 ^ r * 10 ^ (j + 1)) := by
    rw [pow_succ', e1]
  have hle : 10 ^ (2 * (j + 1) + r - 1) ≤ canon (j + 1) r M := by
    rw [e1]; unfold canon; rw [Nat.add_sub_cancel, add_mul]; omega
  have hlt : canon (j + 1) r M < 10 ^ (2 * (j + 1) + r - 1 + 1) := by
    rw [e2]; unfold canon; rw [Nat.add_sub_cancel]
    have h1 : 10 ^ r ≤ 10 ^ j * 10 ^ r := Nat.le_mul_of_pos_left _ hJ
    have h2 : (10 ^ j * 10 ^ r + M + 1) * 10 ^ (j + 1) ≤
        (2 * (10 ^ j * 10 ^ r)) * 10 ^ (j + 1) := Nat.mul_le_mul_right _ (by omega)
    have h3 : (10 ^ j * 10 ^ r + M + 1) * 10 ^ (j + 1) =
        (10 ^ j * 10 ^ r + M) * 10 ^ (j + 1) + 10 ^ (j + 1) := by ring
    have h4 : 2 * (10 ^ j * 10 ^ r) * 10 ^ (j + 1) = 2 * (10 ^ j * 10 ^ r * 10 ^ (j + 1)) := by
      ring
    omega
  rw [← kit_eq n hle hlt]
  intro hd
  rw [(lz_iff _).2 (Nat.mod_eq_zero_of_dvd hd)] at h
  exact absurd h (by decide)

/-- Only the digit sums matter: `T m` is also a value of `T` on a number of the form `canon`. -/
theorem T_eq_canon {k r m : ℕ} (hk : 1 ≤ k) (h1 : 10 ^ (2 * k - 1 + r) ≤ m)
    (h2 : m < 10 ^ (2 * k + r)) (h : 10 ^ k ∣ T m) : ∃ M < 10 ^ r, T m = T (canon k r M) := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  rw [show 2 * (j + 1) - 1 + r = 2 * j + 1 + r by omega] at h1
  rw [show 2 * (j + 1) + r = 2 * j + 2 + r by omega] at h2
  obtain ⟨M, hM, hT⟩ := shape h1 h2 h
  refine ⟨M, hM, ?_⟩
  have hJ : 0 < 10 ^ j := by positivity
  have hs : (10 : ℕ) ^ (j + 1) = 10 ^ j * 10 := pow_succ 10 j
  have hc := T_blocks (v := j) (r := r) (p := 10 ^ j) (q := 10 ^ (j + 1) - 1) (mid := M) le_rfl
    (by omega) (by omega) hM
  rw [revW_one_zeros, revW_nines, Nat.sub_add_cancel (by omega)] at hc
  unfold canon
  rw [Nat.add_sub_cancel, hc]
  have e : (10 ^ j + (10 ^ (j + 1) - 1)) * 10 ^ (j + 1 + r) + 10 ^ (j + 1 + r) =
      11 * 10 ^ j * 10 ^ (j + 1 + r) := by
    have : 10 ^ j + (10 ^ (j + 1) - 1) + 1 = 11 * 10 ^ j := by omega
    rw [← this]; ring
  have e2 : (M + revW r M + 1) * 10 ^ (j + 1) = (M + revW r M) * 10 ^ (j + 1) + 10 ^ (j + 1) := by
    ring
  omega

/-- The number of digits of `T m`. -/
theorem numDigits_T {k r m : ℕ} (hk : 1 ≤ k) (h1 : 10 ^ (2 * k - 1 + r) ≤ m)
    (h2 : m < 10 ^ (2 * k + r)) (h : 10 ^ k ∣ T m) : numDigits (T m) = 2 * k + r + 1 := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  rw [show 2 * (j + 1) - 1 + r = 2 * j + 1 + r by omega] at h1
  rw [show 2 * (j + 1) + r = 2 * j + 2 + r by omega] at h2
  obtain ⟨M, hM, hT⟩ := shape h1 h2 h
  have hrev := revW_lt r M
  have hB : 0 < 10 ^ (j + 1 + r) := by positivity
  have hJ : 0 < 10 ^ j := by positivity
  have e1 : 10 ^ (2 * (j + 1) + r) = 10 * 10 ^ j * 10 ^ (j + 1 + r) := by
    rw [← pow_succ', ← pow_add]; congr 1; omega
  have hY : (M + revW r M + 1) * 10 ^ (j + 1) < 2 * 10 ^ (j + 1 + r) := by
    calc (M + revW r M + 1) * 10 ^ (j + 1) < (2 * 10 ^ r) * 10 ^ (j + 1) :=
          Nat.mul_lt_mul_of_pos_right (by omega) (by positivity)
      _ = _ := by rw [pow_add 10 (j + 1) r]; ring
  have e3 : 11 * 10 ^ j * 10 ^ (j + 1 + r) =
      10 * 10 ^ j * 10 ^ (j + 1 + r) + 10 ^ j * 10 ^ (j + 1 + r) := by ring
  have e4 : 1 * 10 ^ (j + 1 + r) ≤ 10 ^ j * 10 ^ (j + 1 + r) := Nat.mul_le_mul_right _ hJ
  have e5 : 10 * 10 ^ j * 10 ^ (j + 1 + r) = 10 * (10 ^ j * 10 ^ (j + 1 + r)) := by ring
  refine numDigits_eq ?_ ?_
  · rw [e1]; omega
  · rw [pow_succ, e1]; omega

/-- What it means for `m` to attain the gap: `T m` has `D` digits, ends in exactly `k` zeros, and
the iterate `S k + 1` steps later ends in `0`. By `gap`, no iterate in between ends in `0`. -/
def Attains (k D m : ℕ) : Prop :=
  numDigits (T m) = D ∧ EndsInExactly (T m) k ∧ 10 ∣ T^[S k + 1] (T m)

theorem attains_of {K A nz n w k D p q : ℕ} {z l : ℕ × ℕ × ℕ} {vs : List ℕ} {W : Word}
    (h1 : info nz z l W = true) (h2 : cert n w vs true p q W = true) (hk : len K A z = k)
    (hD : len K A l = D) (hS : vs.length + n = S k + 2) : Attains k D (val K A W) := by
  obtain ⟨a, b⟩ := info_spec (K := K) (A := A) h1
  refine ⟨b.trans hD, hk ▸ a, ?_⟩
  rw [← Function.iterate_succ_apply]
  change 10 ∣ T^[S k + 2] _
  rw [← hS]
  exact (cert_spec h2).2 rfl

section Certificates

/-- The middle block `7` followed (upwards) by `a` zeros, and `A` more if `u = true`. -/
def mid7 (a : ℕ) (u : Bool) : Word :=
  (7, 0) :: (List.replicate a (0, 0) ++ bif u then [(0, 2)] else [])

/-- Digits (units first), then a run of `A` zeros. -/
def lz' (l : List ℕ) (u : Bool) : Word := l.map (fun d => (d, 0)) ++ bif u then [(0, 2)] else []

/-- The word of `11 * 10 ^ k`. -/
def w11 (k₀ : ℕ) (u : Bool) : Word :=
  List.replicate k₀ (0, 0) ++ (bif u then [(0, 1)] else []) ++ [(1, 0), (1, 0)]

/-! `k ≥ 5`: after `10` steps from `T m` the number is `4677 ⋯ 6764`, and then every choice of the
middle carries leads to a trailing zero `17` steps later. -/

theorem c5_info : (∀ a ∈ [1, 2, 3, 4, 5, 6],
      info 6 (5, 1, 0) (12 + a, 2, 0) (mword 5 true (mid7 a false)) = true) ∧
    info 6 (5, 1, 0) (19, 2, 1) (mword 5 true (mid7 7 true)) = true := by decide +kernel

theorem c5_reach : (∀ a ∈ [1, 2, 3, 4, 5, 6],
      reach 11 4 4677 6764 (mword 5 true (mid7 a false)) = true) ∧
    reach 11 4 4677 6764 (mword 5 true (mid7 7 true)) = true := by decide +kernel

theorem ends_4677 : ends 4 (one 4 4677 6764) true (List.replicate 17 4) = true := by
  decide +kernel

/-- Any number with at least eight digits that begins with `4677` and ends with `6764` ends in `0`
after exactly `17` further steps, whatever its middle digits are. -/
theorem zero_after_17 {x : ℕ} (h : Match x 4 (4677, 6764)) : 10 ∣ T^[17] x :=
  (ends_sound ends_4677 (cov_one h)).2 rfl

theorem c5_cert {W : Word} (h : reach 11 4 4677 6764 W = true) :
    cert 11 4 (List.replicate 17 4) true 4677 6764 W = true := by
  simp only [cert, h, ends_4677, Bool.and_self]

/-! `k ≤ 4`. -/

theorem c1 : (info 1 (1, 0, 0) (4, 0, 0) (mword 1 false (lz' [2] false)) = true ∧
      cert 5 1 [] true 1 0 (mword 1 false (lz' [2] false)) = true) ∧
    info 1 (1, 0, 0) (5, 0, 1) (mword 1 false (lz' [4, 0] true)) = true ∧
      cert 1 2 [2, 2, 2, 2] true 10 50 (mword 1 false (lz' [4, 0] true)) = true := by decide +kernel

theorem c2 : (info 2 (2, 0, 0) (8, 0, 0) (mword 2 false (lz' [1, 2, 0] false)) = true ∧
      cert 10 1 [] true 1 0 (mword 2 false (lz' [1, 2, 0] false)) = true) ∧
    info 2 (2, 0, 0) (9, 0, 1) (mword 2 false (lz' [1, 4, 0, 0] true)) = true ∧
      cert 1 4 (List.replicate 9 4) true 1091 4200 (mword 2 false (lz' [1, 4, 0, 0] true)) = true := by
  decide +kernel

theorem c3 : (info 3 (3, 0, 0) (8, 0, 0) (mword 3 false (lz' [3] false)) = true ∧
      cert 15 1 [] true 1 0 (mword 3 false (lz' [3] false)) = true) ∧
    info 3 (3, 0, 0) (9, 0, 1) (mword 3 false (lz' [5, 0] true)) = true ∧
      cert 1 4 (List.replicate 14 4) true 1099 6000 (mword 3 false (lz' [5, 0] true)) = true := by
  decide +kernel

theorem c4 : (info 4 (4, 0, 0) (12, 0, 0) (mword 4 false (lz' [0, 3, 0] false)) = true ∧
      cert 23 1 [] true 1 0 (mword 4 false (lz' [0, 3, 0] false)) = true) ∧
    (info 4 (4, 0, 0) (13, 0, 0) (mword 4 false (lz' [0, 1, 0, 0] false)) = true ∧
      cert 23 1 [] true 1 0 (mword 4 false (lz' [0, 1, 0, 0] false)) = true) ∧
    info 4 (4, 0, 0) (14, 0, 1) (mword 4 false (lz' [0, 1, 0, 0, 0] true)) = true ∧
      cert 5 7 (List.replicate 18 7) true 8687228 9228758 (mword 4 false (lz' [0, 1, 0, 0, 0] true)) = true := by
  decide +kernel

/-! The exceptional lengths, where the gap is not attained. -/

theorem x2 : (∀ M < 10, lz (kit 10 4 (canon 2 1 M)) = false) ∧
    ∀ M < 100, lz (kit 10 5 (canon 2 2 M)) = false := by decide +kernel

theorem x4 : (∀ M < 10, lz (kit 23 8 (canon 4 1 M)) = false) ∧
    ∀ M < 100, lz (kit 23 9 (canon 4 2 M)) = false := by decide +kernel

theorem x5 : ∀ k ∈ [5, 6, 7, 8, 9, 10], ∀ M < 10, lz (kit 28 (2 * k) (canon k 1 M)) = false := by
  decide +kernel

/-- The windows of width `5` reached after `18` steps from `1 0⋯0 M 9⋯9`. -/
def w5 : ℕ → ℕ × ℕ
  | 0 => (15963, 23595)
  | 1 => (15963, 23595)
  | 2 => (15963, 23595)
  | 3 => (49655, 55694)
  | 4 => (91153, 35108)
  | 5 => (44177, 77144)
  | 6 => (44177, 77144)
  | 7 => (44177, 77144)
  | 8 => (44177, 77144)
  | _ => (44177, 77144)

theorem e5_0 : ends 5 (one 5 15963 23595) false (List.replicate 10 5) = true := by
  decide +kernel

theorem e5_1 : ends 5 (one 5 49655 55694) false (List.replicate 10 5) = true := by
  decide +kernel

theorem e5_2 : ends 5 (one 5 91153 35108) false (List.replicate 10 5) = true := by
  decide +kernel

theorem e5_3 : ends 5 (one 5 44177 77144) false (List.replicate 10 5) = true := by
  decide +kernel

theorem r5 : ∀ M < 10, reach 18 5 (w5 M).1 (w5 M).2 (mword 11 true [(M, 0)]) = true := by
  decide +kernel

theorem x5' : ∀ M < 10, cert 18 5 (List.replicate 10 5) false (w5 M).1 (w5 M).2
    (mword 11 true [(M, 0)]) = true := by
  intro M hM
  have h := r5 M hM
  simp only [cert, h, Bool.true_and]
  interval_cases M
  · exact e5_0
  · exact e5_0
  · exact e5_0
  · exact e5_1
  · exact e5_2
  · exact e5_3
  · exact e5_3
  · exact e5_3
  · exact e5_3
  · exact e5_3

theorem x11 : (∀ k ∈ [1, 2, 3, 4, 5, 6, 7, 8, 9], free (S k + 1) (w11 k false) = true) ∧
    cert 20 1 (List.replicate 7 1) false 8 7 (w11 10 true) = true ∧
    free 4 [(0, 0), (1, 0)] = true := by decide +kernel

end Certificates

/-! ## Values of `T` with fewer than `2k + 2` digits -/

theorem exact_unique {e k : ℕ} (h : EndsInExactly (11 * 10 ^ e) k) : k = e := by
  obtain ⟨h1, h2⟩ := h
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · exact h2 (Dvd.dvd.mul_left (pow_dvd_pow 10 hlt) 11)
  · have h3 : 10 ^ (e + 1) ∣ 11 * 10 ^ e := (pow_dvd_pow 10 hgt).trans h1
    rw [pow_succ', Nat.mul_dvd_mul_iff_right (by positivity)] at h3
    omega

/-- If `m` has at most `2k` digits, then `T m` is `10` or `11 * 10 ^ k`. -/
theorem short {k w m : ℕ} (h1 : 10 ^ w ≤ m) (h2 : m < 10 ^ (w + 1))
    (hw : w + 1 ≤ 2 * k) (h : EndsInExactly (T m) k) :
    (T m = 10 ∧ k = 1) ∨ T m = 11 * 10 ^ k := by
  obtain ⟨a, b, c⟩ : ∃ j r, (w = 0 ∨ w = 2 * j + 1 + r) ∧ r < 2 :=
    ⟨(w - 1) / 2, (w - 1) % 2, by omega, by omega⟩
  obtain ⟨hwj, hr⟩ := c
  rcases hwj with rfl | rfl
  · left
    have hT : T m = 2 * m := by
      unfold T; rw [rev_eq h1 h2]; simp only [revW]; omega
    have h10 : 10 ∣ T m := (dvd_pow_self 10 (by omega)).trans h.1
    have hm : T m = 10 := by omega
    refine ⟨hm, ?_⟩
    by_contra hne
    have h3 : 10 ^ 2 ∣ T m := (pow_dvd_pow 10 (by omega)).trans h.1
    rw [hm] at h3; omega
  · right
    have hdvd : 10 ^ (a + 1) ∣ T m := (pow_dvd_pow 10 (by omega)).trans h.1
    obtain ⟨M, hM, hT⟩ := shape (j := a) (r := b) h1
      (by rwa [show 2 * a + 2 + b = 2 * a + 1 + b + 1 by omega]) hdvd
    rcases (by omega : b = 0 ∨ b = 1) with rfl | rfl
    · have hM0 : M = 0 := by simpa using hM
      subst hM0
      have hT' : T m = 11 * 10 ^ (2 * a + 1) := by
        have : 11 * 10 ^ a * 10 ^ (a + 1 + 0) = 11 * 10 ^ (2 * a + 1) := by
          rw [mul_assoc, ← pow_add]; congr 2; omega
        rw [this] at hT
        simp only [revW, add_zero, zero_add, one_mul] at hT
        omega
      rw [hT'] at h ⊢
      rw [exact_unique h]
    · exfalso
      have h3 : 10 ^ (a + 1 + 1) ∣ T m := (pow_dvd_pow 10 (by omega)).trans h.1
      have h4 : 10 ^ (a + 1 + 1) ∣ (M + revW 1 M + 1) * 10 ^ (a + 1) := by
        have h5 : 10 ^ (a + 1 + 1) ∣ T m + 10 ^ (a + 1 + 1) := Dvd.dvd.add h3 dvd_rfl
        rw [hT] at h5
        exact (Nat.dvd_add_right (Dvd.intro_left _ rfl)).1 h5
      rw [pow_succ' 10 (a + 1), Nat.mul_dvd_mul_iff_right (by positivity)] at h4
      simp only [revW, pow_zero, mul_one, add_zero] at h4
      omega

theorem val_w11 (K A k₀ : ℕ) (u : Bool) :
    val K A (w11 k₀ u) = 11 * 10 ^ (k₀ + bif u then K else 0) := by
  have h0 : ev K A (List.replicate k₀ (0, 0) ++ (bif u then [(0, 1)] else [])) =
      List.replicate (k₀ + bif u then K else 0) 0 := by
    cases u <;> simp [ev_append, ev_single, ev, env, List.replicate_append_replicate]
  unfold val w11
  rw [ev_append, h0, Nat.ofDigits_append, ofDigits_zeros', List.length_replicate]
  simp [ev, env, Nat.ofDigits_cons]
  ring

theorem S_large {k : ℕ} (hk : 5 ≤ k) : S k = 26 := by unfold S; split_ifs <;> omega

/-- The exceptional values `11 * 10 ^ k` have no zero up to and including step `S k + 1`. -/
theorem gap_11 {k : ℕ} (hk : 1 ≤ k) :
    ∀ j, 1 ≤ j → j ≤ S k + 1 → ¬ 10 ∣ T^[j] (11 * 10 ^ k) := by
  rcases Nat.lt_or_ge k 10 with h | h
  · have hmem : k ∈ [1, 2, 3, 4, 5, 6, 7, 8, 9] := by
      simp only [List.mem_cons, List.not_mem_nil, or_false]; omega
    have h1 := free_spec (K := 0) (A := 0) (x11.1 k hmem)
    rwa [val_w11] at h1
  · obtain ⟨K, rfl⟩ : ∃ K, k = 10 + K := ⟨k - 10, by omega⟩
    rw [S_large (by omega)]
    intro j h1 h2
    rcases (by omega : j ≤ 26 ∨ j = 27) with h3 | rfl
    · refine gap_26 ⟨110000 * 10 ^ 6 + 0 * 10 ^ 5, mem_init (κ := 5) (by norm_num) (Or.inr ?_), ?_⟩
        j h1 h3
      · norm_num
      · rw [zero_mul, dec_code (by norm_num)]
        have e : 11 * 10 ^ (10 + K) = 110000 * 10 ^ (6 + K) := by
          rw [show 10 + K = 4 + (6 + K) by omega, pow_add 10 4]; ring
        refine ⟨by norm_num, ?_, by norm_num, by norm_num, K, ?_⟩
        · rw [e, pow_add 10 6]
          exact Nat.mod_eq_zero_of_dvd (Dvd.dvd.mul_left (Dvd.intro _ rfl) _)
        · rw [e, Nat.mul_div_cancel _ (by positivity)]
    · have h4 := cert_spec (K := K) (A := 0) x11.2.1
      rw [val_w11] at h4
      intro hd
      exact absurd (h4.1 hd) (by decide)

theorem exists_width {m k : ℕ} (h : EndsInExactly (T m) k) :
    ∃ w, 10 ^ w ≤ m ∧ m < 10 ^ (w + 1) := by
  have hm : m ≠ 0 := by
    rintro rfl
    exact h.2 (by simp [T, rev])
  exact ⟨Nat.log 10 m, Nat.pow_log_le_self 10 hm, Nat.lt_pow_succ_log_self (by norm_num) m⟩

/-- Short numbers have no zero up to and including step `S k + 1`. -/
theorem gap_short {k w m : ℕ} (hk : 1 ≤ k) (h1 : 10 ^ w ≤ m) (h2 : m < 10 ^ (w + 1))
    (hw : w + 1 ≤ 2 * k) (h : EndsInExactly (T m) k) :
    ∀ j, 1 ≤ j → j ≤ S k + 1 → ¬ 10 ∣ T^[j] (T m) := by
  rcases short h1 h2 hw h with ⟨h3, rfl⟩ | h3
  · rw [h3]
    exact free_spec (K := 0) (A := 0) x11.2.2
  · rw [h3]; exact gap_11 hk

/-! ## Main theorems -/

/-- **Dimitrov's gap theorem without the digit-count hypothesis.**  If `T m` ends in exactly
`k ≥ 1` zeros, then none of the next `S k` iterates of reverse-and-add ends in `0`, where
`S = 3, 8, 13, 21` for `k = 1, 2, 3, 4` and `S k = 26` for all `k ≥ 5`. -/
theorem gap {m k : ℕ} (hk : 1 ≤ k) (h : EndsInExactly (T m) k) :
    ∀ j, 1 ≤ j → j ≤ S k → ¬ 10 ∣ T^[j] (T m) := by
  obtain ⟨w, h1, h2⟩ := exists_width h
  rcases Nat.lt_or_ge (2 * k) (w + 1) with hw | hw
  · obtain ⟨r, rfl⟩ : ∃ r, w = 2 * k - 1 + r := ⟨w - (2 * k - 1), by omega⟩
    exact gap_long hk (by omega) h1 (by rwa [show 2 * k + r = 2 * k - 1 + r + 1 by omega]) h.1
  · exact fun j hj hj' => gap_short hk h1 h2 hw h j hj (by omega)

theorem val_mid7 (K A a : ℕ) (u : Bool) : val K A (mid7 a u) = 7 ∧
    (ev K A (mid7 a u)).length = a + (bif u then A else 0) + 1 := by
  have h0 : ev K A (mid7 a u) = 7 :: List.replicate (a + bif u then A else 0) 0 := by
    cases u <;> simp [mid7, ev_append, ev_single, ev, env, List.replicate_append_replicate]
  unfold val
  rw [h0, Nat.ofDigits_cons, ofDigits_zeros']
  simp

/-- **The explicit family.**  For every `k ≥ 5` and `a ≥ 1` the number
`m = 10 ^ (2k + a) + 8 * 10 ^ k - 1` attains the gap, and `T m` has `2k + a + 2` digits. -/
theorem family {k a : ℕ} (hk : 5 ≤ k) (ha : 1 ≤ a) :
    Attains k (2 * k + a + 2) (10 ^ (2 * k + a) + 8 * 10 ^ k - 1) := by
  obtain ⟨K, rfl⟩ : ∃ K, k = 5 + K := ⟨k - 5, by omega⟩
  have hcan : 10 ^ (2 * (5 + K) + a) + 8 * 10 ^ (5 + K) - 1 = canon (5 + K) (a + 1) 7 := by
    have hP : 0 < 10 ^ (5 + K) := by positivity
    have e : 10 ^ (2 * (5 + K) + a) = 10 ^ (5 + K - 1) * 10 ^ (a + 1) * 10 ^ (5 + K) := by
      rw [← pow_add, ← pow_add]; congr 1; omega
    unfold canon
    rw [e, add_mul]; omega
  rw [hcan]
  have hS := S_large hk
  rcases Nat.lt_or_ge a 7 with h | h
  · have hmem : a ∈ [1, 2, 3, 4, 5, 6] := by
      simp only [List.mem_cons, List.not_mem_nil, or_false]; omega
    obtain ⟨e1, e2⟩ := val_mid7 K 0 a false
    have hv := val_mword (K := K) (A := 0) (k₀ := 5) (by norm_num) true _ e2 e1
    simp only [Bool.cond_true, Bool.cond_false, add_zero] at hv
    rw [← hv]
    exact attains_of (c5_info.1 a hmem) (c5_cert (c5_reach.1 a hmem)) (by simp [len])
      (by simp only [len]; ring) (by rw [hS]; rfl)
  · obtain ⟨A, rfl⟩ : ∃ A, a = 7 + A := ⟨a - 7, by omega⟩
    obtain ⟨e1, e2⟩ := val_mid7 K A 7 true
    have hv := val_mword (K := K) (A := A) (k₀ := 5) (by norm_num) true _ e2 e1
    simp only [Bool.cond_true] at hv
    rw [← hv]
    exact attains_of c5_info.2 (c5_cert c5_reach.2) (by simp [len])
      (by simp only [len]; ring) (by rw [hS]; rfl)

/-- For `k = 1, 2, 3, 4` too, the gap is attained for every number of digits from `D₀ k` on. -/
theorem attained_small {k D : ℕ} (hk : 1 ≤ k) (hk4 : k ≤ 4) (hD : D₀ k ≤ D) :
    ∃ m, Attains k D m := by
  rcases (by omega : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4) with rfl | rfl | rfl | rfl
  · change 4 ≤ D at hD
    rcases (by omega : D = 4 ∨ 5 ≤ D) with rfl | h
    · exact ⟨_, attains_of (K := 0) (A := 0) c1.1.1 c1.1.2 rfl rfl rfl⟩
    · exact ⟨_, attains_of (K := 0) (A := D - 5) c1.2.1 c1.2.2 (by simp [len])
        (by simp only [len]; omega) rfl⟩
  · change 8 ≤ D at hD
    rcases (by omega : D = 8 ∨ 9 ≤ D) with rfl | h
    · exact ⟨_, attains_of (K := 0) (A := 0) c2.1.1 c2.1.2 rfl rfl rfl⟩
    · exact ⟨_, attains_of (K := 0) (A := D - 9) c2.2.1 c2.2.2 (by simp [len])
        (by simp only [len]; omega) rfl⟩
  · change 8 ≤ D at hD
    rcases (by omega : D = 8 ∨ 9 ≤ D) with rfl | h
    · exact ⟨_, attains_of (K := 0) (A := 0) c3.1.1 c3.1.2 rfl rfl rfl⟩
    · exact ⟨_, attains_of (K := 0) (A := D - 9) c3.2.1 c3.2.2 (by simp [len])
        (by simp only [len]; omega) rfl⟩
  · change 12 ≤ D at hD
    rcases (by omega : D = 12 ∨ D = 13 ∨ 14 ≤ D) with rfl | rfl | h
    · exact ⟨_, attains_of (K := 0) (A := 0) c4.1.1 c4.1.2 rfl rfl rfl⟩
    · exact ⟨_, attains_of (K := 0) (A := 0) c4.2.1.1 c4.2.1.2 rfl rfl rfl⟩
    · exact ⟨_, attains_of (K := 0) (A := D - 14) c4.2.2.1 c4.2.2.2 (by simp [len])
        (by simp only [len]; omega) rfl⟩

/-- With one or two middle digits and `2` or `4` zeros the gap is not attained. -/
theorem not_attained_24 {r M : ℕ} (hr : r = 1 ∨ r = 2) (hM : M < 10 ^ r) :
    ¬ 10 ∣ T^[10] (canon 2 r M) ∧ ¬ 10 ∣ T^[23] (canon 4 r M) := by
  rcases hr with rfl | rfl
  · exact ⟨kit_canon (by norm_num) hM (x2.1 M (by simpa using hM)),
      kit_canon (by norm_num) hM (x4.1 M (by simpa using hM))⟩
  · exact ⟨kit_canon (by norm_num) hM (x2.2 M (by simpa using hM)),
      kit_canon (by norm_num) hM (x4.2 M (by simpa using hM))⟩

/-- With one middle digit and `k ≥ 5` zeros the gap is not attained. -/
theorem not_attained_5 {k M : ℕ} (hk : 5 ≤ k) (hM : M < 10) : ¬ 10 ∣ T^[28] (canon k 1 M) := by
  rcases Nat.lt_or_ge k 11 with h | h
  · have hmem : k ∈ [5, 6, 7, 8, 9, 10] := by
      simp only [List.mem_cons, List.not_mem_nil, or_false]; omega
    exact kit_canon (by omega) (by simpa using hM)
      (by rw [show 2 * k + 1 - 1 = 2 * k by omega]; exact x5 k hmem M hM)
  · obtain ⟨K, rfl⟩ : ∃ K, k = 11 + K := ⟨k - 11, by omega⟩
    have hv := val_mword (K := K) (A := 0) (k₀ := 11) (r := 1) (M := M) (by norm_num) true [(M, 0)]
      (by simp [ev, env]) (by simp [val, ev, env])
    simp only [Bool.cond_true] at hv
    have h4 := cert_spec (K := K) (A := 0) (x5' M hM)
    rw [hv] at h4
    intro hd
    exact absurd (h4.1 hd) (by decide)

/-- **The digit counts for which the bound is attained.**  For `k ≥ 1`, the bound `S k` is attained by some
`T m` with exactly `D` digits and exactly `k` trailing zeros if and only if `D ≥ D₀ k`, where
`D₀ = 4, 8, 8, 12` for `k = 1, 2, 3, 4` and `D₀ k = 2k + 3` for `k ≥ 5`. -/
theorem attained_iff {k D : ℕ} (hk : 1 ≤ k) : (∃ m, Attains k D m) ↔ D₀ k ≤ D := by
  constructor
  · rintro ⟨m, rfl, h, h10⟩
    obtain ⟨w, h1, h2⟩ := exists_width h
    rcases Nat.lt_or_ge (2 * k) (w + 1) with hw | hw
    swap
    · exact absurd h10 (gap_short hk h1 h2 hw h _ (by omega) le_rfl)
    obtain ⟨r, rfl⟩ : ∃ r, w = 2 * k - 1 + r := ⟨w - (2 * k - 1), by omega⟩
    have h2' : m < 10 ^ (2 * k + r) := by rwa [show 2 * k + r = 2 * k - 1 + r + 1 by omega]
    rw [numDigits_T hk h1 h2' h.1]
    obtain ⟨M, hM, hT⟩ := T_eq_canon hk h1 h2' h.1
    rw [hT, ← Function.iterate_succ_apply] at h10
    by_contra hcon
    rcases (by omega : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ 5 ≤ k) with rfl | rfl | rfl | rfl | hk5
    · change ¬ 4 ≤ _ at hcon; omega
    · change ¬ 8 ≤ _ at hcon
      rw [show S 2 = 8 from rfl] at h10
      exact (not_attained_24 (by omega) hM).1 h10
    · change ¬ 8 ≤ _ at hcon; omega
    · change ¬ 12 ≤ _ at hcon
      rw [show S 4 = 21 from rfl] at h10
      exact (not_attained_24 (by omega) hM).2 h10
    · have hD : D₀ k = 2 * k + 3 := by unfold D₀; split_ifs <;> omega
      rw [hD] at hcon
      obtain rfl : r = 1 := by omega
      rw [S_large hk5] at h10
      exact not_attained_5 hk5 (by simpa using hM) h10
  · intro hD
    rcases Nat.lt_or_ge k 5 with h | h
    · exact attained_small hk (by omega) hD
    · have hD' : D₀ k = 2 * k + 3 := by unfold D₀; split_ifs <;> omega
      rw [hD'] at hD
      obtain ⟨a, rfl⟩ : ∃ a, D = 2 * k + a + 2 := ⟨D - 2 * k - 2, by omega⟩
      exact ⟨_, family h (by omega)⟩

/-- **Dimitrov's gap theorem as stated in MO 519961**, with the hypothesis that `T m` has at least
`2k + 2` digits. The hypothesis is not used, since `gap` does not need it. -/
theorem gap_source {m k : ℕ} (hk : 1 ≤ k) (h : EndsInExactly (T m) k)
    (_ : 2 * k + 2 ≤ numDigits (T m)) :
    ∀ j, 1 ≤ j → j ≤ S k → ¬ 10 ∣ T^[j] (T m) := gap hk h

/-- **Question 3 of MO 519961: yes.**  For every `k ≥ 5` the bound `26` is sharp under the hypothesis
of the question. Given any `N`, some `T m` with at least `N` and at least `2k + 2` digits ends in
exactly `k` zeros, the next `26` iterates do not end in `0`, and the `27`th does. -/
theorem question_three {k : ℕ} (hk : 5 ≤ k) (N : ℕ) :
    ∃ m, N ≤ numDigits (T m) ∧ 2 * k + 2 ≤ numDigits (T m) ∧ EndsInExactly (T m) k ∧
      (∀ j, 1 ≤ j → j ≤ 26 → ¬ 10 ∣ T^[j] (T m)) ∧ 10 ∣ T^[27] (T m) := by
  obtain ⟨h1, h2, h3⟩ := family (k := k) (a := N + 1) hk (by omega)
  have hS := S_large hk
  rw [hS] at h3
  exact ⟨_, by omega, by omega, h2, fun j a b => gap (by omega) h2 j a (by omega), h3⟩

/-- For every `k ≥ 1` the number `S k + 1` is the least possible waiting time for the next trailing
zero: it is attained, and nothing smaller is. -/
theorem sharp {k : ℕ} (hk : 1 ≤ k) :
    IsLeast {j | 1 ≤ j ∧ ∃ m, EndsInExactly (T m) k ∧ 10 ∣ T^[j] (T m)} (S k + 1) := by
  constructor
  · obtain ⟨m, -, h, h10⟩ := (attained_iff (D := D₀ k) hk).2 le_rfl
    exact ⟨by omega, m, h, h10⟩
  · rintro j ⟨hj, m, h, h10⟩
    by_contra hlt
    exact gap hk h j hj (by omega) h10

/-! ## The eight waiting times

For `k ≥ 28`, `eight_waiting_times` classifies the first return times that occur and
`zero_returns` proves existence for each eligible input. The proof uses two exact
statements about carries in addition to the windows. -/

/-- `T^[j] x` is the first iterate after `x` that ends in `0`. -/
def FirstZero (x j : ℕ) : Prop := 1 ≤ j ∧ 10 ∣ T^[j] x ∧ ∀ i, 1 ≤ i → i < j → ¬ 10 ∣ T^[i] x

theorem FirstZero.succ {x j : ℕ} (h0 : ¬ 10 ∣ T x) (h : FirstZero (T x) j) :
    FirstZero x (j + 1) := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨by omega, by rwa [Function.iterate_succ_apply], fun i hi hij => ?_⟩
  obtain ⟨i, rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
  rw [Function.iterate_succ_apply]
  rcases Nat.eq_zero_or_pos i with rfl | hp
  · exact h0
  · exact h3 i hp (by omega)

theorem match_form {x w p q : ℕ} (h : Match x w (p, q)) :
    q < 10 ^ w ∧ ∃ r M, M < 10 ^ r ∧ x = (p * 10 ^ r + M) * 10 ^ w + q := by
  obtain ⟨hw, hq, hp1, hp2, r, hr⟩ := h
  simp only at hq hr
  refine ⟨by rw [← hq]; exact Nat.mod_lt _ (by positivity), r, x / 10 ^ w % 10 ^ r,
    Nat.mod_lt _ (by positivity), ?_⟩
  have hx1 : x / 10 ^ w = p * 10 ^ r + x / 10 ^ w % 10 ^ r := by
    rw [← hr, pow_add 10 w r, ← Nat.div_div_eq_div_mul]
    exact (Nat.div_add_mod' _ _).symm
  rw [← hx1, ← hq]; exact (Nat.div_add_mod' _ _).symm

/-- The window after one step when the carry `c` from below is known. -/
def nx (w c : ℕ) (s : ℕ × ℕ) : ℕ × ℕ :=
  (top w (s.1 + revW w s.2 + c), (s.2 + revW w s.1) % 10 ^ w)

theorem match_carry {x w r p q M c : ℕ} (hw : 1 ≤ w) (hp1 : 10 ^ (w - 1) ≤ p) (hp2 : p < 10 ^ w)
    (hq : q < 10 ^ w) (hM : M < 10 ^ r) (hx : x = (p * 10 ^ r + M) * 10 ^ w + q)
    (hc : ((M + revW r M) * 10 ^ w + (q + revW w p)) / 10 ^ (w + r) = c) :
    c ≤ 1 ∧ Match (T x) w (nx w c (p, q)) := by
  obtain ⟨v, rfl⟩ : ∃ v, w = v + 1 := ⟨w - 1, by omega⟩
  rw [Nat.add_sub_cancel] at hp1
  have hWv : 10 ^ (v + 1) = 10 ^ v * 10 := pow_succ 10 v
  have hTx := T_blocks hp1 hp2 hq hM
  rw [← hx] at hTx
  have hP : 0 < 10 ^ (v + 1 + r) := by positivity
  have h1 := revW_lt r M
  have h2 := revW_lt (v + 1) p
  have h4 := revW_lt (v + 1) q
  set t := p + revW (v + 1) q with ht
  set low := (M + revW r M) * 10 ^ (v + 1) + (q + revW (v + 1) p) with hlow
  have hlow2 : low < 2 * 10 ^ (v + 1 + r) := by
    have h3 : (M + revW r M + 2) * 10 ^ (v + 1) ≤ (2 * 10 ^ r) * 10 ^ (v + 1) :=
      Nat.mul_le_mul_right _ (by omega)
    rw [pow_add]; nlinarith
  have hc1 : c < 2 := by rw [← hc]; exact Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hlow2)
  have hmod : T x % 10 ^ (v + 1) = (q + revW (v + 1) p) % 10 ^ (v + 1) := by
    rw [hTx, hlow, show t * 10 ^ (v + 1 + r) + ((M + revW r M) * 10 ^ (v + 1)
        + (q + revW (v + 1) p)) = (q + revW (v + 1) p) + (t * 10 ^ r + (M + revW r M)) * 10 ^ (v + 1)
        by rw [pow_add 10 (v + 1) r]; ring, Nat.add_mul_mod_self_right]
  have hdiv : T x / 10 ^ (v + 1 + r) = t + c := by
    rw [hTx, add_comm, Nat.add_mul_div_right _ _ hP, add_comm, hc]
  refine ⟨by omega, by omega, hmod, ?_, ?_, ?_⟩
  · simp only [nx, Nat.add_sub_cancel, top]
    split <;> omega
  · simp only [nx, top]
    split <;> omega
  · simp only [nx, top]
    split
    · refine ⟨r + 1, ?_⟩
      rw [← add_assoc, pow_succ, ← Nat.div_div_eq_div_mul, hdiv]
    · exact ⟨r, hdiv⟩

theorem step01 {x w : ℕ} {s : ℕ × ℕ} (h : Match x w s) :
    Match (T x) w (nx w 0 s) ∨ Match (T x) w (nx w 1 s) := by
  obtain ⟨hw, -, hp1, hp2, -⟩ := id h
  obtain ⟨hq, r, M, hM, hx⟩ := match_form (p := s.1) (q := s.2) h
  obtain ⟨h1, h2⟩ := match_carry hw hp1 hp2 hq hM hx rfl
  generalize ((M + revW r M) * 10 ^ w + (s.2 + revW w s.1)) / 10 ^ (w + r) = c at h1 h2
  rcases (by omega : c = 0 ∨ c = 1) with rfl | rfl
  · exact Or.inl h2
  · exact Or.inr h2

theorem revW_one {a : ℕ} (h : a < 10) : revW 1 a = a := by simp only [revW]; omega

theorem revW_top (r a y : ℕ) (ha : a < 10) (hy : y < 10 ^ r) :
    revW (r + 1) (a * 10 ^ r + y) = 10 * revW r y + a := by
  rw [revW_append r 1 a y hy, revW_one ha]; ring

theorem revW_peel {r a b M : ℕ} (ha : a < 10) (hb : b < 10) (hM : M < 10 ^ r) :
    revW (r + 2) (a * 10 ^ (r + 1) + 10 * M + b) = b * 10 ^ (r + 1) + 10 * revW r M + a := by
  have e : a * 10 ^ (r + 1) + 10 * M + b = 10 * (a * 10 ^ r + M) + b := by ring
  change (a * 10 ^ (r + 1) + 10 * M + b) % 10 * 10 ^ (r + 1)
    + revW (r + 1) ((a * 10 ^ (r + 1) + 10 * M + b) / 10) = _
  rw [e, show (10 * (a * 10 ^ r + M) + b) % 10 = b by omega,
    show (10 * (a * 10 ^ r + M) + b) / 10 = a * 10 ^ r + M by omega, revW_top _ _ _ ha hM]
  ring

theorem peel {r M : ℕ} (h : M < 10 ^ (r + 2)) : ∃ a b M', a < 10 ∧ b < 10 ∧ M' < 10 ^ r ∧
    M = a * 10 ^ (r + 1) + 10 * M' + b := by
  have hs : (10 : ℕ) ^ (r + 2) = 10 * 10 ^ (r + 1) := by ring
  have hs' : (10 : ℕ) ^ (r + 1) = 10 * 10 ^ r := by ring
  refine ⟨M / 10 / 10 ^ r, M % 10, M / 10 % 10 ^ r, ?_, Nat.mod_lt _ (by norm_num),
    Nat.mod_lt _ (by positivity), ?_⟩
  · rw [Nat.div_lt_iff_lt_mul (by positivity)]; omega
  · have h1 := Nat.div_add_mod' (M / 10) (10 ^ r)
    have h2 : M / 10 / 10 ^ r * 10 ^ (r + 1) = 10 * (M / 10 / 10 ^ r * 10 ^ r) := by
      rw [hs']; ring
    omega

/-- First carry fact: a middle sum `y = M + rev M + 1` that did not overflow must overflow at the
next, shifted, step. -/
theorem carry_forced : ∀ (r M : ℕ), M < 10 ^ r → M + revW r M + 1 < 10 ^ r →
    10 ^ r ≤ (M + revW r M + 1) + 10 * revW r (M + revW r M + 1) + 9
  | 0, M, h, h' => by simp at h; subst h; simp [revW] at h'
  | 1, M, h, h' => by
    rw [revW_one (by simpa using h)] at h' ⊢
    rw [revW_one (by simpa using h')]; omega
  | r + 2, M, h, h' => by
    obtain ⟨a, b, N, ha, hb, hN, rfl⟩ := peel h
    rw [revW_peel ha hb hN] at h' ⊢
    have hs : (10 : ℕ) ^ (r + 2) = 10 * 10 ^ (r + 1) := by ring
    have hs' : (10 : ℕ) ^ (r + 1) = 10 * 10 ^ r := by ring
    have hR : 0 < 10 ^ r := by positivity
    have e : a * 10 ^ (r + 1) + b * 10 ^ (r + 1) = (a + b) * 10 ^ (r + 1) := by ring
    have h9 : a + b ≤ 9 := by
      by_contra hcon
      have : 10 * 10 ^ (r + 1) ≤ (a + b) * 10 ^ (r + 1) := Nat.mul_le_mul_right _ (by omega)
      omega
    rcases (by omega : a + b ≤ 8 ∨ a + b = 9) with h8 | h8
    · set y := a * 10 ^ (r + 1) + 10 * N + b + (b * 10 ^ (r + 1) + 10 * revW r N + a) + 1 with hy
      have hlast : y % 10 = a + b + 1 := by
        have : y = 10 * (a * 10 ^ r + N + b * 10 ^ r + revW r N) + (a + b + 1) := by
          rw [hy, hs']; ring
        omega
      have : revW (r + 2) y = y % 10 * 10 ^ (r + 1) + revW (r + 1) (y / 10) := rfl
      have h1 : 1 * 10 ^ (r + 1) ≤ y % 10 * 10 ^ (r + 1) := Nat.mul_le_mul_right _ (by omega)
      omega
    · have e2 : (a + b) * 10 ^ (r + 1) = 9 * 10 ^ (r + 1) := by rw [h8]
      have hlt : N + revW r N + 1 < 10 ^ r := by omega
      have ih := carry_forced r N hN hlt
      have ey : a * 10 ^ (r + 1) + 10 * N + b + (b * 10 ^ (r + 1) + 10 * revW r N + a) + 1 =
          9 * 10 ^ (r + 1) + 10 * (N + revW r N + 1) + 0 := by omega
      rw [ey, revW_peel (by norm_num) (by norm_num) hlt]
      omega

/-- Second carry fact: after a middle sum `N + rev N` has overflowed, the next, shifted, step has
no overflow. -/
theorem carry_blocked : ∀ (r N : ℕ), N < 10 ^ r → 10 ^ r ≤ N + revW r N →
    (N + revW r N - 10 ^ r) + 10 * revW r (N + revW r N - 10 ^ r) + 1 < 10 ^ (r + 1)
  | 0, N, h, h' => by simp at h; subst h; simp [revW] at h'
  | 1, N, h, h' => by
    have hN : N < 10 := by simpa using h
    rw [revW_one hN] at h' ⊢
    rw [revW_one (by omega)]; omega
  | r + 2, N, h, h' => by
    have hrev := revW_lt (r + 2) N
    have hlt : N + revW (r + 2) N - 10 ^ (r + 2) < 10 ^ (r + 2) := by omega
    obtain ⟨a, b, M, ha, hb, hM, rfl⟩ := peel h
    rw [revW_peel ha hb hM] at h' hlt ⊢
    have hs : (10 : ℕ) ^ (r + 2) = 10 * 10 ^ (r + 1) := by ring
    have hs' : (10 : ℕ) ^ (r + 1) = 10 * 10 ^ r := by ring
    have hs3 : (10 : ℕ) ^ (r + 2 + 1) = 100 * 10 ^ (r + 1) := by ring
    have hR : 0 < 10 ^ r := by positivity
    have hM2 := revW_lt r M
    have e : a * 10 ^ (r + 1) + b * 10 ^ (r + 1) = (a + b) * 10 ^ (r + 1) := by ring
    have h9 : 9 ≤ a + b := by
      by_contra hcon
      have : (a + b) * 10 ^ (r + 1) ≤ 8 * 10 ^ (r + 1) := Nat.mul_le_mul_right _ (by omega)
      omega
    rcases (by omega : a + b = 9 ∨ 10 ≤ a + b) with h8 | h8
    · have e2 : (a + b) * 10 ^ (r + 1) = 9 * 10 ^ (r + 1) := by rw [h8]
      have hge : 10 ^ r ≤ M + revW r M := by omega
      have ih := carry_blocked r M hM hge
      have ey : a * 10 ^ (r + 1) + 10 * M + b + (b * 10 ^ (r + 1) + 10 * revW r M + a)
          - 10 ^ (r + 2) = 0 * 10 ^ (r + 1) + 10 * (M + revW r M - 10 ^ r) + 9 := by omega
      rw [ey, revW_peel (by norm_num) (by norm_num) (by omega)]
      omega
    · set z := a * 10 ^ (r + 1) + 10 * M + b + (b * 10 ^ (r + 1) + 10 * revW r M + a)
        - 10 ^ (r + 2) with hz
      have hlast : z % 10 = a + b - 10 := by
        have : a * 10 ^ (r + 1) + 10 * M + b + (b * 10 ^ (r + 1) + 10 * revW r M + a) =
            10 * (a * 10 ^ r + M + b * 10 ^ r + revW r M) + (a + b) := by rw [hs']; ring
        omega
      have e3 : revW (r + 2) z = z % 10 * 10 ^ (r + 1) + revW (r + 1) (z / 10) := rfl
      have h1 : z % 10 * 10 ^ (r + 1) ≤ 8 * 10 ^ (r + 1) := Nat.mul_le_mul_right _ (by omega)
      have h2 := revW_lt (r + 1) (z / 10)
      omega

/-- After an overflow with last known digit `9` and carry `0`, the next carry is `1`. -/
theorem stepA {x w : ℕ} {s : ℕ × ℕ} (h : Match x w s) (h1 : 10 ^ w ≤ s.1 + revW w s.2)
    (h2 : (s.1 + revW w s.2) % 10 = 9) (h3 : 10 ^ w ≤ s.2 + revW w s.1) :
    Match (T x) w (nx w 1 s) ∨
      (Match (T x) w (nx w 0 s) ∧ Match (T (T x)) w (nx w 1 (nx w 0 s))) := by
  obtain ⟨p, q⟩ := s
  simp only at h1 h2 h3
  obtain ⟨hw, -, hp1, hp2, -⟩ := id h
  obtain ⟨hq, r, M, hM, hx⟩ := match_form h
  simp only at hp1 hp2
  have hrp := revW_lt w p
  have hrq := revW_lt w q
  obtain ⟨hc1, hm⟩ := match_carry hw hp1 hp2 hq hM hx rfl
  set y := M + revW r M + 1 with hy
  set Q := q + revW w p - 10 ^ w with hQ
  have hQlt : Q < 10 ^ w := by omega
  have hlow : (M + revW r M) * 10 ^ w + (q + revW w p) = y * 10 ^ w + Q := by
    rw [hy, add_mul _ 1, one_mul]; omega
  have hWR : (10 : ℕ) ^ (w + r) = 10 ^ r * 10 ^ w := by rw [pow_add]; ring
  rw [hlow] at hc1 hm
  rcases Nat.lt_or_ge y (10 ^ r) with hlt | hge
  · right
    have hc0 : (y * 10 ^ w + Q) / 10 ^ (w + r) = 0 := by
      refine Nat.div_eq_of_lt ?_
      have : (y + 1) * 10 ^ w ≤ 10 ^ r * 10 ^ w := Nat.mul_le_mul_right _ hlt
      rw [hWR]; nlinarith
    rw [hc0] at hm
    refine ⟨hm, ?_⟩
    set t := p + revW w q with ht
    have hn0 : nx w 0 (p, q) = (t / 10, Q) := by
      simp only [nx, top, add_zero]
      rw [ite_eq_left h1]
      congr 1
      rw [show q + revW w p = Q + 10 ^ w by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hQlt]
    obtain ⟨v, hv⟩ : ∃ v, w = v + 1 := ⟨w - 1, by omega⟩
    have hWv : 10 ^ w = 10 ^ (w - 1) * 10 := by rw [← pow_succ]; congr 1; omega
    have hT := T_blocks (v := v) (r := r) (p := p) (q := q) (mid := M)
      (by rwa [show v = w - 1 by omega]) (by rwa [← hv]) (by rwa [← hv]) hM
    rw [← hv, ← hx, hlow, ← ht] at hT
    have hform : T x = (t / 10 * 10 ^ (r + 1) + (9 * 10 ^ r + y)) * 10 ^ w + Q := by
      rw [hT, hWR]
      have : t = 10 * (t / 10) + 9 := by omega
      conv_lhs => rw [this]
      ring
    have hmid : 9 * 10 ^ r + y < 10 ^ (r + 1) := by rw [pow_succ]; omega
    have hcf := carry_forced r M hM hlt
    obtain ⟨hc2, hm2⟩ := match_carry (x := T x) hw (p := t / 10) (by omega) (by omega) hQlt hmid
      hform rfl
    rw [hn0]
    have : ((9 * 10 ^ r + y + revW (r + 1) (9 * 10 ^ r + y)) * 10 ^ w + (Q + revW w (t / 10))) /
        10 ^ (w + (r + 1)) = 1 := by
      have h8 : 10 ^ r ≤ y + 10 * revW r y + 9 := hcf
      refine le_antisymm hc2 ((Nat.one_le_div_iff (by positivity)).2 ?_)
      rw [revW_top r 9 y (by norm_num) hlt]
      have h5 : 10 ^ (r + 1) * 10 ^ w ≤ (9 * 10 ^ r + y + (10 * revW r y + 9)) * 10 ^ w :=
        Nat.mul_le_mul_right _ (by rw [pow_succ]; omega)
      have h6 : (10 : ℕ) ^ (w + (r + 1)) = 10 ^ (r + 1) * 10 ^ w := by rw [pow_add]; ring
      omega
    rwa [this] at hm2
  · left
    have : (y * 10 ^ w + Q) / 10 ^ (w + r) = 1 := by
      refine le_antisymm hc1 ((Nat.one_le_div_iff (by positivity)).2 ?_)
      have : 10 ^ r * 10 ^ w ≤ y * 10 ^ w := Nat.mul_le_mul_right _ hge
      omega
    rwa [this] at hm

/-- After an overflow whose last known digits are `9⋯9` turned into `0⋯0` by the carry `1`, the
next carry is `0`. -/
theorem stepC {x w : ℕ} {s : ℕ × ℕ} (h : Match x w s) (h1 : 10 ^ w ≤ s.1 + revW w s.2)
    (h2 : (s.1 + revW w s.2) % 10 = 9) (h3 : s.2 + revW w s.1 < 10 ^ w) :
    Match (T x) w (nx w 0 s) ∨
      (Match (T x) w (nx w 1 s) ∧ Match (T (T x)) w (nx w 0 (nx w 1 s))) := by
  obtain ⟨p, q⟩ := s
  simp only at h1 h2 h3
  obtain ⟨hw, -, hp1, hp2, -⟩ := id h
  obtain ⟨hq, r, M, hM, hx⟩ := match_form h
  simp only at hp1 hp2
  have hrq := revW_lt w q
  have hrM := revW_lt r M
  obtain ⟨hc1, hm⟩ := match_carry hw hp1 hp2 hq hM hx rfl
  set y := M + revW r M with hy
  set Q := q + revW w p with hQ
  have hWR : (10 : ℕ) ^ (w + r) = 10 ^ r * 10 ^ w := by rw [pow_add]; ring
  rcases Nat.lt_or_ge y (10 ^ r) with hlt | hge
  · left
    have hc0 : (y * 10 ^ w + Q) / 10 ^ (w + r) = 0 := by
      refine Nat.div_eq_of_lt ?_
      have : (y + 1) * 10 ^ w ≤ 10 ^ r * 10 ^ w := Nat.mul_le_mul_right _ hlt
      rw [hWR]; nlinarith
    rwa [hc0] at hm
  · right
    have hc1' : (y * 10 ^ w + Q) / 10 ^ (w + r) = 1 := by
      refine le_antisymm hc1 ((Nat.one_le_div_iff (by positivity)).2 ?_)
      have : 10 ^ r * 10 ^ w ≤ y * 10 ^ w := Nat.mul_le_mul_right _ hge
      omega
    rw [hc1'] at hm
    refine ⟨hm, ?_⟩
    set t := p + revW w q with ht
    have hn1 : nx w 1 (p, q) = ((t + 1) / 10, Q) := by
      simp only [nx, top]
      rw [ite_eq_left (by omega), Nat.mod_eq_of_lt h3]
    obtain ⟨v, hv⟩ : ∃ v, w = v + 1 := ⟨w - 1, by omega⟩
    have hWv : 10 ^ w = 10 ^ (w - 1) * 10 := by rw [← pow_succ]; congr 1; omega
    have hT := T_blocks (v := v) (r := r) (p := p) (q := q) (mid := M)
      (by rwa [show v = w - 1 by omega]) (by rwa [← hv]) (by rwa [← hv]) hM
    rw [← hv, ← hx, ← ht, ← hy, ← hQ] at hT
    obtain ⟨z, hz⟩ : ∃ z, y = 10 ^ r + z := ⟨y - 10 ^ r, by omega⟩
    have hzlt : z < 10 ^ r := by omega
    have hform : T x = ((t + 1) / 10 * 10 ^ (r + 1) + (0 * 10 ^ r + z)) * 10 ^ w + Q := by
      rw [hT, hWR, hz]
      have : t + 1 = 10 * ((t + 1) / 10) := by omega
      have e : t * (10 ^ r * 10 ^ w) + ((10 ^ r + z) * 10 ^ w + Q) =
        (t + 1) * (10 ^ r * 10 ^ w) + z * 10 ^ w + Q := by ring
      rw [e]
      conv_lhs => rw [this]
      ring
    have hmid : 0 * 10 ^ r + z < 10 ^ (r + 1) := by rw [pow_succ]; omega
    have hcb := carry_blocked r M hM hge
    rw [← hy, hz, Nat.add_sub_cancel_left] at hcb
    obtain ⟨-, hm2⟩ := match_carry (x := T x) hw (p := (t + 1) / 10) (by omega) (by omega) h3 hmid
      hform rfl
    rw [hn1]
    have hrp := revW_lt w ((t + 1) / 10)
    have : ((0 * 10 ^ r + z + revW (r + 1) (0 * 10 ^ r + z)) * 10 ^ w +
        (Q + revW w ((t + 1) / 10))) / 10 ^ (w + (r + 1)) = 0 := by
      refine Nat.div_eq_of_lt ?_
      rw [revW_top r 0 z (by norm_num) hzlt]
      have h5 : (0 * 10 ^ r + z + (10 * revW r z + 0) + 2) * 10 ^ w ≤ 10 ^ (r + 1) * 10 ^ w :=
        Nat.mul_le_mul_right _ (by omega)
      have h6 : (10 : ℕ) ^ (w + (r + 1)) = 10 ^ (r + 1) * 10 ^ w := by rw [pow_add]; ring
      have h7 : (0 * 10 ^ r + z + (10 * revW r z + 0) + 2) * 10 ^ w =
        (0 * 10 ^ r + z + (10 * revW r z + 0)) * 10 ^ w + 2 * 10 ^ w := by ring
      omega
    rwa [this] at hm2

/-- **The first step.**  If `T m` ends in exactly `k` zeros and `m` has at least `2k + 1` digits,
then `T (T m)` begins with `110⋯0` and ends with `0⋯011` (seen through a window of width `V < k`) or
ends with `9⋯901` (seen through a window of width `W ≤ k`). -/
theorem start {V W k r m : ℕ} (hV : 2 ≤ V) (hVk : V < k) (hW : 2 ≤ W) (hk : W ≤ k)
    (hr : 1 ≤ r) (h1 : 10 ^ (2 * k - 1 + r) ≤ m) (h2 : m < 10 ^ (2 * k + r)) (h : EndsInExactly (T m) k) :
    Match (T (T m)) V (11 * 10 ^ (V - 2), 11) ∨
      Match (T (T m)) W (11 * 10 ^ (W - 2), 10 ^ W - 99) := by
  obtain ⟨i, rfl⟩ : ∃ i, k = i + 2 := ⟨k - 2, by omega⟩
  rw [show 2 * (i + 2) - 1 + r = 2 * (i + 1) + 1 + r by omega] at h1
  rw [show 2 * (i + 2) + r = 2 * (i + 1) + 2 + r by omega] at h2
  obtain ⟨M, hM, hT⟩ := shape h1 h2 h.1
  obtain ⟨hd, hnd⟩ := h
  have hrev := revW_lt r M
  set x := T m with hx
  set S := M + revW r M + 1 with hS
  have hI : 0 < 10 ^ i := by positivity
  have hR : 0 < 10 ^ r := by positivity
  have hK : (10 : ℕ) ^ (i + 2) = 100 * 10 ^ i := by ring
  have hr1 : (10 : ℕ) ^ (r + 1) = 10 * 10 ^ r := by ring
  have hxe : x + 10 ^ r * 10 ^ (i + 2) =
      ((11 * 10 ^ i) * 10 ^ (r + 1) + S) * 10 ^ (i + 2) := by
    rw [show i + 1 + 1 = i + 2 by omega, pow_add 10 (i + 2) r] at hT
    rw [show 10 ^ r * 10 ^ (i + 2) = 10 ^ (i + 2) * 10 ^ r by ring, hT]; ring
  have r0 : ∀ n, revW n 0 = 0 := by
    intro n; induction n with
    | zero => rfl
    | succ n ih => simp [revW, ih]
  have r1 : revW (i + 2) 0 = 0 := r0 _
  obtain ⟨e, he⟩ : ∃ e, i + 2 = W + e := ⟨i + 2 - W, by omega⟩
  have hE : 0 < 10 ^ e := by positivity
  have hWe : (10 : ℕ) ^ (i + 2) = 10 ^ W * 10 ^ e := by rw [← pow_add, he]
  have h100 : ∀ U, 2 ≤ U → 100 ≤ 10 ^ U := fun U hU => by
    calc 100 = 10 ^ 2 := by norm_num
      _ ≤ 10 ^ U := Nat.pow_le_pow_right (by norm_num) hU
  have hW99 := h100 W hW
  -- truncating the leading block
  have htr : ∀ U c, 2 ≤ U → U ≤ i + 2 → (c = 0 ∨ c ≤ 1 ∧ U < i + 2) →
      (11 * 10 ^ i + c) / 10 ^ (i + 2 - U) = 11 * 10 ^ (U - 2) := by
    intro U c hU hUi hc
    have hIe : 10 ^ i = 10 ^ (U - 2) * 10 ^ (i + 2 - U) := by rw [← pow_add]; congr 1; omega
    have hP : 0 < 10 ^ (i + 2 - U) := by positivity
    have hlt : c < 10 ^ (i + 2 - U) := by
      rcases hc with rfl | ⟨hc, hU'⟩
      · exact hP
      · calc c < 10 ^ 1 := by omega
          _ ≤ _ := Nat.pow_le_pow_right (by norm_num) (by omega)
    rw [show 11 * 10 ^ i + c = 10 ^ (i + 2 - U) * (11 * 10 ^ (U - 2)) + c by
      conv_lhs => rw [hIe]
      ring, Nat.mul_add_div hP, Nat.div_eq_of_lt hlt, add_zero]
  rcases Nat.lt_or_ge S (10 ^ r) with hlt | hge
  · -- leading digits `109⋯9`
    right
    have hform : x = ((11 * 10 ^ i - 1) * 10 ^ (r + 1) + (9 * 10 ^ r + S)) * 10 ^ (i + 2) + 0 := by
      have e1 : (11 * 10 ^ i - 1) * 10 ^ (r + 1) + 10 ^ (r + 1) = 11 * 10 ^ i * 10 ^ (r + 1) := by
        rw [← Nat.succ_mul]; congr 1; omega
      have e2 : 11 * 10 ^ i * 10 ^ (r + 1) + S =
          ((11 * 10 ^ i - 1) * 10 ^ (r + 1) + (9 * 10 ^ r + S)) + 10 ^ r := by omega
      rw [e2, add_mul _ (10 ^ r)] at hxe
      omega
    have hmid : 9 * 10 ^ r + S < 10 ^ (r + 1) := by omega
    have hS10 : S % 10 ≠ 0 := by
      intro h0
      apply hnd
      have hy : 9 * 10 ^ r + S = 10 * ((9 * 10 ^ r + S) / 10) := by
        obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
        rw [pow_succ]; omega
      rw [hform, hy, hr1, add_zero, pow_succ 10 (i + 2)]
      exact ⟨(11 * 10 ^ i - 1) * 10 ^ r + (9 * 10 ^ r + S) / 10, by ring⟩
    obtain ⟨hc1, hm⟩ := match_carry (x := x) (w := i + 2) (r := r + 1) (p := 11 * 10 ^ i - 1)
      (q := 0) (M := 9 * 10 ^ r + S) (by omega)
      (by rw [show i + 2 - 1 = i + 1 by omega, pow_succ]; omega) (by omega) (by omega) hmid hform rfl
    have hc : ((9 * 10 ^ r + S + revW (r + 1) (9 * 10 ^ r + S)) * 10 ^ (i + 2) +
        (0 + revW (i + 2) (11 * 10 ^ i - 1))) / 10 ^ (i + 2 + (r + 1)) = 1 := by
      refine le_antisymm hc1 ((Nat.one_le_div_iff (by positivity)).2 ?_)
      rw [revW_top r 9 S (by norm_num) hlt]
      have h4 : 10 ^ r ≤ 10 * revW r S := by
        obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
        have e3 : revW (r' + 1) S = S % 10 * 10 ^ r' + revW r' (S / 10) := rfl
        have : 1 * 10 ^ r' ≤ S % 10 * 10 ^ r' := Nat.mul_le_mul_right _ (by omega)
        rw [pow_succ]; omega
      have h5 : 10 ^ (r + 1) * 10 ^ (i + 2) ≤
          (9 * 10 ^ r + S + (10 * revW r S + 9)) * 10 ^ (i + 2) := Nat.mul_le_mul_right _ (by omega)
      have h6 : (10 : ℕ) ^ (i + 2 + (r + 1)) = 10 ^ (r + 1) * 10 ^ (i + 2) := by
        rw [pow_add]; ring
      omega
    rw [hc] at hm
    have hrp : revW (i + 2) (11 * 10 ^ i - 1) = 10 ^ (i + 2) - 99 := by
      have h7 := revW_compl (k := i + 2) (u := 89 * 10 ^ i + 0) (v := 11 * 10 ^ i - 1) (by omega)
      have h8 := revW_append i 2 89 0 (by positivity)
      rw [h8, r0] at h7
      have h9 : revW 2 89 = 98 := by decide
      rw [h9] at h7; omega
    have hm' := match_trunc (v := W) (by omega) (by omega) hm
    have hn : nx (i + 2) 1 (11 * 10 ^ i - 1, 0) = (11 * 10 ^ i + 0, 10 ^ (i + 2) - 99) := by
      simp only [nx, r1, hrp, top]
      rw [ite_eq_right (by omega), zero_add, Nat.mod_eq_of_lt (by omega)]
      congr 1; omega
    rw [hn] at hm'
    have : trunc (i + 2) W (11 * 10 ^ i + 0, 10 ^ (i + 2) - 99) =
        (11 * 10 ^ (W - 2), 10 ^ W - 99) := by
      simp only [trunc]
      rw [htr W 0 hW hk (Or.inl rfl)]
      congr 1
      obtain ⟨f, hf⟩ : ∃ f, 10 ^ e = f + 1 := ⟨10 ^ e - 1, by omega⟩
      rw [hWe, hf, show 10 ^ W * (f + 1) - 99 = (10 ^ W - 99) + 10 ^ W * f by
        rw [mul_add, mul_one]; omega, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
    rwa [this] at hm'
  · -- leading digits `110⋯0`
    left
    obtain ⟨z, hz⟩ : ∃ z, S = 10 ^ r + z := ⟨S - 10 ^ r, by omega⟩
    have hform : x = (11 * 10 ^ i * 10 ^ (r + 1) + z) * 10 ^ (i + 2) + 0 := by
      rw [hz, show 11 * 10 ^ i * 10 ^ (r + 1) + (10 ^ r + z) =
        (11 * 10 ^ i * 10 ^ (r + 1) + z) + 10 ^ r by ring, add_mul _ (10 ^ r)] at hxe
      omega
    obtain ⟨hc1, hm⟩ := match_carry (x := x) (w := i + 2) (r := r + 1) (p := 11 * 10 ^ i)
      (q := 0) (M := z) (by omega)
      (by rw [show i + 2 - 1 = i + 1 by omega, pow_succ]; omega) (by omega) (by omega) (by omega)
      hform rfl
    generalize ((z + revW (r + 1) z) * 10 ^ (i + 2) + (0 + revW (i + 2) (11 * 10 ^ i))) /
      10 ^ (i + 2 + (r + 1)) = c at hc1 hm
    have hrp : revW (i + 2) (11 * 10 ^ i) = 11 := by
      have h8 := revW_append i 2 11 0 (by positivity)
      rw [r0] at h8
      simpa [revW] using h8
    have hm' := match_trunc (v := V) (by omega) (by omega) hm
    have hn : nx (i + 2) c (11 * 10 ^ i, 0) = (11 * 10 ^ i + c, 11) := by
      simp only [nx, r1, hrp, top]
      rw [ite_eq_right (by omega), zero_add, Nat.mod_eq_of_lt (by omega), add_zero]
    rw [hn] at hm'
    have : trunc (i + 2) V (11 * 10 ^ i + c, 11) = (11 * 10 ^ (V - 2), 11) := by
      simp only [trunc]
      rw [htr V c hV hVk.le (Or.inr ⟨hc1, hVk⟩), Nat.mod_eq_of_lt (by have := h100 V hV; omega)]
    rwa [this] at hm'

theorem match_nz {x w : ℕ} {s : ℕ × ℕ} (h : Match x w s) (hs : s.2 % 10 ≠ 0) : ¬ 10 ∣ x := by
  rw [Nat.dvd_iff_mod_eq_zero, match_mod h]; exact hs

/-- The empty set. -/
def isNil (t : WSet) : Bool := WSet.rec true (fun _ _ _ _ _ => false) t

/-- Insert into `acc` the members of `t` that do not end in `0`. -/
def keep (t : WSet) : WSet → WSet :=
  WSet.rec (fun acc => acc) (fun _ c _ il ir acc =>
    il (ir (Bool.rec (ins c acc) acc (lz c)))) t

theorem mem_keep (t : WSet) : (∀ acc a, acc.Mem a → (keep t acc).Mem a) ∧
    ∀ acc a, t.Mem a → lz a = false → (keep t acc).Mem a := by
  induction t with
  | nil => exact ⟨fun _ _ h => h, fun _ _ h => h.elim⟩
  | node l c r hl hr =>
    have e : ∀ acc, keep (node l c r) acc =
        keep l (keep r (Bool.rec (ins c acc) acc (lz c))) := fun _ => rfl
    have m : ∀ (acc : WSet) a, acc.Mem a → WSet.Mem a (Bool.rec (ins c acc) acc (lz c)) := by
      intro acc a h
      cases lz c with
      | false => exact mem_ins (Or.inr h)
      | true => exact h
    refine ⟨fun acc a h => ?_, fun acc a h ha => ?_⟩
    · rw [e]; exact hl.1 _ _ (hr.1 _ _ (m _ _ h))
    · rw [e]
      rcases h with rfl | h | h
      · refine hl.1 _ _ (hr.1 _ _ ?_)
        rw [ha]; exact mem_ins (Or.inl rfl)
      · exact hl.2 _ _ h ha
      · exact hl.1 _ _ (hr.2 _ _ h ha)

/-- Follow all windows for `n` steps, giving up one digit of width every `d` steps.  Windows ending
in `0` may appear only at the steps listed in `H`, where they are removed; at the end nothing is
left. -/
def hunt (d : ℕ) (H : List ℕ) : ℕ → ℕ → ℕ → WSet → Bool
  | 0, _, _, t => isNil t
  | n + 1, j, w, t => force (fun v => Nat.ble 1 v && Nat.ble v w &&
      (fun t' : WSet => bif H.any (Nat.beq (j + 1)) then hunt d H n (j + 1) v (keep t' nil)
        else t'.all (fun c => !(lz c)) && hunt d H n (j + 1) v t') (next w v t nil))
      (bif Nat.beq ((j + 1) %ₙ d) 0 then Nat.sub w 1 else w)

theorem hunt_spec {d : ℕ} {H : List ℕ} {n : ℕ} : ∀ {j w x : ℕ} {t : WSet},
    hunt d H n j w t = true → Cov x w t → ∃ i, j + i ∈ H ∧ FirstZero x i := by
  induction n with
  | zero =>
    intro j w x t h ⟨c, hc, _⟩
    cases t with
    | nil => exact hc.elim
    | node l c r => exact absurd h (by simp [hunt, isNil])
  | succ n ih =>
    intro j w x t h hc
    simp only [hunt, force_eq] at h
    generalize (bif Nat.beq ((j + 1) %ₙ d) 0 then Nat.sub w 1 else w) = v at h
    simp only [Bool.and_eq_true] at h
    obtain ⟨⟨hv, hvw⟩, h⟩ := h
    have hc' := cov_next (Nat.le_of_ble_eq_true hv) (Nat.le_of_ble_eq_true hvw) hc
    have lift : ¬ 10 ∣ T x → (∃ i, j + 1 + i ∈ H ∧ FirstZero (T x) i) →
        ∃ i, j + i ∈ H ∧ FirstZero x i := by
      rintro h0 ⟨i, hi, hf⟩
      exact ⟨i + 1, by rwa [show j + (i + 1) = j + 1 + i by omega], hf.succ h0⟩
    obtain ⟨c, hc1, hm⟩ := hc'
    cases hH : H.any (Nat.beq (j + 1)) with
    | true =>
      rw [hH] at h
      by_cases h0 : 10 ∣ T x
      · obtain ⟨a, ha, hb⟩ := List.any_eq_true.1 hH
        refine ⟨1, ?_, le_rfl, h0, fun i h1 h2 => by omega⟩
        rw [Nat.eq_of_beq_eq_true hb]; exact ha
      · refine lift h0 (ih h ⟨c, (mem_keep _).2 _ _ hc1 ?_, hm⟩)
        rw [Bool.eq_false_iff]
        exact fun hz => h0 ((match_lz hm).1 hz)
    | false =>
      rw [hH] at h
      simp only [Bool.cond_false, Bool.and_eq_true] at h
      have h0 : ¬ 10 ∣ T x := by
        intro hd
        have := all_mem h.1 hc1
        rw [(match_lz hm).2 hd] at this
        exact absurd this (by decide)
      exact lift h0 (ih h.2 ⟨c, hc1, hm⟩)

theorem hunt_one {d n w x : ℕ} {H : List ℕ} {s : ℕ × ℕ}
    (h : hunt d H n 0 w (one w s.1 s.2) = true) (hm : Match x w s) : ∃ i ∈ H, FirstZero x i := by
  obtain ⟨i, hi, hf⟩ := hunt_spec h (cov_one (p := s.1) (q := s.2) hm)
  exact ⟨i, by rwa [zero_add] at hi, hf⟩

/-! ### The tree of carries

After the first step the window is `110⋯0 | 0⋯011` (width `27`) or `110⋯0 | 9⋯901` (width `28`).
In the first case the middle never matters.  In the second case write `1` or `0` for the carry out of the middle
at the following steps, as long as it matters.  The next trailing zero then comes, counted from
`T m`, at step

* `85` for `0`, `47` for `10`, `27` for `110`, `45` for `1111`;
* `1110` forces the carry `1`: then `36` for `11101 1`;
* `11101 0` again forces the carry `1`: then `144` for `11101 01 0`;
* `11101 01 1` forces the carry `0`, and then the step is `36` or `39`. -/

/-- The window of `T (T m)` when the leading digits of `T m` are `109⋯9`. -/
def s1 : ℕ × ℕ := (11 * 10 ^ 26, 10 ^ 28 - 99)
/-- The window of `T (T m)` when the leading digits of `T m` are `110⋯0`. -/
def b1 : ℕ × ℕ := (11 * 10 ^ 25, 11)
/-- carry `1` -/
def s2 : ℕ × ℕ := nx 28 1 s1
/-- carries `11` -/
def s3 : ℕ × ℕ := nx 28 1 s2
/-- carries `111` -/
def s4 : ℕ × ℕ := nx 28 1 s3
/-- carries `1110`, then the forced `1` -/
def s6 : ℕ × ℕ := nx 28 1 (nx 28 0 s4)
/-- carries `11101 0`, then the forced `1` -/
def s8 : ℕ × ℕ := nx 28 1 (nx 28 0 s6)
/-- carries `11101 01 1`, then the forced `0` -/
def s10 : ℕ × ℕ := nx 28 0 (nx 28 1 s8)

theorem hB : hunt 3 [60] 60 0 27 (one 27 b1.1 b1.2) = true := by decide +kernel
theorem h1 : hunt 4 [83] 83 0 28 (one 28 (nx 28 0 s1).1 (nx 28 0 s1).2) = true := by decide +kernel
theorem h2 : hunt 3 [44] 44 0 28 (one 28 (nx 28 0 s2).1 (nx 28 0 s2).2) = true := by decide +kernel
theorem h3 : hunt 3 [23] 23 0 28 (one 28 (nx 28 0 s3).1 (nx 28 0 s3).2) = true := by decide +kernel
theorem h4 : hunt 3 [40] 40 0 28 (one 28 (nx 28 1 s4).1 (nx 28 1 s4).2) = true := by decide +kernel
theorem h6 : hunt 3 [29] 29 0 28 (one 28 (nx 28 1 s6).1 (nx 28 1 s6).2) = true := by decide +kernel
/-- Search. -/
def has (c : ℕ) (t : WSet) : Bool :=
  WSet.rec false (fun _ a _ il ir => Bool.rec (Bool.rec ir il (Nat.ble c a)) true (Nat.beq c a)) t

theorem has_spec {c : ℕ} {t : WSet} (h : has c t = true) : t.Mem c := by
  induction t with
  | nil => cases h
  | node l a r hl hr =>
    have e : has c (node l a r) =
      Bool.rec (Bool.rec (has c r) (has c l) (Nat.ble c a)) true (Nat.beq c a) := rfl
    rw [e] at h
    cases h1 : Nat.beq c a with
    | true => exact Or.inl (Nat.eq_of_beq_eq_true h1)
    | false =>
      rw [h1] at h
      cases h2 : Nat.ble c a with
      | true => rw [h2] at h; exact Or.inr (Or.inl (hl h))
      | false => rw [h2] at h; exact Or.inr (Or.inr (hr h))

/-- Inclusion. -/
def sub (t t' : WSet) : Bool := t.all (fun c => has c t')

/-- The set of the numbers in a sorted list, as a balanced tree of the given depth. -/
def ofL (l : List ℕ) : WSet := (build 12 l l.length).1
where
  /-- take `n` elements off the list -/
  build : ℕ → List ℕ → ℕ → WSet × List ℕ
    | 0, l, _ => (nil, l)
    | f + 1, l, n => bif Nat.beq n 0 then (nil, l) else
        match build f l (n / 2) with
        | (a, []) => (a, [])
        | (a, c :: l') => match build f l' (n - n / 2 - 1) with
          | (b, l'') => (node a c b, l'')

/-- Follow the windows through the widths `vs`; no zero may appear; test the final set. -/
def flow (w : ℕ) (t : WSet) : List ℕ → (ℕ → WSet → Bool) → Bool
  | [], f => f w t
  | v :: vs, f => Nat.ble 1 v && Nat.ble v w &&
      (fun t : WSet => t.all (fun c => !(lz c)) && flow v t vs f) (next w v t nil)

theorem flow_spec {vs : List ℕ} {f : ℕ → WSet → Bool} : ∀ {x w : ℕ} {t : WSet},
    flow w t vs f = true → Cov x w t →
    (∀ i, 1 ≤ i → i ≤ vs.length → ¬ 10 ∣ T^[i] x) ∧
      ∃ w' t', f w' t' = true ∧ Cov (T^[vs.length] x) w' t' ∧ w' = vs.getLastD w := by
  induction vs with
  | nil => intro x w t h hc; exact ⟨fun i h1 h2 => by simp at h2; omega, w, t, h, hc, rfl⟩
  | cons v vs ih =>
    intro x w t h hc
    simp only [flow, Bool.and_eq_true] at h
    obtain ⟨⟨hv, hvw⟩, hall, hs⟩ := h
    have hc' := cov_next (Nat.le_of_ble_eq_true hv) (Nat.le_of_ble_eq_true hvw) hc
    obtain ⟨h1, w', t', h2, h3, h4⟩ := ih hs hc'
    refine ⟨fun i hi hi' => ?_, w', t', h2, h3, ?_⟩
    · obtain ⟨i, rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
      rw [Function.iterate_succ_apply]
      rcases Nat.eq_zero_or_pos i with rfl | hp
      · obtain ⟨c, hc1, hm⟩ := hc'
        have h5 := all_mem hall hc1
        intro hd
        rw [(match_lz hm).2 hd] at h5
        exact absurd h5 (by decide)
      · exact h1 i hp (by simpa using hi')
    · rw [h4]; cases vs <;> rfl

theorem cov_one' {x w : ℕ} {s : ℕ × ℕ} (h : Match x w s) : Cov x w (one w s.1 s.2) :=
  cov_one h

theorem cov_sub {x w : ℕ} {t t' : WSet} (h : sub t t' = true) (hc : Cov x w t) : Cov x w t' := by
  obtain ⟨c, h1, h2⟩ := hc
  exact ⟨c, has_spec (all_mem h h1), h2⟩

/-- The numbers `T^[1] x, …, T^[a] x` do not end in `0`. -/
def Clear (x a : ℕ) : Prop := ∀ i, 1 ≤ i → i ≤ a → ¬ 10 ∣ T^[i] x

theorem Clear.add {x a n : ℕ} (h : Clear x a) (h' : Clear (T^[a] x) n) : Clear x (n + a) := by
  intro i h1 h2
  rcases Nat.lt_or_ge a i with h3 | h3
  · have := h' (i - a) (by omega) (by omega)
    rwa [← Function.iterate_add_apply, show i - a + a = i by omega] at this
  · exact h i h1 h3

theorem flow_seg {x a w v : ℕ} (n : ℕ) {t : WSet} {vs l : List ℕ}
    (h : flow w t vs (fun _ t => sub t (ofL l)) = true) (hn : vs.length = n)
    (hv : vs.getLastD w = v) (hc : Cov (T^[a] x) w t ∧ Clear x a) :
    Cov (T^[n + a] x) v (ofL l) ∧ Clear x (n + a) := by
  subst hn hv
  obtain ⟨h1, w', t', h2, h3, rfl⟩ := flow_spec h hc.1
  exact ⟨by rw [Function.iterate_add_apply]; exact cov_sub h2 h3, hc.2.add h1⟩

theorem flow_end {x a w u : ℕ} (n : ℕ) {t : WSet} {vs : List ℕ}
    (h : flow w t vs (fun w t => ends w t true [u]) = true) (hn : vs.length = n)
    (hc : Cov (T^[a] x) w t ∧ Clear x a) : FirstZero x (1 + (n + a)) := by
  subst hn
  obtain ⟨h1, w', t', h2, h3, -⟩ := flow_spec h hc.1
  have h4 := (ends_sound h2 h3).2 rfl
  rw [← Function.iterate_add_apply, ← Function.iterate_add_apply, List.length_singleton,
    Nat.add_assoc] at h4
  exact ⟨by omega, h4, fun i h5 h6 => hc.2.add h1 i h5 (by omega)⟩

/-- The windows of width `24` after `29` steps on the branch `11101 01 0`. -/
def g1 : List ℕ :=
    [140507457246205285499999999998359240374175480503]

theorem f1 : flow 28 (one 28 (nx 28 0 s8).1 (nx 28 0 s8).2)
    [28, 28, 28, 28, 28, 27, 27, 27, 27, 27, 27, 27, 27, 26, 26, 26, 26, 26, 26, 26, 25, 25, 25,
    25, 25, 25, 25, 24, 24]
    (fun _ t => sub t (ofL g1)) = true := by decide +kernel

/-- The windows of width `18` after `69` steps on the branch `11101 01 0`. -/
def g2 : List ℕ :=
    [131081896333777770606887732379817913, 131081896333777770806887732379817913,
    131081896333777770906887732379817913, 131081896333777771006887732379817913,
    131081896333777771206887732379817913, 131081896333777771306887732379817913,
    131081896333777771406887732379817913, 131081896333777771606887732379817913,
    131081896333777771706887732379817913]

theorem f2 : flow 24 (ofL g1)
    [24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 23, 23, 22, 22, 22, 22, 22, 22, 22, 22, 21, 21,
    21, 21, 21, 21, 21, 20, 20, 19, 19, 19, 19, 19, 19, 19, 19, 19, 18]
    (fun _ t => sub t (ofL g2)) = true := by decide +kernel

/-- The windows of width `9` after `107` steps on the branch `11101 01 0`. -/
def g3 : List ℕ :=
    [496256036739552694]

theorem f3 : flow 18 (ofL g2)
    [18, 18, 18, 18, 18, 18, 18, 17, 17, 17, 17, 17, 16, 16, 16, 15, 15, 15, 15, 15, 15, 15, 14,
    14, 14, 14, 14, 14, 13, 12, 12, 11, 11, 10, 10, 10, 10, 9]
    (fun _ t => sub t (ofL g3)) = true := by decide +kernel

theorem f4 : flow 9 (ofL g3)
    [9, 9, 9, 9, 8, 8, 8, 8, 8, 8, 6, 6, 6, 6, 5, 5, 5, 4, 4, 3, 3, 3, 3, 2, 2, 2, 1]
    (fun w t => ends w t true [1]) = true := by decide +kernel

/-- On the branch `11101 01 0` the next zero comes after `135` further steps. -/
theorem h8 {x : ℕ} (h : Match x 28 (nx 28 0 s8)) : ∃ i ∈ [135], FirstZero x i := by
  have c0 : Cov (T^[0] x) 28 _ ∧ Clear x 0 := ⟨cov_one' h, fun i h1 h2 => by omega⟩
  have c1 := flow_seg 29 (v := 24) f1 rfl rfl c0
  have c2 := flow_seg 40 (v := 18) f2 rfl rfl c1
  have c3 := flow_seg 38 (v := 9) f3 rfl rfl c2
  exact ⟨135, by simp, flow_end 27 f4 rfl c3⟩

theorem h10 : hunt 3 [26, 29] 29 0 28 (one 28 s10.1 s10.2) = true := by decide +kernel

/-- The conditions of `stepA` and `stepC`, and the last digits along the path. -/
theorem side : (10 ^ 28 ≤ s4.1 + revW 28 s4.2 ∧ (s4.1 + revW 28 s4.2) % 10 = 9 ∧
      10 ^ 28 ≤ s4.2 + revW 28 s4.1) ∧
    (10 ^ 28 ≤ s6.1 + revW 28 s6.2 ∧ (s6.1 + revW 28 s6.2) % 10 = 9 ∧
      10 ^ 28 ≤ s6.2 + revW 28 s6.1) ∧
    (10 ^ 28 ≤ s8.1 + revW 28 s8.2 ∧ (s8.1 + revW 28 s8.2) % 10 = 9 ∧
      s8.2 + revW 28 s8.1 < 10 ^ 28) ∧
    (∀ s ∈ [s1, s2, s3, s4, s6, s8, s10], s.2 % 10 ≠ 0 ∧ (nx 28 0 s).2 % 10 ≠ 0 ∧
      (nx 28 1 s).2 % 10 ≠ 0) := by decide +kernel

theorem up {x w : ℕ} {s : ℕ × ℕ} {L : List ℕ} (hm : Match (T x) w s) (hs : s.2 % 10 ≠ 0)
    (h : ∃ i ∈ L, FirstZero (T x) i) : ∃ i ∈ L, FirstZero x (i + 1) := by
  obtain ⟨i, hi, hf⟩ := h
  exact ⟨i, hi, hf.succ (match_nz hm hs)⟩

theorem p8 {x : ℕ} (h : Match x 28 s8) : ∃ i ∈ [136, 28, 31], FirstZero x i := by
  obtain ⟨-, -, ⟨a1, a2, a3⟩, hz⟩ := side
  have z := hz s8 (by simp)
  have z' := hz s10 (by simp)
  rcases stepC h a1 a2 a3 with h' | ⟨h', h''⟩
  · obtain ⟨i, hi, hf⟩ := up h' z.2.1 (h8 h')
    exact ⟨_, by simp at hi ⊢; omega, hf⟩
  · obtain ⟨i, hi, hf⟩ := up h'' z'.1 (hunt_one h10 h'')
    exact ⟨_, by simp at hi ⊢; omega, hf.succ (match_nz h' z.2.2)⟩

theorem p6 {x : ℕ} (h : Match x 28 s6) : ∃ i ∈ [30, 138, 33], FirstZero x i := by
  obtain ⟨-, ⟨a1, a2, a3⟩, -, hz⟩ := side
  have z := hz s6 (by simp)
  have z' := hz s8 (by simp)
  rcases stepA h a1 a2 a3 with h' | ⟨h', h''⟩
  · obtain ⟨i, hi, hf⟩ := up h' z.2.2 (hunt_one h6 h')
    exact ⟨_, by simp at hi ⊢; omega, hf⟩
  · obtain ⟨i, hi, hf⟩ := up h'' z'.1 (p8 h'')
    exact ⟨_, by simp at hi ⊢; omega, hf.succ (match_nz h' z.2.1)⟩

theorem p4 {x : ℕ} (h : Match x 28 s4) : ∃ i ∈ [41, 32, 140, 35], FirstZero x i := by
  obtain ⟨⟨a1, a2, a3⟩, -, -, hz⟩ := side
  have z := hz s4 (by simp)
  have z' := hz s6 (by simp)
  rcases stepA h a1 a2 a3 with h' | ⟨h', h''⟩
  · obtain ⟨i, hi, hf⟩ := up h' z.2.2 (hunt_one h4 h')
    exact ⟨_, by simp at hi ⊢; omega, hf⟩
  · obtain ⟨i, hi, hf⟩ := up h'' z'.1 (p6 h'')
    exact ⟨_, by simp at hi ⊢; omega, hf.succ (match_nz h' z.2.1)⟩

theorem p1 {x : ℕ} (h : Match x 28 s1) :
    ∃ i ∈ [84, 46, 26, 44, 35, 143, 38], FirstZero x i := by
  obtain ⟨-, -, -, hz⟩ := side
  have z1 := hz s1 (by simp)
  have z2 := hz s2 (by simp)
  have z3 := hz s3 (by simp)
  have q3 : ∀ {y : ℕ}, Match y 28 s3 → ∃ i ∈ [24, 42, 33, 141, 36], FirstZero y i := by
    intro y hy
    rcases step01 hy with h' | h'
    · obtain ⟨i, hi, hf⟩ := up h' z3.2.1 (hunt_one h3 h')
      exact ⟨_, by simp at hi ⊢; omega, hf⟩
    · obtain ⟨i, hi, hf⟩ := up h' z3.2.2 (p4 h')
      exact ⟨_, by simp at hi ⊢; omega, hf⟩
  have q2 : ∀ {y : ℕ}, Match y 28 s2 → ∃ i ∈ [45, 25, 43, 34, 142, 37], FirstZero y i := by
    intro y hy
    rcases step01 hy with h' | h'
    · obtain ⟨i, hi, hf⟩ := up h' z2.2.1 (hunt_one h2 h')
      exact ⟨_, by simp at hi ⊢; omega, hf⟩
    · obtain ⟨i, hi, hf⟩ := up h' z2.2.2 (q3 h')
      exact ⟨_, by simp at hi ⊢; omega, hf⟩
  rcases step01 h with h' | h'
  · obtain ⟨i, hi, hf⟩ := up h' z1.2.1 (hunt_one h1 h')
    exact ⟨_, by simp at hi ⊢; omega, hf⟩
  · obtain ⟨i, hi, hf⟩ := up h' z1.2.2 (q2 h')
    exact ⟨_, by simp at hi ⊢; omega, hf⟩

/-! ### Realization of the eight values -/

/-- The value of a digit list, for the kernel. -/
def ld (l : List ℕ) : ℕ := List.rec (nat_lit 0) (fun d _ x => d +ₙ (nat_lit 10) *ₙ x) l

theorem ld_eq (l : List ℕ) : ld l = Nat.ofDigits 10 l := by
  induction l with
  | nil => rfl
  | cons d l ih => rw [Nat.ofDigits_cons, ← ih]; rfl

/-- Take the first `n` digits off a word. -/
def takeL : ℕ → Word → Option (List ℕ × Word)
  | 0, U => some ([], U)
  | _ + 1, [] => none
  | n + 1, s :: U => match pull 0 s.1 (s :: U) with
    | none => none
    | some u => match takeL n u with
      | none => none
      | some (a, R) => some (s.1 :: a, R)

theorem takeL_spec {K A n : ℕ} : ∀ {U R : Word} {a : List ℕ}, takeL n U = some (a, R) →
    ev K A U = a ++ ev K A R ∧ a.length = n := by
  induction n with
  | zero =>
    intro U R a h
    simp only [takeL, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h; exact ⟨rfl, rfl⟩
  | succ n ih =>
    intro U R a h
    match U with
    | [] => simp [takeL] at h
    | s :: U =>
      simp only [takeL] at h
      split at h
      · simp at h
      · rename_i u hu
        split at h
        · simp at h
        · rename_i b R' hb
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          obtain ⟨e1, e2⟩ := ih hb
          rw [pull_spec (K := K) (A := A) hu, e1]
          exact ⟨rfl, by simp [e2]⟩

/-- `n` symbolic steps without a trailing zero, then a `hunt` that allows a zero only at step `J`. -/
def fzW (n w d J : ℕ) (V : Word) : Bool :=
  free n V && Nat.ble n J && match iterW n V with
    | none => false
    | some U => match takeL w U with
      | none => false
      | some (a, R) => match takeL w R.reverse with
        | none => false
        | some (b, _) => force (fun p => force (fun q =>
            dig U && Nat.ble 1 w && Nat.ble (p10 (Nat.sub w 1)) p && Nat.blt p (p10 w) &&
              hunt d [J - n] (J - n) 0 w (one w p q)) (ld a)) (ld b.reverse)

theorem fzW_spec {K A n w d J : ℕ} {V : Word} (h : fzW n w d J V = true) :
    FirstZero (val K A V) J := by
  simp only [fzW, Bool.and_eq_true] at h
  obtain ⟨⟨hf, hnJ⟩, h⟩ := h
  split at h
  · simp at h
  rename_i U hU
  split at h
  · simp at h
  rename_i a R ha
  split at h
  · simp at h
  rename_i b R' hb
  simp only [force_eq, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
  obtain ⟨e1, l1⟩ := takeL_spec (K := K) (A := A) ha
  obtain ⟨e2, l2⟩ := takeL_spec (K := K) (A := A) hb
  have hdig := dig_spec (K := K) (A := A) h1
  have eR : ev K A R = (ev K A R').reverse ++ b.reverse := by
    rw [ev_reverse] at e2
    rw [← List.reverse_reverse (ev K A R), e2, List.reverse_append]
  set Y := (ev K A R').reverse with hY
  have h4' : ld b.reverse < 10 ^ w := by simpa using h4
  have hW : 0 < 10 ^ w := by positivity
  have hq : ld a < 10 ^ w := by
    rw [ld_eq, ← l1]
    exact Nat.ofDigits_lt_base_pow_length (by norm_num)
      (fun d hd => hdig d (by rw [e1]; exact List.mem_append_left _ hd))
  have hYlt : Nat.ofDigits 10 Y < 10 ^ Y.length :=
    Nat.ofDigits_lt_base_pow_length (by norm_num) (fun d hd => hdig d (by
      rw [e1, eR]; exact List.mem_append_right _ (List.mem_append_left _ hd)))
  have hval : val K A U = ld a + 10 ^ w * (Nat.ofDigits 10 Y + 10 ^ Y.length * ld b.reverse) := by
    unfold val
    rw [e1, eR, Nat.ofDigits_append, Nat.ofDigits_append, l1, ld_eq, ld_eq]
  have hm : Match (T^[n] (val K A V)) w (ld b.reverse, ld a) := by
    rw [iterW_spec hU]
    refine ⟨Nat.le_of_ble_eq_true h2, ?_, Nat.le_of_ble_eq_true h3, h4', Y.length, ?_⟩
    · rw [hval, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hq]
    · rw [hval, pow_add, ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ hW,
        Nat.div_eq_of_lt hq, zero_add, Nat.add_mul_div_left _ _ (by positivity),
        Nat.div_eq_of_lt hYlt, zero_add]
  obtain ⟨i, hi, g1, g2, g3⟩ := hunt_one (s := (ld b.reverse, ld a)) h5 hm
  have hnJ' := Nat.le_of_ble_eq_true hnJ
  obtain rfl : i = J - n := by simpa using hi
  refine ⟨by omega, ?_, fun i h1 h2 => ?_⟩
  · rw [← Function.iterate_add_apply, Nat.sub_add_cancel hnJ'] at g2; exact g2
  · rcases Nat.lt_or_ge n i with h3 | h3
    · have := g3 (i - n) (by omega) (by omega)
      rwa [← Function.iterate_add_apply, Nat.sub_add_cancel h3.le] at this
    · exact free_spec hf i h1 h3

/-- The first zero after `T W` is at step `J`. -/
def realizes (n w d J : ℕ) (W : Word) : Bool := match stepW W with
  | none => false
  | some V => fzW n w d J V

theorem realizes_spec {K A n w d J : ℕ} {W : Word} (h : realizes n w d J W = true) :
    FirstZero (T (val K A W)) J := by
  unfold realizes at h
  split at h
  · simp at h
  · rename_i V hV
    rw [stepW_spec hV]; exact fzW_spec h

theorem real_27 : info 29 (28, 1, 0) (59, 2, 0) (mword 28 true (lz' [7, 0] false)) = true ∧
    realizes 24 8 3 27 (mword 28 true (lz' [7, 0] false)) = true := by decide +kernel

theorem real_36 : info 29 (28, 1, 0) (60, 2, 0) (mword 28 true (lz' [7, 5, 0] false)) = true ∧
    realizes 20 8 3 36 (mword 28 true (lz' [7, 5, 0] false)) = true := by decide +kernel

theorem real_39 : info 29 (28, 1, 0) (58, 2, 0) (mword 28 true (lz' [4] false)) = true ∧
    realizes 24 8 3 39 (mword 28 true (lz' [4] false)) = true := by decide +kernel

theorem real_45 : info 29 (28, 1, 0) (60, 2, 0) (mword 28 true (lz' [8, 7, 0] false)) = true ∧
    realizes 24 8 3 45 (mword 28 true (lz' [8, 7, 0] false)) = true := by decide +kernel

theorem real_47 : info 29 (28, 1, 0) (58, 2, 0) (mword 28 true (lz' [3] false)) = true ∧
    realizes 20 10 3 47 (mword 28 true (lz' [3] false)) = true := by decide +kernel

theorem real_61 : info 29 (28, 1, 0) (58, 2, 0) (mword 28 true (lz' [5] false)) = true ∧
    realizes 16 16 3 61 (mword 28 true (lz' [5] false)) = true := by decide +kernel

theorem real_85 : info 29 (28, 1, 0) (58, 2, 0) (mword 28 true (lz' [0] false)) = true ∧
    realizes 24 24 3 85 (mword 28 true (lz' [0] false)) = true := by decide +kernel

theorem real_144 : info 41 (40, 1, 0) (83, 2, 0) (mword 40 true (lz' [8, 0] false)) = true ∧
    realizes 30 35 4 144 (mword 40 true (lz' [8, 0] false)) = true := by decide +kernel

/-- For an explicit number `x` with `L + 1` digits: the first zero after `x` is at step `n`. -/
def kz : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | n + 1, L, x => force (fun y => bif lz y then Nat.beq n 0 else
      Bool.rec (kz n L y) (kz n (Nat.succ L) y) (Nat.ble (p10 (Nat.succ L)) y))
        (x +ₙ krev (Nat.succ L) x)

theorem kz_spec {n : ℕ} : ∀ {L x : ℕ}, 10 ^ L ≤ x → x < 10 ^ (L + 1) → kz n L x = true →
    FirstZero x n := by
  induction n with
  | zero => intro L x _ _ h; simp [kz] at h
  | succ n ih =>
    intro L x h1 h2 h
    have hT : x +ₙ krev (Nat.succ L) x = T x := by
      rw [krev_eq]; unfold T; rw [rev_eq h1 h2]; rfl
    have hlt := revW_lt (L + 1) x
    have hx : T x = x + revW (L + 1) x := by unfold T; rw [rev_eq h1 h2]
    have hs : (10 : ℕ) ^ (L + 1 + 1) = 10 ^ (L + 1) * 10 := pow_succ 10 _
    simp only [kz, force_eq, hT] at h
    cases h0 : lz (T x) with
    | true =>
      rw [h0] at h
      obtain rfl := Nat.eq_of_beq_eq_true h
      exact ⟨le_rfl, Nat.dvd_of_mod_eq_zero ((lz_iff _).1 h0), fun i h3 h4 => by omega⟩
    | false =>
      rw [h0] at h
      have hnd : ¬ 10 ∣ T x := by
        intro hd
        rw [(lz_iff _).2 (Nat.mod_eq_zero_of_dvd hd)] at h0
        cases h0
      refine FirstZero.succ hnd ?_
      cases h3 : Nat.ble (p10 (Nat.succ L)) (T x) with
      | true =>
        rw [h3] at h
        have h' : 10 ^ (L + 1) ≤ T x := Nat.le_of_ble_eq_true h3
        exact ih h' (by omega) h
      | false =>
        rw [h3] at h
        have h' : ¬ 10 ^ (L + 1) ≤ T x := Nat.not_le_of_not_ble_eq_true
          (fun h2 => absurd (h3.symm.trans h2) (by decide))
        exact ih (by omega) (by omega) h

/-- For an explicit `x` with `L + 1` digits: `T x` has `L + 2` digits and the first zero after `T x`
is at step `n`. -/
def kzT (n L x : ℕ) : Bool := force (fun y => Nat.ble (p10 L) x && Nat.blt x (p10 (Nat.succ L)) &&
  Nat.ble (p10 (Nat.succ L)) y && Nat.blt y (p10 (Nat.succ (Nat.succ L))) &&
    kz n (Nat.succ L) y) (x +ₙ krev (Nat.succ L) x)

theorem kzT_spec {n L x : ℕ} (h : kzT n L x = true) :
    T x = x + krev (L + 1) x ∧ FirstZero (T x) n := by
  simp only [kzT, force_eq, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
  have h1' : 10 ^ L ≤ x := Nat.le_of_ble_eq_true h1
  have h2' : x < 10 ^ (L + 1) := by simpa using h2
  have hT : T x = x +ₙ krev (Nat.succ L) x := by
    rw [krev_eq]; unfold T; rw [rev_eq h1' h2']; rfl
  refine ⟨hT, ?_⟩
  rw [hT]
  exact kz_spec (Nat.le_of_ble_eq_true h3) (by simpa using h4) h5

theorem info_144 : info 29 (28, 1, 0) (59, 2, 0) (mword 28 true (lz' [8, 0] false)) = true := by
  decide +kernel

theorem real_144' : ∀ k ∈ [28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39],
    kzT 144 (2 * k + 1) (canon k 2 8) = true := by decide +kernel

theorem real_11 : fzW 60 1 3 61 (w11 28 true) = true := by decide +kernel

/-- The waiting times that occur after exactly `k` zeros. -/
def waits (k : ℕ) : Set ℕ := {j | ∃ m, EndsInExactly (T m) k ∧ FirstZero (T m) j}

/-- For each `k ≥ 28`, exactly the eight listed first return times occur among the values `T m`
ending in exactly `k` zeros. The separate theorem `zero_returns` proves existence for every such value. -/
theorem eight_waiting_times {k : ℕ} (hk : 28 ≤ k) :
    waits k = {27, 36, 39, 45, 47, 61, 85, 144} := by
  obtain ⟨K, hK⟩ : ∃ K, k = 28 + K := ⟨k - 28, by omega⟩
  have uniq : ∀ {x a b : ℕ}, FirstZero x a → FirstZero x b → a = b := by
    intro x a b ⟨a1, a2, a3⟩ ⟨b1, b2, b3⟩
    rcases Nat.lt_trichotomy a b with h | h | h
    · exact absurd a2 (b3 a a1 h)
    · exact h
    · exact absurd b2 (a3 b b1 h)
  ext j
  constructor
  · rintro ⟨m, h, hj⟩
    obtain ⟨w, hw1, hw2⟩ := exists_width h
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    rcases Nat.lt_or_ge (2 * k) (w + 1) with hw | hw
    · obtain ⟨r, rfl⟩ : ∃ r, w = 2 * k - 1 + r := ⟨w - (2 * k - 1), by omega⟩
      rcases start (V := 27) (W := 28) (by norm_num) (by omega) (by norm_num) hk (by omega) hw1
        (by rwa [show 2 * k + r = 2 * k - 1 + r + 1 by omega]) h with hm | hm
      · have hm' : Match (T (T m)) 27 b1 := hm
        obtain ⟨i, hi, hf⟩ := up hm' (by decide +kernel) (hunt_one hB hm')
        have := uniq hj hf
        simp at hi; omega
      · have hm' : Match (T (T m)) 28 s1 := hm
        obtain ⟨i, hi, hf⟩ := up hm' (by decide +kernel) (p1 hm')
        have := uniq hj hf
        simp at hi; omega
    · rcases short hw1 hw2 hw h with ⟨-, h1⟩ | h1
      · omega
      · have hf := fzW_spec (K := K) (A := 0) real_11
        rw [val_w11, Bool.cond_true, ← hK, ← h1] at hf
        have := uniq hj hf
        omega
  · intro hj
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hj
    have H : ∀ {W : Word} {l : ℕ × ℕ × ℕ} {n w d J : ℕ}, info 29 (28, 1, 0) l W = true ∧
        realizes n w d J W = true → ∃ m, EndsInExactly (T m) k ∧ FirstZero (T m) J := by
      intro W l n w d J ⟨a, b⟩
      refine ⟨val K 0 W, ?_, realizes_spec b⟩
      have := (info_spec (K := K) (A := 0) a).1
      rwa [show len K 0 (28, 1, 0) = k by simp only [len]; omega] at this
    rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact H real_27
    · exact H real_36
    · exact H real_39
    · exact H real_45
    · exact H real_47
    · exact H real_61
    · exact H real_85
    · rcases Nat.lt_or_ge k 40 with h | h
      · have hmem : k ∈ [28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] := by
          simp only [List.mem_cons, List.not_mem_nil, or_false]; omega
        have hv := val_mword (K := k - 28) (A := 0) (k₀ := 28) (r := 2) (M := 8) (by norm_num) true
          (lz' [8, 0] false) (by simp [lz', ev, env]) (by simp [lz', val, ev, env, Nat.ofDigits_cons])
        rw [Bool.cond_true, show 28 + (k - 28) = k by omega] at hv
        refine ⟨canon k 2 8, ?_, (kzT_spec (real_144' k hmem)).2⟩
        have := (info_spec (K := k - 28) (A := 0) info_144).1
        rwa [hv, show len (k - 28) 0 (28, 1, 0) = k by simp only [len]; omega] at this
      · refine ⟨val (k - 40) 0 (mword 40 true (lz' [8, 0] false)), ?_, realizes_spec real_144.2⟩
        have := (info_spec (K := k - 40) (A := 0) real_144.1).1
        rwa [show len (k - 40) 0 (40, 1, 0) = k by simp only [len]; omega] at this

/-- Every `T m` ending in exactly `k ≥ 28` zeros has a first later iterate ending in zero.
Its index is one of the eight listed times, so a trailing zero returns within `144` further steps. -/
theorem zero_returns {k m : ℕ} (hk : 28 ≤ k) (h : EndsInExactly (T m) k) :
    ∃ j ∈ ({27, 36, 39, 45, 47, 61, 85, 144} : Set ℕ), FirstZero (T m) j := by
  suffices H : ∃ j, FirstZero (T m) j by
    obtain ⟨j, hj⟩ := H
    exact ⟨j, eight_waiting_times hk ▸ (⟨m, h, hj⟩ : j ∈ waits k), hj⟩
  obtain ⟨K, hK⟩ : ∃ K, k = 28 + K := ⟨k - 28, by omega⟩
  obtain ⟨w, hw1, hw2⟩ := exists_width h
  rcases Nat.lt_or_ge (2 * k) (w + 1) with hw | hw
  · obtain ⟨r, rfl⟩ : ∃ r, w = 2 * k - 1 + r := ⟨w - (2 * k - 1), by omega⟩
    rcases start (V := 27) (W := 28) (by norm_num) (by omega) (by norm_num) hk (by omega) hw1
      (by rwa [show 2 * k + r = 2 * k - 1 + r + 1 by omega]) h with hm | hm
    · have hm' : Match (T (T m)) 27 b1 := hm
      obtain ⟨i, -, hf⟩ := up hm' (by decide +kernel) (hunt_one hB hm')
      exact ⟨_, hf⟩
    · have hm' : Match (T (T m)) 28 s1 := hm
      obtain ⟨i, -, hf⟩ := up hm' (by decide +kernel) (p1 hm')
      exact ⟨_, hf⟩
  · rcases short hw1 hw2 hw h with ⟨-, h1⟩ | h1
    · omega
    · have hf := fzW_spec (K := K) (A := 0) real_11
      rw [val_w11, Bool.cond_true, ← hK, ← h1] at hf
      exact ⟨_, hf⟩

/-- A wait of `140` occurs at `k = 27`, so the eight-element list fails there. -/
theorem waits_27 : 140 ∈ waits 27 := by
  have h : kzT 140 73 (canon 27 20 6000710907989989998) = true := by decide +kernel
  obtain ⟨h1, h2⟩ := kzT_spec h
  refine ⟨_, ?_, h2⟩
  rw [h1]
  exact ⟨Nat.dvd_of_mod_eq_zero (by decide +kernel), fun hd =>
    absurd (Nat.mod_eq_zero_of_dvd hd) (by decide +kernel)⟩

/-- The least threshold from which the set of realised waits equals the eight-element list is `28`. -/
theorem threshold_28 : IsLeast {n | ∀ k, n ≤ k → waits k = {27, 36, 39, 45, 47, 61, 85, 144}} 28 := by
  refine ⟨fun k hk => eight_waiting_times hk, fun n hn => ?_⟩
  by_contra hlt
  have h := waits_27
  rw [hn 27 (by omega)] at h
  simp at h

end

end Dec26.PmN03Fix

#print axioms Dec26.PmN03Fix.gap
#print axioms Dec26.PmN03Fix.gap_source
#print axioms Dec26.PmN03Fix.family
#print axioms Dec26.PmN03Fix.attained_iff
#print axioms Dec26.PmN03Fix.question_three
#print axioms Dec26.PmN03Fix.sharp
#print axioms Dec26.PmN03Fix.eight_waiting_times
#print axioms Dec26.PmN03Fix.zero_returns
#print axioms Dec26.PmN03Fix.threshold_28
