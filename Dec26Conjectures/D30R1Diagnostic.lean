import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.IntervalCases

/-!
# Predicting the sharp return at step 27 from the fourth iterate

MathOverflow 519961, Dimitar Petkov Dimitrov. The reversal, window and
initialisation lemmas are from Dec26.PmN03Fix. The part beginning at
"The fourth iterate" proves a new diagnostic. This is an independent
finite verification of the statement discussed in the hand argument.
-/

namespace Dec26.D30R1Diagnostic

noncomputable section

/-- `rev m` is the number obtained by writing the decimal digits of `m` backwards. -/
def rev (m : ℕ) : ℕ := Nat.ofDigits 10 (Nat.digits 10 m).reverse

/-- Reverse-and-add. -/
def T (m : ℕ) : ℕ := m + rev m

/-- The decimal expansion of `n` ends in exactly `k` zeros. -/
def EndsInExactly (n k : ℕ) : Prop := 10 ^ k ∣ n ∧ ¬ 10 ^ (k + 1) ∣ n

/-- The number of decimal digits of `n`. -/
def numDigits (n : ℕ) : ℕ := (Nat.digits 10 n).length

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


/-! ## The fourth iterate -/

/-- The first two decimal digits are 87 and the last two are 78. -/
def Signal (x : ℕ) : Prop := x / 10^(numDigits x - 2) = 87 ∧ x % 100 = 78

/-- Read the same signal on an encoded five-digit window. -/
def flag (c : ℕ) : Bool :=
  Nat.beq (c /ₙ (nat_lit 100000000)) (nat_lit 87) &&
    Nat.beq (c %ₙ (nat_lit 100)) (nat_lit 78)

theorem flag_iff {c x : ℕ} (h : Match x 5 (dec 5 c)) : flag c = true ↔ Signal x := by
  obtain ⟨_,hq,hlo,hhi,r,hr⟩ := h
  change x % 100000 = c % 100000 at hq
  change 10000 ≤ c / 100000 at hlo
  change c / 100000 < 100000 at hhi
  change x / 10^(5+r) = c / 100000 at hr
  have hp : 0 < 10^(5+r) := by positivity
  have ha : 10^(9+r) ≤ x := by
    rw [show 9+r=4+(5+r) by omega,pow_add,← Nat.le_div_iff_mul_le hp,hr]
    exact hlo
  have hb : x < 10^(9+r+1) := by
    rw [show 9+r+1=5+(5+r) by omega,pow_add 10 5 (5+r),← Nat.div_lt_iff_lt_mul hp,hr]
    exact hhi
  have e : x / 10^(numDigits x-2) = c / 100000000 := by
    rw [numDigits_eq ha hb,show 9+r+1-2=5+r+3 by omega,pow_add 10 (5+r) 3,
      ← Nat.div_div_eq_div_mul,hr,Nat.div_div_eq_div_mul]
    rfl
  unfold Signal flag
  rw [e, Bool.and_eq_true]
  have h1 : ∀ a b, Nat.beq a b = true ↔ a = b :=
    fun _ _ => ⟨Nat.eq_of_beq_eq_true, fun h => by rw [h]; exact Nat.beq_refl _⟩
  rw [h1,h1]
  change (c / 100000000 = 87 ∧ c % 100 = 78) ↔ _
  have : x % 100 = c % 100 := by omega
  rw [this]

/-- Filter by rebuilding the search tree with only the selected elements. -/
def selectInto (b : Bool) (s : WSet) : WSet → WSet :=
  WSet.rec (fun acc => acc) (fun _ c _ l r acc =>
    l (r (Bool.rec acc (ins c acc) (flag c == b)))) s

theorem select_mem {a : ℕ} (b : Bool) (s t : WSet) :
    (s.Mem a ∧ flag a = b ∨ t.Mem a) → (selectInto b s t).Mem a := by
  induction s generalizing t with
  | nil => rintro (⟨h,_⟩ | h); exact h.elim; exact h
  | node l c r il ir =>
    intro h
    change (selectInto b l (selectInto b r (Bool.rec t (ins c t) (flag c == b)))).Mem a
    rcases h with ⟨(rfl|hl|hr),hb⟩|ht
    · apply il; right; apply ir; right
      rw [hb, beq_self_eq_true]
      exact mem_ins (Or.inl rfl)
    · exact il _ (Or.inl ⟨hl,hb⟩)
    · exact il _ (Or.inr (ir _ (Or.inl ⟨hr,hb⟩)))
    · apply il; right; apply ir; right
      cases (flag c == b)
      · exact ht
      · exact mem_ins (Or.inr ht)

/-- The fourth-step windows after starting in either of the two leading patterns. -/
def fourth : WSet :=
  next 5 5 (next 6 5 (next 6 6 (next 6 6 (init 5) nil) nil) nil) nil

theorem after_four {x : ℕ} (h : Cov x 6 (init 5)) : Cov (T^[4] x) 5 fourth := by
  have h1 := cov_next (v:=6) (by decide) (by decide) h
  have h2 := cov_next (v:=6) (by decide) (by decide) h1
  have h3 := cov_next (v:=5) (by decide) (by decide) h2
  exact cov_next (v:=5) (by decide) (by decide) h3

theorem first_four : safe 6 (init 5) [6,6,5,5] = true := by decide +kernel

theorem other : safe 5 (selectInto false fourth nil)
    [5,5,5,5,5,4,4,4,4,4,4,4,4,3,3,3,3,3,2,2,1,1,1] = true := by decide +kernel

theorem good : safe 5 (selectInto true fourth nil)
    [5,5,5,5,5,5,5,5,5,5,3,3,3,3,3,3,3,3,2,2,2,1] = true := by decide +kernel

theorem hit : ends 5 (selectInto true fourth nil) true
    [5,5,5,5,5,5,5,5,5,5,3,3,3,3,3,3,3,3,2,2,2,1,1] = true := by decide +kernel



theorem generic_window {x : ℕ} (h : Cov x 6 (init 5))
    (table : WSet) (h4 : Cov (T^[4] x) 5 table)
    (other : safe 5 (selectInto false table nil)
    [5,5,5,5,5,4,4,4,4,4,4,4,4,3,3,3,3,3,2,2,1,1,1] = true)
    (good : safe 5 (selectInto true table nil)
    [5,5,5,5,5,5,5,5,5,5,3,3,3,3,3,3,3,3,2,2,2,1] = true)
    (hit : ends 5 (selectInto true table nil) true
    [5,5,5,5,5,5,5,5,5,5,3,3,3,3,3,3,3,3,2,2,2,1,1] = true) :
    (∀ j, 1 ≤ j → j ≤ 26 → ¬10 ∣ T^[j] x) ∧
    (10 ∣ T^[27] x ↔ Signal (T^[4] x)) := by
  obtain ⟨c,hc,hm⟩ := h4
  have hi : Cov (T^[4] x) 5 (selectInto (flag c) table nil) :=
    ⟨c, select_mem (a:=c) (flag c) table nil (Or.inl ⟨hc,rfl⟩), hm⟩
  constructor
  · intro j hj hu
    by_cases hl : j ≤ 4
    · exact safe_sound first_four h j hj hl
    obtain ⟨i,rfl⟩ : ∃ i, j=i+4 := ⟨j-4,by omega⟩
    rw [Function.iterate_add_apply]
    cases he : flag c <;> rw [he] at hi
    · exact safe_sound other hi i (by omega) (by change i ≤ 23; omega)
    · exact safe_sound good hi i (by omega) (by change i ≤ 22; omega)
  · rw [← flag_iff hm,show 27 = 23+4 by decide, Function.iterate_add_apply]
    cases he : flag c <;> rw [he] at hi
    · exact iff_of_false (safe_sound other hi 23 (by decide) (by decide)) (by decide)
    · have heq := ends_sound hit hi
      simp only [List.length_cons, List.length_nil] at heq
      exact iff_of_true (heq.mpr trivial) rfl

theorem diagnostic_window {x : ℕ} (h : Cov x 6 (init 5)) :
    (∀ j, 1 ≤ j → j ≤ 26 → ¬10 ∣ T^[j] x) ∧
    (10 ∣ T^[27] x ↔ Signal (T^[4] x)) :=
  generic_window h fourth (after_four h) other good hit

theorem starting_window {m : ℕ} (hd : 12 ≤ numDigits (T m)) (hz : 10^5 ∣ T m) :
    Cov (T m) 6 (init 5) := by
  have hm : m ≠ 0 := by
    intro h
    subst m
    simp [numDigits,T,rev] at hd
  let w := Nat.log 10 m
  have h1 : 10^w ≤ m := Nat.pow_log_le_self _ hm
  have h2 : m < 10^(w+1) := Nat.lt_pow_succ_log_self (by decide) _
  have hr : rev m < 10^(w+1) := by rw [rev_eq h1 h2]; exact revW_lt _ _
  have hD : numDigits (T m) ≤ w+2 := by
    apply (Nat.digits_length_le_iff (b:=10) (k:=w+2) (by decide) _).2
    unfold T
    rw [pow_succ 10 (w+1)]
    omega
  obtain ⟨r,er⟩ : ∃ r, w=2*4+1+r := ⟨w-9,by omega⟩
  rw [er] at h1 h2
  rw [show 2*4+1+r+1=2*4+2+r by omega] at h2
  exact cov_init (i:=4) (j:=4) (r:=r) le_rfl (by omega) h1 h2 hz

/-- The first return after at least five zeros is predicted at step four.
This only assumes that the image has at least twelve digits. -/
theorem diagnostic {m : ℕ} (hd : 12 ≤ numDigits (T m)) (hz : 10^5 ∣ T m) :
    (∀ j, 1 ≤ j → j ≤ 26 → ¬10 ∣ T^[j] (T m)) ∧
    (10 ∣ T^[27] (T m) ↔ Signal (T^[4] (T m))) :=
  diagnostic_window (starting_window hd hz)

/-- The version with exactly the source hypotheses for k ≥ 5. -/
theorem diagnostic_source {m k : ℕ} (hk : 5 ≤ k) (hd : 2*k+2 ≤ numDigits (T m))
    (hz : EndsInExactly (T m) k) :
    (∀ j, 1 ≤ j → j ≤ 26 → ¬10 ∣ T^[j] (T m)) ∧
    (10 ∣ T^[27] (T m) ↔ Signal (T^[4] (T m))) :=
  diagnostic (by omega) (dvd_trans (pow_dvd_pow 10 hk) hz.1)

#print axioms diagnostic
#print axioms diagnostic_source

end
end Dec26.D30R1Diagnostic




