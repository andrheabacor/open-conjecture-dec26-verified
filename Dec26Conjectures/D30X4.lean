import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# An explicit inverse for the Angelini–Hasler digit-sum sequence

OEIS A167152, problem (4), https://oeis.org/A167152.
The definitions and construction through lex_first adapt the A167154
statement and proof by @retiredrats, lefttosolve2/open-math-agents,
proofs/oeis-a167154.lean, blob 6891974a9f815be872c3226439acc2118acb2ff6,
Left to Solve (https://lefttosolve.com)
Copyright 2026 Guillaume Baud and the Left to Solve contributors.
Apache-2.0 (https://www.apache.org/licenses/LICENSE-2.0).
Changes include imports, namespace, documentation, and removal of the gap proof.
See also @pat198707, open-math-agents PR 111509 on the forward rule.
The inverse, counting argument and index formula below are separate work.

To use the answer, see indexFor, inverse_formula, question_four and all_indices.
The floor sum uses the decimal operation cut_digits and no values of the sequence.
The proof of balance explains why rounding down gives an exact answer.
-/

namespace D30X4

/-- A positive injective sequence indexed from one, satisfying the digit-sum equation. -/
def Valid (a : ℕ → ℕ) : Prop :=
  (∀ n, 0 < n → 0 < a n) ∧ Set.InjOn a {n | 0 < n} ∧
    ∀ n, 0 < n → a n = (Nat.digits 10 (a (a n))).sum

/-- Among all valid continuations of each prefix, this sequence chooses the least next term. -/
def IsLexEarliest (a : ℕ → ℕ) : Prop :=
  Valid a ∧ ∀ b : ℕ → ℕ, Valid b → ∀ n, 0 < n →
    (∀ i, 0 < i → i < n → b i = a i) → a n ≤ b n

open scoped Classical

/-- Decimal digit sum. -/
private abbrev ds (n : ℕ) := (Nat.digits 10 n).sum

/-- Least nonnegative integer with decimal digit sum n. -/
def leastDS (n : ℕ) : ℕ :=
  if n < 10 then n else 10 * leastDS (n-9) + 9
termination_by n
decreasing_by omega

private theorem least_small {n : ℕ} (h : n < 10) : leastDS n = n := by
  rw [leastDS, ite_eq_left h]

private theorem least_large {n : ℕ} (h : 10 ≤ n) : leastDS n = 10*leastDS (n-9)+9 := by
  rw [leastDS, ite_eq_right (by omega)]

private theorem ds_split (x : ℕ) : ds x = x % 10 + ds (x/10) := by
  by_cases h : x=0
  · simp [h, ds]
  · unfold ds
    rw [Nat.digits_eq_cons_digits_div (by decide : 1 < 10) h, List.sum_cons]

private theorem ds_small {n : ℕ} (h : n < 10) : ds n=n := by
  rw [ds_split, Nat.mod_eq_of_lt h, Nat.div_eq_of_lt h]
  simp [ds]

private theorem ds_drop {n : ℕ} (h : 10 ≤ n) : ds n + 9 ≤ n := by
  have H := Nat.digit_sum_le 10 (n/10)
  change ds (n/10) ≤ n/10 at H
  rw [ds_split]
  omega

private theorem least_step (n : ℕ) : leastDS n < leastDS (n+1) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases h : n < 9
    · rw [least_small (by omega : n < 10), least_small (by omega : n+1 < 10)]
      omega
    by_cases h' : n=9
    · subst n
      change leastDS 9 < leastDS 10
      rw [least_small (by decide), least_large (by decide)]
      change 9 < 10 * leastDS 1 + 9
      rw [least_small (by decide)]
      decide
    rw [least_large (by omega : 10≤n), least_large (by omega : 10≤n+1)]
    have H := ih (n-9) (by omega)
    rw [show n+1-9=n-9+1 by omega]
    omega

private theorem increasing : StrictMono leastDS := strictMono_nat_of_lt_succ least_step

private theorem least_far {n : ℕ} (h : 10 ≤ n) : n+2 < leastDS n := by
  have lb : n-9 ≤ leastDS (n-9) := increasing.id_le _
  rw [least_large h]
  omega

private theorem ends_nine {n : ℕ} (h : 10 ≤ n) : leastDS n % 10 = 9 := by
  rw [least_large h]
  omega

private theorem prescribed (n : ℕ) : ds (leastDS n)=n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases h : n < 10
    · rw [least_small h, ds_small h]
    rw [least_large (by omega), ds_split]
    have I := ih (n-9) (by omega)
    simp only [Nat.mul_add_mod_self_left, Nat.reduceMod, Nat.mul_add_div (by decide : 0 < 10),
      Nat.reduceDiv, Nat.add_zero]
    omega

private theorem minimal (x : ℕ) : leastDS (ds x) ≤ x := by
  induction x using Nat.strong_induction_on with
  | ind x ih =>
    by_cases h : ds x < 10
    · rw [least_small h]
      exact Nat.digit_sum_le 10 x
    have H := Nat.digit_sum_le 10 x
    change ds x ≤ x at H
    have I := ih (x/10) (by omega)
    have S := ds_split x
    rw [least_large (by omega)]
    by_cases e : x%10=9
    · rw [show ds x-9=ds (x/10) by omega]
      omega
    · have lt := increasing (show ds x-9 < ds (x/10) by omega)
      omega

/-- The forward rule of A167152, with irrelevant value zero at index zero. -/
private noncomputable def a (n : ℕ) : ℕ :=
  if n < 10 then n
  else if ∃ i : Fin n, 0 < i.val ∧ a i.val = n then leastDS n
  else if ∃ i : Fin n, 0 < i.val ∧ a i.val = n+1 then n+2 else n+1
termination_by n
decreasing_by all_goals exact Fin.isLt _

/-- x has already appeared before index n. -/
private def Used (n x : ℕ) : Prop := ∃ i : ℕ, 0 < i ∧ i < n ∧ a i=x

private theorem used_fin (n x : ℕ) : (∃ i : Fin n, 0 < i.val ∧ a i.val=x) ↔ Used n x := by
  constructor
  · rintro ⟨i,hi,e⟩
    exact ⟨i,hi,i.isLt,e⟩
  · rintro ⟨i,hi,lt,e⟩
    exact ⟨⟨i,lt⟩,hi,e⟩

private theorem formula (n : ℕ) :
    a n = if n < 10 then n else if Used n n then leastDS n
      else if Used n (n+1) then n+2 else n+1 := by
  rw [a]
  simp only [used_fin]

private theorem at_small {n : ℕ} (h : n < 10) : a n = n := by
  rw [formula, ite_eq_left h]

private theorem at_used {n : ℕ} (h : 10 ≤ n) (u : Used n n) : a n = leastDS n := by
  rw [formula, ite_eq_right (by omega), ite_eq_left u]

private theorem at_fresh {n : ℕ} (h : 10 ≤ n) (u : ¬ Used n n) :
    a n = if Used n (n+1) then n+2 else n+1 := by
  rw [formula, ite_eq_right (by omega), ite_eq_right u]

private theorem fresh_bounds {n : ℕ} (h : 10 ≤ n) (u : ¬ Used n n) :
    n < a n ∧ a n ≤ n+2 := by
  rw [at_fresh h u]
  split <;> omega

private theorem grows {n : ℕ} (h : 10 ≤ n) : n < a n := by
  by_cases u : Used n n
  · rw [at_used h u]
    have := least_far h
    omega
  · exact (fresh_bounds h u).1

private theorem grows_weak (n : ℕ) : n ≤ a n := by
  by_cases h : n < 10
  · rw [at_small h]
  · exact (grows (by omega)).le

private theorem older {j n x : ℕ} (u : Used j x) (h : j ≤ n) : Used n x := by
  obtain ⟨i,hi,hij,e⟩ := u
  exact ⟨i,hi,lt_of_lt_of_le hij h,e⟩

private theorem far_last {i : ℕ} (h : i+2 < a i) : a i % 10 = 9 := by
  by_cases hi : i < 10
  · rw [at_small hi] at h
    omega
  by_cases u : Used i i
  · rw [at_used (by omega) u]
    exact ends_nine (by omega)
  · have := (fresh_bounds (by omega) u).2
    omega

private theorem skipped_last {n : ℕ} (fresh : ¬ Used n n) (skip : Used n (n+1)) :
    (n+1)%10=9 := by
  obtain ⟨i,hi,lt,e⟩ := skip
  by_cases size : i+2 < a i
  · simpa only [e] using far_last size
  have adj : i+1=n := by omega
  by_cases h : i < 10
  · rw [at_small h] at e
    omega
  by_cases u : Used i i
  · rw [at_used (by omega) u] at size
    exact (size (least_far (by omega))).elim
  rw [at_fresh (by omega) u] at e
  split at e
  next v =>
    have v' : Used i n := adj ▸ v
    exact (fresh (older v' lt.le)).elim
  next => omega

private theorem distinct_before {i n : ℕ} (hi : 0 < i) (hin : i < n) :
    a i ≠ a n := by
  intro eq
  by_cases h : n < 10
  · rw [at_small h, at_small (by omega)] at eq
    omega
  have hn : 10 ≤ n := by omega
  by_cases un : Used n n
  · rw [at_used hn un] at eq
    by_cases small : i < 10
    · rw [at_small small] at eq
      have := least_far hn
      omega
    by_cases ui : Used i i
    · rw [at_used (by omega) ui] at eq
      exact (increasing hin).ne eq
    · have lo := (fresh_bounds (by omega) ui).2
      have hi' := least_far hn
      omega
  · rw [at_fresh hn un] at eq
    split at eq
    next v =>
      have e := skipped_last un v
      have f := far_last (show i+2 < a i by omega)
      omega
    next v => exact v ⟨i,hi,hin,eq⟩

private theorem valid : Valid a := by
  refine ⟨fun n hn => lt_of_lt_of_le hn (grows_weak n), ?_, ?_⟩
  · intro i hi n hn e
    change 0 < i at hi
    change 0 < n at hn
    rcases lt_trichotomy i n with lt | eq | gt
    · exact (distinct_before hi lt e).elim
    · exact eq
    · exact (distinct_before hn gt e.symm).elim
  · intro n hn
    change a n = ds (a (a n))
    by_cases h : n < 10
    · rw [at_small h, at_small h, ds_small h]
    · have gt := grows (show 10 ≤ n by omega)
      rw [at_used (show 10 ≤ a n by omega) (show Used (a n) (a n) from ⟨n,hn,gt,rfl⟩), prescribed]

private theorem lex_first : IsLexEarliest a := by
  refine ⟨valid, ?_⟩
  intro b vb n hn pre
  have bn := vb.1 n hn
  have not_old : ¬ Used n (b n) := by
    rintro ⟨i,hi,lt,e⟩
    have same : b i = b n := (pre i hi lt).trans e
    exact lt.ne (vb.2.1 (show i ∈ {j : ℕ | 0 < j} from hi) hn same)
  by_cases small : n < 10
  · rw [at_small small]
    by_contra! h
    exact not_old ⟨b n,bn,h,at_small (by omega)⟩
  have big : 10 ≤ n := by omega
  by_cases used : Used n n
  · obtain ⟨i,hi,lt,e⟩ := used
    have selected : b i=n := (pre i hi lt).trans e
    have dig := vb.2.2 i hi
    rw [selected] at dig
    rw [at_used big ⟨i,hi,lt,e⟩]
    exact (congrArg leastDS dig).le.trans (minimal (b n))
  · have gt : n < b n := by
      by_contra! le
      have self := vb.2.2 n hn
      change b n = ds (b (b n)) at self
      by_cases eq : b n=n
      · rw [eq,eq] at self
        have drop := ds_drop big
        omega
      have lt : b n < n := by omega
      rw [pre (b n) bn lt] at self
      by_cases hs : b n < 10
      · exact not_old ⟨b n,bn,lt,at_small hs⟩
      have fr : ¬ Used (b n) (b n) := fun u => not_old (older u lt.le)
      have bounds := fresh_bounds (show 10 ≤ b n by omega) fr
      have drop := ds_drop (show 10 ≤ a (b n) by omega)
      omega
    rw [at_fresh big used]
    split
    next v =>
      have ne : b n ≠ n+1 := fun e => not_old (e ▸ v)
      omega
    next => omega

/- End of adapted construction. -/

/-- A digit calculation giving the largest possible digit sum at or below x. -/
def cut (x : ℕ) : ℕ :=
  if x < 10 then x else 9 + cut ((x-9)/10)
termination_by x
decreasing_by omega

private theorem cut_spec (x i : ℕ) : i ≤ cut x ↔ leastDS i ≤ x := by
  induction x using Nat.strong_induction_on generalizing i with
  | ind x ih =>
    rw [cut]
    split
    next h =>
      by_cases e : i < 10
      · rw [least_small e]
      have : i ≤ leastDS i := increasing.id_le i
      omega
    next h =>
      by_cases e : i < 10
      · rw [least_small e]
        omega
      rw [least_large (by omega)]
      have hh := ih ((x-9)/10) (by omega) (i-9)
      omega

private theorem cut_drop {x : ℕ} (h : 10 ≤ x) : cut x < x := by
  have t := (cut_spec x (cut x)).mp le_rfl
  by_cases e : cut x < 10
  · omega
  have := least_far (show 10 ≤ cut x by omega)
  omega

/-- A remote value is produced by an index that had itself been hit earlier. -/
private def Remote (x : ℕ) : Prop :=
  ∃ i, 10 ≤ i ∧ Used i i ∧ leastDS i = x

/-- An unmatched fresh index at the end of [10,n] has its partner still ahead. -/
private def Pending (n : ℕ) : Prop :=
  ∃ i, 10 ≤ i ∧ i ≤ n ∧ ¬ Used i i ∧ n < a i

/-- Count the indices hit before their own turn. The first nine never are. -/
private noncomputable def hits : ℕ → ℕ
  | 0 => 0
  | x+1 => hits x + if Used (x+1) (x+1) then 1 else 0

private theorem no_early {n : ℕ} (h : n < 10) : ¬ Used n n := by
  rintro ⟨i,_,hi,e⟩
  rw [at_small (by omega)] at e
  omega

private theorem initial {n : ℕ} (h : n < 10) : hits n = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [hits, ite_eq_right (no_early h), ih (by omega), Nat.add_zero]

private theorem remote_step {n : ℕ} (hn : 9 ≤ n) :
    hits (cut (n+1)) = hits (cut n) + if Remote (n+1) then 1 else 0 := by
  have base : 9 ≤ cut n := (cut_spec n 9).mpr (by rw [least_small (by decide)]; omega)
  have lo : cut n ≤ cut (n+1) := (cut_spec _ _).mpr
    (Nat.le_succ_of_le ((cut_spec n _).mp le_rfl))
  have out : n < leastDS (cut n + 1) := by
    exact Nat.lt_of_not_ge fun h => by have := (cut_spec _ _).mpr h; omega
  by_cases e : cut (n+1) = cut n
  · have no : ¬ Remote (n+1) := by
      rintro ⟨i,_,_,hi⟩
      have H := (cut_spec (n+1) i).mpr hi.le
      rw [e, cut_spec, hi] at H
      omega
    rw [e, ite_eq_right no, Nat.add_zero]
  have bound := (cut_spec (n+1) (cut (n+1))).mp le_rfl
  have l : cut n + 1 ≤ cut (n+1) := by omega
  have t := increasing.monotone l
  have eq : leastDS (cut n + 1) = n+1 := by omega
  have s : cut (n+1) = cut n + 1 := increasing.injective (by omega)
  have iff' : Remote (n+1) ↔ Used (cut n + 1) (cut n + 1) := by
    constructor
    · rintro ⟨i,_,hu,hi⟩
      rwa [← increasing.injective (hi.trans eq.symm)]
    · exact fun hu => ⟨_, by omega, hu, eq⟩
  rw [s, hits, propext iff']


private theorem remote_used {n : ℕ} (r : Remote (n+1)) : Used n (n+1) := by
  obtain ⟨i,h,u,e⟩ := r
  have := least_far h
  exact ⟨i, by omega, by omega, (at_used h u).trans e⟩

private theorem skip_remote {n : ℕ} (f : ¬ Used n n) (s : Used n (n+1)) :
    Remote (n+1) := by
  obtain ⟨i,_,lt,e⟩ := s
  by_cases h : i < 10
  · rw [at_small h] at e
    omega
  have hi : 10 ≤ i := by omega
  by_cases u : Used i i
  · exact ⟨i,hi,u,(at_used hi u).symm.trans e⟩
  rw [at_fresh hi u] at e
  split at e
  next v =>
    have V : i+1 = n := by omega
    rw [V] at v
    exact (f (older v lt.le)).elim
  next => omega

private theorem next_hit {n : ℕ} :
    Used (n+1) (n+1) ↔ Remote (n+1) ∨ Pending n := by
  constructor
  · rintro ⟨i,_,lt,e⟩
    by_cases h : i < 10
    · rw [at_small h] at e
      omega
    have hi : 10 ≤ i := by omega
    by_cases u : Used i i
    · exact Or.inl ⟨i,hi,u,(at_used hi u).symm.trans e⟩
    exact Or.inr ⟨i,hi,by omega,u,by omega⟩
  · rintro (r | ⟨i,h,le,f,gt⟩)
    · exact older (remote_used r) (by omega)
    by_cases e : a i = n+1
    · exact ⟨i,by omega,by omega,e⟩
    have b := fresh_bounds h f
    have ie : i = n := by omega
    subst i
    rw [at_fresh h f] at e
    split at e
    next s => exact older s (by omega)
    next => exact (e rfl).elim

private theorem next_pending {n : ℕ} (hn : 9 ≤ n) :
    Pending (n+1) ↔ ¬ Used (n+1) (n+1) ∨ (Pending n ∧ Remote (n+1)) := by
  constructor
  · rintro ⟨i,h,le,f,gt⟩
    by_cases e : i = n+1
    · subst i
      exact Or.inl f
    have b := fresh_bounds h f
    have ie : i = n := by omega
    subst i
    refine Or.inr ⟨⟨n,h,le_rfl,f,by omega⟩, ?_⟩
    rw [at_fresh h f] at gt
    split at gt
    next s => exact skip_remote f s
    next => omega
  · rintro (f | ⟨⟨i,h,le,f,gt⟩,r⟩)
    · exact ⟨n+1,by omega,le_rfl,f,grows (by omega)⟩
    obtain ⟨j,hj,u,e⟩ := r
    have eq := (at_used hj u).trans e
    have ne : a i ≠ n+1 := by
      intro hi
      have same := valid.2.1 (show i ∈ {l : ℕ | 0 < l} from by change 0 < i; omega)
        (show j ∈ {l : ℕ | 0 < l} from by change 0 < j; omega) (hi.trans eq.symm)
      subst j
      contradiction
    exact ⟨i,h,by omega,f,by omega⟩

/-- Away from remote values, indices pair up, fresh then hit. Only the
last pair may be incomplete, accounted for by the last indicator. -/
private theorem balance (n : ℕ) (hn : 9 ≤ n) :
    n-9 + hits (cut n) = 2 * hits n + if Pending n then 1 else 0 := by
  induction n, hn using Nat.le_induction with
  | base =>
    have no : ¬ Pending 9 := by rintro ⟨i,h,le,_⟩; omega
    rw [cut, ite_eq_left (by decide), initial (by decide), ite_eq_right no]
  | succ n hn ih =>
    rw [remote_step hn, hits.eq_2]
    by_cases p : Pending n <;> by_cases r : Remote (n+1) <;>
      simp only [next_pending hn, next_hit, p, r, not_true_eq_false, not_false_eq_true,
        or_true, or_false, and_true, and_false, ite_true, ite_false] at ih ⊢ <;> omega

private theorem hits_rule (x : ℕ) :
    hits x = (hits (cut x) + (x-9)) / 2 := by
  by_cases h : x < 10
  · rw [cut, ite_eq_left h, initial h]
    omega
  have H := balance x (by omega)
  split at H <;> omega

/-- A finite floor sum with d terms. The successive arguments depend only on
the decimal digits of x, never on the Angelini–Hasler sequence. -/
def floorSum (d x : ℕ) : ℕ :=
  (∑ i ∈ Finset.range d, (cut^[i] x - 9) * 2^(d-(i+1))) / 2^d

private theorem floor_step (d x : ℕ) :
    floorSum (d+1) x = (floorSum d (cut x) + (x-9)) / 2 := by
  unfold floorSum
  rw [Finset.sum_range_succ', Nat.pow_succ 2 d, ← Nat.div_div_eq_div_mul]
  simp only [Function.iterate_zero_apply, Function.iterate_succ_apply,
    Nat.add_sub_add_right, Nat.add_sub_cancel]
  rw [Nat.add_mul_div_right _ _ (Nat.pow_pos (by decide : 0 < 2))]

private theorem floor_hits (d x : ℕ) (h : cut^[d] x < 10) : floorSum d x = hits x := by
  induction d generalizing x with
  | zero =>
    change x < 10 at h
    rw [initial h]
    simp [floorSum]
  | succ d ih =>
    rw [Function.iterate_succ_apply] at h
    rw [floor_step, ih _ h, ← hits_rule]

private theorem enough (d x : ℕ) (h : x ≤ d) : cut^[d] x < 10 := by
  induction d generalizing x with
  | zero => simpa using (show x < 10 by omega)
  | succ d ih =>
    rw [Function.iterate_succ_apply]
    by_cases small : x < 10
    · rw [cut, ite_eq_left small]
      simpa [Function.iterate_fixed (show cut x = x by rw [cut, ite_eq_left small]) d] using small
    have := cut_drop (show 10 ≤ x by omega)
    exact ih _ (by omega)

/-- Explicit rank of the hits through x. Using x terms is a uniform bound.
The sum can stop much earlier, as proved by short_sum. -/
def rank (x : ℕ) : ℕ := floorSum x x

private theorem rank_eq (x : ℕ) : rank x = hits x :=
  floor_hits x x (enough x x le_rfl)

/-- Stop as soon as the iterated digit bound is a single digit. -/
theorem short_sum (d x : ℕ) (h : cut^[d] x < 10) : floorSum d x = rank x :=
  (floor_hits d x h).trans (rank_eq x).symm

/-- The explicit rank jumps at n. -/
def jump (n : ℕ) : Prop := rank (n-1) < rank n

private theorem jump_iff (n : ℕ) : jump n ↔ Used n n := by
  unfold jump
  rw [rank_eq, rank_eq]
  cases n with
  | zero => simp [no_early (by decide : 0 < 10)]
  | succ n =>
    rw [Nat.add_sub_cancel, hits.eq_2]
    by_cases h : Used (n+1) (n+1) <;> simp [h]

private theorem cut_exact {i v : ℕ} (e : leastDS i = v) : cut v = i := by
  have lo := (cut_spec v i).mpr e.le
  have hi := (cut_spec v (cut v)).mp le_rfl
  by_contra ne
  have := increasing (show i < cut v by omega)
  omega

/-- Test whether a value is already reserved by a hit, using only its digits and the sum. -/
def reserved (v : ℕ) : Prop := jump (cut v) ∧ leastDS (cut v) = v

private theorem reserved_iff (v : ℕ) : reserved v ↔ Remote v := by
  unfold reserved
  rw [jump_iff]
  constructor
  · rintro ⟨u,e⟩
    exact ⟨cut v, Nat.le_of_not_gt (fun h => no_early h u),u,e⟩
  · rintro ⟨i,_,u,e⟩
    rw [cut_exact e]
    exact ⟨u,e⟩


/-- A short evaluation of the explicit sum. Each call removes all but the
digit-sum information of the argument. -/
def fastRank (x : ℕ) : ℕ :=
  if h : x < 10 then 0 else (fastRank (cut x) + (x-9)) / 2
termination_by x
decreasing_by exact cut_drop (by omega)

/-- Correctness of the short evaluation for every argument. -/
theorem fastRank_eq (x : ℕ) : fastRank x = rank x := by
  rw [rank_eq]
  induction x using Nat.strong_induction_on with
  | ind x ih =>
    rw [fastRank]
    split
    next h => exact (initial h).symm
    next h =>
      rw [ih _ (cut_drop (by omega)), ← hits_rule]

instance (n : ℕ) : Decidable (jump n) :=
  decidable_of_iff (fastRank (n-1) < fastRank n) (by simp only [fastRank_eq, jump])

instance (v : ℕ) : Decidable (reserved v) := by
  unfold reserved
  infer_instance

/-- Given the target v, return its unique positive index in A167152,
or zero if it never occurs. No earlier sequence terms are needed. -/
def indexFor (v : ℕ) : ℕ :=
  if v < 10 then v
  else if reserved v then cut v
  else if jump v then (if jump (v-1) then v-2 else v-1)
  else 0

private theorem fresh_not_reserved {n : ℕ} (h : 10 ≤ n) (f : ¬ Used n n) :
    ¬ reserved (a n) := by
  rw [reserved_iff]
  rintro ⟨i,hi,u,e⟩
  have eq := (at_used hi u).trans e
  have same := valid.2.1 (show i ∈ {l : ℕ | 0 < l} from by change 0 < i; omega)
    (show n ∈ {l : ℕ | 0 < l} from by change 0 < n; omega) eq
  subst i
  contradiction

private theorem index_a (n : ℕ) (hn : 0 < n) : indexFor (a n) = n := by
  by_cases small : n < 10
  · rw [at_small small, indexFor, ite_eq_left small]
  have h : 10 ≤ n := by omega
  have lt := grows h
  rw [indexFor, ite_eq_right (by omega)]
  by_cases u : Used n n
  · have e := (at_used h u).symm
    have r := (reserved_iff (a n)).mpr ⟨n,h,u,e⟩
    rw [ite_eq_left r, cut_exact e]
  have j := (jump_iff (a n)).mpr ⟨n,hn,lt,rfl⟩
  rw [ite_eq_right (fresh_not_reserved h u), ite_eq_left j, at_fresh h u]
  by_cases s : Used n (n+1)
  · have t := (jump_iff (n+1)).mpr (older s (by omega))
    rw [ite_eq_left s, show n+2-1 = n+1 by omega, ite_eq_left t]
    omega
  · have t := mt (jump_iff n).mp u
    rw [ite_eq_right s, Nat.add_sub_cancel, ite_eq_right t]

private theorem index_spec (n v : ℕ) (hn : 0 < n) :
    a n = v ↔ indexFor v = n := by
  constructor
  · rintro rfl
    exact index_a n hn
  intro e
  by_cases small : v < 10
  · rw [indexFor, ite_eq_left small] at e
    rw [← e, at_small small]
  have u : Used v v := by
    by_contra f
    have nr : ¬ reserved v := by
      rw [reserved_iff]
      rintro ⟨i,h,u,eq⟩
      have := least_far h
      exact f ⟨i,by omega,by omega,(at_used h u).trans eq⟩
    rw [indexFor, ite_eq_right small, ite_eq_right nr, ite_eq_right (mt (jump_iff v).mp f)] at e
    omega
  obtain ⟨i,hi,_,eq⟩ := u
  have d := index_a i hi
  rw [eq,e] at d
  exact d.symm ▸ eq

private theorem unique_at {b : ℕ → ℕ} (hb : IsLexEarliest b) (n : ℕ) (hn : 0 < n) :
    b n = a n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    exact le_antisymm (hb.2 a valid n hn (fun i hi lt => (ih i lt hi).symm))
      (lex_first.2 b hb.1 n hn (fun i hi lt => ih i lt hi))

/-- The sequence being inverted exists. -/
theorem exists_sequence : ∃ b : ℕ → ℕ, IsLexEarliest b := ⟨a,lex_first⟩

/-- The index formula works for every target. A zero result means absence,
because indices start at one. This also covers exponent zero. -/
theorem inverse_formula {b : ℕ → ℕ} (hb : IsLexEarliest b) (n v : ℕ) (hn : 0 < n) :
    b n = v ↔ indexFor v = n := by
  rw [unique_at hb n hn]
  exact index_spec n v hn


private theorem plus_nine (x : ℕ) : leastDS (x+9) + 1 = (leastDS x + 1)*10 := by
  by_cases h : x = 0
  · subst x
    rw [least_small (by decide), least_small (by decide)]
  rw [least_large (show 10 ≤ x+9 by omega), Nat.add_sub_cancel]
  omega

private theorem least_block (k j : ℕ) (hj : j ≤ 9) :
    leastDS (9*k+j) + 1 = (j+1)*10^k := by
  induction k with
  | zero => simp [least_small (show j < 10 by omega)]
  | succ k ih =>
    rw [show 9*(k+1)+j = (9*k+j)+9 by omega, plus_nine, ih, Nat.pow_succ, Nat.mul_assoc]

/-- Closed form for the least number with digit sum i. -/
theorem least_digits (i : ℕ) : leastDS i + 1 = (i%9+1)*10^(i/9) := by
  have h := least_block (i/9) (i%9) (by omega)
  rwa [show 9*(i/9)+i%9 = i by omega] at h

/-- If x+1 has leading digit j+1 and k further digits, cut x is 9k+j.
Thus the summands in the inverse formula need just ordinary decimal digits. -/
theorem cut_digits (x k j r : ℕ) (hj : j < 9) (hr : r < 10^k)
    (hx : x+1 = (j+1)*10^k + r) : cut x = 9*k+j := by
  have lo := least_block k j (by omega)
  have hi := least_block k (j+1) (by omega)
  rw [Nat.add_mul (j+1) 1, Nat.one_mul, ← Nat.add_assoc] at hi
  have h₁ := (cut_spec x (9*k+j)).mpr (by omega)
  have h₂ : ¬ (9*k+j+1 ≤ cut x) := by rw [cut_spec]; omega
  omega

private theorem nines (v : ℕ) :
    (∃ m k : ℕ, 0 < m ∧ 0 < k ∧ v = m*10^k-1) ↔ v%10 = 9 := by
  constructor
  · rintro ⟨m,k,hm,hk,rfl⟩
    obtain ⟨d,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    rw [Nat.pow_succ, ← Nat.mul_assoc]
    have : 0 < m*10^d := Nat.mul_pos hm (Nat.pow_pos (by decide))
    omega
  · intro h
    exact ⟨v/10+1,1,by omega,by decide,by rw [pow_one]; omega⟩

/-- A167152 question 4 for a specified multiplier and exponent, with zero
returned by indexFor for an absent value. -/
theorem question_four {b : ℕ → ℕ} (hb : IsLexEarliest b) (n m k : ℕ) (hn : 0 < n) :
    b n = m * 10^k - 1 ↔ indexFor (m * 10^k - 1) = n :=
  inverse_formula hb n _ hn

/-- A167152 question 4 as a test on n alone, allowing any positive
multiplier and positive exponent. This includes the small, unforced
outputs that end in 9. -/
theorem all_indices {b : ℕ → ℕ} (hb : IsLexEarliest b) (n : ℕ) (hn : 0 < n) :
    (∃ m k : ℕ, 0 < m ∧ 0 < k ∧ b n = m*10^k-1) ↔
    n = 9 ∨ (10 ≤ n ∧ (jump n ∨ (n%10 = 8 ∧ ¬ reserved (n+1)))) := by
  rw [nines, unique_at hb n hn, jump_iff, reserved_iff]
  by_cases small : n < 10
  · rw [at_small small]
    omega
  have h : 10 ≤ n := by omega
  by_cases u : Used n n
  · rw [at_used h u]
    exact iff_of_true (ends_nine h) (Or.inr ⟨h,Or.inl u⟩)
  rw [at_fresh h u]
  by_cases s : Used n (n+1)
  · rw [ite_eq_left s]
    have := skipped_last u s
    simp [u, skip_remote u s]
    omega
  have nr : ¬ Remote (n+1) := mt remote_used s
  rw [ite_eq_right s]
  simp only [u, nr, not_false_eq_true, and_true, false_or]
  omega


/-- The jump test is true precisely at indices hit by a previous output.
In particular, it is independent of any choice of sequence at index zero. -/
theorem jump_correct {b : ℕ → ℕ} (hb : IsLexEarliest b) (n : ℕ) :
    jump n ↔ ∃ i, 0 < i ∧ i < n ∧ b i = n := by
  rw [jump_iff]
  constructor
  · rintro ⟨i,hi,lt,e⟩
    exact ⟨i,hi,lt,(unique_at hb i hi).trans e⟩
  · rintro ⟨i,hi,lt,e⟩
    exact ⟨i,hi,lt,(unique_at hb i hi).symm.trans e⟩

#print axioms exists_sequence
#print axioms least_digits
#print axioms cut_digits
#print axioms short_sum
#print axioms fastRank_eq
#print axioms jump_correct
#print axioms inverse_formula
#print axioms question_four
#print axioms all_indices

end D30X4
