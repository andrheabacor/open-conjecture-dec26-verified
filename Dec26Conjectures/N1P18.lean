import Mathlib.Data.Finset.Card
import Mathlib.Order.Interval.Finset.Nat

/-!
# Zahlenschlacht, both games with the divisibility player moving last

Tim Rammenstein, On the Existence of Optimal Strategies in a Combinatorial Game,
arXiv:2508.00246v1, Section 4 (i) and (ii), 1 August 2025.
https://arxiv.org/html/2508.00246v1

On boards of size at least three, the player wanting divisibility makes the
deletion at odd sizes, the opponent at even sizes. Each deletion switches
parity. Thus A starts as required in both the original odd and reversed even
games. The only terminal boards reached have exactly two distinct numbers.
The proof of 'forced' is the intersection argument of Hajnal's lemma.
-/

open Finset

namespace N1P18

/-- No two distinct numbers in I have sum divisible by d. -/
def Free (d : ℕ) (I : Finset ℕ) : Prop :=
  ∀ x ∈ I, ∀ y ∈ I, x ≠ y → ¬ d ∣ x + y

/-- If the largest free sets have more than half the elements, they have a common
element. The proof tracks their intersection D and union U as more sets are added. -/
theorem forced (d k : ℕ) (s : Finset ℕ) (hs : s.card < 2 * k)
    (hu : ∀ I ⊆ s, Free d I → I.card ≤ k)
    (hx : ∃ I ⊆ s, Free d I ∧ I.card = k) :
    ∃ x ∈ s, ∀ I ⊆ s, Free d I → I.card = k → x ∈ I := by
  classical
  have step (n : ℕ) (D U : Finset ℕ) (hb : D.card ≤ n) (hd : D ⊆ U)
      (hU : U ⊆ s) (hc : 2 * k ≤ D.card + U.card)
      (hf : ∀ x ∈ D, ∀ y ∈ U, x ≠ y → ¬ d ∣ x + y) :
      ∃ x ∈ s, ∀ I ⊆ s, Free d I → I.card = k → x ∈ I := by
    induction n generalizing D U with
    | zero =>
      have := card_le_card hU
      omega
    | succ n ih =>
      have hpos : 0 < D.card := by
        have := card_le_card hU
        omega
      obtain ⟨x, hxD⟩ := card_pos.mp hpos
      by_cases h : ∀ I ⊆ s, Free d I → I.card = k → x ∈ I
      · exact ⟨x, hU (hd hxD), h⟩
      obtain ⟨I, hIs, hI, hIk, hxi⟩ :
          ∃ I ⊆ s, Free d I ∧ I.card = k ∧ x ∉ I := by
        apply Classical.byContradiction
        exact fun hn => h fun J hJ hF hK =>
          Classical.byContradiction fun ht => hn ⟨J, hJ, hF, hK, ht⟩
      have hlt : (D ∩ I).card < D.card :=
        card_lt_card ⟨inter_subset_left, fun he => hxi (mem_inter.mp (he hxD)).2⟩
      have hfree : Free d (D ∪ (U ∩ I)) := by
        intro a ha b hb' hab
        rcases mem_union.mp ha with ha | ha <;> rcases mem_union.mp hb' with hb' | hb'
        · exact hf a ha b (hd hb') hab
        · exact hf a ha b (mem_inter.mp hb').1 hab
        · rw [Nat.add_comm]
          exact hf b hb' a (mem_inter.mp ha).1 (Ne.symm hab)
        · exact hI a (mem_inter.mp ha).2 b (mem_inter.mp hb').2 hab
      have hbound := hu _ (union_subset (Subset.trans hd hU)
        (Subset.trans inter_subset_left hU)) hfree
      have count := card_union_add_card_inter D (U ∩ I)
      have eq : D ∩ (U ∩ I) = D ∩ I := by
        ext a
        simp only [mem_inter]
        exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, hd h.1, h.2⟩⟩
      rw [eq] at count
      have := card_union_add_card_inter U I
      refine ih (D ∩ I) (U ∪ I) (by omega) ?_ (union_subset hU hIs) (by omega) ?_
      · exact fun a ha => mem_union.mpr (.inr (mem_inter.mp ha).2)
      · intro a ha b hb' hab
        rcases mem_union.mp hb' with hb' | hb'
        · exact hf a (mem_inter.mp ha).1 b hb' hab
        · exact hI a (mem_inter.mp ha).2 b hb' hab
  obtain ⟨I, hI, hf, he⟩ := hx
  exact step I.card I I le_rfl (fun _ h => h) hI (by omega) hf

/-- The player seeking divisibility can force a win. On even boards the opponent
erases, on odd boards the divisibility player erases, and at two the pair decides. -/
def Wins (d : ℕ) (s : Finset ℕ) : Prop :=
  if 2 < s.card then
    if s.card % 2 = 0 then ∀ x ∈ s, Wins d (s.erase x)
    else ∃ x, ∃ _ : x ∈ s, Wins d (s.erase x)
  else ∃ x ∈ s, ∃ y ∈ s, x ≠ y ∧ d ∣ x + y
termination_by s.card
decreasing_by
  all_goals
    rw [card_erase_of_mem (by assumption)]
    omega

/-- Every subset without a divisible pair has at most half the board, rounded up. -/
def Bound (d : ℕ) (s : Finset ℕ) : Prop :=
  ∀ I ⊆ s, Free d I → 2 * I.card ≤ s.card + 1

private theorem bound_small (d : ℕ) (s : Finset ℕ) (h : s.card = 2) :
    Wins d s ↔ Bound d s := by
  rw [Wins, ite_eq_right (by omega)]
  constructor
  · rintro ⟨x, hx, y, hy, hxy, hdiv⟩ I hI hi
    have hne : I ≠ s := by
      rintro rfl
      exact hi x hx y hy hxy hdiv
    have := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hI, hne⟩)
    omega
  · intro b
    by_contra bad
    have hf : Free d s := fun x hx y hy hne hd => bad ⟨x, hx, y, hy, hne, hd⟩
    have := b s (Subset.refl _) hf
    omega

private theorem erase_bound (d : ℕ) (s : Finset ℕ) (h : 2 < s.card)
    (he : s.card % 2 = 0) : (∀ x ∈ s, Bound d (s.erase x)) ↔ Bound d s := by
  constructor
  · intro hall I hI hi
    by_cases hs : s ⊆ I
    · obtain rfl := Subset.antisymm hs hI
      obtain ⟨x, hx⟩ := card_pos.mp (by omega : 0 < s.card)
      have hh := hall x hx (s.erase x) (Subset.refl _)
        (fun a ha b hb => hi a (mem_of_mem_erase ha) b (mem_of_mem_erase hb))
      rw [card_erase_of_mem hx] at hh
      omega
    · obtain ⟨x, hx, hnot⟩ := not_subset.mp hs
      have hh := hall x hx I (subset_erase.mpr ⟨hI, hnot⟩) hi
      rw [card_erase_of_mem hx] at hh
      omega
  · intro hb x hx I hI hi
    have hh := hb I (Subset.trans hI (erase_subset x s)) hi
    rw [card_erase_of_mem hx]
    omega

private theorem choose_bound (d : ℕ) (s : Finset ℕ) (h : 2 < s.card)
    (he : s.card % 2 ≠ 0) : (∃ x ∈ s, Bound d (s.erase x)) ↔ Bound d s := by
  constructor
  · rintro ⟨x, hx, hb⟩ I hI hi
    have hh := hb (I.erase x) (erase_subset_erase x hI)
      (fun a ha b hB => hi a (mem_of_mem_erase ha) b (mem_of_mem_erase hB))
    rw [card_erase_of_mem hx] at hh
    by_cases hm : x ∈ I
    · rw [card_erase_of_mem hm] at hh
      omega
    · rw [erase_eq_of_notMem hm] at hh
      omega
  · intro hb
    let k := s.card / 2 + 1
    have hk : 2 * k = s.card + 1 := by unfold k; omega
    have hu : ∀ I ⊆ s, Free d I → I.card ≤ k := by
      intro I hI hi
      have := hb I hI hi
      omega
    have key : ∃ x ∈ s, ∀ I ⊆ s, Free d I → I.card = k → x ∈ I := by
      by_cases hex : ∃ I ⊆ s, Free d I ∧ I.card = k
      · exact forced d k s (by omega) hu hex
      · obtain ⟨x, hx⟩ := card_pos.mp (by omega : 0 < s.card)
        exact ⟨x, hx, fun I hI hi hc => (hex ⟨I, hI, hi, hc⟩).elim⟩
    obtain ⟨x, hx, hkey⟩ := key
    refine ⟨x, hx, ?_⟩
    intro I hI hi
    have hs := Subset.trans hI (erase_subset x s)
    have hl := hu I hs hi
    have hn : I.card ≠ k := fun hc => notMem_erase x s (hI (hkey I hs hi hc))
    rw [card_erase_of_mem hx]
    omega

/-- The exact criterion on every remaining board of at least two numbers. -/
theorem strategy (d : ℕ) (s : Finset ℕ) (h : 2 ≤ s.card) : Wins d s ↔ Bound d s := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases ht : 2 < s.card
    · have step (x : ℕ) (hx : x ∈ s) : Wins d (s.erase x) ↔ Bound d (s.erase x) := by
        apply ih _ (erase_ssubset hx)
        rw [card_erase_of_mem hx]
        omega
      rw [Wins, ite_eq_left ht]
      split
      next he =>
        rw [← erase_bound d s ht he]
        exact forall_congr' fun x => forall_congr' fun hx => step x hx
      next he =>
        rw [← choose_bound d s ht he]
        constructor
        · rintro ⟨x,hx,hw⟩
          exact ⟨x,hx,(step x hx).mp hw⟩
        · rintro ⟨x,hx,hw⟩
          exact ⟨x,hx,(step x hx).mpr hw⟩
    · exact bound_small d s (by omega)

/-- Keep the lower member of each pair of opposite non-self-inverse residues
in every full or partial block, and only the least positive representative
of each self-inverse residue that occurs. -/
def coreSet (n d : ℕ) : Finset ℕ :=
  (Icc 1 n).filter fun x =>
    2 * (x % d) ≤ d ∧ (x % d = 0 → x = d) ∧ (2 * (x % d) = d → x = x % d)

/-- Fold the upper half of each block down, collapsing each self-inverse
residue class to its least positive representative. -/
def foldResidue (d x : ℕ) : ℕ :=
  if x % d = 0 then d
  else if 2 * (x % d) = d then x % d
  else if 2 * (x % d) < d then x
  else (d - x % d) + d * (x / d)

private theorem sum_mod_cases {x y d : ℕ} (hd : 2 ≤ d) :
    d ∣ x + y ↔ x % d + y % d = 0 ∨ x % d + y % d = d := by
  have hx := Nat.mod_lt x (show 0 < d by omega)
  have hy := Nat.mod_lt y (show 0 < d by omega)
  rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod]
  by_cases h : x % d + y % d < d
  · rw [Nat.mod_eq_of_lt h]
    omega
  · rw [Nat.mod_eq_sub_mod (Nat.le_of_not_gt h),
        Nat.mod_eq_of_lt (show x % d + y % d - d < d by omega)]
    omega

private theorem fold_spec {n d x : ℕ} (hd : 2 ≤ d) (hx : x ∈ Icc 1 n) :
    foldResidue d x ∈ coreSet n d ∧
    ((foldResidue d x = x ∧ 2 * (x % d) < d) ∨
     (x % d = 0 ∧ foldResidue d x = d) ∨
     (2 * (x % d) = d ∧ foldResidue d x = x % d) ∨
     (d < 2 * (x % d) ∧ foldResidue d x % d = d - x % d ∧
       foldResidue d x + 2 * (x % d) = x + d)) := by
  rw [mem_Icc] at hx
  have hr := Nat.mod_lt x (show 0 < d by omega)
  have hb := Nat.mod_le x d
  have he := Nat.mod_add_div x d
  simp only [coreSet, mem_filter, mem_Icc, foldResidue]
  split
  · have h : d ≤ x := by
      by_contra h'
      have := Nat.mod_eq_of_lt (show x < d by omega)
      omega
    rw [Nat.mod_self]
    omega
  · split
    · rw [Nat.mod_mod]
      omega
    · split
      · omega
      · rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (show d - x % d < d by omega)]
        omega

/-- The canonical subset of 1 through n is free of divisible sums and has
at least as many elements as every other subset with that property. -/
theorem core_spec (n d : ℕ) (hd : 2 ≤ d) :
    coreSet n d ⊆ Icc 1 n ∧ Free d (coreSet n d) ∧
    ∀ I ⊆ Icc 1 n, Free d I → I.card ≤ (coreSet n d).card := by
  refine ⟨filter_subset _ _, ?_, ?_⟩
  · intro x hx y hy hne hdiv
    have hx' := (mem_filter.mp hx).2
    have hy' := (mem_filter.mp hy).2
    rw [sum_mod_cases hd] at hdiv
    omega
  · intro I hI hf
    apply card_le_card_of_injOn (foldResidue d)
    · intro x hx
      exact (fold_spec hd (hI hx)).1
    · intro x hx y hy hxy
      by_contra hne
      have hn := hf x hx y hy hne
      rw [sum_mod_cases hd] at hn
      have h₁ := (fold_spec hd (hI hx)).2
      have h₂ := (fold_spec hd (hI hy)).2
      have hr₁ := Nat.mod_lt x (show 0 < d by omega)
      have hr₂ := Nat.mod_lt y (show 0 < d by omega)
      have hmod := congrArg (fun z => z % d) hxy
      change foldResidue d x % d = foldResidue d y % d at hmod
      rcases h₁ with ⟨h, _⟩ | ⟨_, h⟩ | ⟨_, h⟩ | h
      · rw [h] at hmod
        rcases h₂ with ⟨g, _⟩ | ⟨_, g⟩ | ⟨_, g⟩ | g
        · omega
        · rw [g, Nat.mod_self] at hmod
          omega
        · rw [g, Nat.mod_mod] at hmod
          omega
        · omega
      · rw [h, Nat.mod_self] at hmod
        rcases h₂ with ⟨g, _⟩ | ⟨_, g⟩ | ⟨_, g⟩ | g
        · rw [g] at hmod
          omega
        · omega
        · rw [g, Nat.mod_mod] at hmod
          omega
        · omega
      · rw [h, Nat.mod_mod] at hmod
        rcases h₂ with ⟨g, _⟩ | ⟨_, g⟩ | ⟨_, g⟩ | g
        · rw [g] at hmod
          omega
        · omega
        · omega
        · omega
      · rcases h₂ with ⟨g, _⟩ | ⟨_, g⟩ | ⟨_, g⟩ | g
        · rw [g] at hmod
          omega
        · rw [g, Nat.mod_self] at hmod
          omega
        · rw [g, Nat.mod_mod] at hmod
          omega
        · omega

/-- Count lower residues in whole blocks and the final partial block, then
count the first occurrences of residue zero and, for even d, residue d/2. -/
def score (n d : ℕ) : ℕ :=
  (n / d) * ((d - 1) / 2) + min (n % d) ((d - 1) / 2) +
    (if d ≤ n then 1 else 0) + (if d % 2 = 0 ∧ d ≤ 2 * n then 1 else 0)

private theorem count_step (n d : ℕ) (hd : 2 ≤ d) :
    score (n + 1) d = score n d + if
        2 * ((n+1) % d) ≤ d ∧ ((n+1) % d = 0 → n+1 = d) ∧
        (2 * ((n+1) % d) = d → n+1 = (n+1) % d) then 1 else 0 := by
  have h0 := Nat.mod_add_div n d
  have h1 := Nat.mod_add_div (n+1) d
  have hr := Nat.mod_lt n (show 0 < d by omega)
  have hs : 2 * (n+1) = d → (n+1) % d = n+1 := fun he =>
    Nat.mod_eq_of_lt (by omega)
  have ht : n+1 = d → (n+1) % d = 0 := fun he => by rw [he, Nat.mod_self]
  unfold score
  by_cases h : (n+1) % d = 0
  · have he := Nat.succ_div_of_mod_eq_zero h
    rw [he, Nat.mul_add, Nat.mul_one] at h1
    rw [he, Nat.add_mul, Nat.one_mul, h]
    split_ifs <;> omega
  · have he := Nat.succ_div_of_mod_ne_zero h
    rw [he] at h1 ⊢
    split_ifs <;> omega

/-- The closed arithmetic expression counts exactly the canonical subset. -/
theorem count_core (n d : ℕ) (hd : 2 ≤ d) : (coreSet n d).card = score n d := by
  induction n with
  | zero =>
    have he : coreSet 0 d = ∅ := by
      ext x
      simp only [coreSet, mem_filter, mem_Icc, notMem_empty, iff_false]
      omega
    rw [he, card_empty]
    simp [score, show ¬d ≤ 0 by omega]
  | succ n ih =>
    rw [count_step n d hd, ← ih]
    have hn : n+1 ∉ coreSet n d := fun h => by
      have := (mem_Icc.mp (mem_filter.mp h).1).2
      omega
    split
    next h =>
      have he : coreSet (n+1) d = insert (n+1) (coreSet n d) := by
        ext x
        by_cases hx : x = n+1
        · subst x
          exact iff_of_true (mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,le_rfl⟩,h⟩)
            (mem_insert_self _ _)
        · simp only [coreSet, mem_insert, mem_filter, mem_Icc]
          omega
      rw [he, card_insert_of_notMem hn]
    next h =>
      have he : coreSet (n+1) d = coreSet n d := by
        ext x
        by_cases hx : x = n+1
        · subst x
          exact iff_of_false (fun hh => h (mem_filter.mp hh).2) hn
        · simp only [coreSet, mem_filter, mem_Icc]
          omega
      rw [he, Nat.add_zero]

/-- The player avoiding divisibility can force a win. This player chooses the
deletion on even boards and must handle every deletion on odd boards. -/
def AvoidWins (d : ℕ) (s : Finset ℕ) : Prop :=
  if 2 < s.card then
    if s.card % 2 = 0 then ∃ x, ∃ _ : x ∈ s, AvoidWins d (s.erase x)
    else ∀ x ∈ s, AvoidWins d (s.erase x)
  else ∀ x ∈ s, ∀ y ∈ s, x ≠ y → ¬ d ∣ x + y
termination_by s.card
decreasing_by
  all_goals
    rw [card_erase_of_mem (by assumption)]
    omega

/-- Exactly one player can force their objective. -/
theorem opposite (d : ℕ) (s : Finset ℕ) : AvoidWins d s ↔ ¬ Wins d s := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rw [AvoidWins, Wins]
    by_cases ht : 2 < s.card
    · rw [ite_eq_left ht, ite_eq_left ht]
      by_cases he : s.card % 2 = 0
      · rw [ite_eq_left he, ite_eq_left he]
        constructor
        · rintro ⟨x, hx, ha⟩ hw
          exact (ih _ (erase_ssubset hx)).mp ha (hw x hx)
        · intro hn
          by_contra h
          apply hn
          intro x hx
          by_contra hw
          exact h ⟨x, hx, (ih _ (erase_ssubset hx)).mpr hw⟩
      · rw [ite_eq_right he, ite_eq_right he]
        constructor
        · rintro ha ⟨x, hx, hw⟩
          exact (ih _ (erase_ssubset hx)).mp (ha x hx) hw
        · exact fun hn x hx => (ih _ (erase_ssubset hx)).mpr (fun hw => hn ⟨x, hx, hw⟩)
    · rw [ite_eq_right ht, ite_eq_right ht]
      constructor
      · rintro ha ⟨x, hx, y, hy, hxy, hdiv⟩
        exact ha x hx y hy hxy hdiv
      · exact fun hn x hx y hy hxy hdiv => hn ⟨x, hx, y, hy, hxy, hdiv⟩

/-- On the divisibility player's turn, an erasure wins exactly when the
number erased belongs to every free subset bigger than half the current board. -/
theorem winning_deletion (d : ℕ) (s : Finset ℕ) (h : 2 < s.card)
    (x : ℕ) (hx : x ∈ s) :
    Wins d (s.erase x) ↔ ∀ I ⊆ s, Free d I → s.card < 2 * I.card → x ∈ I := by
  have hc := card_erase_of_mem hx
  rw [strategy d _ (by omega)]
  constructor
  · intro hb I hI hi hsize
    by_contra hnot
    have := hb I (subset_erase.mpr ⟨hI, hnot⟩) hi
    omega
  · intro hit I hI hi
    have hn : ¬ s.card < 2 * I.card := fun ht =>
      notMem_erase x s (hI (hit I (Subset.trans hI (erase_subset x s)) hi ht))
    omega

/-- When avoiding divisibility, deleting x wins precisely if a free subset
larger than half the current board omits x. -/
theorem avoiding_deletion (d : ℕ) (s : Finset ℕ) (h : 2 < s.card)
    (x : ℕ) (hx : x ∈ s) :
    AvoidWins d (s.erase x) ↔ ∃ I ⊆ s, Free d I ∧ s.card < 2 * I.card ∧ x ∉ I := by
  rw [opposite, winning_deletion d s h x hx]
  constructor
  · intro hn
    by_contra hh
    apply hn
    intro I hI hi ht
    by_contra hnot
    exact hh ⟨I, hI, hi, ht, hnot⟩
  · rintro ⟨I, hI, hi, ht, hnot⟩ hit
    exact hnot (hit I hI hi ht)

/-- Rammenstein, Section 4(ii) for even n and Section 4(i) for odd n.
The player seeking divisibility is B in the reversed even game and A in
the original odd game. The opponent wins exactly in the complementary cases. -/
theorem zahlenschlacht (n d : ℕ) (hn : 4 ≤ n) (hd : 2 ≤ d) :
    (Wins d (Icc 1 n) ↔ 2 * score n d ≤ n + 1) ∧
    (AvoidWins d (Icc 1 n) ↔ n + 1 < 2 * score n d) := by
  have hc : (Icc 1 n).card = n := by rw [Nat.card_Icc]; omega
  obtain ⟨hs, hf, hm⟩ := core_spec n d hd
  have he : Wins d (Icc 1 n) ↔ 2 * score n d ≤ n + 1 := by
    rw [strategy d _ (by omega), ← count_core n d hd]
    constructor
    · intro h
      simpa only [hc] using h _ hs hf
    · intro h I hI hi
      have := hm I hI hi
      omega
  exact ⟨he, by rw [opposite, he, not_le]⟩

#print axioms forced
#print axioms core_spec
#print axioms count_core
#print axioms strategy
#print axioms opposite
#print axioms winning_deletion
#print axioms avoiding_deletion
#print axioms zahlenschlacht

end N1P18
