import Mathlib.Data.Multiset.Range
import Mathlib.Data.Multiset.Replicate
import Mathlib.Data.Multiset.AddSub
import Mathlib.Data.Multiset.Count
import Mathlib.Algebra.BigOperators.Group.Multiset.Basic

/-!
# Maximum zeros on a blackboard

Sheep, Math.SE 4969636 (10 September 2024)
https://math.stackexchange.com/questions/4969636/sum-and-difference-of-integers-on-a-blackboard

For n at least two, the maximum is n minus one if n is 0 or 3 modulo 4,
and n minus two otherwise. The empty and singleton boards give zero.

The parity obstruction is already present in the solution to German
Mathematics Olympiad problem 641214 for n = 6. The all-size construction
uses reflection in a power of two and a spare zero to combine pairs.
The result is N1P2.maximum_zeros.
-/

namespace N1P2
open Multiset
/-- A blackboard is an unordered collection of entries, including repetitions. -/
abbrev Board := Multiset ℕ
/-- A board containing one occurrence of x. -/
def s (x : ℕ) : Board := {x}
/-- Two copies of x. -/
def pair (x : ℕ) : Board := s x + s x
/-- The numbers 1 through n. -/
def start (n : ℕ) : Board := (Multiset.range n).map (· + 1)
/-- Reachability by a finite sequence of legal moves. The two inputs are distinct
occurrences, possibly of equal value. Ordering them makes b-a the absolute difference.
The add rule carries any untouched entries along the entire play. -/
inductive Reach : Board → Board → Prop
| refl (A : Board) : Reach A A
| step (a b : ℕ) (h : a ≤ b) : Reach (s a + s b) (s (a+b) + s (2*(b-a)))
| add {A B : Board} (h : Reach A B) (C : Board) : Reach (A+C) (B+C)
| trans {A B C : Board} (h : Reach A B) (k : Reach B C) : Reach A C
/-- Can be reduced to a pair of equal powers of two with at least one zero and no other positives. -/
def Good (A : Board) : Prop := ∃ k z : ℕ, Reach A (pair (2^k) + replicate (z+1) 0)
/-- Maximum zero count. Natural subtraction also gives zero at n = 0 and n = 1. -/
def answer (n : ℕ) : ℕ := n - (if n%4=0 ∨ n%4=3 ∨ n=1 then 1 else 2)

theorem goodPair (k : ℕ) : Good (pair (2^k) + s 0) := by
  exact ⟨k, 0, Reach.refl _⟩

private theorem kZeros (z : ℕ) : replicate (z+1) 0 = s 0 + replicate z 0 := by
  rw [replicate_succ, s, singleton_add]

private theorem kPre {A B : Board} (h : Reach A B) (g : Good B) : Good A := by
  obtain ⟨k,z,r⟩ := g
  exact ⟨k,z,h.trans r⟩

theorem Good.addZeros {A : Board} (ha : Good A) (z : ℕ) : Good (A + replicate z 0) := by
  obtain ⟨k,w,r⟩ := ha
  refine ⟨k,w+z,?_⟩
  rw [show w + z + 1 = w + 1 + z by omega, replicate_add, ← add_assoc]
  exact r.add _

/-- Use the zero with one x, then merge the two copies of x.
This doubles the pair and gives back the zero. -/
private theorem kRaise (k : ℕ) :
    Reach (pair (2^k) + s 0) (pair (2^(k+1)) + s 0) := by
  have e := Reach.step 0 (2^k) (Nat.zero_le _)
  rw [zero_add, Nat.sub_zero, ← Nat.pow_succ'] at e
  have d := Reach.step (2^k) (2^k) le_rfl
  rw [← Nat.two_mul, ← Nat.pow_succ', Nat.sub_self, Nat.mul_zero] at d
  unfold pair
  rw [show s (2^k) + s (2^k) + s 0 = s 0 + s (2^k) + s (2^k) by ac_rfl]
  refine (e.add (s (2^k))).trans ?_
  rw [add_right_comm]
  rw [add_right_comm (s (2^(k+1))) (s (2^(k+1))) (s 0)]
  exact d.add _

private theorem kRaiseTo (k j : ℕ) (hj : k ≤ j) :
    Reach (pair (2^k) + s 0) (pair (2^j) + s 0) := by
  induction j, hj using Nat.le_induction with
  | base => exact Reach.refl _
  | succ i _ ih => exact ih.trans (kRaise i)

private theorem kMerge (k j : ℕ) :
    Good (pair (2^k) + s 0 + pair (2^j)) := by
  let t := k+j
  have h := (kRaiseTo k t (by unfold t; omega)).add (pair (2^j))
  refine kPre h ?_
  rw [show pair (2^t) + s 0 + pair (2^j) = pair (2^j) + s 0 + pair (2^t) by ac_rfl]
  refine kPre ((kRaiseTo j t (by unfold t; omega)).add (pair (2^t))) ?_
  have d := Reach.step (2^t) (2^t) le_rfl
  rw [← Nat.two_mul, ← Nat.pow_succ', Nat.sub_self, Nat.mul_zero] at d
  change Reach (pair (2^t)) _ at d
  rw [add_right_comm]
  refine kPre ((d.add (pair (2^t))).add (s 0)) ?_
  rw [add_comm (s (2^(t+1)) + s 0)]
  refine kPre ((d.add (s (2^(t+1)) + s 0)).add (s 0)) ?_
  refine ⟨t+1, 2, ?_⟩
  rw [kZeros, kZeros, replicate_one]
  change Reach _ (pair (2^(t+1)) + (s 0 + (s 0 + s 0)))
  unfold pair
  rw [show s (2^(t+1)) + s 0 + (s (2^(t+1)) + s 0) + s 0 =
    s (2^(t+1)) + s (2^(t+1)) + (s 0 + (s 0 + s 0)) by ac_rfl]
  exact Reach.refl _

theorem Good.addPair {A : Board} (ha : Good A) (k : ℕ) : Good (A + pair (2^k)) := by
  obtain ⟨j,z,h⟩ := ha
  refine kPre (h.add _) ?_
  rw [kZeros, ← add_assoc, add_right_comm]
  exact (kMerge j k).addZeros z

theorem Good.add {A B : Board} (ha : Good A) (hb : Good B) : Good (A+B) := by
  obtain ⟨k,z,h⟩ := hb
  rw [add_comm]
  refine kPre (h.add _) ?_
  rw [add_comm, ← add_assoc]
  exact (ha.addPair k).addZeros _

private theorem kScale {A B : Board} (h : Reach A B) :
    Reach (A.map (4 * ·)) (B.map (4 * ·)) := by
  induction h with
  | refl => exact Reach.refl _
  | step a b h =>
    simp only [s, map_add, map_singleton]
    rw [show 4 * (a+b) = 4*a+4*b by omega, show 4*(2*(b-a)) = 2*(4*b-4*a) by omega]
    exact Reach.step (4*a) (4*b) (by omega)
  | add _ C ih =>
    rw [map_add, map_add]
    exact ih.add _
  | trans _ _ ih ij => exact ih.trans ij

theorem Good.scale4 {A : Board} (ha : Good A) : Good (A.map (4 * ·)) := by
  obtain ⟨k,z,r⟩ := ha
  refine ⟨2+k,z,?_⟩
  have h := kScale r
  simp only [pair, s, map_add, map_singleton, map_replicate, Nat.mul_zero] at h
  rw [Nat.pow_add]
  exact h

theorem rAC {A B C D : Board} (h : Reach A B) (i : C = A) (j : D = B) :
    Reach C D := i.symm ▸ j.symm ▸ h

theorem start_succ (n : ℕ) : start (n+1) = start n + s (n+1) := by
  rw [start, range_succ, map_cons, add_comm (start n), s, singleton_add, start]

theorem repS (k x : ℕ) : replicate (k+1) x = replicate k x + s x := by
  rw [replicate_succ, add_comm, s, singleton_add]

theorem dup (x : ℕ) : Reach (s 0 + s x) (s x + s (2*x)) := by
  simpa only [zero_add, Nat.sub_zero] using Reach.step 0 x (Nat.zero_le _)

theorem foldEq (x : ℕ) : Reach (s x + s x) (s (2*x) + s 0) := by
  simpa only [Nat.two_mul, Nat.sub_self, zero_add] using Reach.step x x le_rfl

theorem clone {A : Board} {x : ℕ} (h : x ∈ A) :
    Reach (A + s 0) (A + s (2*x)) := by
  obtain ⟨t,ht⟩ := exists_cons_of_mem h
  rw [ht, ← singleton_add]
  apply rAC ((dup x).add t) <;> simp only [s, add_assoc, add_comm]

/-- The outer two entries at distance i from p. -/
def layer (p i : ℕ) := s (p-i) + s (p+i)

/-- The first j symmetric layers around p, excluding the centre. -/
def core (p : ℕ) : ℕ → Board
  | 0 => 0
  | i+1 => core p i + layer p (i+1)

theorem layerStep (p i : ℕ) (hi : i ≤ p) :
    Reach (layer p i) (s (2*p) + s (4*i)) := by
  have h := Reach.step (p-i) (p+i) (by omega)
  rw [show p-i+(p+i) = 2*p by omega, show 2*(p+i-(p-i))=4*i by omega] at h
  exact h

theorem decomp (p i : ℕ) (hi : i < p) :
    start (p+i) = start (p-i-1) + core p i + s p := by
  induction i with
  | zero =>
    rw [core, Nat.sub_zero, Nat.add_zero, add_zero]
    conv => lhs; rw [show p = p-1+1 by omega, start_succ]
    rw [show p-1+1=p by omega]
  | succ i ih =>
    rw [← Nat.add_assoc, start_succ, ih (by omega), core, layer]
    have e := start_succ (p-(i+1)-1)
    rw [show p-(i+1)-1+1 = p-i-1 by omega] at e
    rw [e, show p-(i+1) = p-i-1 by omega, Nat.add_assoc p i 1]
    ac_rfl

/-- Leave the first j layers untouched. The remaining layers supply identical
sums 2p and four times the part of the smaller interval beyond j. -/
theorem outside (p j m : ℕ) (hj : j ≤ m) (hm : m < p) :
    ∃ R T : Board, start (p+m) = R + core p j + s p ∧
      (∀ x : ℕ, 1 ≤ x → x < p-j → x ∈ R) ∧
      Reach R (start (p-m-1) + T + replicate (m-j) (2*p)) ∧
      (start m).map (4 * ·) = T + (start j).map (4 * ·) := by
  suffices ∃ U T : Board, core p m = U + core p j ∧
      Reach U (T + replicate (m-j) (2*p)) ∧
      (start m).map (4 * ·) = T + (start j).map (4 * ·) by
    obtain ⟨U,T,hU,hR,hT⟩ := this
    refine ⟨start (p-m-1)+U,T,?_,?_,?_,hT⟩
    · rw [decomp p m hm, hU, add_assoc (start _) U]
    · intro x hx hxp
      have hh : x ∈ start (p+m) := by
        exact mem_map.mpr ⟨x-1, mem_range.mpr (by omega), by omega⟩
      have hsmall : ∀ i, i < p → x < p-i → x ∉ core p i := by
        intro i
        induction i with
        | zero => simp [core]
        | succ i ih =>
          intro h1 h2
          rw [core, layer, mem_add, mem_add]
          simp only [s, mem_singleton]
          exact fun h => h.elim (ih (by omega) (by omega)) (by omega)
      rw [decomp p m hm, hU, ← add_assoc, mem_add, mem_add] at hh
      exact (hh.resolve_right (by simp [s]; omega)).resolve_right (hsmall j (by omega) hxp)
    · apply rAC (hR.add (start (p-m-1))) <;> ac_rfl
  induction m, hj using Nat.le_induction with
  | base =>
    refine ⟨0,0,by simp,?_,by simp⟩
    simp only [Nat.sub_self, replicate_zero, add_zero]
    exact Reach.refl _
  | succ m _ ih =>
    obtain ⟨U,T,hU,hR,hT⟩ := ih (by omega)
    refine ⟨U + layer p (m+1),T + s (4*(m+1)),?_,?_,?_⟩
    · rw [core, hU]; ac_rfl
    · rw [show m+1-j=m-j+1 by omega, repS]
      refine (hR.add _).trans ?_
      apply rAC ((layerStep p (m+1) (by omega)).add (T + replicate (m-j) (2*p))) <;> ac_rfl
    · rw [start_succ, map_add, hT, s, map_singleton, s]; ac_rfl

theorem twoLayers (p i j : ℕ) (hi : i ≤ p) (hj : j ≤ p) :
    Reach (layer p i + layer p j) (s (4*i) + s (4*j) + s (4*p) + s 0) := by
  refine ((layerStep p i hi).add _).trans ?_
  refine (rAC ((layerStep p j hj).add (s (2*p) + s (4*i))) (by ac_rfl) rfl).trans ?_
  have h := foldEq (2*p)
  rw [show 2*(2*p)=4*p by omega] at h
  apply rAC (h.add (s (4*i)+s (4*j))) <;> ac_rfl

/-- Two equal sums create a spare zero. Play it with p/2 to copy the centre. -/
theorem prep (p : ℕ) (hp : 8 ≤ p) (he : 2*(p/2)=p) (R : Board)
    (hx : p/2 ∈ R) :
    Reach (R + core p 2 + s p) (R + (start 2).map (4 * ·) + pair p + s (4*p)) := by
  have h := clone hx
  rw [he] at h
  have f := twoLayers p 1 2 (by omega) (by omega)
  rw [core, core, core, zero_add]
  refine (rAC (f.add (R + s p)) (by ac_rfl) rfl).trans ?_
  have d : (start 2).map (4 * ·) = s (4*1) + s (4*2) := by
    rw [start_succ, start_succ, map_add, map_add, start, range_zero, map_zero, map_zero, zero_add]
    simp only [s, map_singleton]
  rw [d, pair]
  apply rAC (h.add (s (4*1) + s (4*2) + s (4*p) + s p)) <;> ac_rfl

/-- Two more layers create a second 4p and a spare zero for a possible extra 2. -/
theorem prepFour (p : ℕ) (hp : 8 ≤ p) (he : 2*(p/2)=p) (R : Board)
    (hx : ∀ x : ℕ, 1 ≤ x → x < p-4 → x ∈ R) :
    Reach (R + core p 4 + s p)
      (R + (start 4).map (4 * ·) + pair p + pair (4*p) + s 0) := by
  have hx' : p/2 ∈ R + (layer p 3 + layer p 4) := by
    by_cases h : p/2 < p-4
    · exact mem_add.mpr (.inl (hx _ (by omega) h))
    · have e : p/2=p-4 := by omega
      rw [e]
      simp [layer, s]
  rw [core, core]
  refine (rAC (prep p hp he _ hx') (by ac_rfl) rfl).trans ?_
  have d : (start 4).map (4 * ·) = (start 2).map (4 * ·) + s (4*3) + s (4*4) := by
    rw [start_succ, start_succ 2, map_add, map_add]
    simp only [s, map_singleton]
  rw [d, show pair (4*p) = s (4*p) + s (4*p) by rfl]
  apply rAC ((twoLayers p 3 4 (by omega) (by omega)).add
    (R + (start 2).map (4 * ·) + pair p + s (4*p))) <;> ac_rfl

theorem Good.many {A : Board} (h : Good A) (k m : ℕ) (hm : m%2=0) :
    Good (A + replicate m (2^k)) := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    by_cases e : m = 0
    · simpa [e] using h
    have hk := (ih (m-2) (by omega) (by omega)).addPair k
    have r : replicate m (2^k) = replicate (m-2) (2^k) + pair (2^k) := by
      conv => lhs; rw [show m=m-2+1+1 by omega, repS, repS]
      rw [pair, add_assoc]
    rwa [r, ← add_assoc]

theorem Good.piles {A : Board} (h : Good A) (p k m : ℕ) (e : p = 2^k) :
    Good (A + pair p + replicate m (2*p)) := by
  have t : 2*p=2^(k+1) := by rw [e, Nat.pow_succ']
  by_cases hm : m%2=0
  · rw [t,e]
    exact (h.addPair k).many (k+1) m hm
  · have g := (h.many (k+1) (m+1) (by omega)).addZeros 1
    rw [← t, repS, show replicate 1 (0:ℕ) = s 0 by rfl] at g
    apply kPre _ g
    rw [pair]
    apply rAC ((foldEq p).add (A + replicate m (2*p))) <;> ac_rfl

/- Explicit plays for the small boards. Each application checks the selected
pair and every untouched entry by equality of concrete multisets. -/
theorem base3 : Good (start 3) := by
  apply kPre (rAC ((Reach.step 1 2 (by decide)).add (s 3)) (by decide) rfl)
  apply kPre (rAC ((Reach.step 3 3 (by decide)).add (s 2)) (by decide) rfl)
  apply kPre (rAC ((Reach.step 2 6 (by decide)).add (s 0)) (by decide) rfl)
  exact ⟨3, 0, rAC (Reach.refl (pair (2^3) + replicate (0+1) 0)) (by decide) rfl⟩
theorem base4 : Good (start 4) := by
  apply kPre (rAC ((Reach.step 1 2 (by decide)).add (s 3 + s 4)) (by decide) rfl)
  apply kPre (rAC ((Reach.step 3 3 (by decide)).add (s 4 + s 2)) (by decide) rfl)
  apply kPre (rAC ((Reach.step 2 4 (by decide)).add (s 6 + s 0)) (by decide) rfl)
  apply kPre (rAC ((Reach.step 6 6 (by decide)).add (s 0 + s 4)) (by decide) rfl)
  apply kPre (rAC ((Reach.step 4 12 (by decide)).add (s 0 + s 0)) (by decide) rfl)
  exact ⟨4, 1, rAC (Reach.refl (pair (2^4) + replicate (1+1) 0)) (by decide) rfl⟩
theorem base4extra : Good (start 4 + s 2) := by
  apply kPre (rAC ((Reach.step 2 2 (by decide)).add (s 1 + s 3 + s 4)) (by decide) rfl)
  apply kPre (rAC ((Reach.step 4 4 (by decide)).add (s 1 + s 3 + s 0)) (by decide) rfl)
  apply kPre (rAC ((Reach.step 1 3 (by decide)).add (s 0 + s 8 + s 0)) (by decide) rfl)
  apply kPre (rAC ((Reach.step 4 4 (by decide)).add (s 0 + s 8 + s 0)) (by decide) rfl)
  exact ⟨3, 2, rAC (Reach.refl (pair (2^3) + replicate (2+1) 0)) (by decide) rfl⟩
theorem base7 : Good (start 7) := by
  apply kPre (rAC ((Reach.step 4 5 (by decide)).add (s 1 + s 2 + s 3 + s 6 + s 7)) (by decide) rfl)
  apply kPre (rAC ((Reach.step 7 9 (by decide)).add (s 1 + s 2 + s 3 + s 6 + s 2)) (by decide) rfl)
  apply kPre (rAC ((Reach.step 3 6 (by decide)).add (s 1 + s 2 + s 2 + s 16 + s 4)) (by decide) rfl)
  apply kPre (rAC ((Reach.step 1 9 (by decide)).add (s 2 + s 2 + s 16 + s 4 + s 6)) (by decide) rfl)
  apply kPre (rAC ((Reach.step 6 10 (by decide)).add (s 2 + s 2 + s 16 + s 4 + s 16)) (by decide) rfl)
  apply kPre (rAC ((Reach.step 2 2 (by decide)).add (s 16 + s 4 + s 16 + s 16 + s 8)) (by decide) rfl)
  apply kPre (rAC ((Reach.step 4 4 (by decide)).add (s 16 + s 16 + s 16 + s 8 + s 0)) (by decide) rfl)
  apply kPre (rAC ((Reach.step 8 8 (by decide)).add (s 16 + s 16 + s 16 + s 0 + s 0)) (by decide) rfl)
  apply kPre (rAC ((Reach.step 16 16 (by decide)).add (s 16 + s 0 + s 0 + s 16 + s 0)) (by decide) rfl)
  apply kPre (rAC ((Reach.step 16 16 (by decide)).add (s 0 + s 0 + s 0 + s 32 + s 0)) (by decide) rfl)
  exact ⟨5, 4, rAC (Reach.refl (pair (2^5) + replicate (4+1) 0)) (by decide) rfl⟩
theorem base8 : Good (start 8) := by
  apply kPre (rAC ((Reach.step 3 6 (by decide)).add (s 1 + s 2 + s 4 + s 5 + s 7 + s 8)) (by decide) rfl)
  apply kPre (rAC ((Reach.step 7 8 (by decide)).add (s 1 + s 2 + s 4 + s 5 + s 9 + s 6)) (by decide) rfl)
  apply kPre (rAC ((Reach.step 9 15 (by decide)).add (s 1 + s 2 + s 4 + s 5 + s 6 + s 2)) (by decide) rfl)
  apply kPre (rAC ((Reach.step 1 5 (by decide)).add (s 2 + s 4 + s 6 + s 2 + s 24 + s 12)) (by decide) rfl)
  apply kPre (rAC ((Reach.step 6 6 (by decide)).add (s 2 + s 4 + s 2 + s 24 + s 12 + s 8)) (by decide) rfl)
  apply kPre (rAC ((Reach.step 12 12 (by decide)).add (s 2 + s 4 + s 2 + s 24 + s 8 + s 0)) (by decide) rfl)
  apply kPre (rAC ((Reach.step 24 24 (by decide)).add (s 2 + s 4 + s 2 + s 8 + s 0 + s 0)) (by decide) rfl)
  apply kPre (rAC ((Reach.step 2 2 (by decide)).add (s 4 + s 8 + s 0 + s 0 + s 48 + s 0)) (by decide) rfl)
  apply kPre (rAC ((Reach.step 4 4 (by decide)).add (s 8 + s 0 + s 0 + s 48 + s 0 + s 0)) (by decide) rfl)
  apply kPre (rAC ((Reach.step 8 8 (by decide)).add (s 0 + s 0 + s 48 + s 0 + s 0 + s 0)) (by decide) rfl)
  apply kPre (rAC ((Reach.step 16 48 (by decide)).add (s 0 + s 0 + s 0 + s 0 + s 0 + s 0)) (by decide) rfl)
  exact ⟨6, 5, rAC (Reach.refl (pair (2^6) + replicate (5+1) 0)) (by decide) rfl⟩
theorem base8extra : Good (start 8 + s 2) := by
  apply kPre (rAC ((Reach.step 1 6 (by decide)).add (s 2 + s 3 + s 4 + s 5 + s 7 + s 8 + s 2)) (by decide) rfl)
  apply kPre (rAC ((Reach.step 7 7 (by decide)).add (s 2 + s 3 + s 4 + s 5 + s 8 + s 2 + s 10)) (by decide) rfl)
  apply kPre (rAC ((Reach.step 8 10 (by decide)).add (s 2 + s 3 + s 4 + s 5 + s 2 + s 14 + s 0)) (by decide) rfl)
  apply kPre (rAC ((Reach.step 14 18 (by decide)).add (s 2 + s 3 + s 4 + s 5 + s 2 + s 0 + s 4)) (by decide) rfl)
  apply kPre (rAC ((Reach.step 3 5 (by decide)).add (s 2 + s 4 + s 2 + s 0 + s 4 + s 32 + s 8)) (by decide) rfl)
  apply kPre (rAC ((Reach.step 4 4 (by decide)).add (s 2 + s 2 + s 0 + s 32 + s 8 + s 8 + s 4)) (by decide) rfl)
  apply kPre (rAC ((Reach.step 2 2 (by decide)).add (s 0 + s 32 + s 8 + s 8 + s 4 + s 8 + s 0)) (by decide) rfl)
  apply kPre (rAC ((Reach.step 8 8 (by decide)).add (s 0 + s 32 + s 4 + s 8 + s 0 + s 4 + s 0)) (by decide) rfl)
  apply kPre (rAC ((Reach.step 4 4 (by decide)).add (s 0 + s 32 + s 8 + s 0 + s 0 + s 16 + s 0)) (by decide) rfl)
  apply kPre (rAC ((Reach.step 8 8 (by decide)).add (s 0 + s 32 + s 0 + s 0 + s 16 + s 0 + s 0)) (by decide) rfl)
  apply kPre (rAC ((Reach.step 16 16 (by decide)).add (s 0 + s 32 + s 0 + s 0 + s 0 + s 0 + s 0)) (by decide) rfl)
  exact ⟨5, 6, rAC (Reach.refl (pair (2^5) + replicate (6+1) 0)) (by decide) rfl⟩

theorem Good.extra {A : Board} (h : Good A) (hx : 1 ∈ A) (u : ℕ) (hu : u ≤ 1) :
    Good (A + s 0 + replicate u 2) := by
  rcases show u=0 ∨ u=1 by omega with rfl | rfl
  · rw [replicate_zero, add_zero]
    exact h.addZeros 1
  · exact kPre ((clone hx).add (s 2)) (by
      rw [add_assoc]
      exact h.addPair 1)

theorem solveFour (p k m t u : ℕ) (hp : 8 ≤ p) (e : p=2^k) (he : 2*(p/2)=p)
    (m4 : 4 ≤ m) (hm : m < p) (hu : u ≤ 1)
    (g : Good (start (p-m-1) + (start m).map (4 * ·))) :
    Good (start (p+m) + replicate t (2*p) + replicate u 2) := by
  obtain ⟨R,T,hR,hx,f,hT⟩ := outside p 4 m m4 hm
  rw [hR]
  apply kPre (((prepFour p hp he R hx).add (replicate t (2*p))).add (replicate u 2))
  rw [add_right_comm _ (s 0) (replicate t _)]
  apply Good.extra _ _ _ hu
  · have h := (g.addPair (2+k)).piles p k (m-4+t) e
    rw [hT, replicate_add, show 2^(2+k) = 4*p by rw [e, Nat.pow_add]] at h
    apply kPre _ h
    apply rAC (f.add ((start 4).map (4 * ·) + pair p + pair (4*p) + replicate t (2*p))) <;> ac_rfl
  · simp only [mem_add]
    exact .inl (.inl (.inl (.inl (hx 1 le_rfl (by omega)))))

/-- With just three layers the centre pair supplies the second 2p.
The released zero then supplies the second 4p. -/
theorem solveThree (p k : ℕ) (hp : 8 ≤ p) (e : p=2^k) (he : 2*(p/2)=p)
    (g : Good (start (p-3-1) + (start 3).map (4 * ·))) :
    Good (start (p+3)) := by
  obtain ⟨R,T,hR,hx,f,hT⟩ := outside p 2 3 (by decide) (by omega)
  rw [hR]
  apply kPre (prep p hp he R (hx _ (by omega) (by omega)))
  have hrep : replicate (3-2) (2*p) = s (2*p) := rfl
  rw [hrep] at f
  rw [hT] at g
  let A := start (p-3-1) + (T + (start 2).map (4 * ·))
  have q : Reach (R + (start 2).map (4 * ·) + pair p + s (4*p))
      (A + s (2*p) + pair p + s (4*p)) := by
    unfold A
    apply rAC (f.add ((start 2).map (4 * ·) + pair p + s (4*p))) <;> ac_rfl
  apply kPre q
  have d := dup (2*p)
  rw [show 2*(2*p) = 4*p by omega] at d
  have b : Reach (A + s (2*p) + pair p + s (4*p))
      (A + pair (2*p) + pair (4*p)) := by
    rw [pair, pair, pair]
    refine (rAC ((foldEq p).add (A + s (2*p) + s (4*p))) (by ac_rfl) rfl).trans ?_
    apply rAC (d.add (A + s (2*p) + s (4*p))) <;> ac_rfl
  apply kPre b
  rw [show 2*p=2^(k+1) by rw [e, Nat.pow_succ'],
      show 4*p=2^(2+k) by rw [e, Nat.pow_add]]
  exact (g.addPair (k+1)).addPair (2+k)

/-- Split off symmetric layers, retaining an optional second copy of 2 for the
case in which two larger entries have already been played. -/
theorem bigStep (n u : ℕ) (hn : 11 ≤ n) (ht : n%4=0 ∨ n%4=3) (hu : u ≤ 1)
    (hu' : n%4=3 → u=0)
    (ih : ∀ i : ℕ, i < n → 3 ≤ i → (i%4=0 ∨ i%4=3) → Good (start i)) :
    Good (start n + replicate u 2) := by
  let k := (n-1).log2
  let p := 2^k
  have pl : p ≤ n-1 := Nat.log2_self_le (by omega)
  have ph : n ≤ 2*p := by
    have t : n-1 < 2^(k+1) := Nat.lt_log2_self
    rw [Nat.pow_succ'] at t
    unfold p
    omega
  have pk : p%4=0 := by
    have kl : 2 ≤ k := by
      by_contra hh
      rcases show k=0 ∨ k=1 by omega with h|h <;> unfold p at ph <;> rw [h] at ph <;> omega
    have he : p = 4 * 2^(k-2) := by
      unfold p
      conv => lhs; rw [show k=2+(k-2) by omega, Nat.pow_add]
    rw [he]
    omega
  have hp : 8 ≤ p := by omega
  have he : 2*(p/2)=p := by omega
  let m := if n=2*p then p-1 else n-p
  let t : ℕ := if n=2*p then 1 else 0
  have mi : (m=p-1 ∧ n=2*p) ∨ (m=n-p ∧ n<2*p) := by
    unfold m
    split <;> omega
  have m3 : 3 ≤ m := by omega
  have ml : m < p := by omega
  have mg : m%4=0 ∨ m%4=3 := by omega
  have lg : (p-m-1)%4=0 ∨ (p-m-1)%4=3 := by omega
  have gr := (ih m (by omega) m3 mg).scale4
  have g : Good (start (p-m-1) + (start m).map (4 * ·)) := by
    by_cases hz : p-m-1=0
    · rw [hz, start, range_zero, map_zero, zero_add]
      exact gr
    · exact (ih (p-m-1) (by omega) (by omega) lg).add gr
  by_cases msmall : m=3
  · have h0 := hu' (by omega)
    rw [msmall] at g
    rw [h0, replicate_zero, add_zero, show n=p+3 by omega]
    exact solveThree p k hp rfl he g
  have de : start n = start (p+m) + replicate t (2*p) := by
    unfold t
    split
    · have b : n=p+m+1 := by omega
      rw [b, start_succ, ← b, show replicate 1 (2*p) = s n by rw [show n=2*p by omega]; rfl]
    · rw [replicate_zero, add_zero, show n=p+m by omega]
  rw [de]
  exact solveFour p k m t u hp rfl he (by omega) ml hu g

/-- When the initial sum is even, reduce to two equal powers of two and zeros. -/
theorem allGood (n : ℕ) (hn : 3 ≤ n) (hc : n%4=0 ∨ n%4=3) : Good (start n) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases h : 11 ≤ n
    · have g := bigStep n 0 h hc (by decide) (by simp) ih
      rwa [replicate_zero, add_zero] at g
    rcases show n=3 ∨ n=4 ∨ n=7 ∨ n=8 by omega with rfl|rfl|rfl|rfl
    · exact base3
    · exact base4
    · exact base7
    · exact base8

/-- The reduction for positive multiples of four also works with an extra 2. -/
theorem plusTwo (n : ℕ) (hn : 4 ≤ n) (hc : n%4=0) : Good (start n + s 2) := by
  by_cases h : 11 ≤ n
  · exact bigStep n 1 h (.inl hc) le_rfl (by omega) (fun i _ => allGood i)
  rcases show n=4 ∨ n=8 by omega with rfl|rfl
  · exact base4extra
  · exact base8extra

private theorem full_zero_sum (s : Multiset ℕ) (h : s.card ≤ s.count 0) : s.sum = 0 := by
  induction s using Multiset.induction_on with
  | empty => simp
  | @cons a t ih =>
    have := Multiset.count_le_card 0 t
    simp only [card_cons, count_cons] at h
    have ha : a = 0 := by split at h <;> omega
    have ht : t.card ≤ t.count 0 := by split at h <;> omega
    simp [ha, ih ht]

theorem Reach.size {A B : Board} (h : Reach A B) : A.card = B.card := by
  induction h with
  | refl => rfl
  | step => simp [s]
  | add _ _ ih => simp [ih]
  | trans _ _ ih ik => exact ih.trans ik

theorem size_start (n : ℕ) : (start n).card = n := by
  simp [start]

private theorem start_mod (n : ℕ) :
    (start n).sum % 2 = if n%4=0 ∨ n%4=3 then 0 else 1 := by
  induction n with
  | zero => simp [start]
  | succ n ih =>
    have e : (start (n+1)).sum = n+1 + (start n).sum := by
      simp [start]
    rw [e]
    split_ifs at * <;> omega

/-- Card, parity and the proposed upper bound all hold on this board. -/
private def boundOk (n : ℕ) (A : Board) : Prop :=
  A.card = n ∧ A.sum % 2 = (if n%4=0 ∨ n%4=3 then 0 else 1) ∧ A.count 0 ≤ answer n

private theorem keep_bound {n : ℕ} {A B : Board} (h : Reach A B) (C : Board) :
    boundOk n (A+C) → boundOk n (B+C) := by
  induction h generalizing C with
  | refl => exact id
  | add h D ih =>
    rw [add_assoc, add_assoc]
    exact ih (D+C)
  | trans h k ih ik => exact fun t => ik C (ih C t)
  | step a b hab =>
    rintro ⟨hc, hp, hz⟩
    simp only [s, card_add, card_singleton, sum_add, sum_singleton, count_add,
      count_singleton] at hc hp hz
    refine ⟨?_, ?_, ?_⟩
    · simpa only [s, card_add, card_singleton] using hc
    · simp only [s, sum_add, sum_singleton]
      omega
    · simp only [s, count_add, count_singleton]
      by_cases he : a = b
      · subst b
        by_cases ha : a = 0
        · subst a
          simpa using hz
        have ha' : 0 ≠ a + a := by omega
        rw [ite_eq_right ha', Nat.sub_self, Nat.mul_zero, ite_eq_left rfl]
        have ht := Multiset.count_le_card 0 C
        unfold answer
        split
        · omega
        · have hn : C.card ≤ C.count 0 → C.sum = 0 := full_zero_sum C
          split at hp <;> omega
      · have hd : 0 ≠ 2*(b-a) := by omega
        have ha' : 0 ≠ a+b := by omega
        rw [ite_eq_right ha', ite_eq_right hd]
        omega

/-- Parity and the form of a move that creates a zero bound every finite play. -/
theorem upper {n : ℕ} {B : Board} (h : Reach (start n) B) : B.count 0 ≤ answer n := by
  have ht := keep_bound (n := n) h 0
  rw [add_zero, add_zero] at ht
  have hz : (start n).count 0 = 0 := by
    rw [Multiset.count_eq_zero]
    simp [start]
  exact (ht ⟨size_start n, start_mod n, by rw [hz]; exact Nat.zero_le _⟩).2.2

private theorem finishGood {A : Board} (h : Good A) :
    ∃ x z : ℕ, 0 < x ∧ Reach A (s x + replicate z 0) := by
  obtain ⟨k, z, hk⟩ := h
  refine ⟨2^k + 2^k, z+2, Nat.add_pos_left (Nat.pow_pos (by decide)) _, hk.trans ?_⟩
  have hd := (Reach.step (2^k) (2^k) le_rfl).add (replicate (z+1) 0)
  rw [show replicate (z+2) 0 = s 0 + replicate (z+1) 0 by
      rw [replicate_succ, s, singleton_add], ← add_assoc]
  simpa only [Nat.sub_self, Nat.mul_zero, pair, s] using hd

/-- For residue 1 set aside the last entry. For residue 2 first play
the last two entries and set aside their sum, leaving an extra 2. -/
theorem lower (n : ℕ) : ∃ B, Reach (start n) B ∧ B.count 0 = answer n := by
  by_cases hn : n ≤ 2
  · refine ⟨start n, Reach.refl _, ?_⟩
    have h : n = 0 ∨ n = 1 ∨ n = 2 := by omega
    rcases h with rfl | rfl | rfl <;> decide
  have finished : ∀ {A : Board} (T : Board), Good A → T.count 0 = 0 →
      T.card + 1 = (if n%4=0 ∨ n%4=3 ∨ n=1 then 1 else 2) →
      Reach (start n) (A + T) → ∃ B, Reach (start n) B ∧ B.count 0 = answer n := by
    intro A T good nozero hc hr
    obtain ⟨x,z,hx,hg⟩ := finishGood good
    have h := hr.trans (hg.add T)
    have card := Reach.size h
    rw [size_start] at card
    simp only [s, card_add, card_replicate, card_singleton] at card
    refine ⟨_, h, ?_⟩
    rw [count_add, count_add, nozero, answer, ← hc]
    simp [s, show 0 ≠ x by omega]
    omega
  by_cases h : n%4=0 ∨ n%4=3
  · exact finished 0 (allGood n (by omega) h) (by simp)
      (by simp; omega) (by rw [add_zero]; exact Reach.refl _)
  by_cases h1 : n%4=1
  · apply finished (s n) (allGood (n-1) (by omega) (by omega))
    · simp [s, show 0 ≠ n by omega]
    · simp [s]; omega
    · rw [← show n - 1 + 1 = n by omega, start_succ, Nat.add_sub_cancel]
      exact Reach.refl _
  · apply finished (s ((n-1)+n)) (plusTwo (n-2) (by omega) (by omega))
    · simp [s, show 0 ≠ (n-1)+n by omega]
    · simp [s]; omega
    · have hstep := (Reach.step (n-1) n (by omega)).add (start (n-2))
      rw [show 2 * (n - (n - 1)) = 2 by omega] at hstep
      have he : start n = start (n-2) + s (n-1) + s n := by
        conv => lhs; rw [← show n - 2 + 1 + 1 = n by omega, start_succ, start_succ]
        rw [show n - 2 + 1 = n - 1 by omega, show n - 1 + 1 = n by omega]
      rw [he]
      simpa only [add_assoc, add_left_comm, add_comm] using hstep

/-- Math.SE 4969636. A finite play attaining the stated count exists, and
no finite play can do better. This includes the empty and one-entry boards. -/
theorem maximum_zeros (n : ℕ) :
    (∃ B : Board, Reach (start n) B ∧ B.count 0 = answer n) ∧
    ∀ B : Board, Reach (start n) B → B.count 0 ≤ answer n := by
  exact ⟨lower n, fun _ h => upper h⟩

#print axioms upper
#print axioms lower
#print axioms maximum_zeros
end N1P2
