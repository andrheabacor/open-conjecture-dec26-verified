import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Multiset
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Combinatorics.Hall.Basic
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.Hamiltonian
import Mathlib.Combinatorics.SimpleGraph.Star
import Mathlib.GroupTheory.Perm.List
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Written on the Wall II, Conjecture 199 in the range 8n ≤ 19κ + 16

This builds on the local PmM8.lean, retaining its path repair, assembly, Chvátal–Erdős
argument and definitions. We strengthen the selection of two-leaf stars by using a reverse
induction for small low sets and counting edges from unused leaves for large low sets.
We also match low paths to whole high paths and use the incompatibility of the last
vertex of each low path with the starts of all other low paths.
-/

namespace D30W1
open SimpleGraph

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V}

section Repair
/-- Consecutive entries allowed while a path is under construction: an edge of `G`, or a pair
with one entry in `I` and the other in `H`. -/
def Loose (G : SimpleGraph V) (I H : Finset V) (u v : V) : Prop :=
  G.Adj u v ∨ (u ∈ I ∧ v ∈ H) ∨ (u ∈ H ∧ v ∈ I)

omit [DecidableEq V] in
lemma Loose.symm {I H : Finset V} {u v : V} (h : Loose G I H u v) : Loose G I H v u := by
  rcases h with h | h | h
  · exact Or.inl h.symm
  · exact Or.inr (Or.inr h.symm)
  · exact Or.inr (Or.inl h.symm)

omit [DecidableEq V] in
lemma isChain_loose_reverse {I H : Finset V} {l : List V} (h : l.IsChain (Loose G I H)) :
    l.reverse.IsChain (Loose G I H) := by
  rw [List.isChain_reverse]
  exact h.imp fun _ _ h => h.symm

open Classical in
/-- Number of consecutive pairs of `l` which are not edges. -/
noncomputable def bad (G : SimpleGraph V) : List V → ℕ
  | [] => 0
  | [_] => 0
  | a :: b :: l => (if G.Adj a b then 0 else 1) + bad G (b :: l)

omit [DecidableEq V] in
lemma bad_append (l : List V) (a b : V) (m : List V) :
    bad G (l ++ a :: b :: m) = bad G (l ++ [a]) + bad G [a, b] + bad G (b :: m) := by
  induction l with
  | nil => simp [bad]
  | cons c l ih =>
    cases l with
    | nil => simp [bad]; omega
    | cons d l =>
      simp only [List.cons_append, bad] at ih ⊢
      omega

omit [DecidableEq V] in
lemma bad_pair_comm (a b : V) : bad G [a, b] = bad G [b, a] := by
  by_cases h : G.Adj a b
  · simp [bad, h, h.symm]
  · have h' : ¬ G.Adj b a := fun h' => h h'.symm
    simp [bad, h, h']

omit [DecidableEq V] in
lemma bad_reverse (l : List V) : bad G l.reverse = bad G l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    cases l with
    | nil => rfl
    | cons b l =>
      have : (a :: b :: l).reverse = l.reverse ++ b :: a :: [] := by simp
      rw [this, bad_append, bad_pair_comm, ← List.reverse_cons, ih]
      simp only [bad]
      omega

omit [DecidableEq V] in
lemma isChain_of_bad_eq_zero (l : List V) (h : bad G l = 0) : l.IsChain G.Adj := by
  induction l with
  | nil => simp
  | cons a l ih =>
    cases l with
    | nil => simp
    | cons b l =>
      simp only [bad] at h
      rw [List.isChain_cons_cons]
      refine ⟨?_, ih (by omega)⟩
      by_contra hc
      simp [hc] at h

omit [DecidableEq V] in
lemma exists_bad (l : List V) (h : bad G l ≠ 0) :
    ∃ a u v b, l = a ++ u :: v :: b ∧ ¬ G.Adj u v := by
  induction l with
  | nil => simp [bad] at h
  | cons a l ih =>
    cases l with
    | nil => simp [bad] at h
    | cons b l =>
      by_cases hab : G.Adj a b
      · simp only [bad, hab, ite_true, zero_add] at h
        obtain ⟨s, u, v, t, h1, h2⟩ := ih h
        exact ⟨a :: s, u, v, t, by simp [h1], h2⟩
      · exact ⟨[], a, b, l, rfl, hab⟩

omit [DecidableEq V] in
/-- Reversing a middle segment. -/
lemma flip {I H : Finset V} {A M B : List V} {s p q t : V}
    (hl : (A ++ s :: (p :: M ++ q :: t :: B)).IsChain (Loose G I H))
    (hsq : Loose G I H s q) (hpt : Loose G I H p t) :
    (A ++ s :: (q :: M.reverse ++ p :: t :: B)).IsChain (Loose G I H) := by
  have e1 : A ++ s :: (p :: M ++ q :: t :: B) = (A ++ [s]) ++ ((p :: M ++ [q]) ++ (t :: B)) := by
    simp
  have e2 : A ++ s :: (q :: M.reverse ++ p :: t :: B)
      = (A ++ [s]) ++ ((p :: M ++ [q]).reverse ++ (t :: B)) := by simp
  rw [e1, List.isChain_append] at hl
  obtain ⟨h1, h23, -⟩ := hl
  rw [List.isChain_append] at h23
  obtain ⟨h2, h3, -⟩ := h23
  rw [e2]
  refine List.isChain_append.mpr
    ⟨h1, List.isChain_append.mpr ⟨isChain_loose_reverse h2, h3, ?_⟩, ?_⟩
  · intro x hx y hy
    rw [show (p :: M ++ [q]).reverse = (q :: M.reverse) ++ [p] by simp,
      List.getLast?_concat] at hx
    simp at hx hy
    subst hx hy
    exact hpt
  · intro x hx y hy
    simp at hx hy
    subst hx hy
    exact hsq

omit [DecidableEq V] in
lemma bad_flip {A M B : List V} {s p q t : V} :
    bad G (A ++ s :: (q :: M.reverse ++ p :: t :: B)) + bad G [s, p] + bad G [q, t]
      = bad G (A ++ s :: (p :: M ++ q :: t :: B)) + bad G [s, q] + bad G [p, t] := by
  have e1 := bad_append (G := G) A s p (M ++ q :: t :: B)
  have e2 := bad_append (G := G) (p :: M) q t B
  have e3 := bad_append (G := G) A s q (M.reverse ++ p :: t :: B)
  have e4 := bad_append (G := G) (q :: M.reverse) p t B
  have e5 := bad_reverse (G := G) (p :: M ++ [q])
  simp only [List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
    List.cons_append] at *
  omega

/-- One improving step at a pair `h, i` which is not an edge. -/
lemma step {I H : Finset V} (hHI : Disjoint I H) {μ : ℕ}
    (hI : ∀ i ∈ I, ∀ j ∈ I, ¬ G.Adj i j)
    (hH : ∀ h ∈ H, ∀ T : Finset V, (∀ i, i ∈ T ↔ i ∈ I ∧ G.Adj h i) → μ + 2 ≤ T.card)
    [Fintype V]
    (hQ : ∀ i ∈ I, ∀ T : Finset V, (∀ v ∈ T, v ∉ I ∧ ¬ G.Adj i v) → T.card ≤ μ)
    {A B : List V} {h i : V} (hN : (A ++ h :: i :: B).Nodup) (hall : ∀ v, v ∈ A ++ h :: i :: B)
    (hc : (A ++ h :: i :: B).IsChain (Loose G I H)) (hh : h ∈ H) (hi : i ∈ I)
    (hhi : ¬ G.Adj h i) :
    ∃ l : List V, l.Perm (A ++ h :: i :: B) ∧ l.IsChain (Loose G I H) ∧
      bad G l < bad G (A ++ h :: i :: B) := by
  classical
  -- find `y` in `I` followed by `q`, with `h ~ y` and `i ~ q`
  obtain ⟨C, y, q, D, hl, hy, hhy, hiq⟩ : ∃ C y q D, A ++ h :: i :: B = C ++ y :: q :: D ∧
      y ∈ I ∧ G.Adj h y ∧ G.Adj i q := by
    generalize A ++ h :: i :: B = l at hN hall hc
    set S := I.filter (fun j => G.Adj h j ∧ l.idxOf j + 1 < l.length) with hS
    have hScard : μ + 1 ≤ S.card := by
      have h1 := hH h hh (I.filter (G.Adj h)) (by simp)
      have h2 : ((I.filter (G.Adj h)) \ S).card ≤ 1 := by
        rw [Finset.card_le_one]
        intro a ha b hb
        simp only [hS, Finset.mem_sdiff, Finset.mem_filter, not_and, not_lt] at ha hb
        have ha1 := ha.2 ha.1.1 ha.1.2
        have hb1 := hb.2 hb.1.1 hb.1.2
        have ha2 := List.idxOf_lt_length_iff.mpr (hall a)
        have hb2 := List.idxOf_lt_length_iff.mpr (hall b)
        exact (List.idxOf_inj (hall a)).mp (by omega)
      have h3 := Finset.le_card_sdiff S (I.filter (G.Adj h))
      omega
    have hnext : ∀ y ∈ S, ∃ C q D, l = C ++ y :: q :: D := by
      intro y hy
      have hlt := (Finset.mem_filter.mp hy).2.2
      refine ⟨l.take (l.idxOf y), l[l.idxOf y + 1], l.drop (l.idxOf y + 2), ?_⟩
      conv_lhs => rw [← List.take_append_drop (l.idxOf y) l]
      rw [List.drop_eq_getElem_cons (by omega), List.drop_eq_getElem_cons hlt]
      simp
    choose! C q D hCq using hnext
    have hinj : Set.InjOn q S := by
      intro a ha b hb hab
      have h1 := hCq a ha
      have h2 := hCq b hb
      have i1 : l.idxOf (q a) = (C a).length + 1 := by
        have : ((C a ++ [a]) ++ q a :: D a).Nodup := by
          rw [h1] at hN; simpa using hN
        rw [h1, show C a ++ a :: q a :: D a = (C a ++ [a]) ++ q a :: D a by simp,
          List.idxOf_append_of_notMem]
        · simp
        · intro hm
          exact (List.disjoint_of_nodup_append this) hm (by simp)
      have i2 : l.idxOf (q b) = (C b).length + 1 := by
        have : ((C b ++ [b]) ++ q b :: D b).Nodup := by
          rw [h2] at hN; simpa using hN
        rw [h2, show C b ++ b :: q b :: D b = (C b ++ [b]) ++ q b :: D b by simp,
          List.idxOf_append_of_notMem]
        · simp
        · intro hm
          exact (List.disjoint_of_nodup_append this) hm (by simp)
      rw [hab, i2] at i1
      have h3 := h1.symm.trans h2
      have := (List.append_inj h3 (by omega)).2
      exact (List.cons.inj this).1
    have hbig : μ < (S.image q).card := by
      rw [Finset.card_image_of_injOn hinj]; omega
    obtain ⟨v, hv, hvi⟩ : ∃ v ∈ S.image q, ¬ (v ∉ I ∧ ¬ G.Adj i v) := by
      by_contra hcon
      push Not at hcon
      exact absurd (hQ i hi (S.image q) (fun v hv => hcon v hv)) (by omega)
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hv
    have hy' := Finset.mem_filter.mp hy
    refine ⟨C y, y, q y, D y, hCq y hy, hy'.1, hy'.2.1, ?_⟩
    have hqI : q y ∉ I := by
      have h1 := hc
      rw [hCq y hy, List.isChain_append] at h1
      have h2 := (List.isChain_cons_cons.mp h1.2.1).1
      intro hqI
      rcases h2 with h2 | h2 | h2
      · exact hI _ hy'.1 _ hqI h2
      · exact Finset.disjoint_left.mp hHI hqI h2.2
      · exact Finset.disjoint_left.mp hHI hy'.1 h2.1
    by_contra hcon
    exact hvi ⟨hqI, hcon⟩
  have hl' : (A ++ [h]) ++ (i :: B) = (C ++ [y]) ++ (q :: D) := by simpa using hl
  have hbhi : bad G [h, i] = 1 := by simp [bad, hhi]
  rcases List.append_eq_append_iff.mp hl' with ⟨m, h1, h2⟩ | ⟨m, h1, h2⟩
  · -- `y` comes after `i`
    cases m with
    | nil =>
      have : y = h := by
        rw [List.append_nil] at h1
        simpa using (List.append_inj' h1 rfl).2
      exact absurd hhy (by simp [this])
    | cons i' m =>
      obtain ⟨rfl, h2⟩ : i = i' ∧ B = m ++ q :: D := by simpa using h2
      rcases List.eq_nil_or_concat m with rfl | ⟨M, y', rfl⟩
      · have h3 := (List.append_inj' h1 rfl).2
        simp at h3
        exact absurd hhy (by rw [h3]; exact hhi)
      · have : y' = y := by
          rw [show A ++ [h] ++ i :: M.concat y' = (A ++ [h] ++ i :: M) ++ [y'] by simp] at h1
          simpa using (List.append_inj' h1 rfl).2.symm
        subst this
        obtain rfl : B = M.concat y' ++ q :: D := by simpa using h2
        have e' : A ++ h :: i :: (M.concat y' ++ q :: D)
          = A ++ h :: (i :: M ++ y' :: q :: D) := by simp
        simp only [e'] at hc ⊢
        refine ⟨_, ?_, flip hc (Or.inl hhy) (Or.inl hiq), ?_⟩
        · simp only [List.cons_append]
          refine List.Perm.append_left _ (List.Perm.cons _ ?_)
          have := (List.reverse_perm (i :: M ++ [y'])).append_right (q :: D)
          simpa using this
        · have := bad_flip (G := G) (A := A) (M := M) (B := D) (s := h) (p := i) (q := y') (t := q)
          have h5 : bad G [h, y'] = 0 := by simp [bad, hhy]
          have h6 : bad G [i, q] = 0 := by simp [bad, hiq]
          omega
  · -- `y` comes before `h`
    cases m with
    | nil =>
      have : h = y := by
        rw [List.append_nil] at h1
        simpa using (List.append_inj' h1 rfl).2
      exact absurd hhy (by simp [this])
    | cons q' m =>
      obtain ⟨rfl, h2⟩ : q = q' ∧ D = m ++ i :: B := by simpa using h2
      rcases List.eq_nil_or_concat m with rfl | ⟨M, h', rfl⟩
      · have h3 := (List.append_inj' h1 rfl).2
        simp at h3
        exact absurd hiq (by rw [← h3]; exact fun hh => hhi hh.symm)
      · have : h' = h := by
          rw [show C ++ [y] ++ q :: M.concat h' = (C ++ [y] ++ q :: M) ++ [h'] by simp] at h1
          simpa using (List.append_inj' h1 rfl).2.symm
        subst this
        obtain rfl : D = M.concat h' ++ i :: B := by simpa using h2
        have e' : C ++ y :: q :: (M.concat h' ++ i :: B)
          = C ++ y :: (q :: M ++ h' :: i :: B) := by simp
        rw [hl, e'] at hc ⊢
        refine ⟨_, ?_, flip hc (Or.inl hhy.symm) (Or.inl hiq.symm), ?_⟩
        · simp only [List.cons_append]
          refine List.Perm.append_left _ (List.Perm.cons _ ?_)
          have := (List.reverse_perm (q :: M ++ [h'])).append_right (i :: B)
          simpa using this
        · have := bad_flip (G := G) (A := C) (M := M) (B := B) (s := y) (p := q) (q := h') (t := i)
          have h5 : bad G [y, h'] = 0 := by simp [bad, hhy.symm]
          have h6 : bad G [q, i] = 0 := by simp [bad, hiq.symm]
          omega

/-- **Repair.** A loose spanning path can be turned into a genuine one. -/
lemma repair [Fintype V] {I H : Finset V} (hHI : Disjoint I H) {μ : ℕ}
    (hI : ∀ i ∈ I, ∀ j ∈ I, ¬ G.Adj i j)
    (hH : ∀ h ∈ H, ∀ T : Finset V, (∀ i, i ∈ T ↔ i ∈ I ∧ G.Adj h i) → μ + 2 ≤ T.card)
    (hQ : ∀ i ∈ I, ∀ T : Finset V, (∀ v ∈ T, v ∉ I ∧ ¬ G.Adj i v) → T.card ≤ μ) (n : ℕ) :
    ∀ l : List V, bad G l ≤ n → l.Nodup → (∀ v, v ∈ l) → l.IsChain (Loose G I H) →
      ∃ l' : List V, l'.Nodup ∧ (∀ v, v ∈ l') ∧ l'.IsChain G.Adj := by
  induction n with
  | zero => exact fun l h h1 h2 _ => ⟨l, h1, h2, isChain_of_bad_eq_zero l (by omega)⟩
  | succ n ih =>
    intro l h h1 h2 h3
    by_cases h0 : bad G l = 0
    · exact ⟨l, h1, h2, isChain_of_bad_eq_zero l h0⟩
    obtain ⟨A, u, v, B, rfl, huv⟩ := exists_bad l h0
    have h4 := h3
    rw [List.isChain_append] at h4
    rcases (List.isChain_cons_cons.mp h4.2.1).1 with h5 | h5 | h5
    · exact absurd h5 huv
    · have e : (A ++ u :: v :: B).reverse = B.reverse ++ v :: u :: A.reverse := by simp
      have hr := List.reverse_perm (A ++ u :: v :: B)
      have h3' := isChain_loose_reverse h3
      rw [e] at hr h3'
      obtain ⟨l, p, c, b⟩ := step hHI hI hH hQ (hr.nodup_iff.mpr h1)
        (fun x => hr.mem_iff.mpr (h2 x)) h3' h5.2 h5.1 (fun hh => huv hh.symm)
      rw [← e, bad_reverse] at b
      exact ih l (by omega) ((p.trans hr).nodup_iff.mpr h1)
        (fun x => (p.trans hr).mem_iff.mpr (h2 x)) c
    · obtain ⟨l, p, c, b⟩ := step hHI hI hH hQ h1 h2 h3 h5.1 h5.2 huv
      exact ih l (by omega) (p.nodup_iff.mpr h1) (fun x => p.mem_iff.mpr (h2 x)) c

end Repair

section Assemble

/-- `1` on `I` and `-1` off `I`. -/
def sgn (I : Finset V) (v : V) : ℤ := if v ∈ I then 1 else -1

/-- A list from `a` to `b` satisfying `Loose` at every step, with both ends in `I ∪ H`.
Distinctness is imposed separately. -/
def Piece (G : SimpleGraph V) (I H : Finset V) (a b : V) (l : List V) : Prop :=
  l.IsChain (Loose G I H) ∧ l.head? = some a ∧ l.getLast? = some b ∧
    (a ∈ I ∨ a ∈ H) ∧ (b ∈ I ∨ b ∈ H)

omit [DecidableEq V] in
lemma Piece.reverse {I H : Finset V} {a b : V} {l : List V} (h : Piece G I H a b l) :
    Piece G I H b a l.reverse := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  exact ⟨isChain_loose_reverse h1, by simp [h3], by simp [h2], h5, h4⟩

lemma Piece.append {I H : Finset V} {a b c d : V} {l m : List V} (h : Piece G I H a b l)
    (h' : Piece G I H c d m) (hs : sgn I b + sgn I c = 0) : Piece G I H a d (l ++ m) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  obtain ⟨g1, g2, g3, g4, g5⟩ := h'
  refine ⟨List.isChain_append.mpr ⟨h1, g1, ?_⟩, by simp [h2], by simp [g3], h4, g5⟩
  intro x hx y hy
  rw [h3] at hx
  rw [g2] at hy
  simp only [Option.mem_def, Option.some.injEq] at hx hy
  subst hx hy
  unfold sgn at hs
  by_cases hb : b ∈ I <;> by_cases hc : c ∈ I
  · simp [hb, hc] at hs
  · exact Or.inr (Or.inl ⟨hb, g4.resolve_left hc⟩)
  · exact Or.inr (Or.inr ⟨h5.resolve_left hb, hc⟩)
  · simp [hb, hc] at hs

lemma sgn_cases (I : Finset V) (v : V) : sgn I v = 1 ∨ sgn I v = -1 := by
  unfold sgn; split_ifs <;> simp

/-- Two pieces with opposite kinds of ends can be joined. -/
lemma join_two {I H : Finset V} {a b c d : V} {l m : List V} (h : Piece G I H a b l)
    (h' : Piece G I H c d m)
    (hs : ¬ (sgn I a + sgn I b + (sgn I c + sgn I d) = 4 ∨
      sgn I a + sgn I b + (sgn I c + sgn I d) = -4)) :
    ∃ a' b' p, Piece G I H a' b' p ∧ (p : Multiset V) = l + m ∧
      sgn I a' + sgn I b' = sgn I a + sgn I b + (sgn I c + sgn I d) := by
  have e1 : ((l.reverse : List V) : Multiset V) = l := Multiset.coe_reverse l
  have e2 : ((m.reverse : List V) : Multiset V) = m := Multiset.coe_reverse m
  by_cases h1 : sgn I b + sgn I c = 0
  · exact ⟨a, d, l ++ m, h.append h' h1, by simp, by linarith⟩
  by_cases h2 : sgn I b + sgn I d = 0
  · exact ⟨a, c, l ++ m.reverse, h.append h'.reverse h2, by simp [← Multiset.coe_add, e2],
      by linarith⟩
  by_cases h3 : sgn I a + sgn I c = 0
  · exact ⟨b, d, l.reverse ++ m, h.reverse.append h' h3, by simp [← Multiset.coe_add, e1],
      by linarith⟩
  by_cases h4 : sgn I a + sgn I d = 0
  · exact ⟨b, c, l.reverse ++ m.reverse, h.reverse.append h'.reverse h4,
      by simp [← Multiset.coe_add, e1, e2], by linarith⟩
  exfalso
  apply hs
  rcases sgn_cases I a with ha | ha <;> rcases sgn_cases I b with hb | hb <;>
    rcases sgn_cases I c with hc | hc <;> rcases sgn_cases I d with hd | hd <;>
    simp_all

/-- Assemble a nonempty family of pieces into a single loose chain preserving the multiset
of entries, provided the two endpoint counts differ by at most two. -/
lemma assemble {I H : Finset V} (n : ℕ) : ∀ Ps : Multiset (V × V × List V), Ps.card = n + 1 →
    (∀ p ∈ Ps, Piece G I H p.1 p.2.1 p.2.2) →
    -2 ≤ (Ps.map fun p => sgn I p.1 + sgn I p.2.1).sum →
    (Ps.map fun p => sgn I p.1 + sgn I p.2.1).sum ≤ 2 →
    ∃ l : List V, l.IsChain (Loose G I H) ∧
      (l : Multiset V) = (Ps.map fun p => (p.2.2 : Multiset V)).sum := by
  induction n with
  | zero =>
    intro Ps hc hP _ _
    obtain ⟨p, rfl⟩ := Multiset.card_eq_one.mp hc
    exact ⟨p.2.2, (hP p (by simp)).1, by simp⟩
  | succ n ih =>
    intro Ps hc hP h1 h2
    obtain ⟨p, hp⟩ := Multiset.card_pos_iff_exists_mem.mp (by omega : 0 < Ps.card)
    obtain ⟨Q, rfl⟩ := Multiset.exists_cons_of_mem hp
    have hQc : Q.card = n + 1 := by simpa using hc
    simp only [Multiset.map_cons, Multiset.sum_cons] at h1 h2
    obtain ⟨q, hq, hpq⟩ : ∃ q ∈ Q, ¬ (sgn I p.1 + sgn I p.2.1 + (sgn I q.1 + sgn I q.2.1) = 4 ∨
        sgn I p.1 + sgn I p.2.1 + (sgn I q.1 + sgn I q.2.1) = -4) := by
      by_contra hcon
      push Not at hcon
      have hrng : ∀ q : V × V × List V, -2 ≤ sgn I q.1 + sgn I q.2.1 ∧
          sgn I q.1 + sgn I q.2.1 ≤ 2 := by
        intro q
        rcases sgn_cases I q.1 with h | h <;> rcases sgn_cases I q.2.1 with h' | h' <;>
          simp [h, h']
      obtain ⟨q, hq⟩ := Multiset.card_pos_iff_exists_mem.mp (by omega : 0 < Q.card)
      have hp := hrng p
      have hq' := hrng q
      rcases hcon q hq with h | h
      · have : ∀ x ∈ Q.map (fun p => sgn I p.1 + sgn I p.2.1), (2 : ℤ) ≤ x := by
          intro x hx
          obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.mp hx
          have := hrng r
          rcases hcon r hr with h | h <;> omega
        have := Multiset.card_nsmul_le_sum this
        simp only [Multiset.card_map, hQc, nsmul_eq_mul] at this
        push_cast at this
        have : (0 : ℤ) ≤ n := by positivity
        linarith
      · have : ∀ x ∈ Q.map (fun p => sgn I p.1 + sgn I p.2.1), x ≤ (-2 : ℤ) := by
          intro x hx
          obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.mp hx
          have := hrng r
          rcases hcon r hr with h | h <;> omega
        have := Multiset.sum_le_card_nsmul _ _ this
        simp only [Multiset.card_map, hQc, nsmul_eq_mul] at this
        push_cast at this
        have : (0 : ℤ) ≤ n := by positivity
        linarith
    obtain ⟨R, rfl⟩ := Multiset.exists_cons_of_mem hq
    obtain ⟨a, b, l, hl, he, hs⟩ := join_two (hP p (by simp)) (hP q (by simp)) hpq
    obtain ⟨m, hm, hm'⟩ := ih ((a, b, l) ::ₘ R) (by simpa using hQc) (by
        intro r hr
        rcases Multiset.mem_cons.mp hr with rfl | hr
        · exact hl
        · exact hP r (by simp [hr]))
      (by simp only [Multiset.map_cons, Multiset.sum_cons, hs] at h1 h2 ⊢; linarith)
      (by simp only [Multiset.map_cons, Multiset.sum_cons, hs] at h1 h2 ⊢; linarith)
    refine ⟨m, hm, ?_⟩
    rw [hm']
    simp only [Multiset.map_cons, Multiset.sum_cons, he, add_assoc]

end Assemble

section Cover

/-- A list from `a` to `b` with adjacent consecutive entries. Repetitions are allowed here.
The multiset equality in `IsCover` rules them out for paths of a cover. -/
def Run (G : SimpleGraph V) (a b : V) (l : List V) : Prop :=
  l.IsChain G.Adj ∧ l.head? = some a ∧ l.getLast? = some b

omit [DecidableEq V] in
lemma Run.join {a b c d : V} {l m : List V} (h : Run G a b l) (h' : Run G c d m)
    (hac : G.Adj a c) : Run G b d (l.reverse ++ m) := by
  obtain ⟨h1, h2, h3⟩ := h
  obtain ⟨g1, g2, g3⟩ := h'
  refine ⟨List.isChain_append.mpr ⟨?_, g1, ?_⟩, by simp [h3], by simp [g3]⟩
  · rw [List.isChain_reverse]
    exact h1.imp fun _ _ h => h.symm
  · intro x hx y hy
    rw [List.getLast?_reverse, h2] at hx
    rw [g2] at hy
    simp only [Option.mem_def, Option.some.injEq] at hx hy
    subst hx hy
    exact hac

/-- Families of disjoint paths partitioning `S`. -/
def IsCover (G : SimpleGraph V) (S : Finset V) (Ps : Multiset (V × V × List V)) : Prop :=
  (∀ p ∈ Ps, Run G p.1 p.2.1 p.2.2) ∧ (Ps.map fun p => (p.2.2 : Multiset V)).sum = S.val

omit [DecidableEq V] in
lemma exists_cover (S : Finset V) {N : ℕ} (hN : N ≤ S.card) :
    ∃ Ps, IsCover G S Ps ∧ N ≤ Ps.card ∧
      (Ps.card = N ∨ ∀ p q R, Ps = p ::ₘ q ::ₘ R → ¬ G.Adj p.1 q.1 ∧ ¬ G.Adj p.2.1 q.1) := by
  classical
  have hex : ∃ n, ∃ Ps, IsCover G S Ps ∧ N ≤ Ps.card ∧ Ps.card = n := by
    refine ⟨S.card, S.val.map (fun v => (v, v, [v])), ⟨?_, ?_⟩, by simpa using hN, by simp⟩
    · intro p hp
      obtain ⟨v, -, rfl⟩ := Multiset.mem_map.mp hp
      simp [Run]
    · rw [Multiset.map_map]
      simp
  obtain ⟨Ps, h1, h2, h3⟩ := Nat.find_spec hex
  refine ⟨Ps, h1, h2, ?_⟩
  by_cases h4 : Ps.card = N
  · exact Or.inl h4
  refine Or.inr fun p q R hR => ?_
  subst hR
  have hm := Nat.find_min hex (m := R.card + 1) (by rw [← h3]; simp)
  have hc : N ≤ R.card + 1 := by simp at h2 h4; omega
  constructor
  · intro hpq
    refine hm ⟨(p.2.1, q.2.1, p.2.2.reverse ++ q.2.2) ::ₘ R, ⟨?_, ?_⟩, by simpa using hc, by simp⟩
    · intro r hr
      rcases Multiset.mem_cons.mp hr with rfl | hr
      · exact (h1.1 p (by simp)).join (h1.1 q (by simp)) hpq
      · exact h1.1 r (by simp [hr])
    · rw [← h1.2]
      simp only [Multiset.map_cons, Multiset.sum_cons, ← Multiset.coe_add, Multiset.coe_reverse,
        add_assoc]
  · intro hpq
    refine hm ⟨(p.1, q.2.1, p.2.2 ++ q.2.2) ::ₘ R, ⟨?_, ?_⟩, by simpa using hc, by simp⟩
    · intro r hr
      rcases Multiset.mem_cons.mp hr with rfl | hr
      · have hp := h1.1 p (by simp)
        have hr : Run G p.2.1 p.1 p.2.2.reverse := by
          refine ⟨?_, by simp [hp.2.2], by simp [hp.2.1]⟩
          rw [List.isChain_reverse]
          exact hp.1.imp fun _ _ h => h.symm
        simpa using hr.join (h1.1 q (by simp)) hpq
      · exact h1.1 r (by simp [hr])
    · rw [← h1.2]
      simp only [Multiset.map_cons, Multiset.sum_cons, ← Multiset.coe_add, add_assoc]

/-- The same, indexed by the set `A` of first vertices of the paths. -/
lemma exists_cover' (S : Finset V) {N : ℕ} (hN : N ≤ S.card) :
    ∃ (A : Finset V) (e : V → V) (P : V → List V), A ⊆ S ∧ N ≤ A.card ∧
      (∀ a ∈ A, Run G a (e a) (P a) ∧ e a ∈ S) ∧
      ∑ a ∈ A, (P a : Multiset V) = S.val ∧
      (A.card = N ∨ ∀ a ∈ A, ∀ b ∈ A, ¬ G.Adj a b ∧ (a ≠ b → ¬ G.Adj (e a) b)) := by
  classical
  obtain ⟨Ps, ⟨h1, h2⟩, h3, h4⟩ := exists_cover (G := G) S hN
  have hle : ∀ Qs : Multiset (V × V × List V), (∀ p ∈ Qs, Run G p.1 p.2.1 p.2.2) →
      Qs.map Prod.fst ≤ (Qs.map fun p => (p.2.2 : Multiset V)).sum := by
    intro Qs
    induction Qs using Multiset.induction_on with
    | empty => simp
    | cons p Qs ih =>
      intro h
      rw [Multiset.map_cons, Multiset.map_cons, Multiset.sum_cons, ← Multiset.singleton_add]
      refine add_le_add ?_ (ih fun q hq => h q (by simp [hq]))
      rw [Multiset.singleton_le]
      exact List.mem_of_mem_head? (h p (by simp)).2.1
  have hle' := hle Ps h1
  rw [h2] at hle'
  have hnd : (Ps.map Prod.fst).Nodup := Multiset.nodup_of_le hle' S.nodup
  have hinj : ∀ p ∈ Ps, ∀ q ∈ Ps, p.1 = q.1 → p = q := Multiset.inj_on_of_nodup_map hnd
  let A : Finset V := ⟨Ps.map Prod.fst, hnd⟩
  have hA : ∀ a, a ∈ A ↔ ∃ p ∈ Ps, p.1 = a := by
    intro a
    exact Multiset.mem_map
  have hch : ∀ a, ∃ p : V × V × List V, a ∈ A → p ∈ Ps ∧ p.1 = a := by
    intro a
    by_cases ha : a ∈ A
    · obtain ⟨p, hp⟩ := (hA a).mp ha
      exact ⟨p, fun _ => hp⟩
    · exact ⟨(a, a, []), fun h => absurd h ha⟩
  choose c hc using hch
  have hcp : ∀ p ∈ Ps, c p.1 = p := by
    intro p hp
    have := hc p.1 ((hA _).mpr ⟨p, hp, rfl⟩)
    exact hinj _ this.1 _ hp this.2
  refine ⟨A, fun a => (c a).2.1, fun a => (c a).2.2, ?_, ?_, ?_, ?_, ?_⟩
  · intro a ha
    exact Multiset.mem_of_le hle' ha
  · simpa [A] using h3
  · intro a ha
    obtain ⟨h5, h6⟩ := hc a ha
    have h7 := h1 _ h5
    refine ⟨by rw [h6] at h7; exact h7, ?_⟩
    have : ((c a).2.2 : Multiset V) ≤ S.val := by
      rw [← h2]
      exact Multiset.single_le_sum (by simp) _
        (Multiset.mem_map_of_mem (fun p : V × V × List V => (p.2.2 : Multiset V)) h5)
    exact Multiset.mem_of_le this (List.mem_of_mem_getLast? h7.2.2)
  · rw [← h2]
    change ((Ps.map Prod.fst).map _).sum = _
    rw [Multiset.map_map]
    refine congrArg _ (Multiset.map_congr rfl fun p hp => ?_)
    simp [hcp p hp]
  · rcases h4 with h4 | h4
    · left; simpa [A] using h4
    · right
      intro a ha b hb
      obtain ⟨p, hp, rfl⟩ := (hA a).mp ha
      obtain ⟨q, hq, rfl⟩ := (hA b).mp hb
      by_cases he : p.1 = q.1
      · exact ⟨fun h => h.ne he, fun h => absurd he h⟩
      simp only [hcp p hp]
      obtain ⟨Q, rfl⟩ := Multiset.exists_cons_of_mem hp
      have hqp : q ≠ p := fun h => he (by rw [h])
      obtain ⟨R, rfl⟩ := Multiset.exists_cons_of_mem
        ((Multiset.mem_cons.mp hq).resolve_left hqp)
      exact ⟨(h4 p q R rfl).1, fun _ => (h4 p q R rfl).2⟩

/-- Hall's theorem for a finite set of indices. -/
lemma hall (A : Finset V) (t : V → Finset V)
    (h : ∀ s ⊆ A, s.card ≤ (s.biUnion t).card) :
    ∃ f : V → V, Set.InjOn f A ∧ ∀ a ∈ A, f a ∈ t a := by
  classical
  have := (Finset.all_card_le_biUnion_card_iff_exists_injective (fun a : A => t a)).mp (by
    intro s
    have h1 := h (s.map (Function.Embedding.subtype _)) (by
      intro x hx
      obtain ⟨y, -, rfl⟩ := Finset.mem_map.mp hx
      exact y.2)
    rw [Finset.card_map] at h1
    refine h1.trans (Finset.card_le_card ?_)
    intro x hx
    simp only [Finset.mem_biUnion, Finset.mem_map, Function.Embedding.subtype_apply] at hx ⊢
    obtain ⟨a, ⟨b, hb, rfl⟩, hx⟩ := hx
    exact ⟨b, hb, hx⟩)
  obtain ⟨f, hf, hf'⟩ := this
  refine ⟨fun a => if h : a ∈ A then f ⟨a, h⟩ else a, ?_, ?_⟩
  · intro a ha b hb hab
    have ha' : a ∈ A := ha
    have hb' : b ∈ A := hb
    simp only [ha', hb', dite_eq_left] at hab
    simpa using hf hab
  · intro a ha
    simpa [ha] using hf' ⟨a, ha⟩

/-- Select distinct centres in `L` with two neighbours each in `I`, all leaves distinct.
When `L` and `I` are disjoint, as in `dense_list`, the stars are vertex-disjoint. -/
lemma cherries (L I : Finset V) [DecidableRel G.Adj] {k μ x : ℕ}
    (hd : ∀ v ∈ L, (I.filter (G.Adj v)).card ≤ μ + 1)
    (hk : μ + 1 ≤ k)
    (hx : x = 0 ∨
      (2 * L.card ≤ k ∧ (x - 1) * k + L.card < ∑ v ∈ L, (I.filter (G.Adj v)).card) ∨
      (∃ c : ℕ, (∀ i ∈ I, c ≤ (L.filter (G.Adj i)).card) ∧
        (x - 1) * μ + L.card < (I.card - 2 * (x - 1)) * c)) :
    ∃ (T : Finset V) (a b : V → V), T ⊆ L ∧ T.card = x ∧
      (∀ v ∈ T, a v ∈ I ∧ b v ∈ I ∧ G.Adj v (a v) ∧ G.Adj v (b v)) ∧
      Set.InjOn a T ∧ Set.InjOn b T ∧ ∀ v ∈ T, ∀ w ∈ T, a v ≠ b w := by
  classical
  induction x generalizing L with
  | zero => exact ⟨∅, id, id, by simp⟩
  | succ j ih =>
    rw [Nat.add_sub_cancel] at hx
    obtain ⟨T, a, b, h1, h2, h3, h4, h5, h6, v, hvL, hvT, hv⟩ :
        ∃ (T : Finset V) (a b : V → V), T ⊆ L ∧ T.card = j ∧
          (∀ v ∈ T, a v ∈ I ∧ b v ∈ I ∧ G.Adj v (a v) ∧ G.Adj v (b v)) ∧
          Set.InjOn a T ∧ Set.InjOn b T ∧ (∀ v ∈ T, ∀ w ∈ T, a v ≠ b w) ∧
          ∃ v ∈ L, v ∉ T ∧ 1 < ((I.filter (G.Adj v)) \ (T.image a ∪ T.image b)).card := by
      rcases hx with h | ⟨hl, hE⟩ | ⟨c, hc, hE⟩
      · omega
      · obtain ⟨v, hv, hvd⟩ : ∃ v ∈ L, 2 * j + 1 < (I.filter (G.Adj v)).card := by
          by_contra h
          push Not at h
          have h1 := Finset.sum_le_card_nsmul L _ (2 * j + 1) h
          rw [smul_eq_mul] at h1
          have h2 := Nat.mul_le_mul_left j hl
          nlinarith
        have hle := Finset.card_le_card (Finset.erase_subset v L)
        obtain ⟨T, a, b, ht, htj, hab, ha, hb, hne⟩ := ih (L.erase v)
          (fun w hw => hd w (Finset.mem_of_mem_erase hw)) (by
            by_cases hj : j = 0
            · exact Or.inl hj
            refine Or.inr (Or.inl ⟨by omega, ?_⟩)
            have he := Finset.sum_erase_add _ (fun w => (I.filter (G.Adj w)).card) hv
            have hvk := hd v hv
            have heq : (j - 1) * k + k = j * k := by rw [← Nat.succ_mul, Nat.succ_eq_add_one,
              Nat.sub_add_cancel (by omega)]
            omega)
        refine ⟨T, a, b, ht.trans (Finset.erase_subset _ _), htj, hab, ha, hb, hne, v, hv,
          fun h => Finset.notMem_erase _ _ (ht h), ?_⟩
        have h1 := Finset.card_le_card_sdiff_add_card (s := I.filter (G.Adj v))
          (t := T.image a ∪ T.image b)
        have h2 := Finset.card_union_le (T.image a) (T.image b)
        have h3 := Finset.card_image_le (s := T) (f := a)
        have h4 := Finset.card_image_le (s := T) (f := b)
        omega
      · obtain ⟨T, a, b, ht, htj, hab, ha, hb, hne⟩ := ih L hd (Or.inr (Or.inr ⟨c, hc, by
          have h₁ := Nat.mul_le_mul_right μ (Nat.sub_le j 1)
          have h₂ : (I.card - 2 * j) * c ≤ (I.card - 2 * (j - 1)) * c :=
            Nat.mul_le_mul_right _ (by omega)
          omega⟩))
        refine ⟨T, a, b, ht, htj, hab, ha, hb, hne, ?_⟩
        set U := T.image a ∪ T.image b
        have hUc : U.card ≤ 2 * j := by
          have h7 := Finset.card_union_le (T.image a) (T.image b)
          have h8 := Finset.card_image_le (s := T) (f := a)
          have h9 := Finset.card_image_le (s := T) (f := b)
          unfold U
          omega
        by_contra hcon
        push Not at hcon
        have h7 : ∑ v ∈ T, ((I \ U).filter (G.Adj v)).card ≤ j * (μ + 1) := by
          rw [← htj, ← smul_eq_mul]
          refine Finset.sum_le_card_nsmul _ _ _ fun v hv => ?_
          refine le_trans (Finset.card_le_card ?_) (hd v (ht hv))
          intro i hi
          rw [Finset.mem_filter] at hi ⊢
          exact ⟨(Finset.mem_sdiff.mp hi.1).1, hi.2⟩
        have h8 : ∑ v ∈ L \ T, ((I \ U).filter (G.Adj v)).card ≤ (L \ T).card * 1 := by
          rw [← smul_eq_mul]
          refine Finset.sum_le_card_nsmul _ _ _ fun v hv => ?_
          rw [Finset.mem_sdiff] at hv
          refine le_trans (Finset.card_le_card ?_) (hcon v hv.1 hv.2)
          intro i hi
          simp only [Finset.mem_sdiff, Finset.mem_filter] at hi ⊢
          exact ⟨⟨hi.1.1, hi.2⟩, hi.1.2⟩
        have h9 := Finset.sum_sdiff (f := fun v => ((I \ U).filter (G.Adj v)).card) ht
        have h10 : (I.card - 2 * j) * c ≤ ∑ v ∈ L, ((I \ U).filter (G.Adj v)).card := by
          have h11 := Finset.card_le_card_sdiff_add_card (s := I) (t := U)
          refine le_trans (Nat.mul_le_mul_right c (show I.card - 2 * j ≤ (I \ U).card by omega)) ?_
          have he := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
            (s := I \ U) (t := L) G.Adj
          simp only [Finset.bipartiteAbove, Finset.bipartiteBelow] at he
          rw [← smul_eq_mul]
          refine (Finset.card_nsmul_le_sum _ _ _ (fun i hi =>
            hc i (Finset.mem_sdiff.mp hi).1)).trans ?_
          rw [he]
          exact le_of_eq (Finset.sum_congr rfl fun v _ => by simp only [G.adj_comm])
        have h11 := Finset.card_sdiff_of_subset ht
        have h12 := Finset.card_le_card ht
        rw [Nat.mul_add, Nat.mul_one] at h7
        omega
    obtain ⟨y, hy, z, hz, hyz⟩ := Finset.one_lt_card.mp hv
    simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_union, Finset.mem_image,
      not_or, not_exists, not_and] at hy hz
    refine ⟨insert v T, Function.update a v y, Function.update b v z, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact Finset.insert_subset hvL h1
    · rw [Finset.card_insert_of_notMem hvT, h2]
    · intro w hw
      by_cases hwv : w = v
      · subst hwv
        simp only [Function.update_self]
        exact ⟨hy.1.1, hz.1.1, hy.1.2, hz.1.2⟩
      · simp only [Function.update_of_ne hwv]
        exact h3 w ((Finset.mem_insert.mp hw).resolve_left hwv)
    · intro w hw w' hw' hww
      rcases Finset.mem_insert.mp hw with rfl | k <;> rcases Finset.mem_insert.mp hw' with rfl | k'
      · rfl
      · rw [Function.update_self, Function.update_of_ne (ne_of_mem_of_not_mem k' hvT)] at hww
        exact absurd hww.symm (hy.2.1 w' k')
      · rw [Function.update_self, Function.update_of_ne (ne_of_mem_of_not_mem k hvT)] at hww
        exact absurd hww (hy.2.1 w k)
      · rw [Function.update_of_ne (ne_of_mem_of_not_mem k hvT),
          Function.update_of_ne (ne_of_mem_of_not_mem k' hvT)] at hww
        exact h4 k k' hww
    · intro w hw w' hw' hww
      rcases Finset.mem_insert.mp hw with rfl | k <;> rcases Finset.mem_insert.mp hw' with rfl | k'
      · rfl
      · rw [Function.update_self, Function.update_of_ne (ne_of_mem_of_not_mem k' hvT)] at hww
        exact absurd hww.symm (hz.2.2 w' k')
      · rw [Function.update_self, Function.update_of_ne (ne_of_mem_of_not_mem k hvT)] at hww
        exact absurd hww (hz.2.2 w k)
      · rw [Function.update_of_ne (ne_of_mem_of_not_mem k hvT),
          Function.update_of_ne (ne_of_mem_of_not_mem k' hvT)] at hww
        exact h5 k k' hww
    · intro w hw w' hw' hww
      rcases Finset.mem_insert.mp hw with rfl | k <;> rcases Finset.mem_insert.mp hw' with rfl | k'
      · rw [Function.update_self, Function.update_self] at hww
        exact hyz hww
      · rw [Function.update_self, Function.update_of_ne (ne_of_mem_of_not_mem k' hvT)] at hww
        exact hy.2.2 w' k' hww.symm
      · rw [Function.update_self, Function.update_of_ne (ne_of_mem_of_not_mem k hvT)] at hww
        exact hz.2.1 w k hww
      · rw [Function.update_of_ne (ne_of_mem_of_not_mem k hvT),
          Function.update_of_ne (ne_of_mem_of_not_mem k' hvT)] at hww
        exact h6 w k w' k' hww

end Cover

section Build

lemma sum_split {N : Type*} [AddCommMonoid N] {I T : Finset V} {a b : V → V}
    (ha : Set.InjOn a T) (hb : Set.InjOn b T) (hUI : T.image a ∪ T.image b ⊆ I)
    (hUd : Disjoint (T.image a) (T.image b)) (F : V → N) :
    ∑ i ∈ I \ (T.image a ∪ T.image b), F i + ∑ v ∈ T, (F (a v) + F (b v)) = ∑ i ∈ I, F i := by
  rw [← Finset.sum_sdiff hUI, Finset.sum_union hUd, Finset.sum_image ha,
    Finset.sum_image hb, Finset.sum_add_distrib]

/-- Stringing together: `I`-vertices, low paths `P a`, two-leaf stars with centres in `T`, and a
path partition of the remaining vertices `M`. -/
lemma build {I L M T A B : Finset V} {a b e f g e' : V → V} {P P' : V → List V} [Fintype V]
    (huniv : I.val + L.val + M.val = (Finset.univ : Finset V).val) (hIM : Disjoint I M)
    (hI0 : I.Nonempty) (hTL : T ⊆ L)
    (hab : ∀ v ∈ T, a v ∈ I ∧ b v ∈ I ∧ G.Adj v (a v) ∧ G.Adj v (b v))
    (ha : Set.InjOn a T) (hb : Set.InjOn b T) (hne : ∀ v ∈ T, ∀ w ∈ T, a v ≠ b w)
    (hP : ∀ x ∈ A, Run G x (e x) (P x)) (hPs : ∑ x ∈ A, (P x : Multiset V) = (L \ T).val)
    (hf : Set.InjOn f A) (hfI : ∀ x ∈ A, f x ∈ I ∧ G.Adj x (f x))
    (hg : Set.InjOn g A) (hgB : ∀ x ∈ A, g x ∈ B ∧ G.Adj (e x) (g x))
    (hBM : B ⊆ M) (hP' : ∀ x ∈ B, Run G x (e' x) (P' x) ∧ e' x ∈ M)
    (hPs' : ∑ x ∈ B, (P' x : Multiset V) = M.val)
    (hbal : I.card = T.card + B.card ∨ I.card = T.card + B.card + 1) :
    ∃ l : List V, l.IsChain (Loose G I M) ∧ (l : Multiset V) = (Finset.univ : Finset V).val := by
  classical
  -- the tail attached to `i`
  obtain ⟨tl, htl, htl'⟩ : ∃ tl : V → V × List V,
      (∀ x ∈ A, tl (f x) = (e' (g x), P x ++ P' (g x))) ∧ ∀ i ∉ A.image f, tl i = (i, []) := by
    have : ∀ i, ∃ t : V × List V, (∀ x ∈ A, f x = i → t = (e' (g x), P x ++ P' (g x))) ∧
        (i ∉ A.image f → t = (i, [])) := by
      intro i
      by_cases hi : i ∈ A.image f
      · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hi
        exact ⟨(e' (g x), P x ++ P' (g x)), fun y hy hyx => by rw [hf hy hx hyx], fun h => absurd hi h⟩
      · exact ⟨(i, []), fun x hx h => absurd (Finset.mem_image.mpr ⟨x, hx, h⟩) hi, fun _ => rfl⟩
    choose tl h1 h2 using this
    exact ⟨tl, fun x hx => h1 _ x hx rfl, h2⟩
  have hpiece : ∀ i ∈ I, Piece G I M i (tl i).1 (i :: (tl i).2) := by
    intro i hi
    by_cases hiA : i ∈ A.image f
    · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hiA
      rw [htl x hx]
      obtain ⟨h1, h2, h3⟩ := hP x hx
      refine ⟨?_, by simp, ?_, Or.inl hi, Or.inr (hP' _ (hgB x hx).1).2⟩
      · have hB := (hP' _ (hgB x hx).1).1
        have h4 : (P x ++ P' (g x)).IsChain (Loose G I M) := by
          refine List.isChain_append.mpr ⟨h1.imp fun _ _ h => Or.inl h,
            hB.1.imp fun _ _ h => Or.inl h, ?_⟩
          intro y hy z hz
          rw [h3] at hy
          rw [hB.2.1] at hz
          simp only [Option.mem_def, Option.some.injEq] at hy hz
          subst hy hz
          exact Or.inl (hgB x hx).2
        refine List.isChain_cons.mpr ⟨?_, h4⟩
        intro y hy
        rw [List.head?_append, h2] at hy
        simp only [Option.some_or, Option.mem_def, Option.some.injEq] at hy
        subst hy
        exact Or.inl (hfI x hx).2.symm
      · change (f x :: (P x ++ P' (g x))).getLast? = _
        rw [← List.cons_append, List.getLast?_append, (hP' _ (hgB x hx).1).1.2.2]
        rfl
    · rw [htl' i hiA]
      exact ⟨by simp, by simp, by simp, Or.inl hi, Or.inl hi⟩
  set U := T.image a ∪ T.image b with hU
  have hUI : U ⊆ I := by
    intro x hx
    rcases Finset.mem_union.mp hx with hx | hx
    · obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hx
      exact (hab v hv).1
    · obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hx
      exact (hab v hv).2.1
  have hUd : Disjoint (T.image a) (T.image b) := by
    rw [Finset.disjoint_left]
    intro x hx hx'
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨w, hw, h⟩ := Finset.mem_image.mp hx'
    exact hne v hv w hw h.symm
  have hfA : A.image f ⊆ I := by
    intro x hx
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hx
    exact (hfI v hv).1
  have hgA : A.image g ⊆ B := by
    intro x hx
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hx
    exact (hgB v hv).1
  have hsI : ∀ i ∈ I, sgn I i = 1 := fun i hi => by simp [sgn, hi]
  have hsM : ∀ i ∈ M, sgn I i = -1 := fun i hi => by
    simp [sgn, Finset.disjoint_right.mp hIM hi]
  -- the two totals over `I`
  have tot1 : ∑ i ∈ I, ((i :: (tl i).2 : List V) : Multiset V)
      = I.val + (∑ x ∈ A, (P x : Multiset V) + ∑ x ∈ A, (P' (g x) : Multiset V)) := by
    have h1 : ∀ i ∈ I, ((i :: (tl i).2 : List V) : Multiset V) = {i} + ((tl i).2 : Multiset V) :=
      fun i _ => by rw [Multiset.singleton_add, Multiset.cons_coe]
    rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_multiset_singleton,
      ← Finset.sum_sdiff hfA, Finset.sum_image hf, ← Finset.sum_add_distrib]
    congr 1
    rw [Finset.sum_eq_zero, zero_add]
    · refine Finset.sum_congr rfl fun x hx => ?_
      rw [htl x hx, ← Multiset.coe_add]
    · intro i hi
      rw [htl' i (Finset.mem_sdiff.mp hi).2]
      simp
  have tot2 : ∑ i ∈ I, (sgn I i + sgn I (tl i).1) = 2 * I.card - 2 * A.card := by
    rw [← Finset.sum_sdiff hfA, Finset.sum_image hf]
    have h1 : ∀ i ∈ I \ A.image f, sgn I i + sgn I (tl i).1 = 2 := by
      intro i hi
      rw [Finset.mem_sdiff] at hi
      rw [htl' i hi.2]
      simp [hsI i hi.1]
    have h2 : ∀ x ∈ A, sgn I (f x) + sgn I (tl (f x)).1 = 0 := by
      intro x hx
      rw [htl x hx, hsI _ (hfI x hx).1, hsM _ (hP' _ (hgB x hx).1).2]
      simp
    rw [Finset.sum_congr rfl h1, Finset.sum_congr rfl h2, Finset.sum_const, Finset.sum_const_zero,
      Finset.card_sdiff_of_subset hfA, Finset.card_image_of_injOn hf, nsmul_eq_mul,
      Nat.cast_sub ((Finset.card_image_of_injOn hf).symm.le.trans (Finset.card_le_card hfA))]
    ring
  have hBA : A.card ≤ B.card := by
    rw [← Finset.card_image_of_injOn hg]
    exact Finset.card_le_card hgA
  let F1 : V → V × V × List V := fun i => (i, (tl i).1, i :: (tl i).2)
  let F2 : V → V × V × List V := fun v => ((tl (a v)).1, (tl (b v)).1,
    (a v :: (tl (a v)).2).reverse ++ v :: (b v :: (tl (b v)).2))
  let F3 : V → V × V × List V := fun x => (x, e' x, P' x)
  set Ps : Multiset (V × V × List V) := (I \ U).val.map F1 + T.val.map F2 +
    (B \ A.image g).val.map F3 with hPsdef
  have hsum2 : (Ps.map fun p => sgn I p.1 + sgn I p.2.1).sum
      = 2 * I.card - 2 * T.card - 2 * B.card := by
    simp only [hPsdef, Multiset.map_add, Multiset.sum_add, Multiset.map_map, Function.comp_def]
    change ∑ i ∈ I \ U, (sgn I i + sgn I (tl i).1) +
      ∑ v ∈ T, (sgn I (tl (a v)).1 + sgn I (tl (b v)).1) +
      ∑ x ∈ B \ A.image g, (sgn I x + sgn I (e' x)) = _
    have h1 : ∀ v ∈ T, sgn I (tl (a v)).1 + sgn I (tl (b v)).1 =
        (sgn I (a v) + sgn I (tl (a v)).1) + (sgn I (b v) + sgn I (tl (b v)).1) - 2 := by
      intro v hv
      rw [hsI _ (hab v hv).1, hsI _ (hab v hv).2.1]
      ring
    have h2 : ∀ x ∈ B \ A.image g, sgn I x + sgn I (e' x) = -2 := by
      intro x hx
      have hx := (Finset.mem_sdiff.mp hx).1
      rw [hsM _ (hBM hx), hsM _ (hP' x hx).2]
      ring
    have h3 := sum_split ha hb hUI hUd (fun i => sgn I i + sgn I (tl i).1)
    rw [Finset.sum_congr rfl h1, Finset.sum_congr rfl h2, Finset.sum_sub_distrib,
      Finset.sum_const, Finset.sum_const, Finset.card_sdiff_of_subset hgA,
      Finset.card_image_of_injOn hg, nsmul_eq_mul, nsmul_eq_mul, Nat.cast_sub hBA]
    linarith
  have hsum1 : (Ps.map fun p => (p.2.2 : Multiset V)).sum = (Finset.univ : Finset V).val := by
    simp only [hPsdef, Multiset.map_add, Multiset.sum_add, Multiset.map_map, Function.comp_def]
    change ∑ i ∈ I \ U, ((i :: (tl i).2 : List V) : Multiset V) +
      ∑ v ∈ T, (((a v :: (tl (a v)).2).reverse ++ v :: (b v :: (tl (b v)).2) : List V) :
        Multiset V) + ∑ x ∈ B \ A.image g, (P' x : Multiset V) = _
    have h1 : ∀ v ∈ T, (((a v :: (tl (a v)).2).reverse ++ v :: (b v :: (tl (b v)).2) : List V) :
        Multiset V) = (((a v :: (tl (a v)).2 : List V) : Multiset V) +
          ((b v :: (tl (b v)).2 : List V) : Multiset V)) + {v} := by
      intro v _
      rw [← Multiset.coe_add, Multiset.coe_reverse, ← Multiset.cons_coe v,
        ← Multiset.singleton_add v, add_assoc, add_comm ({v} : Multiset V)]
    have h3 := sum_split ha hb hUI hUd (fun i => ((i :: (tl i).2 : List V) : Multiset V))
    have h4 : ∑ x ∈ A, (P' (g x) : Multiset V) = ∑ x ∈ A.image g, (P' x : Multiset V) := by
      rw [Finset.sum_image hg]
    have h5 : L.val = (L \ T).val + T.val := by
      rw [← Finset.disjUnion_val (h := Finset.sdiff_disjoint), Finset.disjUnion_eq_union,
        Finset.sdiff_union_of_subset hTL]
    rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_multiset_singleton,
      ← add_assoc, h3, tot1, h4, ← huniv, h5, ← hPs, ← hPs', ← Finset.sum_sdiff hgA]
    abel
  have hall : ∀ p ∈ Ps, Piece G I M p.1 p.2.1 p.2.2 := by
    intro p hp
    simp only [hPsdef, Multiset.mem_add, Multiset.mem_map, Finset.mem_val] at hp
    rcases hp with (⟨i, hi, rfl⟩ | ⟨v, hv, rfl⟩) | ⟨x, hx, rfl⟩
    · exact hpiece i (Finset.mem_sdiff.mp hi).1
    · obtain ⟨h1, h2, h3, h4⟩ := hab v hv
      obtain ⟨p1, p2, p3, p4, p5⟩ := (hpiece _ h1).reverse
      obtain ⟨q1, q2, q3, q4, q5⟩ := hpiece _ h2
      refine ⟨List.isChain_append.mpr ⟨p1, List.isChain_cons.mpr ⟨?_, q1⟩, ?_⟩, ?_, ?_, p4, q5⟩
      · intro y hy
        simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hy
        subst hy
        exact Or.inl h4
      · intro x hx y hy
        rw [p3] at hx
        simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hx hy
        subst hx hy
        exact Or.inl h3.symm
      · change ((a v :: (tl (a v)).2).reverse ++ _).head? = _
        rw [List.head?_append, p2]
        rfl
      · change ((a v :: (tl (a v)).2).reverse ++ v :: b v :: (tl (b v)).2).getLast? = _
        rw [List.getLast?_append, List.getLast?_cons_cons, q3]
        rfl
    · have hx := (Finset.mem_sdiff.mp hx).1
      obtain ⟨⟨h1, h2, h3⟩, h4⟩ := hP' x hx
      exact ⟨h1.imp fun _ _ h => Or.inl h, h2, h3, Or.inr (hBM hx), Or.inr h4⟩
  have hc : Ps.card ≠ 0 := by
    intro hc
    rw [Multiset.card_eq_zero] at hc
    rw [hc] at hsum1
    obtain ⟨i, _⟩ := hI0
    have : i ∈ (Finset.univ : Finset V).val := Finset.mem_univ i
    rw [← hsum1] at this
    simp at this
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hc
  obtain ⟨l, h1, h2⟩ := assemble n Ps hn hall (by rw [hsum2]; omega) (by rw [hsum2]; omega)
  exact ⟨l, h1, h2.trans hsum1⟩

end Build

section Dense

/-- Conditions on numbers used below. -/
lemma low_bound {k μ α l e : ℕ} (hk : 1 ≤ k) (he : 8 * e ≤ 3 * k) (hα : k + 2 ≤ α)
    (hn : α + μ ≤ k + 2 + e) (hle : l ≤ k + μ)
    (hE : α * k ≤ l * (μ + 1) + (k + μ - l) * (k + 1)) : 5 * (l + 1) ≤ 8 * μ := by
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hle
  rw [hm, Nat.add_sub_cancel_left] at hE
  zify at *
  have h1 : (m : ℤ) = k + μ - l := by linarith
  rw [h1] at hE
  have h2 : (k + 2 : ℤ) * k ≤ α * k := mul_le_mul_of_nonneg_right hα (by linarith)
  have h3 : (l + 1 : ℤ) * (k - μ) ≤ μ * k := by linarith
  have h4 : (8 * μ : ℤ) ≤ 3 * k := by linarith
  have h5 : (l + 1 : ℤ) * (5 * k) ≤ (l + 1) * (8 * (k - μ)) :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  apply le_of_mul_le_mul_right _ (show (0 : ℤ) < k by linarith)
  linarith

/-- When the low set exceeds half the degree guarantee, the unused independent
vertices alone force another star. -/
lemma large_low {k μ α l e j : ℕ} (he : 8 * e ≤ 3 * k) (hα : k + 2 ≤ α)
    (hn : α + μ ≤ k + 2 + e) (hl : 5 * (l + 1) ≤ 8 * μ)
    (hb : k < 2 * l) (hj : j + k + μ + 2 = α + l) :
    j * μ + l < (α - 2 * j) * (l - μ) := by
  have h1 : 3 * j ≤ 4 * (l - μ) := by omega
  have h3 : l ≤ 4 * (l - μ) := by omega
  have h4 : k + 8 < 2 * (α - 2 * j) := by omega
  have h5 := Nat.mul_le_mul_right μ h1
  have h6 := Nat.mul_le_mul_left (l - μ) (show 8 * μ ≤ 3 * k by omega)
  have h7 := Nat.mul_lt_mul_of_pos_right h4 (show 0 < l - μ by omega)
  nlinarith

/-- **Main step.** Minimum degree at least `k`, no vertex with `k + 2` pairwise non-adjacent
neighbours, an independent set of size at least `k + 2`, and order at most `2k + 2 + e` with
`8e ≤ 3k` give a spanning path. -/
theorem dense_list [Fintype V] (G : SimpleGraph V) {k e : ℕ} (hk : 1 ≤ k) (he : 8 * e ≤ 3 * k)
    (hV : Fintype.card V ≤ 2 * k + 2 + e)
    (hδ : ∀ v, ∀ T : Finset V, (∀ w, w ∈ T ↔ G.Adj v w) → k ≤ T.card)
    (hstar : ∀ v, ∀ J : Finset V, (∀ j ∈ J, G.Adj v j) → (∀ i ∈ J, ∀ j ∈ J, ¬ G.Adj i j) →
      J.card ≤ k + 1)
    {I : Finset V} (hI : ∀ i ∈ I, ∀ j ∈ I, ¬ G.Adj i j) (hα : k + 2 ≤ I.card)
    (hmax : ∀ J : Finset V, (∀ i ∈ J, ∀ j ∈ J, ¬ G.Adj i j) → J.card ≤ I.card) :
    ∃ l : List V, l.Nodup ∧ (∀ v, v ∈ l) ∧ l.IsChain G.Adj := by
  classical
  set Q : Finset V := Iᶜ with hQ
  have hQm : ∀ v, v ∈ Q ↔ v ∉ I := fun v => Finset.mem_compl
  have hIQ : I.card + Q.card = Fintype.card V := Finset.card_add_card_compl I
  have hI0 : I.Nonempty := Finset.card_pos.mp (by omega)
  have hdeg : ∀ i ∈ I, k ≤ (Q.filter (G.Adj i)).card := by
    intro i hi
    refine hδ i _ fun w => ?_
    rw [Finset.mem_filter, hQm]
    exact ⟨fun h => h.2, fun h => ⟨fun hw => hI i hi w hw h, h⟩⟩
  obtain ⟨μ, hμ⟩ : ∃ μ, Q.card = k + μ := by
    obtain ⟨i, hi⟩ := hI0
    exact Nat.exists_eq_add_of_le ((hdeg i hi).trans (Finset.card_filter_le _ _))
  set L := Q.filter (fun v => (I.filter (G.Adj v)).card ≤ μ + 1) with hL
  set M := Q.filter (fun v => ¬ (I.filter (G.Adj v)).card ≤ μ + 1) with hM
  have hLM : L.card + M.card = k + μ := by
    rw [← hμ]; exact Finset.card_filter_add_card_filter_not _
  have hLm : ∀ v ∈ L, v ∉ I ∧ (I.filter (G.Adj v)).card ≤ μ + 1 := by
    intro v hv
    rw [hL, Finset.mem_filter, hQm] at hv
    exact hv
  have hMm : ∀ v ∈ M, v ∉ I ∧ μ + 2 ≤ (I.filter (G.Adj v)).card := by
    intro v hv
    rw [hM, Finset.mem_filter, hQm] at hv
    exact ⟨hv.1, by omega⟩
  have hthree : ∀ v, v ∈ I ∨ v ∈ L ∨ v ∈ M := by
    intro v
    by_cases h1 : v ∈ I
    · exact Or.inl h1
    · by_cases h2 : (I.filter (G.Adj v)).card ≤ μ + 1
      · exact Or.inr (Or.inl (Finset.mem_filter.mpr ⟨(hQm v).mpr h1, h2⟩))
      · exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨(hQm v).mpr h1, h2⟩))
  have hdLM : Disjoint L M := Finset.disjoint_filter_filter_not _ _ _
  have hdIM : Disjoint I M := Finset.disjoint_right.mpr fun v hv => (hMm v hv).1
  -- counting edges between `I` and its complement
  set E := ∑ v ∈ L, (I.filter (G.Adj v)).card with hEdef
  have hcount : I.card * k ≤ E + M.card * (k + 1) := by
    have h1 : I.card * k ≤ ∑ i ∈ I, (Q.filter (G.Adj i)).card := by
      rw [← smul_eq_mul]
      exact Finset.card_nsmul_le_sum _ _ _ hdeg
    have h2 : ∑ i ∈ I, (Q.filter (G.Adj i)).card = ∑ v ∈ Q, (I.filter (G.Adj v)).card := by
      have := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := I) (t := Q) G.Adj
      simp only [Finset.bipartiteAbove, Finset.bipartiteBelow] at this
      rw [this]
      exact Finset.sum_congr rfl fun v _ => by simp only [G.adj_comm]
    have h3 : ∑ v ∈ Q, (I.filter (G.Adj v)).card = E + ∑ v ∈ M, (I.filter (G.Adj v)).card :=
      (Finset.sum_filter_add_sum_filter_not _ _ _).symm
    have h4 : ∑ v ∈ M, (I.filter (G.Adj v)).card ≤ M.card * (k + 1) := by
      rw [← smul_eq_mul]
      refine Finset.sum_le_card_nsmul _ _ _ fun v _ => hstar v _ (fun j hj => ?_) ?_
      · exact (Finset.mem_filter.mp hj).2
      · exact fun i hi j hj => hI i (Finset.mem_filter.mp hi).1 j (Finset.mem_filter.mp hj).1
    omega
  have hE' : E ≤ L.card * (μ + 1) := by
    rw [← smul_eq_mul]
    exact Finset.sum_le_card_nsmul _ _ _ fun v hv => (hLm v hv).2
  have hl : 5 * (L.card + 1) ≤ 8 * μ := by
    refine low_bound hk he hα (by omega) (by omega) ?_
    rw [← hLM, Nat.add_sub_cancel_left]
    omega
  -- the number of two-leaf stars and the number of high paths
  let x := I.card - M.card - 1
  let N := min I.card M.card
  have hNM : N ≤ M.card := min_le_right _ _
  have hNI : N ≤ I.card := min_le_left _ _
  have hNc : N = I.card ∨ N = M.card := min_choice _ _
  have hbal : I.card = x + N ∨ I.card = x + N + 1 := by
    unfold x N
    omega
  obtain ⟨T, a, b, hTL, hTc, hab, ha, hb, hne⟩ := cherries L I (x := x) (k := k) (μ := μ)
    (fun v hv => (hLm v hv).2) (by omega) (by
      by_cases h0 : x = 0
      · exact Or.inl h0
      right
      have hx : x - 1 + M.card + 2 = I.card := by unfold x at *; omega
      by_cases hb : 2 * L.card ≤ k
      · left
        refine ⟨hb, ?_⟩
        have ht : I.card * k = (x - 1) * k + M.card * (k + 1) + 2 * k - M.card := by
          rw [← hx, Nat.add_mul, Nat.add_mul, Nat.mul_add, Nat.mul_one]
          omega
        rw [← hEdef]
        omega
      · right
        refine ⟨L.card - μ, ?_, large_low he hα (by omega) hl (by omega) (by omega)⟩
        intro i hi
        have hsub : Q.filter (G.Adj i) ⊆ L.filter (G.Adj i) ∪ M := by
          intro v hv
          have h := Finset.mem_filter.mp hv
          rcases hthree v with h' | h' | h'
          · exact absurd h' ((hQm v).mp h.1)
          · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨h', h.2⟩)
          · exact Finset.mem_union_right _ h'
        have h₁ := (hdeg i hi).trans (Finset.card_le_card hsub)
        have h₂ := Finset.card_union_le (L.filter (G.Adj i)) M
        omega)
  -- the remaining low vertices
  obtain ⟨A, en, P, hAs, -, hP, hPs, hAi⟩ := exists_cover' (G := G) (L \ T) (Nat.zero_le _)
  have hAend : ∀ a ∈ A, ∀ b ∈ A, ¬ G.Adj a b ∧ (a ≠ b → ¬ G.Adj (en a) b) := by
    rcases hAi with h | h
    · rw [Finset.card_eq_zero] at h
      simp [h]
    · exact h
  have hAi' : ∀ a ∈ A, ∀ b ∈ A, ¬ G.Adj a b :=
    fun a ha b hb => (hAend a ha b hb).1
  have hAL : A ⊆ L := hAs.trans Finset.sdiff_subset
  obtain ⟨f, hf, hf'⟩ := hall A (fun v => I.filter (G.Adj v)) (by
    intro s hs
    set W := s.biUnion (fun v => I.filter (G.Adj v)) with hW
    have hWI : W ⊆ I := by
      intro w hw
      obtain ⟨v, -, hw⟩ := Finset.mem_biUnion.mp hw
      exact (Finset.mem_filter.mp hw).1
    have hsW : ∀ v ∈ s, ∀ w ∈ I \ W, ¬ G.Adj v w := by
      intro v hv w hw hvw
      rw [Finset.mem_sdiff] at hw
      exact hw.2 (Finset.mem_biUnion.mpr ⟨v, hv, Finset.mem_filter.mpr ⟨hw.1, hvw⟩⟩)
    have h1 := hmax (s ∪ (I \ W)) (by
      intro i hi j hj
      rcases Finset.mem_union.mp hi with hi | hi <;> rcases Finset.mem_union.mp hj with hj | hj
      · exact hAi' i (hs hi) j (hs hj)
      · exact hsW i hi j hj
      · exact fun h => hsW j hj i hi h.symm
      · exact hI i (Finset.mem_sdiff.mp hi).1 j (Finset.mem_sdiff.mp hj).1)
    rw [Finset.card_union_of_disjoint, Finset.card_sdiff_of_subset hWI] at h1
    · have := Finset.card_le_card hWI
      omega
    · rw [Finset.disjoint_left]
      exact fun v hv hv' => (hLm v (hAL (hs hv))).1 (Finset.mem_sdiff.mp hv').1)
  -- the pieces on `M`
  obtain ⟨B, en', P', hBM, hBN, hP', hPs', hBi⟩ := exists_cover' (G := G) M hNM
  have hBc : B.card = N := by
    rcases hBi with h | h
    · exact h
    · have h1 := hmax B fun a ha b hb => (h a ha b hb).1
      have h2 := Finset.card_le_card hBM
      omega
  -- Endpoints avoid the starts of every other low path.
  have hxc : A.card ≤ L.card := Finset.card_le_card hAL
  obtain ⟨g, hg, hg'⟩ := hall A (fun v => B.filter (G.Adj (en v))) (by
    intro s hs
    rcases s.eq_empty_or_nonempty with rfl | ⟨v, hv⟩
    · simp
    have hvA := hs hv
    have hev : en v ∈ L := Finset.sdiff_subset (hP v hvA).2
    have h1 := hδ (en v) (Finset.univ.filter (G.Adj (en v))) (by simp)
    have h2 : Finset.univ.filter (G.Adj (en v)) ⊆ I.filter (G.Adj (en v)) ∪ (L \ A.erase v) ∪
        (M \ B) ∪ B.filter (G.Adj (en v)) := by
      intro w hw
      have hw := (Finset.mem_filter.mp hw).2
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_erase, Finset.mem_sdiff]
      by_cases hwS : w ∈ B
      · exact Or.inr ⟨hwS, hw⟩
      rcases hthree w with h | h | h
      · exact Or.inl (Or.inl (Or.inl ⟨h, hw⟩))
      · exact Or.inl (Or.inl (Or.inr ⟨h, fun ha => (hAend v hvA w ha.2).2 ha.1.symm hw⟩))
      · exact Or.inl (Or.inr ⟨h, hwS⟩)
    have h3 := Finset.card_le_card h2
    have h4 := Finset.card_union_le (I.filter (G.Adj (en v)) ∪ (L \ A.erase v) ∪ (M \ B))
      (B.filter (G.Adj (en v)))
    have h5 := Finset.card_union_le (I.filter (G.Adj (en v)) ∪ (L \ A.erase v)) (M \ B)
    have h6 := Finset.card_union_le (I.filter (G.Adj (en v))) ((L \ A.erase v))
    have h7 := (hLm _ hev).2
    have h8 := Finset.card_sdiff_of_subset ((Finset.erase_subset v A).trans hAL)
    have h9 := Finset.card_sdiff_of_subset hBM
    have h10 := Finset.card_le_card hs
    have h11 : (B.filter (G.Adj (en v))).card ≤
        (s.biUnion fun v => B.filter (G.Adj (en v))).card :=
      Finset.card_le_card (Finset.subset_biUnion_of_mem (fun v => B.filter (G.Adj (en v))) hv)
    have h12 := Finset.card_erase_of_mem hvA
    have h13 : 1 ≤ A.card := Finset.card_pos.mpr ⟨_, hvA⟩
    have h14 : μ + L.card + 2 + (M.card - B.card) ≤ k := by omega
    omega)
  -- put everything together
  obtain ⟨l, hl1, hl2⟩ := build (G := G) (I := I) (L := L) (M := M) (T := T) (A := A) (B := B)
    (a := a) (b := b) (e := en) (f := f) (g := g) (e' := en') (P := P) (P' := P')
    (by
      have h1 : Disjoint I L := Finset.disjoint_right.mpr fun v hv => (hLm v hv).1
      have h2 : Disjoint (I.disjUnion L h1) M := by
        rw [Finset.disjUnion_eq_union, Finset.disjoint_union_left]
        exact ⟨hdIM, hdLM⟩
      rw [← Finset.disjUnion_val (h := h1), ← Finset.disjUnion_val (h := h2)]
      congr 1
      ext v
      have := hthree v
      simp only [Finset.mem_disjUnion, Finset.mem_univ, iff_true]
      tauto)
    hdIM hI0 hTL hab ha hb hne (fun v hv => (hP v hv).1) hPs hf
    (fun v hv => Finset.mem_filter.mp (hf' v hv)) hg
    (fun v hv => Finset.mem_filter.mp (hg' v hv))
    hBM hP' hPs' (by omega)
  refine repair hdIM hI (μ := μ) ?_ ?_ (bad G l) l le_rfl ?_ ?_ hl1
  · intro h hh T hT
    have : T = I.filter (G.Adj h) := by
      ext i
      rw [hT, Finset.mem_filter]
    rw [this]
    exact (hMm h hh).2
  · intro i hi T hT
    have h1 : Disjoint T (Q.filter (G.Adj i)) :=
      Finset.disjoint_left.mpr fun v hv hv' => (hT v hv).2 (Finset.mem_filter.mp hv').2
    have h2 : T ∪ Q.filter (G.Adj i) ⊆ Q :=
      Finset.union_subset (fun v hv => (hQm v).mpr (hT v hv).1) (Finset.filter_subset _ _)
    have h3 := Finset.card_le_card h2
    rw [Finset.card_union_of_disjoint h1] at h3
    have := hdeg i hi
    omega
  · rw [← Multiset.coe_nodup, hl2]
    exact Finset.univ.nodup
  · intro v
    rw [← Multiset.mem_coe, hl2]
    exact Finset.mem_univ v

end Dense

section Surgery

variable {W : Type*} {G : SimpleGraph W}

/-- `L` is a list of consecutively adjacent vertices running from `a` to `b`. -/
def Arc (G : SimpleGraph W) (a b : W) (L : List W) : Prop :=
  L.head? = some a ∧ L.getLast? = some b ∧ L.IsChain G.Adj

/-- `L` lists the vertices of a cycle (or of a single edge) in cyclic order. -/
def Cyc (G : SimpleGraph W) (L : List W) : Prop :=
  L.Nodup ∧ ∃ a b, Arc G a b L ∧ G.Adj b a

lemma Arc.append {a b c d : W} {L M : List W} (h : Arc G a b L) (h' : Arc G c d M)
    (hbc : G.Adj b c) : Arc G a d (L ++ M) := by
  obtain ⟨h1, h2, h3⟩ := h
  obtain ⟨h1', h2', h3'⟩ := h'
  refine ⟨by simp [h1], by simp [h2'], ?_⟩
  rw [List.isChain_append]
  refine ⟨h3, h3', ?_⟩
  intro x hx y hy
  rw [h2] at hx
  rw [h1'] at hy
  simp only [Option.mem_def, Option.some.injEq] at hx hy
  subst hx hy
  exact hbc

lemma Arc.reverse {a b : W} {L : List W} (h : Arc G a b L) : Arc G b a L.reverse := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨by simp [h2], by simp [h1], ?_⟩
  rw [List.isChain_reverse]
  exact h3.imp fun _ _ h => h.symm

lemma Arc.single (a : W) : Arc G a a [a] := by simp [Arc]

lemma Arc.split {a b c d : W} {A B : List W} (h : Arc G a b (A ++ B))
    (hA : A.getLast? = some c) (hB : B.head? = some d) :
    Arc G a c A ∧ Arc G d b B ∧ G.Adj c d := by
  obtain ⟨h1, h2, h3⟩ := h
  rw [List.isChain_append] at h3
  have hA0 : A ≠ [] := by rintro rfl; simp at hA
  have hB0 : B ≠ [] := by rintro rfl; simp at hB
  refine ⟨⟨?_, hA, h3.1⟩, ⟨hB, ?_, h3.2.1⟩, h3.2.2 c hA d hB⟩
  · rwa [List.head?_append_of_ne_nil _ hA0] at h1
  · rwa [List.getLast?_append_of_ne_nil _ hB0] at h2

lemma exists_split {L : List W} {a v : W} (ha : a ∈ L) (hv : L.getLast? = some v)
    (hav : a ≠ v) : ∃ A B b, L = A ++ B ∧ A.getLast? = some a ∧ B.head? = some b := by
  obtain ⟨s, t, rfl⟩ := List.append_of_mem ha
  cases t with
  | nil => simp at hv; exact absurd hv hav
  | cons b t => exact ⟨s ++ [a], b :: t, b, by simp, by simp, by simp⟩

variable [DecidableEq W]

lemma formPerm_of_split {A B : List W} {a b : W} (hN : (A ++ B).Nodup)
    (hA : A.getLast? = some a) (hB : B.head? = some b) : (A ++ B).formPerm a = b := by
  obtain ⟨A', rfl⟩ := List.getLast?_eq_some_iff.mp hA
  obtain ⟨B', rfl⟩ := List.head?_eq_some_iff.mp hB
  have hr : (A' ++ [a] ++ b :: B') ~r (a :: b :: B' ++ A') := by
    have := @List.isRotated_append _ A' (a :: b :: B')
    simpa using this
  rw [List.formPerm_eq_of_isRotated hN hr]
  exact List.formPerm_apply_head _ _ _ (by simpa using hr.nodup_iff.mp hN)

omit [DecidableEq W] in
lemma Cyc.rotate {L M : List W} (h : Cyc G (L ++ M)) : Cyc G (M ++ L) := by
  obtain ⟨hN, a, b, hA, hab⟩ := h
  refine ⟨(List.perm_append_comm.nodup_iff).mp hN, ?_⟩
  rcases List.eq_nil_or_concat L with rfl | ⟨L', c, rfl⟩
  · exact ⟨a, b, by simpa using hA, hab⟩
  · cases M with
    | nil => exact ⟨a, b, by simpa using hA, hab⟩
    | cons d M =>
      obtain ⟨h1, h2, h3⟩ := hA.split (c := c) (d := d) (by simp) (by simp)
      exact ⟨d, c, h2.append h1 hab, h3⟩

lemma Cyc.cut {R : List W} (hR : Cyc G R) {v : W} (hv : v ∈ R) :
    ∃ R', R ~r R' ∧ Cyc G R' ∧ Arc G (R.formPerm v) v R' := by
  obtain ⟨s, t, rfl⟩ := List.append_of_mem hv
  have hr : (s ++ v :: t) ~r (t ++ (s ++ [v])) := by
    have := @List.isRotated_append _ (s ++ [v]) t
    simpa using this
  have hC : Cyc G (t ++ (s ++ [v])) := by
    apply Cyc.rotate
    simpa using hR
  refine ⟨_, hr, hC, ?_⟩
  rw [List.formPerm_eq_of_isRotated hR.1 hr]
  obtain ⟨hN, a, b, hA, hab⟩ := hC
  have hb : b = v := by
    have := hA.2.1
    simpa using this.symm
  subst hb
  convert hA using 1
  generalize hL : t ++ (s ++ [b]) = L at *
  cases L with
  | nil => simp at hL
  | cons x xs =>
    have h1 : x = a := by simpa using hA.1
    subst h1
    have h2 := List.formPerm_apply_getLast x xs
    have h3 : (x :: xs).getLast (by simp) = b := by
      have := hA.2.1
      rw [List.getLast?_eq_some_getLast (by simp)] at this
      simpa using this
    rwa [h3] at h2

/-- A nonempty, repetition-free list outside `R` whose successive entries are adjacent
and whose first and last entries are adjacent to `a` and `b` respectively. -/
def Link (G : SimpleGraph W) (R : List W) (a b : W) : Prop :=
  ∃ L s t, Arc G s t L ∧ L.Nodup ∧ (∀ c ∈ L, c ∉ R) ∧ G.Adj a s ∧ G.Adj t b

omit [DecidableEq W] in
lemma Link.of_vertex {R : List W} {a b w : W} (hw : w ∉ R) (ha : G.Adj a w) (hb : G.Adj w b) :
    Link G R a b := ⟨[w], w, w, Arc.single w, by simp, by simpa using hw, ha, hb⟩

omit [DecidableEq W] in
lemma cyc_of_perm {R L D : List W} {a b : W} (hR : R.Nodup) (hL : L.Nodup)
    (hd : ∀ c ∈ L, c ∉ R) {s : W} (hs : L.head? = some s)
    (hp : D.Perm (L ++ R)) (hD : Arc G a b D) (hab : G.Adj b a) :
    ∃ D, Cyc G D ∧ R.length < D.length := by
  refine ⟨D, ⟨hp.nodup_iff.mpr ?_, a, b, hD, hab⟩, ?_⟩
  · rw [List.nodup_append']
    exact ⟨hL, hR, fun c h1 h2 => hd c h1 h2⟩
  · rw [hp.length_eq, List.length_append]
    have : L ≠ [] := by rintro rfl; simp at hs
    have := List.length_pos_iff.mpr this
    omega

omit [DecidableEq W] in
lemma Link.of_rot {R R' : List W} {a b : W} (h : Link G R a b) (hr : R ~r R') : Link G R' a b := by
  obtain ⟨L, s, t, h1, h2, h3, h4⟩ := h
  exact ⟨L, s, t, h1, h2, fun c hc hc' => h3 c hc (hr.mem_iff.mpr hc'), h4⟩

/-- Insertion between consecutive vertices. -/
lemma surg_insert {R : List W} (hR : Cyc G R) {v : W} (hv : v ∈ R)
    (hl : Link G R v (R.formPerm v)) : ∃ D, Cyc G D ∧ R.length < D.length := by
  obtain ⟨R', hr, hC, hA⟩ := hR.cut hv
  obtain ⟨L, s, t, h1, h2, h3, h4, h5⟩ := hl.of_rot hr
  rw [hr.perm.length_eq]
  exact cyc_of_perm hC.1 h2 h3 h1.1 (List.perm_append_comm) (hA.append h1 h4) h5

/-- If two distinct linked vertices on a cyclic list have adjacent successors,
there is a longer cyclic list. -/
lemma surg_cross {R : List W} (hR : Cyc G R) {a b : W} (ha : a ∈ R) (hb : b ∈ R) (hab : a ≠ b)
    (h : G.Adj (R.formPerm a) (R.formPerm b)) (hl : Link G R b a) :
    ∃ D, Cyc G D ∧ R.length < D.length := by
  obtain ⟨R', hr, hC, hA⟩ := hR.cut ha
  obtain ⟨L, s, t, h1, h2, h3, h4, h5⟩ := hl.of_rot hr
  rw [hr.perm.length_eq]
  obtain ⟨A, B, b', rfl, hA', hB'⟩ := exists_split (hr.mem_iff.mp hb) hA.2.1 hab.symm
  have hb' : R.formPerm b = b' := by
    rw [List.formPerm_eq_of_isRotated hR.1 hr]
    exact formPerm_of_split hC.1 hA' hB'
  rw [hb'] at h
  obtain ⟨g1, g2, -⟩ := hA.split hA' hB'
  -- `σ a .. b, L, a .. σ b`
  refine cyc_of_perm hC.1 h2 h3 h1.1 ?_ ((g1.append h1 h4).append g2.reverse h5) h.symm
  rw [List.append_assoc]
  refine (List.perm_append_comm_assoc A L _).trans ?_
  exact ((List.reverse_perm B).append_left A).append_left L

end Surgery

section Core

variable {W : Type*} {G : SimpleGraph W}

/-- A longest cyclic list `R` with a set `H` outside it, closed under neighbours outside `R`
and internally joined by paths for every pair of its vertices. Nonemptiness is separate. -/
structure Setup (G : SimpleGraph W) (R : List W) (H : Set W) : Prop where
  cyc : Cyc G R
  max : ¬ ∃ D, Cyc G D ∧ R.length < D.length
  disj : ∀ h ∈ H, h ∉ R
  closed : ∀ h ∈ H, ∀ c, G.Adj h c → c ∉ R → c ∈ H
  conn : ∀ h ∈ H, ∀ h' ∈ H, ∃ L, Arc G h h' L ∧ L.Nodup ∧ ∀ c ∈ L, c ∈ H

/-- `x` is an attachment of `H` on `R`. -/
def Att (G : SimpleGraph W) (R : List W) (H : Set W) (x : W) : Prop :=
  x ∈ R ∧ ∃ h ∈ H, G.Adj x h

variable {R : List W} {H : Set W}

lemma Setup.link' (S : Setup G R H) {a b : W} (ha : Att G R H a) (hb : Att G R H b) :
    ∃ L s t, Arc G s t L ∧ L.Nodup ∧ (∀ c ∈ L, c ∈ H) ∧ G.Adj a s ∧ G.Adj t b := by
  obtain ⟨-, s, hs, has⟩ := ha
  obtain ⟨-, t, ht, hbt⟩ := hb
  obtain ⟨L, h1, h2, h3⟩ := S.conn s hs t ht
  exact ⟨L, s, t, h1, h2, h3, has, hbt.symm⟩

lemma Setup.link (S : Setup G R H) {a b : W} (ha : Att G R H a) (hb : Att G R H b) :
    Link G R a b := by
  obtain ⟨L, s, t, h1, h2, h3, h4⟩ := S.link' ha hb
  exact ⟨L, s, t, h1, h2, fun c hc => S.disj c (h3 c hc), h4⟩

variable [DecidableEq W]

lemma Setup.succ_not_att (S : Setup G R H) {x : W} (hx : Att G R H x) :
    ¬ Att G R H (R.formPerm x) :=
  fun h => S.max (surg_insert S.cyc hx.1 (S.link hx h))

lemma Setup.succ_indep (S : Setup G R H) {a b : W} (ha : Att G R H a) (hb : Att G R H b) :
    ¬ G.Adj (R.formPerm a) (R.formPerm b) := by
  intro h
  have hab : a ≠ b := by rintro rfl; exact h.ne rfl
  exact S.max (surg_cross S.cyc ha.1 hb.1 hab h (S.link hb ha))
end Core

section Existence

variable {W : Type*} [Fintype W] [DecidableEq W] {G : SimpleGraph W}

omit [DecidableEq W] in
lemma exists_longest {R₀ : List W} (h₀ : Cyc G R₀) :
    ∃ R, Cyc G R ∧ ¬ ∃ D, Cyc G D ∧ R.length < D.length := by
  by_contra hcon
  push Not at hcon
  have : ∀ n, ∃ R, Cyc G R ∧ n ≤ R.length := by
    intro n
    induction n with
    | zero => exact ⟨R₀, h₀, by omega⟩
    | succ n ih =>
      obtain ⟨R, hR, hn⟩ := ih
      obtain ⟨D, hD, hD'⟩ := hcon R hR
      exact ⟨D, hD, by omega⟩
  obtain ⟨R, hR, hn⟩ := this (Fintype.card W + 1)
  have := hR.1.length_le_card
  omega

omit [Fintype W] [DecidableEq W] in
/-- The part of `G` reachable from `w` without meeting `R`. -/
lemma exists_setup {R : List W} (hR : Cyc G R)
    (hmax : ¬ ∃ D, Cyc G D ∧ R.length < D.length) {w : W} (hw : w ∉ R) :
    ∃ H : Set W, w ∈ H ∧ Setup G R H := by
  classical
  let J := G.induce {c | c ∉ R}
  refine ⟨{c | ∃ hc : c ∉ R, J.Reachable ⟨w, hw⟩ ⟨c, hc⟩}, ⟨hw, Reachable.refl _⟩, hR, hmax,
    fun h hh => hh.1, ?_, ?_⟩
  · rintro h ⟨h1, h2⟩ c hc hcR
    exact ⟨hcR, h2.trans (Adj.reachable (by simpa [J] using hc))⟩
  · rintro h ⟨h1, h2⟩ h' ⟨h1', h2'⟩
    obtain ⟨p, hp⟩ := (h2.symm.trans h2').exists_isPath
    let q := p.map (Embedding.induce {c | c ∉ R}).toHom
    have hq : q.IsPath := hp.map (Subtype.val_injective)
    refine ⟨q.support, ⟨?_, ?_, q.isChain_adj_support⟩, hq.support_nodup, ?_⟩
    · rw [List.head?_eq_some_head q.support_ne_nil, Walk.head_support]
      rfl
    · rw [List.getLast?_eq_some_getLast q.support_ne_nil, Walk.getLast_support]
      rfl
    · intro c hc
      rw [Walk.support_map, List.mem_map] at hc
      obtain ⟨d, hd, rfl⟩ := hc
      exact ⟨d.2, h2.trans ⟨p.takeUntil d hd⟩⟩

/-- Either the graph has a spanning cycle, or a longest cycle misses a vertex `w`, and then the
piece `H` containing `w` has at least `k` attachments. -/
theorem exists_spanning_cyc_or_setup {z : W} (hz : ∀ u, u ≠ z → G.Adj z u) {k : ℕ} (hk : 1 ≤ k)
    (hkW : k + 1 ≤ Fintype.card W)
    (hsep : ∀ X : Finset W, X.card < k → ∀ a b, a ∉ X → b ∉ X →
      ∃ p : G.Walk a b, ∀ c ∈ p.support, c ∉ X) :
    (∃ R, Cyc G R ∧ ∀ c, c ∈ R) ∨ ∃ (R : List W) (H : Set W) (w : W), Setup G R H ∧ w ∈ H ∧
      Att G R H z ∧ ∀ X : Finset W, (∀ x, x ∈ X ↔ Att G R H x) → k ≤ X.card := by
  classical
  obtain ⟨a, ha⟩ : ∃ a, a ≠ z := Fintype.exists_ne_of_one_lt_card (by omega) z
  obtain ⟨R, hR, hmax⟩ := exists_longest (G := G) (R₀ := [z, a])
    ⟨by simp [ha.symm], z, a, by simp [Arc, hz a ha], (hz a ha).symm⟩
  by_cases hcon : ∀ c, c ∈ R
  · exact Or.inl ⟨R, hR, hcon⟩
  right
  push Not at hcon
  obtain ⟨w, hw⟩ := hcon
  -- the universal vertex lies on `R`
  have hzR : z ∈ R := by
    by_contra hzR
    obtain ⟨hN, x, y, hA, hyx⟩ := hR
    have hxR : x ∈ R := List.mem_of_mem_head? (by rw [hA.1]; rfl)
    have hyR : y ∈ R := List.mem_of_getLast? hA.2.1
    exact hmax ⟨z :: R, ⟨List.nodup_cons.mpr ⟨hzR, hN⟩, z, y,
      (Arc.single z).append hA (hz x (by rintro rfl; exact hzR hxR)),
      (hz y (by rintro rfl; exact hzR hyR)).symm⟩, by simp⟩
  obtain ⟨H, hwH, S⟩ := exists_setup hR hmax hw
  have hwz : w ≠ z := by rintro rfl; exact hw hzR
  have hzA : Att G R H z := ⟨hzR, w, hwH, hz w hwz⟩
  refine ⟨R, H, w, S, hwH, hzA, ?_⟩
  intro X hX
  by_contra hlt
  push Not at hlt
  have h1 : w ∉ X := fun h => hw ((hX w).mp h).1
  have h2 : R.formPerm z ∉ X := fun h => S.succ_not_att hzA ((hX _).mp h)
  obtain ⟨p, hp⟩ := hsep X hlt w _ h1 h2
  have key : ∀ (a b : W) (p : G.Walk a b), (∀ c ∈ p.support, c ∉ X) → a ∈ H → b ∈ H := by
    intro a b p
    induction p with
    | nil => exact fun _ h => h
    | cons h q ih =>
      intro hp ha
      refine ih (fun c hc => hp c (by simp [hc])) (S.closed _ ha _ h fun hcR => ?_)
      exact hp _ (by simp) ((hX _).mpr ⟨hcR, _, ha, h.symm⟩)
  exact S.disj _ (key _ _ p hp hwH) (List.formPerm_apply_mem_of_mem hzR)

/-- **Chvátal–Erdős type statement** for a graph with a universal vertex `z`. -/
theorem exists_spanning_cyc_of_indep {z : W} (hz : ∀ u, u ≠ z → G.Adj z u) {k : ℕ} (hk : 1 ≤ k)
    (hkW : k + 1 ≤ Fintype.card W)
    (hsep : ∀ X : Finset W, X.card < k → ∀ a b, a ∉ X → b ∉ X →
      ∃ p : G.Walk a b, ∀ c ∈ p.support, c ∉ X)
    (hind : ∀ J : Finset W, (∀ i ∈ J, ∀ j ∈ J, ¬ G.Adj i j) → J.card ≤ k) :
    ∃ R, Cyc G R ∧ ∀ c, c ∈ R := by
  classical
  refine (exists_spanning_cyc_or_setup hz hk hkW hsep).resolve_right ?_
  rintro ⟨R, H, w, S, hwH, -, hatt⟩
  have hX : ∀ x, x ∈ Finset.univ.filter (Att G R H) ↔ Att G R H x := by simp
  have h1 := hatt _ hX
  set X := Finset.univ.filter (Att G R H)
  have hw : ∀ x, Att G R H x → ¬ G.Adj (R.formPerm x) w := fun x hx h =>
    S.succ_not_att hx ⟨List.formPerm_apply_mem_of_mem hx.1, w, hwH, h⟩
  have hwX : w ∉ X.image R.formPerm := by
    intro h
    obtain ⟨x, hx, hxw⟩ := Finset.mem_image.mp h
    exact S.disj w hwH (hxw ▸ List.formPerm_apply_mem_of_mem ((hX x).mp hx).1)
  have h2 := hind (insert w (X.image R.formPerm)) (by
    intro i hi j hj hij
    have key : ∀ c ∈ X.image R.formPerm, ¬ G.Adj c w := by
      intro c hc
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hc
      exact hw x ((hX x).mp hx)
    rcases Finset.mem_insert.mp hi with hi | hi
    · rcases Finset.mem_insert.mp hj with hj | hj
      · exact hij.ne (hi.trans hj.symm)
      · exact key j hj (hi ▸ hij.symm)
    · rcases Finset.mem_insert.mp hj with hj | hj
      · exact key i hi (hj ▸ hij)
      · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hi
        obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hj
        exact S.succ_indep ((hX x).mp hx) ((hX y).mp hy) hij)
  rw [Finset.card_insert_of_notMem hwX, Finset.card_image_of_injective _ R.formPerm.injective] at h2
  omega

end Existence
section Cone

variable {V : Type*} {G : SimpleGraph V}

/-- `G` together with a new vertex `none` adjacent to every vertex of `G`. -/
def cone (G : SimpleGraph V) : SimpleGraph (Option V) where
  Adj
    | none, none => False
    | none, some _ => True
    | some _, none => True
    | some a, some b => G.Adj a b
  symm := ⟨by rintro (_ | a) (_ | b) h <;> first | exact h | exact h.symm⟩
  loopless := ⟨by rintro (_ | a) h <;> first | exact h | exact h.ne rfl⟩

@[simp] lemma cone_some {a b : V} : (cone G).Adj (some a) (some b) ↔ G.Adj a b := Iff.rfl

@[simp] lemma cone_none_some {a : V} : (cone G).Adj none (some a) := trivial

@[simp] lemma cone_some_none {a : V} : (cone G).Adj (some a) none := trivial

lemma exists_walk_of_isChain : ∀ (P : List V) (_ : P ≠ []) (_ : P.IsChain G.Adj),
    ∃ a b, ∃ p : G.Walk a b, p.support = P ∧ P.head? = some a := by
  intro P
  induction P with
  | nil => exact fun h => absurd rfl h
  | cons a P ih =>
    intro _ hc
    cases P with
    | nil => exact ⟨a, a, Walk.nil, rfl, rfl⟩
    | cons b P =>
      rw [List.isChain_cons_cons] at hc
      obtain ⟨b', c, p, hp, hb⟩ := ih (by simp) hc.2
      have : b = b' := by simpa using hb
      subst this
      exact ⟨a, c, Walk.cons hc.1 p, by simp [hp], rfl⟩

lemma exists_map_some : ∀ Q : List (Option V), none ∉ Q → ∃ P : List V, Q = P.map some := by
  intro Q
  induction Q with
  | nil => exact fun _ => ⟨[], rfl⟩
  | cons a Q ih =>
    intro h
    simp only [List.mem_cons, not_or] at h
    obtain ⟨P, rfl⟩ := ih h.2
    cases a with
    | none => exact absurd rfl h.1
    | some a => exact ⟨a :: P, rfl⟩

lemma hamiltonianPath_of_cone [DecidableEq V] [Nonempty V] {R : List (Option V)}
    (hR : Cyc (cone G) R) (hall : ∀ c, c ∈ R) :
    ∃ a b : V, ∃ p : G.Walk a b, p.IsHamiltonian := by
  obtain ⟨S, hr, hC, hA⟩ := hR.cut (hall none)
  obtain ⟨Q, rfl⟩ := List.getLast?_eq_some_iff.mp hA.2.1
  have hN := List.nodup_append'.mp hC.1
  obtain ⟨P, rfl⟩ := exists_map_some Q fun h => hN.2.2 h (by simp)
  have hP : ∀ v, v ∈ P := by
    intro v
    have := hr.mem_iff.mp (hall (some v))
    simpa using this
  have hP0 : P ≠ [] := List.ne_nil_of_mem (hP (Classical.arbitrary V))
  have hch : P.IsChain G.Adj := by
    have := (List.isChain_append.mp hA.2.2).1
    rw [List.isChain_map] at this
    exact this
  obtain ⟨a, b, p, hp, -⟩ := exists_walk_of_isChain P hP0 hch
  refine ⟨a, b, p, ?_⟩
  have hpath : p.IsPath := by
    rw [Walk.isPath_def, hp]
    exact hN.1.of_map _
  exact hpath.isHamiltonian_of_mem fun v => hp ▸ hP v

lemma cone_sep [Fintype V] [DecidableEq V] {k : ℕ}
    (hconn : ∀ X : Finset V, X.card < k → (G.induce ((X : Set V)ᶜ)).Connected)
    (X : Finset (Option V)) (hX : X.card < k + 1) (a b : Option V) (ha : a ∉ X) (hb : b ∉ X) :
    ∃ p : (cone G).Walk a b, ∀ c ∈ p.support, c ∉ X := by
  by_cases hn : none ∈ X
  · -- the new vertex is deleted: use the connectivity of `G`
    cases a with
    | none => exact absurd hn ha
    | some a =>
    cases b with
    | none => exact absurd hn hb
    | some b =>
    set X' : Finset V := Finset.univ.filter (fun v => some v ∈ X) with hX'
    have hcard : X'.card < k := by
      have h1 : (X'.image some).card = X'.card :=
        Finset.card_image_of_injective _ (Option.some_injective V)
      have h2 : X'.image some ⊆ X.erase none := by
        intro c hc
        obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hc
        simpa [hX'] using hv
      have h3 := Finset.card_le_card h2
      have h4 := Finset.card_erase_add_one hn
      omega
    have ha' : a ∈ ((X' : Set V)ᶜ) := by simpa [hX'] using ha
    have hb' : b ∈ ((X' : Set V)ᶜ) := by simpa [hX'] using hb
    obtain ⟨p⟩ := (hconn X' hcard).preconnected ⟨a, ha'⟩ ⟨b, hb'⟩
    let φ : G.induce ((X' : Set V)ᶜ) →g cone G := ⟨fun v => some v.1, fun h => h⟩
    refine ⟨p.map φ, fun c hc => ?_⟩
    rw [Walk.support_map, List.mem_map] at hc
    obtain ⟨d, -, rfl⟩ := hc
    have hd : some d.1 ∉ X := by simpa [hX'] using d.2
    exact hd
  · -- the new vertex is present: go through it
    cases a with
    | none =>
      cases b with
      | none => exact ⟨Walk.nil, by simpa using hn⟩
      | some b =>
        refine ⟨Walk.cons (cone_none_some (a := b)) Walk.nil, ?_⟩
        simp [hn, hb]
    | some a =>
      cases b with
      | none =>
        refine ⟨Walk.cons (cone_some_none (a := a)) Walk.nil, ?_⟩
        simp [hn, ha]
      | some b =>
        refine ⟨Walk.cons (cone_some_none (a := a))
          (Walk.cons (cone_none_some (a := b)) Walk.nil), ?_⟩
        simp [hn, ha, hb]

lemma cone_universal (u : Option V) (h : u ≠ none) : (cone G).Adj none u := by
  cases u with
  | none => exact absurd rfl h
  | some u => trivial

end Cone
section Main

variable {V : Type*} [Fintype V]

omit [Fintype V] in
lemma hamiltonian_of_list [DecidableEq V] [Nonempty V] {G : SimpleGraph V} {l : List V}
    (h1 : l.Nodup) (h2 : ∀ v, v ∈ l) (h3 : l.IsChain G.Adj) :
    ∃ a b : V, ∃ p : G.Walk a b, p.IsHamiltonian := by
  obtain ⟨a, b, p, hp, -⟩ := exists_walk_of_isChain l
    (List.ne_nil_of_mem (h2 (Classical.arbitrary V))) h3
  refine ⟨a, b, p, ?_⟩
  have hpath : p.IsPath := by rw [Walk.isPath_def, hp]; exact h1
  exact hpath.isHamiltonian_of_mem fun v => hp ▸ h2 v

/-- Deleting fewer than `k` vertices leaves a connected graph, so all degrees are at least `k`. -/
lemma degree_bound [DecidableEq V] {G : SimpleGraph V} {k : ℕ}
    (hconn : ∀ X : Finset V, X.card < k → (G.induce ((X : Set V)ᶜ)).Connected)
    (hkV : k < Fintype.card V) (v : V) (T : Finset V) (hT : ∀ w, w ∈ T ↔ G.Adj v w) :
    k ≤ T.card := by
  by_contra hlt
  push Not at hlt
  have hv : v ∉ T := fun h => ((hT v).mp h).ne rfl
  have h1 : (insert v T).card < (Finset.univ : Finset V).card := by
    rw [Finset.card_insert_of_notMem hv, Finset.card_univ]; omega
  obtain ⟨b, -, hb⟩ := Finset.exists_mem_notMem_of_card_lt_card h1
  simp only [Finset.mem_insert, not_or] at hb
  obtain ⟨p⟩ := (hconn T hlt).preconnected ⟨v, by simpa using hv⟩ ⟨b, by simpa using hb.2⟩
  cases p with
  | nil => exact hb.1 rfl
  | @cons _ c _ h q =>
    have h2 : G.Adj v c.1 := h
    have h3 : c.1 ∈ ((T : Set V)ᶜ) := c.2
    rw [Set.mem_compl_iff, Finset.mem_coe] at h3
    exact h3 ((hT _).mpr h2)

/-- Chvátal–Erdős for Hamiltonian paths (known): a `k`-connected graph without `k + 2`
pairwise non-adjacent vertices has a Hamiltonian path. -/
theorem hamiltonianPath_of_indep [DecidableEq V] (G : SimpleGraph V) {k : ℕ}
    (hconn : ∀ X : Finset V, X.card < k → (G.induce ((X : Set V)ᶜ)).Connected)
    (hkV : k < Fintype.card V)
    (hα : ∀ J : Finset V, (∀ i ∈ J, ∀ j ∈ J, ¬ G.Adj i j) → J.card ≤ k + 1) :
    ∃ a b : V, ∃ p : G.Walk a b, p.IsHamiltonian := by
  classical
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have hc : Fintype.card (Option V) = Fintype.card V + 1 := Fintype.card_option
  obtain ⟨R, hR, hall⟩ : ∃ R, Cyc (cone G) R ∧ ∀ c, c ∈ R := by
    refine exists_spanning_cyc_of_indep (z := none) (k := k + 1) cone_universal
      (by omega) (by omega) (cone_sep hconn) fun J hJ => ?_
    by_cases hn : none ∈ J
    · have : J ⊆ {none} := by
        intro c hc
        cases c with
        | none => simp
        | some c => exact absurd cone_none_some (hJ _ hn _ hc)
      have := Finset.card_le_card this
      rw [Finset.card_singleton] at this
      omega
    · set J' : Finset V := Finset.univ.filter (fun v => some v ∈ J) with hJ'
      have h2 : J = J'.image some := by
        ext c
        cases c with
        | none => simp [hn]
        | some c => simp [hJ']
      rw [h2, Finset.card_image_of_injective _ (Option.some_injective V)]
      refine hα J' fun i hi j hj hij => ?_
      exact hJ (some i) (by simpa [hJ'] using hi) (some j) (by simpa [hJ'] using hj) hij
  exact hamiltonianPath_of_cone hR hall

/-- **Dirac-type theorem in a linear range.** Let `1 ≤ k < |V| ≤ 2k + 2 + e` with `8e ≤ 3k`, and
suppose that `G` stays connected whenever fewer than `k` vertices are deleted. If no vertex has
`k + 2` pairwise non-adjacent neighbours, then `G` has a Hamiltonian path. -/
theorem hamiltonianPath_of_star_free [DecidableEq V] (G : SimpleGraph V) {k e : ℕ} (hk : 1 ≤ k)
    (hconn : ∀ X : Finset V, X.card < k → (G.induce ((X : Set V)ᶜ)).Connected)
    (hkV : k < Fintype.card V) (hV : Fintype.card V ≤ 2 * k + 2 + e) (he : 8 * e ≤ 3 * k)
    (hstar : ∀ u : V, ∀ J : Finset V, (∀ j ∈ J, G.Adj u j) →
      (∀ i ∈ J, ∀ j ∈ J, ¬ G.Adj i j) → J.card ≤ k + 1) :
    ∃ a b : V, ∃ p : G.Walk a b, p.IsHamiltonian := by
  classical
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨I, hI, hmax⟩ := Finset.exists_max_image
    (Finset.univ.filter fun J : Finset V => ∀ i ∈ J, ∀ j ∈ J, ¬ G.Adj i j) Finset.card
    ⟨∅, by simp⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hI hmax
  by_cases hα : k + 2 ≤ I.card
  · obtain ⟨l, h1, h2, h3⟩ := dense_list G hk he hV (degree_bound hconn hkV) hstar hI hα hmax
    exact hamiltonian_of_list h1 h2 h3
  · exact hamiltonianPath_of_indep G hconn hkV fun J hJ => (hmax J hJ).trans (by omega)

/-! ### The definitions of Formal Conjectures (commit `d3dbc6f0`) -/


/-- `largestInducedTreeSize G` is the number of vertices in a largest induced subtree of `G`. -/
noncomputable def largestInducedTreeSize (G : SimpleGraph V) : ℕ :=
  sSup { n | ∃ s : Finset V, s.card = n ∧ (G.induce (s : Set V)).IsTree }

/-- The vertex connectivity of a finite graph: the minimum number of vertices whose removal
leaves a disconnected graph, with the complete-graph convention of `|V| - 1`. -/
noncomputable def vertexConnectivity {V : Type*} [Fintype V] (G : SimpleGraph V) : ℕ :=
  open scoped Classical in
  if Fintype.card V ≤ 1 then 0
  else sInf {k | ∃ S : Finset V, S.card = k ∧
    (¬(G.induce ((S : Set V)ᶜ)).Connected ∨ S.card = Fintype.card V - 1)}

lemma card_le_largestInducedTreeSize {G : SimpleGraph V} {s : Finset V}
    (hs : (G.induce (s : Set V)).IsTree) : s.card ≤ largestInducedTreeSize G := by
  apply le_csSup
  · refine ⟨Fintype.card V, ?_⟩
    rintro n ⟨t, rfl, -⟩
    exact Finset.card_le_univ t
  · exact ⟨s, rfl, hs⟩

/-- An independent set of neighbours of `u` gives an induced star. -/
lemma card_add_one_le_largestInducedTreeSize [DecidableEq V] {G : SimpleGraph V} {u : V}
    {J : Finset V} (hJ : ∀ j ∈ J, G.Adj u j) (hJi : ∀ i ∈ J, ∀ j ∈ J, ¬ G.Adj i j) :
    J.card + 1 ≤ largestInducedTreeSize G := by
  have hu : u ∉ J := fun h => (hJ u h).ne rfl
  rw [← Finset.card_insert_of_notMem hu]
  apply card_le_largestInducedTreeSize
  have : G.induce ((insert u J : Finset V) : Set V) = starGraph ⟨u, by simp⟩ := by
    ext ⟨a, ha⟩ ⟨b, hb⟩
    simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at ha hb
    simp only [comap_adj, Function.Embedding.subtype_apply, starGraph_adj, Subtype.mk.injEq, ne_eq]
    constructor
    · intro h
      refine ⟨h.ne, ?_⟩
      rcases ha with rfl | ha
      · exact Or.inl rfl
      · rcases hb with rfl | hb
        · exact Or.inr rfl
        · exact absurd h (hJi a ha b hb)
    · rintro ⟨hne, rfl | rfl⟩
      · exact hJ b (hb.resolve_left fun h => hne h.symm)
      · exact (hJ a (ha.resolve_left hne)).symm
  rw [this]
  exact isTree_starGraph _

lemma vertexConnectivity_lt_card [Nontrivial V] (G : SimpleGraph V) :
    vertexConnectivity G < Fintype.card V := by
  classical
  have h := Fintype.one_lt_card (α := V)
  rw [vertexConnectivity, ite_eq_right (by omega)]
  obtain ⟨S, -, hS⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset V))
    (n := Fintype.card V - 1) (by rw [Finset.card_univ]; omega)
  have : sInf {k | ∃ S : Finset V, S.card = k ∧
      (¬(G.induce ((S : Set V)ᶜ)).Connected ∨ S.card = Fintype.card V - 1)} ≤ S.card :=
    Nat.sInf_le ⟨S, rfl, Or.inr hS⟩
  omega

lemma connected_of_card_lt_vertexConnectivity (G : SimpleGraph V) {X : Finset V}
    (hX : X.card < vertexConnectivity G) : (G.induce ((X : Set V)ᶜ)).Connected := by
  classical
  by_contra hcon
  rw [vertexConnectivity] at hX
  split_ifs at hX with h
  · omega
  · exact Nat.notMem_of_lt_sInf hX ⟨X, rfl, Or.inl hcon⟩

lemma one_le_vertexConnectivity [Nontrivial V] {G : SimpleGraph V} (h : G.Connected) :
    1 ≤ vertexConnectivity G := by
  classical
  have h1 := Fintype.one_lt_card (α := V)
  rw [vertexConnectivity, ite_eq_right (by omega)]
  refine le_csInf ⟨_, Finset.univ, rfl, Or.inl fun hc => ?_⟩ ?_
  · obtain ⟨x⟩ := hc.nonempty
    simpa using x.2
  · rintro k ⟨S, rfl, hS⟩
    by_contra h0
    have h0' : S = ∅ := Finset.card_eq_zero.mp (by omega)
    subst h0'
    rcases hS with hS | hS
    · refine hS ?_
      rw [Finset.coe_empty, Set.compl_empty]
      exact (induceUnivIso G).connected_iff.mpr h
    · simp at hS
      omega


/-- **WOWII Conjecture 199 in a linear range.** The statement of Formal Conjectures'
`conjecture199` with the single extra hypothesis `8 |V| ≤ 19 κ(G) + 16`, that is
`|V| ≤ (19/8) κ(G) + 2`. -/
theorem conjecture199_of_eight_mul_card_le [DecidableEq V] [Nontrivial V] (G : SimpleGraph V)
    (h : G.Connected) (hκ : largestInducedTreeSize G - 2 ≤ vertexConnectivity G)
    (hV : 8 * Fintype.card V ≤ 19 * vertexConnectivity G + 16) :
    ∃ a b : V, ∃ p : G.Walk a b, p.IsHamiltonian := by
  refine hamiltonianPath_of_star_free G (k := vertexConnectivity G)
    (e := Fintype.card V - (2 * vertexConnectivity G + 2)) (one_le_vertexConnectivity h)
    (fun X hX => connected_of_card_lt_vertexConnectivity G hX) (vertexConnectivity_lt_card G)
    (by omega) (by omega) fun u J hJ hJi => ?_
  have := card_add_one_le_largestInducedTreeSize hJ hJi
  omega

/-- Contrapositive form: a counterexample to Conjecture 199 has more than `(19/8) κ(G) + 2`
vertices. -/
theorem counterexample_card_lower_bound [DecidableEq V] [Nontrivial V] (G : SimpleGraph V)
    (h : G.Connected) (hκ : largestInducedTreeSize G - 2 ≤ vertexConnectivity G)
    (hno : ¬ ∃ a b : V, ∃ p : G.Walk a b, p.IsHamiltonian) :
    19 * vertexConnectivity G + 17 ≤ 8 * Fintype.card V := by
  by_contra hcon
  exact hno (conjecture199_of_eight_mul_card_le G h hκ (by omega))

end Main


end D30W1

#print axioms D30W1.conjecture199_of_eight_mul_card_le
#print axioms D30W1.counterexample_card_lower_bound
#print axioms D30W1.hamiltonianPath_of_star_free
#print axioms D30W1.dense_list
#print axioms D30W1.hamiltonianPath_of_indep
