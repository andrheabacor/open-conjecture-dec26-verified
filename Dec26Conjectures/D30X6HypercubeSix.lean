import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Card

set_option Elab.async false

namespace CubeSix
abbrev V := BitVec 6
abbrev D := Fin 6
abbrev E := V × D

/-- In the six-cube, vertices are six bits and a step toggles precisely bit i. -/
def step (v : V) (i : D) : V := v ^^^ ((1 : V) <<< i.val)

/-- Reversal swaps the endpoint of an edge and keeps the direction. -/
def rev (e : E) : E := (step e.1 e.2,e.2)

theorem step_twice (v : V) (i : D) : step (step v i) i = v := by
  simp [step, BitVec.xor_assoc]

private theorem invol : Function.Involutive rev := by
  rintro ⟨v,i⟩
  simp [rev, step_twice]

/-- A proper weak edge ordering: equal at the two ends, distinct at a vertex.
Every genuine edge ordering has these properties. -/
def Proper (r : V → D → ℕ) : Prop :=
  (∀ v i, r (step v i) i = r v i) ∧ ∀ v, Function.Injective (r v)

/-- Five increasing edges of a simple path. The middle edge goes from v to
step v j, so the two left-hand steps are written going backwards. -/
def Five (r : V → D → ℕ) : Prop :=
  ∃ (v : V) (a i j k b : D),
    let u := step v i
    let w := step v j
    let z := step w k
    [step u a, u, v, w, z, step z b].Nodup ∧
    r u a < r v i ∧ r v i < r v j ∧ r v j < r w k ∧ r w k < r z b

private opaque cubeFintype : Fintype V :=
  Fintype.ofEquiv (Fin (2^6)) ⟨BitVec.ofFin, BitVec.toFin, fun _ => rfl, fun _ => rfl⟩

local instance : Fintype V := cubeFintype

/-- Keep the directed edges for which a smaller (or, when up is true,
larger) edge in S is available at the same tail vertex. -/
noncomputable def trim (r : V → D → ℕ) (up : Bool) (S : Finset E) : Finset E := by
  classical
  exact S.filter fun e => ∃ i, (e.1,i) ∈ S ∧
    if up then r e.1 e.2 < r e.1 i else r e.1 i < r e.1 e.2

private theorem trim_mem {r : V → D → ℕ} {up : Bool} {S : Finset E} {v : V} {i : D} :
    (v,i) ∈ trim r up S ↔ (v,i) ∈ S ∧ ∃ j, (v,j) ∈ S ∧
      if up then r v i < r v j else r v j < r v i := by
  classical
  exact Finset.mem_filter

private theorem cost {r : V → D → ℕ} (h : Proper r) (up : Bool) (S : Finset E) :
    S.card ≤ (trim r up S).card + Fintype.card V := by
  have sub : (S \ trim r up S).card ≤ (Finset.univ : Finset V).card := by
    apply Finset.card_le_card_of_injOn Prod.fst (fun _ _ => Finset.mem_univ _)
    rintro ⟨v,i⟩ hi ⟨w,j⟩ hj eq
    change v = w at eq
    subst w
    obtain ⟨h1,h2⟩ := Finset.mem_sdiff.mp hi
    obtain ⟨h3,h4⟩ := Finset.mem_sdiff.mp hj
    by_cases e : i = j
    · rw [e]
    rcases Nat.lt_or_gt_of_ne (fun l => e (h.2 v l)) with hij | hji
    · cases up
      · exact (h4 (trim_mem.mpr ⟨h3,i,h1,hij⟩)).elim
      · exact (h2 (trim_mem.mpr ⟨h1,j,h3,hij⟩)).elim
    · cases up
      · exact (h2 (trim_mem.mpr ⟨h1,j,h3,hji⟩)).elim
      · exact (h4 (trim_mem.mpr ⟨h3,i,h1,hji⟩)).elim
  rw [Finset.card_univ] at sub
  have hh := Finset.le_card_sdiff (trim r up S) S
  omega

private theorem flip_mem {S : Finset E} {v : V} {i : D} :
    (v,i) ∈ S.image rev ↔ (step v i,i) ∈ S := by
  rw [Finset.mem_image]
  constructor
  · rintro ⟨e,he,eq⟩
    change rev (v,i) ∈ S
    rw [← eq, invol e]
    exact he
  · intro he
    exact ⟨rev (v,i),he,invol _⟩

private theorem flip_card (S : Finset E) : (S.image rev).card = S.card :=
  Finset.card_image_of_injective _ invol.injective

private theorem middle (r : V → D → ℕ) (h : Proper r) :
    ∃ (v : V) (j : D),
      (v,j) ∈ trim r false (trim r false ((trim r false Finset.univ).image rev)) ∧
      (step v j,j) ∈ trim r true ((trim r true Finset.univ).image rev) := by
  let L := (trim r false Finset.univ).image rev
  let R := (trim r true Finset.univ).image rev
  let A := trim r false (trim r false L)
  let B := (trim r true R).image rev
  have size : Fintype.card E = Fintype.card V * 6 := by
    rw [Fintype.card_prod, Fintype.card_fin]
  have la : Fintype.card E ≤ L.card + Fintype.card V := by
    simpa only [L, flip_card, Finset.card_univ] using cost h false Finset.univ
  have rb : Fintype.card E ≤ R.card + Fintype.card V := by
    simpa only [R, flip_card, Finset.card_univ] using cost h true Finset.univ
  have ha : L.card ≤ A.card + 2 * Fintype.card V := by
    have t := cost h false L
    have s := cost h false (trim r false L)
    unfold A
    omega
  have hb : R.card ≤ B.card + Fintype.card V := by
    simpa only [B, flip_card] using cost h true R
  have pos : 0 < (A ∩ B).card := by
    have cap := Finset.card_le_univ (A ∪ B)
    have eq := Finset.card_union_add_card_inter A B
    have vp : 0 < Fintype.card V := Fintype.card_pos
    omega
  obtain ⟨⟨v,j⟩,hh⟩ := Finset.card_pos.mp pos
  obtain ⟨a,b⟩ := show (v,j) ∈ A ∧ (v,j) ∈ B from Finset.mem_inter.mp hh
  exact ⟨v,j,a,flip_mem.mp b⟩

private theorem shapes0 : ∀ i j k b : D,
    (0 : D) ≠ i → i ≠ j → j ≠ k → k ≠ b → i ≠ k →
    [step (step 0 i) (0 : D), step 0 i, 0, step 0 j, step (step 0 j) k,
     step (step (step 0 j) k) b].Nodup := by decide +kernel

private theorem shapes1 : ∀ i j k b : D,
    (1 : D) ≠ i → i ≠ j → j ≠ k → k ≠ b → i ≠ k →
    [step (step 0 i) (1 : D), step 0 i, 0, step 0 j, step (step 0 j) k,
     step (step (step 0 j) k) b].Nodup := by decide +kernel

private theorem shapes2 : ∀ i j k b : D,
    (2 : D) ≠ i → i ≠ j → j ≠ k → k ≠ b → i ≠ k →
    [step (step 0 i) (2 : D), step 0 i, 0, step 0 j, step (step 0 j) k,
     step (step (step 0 j) k) b].Nodup := by decide +kernel

private theorem shapes3 : ∀ i j k b : D,
    (3 : D) ≠ i → i ≠ j → j ≠ k → k ≠ b → i ≠ k →
    [step (step 0 i) (3 : D), step 0 i, 0, step 0 j, step (step 0 j) k,
     step (step (step 0 j) k) b].Nodup := by decide +kernel

private theorem shapes4 : ∀ i j k b : D,
    (4 : D) ≠ i → i ≠ j → j ≠ k → k ≠ b → i ≠ k →
    [step (step 0 i) (4 : D), step 0 i, 0, step 0 j, step (step 0 j) k,
     step (step (step 0 j) k) b].Nodup := by decide +kernel

private theorem shapes5 : ∀ i j k b : D,
    (5 : D) ≠ i → i ≠ j → j ≠ k → k ≠ b → i ≠ k →
    [step (step 0 i) (5 : D), step 0 i, 0, step 0 j, step (step 0 j) k,
     step (step (step 0 j) k) b].Nodup := by decide +kernel

private theorem shapes : ∀ a i j k b : D,
    a ≠ i → i ≠ j → j ≠ k → k ≠ b → i ≠ k →
    [step (step 0 i) a, step 0 i, 0, step 0 j, step (step 0 j) k,
     step (step (step 0 j) k) b].Nodup := by
  intro a
  have casesA : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 ∨ a = 5 := by revert a; decide +kernel
  rcases casesA with h | h | h | h | h | h <;> rw [h]
  · exact shapes0
  · exact shapes1
  · exact shapes2
  · exact shapes3
  · exact shapes4
  · exact shapes5

private theorem simple (v : V) (a i j k b : D)
    (h1 : a ≠ i) (h2 : i ≠ j) (h3 : j ≠ k) (h4 : k ≠ b) (h5 : i ≠ k) :
    [step (step v i) a, step v i, v, step v j, step (step v j) k,
     step (step (step v j) k) b].Nodup := by
  have tr : Function.Injective (fun x : V => v ^^^ x) := by
    intro x y e
    exact (BitVec.xor_right_inj v).mp e
  have hh := List.Nodup.map tr (shapes a i j k b h1 h2 h3 h4 h5)
  simpa [step, BitVec.xor_assoc] using hh

/-- Every proper weak edge ordering of the six-dimensional hypercube has
an increasing simple path of length five. -/
theorem lower (r : V → D → ℕ) (h : Proper r) : Five r := by
  obtain ⟨v,j,hl,hr⟩ := middle r h
  obtain ⟨_,k,hk,hjk⟩ := trim_mem.mp hr
  change r (step v j) j < r (step v j) k at hjk
  rw [h.1 v j] at hjk
  obtain ⟨_,b,_,hkb⟩ := trim_mem.mp (flip_mem.mp hk)
  change r (step (step v j) k) k < r (step (step v j) k) b at hkb
  rw [h.1 (step v j) k] at hkb
  obtain ⟨_,t,ht,htj⟩ := trim_mem.mp hl
  change r v t < r v j at htj
  obtain ⟨hm,s,hs,hst⟩ := trim_mem.mp ht
  change r v s < r v t at hst
  have choice : ∃ i, (v,i) ∈ (trim r false Finset.univ).image rev ∧
      r v i < r v j ∧ i ≠ k := by
    by_cases same : t = k
    · refine ⟨s,hs,Nat.lt_trans hst htj,?_⟩
      rw [← same]
      exact fun e => Nat.ne_of_lt hst (congrArg (r v) e)
    · exact ⟨t,hm,htj,same⟩
  obtain ⟨i,hi,hij,hik⟩ := choice
  obtain ⟨_,a,_,hai⟩ := trim_mem.mp (flip_mem.mp hi)
  change r (step v i) a < r (step v i) i at hai
  rw [h.1 v i] at hai
  refine ⟨v,a,i,j,k,b,simple v a i j k b ?_ ?_ ?_ ?_ hik,hai,hij,hjk,hkb⟩
  · rintro rfl
    rw [h.1] at hai
    exact Nat.lt_irrefl _ hai
  · exact fun e => Nat.ne_of_lt hij (congrArg (r v) e)
  · rintro rfl
    rw [h.1] at hjk
    exact Nat.lt_irrefl _ hjk
  · rintro rfl
    rw [h.1] at hkb
    exact Nat.lt_irrefl _ hkb

#print axioms CubeSix.lower

/-- A genuine total ordering uses one label per undirected edge, with ties
only for the two traversals of that edge. Gaps between labels are immaterial. -/
def Total (r : V → D → ℕ) : Prop :=
  Proper r ∧ ∀ v i w j, r v i = r w j → i = j ∧ (v = w ∨ step v i = w)

/-- Six consecutive increasing edges with pairwise distinct vertices. -/
def Six (r : V → D → ℕ) : Prop :=
  ∃ (v : V) (i j k l m n : D),
    let a := step v i
    let b := step a j
    let c := step b k
    let d := step c l
    let e := step d m
    [v,a,b,c,d,e,step e n].Nodup ∧
    r v i < r a j ∧ r a j < r b k ∧ r b k < r c l ∧ r c l < r d m ∧ r d m < r e n

/-- Kulamarva's Theorem 15 ordering in the first four dimensions (zero-based),
followed by two classes for the remaining two directions. -/
def tier (v : V) (i : D) : ℕ :=
  let x := v.getLsbD 0 != v.getLsbD 2
  let y := v.getLsbD 1 != v.getLsbD 3
  match i.val with
  | 0 => if y then 1 else 4
  | 1 => if x then 2 else 6
  | 2 => if y then 5 else 0
  | 3 => if x then 7 else 3
  | 4 => 8
  | _ => 9

/-- Refine a tier by direction and smaller endpoint to distinguish all edges. -/
def witness (v : V) (i : D) : ℕ :=
  384 * tier v i + 64 * i.val + min v.toNat (step v i).toNat

private theorem tierSymm (v : V) (i : D) : tier (step v i) i = tier v i := by
  have h : ∀ a : Fin 64, ∀ j : D,
      tier (step (BitVec.ofFin a) j) j = tier (BitVec.ofFin a) j := by decide +kernel
  exact h v.toFin i

private theorem tierDistinct (v : V) (i j : D) (h : tier v i = tier v j) : i = j := by
  have hd : ∀ a : Fin 64, ∀ s t : D,
      tier (BitVec.ofFin a) s = tier (BitVec.ofFin a) t → s = t := by decide +kernel
  exact hd v.toFin i j h

private theorem tierBound (v : V) (i : D) : tier v i ≤ 9 := by
  have h : ∀ a : Fin 64, ∀ j : D, tier (BitVec.ofFin a) j ≤ 9 := by decide +kernel
  exact h v.toFin i

private theorem minBound (v : V) (i : D) : min v.toNat (step v i).toNat < 64 :=
  Nat.lt_of_le_of_lt (Nat.min_le_left _ _) v.isLt

private theorem sameDir {v w : V} {i j : D} (h : witness v i = witness w j) : i = j := by
  have hi := minBound v i
  have hj := minBound w j
  have h1 : i.val < 6 := i.isLt
  have h2 : j.val < 6 := j.isLt
  unfold witness at h
  apply Fin.ext
  omega

theorem witness_total : Total witness := by
  refine ⟨⟨?_,fun _ _ _ h => sameDir h⟩,?_⟩
  · intro v i
    simp only [witness,tierSymm,step_twice,Nat.min_comm]
  · intro v i w j eq
    obtain rfl := sameDir eq
    have hv := minBound v i
    have hw := minBound w i
    unfold witness at eq
    have m : min v.toNat (step v i).toNat = min w.toNat (step w i).toNat := by omega
    refine ⟨rfl,?_⟩
    rcases Nat.le_total v.toNat (step v i).toNat with hl | hl <;>
      rcases Nat.le_total w.toNat (step w i).toNat with hr | hr
    · rw [Nat.min_eq_left hl,Nat.min_eq_left hr] at m
      exact Or.inl (BitVec.eq_of_toNat_eq m)
    · rw [Nat.min_eq_left hl,Nat.min_eq_right hr] at m
      have e : v = step w i := BitVec.eq_of_toNat_eq m
      exact Or.inr (by rw [e,step_twice])
    · rw [Nat.min_eq_right hl,Nat.min_eq_left hr] at m
      exact Or.inr (BitVec.eq_of_toNat_eq m)
    · rw [Nat.min_eq_right hl,Nat.min_eq_right hr] at m
      have e : step v i = step w i := BitVec.eq_of_toNat_eq m
      exact Or.inl (by simpa only [step_twice] using congrArg (fun t => step t i) e)

private theorem rise {v : V} {i j : D} (h : witness v i < witness (step v i) j) :
    tier v i < tier (step v i) j := by
  have ne : tier v i ≠ tier (step v i) j := by
    intro e
    have eq := tierDistinct (step v i) i j ((tierSymm v i).trans e)
    subst j
    rw [witness_total.1.1] at h
    exact Nat.lt_irrefl _ h
  have b1 := minBound v i
  have b2 := minBound (step v i) j
  have b3 : j.val < 6 := j.isLt
  unfold witness at h
  omega

/-- A strictly increasing run of four edges in the first eight tiers must close. -/
private theorem close (v : V) (i j k l : D)
    (h1 : tier v i < tier (step v i) j)
    (h2 : tier (step v i) j < tier (step (step v i) j) k)
    (h3 : tier (step (step v i) j) k < tier (step (step (step v i) j) k) l)
    (h4 : tier (step (step (step v i) j) k) l < 8) :
    step (step (step (step v i) j) k) l = v := by
  have h : ∀ x : Fin 64, ∀ p : D, tier (BitVec.ofFin x) p < 5 →
      ∀ q : D, tier (BitVec.ofFin x) p < tier (step (BitVec.ofFin x) p) q →
      tier (step (BitVec.ofFin x) p) q < 6 →
      ∀ s : D, tier (step (BitVec.ofFin x) p) q < tier (step (step (BitVec.ofFin x) p) q) s →
      tier (step (step (BitVec.ofFin x) p) q) s < 7 →
      ∀ t : D, tier (step (step (BitVec.ofFin x) p) q) s <
        tier (step (step (step (BitVec.ofFin x) p) q) s) t →
      tier (step (step (step (BitVec.ofFin x) p) q) s) t < 8 →
      step (step (step (step (BitVec.ofFin x) p) q) s) t = BitVec.ofFin x := by
    decide +kernel
  have b1 : tier v i < 5 := by omega
  have b2 : tier (step v i) j < 6 := by omega
  have b3 : tier (step (step v i) j) k < 7 := by omega
  exact h v.toFin i b1 j h1 b2 k h2 b3 l h3 h4

theorem upper : ¬Six witness := by
  rintro ⟨v,i,j,k,l,m,n,nd,h1,h2,h3,h4,h5⟩
  have t4 := rise h4
  have t5 := rise h5
  have t6 := tierBound (step (step (step (step (step v i) j) k) l) m) n
  have b : tier (step (step (step v i) j) k) l < 8 := by omega
  have eq := close v i j k l (rise h1) (rise h2) (rise h3) b
  exact (List.nodup_cons.mp nd).1 (by simp [eq])

/-- The altitude of Q₆ is exactly five: every total order forces five edges,
while one explicit total order rules out six. -/
theorem altitude_six :
    (∀ r, Total r → Five r) ∧ (∃ r, Total r ∧ ¬Six r) :=
  ⟨fun r h => lower r h.1,witness,witness_total,upper⟩

#print axioms CubeSix.witness_total
#print axioms CubeSix.upper
#print axioms CubeSix.altitude_six
end CubeSix
