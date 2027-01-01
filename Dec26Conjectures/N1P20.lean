import Mathlib.Data.Matrix.Mul
import Mathlib.Algebra.Field.Defs
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Pigeonhole

/-!
Annoy Sengupta, Tree Bricks and Finite Tree Automata, arXiv:2609.22406,
Question 6.1. A separating family for the three-arrow Kronecker quiver.
https://arxiv.org/html/2609.22406v1#S6

Main result: sengupta_question_6_1. Every finite automaton errs on an
admissible tree, using the arrow matrices read off that tree. The proof
goes directly through endomorphisms as in Section 2 of the paper.
No graph-map classification theorem is needed.

Two chains, indexed by false (A) and true (B), have lengths L r > 0.
At the source vertex take basis S(r,i) for i < L r, at the target take
T(r,i) for i ≤ L r. The arrows a,b send S(r,i) to T(r,i), T(r,i+1)
respectively. Arrow c sends S(false,0) to T(true,0) and all else to zero.
Each arrow is a partial matching. Thus both products in Y f = f X use
at most one coefficient per entry. The reduced equations require only
a distinguished zero. The bridge back to full matrices is matrix_iff.

The a and b equations propagate each entry along its block diagonal.
The two exposed boundaries force zeros, and c identifies the two
diagonal scalars and kills the entire block from B to A. An off-diagonal
block from A to B survives exactly when A is no longer than B. Thus
brickness tests a strict length comparison between distant subtrees.
-/

namespace N1P20

/-- A block matrix with row (r,i) and column (d,j). Only the in-range
entries are used. Coefficients may be taken over any field. -/
abbrev Mat (K : Type) := Bool → Nat → Bool → Nat → K

variable {K : Type} [Zero K] {L : Bool → Nat} {X Y : Mat K}

/-- Entrywise commutation of X at the source and Y at the target with
the three arrow maps. For b we separate target row zero from successor rows. -/
structure Endo (L : Bool → Nat) (X Y : Mat K) : Prop where
  a : ∀ r i d j, i ≤ L r → j < L d →
    Y r i d j = if i < L r then X r i d j else 0
  top : ∀ r d j, j < L d → Y r 0 d (j+1) = 0
  b : ∀ r i d j, i < L r → j < L d → Y r (i+1) d (j+1) = X r i d j
  c : ∀ r i d j, i ≤ L r → j < L d →
    (if d = false ∧ j = 0 then Y r i true 0 else 0) =
    (if r = true ∧ i = 0 then X false 0 d j else 0)

/-- The only endomorphisms are common scalar multiples of both identities. -/
def Brick (K : Type) [Zero K] (L : Bool → Nat) : Prop :=
  ∀ X Y : Mat K, Endo L X Y → ∃ k : K,
    (∀ r i d j, i < L r → j < L d →
      X r i d j = if r = d ∧ i = j then k else 0) ∧
    (∀ r i d j, i ≤ L r → j ≤ L d →
      Y r i d j = if r = d ∧ i = j then k else 0)

theorem slide (h : Endo L X Y) {r d : Bool} {i j : Nat}
    (hi : i < L r) (hj : j < L d) :
    Y r (i+1) d (j+1) = Y r i d j := by
  rw [h.b r i d j hi hj, h.a r i d j hi.le hj, ite_eq_left hi]

theorem backwards (h : Endo L X Y) {r d : Bool} {i j : Nat}
    (hi : i ≤ L r) (hj : j ≤ L d) :
    Y r i d j = if i < j then 0 else Y r (i-j) d 0 := by
  induction j generalizing i with
  | zero => simp
  | succ j ih =>
    cases i with
    | zero => rw [h.top r d j (by omega), ite_eq_left (by omega)]
    | succ i =>
      rw [slide h (r := r) (d := d) (i := i) (j := j) (by omega) (by omega)]
      simpa using ih (i := i) (by omega) (by omega)

theorem bottom (h : Endo L X Y) {r d : Bool} {i j : Nat}
    (hi : i ≤ L r) (gap : L r - i < L d - j) : Y r i d j = 0 := by
  generalize ht : L r - i = t
  induction t generalizing i j with
  | zero =>
    rw [h.a r i d j hi (by omega), ite_eq_right (by omega)]
  | succ t ih =>
    rw [← slide h (r := r) (d := d) (i := i) (j := j) (by omega) (by omega)]
    exact ih (by omega) (by omega) (by omega)

theorem scalar (h : Endo L X Y) (hp : 0 < L false) (hlt : L true < L false)
    (r : Bool) (i : Nat) (d : Bool) (j : Nat) (hi : i ≤ L r) (hj : j ≤ L d) :
    Y r i d j = if r = d ∧ i = j then X false 0 false 0 else 0 := by
  have hc (s : Bool) (k : Nat) (hk : k ≤ L s) :
      Y s k true 0 = if s = true ∧ k = 0 then X false 0 false 0 else 0 := by
    simpa using h.c s k false 0 hk hp
  by_cases hij : i < j
  · rw [backwards h hi hj, ite_eq_left hij, ite_eq_right (by omega)]
  cases d with
  | true =>
    rw [backwards h hi hj, ite_eq_right hij, hc r (i-j) (by omega)]
    have he : i-j = 0 ↔ i = j := by omega
    simp only [he]
  | false =>
    cases r with
    | true =>
      rw [bottom h (d := false) (j := j) hi (by omega), ite_eq_right (by simp)]
    | false =>
      by_cases e : i = j
      · subst j
        rw [backwards h hi hj, ite_eq_right (by omega), Nat.sub_self, h.a false 0 false 0 (Nat.zero_le _) hp, ite_eq_left hp, ite_eq_left ⟨rfl, rfl⟩]
      · rw [bottom h (d := false) (j := j) hi (by omega), ite_eq_right (by omega)]

theorem brick_of_gt (K : Type) [Zero K] (hlt : L true < L false) : Brick K L := by
  intro X Y h
  have hy := scalar h (by omega) hlt
  refine ⟨X false 0 false 0, ?_, hy⟩
  intro r i d j hi hj
  have ha := h.a r i d j hi.le hj
  rw [ite_eq_left hi] at ha
  exact ha.symm.trans (hy r i d j hi.le hj.le)

/-- The index-preserving inclusion from chain A to B, zero elsewhere. -/
def inclusion (u : K) : Mat K := fun r i d j =>
  if r = true ∧ d = false ∧ i = j then u else 0

theorem inclusion_endo (u : K) (hle : L false ≤ L true) :
    Endo L (inclusion u) (inclusion u) := by
  constructor
  · intro r i d j _ hj
    by_cases h : i < L r
    · rw [ite_eq_left h]
    rw [ite_eq_right h]
    unfold inclusion
    apply ite_eq_right
    rintro ⟨rfl, rfl, rfl⟩
    omega
  · intro r d j _
    simp [inclusion]
  · intro r i d j _ _
    simp [inclusion]
  · intro r i d j _ _
    simp [inclusion]

theorem brick_iff {u : K} (hu : u ≠ 0) :
    Brick K L ↔ L true < L false := by
  refine ⟨?_, brick_of_gt K⟩
  intro hb
  by_contra h
  obtain ⟨k, _, hy⟩ := hb _ _ (inclusion_endo u (le_of_not_gt h))
  have he := hy true 0 false 0 (Nat.zero_le _) (Nat.zero_le _)
  exact hu (by simpa [inclusion] using he)

#print axioms brick_iff

/-- Ranked symbols used in this family, in Sengupta's notation. The source
vertex is S, the target is T. Order a before c. 'tip' is [T], 'a' and 'b'
are [S;a], [S;b], 'ia' and 'ib' are [T;a⁻¹], [T;b⁻¹], and 'joinAC'
is [S;a,c]. Each constructor takes exactly its rank in children. -/
inductive Tree where
  | tip : Tree
  | a : Tree → Tree
  | b : Tree → Tree
  | ia : Tree → Tree
  | ib : Tree → Tree
  | joinAC : Tree → Tree → Tree

/-- The subtree at T(B,0) for a chain of length n. -/
def right : Nat → Tree
  | 0 => .tip
  | n+1 => .ia (.b (right n))

/-- Start at T(A,m+1), walk backwards along A and plug t into the c slot
of S(A,0). Its a child is the leaf T(A,0). -/
def left : Nat → Tree → Tree
  | 0, t => .ib (.joinAC .tip t)
  | m+1, t => .ib (.a (left m t))

/-- Positive chain lengths, with m,n counting steps beyond the first. -/
def lengths (m n : Nat) : Bool → Nat
  | false => m+1
  | true => n+1

/-- The ranked encoding rooted at T(A,m+1). -/
def encode (m n : Nat) : Tree := left m (right (n+1))

/-- Bottom-up transitions, restricted to the ranked symbols used here. -/
structure Machine (Q : Type) where
  tip : Q
  a : Q → Q
  b : Q → Q
  ia : Q → Q
  ib : Q → Q
  joinAC : Q → Q → Q
  final : Q → Prop

variable {Q : Type}

/-- Compute the root state from the children. -/
def run (M : Machine Q) : Tree → Q
  | .tip => M.tip
  | .a t => M.a (run M t)
  | .b t => M.b (run M t)
  | .ia t => M.ia (run M t)
  | .ib t => M.ib (run M t)
  | .joinAC t v => M.joinAC (run M t) (run M v)

theorem replace_right (M : Machine Q) {t v : Tree} (h : run M t = run M v)
    (m : Nat) : run M (left m t) = run M (left m v) := by
  induction m with
  | zero => simp only [left, run, h]
  | succ m ih => simp only [left, run, ih]

/-- No finite bottom-up machine even agrees with brickness on this family.
The behaviour on every other input is left unrestricted. -/
theorem no_machine {u : K} (hu : u ≠ 0) [Finite Q] (M : Machine Q) :
    ¬ (∀ m n, M.final (run M (encode m n)) ↔ Brick K (lengths m n)) := by
  intro h
  have cmp (m n : Nat) : M.final (run M (encode m n)) ↔ n < m := by
    rw [h, brick_iff hu]
    simp [lengths]
  obtain ⟨p, q, hpq, he⟩ :=
    Finite.exists_ne_map_eq_of_infinite (fun n : Nat => run M (right (n+1)))
  have same (m : Nat) : p < m ↔ q < m := by
    rw [← cmp m p, ← cmp m q]
    unfold encode
    rw [replace_right M he m]
  have hp := same p
  have hq := same q
  omega

#print axioms no_machine

/-! To identify the ranked trees with the matrices, give each vertex a
coordinate. A direct a keeps the index, a direct b increments it, and
the inverses undo these operations. The c edge joins the two origins.
We check the typing and count every vertex and arrow with multiplicity. -/

/-- Names of vertices and edges in the two chains. Edge ea r i runs from
S(r,i) to T(r,i), edge eb r i from S(r,i) to T(r,i+1), and ec runs
from S(false,0) to T(true,0). -/
inductive Mark where
  | src (r : Bool) (i : Nat)
  | tgt (r : Bool) (i : Nat)
  | ea (r : Bool) (i : Nat)
  | eb (r : Bool) (i : Nat)
  | ec
  deriving DecidableEq

/-- Type-check recursive coordinates, with s true denoting a source.
In particular an inverse b requires a positive index. -/
def aligned : Tree → Bool → Nat → Bool → Prop
  | .tip, _, _, s => s = false
  | .a t, r, i, s => s = true ∧ aligned t r i false
  | .b t, r, i, s => s = true ∧ aligned t r (i+1) false
  | .ia t, r, i, s => s = false ∧ aligned t r i true
  | .ib t, r, i, s => s = false ∧ 0 < i ∧ aligned t r (i-1) true
  | .joinAC t v, r, i, s =>
    s = true ∧ r = false ∧ i = 0 ∧ aligned t r i false ∧ aligned v true 0 false

/-- Contribution of one occurrence to the count of x. -/
def hit (x y : Mark) : Nat := if x = y then 1 else 0

/-- Count a specified vertex or edge label in the coordinated tree,
counting each edge at its parent, including edges traversed in reverse. -/
def visits : Tree → Bool → Nat → Mark → Nat
  | .tip, r, i, x => hit x (.tgt r i)
  | .a t, r, i, x => hit x (.src r i) + hit x (.ea r i) + visits t r i x
  | .b t, r, i, x => hit x (.src r i) + hit x (.eb r i) + visits t r (i+1) x
  | .ia t, r, i, x => hit x (.tgt r i) + hit x (.ea r i) + visits t r i x
  | .ib t, r, i, x => hit x (.tgt r i) + hit x (.eb r (i-1)) + visits t r (i-1) x
  | .joinAC t v, r, i, x =>
    hit x (.src r i) + hit x (.ea r i) + hit x .ec + visits t r i x + visits v true 0 x

/-- The part of B from target i to target i+n, inclusive. -/
def onRight (i n : Nat) : Mark → Nat
  | .src true k | .ea true k | .eb true k => if i ≤ k ∧ k < i+n then 1 else 0
  | .tgt true k => if i ≤ k ∧ k ≤ i+n then 1 else 0
  | _ => 0

/-- Chain A of length m+1, including the bridge to B. -/
def onLeft (m : Nat) : Mark → Nat
  | .src false k | .ea false k | .eb false k => if k < m+1 then 1 else 0
  | .tgt false k => if k ≤ m+1 then 1 else 0
  | .ec => 1
  | _ => 0

theorem right_aligned (n i : Nat) : aligned (right n) true i false := by
  induction n generalizing i with
  | zero => simp [right, aligned]
  | succ n ih => simp [right, aligned, ih]

theorem left_aligned (m : Nat) {t : Tree} (h : aligned t true 0 false) :
    aligned (left m t) false (m+1) false := by
  induction m with
  | zero => simp [left, aligned, h]
  | succ m ih => simp [left, aligned, ih]

theorem right_visits (n i : Nat) (x : Mark) : visits (right n) true i x = onRight i n x := by
  induction n generalizing i with
  | zero =>
    cases x with
    | ec => simp [right, visits, hit, onRight]
    | src r k | ea r k | eb r k => cases r <;> simp [right, visits, hit, onRight]
    | tgt r k =>
      cases r <;> simp [right, visits, hit, onRight]
      split_ifs <;> omega
  | succ n ih =>
    simp only [right, visits, ih]
    cases x with
    | ec => simp [hit, onRight]
    | src r k | tgt r k | ea r k | eb r k =>
      cases r <;> simp [hit, onRight]
      split_ifs <;> omega

theorem left_visits (m : Nat) (t : Tree) (x : Mark) :
    visits (left m t) false (m+1) x = onLeft m x + visits t true 0 x := by
  induction m with
  | zero =>
    cases x with
    | ec => simp [left, visits, hit, onLeft]
    | src r k | ea r k | eb r k => cases r <;> simp [left, visits, hit, onLeft]
    | tgt r k =>
      cases r <;> simp [left, visits, hit, onLeft]
      split_ifs <;> omega
  | succ m ih =>
    simp only [left, visits, Nat.add_sub_cancel, ih]
    cases x with
    | ec => simp [hit, onLeft]
    | src r k | tgt r k | ea r k | eb r k =>
      cases r <;> simp [hit, onLeft]
      split_ifs <;> omega

/-- One copy of each basis element and each edge of each matching,
and no other vertices or arrows. -/
def expected (L : Bool → Nat) : Mark → Nat
  | .src r k | .ea r k | .eb r k => if k < L r then 1 else 0
  | .tgt r k => if k ≤ L r then 1 else 0
  | .ec => 1

/-- A ranked tree admits coordinates respecting all typed arrows and
visits every prescribed vertex and edge precisely once. -/
def Realizes (t : Tree) (L : Bool → Nat) : Prop :=
  ∃ r i s, aligned t r i s ∧ ∀ x, visits t r i x = expected L x

theorem realizes_encode (m n : Nat) : Realizes (encode m n) (lengths m n) := by
  refine ⟨false, m+1, false, left_aligned m (right_aligned (n+1) 0), ?_⟩
  intro x
  rw [encode, left_visits, right_visits]
  cases x with
  | ec => rfl
  | src r k | tgt r k | ea r k | eb r k => cases r <;> simp [onLeft, onRight, expected, lengths] <;> rfl

/-- Negative answer on the concrete three-arrow quiver. No finite machine
can test scalar endomorphisms even on trees verified to realize these
labelled matchings. Every recognizer for the full language would do so. -/
theorem not_regular {u : K} (hu : u ≠ 0) [Finite Q] (M : Machine Q) :
    ¬ (∀ t (L : Bool → Nat), (∀ r, 0 < L r) → Realizes t L →
        (M.final (run M t) ↔ Brick K L)) := by
  intro h
  apply no_machine hu M
  intro m n
  exact h _ _ (by intro r; cases r <;> simp [lengths]) (realizes_encode m n)

#print axioms realizes_encode
#print axioms not_regular

/-! The entrywise criterion agrees with ordinary finite matrix
multiplication over an arbitrary field. -/

section Matrices
variable {F : Type} [Field F]

/-- Finite basis indexed by chain and position in the chain. -/
abbrev BasisIdx (D : Bool → Nat) := (r : Bool) × Fin (D r)

/-- Target block sizes. -/
def targets (D : Bool → Nat) (r : Bool) := D r + 1

/-- Keep just the rectangular array of actual entries. -/
def restrict (R C : Bool → Nat) (Z : Mat F) : Matrix (BasisIdx R) (BasisIdx C) F :=
  Matrix.of fun i j => Z i.1 i.2 j.1 j.2

/-- Extend a square matrix by zeros to unrestricted indices. -/
def pad (D : Bool → Nat) (Z : Matrix (BasisIdx D) (BasisIdx D) F) : Mat F :=
  fun r i d j => if hi : i < D r then
    if hj : j < D d then Z ⟨r, i, hi⟩ ⟨d, j, hj⟩ else 0 else 0

theorem restrict_pad (D : Bool → Nat) (Z : Matrix (BasisIdx D) (BasisIdx D) F) :
    restrict D D (pad D Z) = Z := by
  ext ⟨r, i, hi⟩ ⟨d, j, hj⟩
  simp [restrict, pad]

/-- Entry of a matrix product, summing over the two finite blocks. -/
def entry (D : Bool → Nat) (U V : Mat F) (r : Bool) (i : Nat) (d : Bool) (j : Nat) :=
  ∑ s : Bool, ∑ k ∈ Finset.range (D s), U r i s k * V s k d j

theorem product_entry (R D C : Bool → Nat) (U V : Mat F)
    (r : Bool) (i : Nat) (d : Bool) (j : Nat) (hi : i < R r) (hj : j < C d) :
    (restrict R D U * restrict D C V) ⟨r,i,hi⟩ ⟨d,j,hj⟩ = entry D U V r i d j := by
  rw [Matrix.mul_apply, Fintype.sum_sigma]
  exact Finset.sum_congr rfl (fun s _ =>
    Fin.sum_univ_eq_sum_range (fun k => U r i s k * V s k d j) (D s))

/-- Arrow a sends each source basis vector to the corresponding target. -/
def arA (F : Type) [Field F] : Mat F := fun r i d j =>
  if r = d then (if i = j then 1 else 0) else 0

/-- Arrow b shifts each source basis vector up one position. -/
def arB (F : Type) [Field F] : Mat F := fun r i d j =>
  if r = d then (if i = j+1 then 1 else 0) else 0

/-- Arrow c has a single nonzero entry, carrying S(A,0) to T(B,0). -/
def arC (F : Type) [Field F] : Mat F := fun r i d j =>
  if r = true ∧ i = 0 ∧ d = false ∧ j = 0 then 1 else 0

variable (U V : Mat F) (r : Bool) (i : Nat) (d : Bool) (j : Nat)

theorem leftA (hj : j < L d) :
    entry (targets L) V (arA F) r i d j = V r i d j := by
  have hj' : j < L d + 1 := by omega
  simp [entry, targets, arA, mul_ite, hj']

theorem rightA (L : Bool → Nat) :
    entry L (arA F) U r i d j = if i < L r then U r i d j else 0 := by
  simp [entry, arA, ite_mul]

theorem leftB (hj : j < L d) :
    entry (targets L) V (arB F) r i d j = V r i d (j+1) := by
  simp [entry, targets, arB, mul_ite, hj]

theorem rightB (L : Bool → Nat) :
    entry L (arB F) U r (i+1) d j = if i < L r then U r i d j else 0 := by
  simp [entry, arB, ite_mul]

theorem leftC (L : Bool → Nat) :
    entry (targets L) V (arC F) r i d j = if d = false ∧ j = 0 then V r i true 0 else 0 := by
  by_cases h : d = false ∧ j = 0 <;> simp [entry, targets, arC, h, mul_ite, ite_and]

theorem rightC (hp : 0 < L false) :
    entry L (arC F) U r i d j = if r = true ∧ i = 0 then U false 0 d j else 0 := by
  by_cases h : r = true ∧ i = 0
  · obtain ⟨rfl,rfl⟩ := h
    simp [entry, arC, ite_mul, ite_and, hp]
  · have hn (s : Bool) (k : Nat) : ¬(r = true ∧ i = 0 ∧ s = false ∧ k = 0) := by tauto
    simp [entry, arC, h, hn]

theorem rightB_zero (L : Bool → Nat) : entry L (arB F) U r 0 d j = 0 := by
  simp [entry, arB]

/-- Ordinary matrix intertwiners of the three-arrow quiver representation. -/
def Intertwines (L : Bool → Nat) (X : Matrix (BasisIdx L) (BasisIdx L) F)
    (Y : Matrix (BasisIdx (targets L)) (BasisIdx (targets L)) F) : Prop :=
  Y * restrict (targets L) L (arA F) = restrict (targets L) L (arA F) * X ∧
  Y * restrict (targets L) L (arB F) = restrict (targets L) L (arB F) * X ∧
  Y * restrict (targets L) L (arC F) = restrict (targets L) L (arC F) * X

theorem commute_iff (L : Bool → Nat) (W : Mat F) :
    restrict (targets L) (targets L) V * restrict (targets L) L W =
      restrict (targets L) L W * restrict L L U ↔
    ∀ r i d j, i ≤ L r → j < L d →
      entry (targets L) V W r i d j = entry L W U r i d j := by
  constructor
  · intro h r i d j hi hj
    have ht : i < targets L r := Nat.lt_succ_of_le hi
    rw [← product_entry (targets L) (targets L) L V W r i d j ht hj, h,
        product_entry]
  · intro h
    ext ⟨r,i,hi⟩ ⟨d,j,hj⟩
    rw [product_entry, product_entry]
    exact h r i d j (Nat.le_of_lt_succ hi) hj

theorem endo_iff (hp : 0 < L false) :
    Intertwines L (restrict L L U) (restrict (targets L) (targets L) V) ↔ Endo L U V := by
  simp only [Intertwines, commute_iff]
  constructor
  · rintro ⟨ha, hb, hc⟩
    constructor
    · intro r i d j hi hj
      simpa only [leftA V r i d j hj, rightA] using ha r i d j hi hj
    · intro r d j hj
      simpa only [leftB V r 0 d j hj, rightB_zero] using hb r 0 d j (Nat.zero_le _) hj
    · intro r i d j hi hj
      simpa only [leftB V r (i+1) d j hj, rightB, ite_eq_left hi] using hb r (i+1) d j hi hj
    · intro r i d j hi hj
      simpa only [leftC, rightC U r i d j hp] using hc r i d j hi hj
  · intro h
    refine ⟨?_, ?_, ?_⟩
    · intro r i d j hi hj
      rw [leftA V r i d j hj, rightA]
      exact h.a r i d j hi hj
    · intro r i d j hi hj
      rw [leftB V r i d j hj]
      cases i with
      | zero =>
        rw [rightB_zero]
        exact h.top r d j hj
      | succ i =>
        have hi' : i < L r := hi
        rw [rightB, ite_eq_left hi']
        exact h.b r i d j hi' hj
    · intro r i d j hi hj
      rw [leftC, rightC U r i d j hp]
      exact h.c r i d j hi hj

theorem scalar_iff (L : Bool → Nat) (k : F) :
    restrict L L U = k • (1 : Matrix (BasisIdx L) (BasisIdx L) F) ↔
      ∀ r i d j, i < L r → j < L d →
        U r i d j = if r = d ∧ i = j then k else 0 := by
  have aux (r : Bool) (i : Nat) (d : Bool) (j : Nat) (hi : i < L r) (hj : j < L d) :
      (⟨r,i,hi⟩ : BasisIdx L) = ⟨d,j,hj⟩ ↔ r = d ∧ i = j := by
    constructor
    · intro h
      exact ⟨congrArg Sigma.fst h, congrArg (fun z : BasisIdx L => z.2.val) h⟩
    · rintro ⟨rfl,rfl⟩
      rfl
  constructor
  · intro h r i d j hi hj
    have he := congrArg (fun Z : Matrix (BasisIdx L) (BasisIdx L) F =>
      Z ⟨r,i,hi⟩ ⟨d,j,hj⟩) h
    simpa only [restrict, Matrix.of_apply, Matrix.smul_apply, Matrix.one_apply, aux,
      smul_eq_mul, mul_ite, mul_one, mul_zero] using he
  · intro h
    ext ⟨r,i,hi⟩ ⟨d,j,hj⟩
    simpa only [restrict, Matrix.of_apply, Matrix.smul_apply, Matrix.one_apply, aux,
      smul_eq_mul, mul_ite, mul_one, mul_zero] using h r i d j hi hj

/-- Brickness over F, quantified over all actual pairs of square matrices
at the two vertices. Their common scalar is an element of F. -/
def MatrixBrick (F : Type) [Field F] (L : Bool → Nat) : Prop :=
  ∀ X Y, Intertwines (F := F) L X Y → ∃ k : F, X = k • 1 ∧ Y = k • 1

theorem matrix_iff (F : Type) [Field F] (hp : 0 < L false) :
    MatrixBrick F L ↔ Brick F L := by
  constructor
  · intro h X Y hc
    obtain ⟨k, hx, hy⟩ := h _ _ ((endo_iff X Y hp).mpr hc)
    exact ⟨k, (scalar_iff X L k).mp hx, fun r i d j hi hj =>
      (scalar_iff Y (targets L) k).mp hy r i d j (Nat.lt_succ_of_le hi) (Nat.lt_succ_of_le hj)⟩
  · intro h X Y hc
    have he : Endo L (pad L X) (pad (targets L) Y) := by
      apply (endo_iff _ _ hp).mp
      rw [restrict_pad, restrict_pad]
      exact hc
    obtain ⟨k, hx, hy⟩ := h _ _ he
    refine ⟨k, ?_, ?_⟩
    · simpa only [restrict_pad] using (scalar_iff _ L k).mpr hx
    · have ht := (scalar_iff (pad (targets L) Y) (targets L) k).mpr
        (fun r i d j hi hj => hy r i d j (Nat.le_of_lt_succ hi) (Nat.le_of_lt_succ hj))
      rwa [restrict_pad] at ht

end Matrices

/-! Full ranked alphabet for the three-arrow quiver S ⇉ T (arrows a,b,c).
The Boolean type is true at S and false at T. At S an arrow is direct,
at T inverse. Both local orders are a < b < c. A rank-two symbol stores
the missing arrow, so the other two always occur in increasing order.
As there is no path of length two, the zero ideal is admissible and
there are no relation checks. -/

/-- The three parallel arrows. -/
inductive Arrow where
  | a | b | c
  deriving DecidableEq

/-- All ranked trees on this quiver, including trees failing compatibility. -/
inductive Ranked where
  | zero (s : Bool)
  | one (s : Bool) (label : Arrow) (child : Ranked)
  | two (s : Bool) (missing : Arrow) (first second : Ranked)
  | three (s : Bool) (first second third : Ranked)

/-- Lower child label in the pair omitting e. -/
def lower : Arrow → Arrow
  | .a => .b
  | _ => .a

/-- Higher child label in the pair omitting e. -/
def upper : Arrow → Arrow
  | .c => .b
  | _ => .c

/-- Check the expected type and forbid reusing the incoming label.
Child labels are already distinct and sorted by the ranked syntax. -/
def valid : Ranked → Bool → Option Arrow → Prop
  | .zero s, v, _ => s = v
  | .one s e t, v, p => s = v ∧ p ≠ some e ∧ valid t (!s) (some e)
  | .two s e t w, v, p => s = v ∧ (p = none ∨ p = some e) ∧
    valid t (!s) (some (lower e)) ∧ valid w (!s) (some (upper e))
  | .three s t w z, v, p => s = v ∧ p = none ∧ valid t (!s) (some .a) ∧
    valid w (!s) (some .b) ∧ valid z (!s) (some .c)

/-- At the root there is no parent edge and either vertex type is allowed. -/
def Admissible (t : Ranked) : Prop := ∃ s, valid t s none

/-- Include the six ranked symbols used by the witness trees. -/
def expand : Tree → Ranked
  | .tip => .zero false
  | .a t => .one true .a (expand t)
  | .b t => .one true .b (expand t)
  | .ia t => .one false .a (expand t)
  | .ib t => .one false .b (expand t)
  | .joinAC t w => .two true .b (expand t) (expand w)

theorem valid_right (n : Nat) (p : Option Arrow) (hp : p ≠ some .a) :
    valid (expand (right n)) false p := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih =>
    exact ⟨rfl, hp, rfl, by decide, ih (some .b) (by decide)⟩

theorem valid_left (m n : Nat) (p : Option Arrow) (hp : p ≠ some .b) :
    valid (expand (left m (right n))) false p := by
  induction m generalizing p with
  | zero =>
    exact ⟨rfl, hp, rfl, Or.inr rfl, rfl, valid_right n (some .c) (by decide)⟩
  | succ m ih =>
    exact ⟨rfl, hp, rfl, by decide, ih (some .a) (by decide)⟩

theorem admissible_encode (m n : Nat) : Admissible (expand (encode m n)) :=
  ⟨false, valid_left m (n+1) none (by decide)⟩

/-- Arbitrary deterministic bottom-up transitions on the full alphabet. -/
structure Automaton (Q : Type) where
  zero : Bool → Q
  one : Bool → Arrow → Q → Q
  two : Bool → Arrow → Q → Q → Q
  three : Bool → Q → Q → Q → Q
  final : Q → Prop

/-- Bottom-up evaluation on the full alphabet. -/
def evaluate (M : Automaton Q) : Ranked → Q
  | .zero s => M.zero s
  | .one s e t => M.one s e (evaluate M t)
  | .two s e t w => M.two s e (evaluate M t) (evaluate M w)
  | .three s t w z => M.three s (evaluate M t) (evaluate M w) (evaluate M z)

/-- Regularity via the deterministic finite bottom-up definition in Section 3. -/
def Regular (language : Ranked → Prop) : Prop :=
  ∃ (Q : Type) (_ : Finite Q) (M : Automaton Q),
    ∀ t, M.final (evaluate M t) ↔ language t

/-- Read only the transitions used in the two-chain construction. -/
def submachine (M : Automaton Q) : Machine Q where
  tip := M.zero false
  a := M.one true .a
  b := M.one true .b
  ia := M.one false .a
  ib := M.one false .b
  joinAC := M.two true .b
  final := M.final

theorem evaluate_expand (M : Automaton Q) (t : Tree) :
    evaluate M (expand t) = run (submachine M) t := by
  induction t <;> simp_all [expand, evaluate, run, submachine]

/-- Exact brick criterion for the two-chain modules over any field. -/
theorem matrix_brick_iff (F : Type) [Field F] (m n : Nat) :
    MatrixBrick F (lengths m n) ↔ n < m := by
  rw [matrix_iff F (by simp [lengths]), brick_iff (one_ne_zero : (1 : F) ≠ 0)]
  simp [lengths]

/-- Sengupta Question 6.1, counterexample. Even a language required to
agree with the matrix brick test only on the admissible trees realizing
the specified three matchings cannot be regular. It can behave arbitrarily
on all other trees. In particular no automaton can recognize all bricks. -/
theorem tree_brick_obstruction (F : Type) [Field F] (language : Ranked → Prop)
    (agree : ∀ t (D : Bool → Nat), Admissible (expand t) → (∀ r, 0 < D r) →
      Realizes t D → (language (expand t) ↔ MatrixBrick F D)) :
    ¬ Regular language := by
  rintro ⟨Q, inst, M, h⟩
  apply no_machine (one_ne_zero : (1 : F) ≠ 0) (submachine M)
  intro m n
  have hp : ∀ r, 0 < lengths m n r := by intro r; cases r <;> simp [lengths]
  change M.final (run (submachine M) (encode m n)) ↔ _
  rw [← evaluate_expand, h,
    agree _ _ (admissible_encode m n) hp (realizes_encode m n), matrix_iff F (hp false)]

#print axioms admissible_encode
#print axioms matrix_iff
#print axioms matrix_brick_iff
#print axioms tree_brick_obstruction

/-- Unconditional witness form. For each finite automaton there are
positive chain sizes giving an admissible ranked tree on which its
answer disagrees with the actual matrix criterion for brickness. -/
theorem counterexample (F : Type) [Field F] [Finite Q] (M : Automaton Q) :
    ∃ m n : Nat, Admissible (expand (encode m n)) ∧
      Realizes (encode m n) (lengths m n) ∧
      ¬ (M.final (evaluate M (expand (encode m n))) ↔ MatrixBrick F (lengths m n)) := by
  by_contra h
  apply no_machine (one_ne_zero : (1 : F) ≠ 0) (submachine M)
  intro m n
  have hp : 0 < lengths m n false := Nat.succ_pos _
  change M.final (run (submachine M) (encode m n)) ↔ _
  rw [← evaluate_expand, ← matrix_iff F hp]
  exact Classical.byContradiction (fun hn =>
    h ⟨m, n, admissible_encode m n, realizes_encode m n, hn⟩)

#print axioms counterexample

/-! A direct formulation using incidence matrices read from the labelled
tree. The certificate for a numbering only constrains the vertices.
Edge multiplicities are obtained by traversing the input, separately
from that certificate. -/

/-- A consistent coordinate assignment bijectively numbers all source
and target vertices. There are no conditions here on the edge counts. -/
def Numbering (t : Tree) (D : Bool → Nat) (r : Bool) (i : Nat) (s : Bool) : Prop :=
  aligned t r i s ∧
  (∀ d j, visits t r i (.src d j) = if j < D d then 1 else 0) ∧
  (∀ d j, visits t r i (.tgt d j) = if j ≤ D d then 1 else 0)

section Incidence
variable {F : Type} [Field F]

/-- Read each arrow matrix from the edge counts. Rows name targets,
columns name sources. Coordinates in an aligned labelling determine
the endpoints of each mark, including the unique possible c edge. -/
def incidence (F : Type) [Field F] (D : Bool → Nat) (count : Mark → Nat)
    (e : Arrow) : Matrix (BasisIdx (targets D)) (BasisIdx D) F :=
  Matrix.of fun y x =>
    match e with
    | .a => if y.1 = x.1 ∧ y.2.val = x.2.val then (count (.ea x.1 x.2.val) : F) else 0
    | .b => if y.1 = x.1 ∧ y.2.val = x.2.val + 1 then (count (.eb x.1 x.2.val) : F) else 0
    | .c => if y.1 = true ∧ y.2.val = 0 ∧ x.1 = false ∧ x.2.val = 0 then (count .ec : F) else 0

/-- The scalar endomorphism test on the incidence matrices obtained by
walking the tree, with root coordinate (r,i) and basis sizes given by D. -/
def IsBrick (F : Type) [Field F] (t : Tree) (D : Bool → Nat) (r : Bool) (i : Nat) : Prop :=
  ∀ (X : Matrix (BasisIdx D) (BasisIdx D) F)
    (Y : Matrix (BasisIdx (targets D)) (BasisIdx (targets D)) F),
    (∀ e, Y * incidence F D (visits t r i) e = incidence F D (visits t r i) e * X) →
    ∃ k : F, X = k • 1 ∧ Y = k • 1

theorem read_a (D : Bool → Nat) :
    incidence F D (expected D) .a = restrict (targets D) D (arA F) := by
  ext ⟨r,i,hi⟩ ⟨d,j,hj⟩
  simp [incidence, expected, restrict, arA, ite_and]

theorem read_b (D : Bool → Nat) :
    incidence F D (expected D) .b = restrict (targets D) D (arB F) := by
  ext ⟨r,i,hi⟩ ⟨d,j,hj⟩
  simp [incidence, expected, restrict, arB, ite_and]

theorem read_c (D : Bool → Nat) :
    incidence F D (expected D) .c = restrict (targets D) D (arC F) := by
  ext ⟨r,i,hi⟩ ⟨d,j,hj⟩
  simp [incidence, expected, restrict, arC]

theorem read_brick (F : Type) [Field F] {t : Tree} {D : Bool → Nat} {r : Bool} {i : Nat}
    (hcount : ∀ x, visits t r i x = expected D x) :
    IsBrick F t D r i ↔ MatrixBrick F D := by
  unfold IsBrick MatrixBrick Intertwines
  rw [funext hcount]
  constructor
  · intro h X Y ha
    apply h X Y
    intro e
    cases e with
    | a => rw [read_a]; exact ha.1
    | b => rw [read_b]; exact ha.2.1
    | c => rw [read_c]; exact ha.2.2
  · intro h X Y ha
    apply h X Y
    exact ⟨by simpa only [read_a] using ha .a,
      by simpa only [read_b] using ha .b,
      by simpa only [read_c] using ha .c⟩

/-- Every finite automaton fails on an admissible input with an explicit
basis numbering. The decision it gets wrong is the common-scalar test
on the three incidence matrices computed from that very input. -/
theorem sengupta_question_6_1 (F : Type) [Field F] [Finite Q] (M : Automaton Q) :
    ∃ (t : Tree) (D : Bool → Nat) (r : Bool) (i : Nat) (s : Bool),
      Admissible (expand t) ∧ Numbering t D r i s ∧
      ¬ (M.final (evaluate M (expand t)) ↔ IsBrick F t D r i) := by
  obtain ⟨m, n, had, ⟨r, i, s, hal, hcount⟩, hbad⟩ := counterexample F M
  refine ⟨encode m n, lengths m n, r, i, s, had,
    ⟨hal, fun d j => hcount (.src d j), fun d j => hcount (.tgt d j)⟩, ?_⟩
  rwa [read_brick F hcount]

end Incidence

#print axioms read_brick
#print axioms sengupta_question_6_1

end N1P20
