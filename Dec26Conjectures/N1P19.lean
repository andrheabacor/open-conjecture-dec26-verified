import Mathlib.Algebra.Group.Defs
import Mathlib.Data.List.Nodup
import Mathlib.Data.Fintype.EquivFin

/-!
# Four distinct subindices

M. H. Hooshmand, arXiv:2604.08724v1, Section 1.4, Problems and questions III(c).
The finite example is a six-element subset of a semidirect product of order 32.
The infinite example takes all integer fibres over that subset. The same search
certifies both because disjointness depends only on the first coordinate.
The headline statements use inclusion maximality for the unique-product
condition, via Direct, MaxDirect, Subindices and Four.
-/

namespace N1P19

/-- The group has coordinates (i,e) encoded by i + 16 e. -/
abbrev G := Fin 32

/-- Multiplication in the semidirect product of C16 by C2 acting by 9. -/
def mul (a b : G) : G :=
  ⟨(a.val + (if a.val < 16 then 1 else 9) * b.val) % 16 +
    16 * ((a.val / 16 + b.val / 16) % 2), by omega⟩

/-- Inverse in the same coordinates. -/
def inv (a : G) : G :=
  ⟨((16 - a.val % 16) * (if a.val < 16 then 1 else 9)) % 16 +
    16 * (a.val / 16), by omega⟩

/-- An explicit list of all group elements. -/
def elems : List G := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31]

theorem covers : ∀ x : G, x ∈ elems := by decide +kernel

-- Split the kernel check of associativity by its first argument to bound memory.
private theorem a0 : ∀ y z : G, mul (mul 0 y) z = mul 0 (mul y z) := by decide +kernel
private theorem a1 : ∀ y z : G, mul (mul 1 y) z = mul 1 (mul y z) := by decide +kernel
private theorem a2 : ∀ y z : G, mul (mul 2 y) z = mul 2 (mul y z) := by decide +kernel
private theorem a3 : ∀ y z : G, mul (mul 3 y) z = mul 3 (mul y z) := by decide +kernel
private theorem a4 : ∀ y z : G, mul (mul 4 y) z = mul 4 (mul y z) := by decide +kernel
private theorem a5 : ∀ y z : G, mul (mul 5 y) z = mul 5 (mul y z) := by decide +kernel
private theorem a6 : ∀ y z : G, mul (mul 6 y) z = mul 6 (mul y z) := by decide +kernel
private theorem a7 : ∀ y z : G, mul (mul 7 y) z = mul 7 (mul y z) := by decide +kernel
private theorem a8 : ∀ y z : G, mul (mul 8 y) z = mul 8 (mul y z) := by decide +kernel
private theorem a9 : ∀ y z : G, mul (mul 9 y) z = mul 9 (mul y z) := by decide +kernel
private theorem a10 : ∀ y z : G, mul (mul 10 y) z = mul 10 (mul y z) := by decide +kernel
private theorem a11 : ∀ y z : G, mul (mul 11 y) z = mul 11 (mul y z) := by decide +kernel
private theorem a12 : ∀ y z : G, mul (mul 12 y) z = mul 12 (mul y z) := by decide +kernel
private theorem a13 : ∀ y z : G, mul (mul 13 y) z = mul 13 (mul y z) := by decide +kernel
private theorem a14 : ∀ y z : G, mul (mul 14 y) z = mul 14 (mul y z) := by decide +kernel
private theorem a15 : ∀ y z : G, mul (mul 15 y) z = mul 15 (mul y z) := by decide +kernel
private theorem a16 : ∀ y z : G, mul (mul 16 y) z = mul 16 (mul y z) := by decide +kernel
private theorem a17 : ∀ y z : G, mul (mul 17 y) z = mul 17 (mul y z) := by decide +kernel
private theorem a18 : ∀ y z : G, mul (mul 18 y) z = mul 18 (mul y z) := by decide +kernel
private theorem a19 : ∀ y z : G, mul (mul 19 y) z = mul 19 (mul y z) := by decide +kernel
private theorem a20 : ∀ y z : G, mul (mul 20 y) z = mul 20 (mul y z) := by decide +kernel
private theorem a21 : ∀ y z : G, mul (mul 21 y) z = mul 21 (mul y z) := by decide +kernel
private theorem a22 : ∀ y z : G, mul (mul 22 y) z = mul 22 (mul y z) := by decide +kernel
private theorem a23 : ∀ y z : G, mul (mul 23 y) z = mul 23 (mul y z) := by decide +kernel
private theorem a24 : ∀ y z : G, mul (mul 24 y) z = mul 24 (mul y z) := by decide +kernel
private theorem a25 : ∀ y z : G, mul (mul 25 y) z = mul 25 (mul y z) := by decide +kernel
private theorem a26 : ∀ y z : G, mul (mul 26 y) z = mul 26 (mul y z) := by decide +kernel
private theorem a27 : ∀ y z : G, mul (mul 27 y) z = mul 27 (mul y z) := by decide +kernel
private theorem a28 : ∀ y z : G, mul (mul 28 y) z = mul 28 (mul y z) := by decide +kernel
private theorem a29 : ∀ y z : G, mul (mul 29 y) z = mul 29 (mul y z) := by decide +kernel
private theorem a30 : ∀ y z : G, mul (mul 30 y) z = mul 30 (mul y z) := by decide +kernel
private theorem a31 : ∀ y z : G, mul (mul 31 y) z = mul 31 (mul y z) := by decide +kernel
private theorem assoc : ∀ x y z : G, mul (mul x y) z = mul x (mul y z) := by
  intro x
  have mem := covers x
  simp only [elems, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact a0
  · exact a1
  · exact a2
  · exact a3
  · exact a4
  · exact a5
  · exact a6
  · exact a7
  · exact a8
  · exact a9
  · exact a10
  · exact a11
  · exact a12
  · exact a13
  · exact a14
  · exact a15
  · exact a16
  · exact a17
  · exact a18
  · exact a19
  · exact a20
  · exact a21
  · exact a22
  · exact a23
  · exact a24
  · exact a25
  · exact a26
  · exact a27
  · exact a28
  · exact a29
  · exact a30
  · exact a31

private abbrev makeGroup {α : Type} (op : α → α → α) (e : α) (i : α → α)
    (a : ∀ x y z, op (op x y) z = op x (op y z))
    (l : ∀ x, op e x = x) (r : ∀ x, op x e = x)
    (c : ∀ x, op (i x) x = e) : Group α where
  mul := op
  one := e
  inv := i
  mul_assoc := a
  one_mul := l
  mul_one := r
  inv_mul_cancel := c

/-- Our explicit order-32 group, with identity encoded by zero. -/
abbrev grp : Group G :=
  makeGroup mul 0 inv assoc (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- Direct product with the additive integers. -/
abbrev big : Group (G × ℤ) :=
  makeGroup (fun x y => (mul x.1 y.1, x.2 + y.2)) (0, 0) (fun x => (inv x.1, -x.2))
    (fun x y z => Prod.ext (assoc x.1 y.1 z.1) (Int.add_assoc ..))
    (fun x => Prod.ext (grp.one_mul x.1) (Int.zero_add _))
    (fun x => Prod.ext (grp.mul_one x.1) (Int.add_zero _))
    (fun x => Prod.ext (grp.inv_mul_cancel x.1) (by change -x.2 + x.2 = (0 : ℤ); omega))

/-- The six chosen elements, without repetitions. -/
def A : List G := [0, 31, 5, 30, 20, 6]

/-- True for disjoint translates A x and A y when right is true, x A and y A otherwise. -/
def dis (right : Bool) (x y : G) : Bool :=
  let m := if right then mul else fun a b => mul b a
  A.all fun a => A.all fun b => m a x != m b y


/-- Search all disjoint families. Candidates p and earlier omissions s are
exactly those still disjoint from every selected translate. -/
def scan (r : G → G → Bool) (lo hi : Nat) : Nat → Nat → List G → List G → Bool
  | 0, _, _, _ => false
  | _+1, d, [], s => !s.isEmpty || (decide (lo ≤ d) && decide (d ≤ hi))
  | k+1, d, x::p, s =>
    scan r lo hi k d p (x::s) &&
    scan r lo hi k (d+1) (p.filter fun y => r y x) (s.filter fun y => r y x)

/-- No repetitions and every two different translates in the family are disjoint. -/
def Pack {α : Type} (r : α → α → Prop) (b : List α) : Prop :=
  b.Nodup ∧ ∀ x ∈ b, ∀ y ∈ b, x ≠ y → r x y

/-- A packing is maximal exactly when no further translate is disjoint from all its members. -/
def MaxPack {α : Type} (r : α → α → Prop) (b : List α) : Prop :=
  Pack r b ∧ ∀ x, ¬ ∀ y ∈ b, r x y

private theorem scan_sound (r : G → G → Bool) (lo hi k d : Nat) (p s b : List G)
    (h : scan r lo hi k d p s = true)
    (hb : Pack (fun x y => r x y = true) b)
    (hp : ∀ y ∈ b, y ∈ p)
    (hm : ∀ y, y ∈ p ∨ y ∈ s → ¬ ∀ z ∈ b, r y z = true) :
    lo ≤ d + b.length ∧ d + b.length ≤ hi := by
  induction k generalizing d p s b with
  | zero => simp [scan] at h
  | succ k ih =>
    cases p with
    | nil =>
      have he : b = [] := by
        cases b with
        | nil => rfl
        | cons x xs => exact False.elim (List.not_mem_nil (hp x (by simp)))
      subst b
      cases s with
      | nil => simpa [scan] using h
      | cons x xs => exact False.elim (hm x (.inr (by simp)) (by simp))
    | cons x xs =>
      rw [scan, Bool.and_eq_true] at h
      by_cases hx : x ∈ b
      · have h' := ih (d+1) _ _ (b.erase x) h.2
        have he : ∀ y ∈ b.erase x, y ∈ b ∧ y ≠ x := by
          intro y hy
          exact ⟨List.mem_of_mem_erase hy, fun hxy => hb.1.not_mem_erase (hxy ▸ hy)⟩
        have hb' : Pack (fun u v => r u v = true) (b.erase x) :=
          ⟨hb.1.erase _, fun y hy z hz => hb.2 y (he y hy).1 z (he z hz).1⟩
        have hr := h' hb' (by
          intro y hy
          obtain ⟨hyb, hyx⟩ := he y hy
          exact List.mem_filter.mpr ⟨(List.mem_cons.mp (hp y hyb)).resolve_left hyx,
            hb.2 y hyb x hx hyx⟩) (by
          intro y hy hz
          simp only [List.mem_filter] at hy
          apply hm y (by rcases hy with h1 | h2
                         · exact .inl (List.mem_cons_of_mem _ h1.1)
                         · exact .inr h2.1)
          intro z hzb
          by_cases hzx : z = x
          · subst z
            exact hy.elim And.right And.right
          exact hz z ((List.mem_erase_of_ne hzx).mpr hzb))
        have hl := List.length_erase_of_mem hx
        have hn : 0 < b.length := List.length_pos_of_mem hx
        omega
      · apply ih d _ _ b h.1 hb
        · intro y hy
          exact (List.mem_cons.mp (hp y hy)).resolve_left (fun eq => hx (eq ▸ hy))
        · intro y hy
          apply hm y
          simp only [List.mem_cons] at hy ⊢
          grind

private theorem rightScan : scan (dis true) 2 5 33 0 elems [] = true := by decide +kernel

private theorem leftScan : scan (dis false) 3 4 33 0 elems [] = true := by decide +kernel

/-- Disjointness of Ax, Ay on the right, or xA, yA on the left. -/
def Sep {α : Type} (g : Group α) (right : Bool) (a : α → Prop) (x y : α) : Prop :=
  ∀ u, a u → ∀ v, a v →
    (if right then g.mul u x else g.mul x u) ≠ (if right then g.mul v y else g.mul y v)

/-- An arbitrary subset of translating elements gives pairwise disjoint translates
and every translate meets at least one member. This expresses inclusion maximality
for nonempty A, allowing initially even infinite subsets. -/
def Subfactor {α : Type} (r : α → α → Prop) (B : α → Prop) : Prop :=
  (∀ x, B x → ∀ y, B y → x ≠ y → r x y) ∧ ∀ x, ¬ ∀ y, B y → r x y

/-- Both extrema occur. Every maximal family, as an arbitrary subset, has
a repetition-free enumeration of length between the two extrema. -/
def Extrema {α : Type} (r : α → α → Prop) (lo hi : Nat) : Prop :=
  (∃ b : List α, MaxPack r b ∧ b.length = lo) ∧
  (∃ b : List α, MaxPack r b ∧ b.length = hi) ∧
  ∀ B, Subfactor r B → ∃ b : List α, b.Nodup ∧ (∀ x, x ∈ b ↔ B x) ∧
    lo ≤ b.length ∧ b.length ≤ hi

private theorem liftPack {α : Type} (f : α → G) (s : G → α) (hs : ∀ x, f (s x) = x)
    (r : G → G → Bool) (R : α → α → Prop) (hR : ∀ x y, R x y ↔ r (f x) (f y) = true)
    (b : List G) (h : MaxPack (fun x y => r x y = true) b) :
    MaxPack R (b.map s) := by
  refine ⟨⟨h.1.1.map (fun x y e => by simpa only [hs] using congrArg f e), ?_⟩, ?_⟩
  · intro x hx y hy hne
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hx
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hy
    rw [hR, hs, hs]
    exact h.1.2 u hu v hv (fun e => hne (congrArg s e))
  · intro x ha
    apply h.2 (f x)
    intro y hy
    have ht := (hR x (s y)).mp (ha (s y) (List.mem_map.mpr ⟨y, hy, rfl⟩))
    rwa [hs] at ht

private theorem transfer {α : Type} (f : α → G) (s : G → α) (hs : ∀ x, f (s x) = x)
    (r : G → G → Bool) (R : α → α → Prop) (hR : ∀ x y, R x y ↔ r (f x) (f y) = true)
    (irr : ∀ x, r x x = false)
    (lo hi : Nat) (h : scan r lo hi 33 0 elems [] = true)
    (a b : List G) (ha : MaxPack (fun x y => r x y = true) a)
    (hb : MaxPack (fun x y => r x y = true) b) (la : a.length = lo) (lb : b.length = hi) :
    Extrema R lo hi := by
  classical
  refine ⟨⟨_, liftPack f s hs r R hR a ha, by rw [List.length_map, la]⟩,
    ⟨_, liftPack f s hs r R hR b hb, by rw [List.length_map, lb]⟩, ?_⟩
  intro B hB
  let C := fun z => ∃ x, B x ∧ f x = z
  let p := elems.filter fun z => decide (C z)
  have pm (x) : x ∈ p ↔ C x := by simp [p, covers]
  have pn : p.Nodup := List.Nodup.filter _ (show elems.Nodup by decide +kernel)
  have inj : ∀ x, B x → ∀ y, B y → f x = f y → x = y := by
    intro x hx y hy eq
    by_contra ne
    have bad := (hR x y).mp (hB.1 x hx y hy ne)
    rw [eq, irr] at bad
    contradiction
  have pp : Pack (fun x y => r x y = true) p := by
    refine ⟨pn, ?_⟩
    intro x hx y hy ne
    obtain ⟨u, hu, rfl⟩ := (pm x).mp hx
    obtain ⟨v, hv, rfl⟩ := (pm y).mp hy
    exact (hR u v).mp (hB.1 u hu v hv (fun e => ne (congrArg f e)))
  have bounds := scan_sound r lo hi _ _ _ _ p h pp (fun x _ => covers x) (by
    intro y _ hz
    apply hB.2 (s y)
    intro x hx
    rw [hR, hs]
    exact hz (f x) ((pm _).mpr ⟨x,hx,rfl⟩))
  let t := fun z => if H : C z then Classical.choose H else s z
  have ht (z) (hz : z ∈ p) : B (t z) ∧ f (t z) = z := by
    have hc := (pm z).mp hz
    simp only [t, dite_eq_left hc]
    exact Classical.choose_spec hc
  refine ⟨p.map t, pn.map_on ?_, ?_, by simpa only [List.length_map, Nat.zero_add] using bounds⟩
  · intro x hx y hy eq
    exact (ht x hx).2.symm.trans ((congrArg f eq).trans (ht y hy).2)
  · intro x
    constructor
    · intro hx
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
      exact (ht y hy).1
    · intro hx
      have hm := (pm (f x)).mpr ⟨x, hx, rfl⟩
      exact List.mem_map.mpr ⟨f x, hm, inj _ (ht _ hm).1 _ hx (ht _ hm).2⟩

private theorem smallRight : MaxPack (fun x y => dis true x y = true) [0,16] := by
  unfold MaxPack Pack
  decide +kernel

private theorem largeRight : MaxPack (fun x y => dis true x y = true) [0,17,14,21,19] := by
  unfold MaxPack Pack
  decide +kernel

private theorem smallLeft : MaxPack (fun x y => dis false x y = true) [0,16,27] := by
  unfold MaxPack Pack
  decide +kernel

private theorem largeLeft : MaxPack (fun x y => dis false x y = true) [0,22,26,27] := by
  unfold MaxPack Pack
  decide +kernel

/-- Every product in AB (right) or BA (left) has a unique representation. -/
def Direct {α : Type} (g : Group α) (side : Bool) (a B : α → Prop) : Prop :=
  ∀ u, a u → ∀ x, B x → ∀ v, a v → ∀ y, B y →
    (if side then g.mul u x else g.mul x u) = (if side then g.mul v y else g.mul y v) →
    u = v ∧ x = y

/-- Hooshmand's subfactor definition. B is inclusion-maximal among arbitrary
subsets whose product with the fixed set a on the indicated side is direct. -/
def MaxDirect {α : Type} (g : Group α) (side : Bool) (a B : α → Prop) : Prop :=
  Direct g side a B ∧
    ∀ C, (∀ x, B x → C x) → Direct g side a C → ∀ x, C x → B x

private theorem direct_iff {α : Type} (g : Group α) (side : Bool) (a B : α → Prop) :
    Direct g side a B ↔ ∀ x, B x → ∀ y, B y → x ≠ y → Sep g side a x y := by
  constructor
  · intro h x hx y hy ne u hu v hv eq
    exact ne (h u hu x hx v hv y hy eq).2
  · intro h u hu x hx v hv y hy eq
    by_cases e : x = y
    · subst y
      refine ⟨?_, rfl⟩
      let _ : Group α := g
      cases side
      · exact mul_left_cancel (show x * u = x * v from eq)
      · exact mul_right_cancel (show u * x = v * x from eq)
    · exact (h x hx y hy e u hu v hv eq).elim

private theorem maximal_iff {α : Type} (g : Group α) (side : Bool) (a B : α → Prop)
    (ha : ∃ u, a u) : MaxDirect g side a B ↔ Subfactor (Sep g side a) B := by
  obtain ⟨u, hu⟩ := ha
  constructor
  · rintro ⟨h, maxB⟩
    have hp := (direct_iff g side a B).mp h
    refine ⟨hp, ?_⟩
    intro z hz
    have hc : Direct g side a (fun x => B x ∨ x = z) := by
      rw [direct_iff]
      intro x hx y hy ne
      rcases hx with hx | rfl
      · rcases hy with hy | rfl
        · exact hp x hx y hy ne
        · exact fun v hv w hw e => hz x hx w hw v hv e.symm
      · rcases hy with hy | e
        · exact hz y hy
        · exact (ne e.symm).elim
    have hzB := maxB _ (fun _ hx => Or.inl hx) hc z (Or.inr rfl)
    exact hz z hzB u hu u hu rfl
  · rintro ⟨hp, hm⟩
    refine ⟨(direct_iff g side a B).mpr hp, ?_⟩
    intro C sub hd x hx
    by_contra h
    apply hm x
    intro y hy
    exact (direct_iff g side a C).mp hd x hx y (sub y hy) (fun e => h (e ▸ hy))

/-- The lower and upper subindices are lo and hi. A repetition-free list gives
the cardinality of a subset. Both endpoints occur, and every subfactor,
even in the infinite group, has such a finite enumeration within the bounds. -/
def Subindices {α : Type} (g : Group α) (side : Bool) (a : α → Prop) (lo hi : Nat) : Prop :=
  (∃ b : List α, b.Nodup ∧ MaxDirect g side a (fun x => x ∈ b) ∧ b.length = lo) ∧
  (∃ b : List α, b.Nodup ∧ MaxDirect g side a (fun x => x ∈ b) ∧ b.length = hi) ∧
  ∀ B, MaxDirect g side a B → ∃ b : List α, b.Nodup ∧ (∀ x, x ∈ b ↔ B x) ∧
    lo ≤ b.length ∧ b.length ≤ hi

private theorem asSubindices {α : Type} (g : Group α) (side : Bool) (a : α → Prop)
    (ha : ∃ u, a u) (lo hi : Nat) (h : Extrema (Sep g side a) lo hi) :
    Subindices g side a lo hi := by
  obtain ⟨⟨b, hb, lb⟩, ⟨c, hc, lc⟩, allB⟩ := h
  exact ⟨⟨b, hb.1.1, (maximal_iff g side a _ ha).mpr ⟨hb.1.2, hb.2⟩, lb⟩,
    ⟨c, hc.1.1, (maximal_iff g side a _ ha).mpr ⟨hc.1.2, hc.2⟩, lc⟩,
    fun B hB => allB B ((maximal_iff g side a B ha).mp hB)⟩


/-- In this example the right subindices are 2 and 5, the left ones 3 and 4.
In particular all four values are distinct. -/
def Four {α : Type} (g : Group α) (a : α → Prop) : Prop :=
  Subindices g true a 2 5 ∧ Subindices g false a 3 4

private theorem both {α : Type} (g : Group α) (a : α → Prop)
    (ha : ∃ u, a u) (f : α → G) (s : G → α) (hs : ∀ x, f (s x) = x)
    (h : ∀ side x y, Sep g side a x y ↔ dis side (f x) (f y) = true) : Four g a :=
  ⟨asSubindices g true a ha 2 5 (transfer f s hs _ _ (h true) (by decide +kernel) _ _ rightScan
    _ _ smallRight largeRight rfl rfl),
   asSubindices g false a ha 3 4 (transfer f s hs _ _ (h false) (by decide +kernel) _ _ leftScan
    _ _ smallLeft largeLeft rfl rfl)⟩

/-- The finite subset in the semidirect product. -/
def smallA (x : G) : Prop := x ∈ A

/-- All integer fibres over the six selected group elements. -/
def bigA (x : G × ℤ) : Prop := smallA x.1

private theorem finite_sep (side : Bool) (x y : G) :
    Sep grp side smallA x y ↔ dis side x y = true := by
  cases side <;> simp [Sep, smallA, dis] <;> rfl

private theorem infinite_sep (side : Bool) (x y : G × ℤ) :
    Sep big side bigA x y ↔ dis side x.1 y.1 = true := by
  rw [← finite_sep]
  constructor
  · intro h a ha b hb eq
    apply h (a, y.2) ha (b, x.2) hb
    cases side
    · exact Prod.ext eq (Int.add_comm _ _)
    · exact Prod.ext eq (Int.add_comm _ _)
  · intro h a ha b hb eq
    apply h a.1 ha b.1 hb
    cases side <;> exact congrArg Prod.fst eq

/-- Hooshmand III(c), finite example with all four extrema. -/
theorem finite_example : Finite G ∧ Four grp smallA := by
  exact ⟨inferInstance, both grp smallA ⟨0, by unfold smallA; decide⟩ id id (fun _ => rfl) finite_sep⟩

/-- Hooshmand III(c), infinite example with all four extrema. -/
theorem infinite_example : Infinite (G × ℤ) ∧ Four big bigA := by
  exact ⟨Infinite.of_injective (fun z : ℤ => ((0 : G), z)) (fun _ _ e => congrArg Prod.snd e),
    both big bigA ⟨(0,0), by change (0 : G) ∈ A; decide⟩ Prod.fst (fun x => (x,0)) (fun _ => rfl) infinite_sep⟩

#print axioms finite_example
#print axioms infinite_example

end N1P19
