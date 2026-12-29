import Mathlib.Data.List.Basic
import Mathlib.Tactic.Linarith

/-!
Freudenberg and Schürenberg, arXiv:2612.34504, Section 6, two players.
We use the strict convention after Section 1.2. At a positive fairable
equal-target three-field position, divide by the gcd. The target is then
a power of two by the odd-gcd invariant. Except at the terminal position,
two entries are odd and one is even. There is no history restriction.
-/
namespace D30X2

/-- A position in reduced coordinates. At level s the sum is 3 * 2^s.
The first two counts are the odd counts, in increasing (nonstrict) order.
The third is even. At level zero the board is (1,1,1). -/
abbrev Board := ℕ × ℕ × ℕ

/-- Put the two odd counts in order, leaving the even count last. -/
def pair (a b c : ℕ) : Board := if a ≤ b then (a,b,c) else (b,a,c)

/-- Leave a untouched, play odd b against even c. The new odd count
is their difference and the smaller count doubles. -/
def cross (a b c : ℕ) : Board :=
  if b < c then pair a (c-b) (2*b) else pair a (b-c) (2*c)

/-- Play the smaller odd count a against the larger odd count b.
All outputs are now even. Divide them by two, which preserves the game.
The first output a is odd, so no further division is possible. -/
def dropOdd (a b c : ℕ) : Board :=
  if ((b-a)/2)%2 = 1 then pair a ((b-a)/2) (c/2) else pair a (c/2) ((b-a)/2)

/-- The legal successors of a reduced triple. The equal board is terminal. -/
def moves (p : Board) : List Board :=
  let (a,b,c) := p
  if a = c then [] else
  cross a b c :: cross b a c :: (if a < b then [dropOdd a b c] else [])

/-- The player to move loses in finite time against a forcing strategy.
At equality the last mover has already won. Otherwise every move must
allow a reply to a losing position. The inductive definition excludes cycles. -/
inductive Loses : Board → Prop where
  | done : Loses (1,1,1)
  | step (p : Board) (h : p.1 ≠ p.2.2)
      (f : ∀ q ∈ moves p, {r // r ∈ moves q})
      (reply : ∀ q hq, Loses (f q hq).val) : Loses p

/-- A winning move reaches a losing position for the opponent. -/
def Wins (p : Board) : Prop := ∃ q ∈ moves p, Loses q

/-- If neither player can force equality, the outcome is a draw. -/
def Draws (p : Board) : Prop := ¬ Wins p ∧ ¬ Loses p

theorem exclusive {p} (h : Loses p) : ¬ Wins p := by
  induction h with
  | done => simp [Wins, moves]
  | step p _ f _ ih =>
    rintro ⟨q,hq,h⟩
    have hn := ih q hq
    have hr := (f q hq).property
    cases h with
    | done => simp [moves] at hr
    | step _ _ g hg => exact hn ⟨_, (g _ hr).property, hg _ hr⟩

private theorem force {p : Board} (hn : p.1 ≠ p.2.2)
    (h : ∀ q ∈ moves p, Wins q) : Loses p := by
  have a (q) (hq : q ∈ moves p) : ∃ r : {x // x ∈ moves q}, Loses r.val := by
    obtain ⟨r,hr,hl⟩ := h q hq
    exact ⟨⟨r,hr⟩, hl⟩
  exact Loses.step p hn (fun q hq => (a q hq).choose) (fun q hq => (a q hq).choose_spec)

/-- An affine count (b,d) stands for b + d*t for arbitrary natural t. -/
abbrev A := ℕ × ℕ

/-- An affine family of three-field positions. -/
abbrev Row := A × A × A

/-- Evaluate a single affine count. -/
private def val (t : ℕ) (x : A) := x.1 + x.2*t
/-- Evaluate all three counts at the same parameter. -/
private def ev (t : ℕ) (p : Row) : Board := (val t p.1, val t p.2.1, val t p.2.2)
/-- A strict comparison that holds throughout the parameter range. -/
private def lt (a b : A) : Bool := decide (a.1 < b.1 ∧ a.2 ≤ b.2)
/-- The order of these counts is independent of the parameter. -/
private def cmp (a b : A) : Bool := lt a b || lt b a || a == b
/-- Coordinatewise subtraction, used after checking both coordinates. -/
private def sub (a b : A) : A := (a.1-b.1,a.2-b.2)
/-- Double the affine count. -/
private def dbl (a : A) : A := (2*a.1,2*a.2)
/-- Halve each coefficient, used with even slope. -/
private def half (a : A) : A := (a.1/2,a.2/2)
/-- Order odd counts by their values at zero. -/
private def pairA (a b c : A) : Row := if a.1 ≤ b.1 then (a,b,c) else (b,a,c)
/-- Evaluate the mixed-parity move symbolically. -/
private def crossA (a b c : A) : Row :=
  if b.1 < c.1 then pairA a (sub c b) (dbl b) else pairA a (sub b c) (dbl c)
/-- Evaluate the odd-pair move symbolically. -/
private def dropA (a b c : A) : Row :=
  let d := half (sub b a)
  if d.1 % 2 = 1 then pairA a d (half c) else pairA a (half c) d
/-- Candidate successors, justified by eval_moves under ok. -/
private def movesA (p : Row) : List Row :=
  let (a,b,c) := p
  if a.1 = c.1 then [] else
  crossA a b c :: crossA b a c :: (if a.1 < b.1 then [dropA a b c] else [])

/-- Comparisons in the mixed-parity move are uniform. -/
private def okCross (a b c : A) : Bool :=
  if b.1 < c.1 then lt b c && cmp a (sub c b)
  else lt c b && cmp a (sub b c)
/-- Division and reordering in an odd-pair move are uniform. -/
private def okDrop (a b c : A) : Bool :=
  let d := half (sub b a)
  decide ((sub b a).2 % 4 = 0) && decide (c.2 % 2 = 0) &&
    (if d.1 % 2 = 1 then cmp a d else cmp a (half c))
/-- All branches of the symbolic move computation are valid. -/
private def ok (p : Row) : Bool :=
  let (a,b,c) := p
  if a.1 = c.1 then a == c else
  okCross a b c && okCross b a c && cmp a b && (if a.1 < b.1 then okDrop a b c else true)

private theorem less {a b : A} (t : ℕ) (h : lt a b) : val t a < val t b := by
  simp [lt] at h
  exact Nat.add_lt_add_of_lt_of_le h.1 (Nat.mul_le_mul_right t h.2)

private theorem comp {a b : A} (t : ℕ) (h : cmp a b) :
    (val t a < val t b ↔ a.1 < b.1) ∧ (val t a ≤ val t b ↔ a.1 ≤ b.1) := by
  simp only [cmp, Bool.or_eq_true, beq_iff_eq] at h
  rcases h with (h|h)|rfl
  · have := less t h
    simp [lt] at h
    omega
  · have := less t h
    simp [lt] at h
    omega
  · simp

private theorem dif {a b : A} (t : ℕ) (h : lt a b) :
    val t (sub b a) = val t b - val t a := by
  simp [lt] at h
  unfold val sub
  simp only [Nat.sub_mul]
  have := Nat.mul_le_mul_right t h.2
  omega

private theorem twice (t : ℕ) (a : A) : val t (dbl a) = 2 * val t a := by
  simp [val, dbl, Nat.mul_add, Nat.mul_assoc]

private theorem halves (t : ℕ) {a : A} (h : a.2 % 2 = 0) :
    val t (half a) = val t a / 2 := by
  have e : a.2 * t = 2 * (a.2/2 * t) := by
    rw [← Nat.mul_assoc]
    exact congrArg (· * t) (show a.2 = 2 * (a.2/2) by omega)
  simp only [val,half]
  omega

private theorem paired (t : ℕ) {a b : A} (c : A) (h : cmp a b) :
    ev t (pairA a b c) = pair (val t a) (val t b) (val t c) := by
  simp only [pair, pairA, (comp t h).2]
  split <;> rfl

private theorem crossed (t : ℕ) {a b c : A} (h : okCross a b c) :
    ev t (crossA a b c) = cross (val t a) (val t b) (val t c) := by
  unfold okCross at h
  unfold crossA cross
  split at h
  · rename_i e
    rw [ite_eq_left e]
    obtain ⟨h₁,h₂⟩ := Bool.and_eq_true_iff.mp h
    rw [ite_eq_left (less t h₁), paired t _ h₂, dif t h₁, twice]
  · rename_i e
    rw [ite_eq_right e]
    obtain ⟨h₁,h₂⟩ := Bool.and_eq_true_iff.mp h
    rw [ite_eq_right (Nat.not_lt.mpr (less t h₁).le), paired t _ h₂, dif t h₁, twice]

private theorem dropped (t : ℕ) {a b c : A} (h : okDrop a b c) (hab : lt a b) :
    ev t (dropA a b c) = dropOdd (val t a) (val t b) (val t c) := by
  simp only [okDrop, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hu,hv⟩,hc⟩ := h
  let d := half (sub b a)
  have hd : val t d = (val t b - val t a) / 2 := by
    unfold d
    rw [halves t (by omega), dif t hab]
  have h2 : d.2 % 2 = 0 := by simp only [d,half]; omega
  have he : val t d % 2 = d.1 % 2 := by simp [val, Nat.add_mod, Nat.mul_mod, h2]
  unfold dropOdd dropA
  rw [← hd, he, ← halves t hv]
  change ev t (if d.1 % 2 = 1 then pairA a d (half c) else pairA a (half c) d) = _
  change (if d.1 % 2 = 1 then cmp a d else cmp a (half c)) = true at hc
  split <;> rename_i e
  · exact paired t _ (by simpa only [ite_eq_left e] using hc)
  · exact paired t _ (by simpa only [ite_eq_right e] using hc)

private theorem eval_moves (t : ℕ) (p : Row) (h : ok p) :
    moves (ev t p) = (movesA p).map (ev t) := by
  rcases p with ⟨a,b,c⟩
  simp only [ok] at h
  change moves (val t a, val t b, val t c) = _
  simp only [moves, movesA]
  split at h
  · have e : a = c := by simpa using h
    subst c
    simp
  · rename_i ne
    simp only [Bool.and_eq_true] at h
    obtain ⟨⟨⟨h₁,h₂⟩,hab⟩,hd⟩ := h
    have hn : val t a ≠ val t c := by
      unfold okCross at h₂
      split at h₂
      · exact (less t (Bool.and_eq_true_iff.mp h₂).1).ne
      · exact (less t (Bool.and_eq_true_iff.mp h₂).1).ne'
    simp only [ne, hn, ↓reduceIte, (comp t hab).1]
    simp only [List.map_cons, crossed t h₁, crossed t h₂]
    split
    · rename_i e
      rw [ite_eq_left e] at hd
      have l : lt a b := by
        simp only [cmp,lt,Bool.or_eq_true,decide_eq_true_eq,beq_iff_eq] at hab ⊢
        rcases hab with (l|l)|rfl <;> omega
      simp only [List.map_cons, List.map_nil, dropped t hd l]
    · rfl

/-- Each move has a reply into the already certified pool. -/
private def replies (pool : List Row) (p : Row) : Bool :=
  ok p && (lt p.1 p.2.2 || lt p.2.2 p.1) &&
    (movesA p).all fun q => ok q && (movesA q).any fun r => pool.any (· == r)

/-- Check a list of losing positions in dependency order. -/
private def build (pool : List Row) : List Row → Bool
  | [] => true
  | p :: ps => replies pool p && build (p :: pool) ps

/-- All rows at this parameter are losses. -/
private def AllLose (t : ℕ) (pool : List Row) : Prop := ∀ p ∈ pool, Loses (ev t p)

private theorem one {t pool p} (h : replies pool p) (hp : AllLose t pool) :
    Loses (ev t p) := by
  simp only [replies, Bool.and_eq_true, Bool.or_eq_true, List.all_eq_true,
    List.any_eq_true, beq_iff_eq] at h
  obtain ⟨⟨ho,hn⟩,hr⟩ := h
  apply force
  · rcases hn with h|h
    · exact (less t h).ne
    · exact (less t h).ne'
  · rw [eval_moves t p ho]
    intro q hq
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hq
    obtain ⟨hok,r,hm,s,hs,rfl⟩ := hr z hz
    unfold Wins
    rw [eval_moves t z hok]
    exact ⟨_,List.mem_map_of_mem hm, hp _ hs⟩

private theorem build_sound {t pool ps} (h : build pool ps) (hp : AllLose t pool) :
    AllLose t ps := by
  induction ps generalizing pool with
  | nil => simp [AllLose]
  | cons p ps ih =>
    simp only [build, Bool.and_eq_true] at h
    have hl := one h.1 hp
    have hp' : AllLose t (p :: pool) := by
      intro q hq
      rcases List.mem_cons.mp hq with rfl|h'
      · exact hl
      · exact hp _ h'
    intro q hq
    rcases List.mem_cons.mp hq with rfl|h'
    · exact hl
    · exact ih h.2 hp' _ h'

/-- Constant table for level 0. -/
private def p0 : List Row := [
  ((1,0),(1,0),(1,0))]
/-- Constant table for level 1. -/
private def p1 : List Row := [
  ((1,0),(1,0),(4,0))]
/-- Constant table for level 2. -/
private def p2 : List Row := [
  ((1,0),(1,0),(10,0)),
  ((3,0),(5,0),(4,0)),
  ((1,0),(7,0),(4,0))]
/-- Constant table for level 3. -/
private def p3 : List Row := [
  ((1,0),(1,0),(22,0)),
  ((1,0),(7,0),(16,0)),
  ((3,0),(5,0),(16,0)),
  ((5,0),(15,0),(4,0)),
  ((7,0),(13,0),(4,0)),
  ((9,0),(11,0),(4,0)),
  ((1,0),(17,0),(6,0)),
  ((1,0),(13,0),(10,0))]
/-- Constant table for level 4. -/
private def p4 : List Row := [
  ((1,0),(1,0),(46,0)),
  ((1,0),(7,0),(40,0)),
  ((1,0),(17,0),(30,0)),
  ((3,0),(5,0),(40,0)),
  ((9,0),(35,0),(4,0)),
  ((11,0),(33,0),(4,0)),
  ((13,0),(31,0),(4,0)),
  ((15,0),(29,0),(4,0)),
  ((9,0),(11,0),(28,0)),
  ((1,0),(37,0),(10,0)),
  ((1,0),(31,0),(16,0)),
  ((7,0),(25,0),(16,0)),
  ((13,0),(25,0),(10,0)),
  ((5,0),(39,0),(4,0)),
  ((1,0),(41,0),(6,0))]
/-- Constant table for level 5. -/
private def p5 : List Row := [
  ((1,0),(1,0),(94,0)),
  ((1,0),(7,0),(88,0)),
  ((1,0),(17,0),(78,0)),
  ((1,0),(31,0),(64,0)),
  ((1,0),(41,0),(54,0)),
  ((3,0),(5,0),(88,0)),
  ((9,0),(83,0),(4,0)),
  ((13,0),(79,0),(4,0)),
  ((15,0),(77,0),(4,0)),
  ((33,0),(59,0),(4,0)),
  ((35,0),(57,0),(4,0)),
  ((39,0),(53,0),(4,0)),
  ((7,0),(25,0),(64,0)),
  ((15,0),(29,0),(52,0)),
  ((1,0),(85,0),(10,0)),
  ((1,0),(79,0),(16,0)),
  ((1,0),(55,0),(40,0)),
  ((13,0),(41,0),(42,0)),
  ((41,0),(41,0),(14,0)),
  ((5,0),(87,0),(4,0)),
  ((1,0),(89,0),(6,0))]
/-- Constant table for level 6. -/
private def p6 : List Row := [
  ((1,0),(1,0),(190,0)),
  ((1,0),(7,0),(184,0)),
  ((1,0),(17,0),(174,0)),
  ((1,0),(31,0),(160,0)),
  ((1,0),(41,0),(150,0)),
  ((1,0),(55,0),(136,0)),
  ((1,0),(79,0),(112,0)),
  ((1,0),(89,0),(102,0)),
  ((3,0),(5,0),(184,0)),
  ((9,0),(179,0),(4,0)),
  ((13,0),(175,0),(4,0)),
  ((39,0),(149,0),(4,0)),
  ((57,0),(131,0),(4,0)),
  ((83,0),(105,0),(4,0)),
  ((87,0),(101,0),(4,0)),
  ((7,0),(25,0),(160,0)),
  ((13,0),(79,0),(100,0)),
  ((33,0),(59,0),(100,0)),
  ((39,0),(53,0),(100,0)),
  ((41,0),(41,0),(110,0)),
  ((41,0),(109,0),(42,0)),
  ((41,0),(97,0),(54,0)),
  ((1,0),(181,0),(10,0)),
  ((1,0),(175,0),(16,0)),
  ((1,0),(151,0),(40,0)),
  ((1,0),(103,0),(88,0)),
  ((25,0),(103,0),(64,0)),
  ((5,0),(183,0),(4,0)),
  ((1,0),(185,0),(6,0))]
/-- Constant table for level 7. -/
private def p7 : List Row := [
  ((1,0),(1,0),(382,0)),
  ((1,0),(7,0),(376,0)),
  ((1,0),(17,0),(366,0)),
  ((1,0),(31,0),(352,0)),
  ((1,0),(41,0),(342,0)),
  ((1,0),(89,0),(294,0)),
  ((1,0),(103,0),(280,0)),
  ((1,0),(151,0),(232,0)),
  ((1,0),(175,0),(208,0)),
  ((1,0),(185,0),(198,0)),
  ((3,0),(5,0),(376,0)),
  ((9,0),(371,0),(4,0)),
  ((13,0),(367,0),(4,0)),
  ((87,0),(293,0),(4,0)),
  ((105,0),(275,0),(4,0)),
  ((179,0),(201,0),(4,0)),
  ((183,0),(197,0),(4,0)),
  ((7,0),(25,0),(352,0)),
  ((25,0),(103,0),(256,0)),
  ((41,0),(41,0),(302,0)),
  ((41,0),(301,0),(42,0)),
  ((41,0),(97,0),(246,0)),
  ((41,0),(193,0),(150,0)),
  ((1,0),(373,0),(10,0)),
  ((1,0),(367,0),(16,0)),
  ((1,0),(295,0),(88,0)),
  ((1,0),(199,0),(184,0)),
  ((5,0),(375,0),(4,0)),
  ((1,0),(377,0),(6,0))]
/-- Constant table for level 8. -/
private def p8 : List Row := [
  ((1,0),(1,0),(766,0)),
  ((1,0),(7,0),(760,0)),
  ((1,0),(17,0),(750,0)),
  ((1,0),(31,0),(736,0)),
  ((1,0),(41,0),(726,0)),
  ((1,0),(89,0),(678,0)),
  ((1,0),(185,0),(582,0)),
  ((1,0),(199,0),(568,0)),
  ((1,0),(295,0),(472,0)),
  ((1,0),(367,0),(400,0)),
  ((1,0),(377,0),(390,0)),
  ((3,0),(5,0),(760,0)),
  ((9,0),(755,0),(4,0)),
  ((13,0),(751,0),(4,0)),
  ((183,0),(581,0),(4,0)),
  ((201,0),(563,0),(4,0)),
  ((371,0),(393,0),(4,0)),
  ((375,0),(389,0),(4,0)),
  ((7,0),(25,0),(736,0)),
  ((25,0),(103,0),(640,0)),
  ((41,0),(41,0),(686,0)),
  ((41,0),(685,0),(42,0)),
  ((41,0),(385,0),(342,0)),
  ((1,0),(757,0),(10,0)),
  ((1,0),(751,0),(16,0)),
  ((1,0),(583,0),(184,0)),
  ((1,0),(391,0),(376,0)),
  ((5,0),(759,0),(4,0)),
  ((1,0),(761,0),(6,0))]
/-- Affine table anchored at level 9. -/
private def p9 : List Row := [
  ((1,0),(1,0),(1534,1536)),
  ((1,0),(7,0),(1528,1536)),
  ((1,0),(17,0),(1518,1536)),
  ((1,0),(31,0),(1504,1536)),
  ((1,0),(41,0),(1494,1536)),
  ((1,0),(185,192),(1350,1344)),
  ((1,0),(377,384),(1158,1152)),
  ((1,0),(391,384),(1144,1152)),
  ((1,0),(583,576),(952,960)),
  ((1,0),(751,768),(784,768)),
  ((1,0),(761,768),(774,768)),
  ((3,0),(5,0),(1528,1536)),
  ((9,0),(1523,1536),(4,0)),
  ((13,0),(1519,1536),(4,0)),
  ((375,384),(1157,1152),(4,0)),
  ((393,384),(1139,1152),(4,0)),
  ((755,768),(777,768),(4,0)),
  ((759,768),(773,768),(4,0)),
  ((7,0),(25,0),(1504,1536)),
  ((25,0),(103,0),(1408,1536)),
  ((41,0),(41,0),(1454,1536)),
  ((41,0),(1453,1536),(42,0)),
  ((41,0),(769,768),(726,768)),
  ((1,0),(1525,1536),(10,0)),
  ((1,0),(1519,1536),(16,0)),
  ((1,0),(1159,1152),(376,384)),
  ((1,0),(775,768),(760,768)),
  ((5,0),(1527,1536),(4,0)),
  ((1,0),(1529,1536),(6,0))]
/-- Affine table anchored at level 10. -/
private def p10 : List Row := [
  ((1,0),(1,0),(3070,3072)),
  ((1,0),(7,0),(3064,3072)),
  ((1,0),(17,0),(3054,3072)),
  ((1,0),(31,0),(3040,3072)),
  ((1,0),(41,0),(3030,3072)),
  ((1,0),(377,384),(2694,2688)),
  ((1,0),(761,768),(2310,2304)),
  ((1,0),(775,768),(2296,2304)),
  ((1,0),(1159,1152),(1912,1920)),
  ((1,0),(1519,1536),(1552,1536)),
  ((1,0),(1529,1536),(1542,1536)),
  ((3,0),(5,0),(3064,3072)),
  ((9,0),(3059,3072),(4,0)),
  ((13,0),(3055,3072),(4,0)),
  ((759,768),(2309,2304),(4,0)),
  ((777,768),(2291,2304),(4,0)),
  ((1523,1536),(1545,1536),(4,0)),
  ((1527,1536),(1541,1536),(4,0)),
  ((7,0),(25,0),(3040,3072)),
  ((25,0),(103,0),(2944,3072)),
  ((41,0),(41,0),(2990,3072)),
  ((41,0),(2989,3072),(42,0)),
  ((41,0),(1537,1536),(1494,1536)),
  ((1,0),(3061,3072),(10,0)),
  ((1,0),(3055,3072),(16,0)),
  ((1,0),(2311,2304),(760,768)),
  ((1,0),(1543,1536),(1528,1536)),
  ((5,0),(3063,3072),(4,0)),
  ((1,0),(3065,3072),(6,0))]
/-- Affine table anchored at level 11. -/
private def p11 : List Row := [
  ((1,0),(1,0),(6142,6144)),
  ((1,0),(7,0),(6136,6144)),
  ((1,0),(17,0),(6126,6144)),
  ((1,0),(31,0),(6112,6144)),
  ((1,0),(41,0),(6102,6144)),
  ((1,0),(761,768),(5382,5376)),
  ((1,0),(1529,1536),(4614,4608)),
  ((1,0),(1543,1536),(4600,4608)),
  ((1,0),(2311,2304),(3832,3840)),
  ((1,0),(3055,3072),(3088,3072)),
  ((1,0),(3065,3072),(3078,3072)),
  ((3,0),(5,0),(6136,6144)),
  ((9,0),(6131,6144),(4,0)),
  ((13,0),(6127,6144),(4,0)),
  ((1527,1536),(4613,4608),(4,0)),
  ((1545,1536),(4595,4608),(4,0)),
  ((3059,3072),(3081,3072),(4,0)),
  ((3063,3072),(3077,3072),(4,0)),
  ((7,0),(25,0),(6112,6144)),
  ((25,0),(103,0),(6016,6144)),
  ((41,0),(41,0),(6062,6144)),
  ((41,0),(6061,6144),(42,0)),
  ((41,0),(3073,3072),(3030,3072)),
  ((1,0),(6133,6144),(10,0)),
  ((1,0),(6127,6144),(16,0)),
  ((1,0),(4615,4608),(1528,1536)),
  ((1,0),(3079,3072),(3064,3072)),
  ((5,0),(6135,6144),(4,0)),
  ((1,0),(6137,6144),(6,0))]
/-- Replace t by 2t+1 in a count. -/
private def advanceA (a : A) : A := (a.1+a.2,2*a.2)
/-- Replace t by 2t+1 in a triple. -/
private def advance (p : Row) : Row := (advanceA p.1,advanceA p.2.1,advanceA p.2.2)

private lemma advanced (t : ℕ) (p : Row) :
    ev t (advance p) = ev (2*t+1) p := by
  simp only [ev,advance,advanceA,val,Nat.mul_add,Nat.mul_one,Nat.mul_assoc,
    Nat.mul_left_comm 2, Prod.mk.injEq]
  constructor
  · omega
  · constructor <;> omega

private lemma a9 : p9.map advance = p10 := by decide +kernel
private lemma a10 : p10.map advance = p11 := by decide +kernel

/-- Evaluate every row of a table. -/
private def evals (t : ℕ) (ps : List Row) := ps.map (ev t)
private lemma adv {t : ℕ} {a b : List Row} (h : a.map advance = b) :
    evals t b = evals (2*t+1) a := by
  subst b
  simp only [evals,List.map_map,Function.comp_def,advanced]

/-- The parameter at level 9+j is 2^j - 1. -/
def param : ℕ → ℕ
  | 0 => 0
  | j+1 => 2 * param j + 1

/-- The table of reduced losing positions for target 2^s on each field.
The table rows are stored in an order that certifies the winning replies. -/
def book : ℕ → List Board
  | 0 => evals 0 p0
  | 1 => evals 0 p1
  | 2 => evals 0 p2
  | 3 => evals 0 p3
  | 4 => evals 0 p4
  | 5 => evals 0 p5
  | 6 => evals 0 p6
  | 7 => evals 0 p7
  | 8 => evals 0 p8
  | j+9 => evals (param j) p9
private lemma b9 (j) : book (j+9) = evals (param j) p9 := by rw [book]
private lemma b10 (j) : book (j+10) = evals (param j) p10 := by
  rw [adv a9]
  exact b9 (j+1)
private lemma b11 (j) : book (j+11) = evals (param j) p11 := by
  rw [adv a10]
  exact b10 (j+1)

/-- All entries of a list are losing positions. -/
def Defeats (ps : List Board) : Prop := ∀ p ∈ ps, Loses p

private lemma sound {a b c : List Row} {t : ℕ}
    (h : build (b ++ a) c) (ha : Defeats (evals t a)) (hb : Defeats (evals t b)) :
    Defeats (evals t c) := by
  have hp : AllLose t (b ++ a) := by
    intro p h
    rcases List.mem_append.mp h with h|h
    · exact hb _ (List.mem_map_of_mem h)
    · exact ha _ (List.mem_map_of_mem h)
  intro p h'
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp h'
  exact build_sound h hp _ hq

/-- Specialize an affine row at t = 0. -/
private def reset (p : Row) : Row :=
  ((p.1.1,0),(p.2.1.1,0),(p.2.2.1,0))
/-- Constant table at level nine. -/
private def c9 := p9.map reset
/-- Constant table at level ten. -/
private def c10 := p10.map reset
private lemma zero9 : evals 0 c9 = book 9 := by decide +kernel
private lemma zero10 : evals 0 c10 = book 10 := by decide +kernel

private lemma yes1 : build (p0 ++ []) p1 := by decide +kernel
private lemma yes2 : build (p1 ++ p0) p2 := by decide +kernel
private lemma yes3 : build (p2 ++ p1) p3 := by decide +kernel
private lemma yes4 : build (p3 ++ p2) p4 := by decide +kernel
private lemma yes5 : build (p4 ++ p3) p5 := by decide +kernel
private lemma yes6 : build (p5 ++ p4) p6 := by decide +kernel
private lemma yes7 : build (p6 ++ p5) p7 := by decide +kernel
private lemma yes8 : build (p7 ++ p6) p8 := by decide +kernel
private lemma yes9 : build (p8 ++ p7) c9 := by decide +kernel
private lemma yes10 : build (c9 ++ p8) c10 := by decide +kernel
private lemma yes11 : build (p10 ++ p9) p11 := by decide +kernel

private lemma base : Defeats (book 0) := by
  intro p hp
  change p ∈ [(1,1,1)] at hp
  have := List.mem_singleton.mp hp
  subst p
  exact Loses.done

private theorem stepBook (s : ℕ) (ha : Defeats (book s)) (hb : Defeats (book (s+1))) :
    Defeats (book (s+2)) := by
  cases s
  · exact sound (t := 0) yes2 ha hb
  rename_i s
  cases s
  · exact sound (t := 0) yes3 ha hb
  rename_i s
  cases s
  · exact sound (t := 0) yes4 ha hb
  rename_i s
  cases s
  · exact sound (t := 0) yes5 ha hb
  rename_i s
  cases s
  · exact sound (t := 0) yes6 ha hb
  rename_i s
  cases s
  · exact sound (t := 0) yes7 ha hb
  rename_i s
  cases s
  · exact sound (t := 0) yes8 ha hb
  rename_i s
  cases s
  · change Defeats (book 9); rw [← zero9]; exact sound (t := 0) yes9 ha hb
  rename_i s
  cases s
  · change Defeats (book 10); change Defeats (book 9) at hb; rw [← zero10]; rw [← zero9] at hb; exact sound (t := 0) yes10 ha hb
  rename_i s
  rw [b9] at ha
  rw [b10] at hb
  rw [b11]
  exact sound yes11 ha hb

/-- Every listed triple is a genuine loss. This is a strategy theorem,
including arbitrarily large three-field equal targets after normalization. -/
theorem listed_lose (s : ℕ) : Defeats (book s) := by
  suffices ∀ n, Defeats (book n) ∧ Defeats (book (n+1)) from (this s).1
  intro n
  induction n with
  | zero =>
    exact ⟨base, sound (t := 0) yes1 (by simp [Defeats,evals]) base⟩
  | succ n ih => exact ⟨ih.2, stepBook n ih.1 ih.2⟩

/-- A move into the table forces a win. -/
theorem move_wins {p q : Board} {s : ℕ} (h : q ∈ moves p) (hq : q ∈ book s) :
    Wins p := ⟨q,h,listed_lose s _ hq⟩

#print axioms listed_lose
#print axioms move_wins
#print axioms exclusive


/-- Add affine counts. -/
private def addA (a b : A) : A := (a.1+b.1,a.2+b.2)
/-- Some coordinate differs for every parameter. -/
private def apart (p q : Row) : Bool :=
  lt p.1 q.1 || lt q.1 p.1 || lt p.2.1 q.2.1 || lt q.2.1 p.2.1 ||
    lt p.2.2 q.2.2 || lt q.2.2 p.2.2

/-- A move has no reply into the pool of possible losses. -/
private def escape (pool : List Row) (p : Row) : Bool :=
  ok p && (movesA p).any fun q =>
    ok q && (movesA q).all fun r => pool.all (apart r)

/-- Filter impossible orderings, accept a table row or certify an escape. -/
private def audit (past prev cur : List Row) (u b c : A) : Bool :=
  let p := (b,u,c)
  lt u b || cur.any (· == p) || escape (cur ++ prev ++ past) p

private abbrev Check := A → A → A → Bool

/-- Undo a mixed-parity move for one ordering of the two odd outputs. -/
private def inv (f : Check) (u v d : A) : Bool :=
  let b := half d
  let c := addA b v
  decide (d.2 % 4 = 0) && (if b.1 % 2 = 1 then f u b c else f u c b)

/-- Check both orderings when reversing a mixed-parity move. -/
private def revC (f : Check) (u v d : A) : Bool :=
  inv f u v d && inv f v u d

/-- Check all ways to reverse an odd-pair move. -/
private def revD (f : Check) (u v d : A) : Bool :=
  f u (addA u (dbl v)) (dbl d) && f u (addA u (dbl d)) (dbl v) &&
  f v (addA v (dbl u)) (dbl d) && f v (addA v (dbl d)) (dbl u)

/-- Undo two mixed moves and check the resulting candidates. -/
private def closeC (past prev cur : List Row) (r : Row) : Bool :=
  revC (revC (audit past prev cur)) r.1 r.2.1 r.2.2
/-- Undo an odd-pair reply and then the initial mixed move. -/
private def closeD (past prev cur : List Row) (r : Row) : Bool :=
  revD (revC (audit past prev cur)) r.1 r.2.1 r.2.2

/-- Test every possible last reply to the chosen first move. -/
private def closed (past prev cur : List Row) : Bool :=
  cur.all (closeC past prev cur) && prev.all (closeD past prev cur)

private lemma sep {p q : Row} (t : ℕ) (h : apart p q) : ev t p ≠ ev t q := by
  simp only [apart, Bool.or_eq_true] at h
  simp only [ev, ne_eq, Prod.mk.injEq]
  rcases h with ((((h|h)|h)|h)|h)|h <;> have := less t h <;> omega

private lemma avoids {pool p} (t : ℕ) (h : escape pool p) :
    ∃ q ∈ moves (ev t p), ∀ r ∈ moves q, r ∉ evals t pool := by
  simp only [escape,Bool.and_eq_true,List.any_eq_true,List.all_eq_true] at h
  obtain ⟨hp,q,hq,hqo,hr⟩ := h
  rw [eval_moves t p hp]
  refine ⟨ev t q,List.mem_map_of_mem hq,?_⟩
  rw [eval_moves t q hqo]
  intro r m e
  obtain ⟨r,hm,rfl⟩ := List.mem_map.mp m
  obtain ⟨s,hs,he⟩ := List.mem_map.mp e
  exact sep t (hr _ hm _ hs) he.symm

private lemma add_val (t : ℕ) (a b : A) :
    val t (addA a b) = val t a + val t b := by
  simp only [val,addA,Nat.add_mul]
  omega

private lemma backward {a b c : ℕ} (hb : b % 2 = 1) (hc : c % 2 = 0)
    {t : ℕ} {f : Check} {u v d : A} (h : inv f u v d)
    (hu : val t u = a) (hv : val t v = if b < c then c-b else b-c)
    (hd : val t d = if b < c then 2*b else 2*c) :
    ∃ x y z, f x y z ∧ val t x = a ∧ val t y = b ∧ val t z = c := by
  simp only [inv,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨h4,hf⟩ := h
  have hh := halves t (a := d) (by omega)
  have hm : val t (half d) % 2 = (half d).1 % 2 := by
    have he : (half d).2 % 2 = 0 := by simp only [half]; omega
    simp [val,Nat.add_mod,Nat.mul_mod,he]
  split at hf
  · refine ⟨_,_,_,hf,hu,?_,?_⟩
    · split at hd <;> omega
    · rw [add_val]
      split at hd <;> rename_i e <;> simp [e] at hv <;> omega
  · refine ⟨_,_,_,hf,hu,?_,?_⟩
    · rw [add_val]
      split at hd <;> rename_i e <;> simp [e] at hv <;> omega
    · split at hd <;> omega

private lemma backC {a b c : ℕ} (hb : b % 2 = 1) (hc : c % 2 = 0)
    {t : ℕ} {f : Check} {u v d : A} (h : revC f u v d)
    (he : ev t (u,v,d) = cross a b c) :
    ∃ x y z, f x y z ∧ val t x = a ∧ val t y = b ∧ val t z = c := by
  obtain ⟨h₁,h₂⟩ := Bool.and_eq_true_iff.mp h
  simp only [ev,cross,pair] at he
  split at he <;> rename_i e <;> split at he <;> simp only [Prod.mk.injEq] at he
  · exact backward hb hc h₁ he.1 (by rw [ite_eq_left e];exact he.2.1)
      (by rw [ite_eq_left e];exact he.2.2)
  · exact backward hb hc h₂ he.2.1 (by rw [ite_eq_left e];exact he.1)
      (by rw [ite_eq_left e];exact he.2.2)
  · exact backward hb hc h₁ he.1 (by rw [ite_eq_right e];exact he.2.1)
      (by rw [ite_eq_right e];exact he.2.2)
  · exact backward hb hc h₂ he.2.1 (by rw [ite_eq_right e];exact he.1)
      (by rw [ite_eq_right e];exact he.2.2)

private lemma backD {a b c : ℕ} (ha : a % 2 = 1) (hb : b % 2 = 1)
    (hc : c % 2 = 0) (hab : a < b)
    {t : ℕ} {f : Check} {u v d : A} (h : revD f u v d)
    (he : ev t (u,v,d) = dropOdd a b c) :
    ∃ x y z, f x y z ∧ val t x = a ∧ val t y = b ∧ val t z = c := by
  simp only [revD,Bool.and_eq_true] at h
  obtain ⟨⟨⟨h₁,h₂⟩,h₃⟩,h₄⟩ := h
  simp only [ev,dropOdd,pair] at he
  split at he <;> split at he <;> simp only [Prod.mk.injEq] at he
  · exact ⟨_,_,_,h₁,he.1,by rw [add_val,twice];omega,by rw [twice];omega⟩
  · exact ⟨_,_,_,h₃,he.2.1,by rw [add_val,twice];omega,by rw [twice];omega⟩
  · exact ⟨_,_,_,h₂,he.1,by rw [add_val,twice];omega,by rw [twice];omega⟩
  · exact ⟨_,_,_,h₄,he.2.1,by rw [add_val,twice];omega,by rw [twice];omega⟩

/-- Reduced boards of total 3 times 2^s, with two odd counts listed first.
At s = 0 positivity forces the terminal triple. -/
def Level : ℕ → Board → Prop
  | 0, p => p = (1,1,1)
  | s+1, (a,b,c) => a % 2 = 1 ∧ b % 2 = 1 ∧ c % 2 = 0 ∧ 0 < c ∧
      a ≤ b ∧ a+b+c = 3 * 2^(s+1)

private lemma nextC {s a b c : ℕ} (ha : a%2 = 1) (hb : b%2 = 1) (hc : c%2 = 0)
    (hp : 0 < c) (ht : a+b+c = 3*2^(s+1)) :
    Level (s+1) (cross a b c) := by
  unfold cross pair
  split <;> split <;> rw [Level] <;> omega

private lemma nextD {s a b c : ℕ} (ha : a%2 = 1) (hb : b%2 = 1) (hc : c%2 = 0)
    (hp : 0 < c) (ht : a+b+c = 3*2^(s+1)) (hab : a < b) :
    Level s (dropOdd a b c) := by
  cases s with
  | zero =>
    change a+b+c = 6 at ht
    unfold dropOdd pair
    split <;> split <;> rw [Level] <;> simp only [Prod.mk.injEq] <;> omega
  | succ s =>
    rw [Nat.pow_succ] at ht
    have hx : 3 * 2^(s+1) = 3 * 2^s * 2 := by rw [Nat.pow_succ, Nat.mul_assoc]
    unfold dropOdd pair
    split <;> split <;> rw [Level] <;> omega

private lemma choices {a b c : ℕ} {q} (h : q ∈ moves (a,b,c)) :
    q = cross a b c ∨ q = cross b a c ∨ (a < b ∧ q = dropOdd a b c) := by
  simp only [moves] at h
  split at h
  · simp at h
  · split at h <;> simp_all
    exact h.imp_right Or.inl

private lemma level_next {s p q} (hp : Level s p) (hm : q ∈ moves p) :
    Level s q ∨ Level (s-1) q := by
  cases s with
  | zero =>
    rw [Level] at hp
    simp [hp,moves] at hm
  | succ s =>
    rcases p with ⟨a,b,c⟩
    rw [Level] at hp
    obtain ⟨ha,hb,hc,hp,_,ht⟩ := hp
    rcases choices hm with rfl|rfl|⟨hab,rfl⟩
    · exact .inl (nextC ha hb hc hp ht)
    · exact .inl (nextC hb ha hc hp (by omega))
    · exact .inr (nextD ha hb hc hp ht hab)

private lemma probe {past prev cur : List Row} {t a b c : ℕ} (hab : a ≤ b)
    (ha : a%2 = 1) (hc : c%2 = 0)
    {x y z : A} (h : revC (audit past prev cur) x y z)
    (e : ev t (x,y,z) = cross b a c)
    (all : ∀ q ∈ moves (a,b,c), ∃ r ∈ moves q, r ∈ evals t (cur ++ prev ++ past)) :
    (a,b,c) ∈ evals t cur := by
  obtain ⟨u,v,w,hok,hu,hv,hw⟩ := backC ha hc h e
  simp only [audit,Bool.or_eq_true,List.any_eq_true,beq_iff_eq] at hok
  have eq : ev t (v,u,w) = (a,b,c) := by simp [ev,hu,hv,hw]
  rcases hok with (l|⟨p,hp,rfl⟩)|he
  · have := less t l
    omega
  · exact List.mem_map.mpr ⟨_,hp,eq⟩
  · obtain ⟨q,hq,hno⟩ := avoids t he
    rw [eq] at hq
    obtain ⟨r,hr,hm⟩ := all q hq
    exact (hno _ hr hm).elim

private lemma completeAt {past prev cur : List Row} {t s : ℕ}
    (check : closed past prev cur)
    (ec : book (s+1) = evals t cur) (ep : book s = evals t prev)
    (ea : ∀ r, s ≠ 0 → r ∈ book (s-1) → r ∈ evals t past)
    {p} (hp : Level (s+1) p)
    (repl : ∀ q ∈ moves p, ∃ r ∈ moves q, ∀ i, Level i r → r ∈ book i) :
    p ∈ book (s+1) := by
  have all : ∀ q ∈ moves p, ∃ r ∈ moves q, r ∈ evals t (cur ++ prev ++ past) := by
    intro q hq
    obtain ⟨r,hr,mem⟩ := repl q hq
    refine ⟨r,hr,?_⟩
    simp only [evals,List.map_append,List.mem_append]
    rcases level_next hp hq with h|h
    · rcases level_next h hr with h|h
      · exact .inl (.inl (show r ∈ evals t cur from ec ▸ mem (s+1) h))
      · exact .inl (.inr (show r ∈ evals t prev from ep ▸ mem s h))
    · change Level s q at h
      rcases level_next h hr with h'|h'
      · exact .inl (.inr (show r ∈ evals t prev from ep ▸ mem s h'))
      · have hn : s ≠ 0 := by
          rintro rfl
          rw [Level] at h
          simp [h,moves] at hr
        exact .inr (ea r hn (mem _ h'))
  rcases p with ⟨a,b,c⟩
  rw [Level] at hp
  obtain ⟨ha,hb,hc,hpos,hab,ht⟩ := hp
  have hn : a ≠ c := by omega
  have hq : cross b a c ∈ moves (a,b,c) := by simp [moves,hn]
  obtain ⟨r,hr,mem⟩ := repl _ hq
  have hlevel : Level (s+1) (cross b a c) := nextC hb ha hc hpos (by omega)
  generalize eq : cross b a c = q at hr hlevel
  rcases q with ⟨i,j,k⟩
  rw [Level] at hlevel
  obtain ⟨hi,hj,hk,hpos',_,ht'⟩ := hlevel
  simp only [closed,Bool.and_eq_true,List.all_eq_true] at check
  rw [ec]
  have hc' {u v} (hu : u%2 = 1) (hv : v%2 = 1) (htv : u+v+k = 3*2^(s+1))
      (ee : cross b a c = (u,v,k) ∨ cross b a c = (v,u,k)) (er : r = cross u v k) :
      (a,b,c) ∈ evals t cur := by
    have hm := mem (s+1) (er.symm ▸ nextC hu hv hk hpos' htv)
    rw [ec] at hm
    obtain ⟨⟨x,y,z⟩,hm,he⟩ := List.mem_map.mp hm
    obtain ⟨x',y',z',hf,hx,hy,hz⟩ := backC hv hk (f := revC (audit past prev cur))
      (check.1 _ hm) (he.trans er)
    rcases ee with ee|ee
    · exact probe hab ha hc hf (by simp only [ee,ev,hx,hy,hz]) all
    · have hf' : revC (audit past prev cur) y' x' z' := by
        simpa only [revC,Bool.and_eq_true,and_comm] using hf
      exact probe hab ha hc hf' (by simp only [ee,ev,hx,hy,hz]) all
  rcases choices hr with h|h|⟨hij,h⟩
  · exact hc' hi hj ht' (.inl eq) h
  · exact hc' hj hi (by omega) (.inr eq) h
  · have hm := mem s (h.symm ▸ nextD hi hj hk hpos' ht' hij)
    rw [ep] at hm
    obtain ⟨⟨x,y,z⟩,hm,he⟩ := List.mem_map.mp hm
    obtain ⟨x',y',z',hf,hx,hy,hz⟩ := backD hi hj hk hij (f := revC (audit past prev cur))
      (check.2 _ hm) (he.trans h)
    exact probe hab ha hc hf (by simp only [eq,ev,hx,hy,hz]) all

private lemma joinAll {xs ys : List Row} {f : Row → Bool}
    (hx : xs.all f = true) (hy : ys.all f = true) : (xs ++ ys).all f = true := by
  simp [List.all_append,hx,hy]

section Validation
set_option Elab.async false
private lemma blockC1_0 : ((p1.drop 0).take 8).all (closeC [] p0 p1) = true := by decide +kernel
private lemma blockD1_0 : ((p0.drop 0).take 8).all (closeD [] p0 p1) = true := by decide +kernel
private lemma closed1 : closed [] p0 p1 := by
  simp only [closed, Bool.and_eq_true]
  constructor
  · exact blockC1_0
  · exact blockD1_0
private lemma blockC2_0 : ((p2.drop 0).take 8).all (closeC p0 p1 p2) = true := by decide +kernel
private lemma blockD2_0 : ((p1.drop 0).take 8).all (closeD p0 p1 p2) = true := by decide +kernel
private lemma closed2 : closed p0 p1 p2 := by
  simp only [closed, Bool.and_eq_true]
  constructor
  · exact blockC2_0
  · exact blockD2_0
private lemma blockC3_0 : ((p3.drop 0).take 8).all (closeC p1 p2 p3) = true := by decide +kernel
private lemma blockD3_0 : ((p2.drop 0).take 8).all (closeD p1 p2 p3) = true := by decide +kernel
private lemma closed3 : closed p1 p2 p3 := by
  simp only [closed, Bool.and_eq_true]
  constructor
  · exact blockC3_0
  · exact blockD3_0
private lemma blockC4_0 : ((p4.drop 0).take 8).all (closeC p2 p3 p4) = true := by decide +kernel
private lemma blockC4_8 : ((p4.drop 8).take 8).all (closeC p2 p3 p4) = true := by decide +kernel
private lemma blockD4_0 : ((p3.drop 0).take 8).all (closeD p2 p3 p4) = true := by decide +kernel
private lemma closed4 : closed p2 p3 p4 := by
  simp only [closed, Bool.and_eq_true]
  constructor
  · exact joinAll (xs := (p4.drop 0).take 8) (ys := p4.drop 8) blockC4_0 (
      blockC4_8)
  · exact blockD4_0
private lemma blockC5_0 : ((p5.drop 0).take 8).all (closeC p3 p4 p5) = true := by decide +kernel
private lemma blockC5_8 : ((p5.drop 8).take 8).all (closeC p3 p4 p5) = true := by decide +kernel
private lemma blockC5_16 : ((p5.drop 16).take 8).all (closeC p3 p4 p5) = true := by decide +kernel
private lemma blockD5_0 : ((p4.drop 0).take 8).all (closeD p3 p4 p5) = true := by decide +kernel
private lemma blockD5_8 : ((p4.drop 8).take 8).all (closeD p3 p4 p5) = true := by decide +kernel
private lemma closed5 : closed p3 p4 p5 := by
  simp only [closed, Bool.and_eq_true]
  constructor
  · exact joinAll (xs := (p5.drop 0).take 8) (ys := p5.drop 8) blockC5_0 (
      joinAll (xs := (p5.drop 8).take 8) (ys := p5.drop 16) blockC5_8 (
      blockC5_16))
  · exact joinAll (xs := (p4.drop 0).take 8) (ys := p4.drop 8) blockD5_0 (
      blockD5_8)
private lemma blockC6_0 : ((p6.drop 0).take 8).all (closeC p4 p5 p6) = true := by decide +kernel
private lemma blockC6_8 : ((p6.drop 8).take 8).all (closeC p4 p5 p6) = true := by decide +kernel
private lemma blockC6_16 : ((p6.drop 16).take 8).all (closeC p4 p5 p6) = true := by decide +kernel
private lemma blockC6_24 : ((p6.drop 24).take 8).all (closeC p4 p5 p6) = true := by decide +kernel
private lemma blockD6_0 : ((p5.drop 0).take 8).all (closeD p4 p5 p6) = true := by decide +kernel
private lemma blockD6_8 : ((p5.drop 8).take 8).all (closeD p4 p5 p6) = true := by decide +kernel
private lemma blockD6_16 : ((p5.drop 16).take 8).all (closeD p4 p5 p6) = true := by decide +kernel
private lemma closed6 : closed p4 p5 p6 := by
  simp only [closed, Bool.and_eq_true]
  constructor
  · exact joinAll (xs := (p6.drop 0).take 8) (ys := p6.drop 8) blockC6_0 (
      joinAll (xs := (p6.drop 8).take 8) (ys := p6.drop 16) blockC6_8 (
      joinAll (xs := (p6.drop 16).take 8) (ys := p6.drop 24) blockC6_16 (
      blockC6_24)))
  · exact joinAll (xs := (p5.drop 0).take 8) (ys := p5.drop 8) blockD6_0 (
      joinAll (xs := (p5.drop 8).take 8) (ys := p5.drop 16) blockD6_8 (
      blockD6_16))
private lemma blockC7_0 : ((p7.drop 0).take 8).all (closeC p5 p6 p7) = true := by decide +kernel
private lemma blockC7_8 : ((p7.drop 8).take 8).all (closeC p5 p6 p7) = true := by decide +kernel
private lemma blockC7_16 : ((p7.drop 16).take 8).all (closeC p5 p6 p7) = true := by decide +kernel
private lemma blockC7_24 : ((p7.drop 24).take 8).all (closeC p5 p6 p7) = true := by decide +kernel
private lemma blockD7_0 : ((p6.drop 0).take 8).all (closeD p5 p6 p7) = true := by decide +kernel
private lemma blockD7_8 : ((p6.drop 8).take 8).all (closeD p5 p6 p7) = true := by decide +kernel
private lemma blockD7_16 : ((p6.drop 16).take 8).all (closeD p5 p6 p7) = true := by decide +kernel
private lemma blockD7_24 : ((p6.drop 24).take 8).all (closeD p5 p6 p7) = true := by decide +kernel
private lemma closed7 : closed p5 p6 p7 := by
  simp only [closed, Bool.and_eq_true]
  constructor
  · exact joinAll (xs := (p7.drop 0).take 8) (ys := p7.drop 8) blockC7_0 (
      joinAll (xs := (p7.drop 8).take 8) (ys := p7.drop 16) blockC7_8 (
      joinAll (xs := (p7.drop 16).take 8) (ys := p7.drop 24) blockC7_16 (
      blockC7_24)))
  · exact joinAll (xs := (p6.drop 0).take 8) (ys := p6.drop 8) blockD7_0 (
      joinAll (xs := (p6.drop 8).take 8) (ys := p6.drop 16) blockD7_8 (
      joinAll (xs := (p6.drop 16).take 8) (ys := p6.drop 24) blockD7_16 (
      blockD7_24)))
private lemma blockC8_0 : ((p8.drop 0).take 8).all (closeC p6 p7 p8) = true := by decide +kernel
private lemma blockC8_8 : ((p8.drop 8).take 8).all (closeC p6 p7 p8) = true := by decide +kernel
private lemma blockC8_16 : ((p8.drop 16).take 8).all (closeC p6 p7 p8) = true := by decide +kernel
private lemma blockC8_24 : ((p8.drop 24).take 8).all (closeC p6 p7 p8) = true := by decide +kernel
private lemma blockD8_0 : ((p7.drop 0).take 8).all (closeD p6 p7 p8) = true := by decide +kernel
private lemma blockD8_8 : ((p7.drop 8).take 8).all (closeD p6 p7 p8) = true := by decide +kernel
private lemma blockD8_16 : ((p7.drop 16).take 8).all (closeD p6 p7 p8) = true := by decide +kernel
private lemma blockD8_24 : ((p7.drop 24).take 8).all (closeD p6 p7 p8) = true := by decide +kernel
private lemma closed8 : closed p6 p7 p8 := by
  simp only [closed, Bool.and_eq_true]
  constructor
  · exact joinAll (xs := (p8.drop 0).take 8) (ys := p8.drop 8) blockC8_0 (
      joinAll (xs := (p8.drop 8).take 8) (ys := p8.drop 16) blockC8_8 (
      joinAll (xs := (p8.drop 16).take 8) (ys := p8.drop 24) blockC8_16 (
      blockC8_24)))
  · exact joinAll (xs := (p7.drop 0).take 8) (ys := p7.drop 8) blockD8_0 (
      joinAll (xs := (p7.drop 8).take 8) (ys := p7.drop 16) blockD8_8 (
      joinAll (xs := (p7.drop 16).take 8) (ys := p7.drop 24) blockD8_16 (
      blockD8_24)))
private lemma blockC9_0 : ((c9.drop 0).take 8).all (closeC p7 p8 c9) = true := by decide +kernel
private lemma blockC9_8 : ((c9.drop 8).take 8).all (closeC p7 p8 c9) = true := by decide +kernel
private lemma blockC9_16 : ((c9.drop 16).take 8).all (closeC p7 p8 c9) = true := by decide +kernel
private lemma blockC9_24 : ((c9.drop 24).take 8).all (closeC p7 p8 c9) = true := by decide +kernel
private lemma blockD9_0 : ((p8.drop 0).take 8).all (closeD p7 p8 c9) = true := by decide +kernel
private lemma blockD9_8 : ((p8.drop 8).take 8).all (closeD p7 p8 c9) = true := by decide +kernel
private lemma blockD9_16 : ((p8.drop 16).take 8).all (closeD p7 p8 c9) = true := by decide +kernel
private lemma blockD9_24 : ((p8.drop 24).take 8).all (closeD p7 p8 c9) = true := by decide +kernel
private lemma closed9 : closed p7 p8 c9 := by
  simp only [closed, Bool.and_eq_true]
  constructor
  · exact joinAll (xs := (c9.drop 0).take 8) (ys := c9.drop 8) blockC9_0 (
      joinAll (xs := (c9.drop 8).take 8) (ys := c9.drop 16) blockC9_8 (
      joinAll (xs := (c9.drop 16).take 8) (ys := c9.drop 24) blockC9_16 (
      blockC9_24)))
  · exact joinAll (xs := (p8.drop 0).take 8) (ys := p8.drop 8) blockD9_0 (
      joinAll (xs := (p8.drop 8).take 8) (ys := p8.drop 16) blockD9_8 (
      joinAll (xs := (p8.drop 16).take 8) (ys := p8.drop 24) blockD9_16 (
      blockD9_24)))
private lemma blockC10_0 : ((c10.drop 0).take 8).all (closeC p8 c9 c10) = true := by decide +kernel
private lemma blockC10_8 : ((c10.drop 8).take 8).all (closeC p8 c9 c10) = true := by decide +kernel
private lemma blockC10_16 : ((c10.drop 16).take 8).all (closeC p8 c9 c10) = true := by decide +kernel
private lemma blockC10_24 : ((c10.drop 24).take 8).all (closeC p8 c9 c10) = true := by decide +kernel
private lemma blockD10_0 : ((c9.drop 0).take 8).all (closeD p8 c9 c10) = true := by decide +kernel
private lemma blockD10_8 : ((c9.drop 8).take 8).all (closeD p8 c9 c10) = true := by decide +kernel
private lemma blockD10_16 : ((c9.drop 16).take 8).all (closeD p8 c9 c10) = true := by decide +kernel
private lemma blockD10_24 : ((c9.drop 24).take 8).all (closeD p8 c9 c10) = true := by decide +kernel
private lemma closed10 : closed p8 c9 c10 := by
  simp only [closed, Bool.and_eq_true]
  constructor
  · exact joinAll (xs := (c10.drop 0).take 8) (ys := c10.drop 8) blockC10_0 (
      joinAll (xs := (c10.drop 8).take 8) (ys := c10.drop 16) blockC10_8 (
      joinAll (xs := (c10.drop 16).take 8) (ys := c10.drop 24) blockC10_16 (
      blockC10_24)))
  · exact joinAll (xs := (c9.drop 0).take 8) (ys := c9.drop 8) blockD10_0 (
      joinAll (xs := (c9.drop 8).take 8) (ys := c9.drop 16) blockD10_8 (
      joinAll (xs := (c9.drop 16).take 8) (ys := c9.drop 24) blockD10_16 (
      blockD10_24)))
private lemma blockC11_0 : ((p11.drop 0).take 8).all (closeC p9 p10 p11) = true := by decide +kernel
private lemma blockC11_8 : ((p11.drop 8).take 8).all (closeC p9 p10 p11) = true := by decide +kernel
private lemma blockC11_16 : ((p11.drop 16).take 8).all (closeC p9 p10 p11) = true := by decide +kernel
private lemma blockC11_24 : ((p11.drop 24).take 8).all (closeC p9 p10 p11) = true := by decide +kernel
private lemma blockD11_0 : ((p10.drop 0).take 8).all (closeD p9 p10 p11) = true := by decide +kernel
private lemma blockD11_8 : ((p10.drop 8).take 8).all (closeD p9 p10 p11) = true := by decide +kernel
private lemma blockD11_16 : ((p10.drop 16).take 8).all (closeD p9 p10 p11) = true := by decide +kernel
private lemma blockD11_24 : ((p10.drop 24).take 8).all (closeD p9 p10 p11) = true := by decide +kernel
private lemma closed11 : closed p9 p10 p11 := by
  simp only [closed, Bool.and_eq_true]
  constructor
  · exact joinAll (xs := (p11.drop 0).take 8) (ys := p11.drop 8) blockC11_0 (
      joinAll (xs := (p11.drop 8).take 8) (ys := p11.drop 16) blockC11_8 (
      joinAll (xs := (p11.drop 16).take 8) (ys := p11.drop 24) blockC11_16 (
      blockC11_24)))
  · exact joinAll (xs := (p10.drop 0).take 8) (ys := p10.drop 8) blockD11_0 (
      joinAll (xs := (p10.drop 8).take 8) (ys := p10.drop 16) blockD11_8 (
      joinAll (xs := (p10.drop 16).take 8) (ys := p10.drop 24) blockD11_16 (
      blockD11_24)))
end Validation

private lemma level_complete (s : ℕ) {p} (hp : Level (s+1) p)
    (repl : ∀ q ∈ moves p, ∃ r ∈ moves q, ∀ i, Level i r → r ∈ book i) :
    p ∈ book (s+1) := by
  cases s
  · exact completeAt (s := 0) (t := 0) closed1 rfl rfl (by simp) hp repl
  rename_i s
  cases s
  · exact completeAt (s := 1) (t := 0) closed2 rfl rfl (fun _ _ h => h) hp repl
  rename_i s
  cases s
  · exact completeAt (s := 2) (t := 0) closed3 rfl rfl (fun _ _ h => h) hp repl
  rename_i s
  cases s
  · exact completeAt (s := 3) (t := 0) closed4 rfl rfl (fun _ _ h => h) hp repl
  rename_i s
  cases s
  · exact completeAt (s := 4) (t := 0) closed5 rfl rfl (fun _ _ h => h) hp repl
  rename_i s
  cases s
  · exact completeAt (s := 5) (t := 0) closed6 rfl rfl (fun _ _ h => h) hp repl
  rename_i s
  cases s
  · exact completeAt (s := 6) (t := 0) closed7 rfl rfl (fun _ _ h => h) hp repl
  rename_i s
  cases s
  · exact completeAt (s := 7) (t := 0) closed8 rfl rfl (fun _ _ h => h) hp repl
  rename_i s
  cases s
  · exact completeAt (s := 8) (t := 0) closed9 zero9.symm rfl (fun _ _ h => h) hp repl
  rename_i s
  cases s
  · exact completeAt (s := 9) (t := 0) closed10 zero10.symm zero9.symm (fun _ _ h => h) hp repl
  rename_i s
  exact completeAt (s := s+10) (t := param s) closed11 (b11 s) (b10 s)
    (by intro r _ h; rw [← b9]; exact h) hp repl

/-- Exhaustiveness. Every genuine loss occurs in the table at its own level. -/
theorem loss_mem {p : Board} (h : Loses p) (s : ℕ) (hp : Level s p) :
    p ∈ book s := by
  induction h generalizing s with
  | done =>
    cases s with
    | zero => exact List.mem_cons_self
    | succ s => simp [Level] at hp
  | step p hn f _ ih =>
    cases s with
    | zero =>
      rw [Level] at hp
      simp [hp] at hn
    | succ s =>
      exact level_complete s hp (fun q hq => ⟨_,(f q hq).property, ih q hq⟩)

/-- The strict three-field game: equality is terminal. At a nonterminal
board the second player can force a win exactly on the table rows. -/
theorem losing_iff {s p} (hp : Level s p) : Loses p ↔ p ∈ book s :=
  ⟨fun h => loss_mem h s hp, listed_lose s p⟩

/-- The first player can force a win exactly when one move leads to
a listed position at the same or the next lower level. -/
theorem winning_iff {s p} (hp : Level s p) :
    Wins p ↔ ∃ q ∈ moves p, q ∈ book s ∨ q ∈ book (s-1) := by
  constructor
  · rintro ⟨q,hq,h⟩
    exact ⟨q,hq,(level_next hp hq).imp (loss_mem h s) (loss_mem h (s-1))⟩
  · rintro ⟨q,hq,h|h⟩ <;> exact move_wins hq h

/-- Every other nonterminal board is a draw under optimal play. -/
theorem drawing_iff {s p} (hp : Level s p) :
    Draws p ↔ (¬ ∃ q ∈ moves p, q ∈ book s ∨ q ∈ book (s-1)) ∧ p ∉ book s := by
  rw [Draws, winning_iff hp, losing_iff hp]

#print axioms losing_iff
#print axioms winning_iff
#print axioms drawing_iff

end D30X2
