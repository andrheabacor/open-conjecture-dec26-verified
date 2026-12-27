import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Data.Finset.Max
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

/-!
# Heron beanstalks, MathOverflow 515749

A disproof by an explicit homogeneous cycle, with small-seed obstructions. The closure
uses positive integer areas and permits repeated sides. Question 1 has a negative answer.
-/

namespace M6Mo515749Codex

/-- The polynomial form keeps subtraction out of natural-number arithmetic. -/
def IsArea (a b c k : ℕ) : Prop :=
  0 < k ∧ a < b + c ∧ b < a + c ∧ c < a + b ∧
    (4*k)^2 + (a^2+b^2+c^2)^2 = 4*(a^2*b^2+b^2*c^2+c^2*a^2)

theorem isArea_iff_heron (a b c k : ℕ) : IsArea a b c k ↔
    0 < k ∧ a < b+c ∧ b < a+c ∧ c < a+b ∧
      ((a : ℤ)+b+c)*(-(a : ℤ)+b+c)*((a : ℤ)-b+c)*((a : ℤ)+b-c) = 16*(k : ℤ)^2 := by
  unfold IsArea
  refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ =>
    and_congr_right fun _ => ?_
  constructor
  · intro h
    have e := congrArg (fun t : ℕ => (t : ℤ)) h
    push_cast at e
    linear_combination -e
  · intro h
    have e : (4*(k : ℤ))^2 + ((a : ℤ)^2+b^2+c^2)^2 =
        4*((a : ℤ)^2*b^2+(b : ℤ)^2*c^2+(c : ℤ)^2*a^2) := by
      linear_combination -h
    exact_mod_cast e

/-- Finite derivations from the interval of positive integers up to n. -/
inductive Grows (n : ℕ) : ℕ → Prop
  | base {x} : 0 < x → x ≤ n → Grows n x
  | area {a b c k} : Grows n a → Grows n b → Grows n c → IsArea a b c k → Grows n k

def HeronBeanstalk (n : ℕ) : Set ℕ := {k | Grows n k}

theorem Grows.mono {n m k : ℕ} (h : Grows n k) (hn : n ≤ m) : Grows m k := by
  induction h with
  | base ha hb => exact .base ha (le_trans hb hn)
  | area _ _ _ he i j k => exact .area i j k he

theorem IsArea.swap {a b c k : ℕ} (h : IsArea a b c k) : IsArea b a c k := by
  obtain ⟨hp, h₁, h₂, h₃, he⟩ := h
  exact ⟨hp, h₂, h₁, by omega, by linear_combination he⟩

theorem IsArea.flip {a b c k : ℕ} (h : IsArea a b c k) : IsArea a c b k := by
  obtain ⟨hp, h₁, h₂, h₃, he⟩ := h
  exact ⟨hp, by omega, h₃, h₂, by linear_combination he⟩

/-! ## A parity constraint after removing a common power of two -/

private def v (a : ℕ) := a.factorization 2

private theorem splitAt {a d : ℕ} (ha : 0 < a) (hd : d ≤ v a) :
    ∃ x, a = 2^d*x ∧ (Even x ↔ d < v a) := by
  have hp : Nat.Prime 2 := by norm_num
  obtain ⟨x, hx⟩ := (hp.pow_dvd_iff_le_factorization ha.ne').mpr hd
  refine ⟨x, hx, ?_⟩
  rw [even_iff_two_dvd, Nat.lt_iff_add_one_le, v,
    ← hp.pow_dvd_iff_le_factorization ha.ne', pow_succ, hx]
  exact ⟨fun h => Nat.mul_dvd_mul_left _ h,
    fun h => Nat.dvd_of_mul_dvd_mul_left (by positivity) h⟩

private theorem parityAux {u w t : ℕ} (h : u^2 + w^2 = 4*t) : Even w := by
  by_contra hn
  obtain ⟨j, hj⟩ := Nat.not_even_iff_odd.mp hn
  rcases Nat.even_or_odd u with ⟨i, hi⟩ | ⟨i, hi⟩ <;>
    rw [hj, hi] at h <;> ring_nf at h <;> omega

private theorem scaledParity {d x y z k : ℕ}
    (h : IsArea (2^d*x) (2^d*y) (2^d*z) k) :
    Even (x+y+z) := by
  obtain ⟨hk, _, _, _, he⟩ := h
  have e : (4*k)^2 + (2^d)^4 * (x^2+y^2+z^2)^2 =
      (2^d)^4 * (4*(x^2*y^2+y^2*z^2+z^2*x^2)) := by
    linear_combination he
  have hv : (2^d)^4 ∣ (4*k)^2 := by
    apply (Nat.dvd_add_iff_left (dvd_mul_right ((2^d)^4) ((x^2+y^2+z^2)^2))).mpr
    rw [e]
    exact dvd_mul_right _ _
  rw [← pow_mul, Nat.prime_two.pow_dvd_iff_le_factorization (by positivity),
    Nat.factorization_pow] at hv
  simp at hv
  have hw : 2^(d*2) ∣ 4*k :=
    (Nat.prime_two.pow_dvd_iff_le_factorization (by positivity)).mpr (by omega)
  rw [pow_mul] at hw
  obtain ⟨u, hu⟩ := hw
  have scaled : (2^d)^4 * (u^2+(x^2+y^2+z^2)^2) =
      (2^d)^4 * (4*(x^2*y^2+y^2*z^2+z^2*x^2)) := by
    rw [hu] at e
    linear_combination e
  have heven := parityAux (Nat.eq_of_mul_eq_mul_left (by positivity) scaled)
  simpa only [Nat.even_add, sq, Nat.even_mul, or_self] using heven

private theorem iso_lt {a b k : ℕ} (h : IsArea a a b k) : v a < v b := by
  by_contra! hle
  have ha : 0 < a := by have := h.2.2.2.1; omega
  have hb : 0 < b := by have := h.2.1; omega
  obtain ⟨x, hx, _⟩ := splitAt ha hle
  obtain ⟨y, hy, hy'⟩ := splitAt hb (le_refl (v b))
  have ev := scaledParity (show IsArea (2^v b*x) (2^v b*x) (2^v b*y) k by
    rw [← hx, ← hy]; exact h)
  have ey : Even y := by simpa only [Nat.even_add, iff_self, true_iff] using ev
  exact (lt_irrefl _) (hy'.mp ey)

private theorem triangle_min {a b c k : ℕ} (h : IsArea a b c k)
    (hab : v a ≤ v b) (hbc : v b ≤ v c) : v a = v b ∧ v b < v c := by
  have ha : 0 < a := by have := h.2.2.1; have := h.2.2.2.1; omega
  have hb : 0 < b := by have := h.2.1; have := h.2.2.2.1; omega
  have hc : 0 < c := by have := h.2.1; have := h.2.2.1; omega
  obtain ⟨x, hx, px⟩ := splitAt ha (le_refl (v a))
  obtain ⟨y, hy, py⟩ := splitAt hb hab
  obtain ⟨z, hz, pz⟩ := splitAt hc (le_trans hab hbc)
  have ev := scaledParity (show IsArea (2^v a*x) (2^v a*y) (2^v a*z) k by
    rw [← hx, ← hy, ← hz]; exact h)
  rw [Nat.even_add, Nat.even_add, px, py, pz] at ev
  omega

theorem no_two_orientations {a b j k : ℕ} (h : IsArea a a b j) (g : IsArea b b a k) : False :=
  lt_asymm (iso_lt h) (iso_lt g)

/-! ## A uniform obstruction for three distinct side lengths

Let X and Y denote the squared ratios to the third length.  The two
isosceles triangles sharing that base have normalised squared areas
4X - 1 and 4Y - 1. The possible third triangle leaves just three
nontrivial polynomials, none of which vanishes at a rational square.
-/

private def Avoids (x : ℚ) : Prop :=
  20*x-9 ≠ 0 ∧ 64*x^3-112*x^2+44*x-1 ≠ 0 ∧ 20*x^2-37*x+16 ≠ 0

private theorem modSeven :
    ∀ a b : ZMod 7,
      (20*a^2-9*b^2 = 0 ∨
       64*a^6-112*a^4*b^2+44*a^2*b^4-b^6 = 0 ∨
       20*a^4-37*a^2*b^2+16*b^4 = 0) → a = 0 ∧ b = 0 := by
  decide

private theorem avoids_sq (u : ℚ) : Avoids (u^2) := by
  have aux : ¬ ((20*(u.num : ℤ)^2-9*(u.den : ℤ)^2 = 0) ∨
      64*u.num^6-112*u.num^4*(u.den : ℤ)^2+44*u.num^2*(u.den : ℤ)^4-(u.den : ℤ)^6 = 0 ∨
      20*u.num^4-37*u.num^2*(u.den : ℤ)^2+16*(u.den : ℤ)^4 = 0) := by
    intro h
    have hz : (u.num : ZMod 7) = 0 ∧ (u.den : ZMod 7) = 0 := by
      apply modSeven
      rcases h with h|h|h
      · left
        have e := congrArg (fun z : ℤ => (z : ZMod 7)) h
        push_cast at e
        exact e
      · right; left
        have e := congrArg (fun z : ℤ => (z : ZMod 7)) h
        push_cast at e
        exact e
      · right; right
        have e := congrArg (fun z : ℤ => (z : ZMod 7)) h
        push_cast at e
        exact e
    have hn : 7 ∣ u.num.natAbs :=
      Int.natAbs_dvd_natAbs.mpr ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hz.1)
    have hd : 7 ∣ u.den := (ZMod.natCast_eq_zero_iff _ _).mp hz.2
    have hh := Nat.dvd_gcd hn hd
    rw [u.reduced.gcd_eq_one] at hh
    norm_num at hh
  refine ⟨fun h => aux (.inl ?_), fun h => aux (.inr (.inl ?_)), fun h => aux (.inr (.inr ?_))⟩
  · have e : 20*(u.num : ℚ)^2-9*(u.den : ℚ)^2 = 0 := by
      rw [← u.mul_den_eq_num]
      linear_combination (u.den : ℚ)^2 * h
    exact_mod_cast e
  · have e : 64*(u.num : ℚ)^6-112*(u.num : ℚ)^4*(u.den : ℚ)^2+
        44*(u.num : ℚ)^2*(u.den : ℚ)^4-(u.den : ℚ)^6 = 0 := by
      rw [← u.mul_den_eq_num]
      linear_combination (u.den : ℚ)^6 * h
    exact_mod_cast e
  · have e : 20*(u.num : ℚ)^4-37*(u.num : ℚ)^2*(u.den : ℚ)^2+16*(u.den : ℚ)^4 = 0 := by
      rw [← u.mul_den_eq_num]
      linear_combination (u.den : ℚ)^4 * h
    exact_mod_cast e

private def Third (x y h : ℚ) : Prop :=
  (4*x-y)*y = h ∨ (4*y-x)*x = h ∨ 4*y-(x-y-1)^2 = h

private theorem Third.swap {x y h : ℚ} (e : Third x y h) : Third y x h := by
  rcases e with g|g|g
  · exact .inr (.inl g)
  · exact .inl g
  · exact .inr (.inr (by linear_combination g))

private theorem thirdFirst {x y w : ℚ} (hy : 0 < y) (hw : 0 < w)
    (hny : y ≠ 1) (hn : Avoids y)
    (hu : 4*x-1 = w*x) (hv : 4*y-1 = w) (ht : Third x y (w*y)) : False := by
  have h : (5-4*y)*x = 1 := by linear_combination hu - x*hv
  have hnz : 4*y-1 ≠ 0 := hv.symm ▸ hw.ne'
  rw [← hv] at ht
  rcases ht with p|p|p
  · have q : y*(y-1)*(20*y-9) = 0 := by
      linear_combination (5-4*y)*p - 4*y*h
    exact (mul_ne_zero (mul_ne_zero hy.ne' (sub_ne_zero.mpr hny)) hn.1) q
  · have q : (y-1)*(64*y^3-112*y^2+44*y-1) = 0 := by
      linear_combination - (5-4*y)^2*p + (4*y*(5-4*y)-((5-4*y)*x+1))*h
    exact (mul_ne_zero (sub_ne_zero.mpr hny) hn.2.1) q
  · have q : (y-1)*(4*y-1)*(20*y^2-37*y+16) = 0 := by
      linear_combination - (5-4*y)^2*p + (2*(y+1)*(5-4*y)-((5-4*y)*x+1))*h
    exact (mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr hny) hnz) hn.2.2) q

private theorem thirdSecond {x y w : ℚ} (hx : 0 < x) (hy : 0 < y) (hw : 0 < w)
    (hnx : x ≠ 1) (hny : y ≠ 1)
    (hu : 4*x-1 = w*y) (hv : 4*y-1 = w) (ht : Third x y (w*x)) : False := by
  have h : 4*x = 4*y^2-y+1 := by linear_combination hu - y*hv
  have hnz : 4*y-1 ≠ 0 := hv.symm ▸ hw.ne'
  rw [← hv] at ht
  rcases ht with p|p|p
  · exact hny (by linear_combination h - 4*p)
  · have q : x*(x-1) = 0 := by linear_combination -p
    exact (mul_ne_zero hx.ne' (sub_ne_zero.mpr hnx)) q
  · have q : (y-1)*(4*y-1)*(4*y^2+11*y+5) = 0 := by
      linear_combination -16*p + (4*(2*(y+1)-(4*y-1))-(4*x+(4*y^2-y+1)))*h
    have hp : 0 < 4*y^2+11*y+5 := by positivity
    exact (mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr hny) hnz) hp.ne') q

private theorem twoCommon {x y w : ℚ} (hxy : x ≠ y) (hw : 0 < w)
    (h : (4*x-1 = w*x ∧ 4*y-1 = w*y) ∨ (4*x-1 = w*y ∧ 4*y-1 = w*x)) : False := by
  rcases h with ⟨a,b⟩|⟨a,b⟩
  · have e : (x-y)*(4-w) = 0 := by linear_combination a - b
    have g := (mul_eq_zero.mp e).resolve_left (sub_ne_zero.mpr hxy)
    have : (1 : ℚ) = 0 := by linear_combination x*g - a
    exact one_ne_zero this
  · have e : (x-y)*(4+w) = 0 := by linear_combination a - b
    exact (mul_ne_zero (sub_ne_zero.mpr hxy) (by positivity)) e


/-- All sides must come from the set. Multiplicity is unrestricted. -/
def Makes (s : Finset ℕ) (k : ℕ) : Prop :=
  ∃ x ∈ s, ∃ y ∈ s, ∃ z ∈ s, IsArea x y z k

def Replicates (s : Finset ℕ) (r : ℕ) : Prop :=
  ∀ a ∈ s, Makes s (r*a)

private theorem shapes {a b c k : ℕ} (hab : v a ≤ v b) (hbc : v b ≤ v c)
    (hm : Makes {a,b,c} k) :
    IsArea a a c k ∨ IsArea b b c k ∨
      (IsArea a a b k ∧ v a < v b) ∨ (IsArea a b c k ∧ v a = v b) := by
  obtain ⟨x,hx,y,hy,z,hz,h⟩ := hm
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy hz
  rcases hx with hx|hx|hx <;> rcases hy with hy|hy|hy <;>
    rcases hz with hz|hz|hz <;> subst x <;> subst y <;> subst z
  · exact False.elim ((lt_irrefl _) (iso_lt h))
  · exact .inr (.inr (.inl ⟨h, iso_lt h⟩))
  · exact .inl h
  · exact .inr (.inr (.inl ⟨h.flip, iso_lt h.flip⟩))
  · exact False.elim ((not_lt_of_ge hab) (iso_lt h.swap.flip))
  · exact .inr (.inr (.inr ⟨h, (triangle_min h hab hbc).1⟩))
  · exact .inl h.flip
  · exact .inr (.inr (.inr ⟨h.flip, (triangle_min h.flip hab hbc).1⟩))
  · exact False.elim ((not_lt_of_ge (le_trans hab hbc)) (iso_lt h.swap.flip))
  · exact .inr (.inr (.inl ⟨h.swap.flip, iso_lt h.swap.flip⟩))
  · exact False.elim ((not_lt_of_ge hab) (iso_lt h.flip))
  · exact .inr (.inr (.inr ⟨h.swap, (triangle_min h.swap hab hbc).1⟩))
  · exact False.elim ((not_lt_of_ge hab) (iso_lt h))
  · exact False.elim ((lt_irrefl _) (iso_lt h))
  · exact .inr (.inl h)
  · exact .inr (.inr (.inr ⟨h.flip.swap, (triangle_min h.flip.swap hab hbc).1⟩))
  · exact .inr (.inl h.flip)
  · exact False.elim ((not_lt_of_ge hbc) (iso_lt h.swap.flip))
  · exact .inl h.swap.flip
  · exact .inr (.inr (.inr ⟨h.swap.flip, (triangle_min h.swap.flip hab hbc).1⟩))
  · exact False.elim ((not_lt_of_ge (le_trans hab hbc)) (iso_lt h.flip))
  · exact .inr (.inr (.inr ⟨h.swap.flip.swap, (triangle_min h.swap.flip.swap hab hbc).1⟩))
  · exact .inr (.inl h.swap.flip)
  · exact False.elim ((not_lt_of_ge hbc) (iso_lt h.flip))
  · exact False.elim ((not_lt_of_ge (le_trans hab hbc)) (iso_lt h))
  · exact False.elim ((not_lt_of_ge hbc) (iso_lt h))
  · exact False.elim ((lt_irrefl _) (iso_lt h))

private def R (a c : ℕ) : ℚ := ((a : ℚ)/c)^2
private def W (r c : ℕ) : ℚ := 16*((r : ℚ)/c)^2

private theorem normArea {x y z r u c : ℕ} (hc : 0 < c) (he : IsArea x y z (r*u)) :
    4*(R x c*R y c+R y c*R z c+R z c*R x c) - (R x c+R y c+R z c)^2 =
      W r c*R u c := by
  have eqn := congrArg (fun t : ℕ => (t : ℚ)) he.2.2.2.2
  push_cast at eqn
  unfold R W
  have hcp : (c : ℚ) ≠ 0 := by positivity
  field_simp
  linear_combination -eqn

private def thirdArea (a b c : ℕ) : ℚ :=
  if v a < v b then (4*R a c-R b c)*R b c else 4*R b c-(R a c-R b c-1)^2

private theorem oneOfThree {a b c r u : ℕ} (hc : 0 < c) (hab : v a ≤ v b) (hbc : v b ≤ v c)
    (hm : Makes {a,b,c} (r*u)) :
    4*R a c-1 = W r c*R u c ∨ 4*R b c-1 = W r c*R u c ∨
      thirdArea a b c = W r c*R u c := by
  have hcc : R c c = 1 := by simp [R, show (c : ℚ) ≠ 0 by positivity]
  rcases shapes hab hbc hm with h|h|⟨h,hv⟩|⟨h,hv⟩
  · left
    have e := normArea hc h
    rw [hcc] at e
    linear_combination e
  · right; left
    have e := normArea hc h
    rw [hcc] at e
    linear_combination e
  · right; right
    simp only [thirdArea, hv, ↓reduceIte]
    linear_combination normArea hc h
  · right; right
    simp only [thirdArea, not_lt_of_ge hv.ge, ↓reduceIte]
    have e := normArea hc h
    rw [hcc] at e
    linear_combination e

private theorem assign {α : Type} {x y z u v h : α}
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (a : u = x ∨ v = x ∨ h = x) (b : u = y ∨ v = y ∨ h = y)
    (c : u = z ∨ v = z ∨ h = z) :
    (u = x ∧ v = y) ∨ (u = y ∧ v = x) ∨
    (u = x ∧ v = z ∧ h = y) ∨ (u = y ∧ v = z ∧ h = x) ∨
    (u = z ∧ v = y ∧ h = x) ∨ (u = z ∧ v = x ∧ h = y) := by
  grind

private theorem noAssignment {x y w t : ℚ} (hx : 0 < x) (hy : 0 < y)
    (hw : 0 < w) (hxy : x ≠ y) (hnx : x ≠ 1) (hny : y ≠ 1)
    (ax : Avoids x) (ay : Avoids y) (ht : Third x y t)
    (pa : 4*x-1 = w*x ∨ 4*y-1 = w*x ∨ t = w*x)
    (pb : 4*x-1 = w*y ∨ 4*y-1 = w*y ∨ t = w*y)
    (pc : 4*x-1 = w ∨ 4*y-1 = w ∨ t = w) : False := by
  have pxy : w*x ≠ w*y := fun e => hxy (mul_left_cancel₀ hw.ne' e)
  have pxz : w*x ≠ w := fun e => hnx (mul_left_cancel₀ hw.ne' (by simpa using e))
  have pyz : w*y ≠ w := fun e => hny (mul_left_cancel₀ hw.ne' (by simpa using e))
  rcases assign pxy pxz pyz pa pb pc with m|m|⟨u,g,h⟩|⟨u,g,h⟩|⟨u,g,h⟩|⟨u,g,h⟩
  · exact twoCommon hxy hw (.inl m)
  · exact twoCommon hxy hw (.inr m)
  · rw [h] at ht
    exact thirdFirst hy hw hny ay u g ht
  · rw [h] at ht
    exact thirdSecond hx hy hw hnx hny u g ht
  · rw [h] at ht
    exact thirdFirst hx hw hnx ax g u ht.swap
  · rw [h] at ht
    exact thirdSecond hy hx hw hny hnx g u ht.swap

private theorem R_inj {a b c : ℕ} (hc : 0 < c) (he : R a c = R b c) : a = b := by
  have hcp : (c : ℚ) ≠ 0 := by positivity
  unfold R at he
  field_simp at he
  exact Nat.pow_left_injective (by decide : (2 : ℕ) ≠ 0) (by exact_mod_cast he)

private theorem orderedThree {a b c r : ℕ} (hab : v a ≤ v b) (hbc : v b ≤ v c)
    (p : a ≠ b) (q : a ≠ c) (s : b ≠ c) (h : Replicates {a,b,c} r) : False := by
  have ma := h a (by simp)
  have mb := h b (by simp)
  have mc := h c (by simp)
  have pos : ∀ {t}, Makes {a,b,c} (r*t) → 0 < r ∧ 0 < t := by
    rintro t ⟨_,_,_,_,_,_,e⟩
    exact ⟨Nat.pos_of_mul_pos_right e.1, Nat.pos_of_mul_pos_left e.1⟩
  obtain ⟨hr,ha⟩ := pos ma
  have hb := (pos mb).2
  have hc := (pos mc).2
  have cc : R c c = 1 := by simp [R, show (c : ℚ) ≠ 0 by positivity]
  have pa := oneOfThree hc hab hbc ma
  have pb := oneOfThree hc hab hbc mb
  have pc := oneOfThree hc hab hbc mc
  rw [cc, mul_one] at pc
  have ht : Third (R a c) (R b c) (thirdArea a b c) := by
    unfold thirdArea
    split
    · exact .inl rfl
    · exact .inr (.inr rfl)
  exact noAssignment (x := R a c) (y := R b c) (w := W r c) (by unfold R; positivity) (by unfold R; positivity)
    (by unfold W; positivity) (fun e => p (R_inj hc e))
    (fun e => q (R_inj hc (e.trans cc.symm))) (fun e => s (R_inj hc (e.trans cc.symm)))
    (avoids_sq _) (avoids_sq _) ht pa pb pc

/-- No set of three distinct positive integers reproduces a common integer
multiple in one generation, allowing every scalene and isosceles orientation. -/
theorem no_three_element_seed {s : Finset ℕ} (hs : s.card = 3) (r : ℕ) :
    ¬ Replicates s r := by
  obtain ⟨a,b,c,p,q,t,rfl⟩ := Finset.card_eq_three.mp hs
  intro h
  have hperm {x y z : ℕ} (h₁ : v x ≤ v y) (h₂ : v y ≤ v z)
      (h₃ : x ≠ y) (h₄ : x ≠ z) (h₅ : y ≠ z)
      (e : ({x,y,z} : Finset ℕ) = {a,b,c}) : False :=
    orderedThree h₁ h₂ h₃ h₄ h₅ (e.symm ▸ h)
  rcases le_total (v a) (v b) with ab|ba
  · rcases le_total (v b) (v c) with bc|cb
    · exact orderedThree ab bc p q t h
    rcases le_total (v a) (v c) with ac|ca
    · exact hperm ac cb q p t.symm (by ext; simp only [Finset.mem_insert, Finset.mem_singleton]; grind)
    · exact hperm ca ab q.symm t.symm p (by ext; simp only [Finset.mem_insert, Finset.mem_singleton]; grind)
  · rcases le_total (v a) (v c) with ac|ca
    · exact hperm ba ac p.symm t q (by ext; simp only [Finset.mem_insert, Finset.mem_singleton]; grind)
    rcases le_total (v b) (v c) with bc|cb
    · exact hperm bc ca t p.symm q.symm (by ext; simp only [Finset.mem_insert, Finset.mem_singleton]; grind)
    · exact hperm cb ba t.symm q.symm p.symm (by ext; simp only [Finset.mem_insert, Finset.mem_singleton]; grind)


/-! ## Equal-depth derivations and arbitrary homogeneous periods -/

/-- Every leaf has the same depth. Values from an earlier layer cannot be
used in a later one without a fresh derivation at that depth. -/
inductive Layer (s : Finset ℕ) : ℕ → ℕ → Prop
  | leaf {x} : x ∈ s → Layer s 0 x
  | join {j a b c k} : Layer s j a → Layer s j b → Layer s j c →
      IsArea a b c k → Layer s (j+1) k

theorem layer_one {s : Finset ℕ} {k : ℕ} : Layer s 1 k ↔ Makes s k := by
  constructor
  · intro hl
    cases hl with
    | join h₁ h₂ h₃ he =>
      cases h₁ with
      | leaf h₁ =>
        cases h₂ with
        | leaf h₂ =>
          cases h₃ with
          | leaf h₃ => exact ⟨_,h₁,_,h₂,_,h₃,he⟩
  · rintro ⟨a,ha,b,hb,c,hc,he⟩
    exact .join (.leaf ha) (.leaf hb) (.leaf hc) he

private theorem IsArea.unique {a b c k j : ℕ}
    (h : IsArea a b c k) (g : IsArea a b c j) : k = j := by
  have e : (4*k)^2 = (4*j)^2 :=
    Nat.add_right_cancel (h.2.2.2.2.trans g.2.2.2.2.symm)
  exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 4)
    (Nat.pow_left_injective (by decide : (2 : ℕ) ≠ 0) e)

private theorem orderedPair {a b k : ℕ} (hab : v a ≤ v b)
    (h : Layer {a,b} 1 k) : IsArea a a b k := by
  have hm : Makes {a,b,b} k := by simpa using layer_one.mp h
  rcases shapes hab (le_refl _) hm with g|g|⟨g,_⟩|⟨g,_⟩
  · exact g
  · exact False.elim ((lt_irrefl _) (iso_lt g))
  · exact g
  · exact False.elim ((not_lt_of_ge hab) (iso_lt g.swap.flip))

private theorem uniquePair {s : Finset ℕ} (hs : s.card = 2) {u v' : ℕ}
    (hu : Layer s 1 u) (hv : Layer s 1 v') : u = v' := by
  obtain ⟨a,b,_,rfl⟩ := Finset.card_eq_two.mp hs
  rcases le_total (v a) (v b) with h|h
  · exact (orderedPair h hu).unique (orderedPair h hv)
  · rw [Finset.pair_comm] at hu hv
    exact (orderedPair h hu).unique (orderedPair h hv)

/-- A two-element starting set is already empty at homogeneous depth two. -/
theorem two_element_extinction {s : Finset ℕ} (hs : s.card = 2) (j k : ℕ) :
    ¬ Layer s (j+2) k := by
  induction j generalizing k with
  | zero =>
    intro h
    cases h with
    | join ha hb hc he =>
      rw [← uniquePair hs ha hb, ← uniquePair hs ha hc] at he
      exact (lt_irrefl _) (iso_lt he)
  | succ j ih =>
    intro h
    cases h with
    | join ha _ _ _ => exact ih _ ha

theorem no_two_element_cycle {s : Finset ℕ} (hs : s.card = 2)
    {r k : ℕ} (hr : 0 < r) (hk : 0 < k) :
    ¬ ∀ a ∈ s, Layer s k (r*a) := by
  intro h
  obtain ⟨a,b,hne,e⟩ := Finset.card_eq_two.mp hs
  have ha := h a (by simp [e])
  have hb := h b (by simp [e])
  rcases k with _|_|j
  · omega
  · exact hne (Nat.eq_of_mul_eq_mul_left hr (uniquePair hs ha hb))
  · exact two_element_extinction hs j _ ha

theorem IsArea.scale {a b c k : ℕ} (h : IsArea a b c k) {t : ℕ} (ht : 0 < t) :
    IsArea (t*a) (t*b) (t*c) (t^2*k) := by
  obtain ⟨hp,ha,hb,hc,e⟩ := h
  refine ⟨by positivity, ?_, ?_, ?_, ?_⟩
  · simpa only [mul_add] using Nat.mul_lt_mul_of_pos_left ha ht
  · simpa only [mul_add] using Nat.mul_lt_mul_of_pos_left hb ht
  · simpa only [mul_add] using Nat.mul_lt_mul_of_pos_left hc ht
  · linear_combination t^4 * e

/-- Scaling a complete layer of depth k raises the scale to the power 2^k. -/
theorem Layer.realise {s : Finset ℕ} {k x t n : ℕ} (h : Layer s k x)
    (ht : 0 < t) (hbase : ∀ a ∈ s, Grows n (t*a)) : Grows n (t^(2^k)*x) := by
  induction h with
  | leaf hx => simpa using hbase _ hx
  | @join j a b c d _ _ _ he ia ib ic =>
    rw [pow_succ, pow_mul]
    exact .area ia ib ic (he.scale (pow_pos ht _))

theorem infinite_of_integer_cycle {s : Finset ℕ} {k r : ℕ}
    (hs : s.Nonempty) (hpos : ∀ x ∈ s, 0 < x) (hr : 2 ≤ r)
    (hreturn : ∀ x ∈ s, Layer s k (r*x)) :
    ¬ (HeronBeanstalk (s.max' hs)).Finite := by
  let n := s.max' hs
  have growth : ∀ j : ℕ, ∃ t : ℕ, j < t ∧ ∀ a ∈ s, Grows n (t*a) := by
    intro j
    induction j with
    | zero =>
      refine ⟨1, by decide, fun a ha => ?_⟩
      rw [one_mul]
      exact .base (hpos a ha) (s.le_max' a ha)
    | succ j ih =>
      obtain ⟨t,ht,hmem⟩ := ih
      have hp : 0 < t := by omega
      refine ⟨t^(2^k)*r, ?_, fun a ha => ?_⟩
      · have h₁ : t ≤ t^(2^k) := by
          simpa using Nat.pow_le_pow_right hp (show 1 ≤ 2^k by exact Nat.one_le_pow k 2 (by decide))
        have h₂ := Nat.mul_le_mul_left (t^(2^k)) hr
        omega
      · rw [mul_assoc]
        exact (hreturn a ha).realise hp hmem
  intro hf
  obtain ⟨m,hm⟩ := hf.bddAbove
  obtain ⟨a,ha⟩ := hs
  obtain ⟨t,ht,hmem⟩ := growth m
  have h₁ : t*a ≤ m := hm (hmem a ha)
  have h₂ : t*1 ≤ t*a := Nat.mul_le_mul_left t (hpos a ha)
  omega

/-! ## Rational seeds and denominator clearing

A homogeneous cycle can use a different finite rational pool at each level.
The initial set is required to be nonempty. Reproduction at depth k need
only be by a positive rational factor, with no lower bound on that factor.
-/

def QArea (a b c k : ℚ) : Prop :=
  0 < k ∧ a < b+c ∧ b < a+c ∧ c < a+b ∧
    (4*k)^2+(a^2+b^2+c^2)^2 = 4*(a^2*b^2+b^2*c^2+c^2*a^2)

structure RationalCycle (A : ℕ → Finset ℚ) (k : ℕ) (μ : ℚ) : Prop where
  depth : 0 < k
  factor : 0 < μ
  inhabited : (A 0).Nonempty
  positive : ∀ j ≤ k, ∀ x ∈ A j, 0 < x
  step : ∀ j < k, ∀ x ∈ A (j+1),
    ∃ a ∈ A j, ∃ b ∈ A j, ∃ c ∈ A j, QArea a b c x
  returns : ∀ x ∈ A 0, μ*x ∈ A k

private def clearQ (t : ℕ) (x : ℚ) : ℕ := x.num.natAbs * (t / x.den)

private theorem clearQ_cast {t : ℕ} {x : ℚ} (hx : 0 < x) (hd : x.den ∣ t) :
    (clearQ t x : ℚ) = t*x := by
  have hp : 0 < (x.den : ℚ) := by exact_mod_cast x.den_pos
  have hnum : 0 ≤ (x.num : ℚ) := by rw [← x.mul_den_eq_num]; positivity
  have hn : 0 ≤ x.num := by exact_mod_cast hnum
  have he : (x.num.natAbs : ℚ) = (x.num : ℚ) := by
    rw [← Int.cast_natCast, Int.natAbs_of_nonneg hn]
  unfold clearQ
  rw [Nat.cast_mul, he, ← x.mul_den_eq_num]
  have e : ((t / x.den : ℕ) : ℚ) * (x.den : ℚ) = t := by exact_mod_cast Nat.div_mul_cancel hd
  linear_combination x * e

private theorem QArea.integral {a b c k : ℚ} (h : QArea a b c k)
    {u v w z t : ℕ} (ht : 0 < t)
    (hu : (u : ℚ) = t*a) (hv : (v : ℚ) = t*b) (hw : (w : ℚ) = t*c)
    (hz : (z : ℚ) = (t : ℚ)^2*k) : IsArea u v w z := by
  obtain ⟨hp,ha,hb,hc,e⟩ := h
  have htt : (0 : ℚ) < t := by exact_mod_cast ht
  have scaled : QArea u v w z := by
    rw [hu,hv,hw,hz]
    refine ⟨by positivity, ?_, ?_, ?_, ?_⟩
    · simpa only [mul_add] using mul_lt_mul_of_pos_left ha htt
    · simpa only [mul_add] using mul_lt_mul_of_pos_left hb htt
    · simpa only [mul_add] using mul_lt_mul_of_pos_left hc htt
    · linear_combination (t : ℚ)^4 * e
  unfold IsArea
  unfold QArea at scaled
  exact_mod_cast scaled

/-- Clear the denominators of the entire finite array at once, keeping
the cardinality and the exact return formula. -/
theorem RationalCycle.integral {A : ℕ → Finset ℚ} {k : ℕ} {μ : ℚ}
    (h : RationalCycle A k μ) :
    ∃ (s : Finset ℕ) (t r : ℕ), 0 < t ∧ 2 ≤ r ∧
      (r : ℚ) = (t : ℚ)^(2^k-1)*μ ∧ s.card = (A 0).card ∧
      (∀ x ∈ A 0, ∃ y ∈ s, (y : ℚ) = t*x) ∧
      (∀ a ∈ s, 0 < a) ∧ (∀ a ∈ s, Layer s k (r*a)) := by
  let total := insert μ ((Finset.range (k+1)).biUnion A)
  let f := ∏ x ∈ total, x.den
  have hf : 0 < f := Finset.prod_pos fun x _ => x.den_pos
  have hd : ∀ x ∈ total, x.den ∣ f :=
    fun x hx => Finset.dvd_prod_of_mem Rat.den hx
  let t := 2*f
  have ht : 0 < t := by unfold t; positivity
  have ht' : (0 : ℚ) < t := by exact_mod_cast ht
  have den : ∀ j ≤ k, ∀ x ∈ A j, x.den ∣ t := by
    intro j hj x hx
    have hx' : x ∈ total := Finset.mem_insert_of_mem <|
      Finset.mem_biUnion.mpr ⟨j, Finset.mem_range.mpr (Nat.lt_succ_of_le hj), hx⟩
    exact dvd_trans (hd _ hx') (dvd_mul_left f 2)
  have spec : ∀ j ≤ k, ∀ x ∈ A j,
      (clearQ (t^(2^j)) x : ℚ) = (t : ℚ)^(2^j)*x := by
    intro j hj x hx
    rw [clearQ_cast (h.positive j hj x hx) (dvd_trans (den j hj x hx)
      (dvd_pow_self _ (by positivity))), Nat.cast_pow]
  have spec0 : ∀ x ∈ A 0, (clearQ t x : ℚ) = t*x := by
    intro x hx
    exact clearQ_cast (h.positive 0 (Nat.zero_le _) x hx) (den 0 (Nat.zero_le _) x hx)
  let s := (A 0).image (clearQ t)
  have layer : ∀ j ≤ k, ∀ x ∈ A j, Layer s j (clearQ (t^(2^j)) x) := by
    intro j
    induction j with
    | zero =>
      intro _ x hx
      rw [pow_zero, pow_one]
      exact .leaf (Finset.mem_image_of_mem (clearQ t) hx)
    | succ j ih =>
      intro hj x hx
      obtain ⟨a,ha,b,hb,c,hc,e⟩ := h.step j hj x hx
      have le := Nat.le_of_succ_le hj
      refine .join (ih le a ha) (ih le b hb) (ih le c hc)
        (e.integral (t := t^(2^j)) (by positivity) ?_ ?_ ?_ ?_)
      · rw [Nat.cast_pow, spec j le a ha]
      · rw [Nat.cast_pow, spec j le b hb]
      · rw [Nat.cast_pow, spec j le c hc]
      · rw [Nat.cast_pow, spec _ hj x hx, pow_succ 2, pow_mul]
  have hμ : (clearQ f μ : ℚ) = (f : ℚ)*μ :=
    clearQ_cast h.factor (hd μ (Finset.mem_insert_self _ _))
  have mpos : 0 < clearQ f μ := by
    have h₁ : (0 : ℚ) < clearQ f μ := by rw [hμ]; exact mul_pos (by exact_mod_cast hf) h.factor
    exact_mod_cast h₁
  have he : 2 ≤ 2^k := by simpa using Nat.pow_le_pow_right (by decide : 0 < 2) h.depth
  let r := 2*clearQ f μ * t^(2^k-2)
  have hr : 2 ≤ r := by
    unfold r
    have h₁ := Nat.mul_le_mul_left (2*clearQ f μ) (Nat.one_le_pow (2^k-2) t ht)
    omega
  have hr' : (r : ℚ) = (t : ℚ)^(2^k-1)*μ := by
    unfold r
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow, hμ,
      show 2^k-1 = (2^k-2)+1 by omega, pow_succ]
    have tt : (t : ℚ) = 2*f := by simp [t]
    rw [tt]
    ring
  refine ⟨s,t,r,ht,hr,hr',?_,?_,?_,?_⟩
  · apply Finset.card_image_of_injOn
    intro a ha b hb e
    have e' := congrArg (fun n : ℕ => (n : ℚ)) e
    rw [spec0 a ha, spec0 b hb] at e'
    exact mul_left_cancel₀ ht'.ne' e'
  · intro x hx
    exact ⟨clearQ t x, Finset.mem_image_of_mem _ hx, spec0 x hx⟩
  · intro a ha
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp ha
    have hp : (0 : ℚ) < clearQ t x := by
      rw [spec0 x hx]
      exact mul_pos ht' (h.positive _ (Nat.zero_le _) x hx)
    exact_mod_cast hp
  · intro a ha
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp ha
    have hy := h.returns x hx
    have e : r * clearQ t x = clearQ (t^(2^k)) (μ*x) := by
      apply Nat.cast_injective (R := ℚ)
      rw [Nat.cast_mul, hr', spec0 x hx, spec _ (le_refl _) _ hy]
      have et : (t : ℚ)^(2^k-1)*t = (t : ℚ)^(2^k) := by
        rw [← pow_succ, show 2^k-1+1=2^k by omega]
      linear_combination (μ*x)*et
    rw [e]
    exact layer _ (le_refl _) _ hy

theorem infinite_of_rational_cycle {A : ℕ → Finset ℚ} {k : ℕ} {μ : ℚ}
    (h : RationalCycle A k μ) : ∃ n, ¬ (HeronBeanstalk n).Finite := by
  obtain ⟨s,_,_,_,hr,_,_,hmap,hpos,hrep⟩ := h.integral
  obtain ⟨x,hx⟩ := h.inhabited
  obtain ⟨y,hy,_⟩ := hmap x hx
  exact ⟨_,infinite_of_integer_cycle ⟨y,hy⟩ hpos hr hrep⟩

theorem no_rational_two_cycle {A : ℕ → Finset ℚ} {k : ℕ} {μ : ℚ}
    (hs : (A 0).card = 2) : ¬ RationalCycle A k μ := by
  intro h
  obtain ⟨s,_,r,_,hr,_,hc,_,_,hrep⟩ := h.integral
  exact no_two_element_cycle (hc.trans hs) (show 0 < r by omega) h.depth hrep

theorem no_rational_three_seed {A : ℕ → Finset ℚ} {μ : ℚ}
    (hs : (A 0).card = 3) : ¬ RationalCycle A 1 μ := by
  intro h
  obtain ⟨s,_,r,_,_,_,hc,_,_,hrep⟩ := h.integral
  exact no_three_element_seed (hc.trans hs) r (fun x hx => layer_one.mp (hrep x hx))


/-! ## A finite certificate for infinitude

Each row lists a target q followed by three side lengths. Its area must
equal r*q. The mask records targets by bit position. The proof below
covers every set bit, and checks each of the three side memberships
against the very same mask. Neither order nor uniqueness is assumed.
-/

private inductive Rows where
  | row (q a b c : ℕ)
  | pair (l r : Rows)

private def Rows.mask : Rows → ℕ
  | .row q _ _ _ => 2^q
  | .pair l r => l.mask ||| r.mask

private instance (a b c k : ℕ) : Decidable (IsArea a b c k) := by
  unfold IsArea
  infer_instance

private def Rows.check (bits n r : ℕ) : Rows → Bool
  | .row q a b c => decide (0 < q ∧ q ≤ n ∧
      bits.testBit a = true ∧ bits.testBit b = true ∧ bits.testBit c = true ∧ IsArea a b c (r*q))
  | .pair left right => left.check bits n r && right.check bits n r

private theorem Rows.sound {bits n r : ℕ} (w : Rows) (h : w.check bits n r = true)
    {q : ℕ} (hh : w.mask.testBit q = true) :
    0 < q ∧ q ≤ n ∧ ∃ a b c, bits.testBit a = true ∧ bits.testBit b = true ∧
      bits.testBit c = true ∧ IsArea a b c (r*q) := by
  induction w with
  | row t a b c =>
    simp only [Rows.mask, Nat.testBit_two_pow, decide_eq_true_eq] at hh
    subst q
    simp only [Rows.check, decide_eq_true_eq] at h
    exact ⟨h.1, h.2.1, a, b, c, h.2.2⟩
  | pair l r il ir =>
    simp only [Rows.mask, Nat.testBit_or, Bool.or_eq_true] at hh
    simp only [Rows.check, Bool.and_eq_true] at h
    exact hh.elim (il h.1) (ir h.2)

private def TableSet (w : Rows) (n : ℕ) : Finset ℕ :=
  (Finset.range (n+1)).filter (fun a => w.mask.testBit a = true)

private theorem table_certificate {w : Rows} {n r q : ℕ}
    (h : w.check w.mask n r = true) (hq : w.mask.testBit q = true) :
    (TableSet w n).Nonempty ∧ (∀ x ∈ TableSet w n, 0 < x ∧ x ≤ n) ∧
      Replicates (TableSet w n) r := by
  have mem : ∀ x, x ∈ TableSet w n ↔ w.mask.testBit x = true := by
    intro x
    simp only [TableSet, Finset.mem_filter, Finset.mem_range]
    exact ⟨And.right, fun hx => ⟨Nat.lt_succ_of_le (w.sound h hx).2.1, hx⟩⟩
  refine ⟨⟨q, (mem q).mpr hq⟩, ?_, ?_⟩
  · intro x hx
    have p := w.sound h ((mem x).mp hx)
    exact ⟨p.1, p.2.1⟩
  · intro x hx
    obtain ⟨_,_,a,b,c,ha,hb,hc,he⟩ := w.sound h ((mem x).mp hx)
    exact ⟨a,(mem a).mpr ha,b,(mem b).mpr hb,c,(mem c).mpr hc,he⟩

theorem infinite_of_replication {s : Finset ℕ} {n r : ℕ} (hn : s.Nonempty)
    (hb : ∀ x ∈ s, 0 < x ∧ x ≤ n) (hr : 2 ≤ r) (h : Replicates s r) :
    ¬ (HeronBeanstalk n).Finite := by
  have le : s.max' hn ≤ n := (hb _ (Finset.max'_mem s hn)).2
  have hi := infinite_of_integer_cycle (k := 1) hn (fun x hx => (hb x hx).1) hr
    (fun x hx => layer_one.mpr (h x hx))
  exact fun hf => hi (hf.subset (fun _ hx => Grows.mono hx le))

private def seedBlock0 : Rows :=
  (.pair (.pair (.pair (.pair (.row 350 700 910 910) (.row 530 650 1590 2000))
        (.pair (.row 650 780 2030 2650) (.row 700 1120 1750 2730)))
      (.pair (.pair (.row 750 750 1700 1750) (.row 780 1300 2380 3600))
        (.pair (.row 800 1480 1480 2800) (.row 812 910 1526 1624))))
    (.pair (.pair (.pair (.row 848 1092 3392 4420) (.row 875 1050 1400 1750))
        (.pair (.row 910 910 2800 3570) (.row 928 1400 6728 8112)))
      (.pair (.pair (.row 984 928 2460 3172) (.row 986 2117 3468 5551))
        (.pair (.row 1000 1000 1700 2100) (.row 1020 750 3640 4250)))))

private def seedBlock1 : Rows :=
  (.pair (.pair (.pair (.pair (.row 1050 910 2100 2590) (.row 1092 848 2220 2548))
        (.pair (.row 1120 1400 1400 1680) (.row 1148 812 2378 2550)))
      (.pair (.pair (.row 1200 1020 2000 2380) (.row 1218 1358 2030 3108))
        (.pair (.row 1225 1225 2555 3570) (.row 1275 1480 1530 1750))))
    (.pair (.pair (.pair (.row 1300 650 4640 5110) (.row 1358 1358 1708 2366))
        (.pair (.row 1400 1120 2100 2380) (.row 1450 1020 3050 3770)))
      (.pair (.pair (.row 1456 1456 1708 2436) (.row 1480 1480 1750 1950))
        (.pair (.row 1526 1590 1898 3052) (.row 1530 1785 2400 3975)))))

private def seedBlock2 : Rows :=
  (.pair (.pair (.pair (.pair (.row 1590 875 8427 9248) (.row 1624 1148 2436 2912))
        (.pair (.row 1680 700 4060 4200) (.row 1682 1682 1682 2320)))
      (.pair (.pair (.row 1696 1624 1768 2544) (.row 1700 1020 2870 3250))
        (.pair (.row 1708 530 9802 10248) (.row 1734 2074 4624 6630))))
    (.pair (.pair (.pair (.row 1750 1750 1750 2100) (.row 1768 1734 1750 2704))
        (.pair (.row 1776 1734 2072 3362) (.row 1785 1400 2590 3570)))
      (.pair (.pair (.row 1825 1480 2190 2210) (.row 1898 2028 2482 4250))
        (.pair (.row 1904 3598 3598 7140) (.row 1950 530 6890 7140)))))

private def seedBlock3 : Rows :=
  (.pair (.pair (.pair (.pair (.row 1972 1776 1972 3052) (.row 2000 1000 3500 3900))
        (.pair (.row 2023 1904 2023 2023) (.row 2028 1300 2704 3276)))
      (.pair (.pair (.row 2030 848 5978 6630) (.row 2072 1708 2072 2436))
        (.pair (.row 2074 2074 2366 4100) (.row 2100 2870 2870 5600))))
    (.pair (.pair (.pair (.row 2117 1950 2023 2117) (.row 2173 986 3731 3975))
        (.pair (.row 2184 1624 2380 3276) (.row 2190 1530 5110 6500)))
      (.pair (.pair (.row 2197 2184 2522 4394) (.row 2210 1700 2190 2870))
        (.pair (.row 2220 2590 3400 5850) (.row 2296 1148 4732 5600)))))

private def seedBlock4 : Rows :=
  (.pair (.pair (.pair (.pair (.row 2312 2516 2516 4760) (.row 2320 1000 3900 4060))
        (.pair (.row 2366 2366 2366 4368) (.row 2378 1680 2522 2522)))
      (.pair (.pair (.row 2380 1972 2028 2800) (.row 2400 2440 5440 7800))
        (.pair (.row 2436 2482 2482 4640) (.row 2440 1700 2440 3180))))
    (.pair (.pair (.pair (.row 2460 1450 2870 3060) (.row 2482 800 5329 5551))
        (.pair (.row 2516 2072 2210 2378) (.row 2520 2100 2100 2520)))
      (.pair (.pair (.row 2522 1358 3152 3250) (.row 2544 1972 2184 2756))
        (.pair (.row 2548 1708 2548 2800) (.row 2550 2000 2210 2590)))))

private def seedBlock5 : Rows :=
  (.pair (.pair (.pair (.pair (.row 2555 3625 3723 7252) (.row 2562 1904 2366 2562))
        (.pair (.row 2590 1950 2320 2590) (.row 2600 1000 4380 4420)))
      (.pair (.pair (.row 2650 1590 2870 2960) (.row 2704 1768 2600 2912))
        (.pair (.row 2730 1750 2730 2800) (.row 2738 1776 2738 2738))))
    (.pair (.pair (.pair (.row 2756 2756 7446 10150) (.row 2800 2380 2380 4200))
        (.pair (.row 2842 1708 2842 3570) (.row 2870 2028 2378 3094)))
      (.pair (.pair (.row 2886 350 13858 13872) (.row 2912 2184 2296 2800))
        (.pair (.row 2960 1700 2960 3180) (.row 2968 2544 2842 5002)))))

private def seedBlock6 : Rows :=
  (.pair (.pair (.pair (.pair (.row 3000 3250 3250 6300) (.row 3050 750 8540 9010))
        (.pair (.row 3052 2023 2555 3052) (.row 3060 2190 2400 3570)))
      (.pair (.pair (.row 3094 1456 3598 4046) (.row 3108 1148 4550 4662))
        (.pair (.row 3125 1750 3125 3125) (.row 3152 1950 2738 3152))))
    (.pair (.pair (.pair (.row 3172 2522 3944 6222) (.row 3180 1200 6500 7420))
        (.pair (.row 3250 1300 4250 4250) (.row 3276 1776 3180 3276)))
      (.pair (.pair (.row 3360 2520 2800 4760) (.row 3362 1148 5002 5330))
        (.pair (.row 3364 2320 2436 3364) (.row 3367 2023 2800 3367)))))

private def seedBlock7 : Rows :=
  (.pair (.pair (.pair (.pair (.row 3392 984 5800 5936) (.row 3400 2960 5110 7930))
        (.pair (.row 3468 1904 3060 3604) (.row 3480 1700 3480 4100)))
      (.pair (.pair (.row 3500 2100 2800 3500) (.row 3538 1950 3052 3538))
        (.pair (.row 3549 2184 3094 4550) (.row 3570 5075 5075 10080))))
    (.pair (.pair (.pair (.row 3598 2738 3598 6000) (.row 3600 2400 2520 3480))
        (.pair (.row 3604 1696 4046 5070) (.row 3625 1950 3125 3625)))
      (.pair (.pair (.row 3640 1750 3570 3640) (.row 3654 1218 6300 7098))
        (.pair (.row 3721 2440 2562 3538) (.row 3723 2482 2968 4770)))))

private def seedBlock8 : Rows :=
  (.pair (.pair (.pair (.pair (.row 3731 2296 2886 3050) (.row 3770 2028 3598 4930))
        (.pair (.row 3808 2100 3052 3808) (.row 3822 1682 3822 4100)))
      (.pair (.pair (.row 3900 2870 3000 5330) (.row 3944 928 7300 7548))
        (.pair (.row 3975 1590 4250 4760) (.row 4046 2380 3094 3094))))
    (.pair (.pair (.pair (.row 4056 2756 2756 2912) (.row 4060 780 13804 14416))
        (.pair (.row 4100 2460 2960 4420) (.row 4148 2320 3052 4148)))
      (.pair (.pair (.row 4182 1526 4624 5002) (.row 4200 2590 2730 3640))
        (.pair (.row 4250 4250 6000 10150) (.row 4368 2072 4732 6300)))))

private def seedBlock9 : Rows :=
  (.pair (.pair (.pair (.pair (.row 4380 2555 3600 5525) (.row 4394 2197 3367 3900))
        (.pair (.row 4420 3050 3050 5460) (.row 4440 2220 3500 4640)))
      (.pair (.pair (.row 4550 2730 2870 3500) (.row 4624 2312 3400 3808))
        (.pair (.row 4640 1700 4640 5180) (.row 4662 2562 3108 3654))))
    (.pair (.pair (.pair (.row 4732 2912 3094 3094) (.row 4760 2380 3500 3640))
        (.pair (.row 4770 1950 4770 6000) (.row 4875 2800 3125 4875)))
      (.pair (.pair (.row 4930 2550 3250 4060) (.row 5000 2100 4100 5000))
        (.pair (.row 5002 2650 3172 4182) (.row 5040 2520 3360 4200)))))

private def seedBlock10 : Rows :=
  (.pair (.pair (.pair (.pair (.row 5050 3180 5050 7930) (.row 5070 1950 4420 4550))
        (.pair (.row 5075 2555 3570 5075) (.row 5100 2960 3060 3500)))
      (.pair (.pair (.row 5110 5110 5180 10150) (.row 5180 5950 7800 13690))
        (.pair (.row 5329 2555 5329 7446) (.row 5330 1275 7175 7540))))
    (.pair (.pair (.pair (.row 5406 2366 4100 5406) (.row 5440 3000 3052 4148))
        (.pair (.row 5460 2030 4550 4760) (.row 5490 2436 5490 7446)))
      (.pair (.pair (.row 5525 3250 5406 8344) (.row 5551 2197 5978 7685))
        (.pair (.row 5600 2800 3640 3640) (.row 5618 2756 5406 7738)))))

private def seedBlock11 : Rows :=
  (.pair (.pair (.pair (.pair (.row 5800 2440 4060 5100) (.row 5850 3180 3570 5850))
        (.pair (.row 5936 2968 4732 7140) (.row 5945 5800 6150 11830)))
      (.pair (.pair (.row 5950 2870 3570 4060) (.row 5978 4368 5978 10150))
        (.pair (.row 6000 2400 4250 4550) (.row 6150 2320 6150 7930))))
    (.pair (.pair (.pair (.row 6205 1825 18655 20400) (.row 6222 2704 4046 5490))
        (.pair (.row 6240 2800 3944 4056) (.row 6253 2886 6890 9464)))
      (.pair (.pair (.row 6300 3360 3570 3570) (.row 6344 1708 6253 6375))
        (.pair (.row 6375 3125 4100 6375) (.row 6500 2960 3900 4060)))))

private def seedBlock12 : Rows :=
  (.pair (.pair (.pair (.pair (.row 6630 3250 3570 4100) (.row 6660 2550 4440 4770))
        (.pair (.row 6728 3364 3364 4640) (.row 6800 2600 4760 6240)))
      (.pair (.pair (.row 6825 2555 5180 6825) (.row 6890 3570 4100 6890))
        (.pair (.row 7000 3500 3500 4200) (.row 7072 2968 4056 4624))))
    (.pair (.pair (.pair (.row 7098 3367 3549 4732) (.row 7140 2800 5180 7140))
        (.pair (.row 7175 2030 5945 6375) (.row 7252 3108 7420 10192)))
      (.pair (.pair (.row 7300 2960 4380 4420) (.row 7420 1225 12025 12720))
        (.pair (.row 7446 2482 5040 5618) (.row 7462 3052 7462 10150)))))

private def seedBlock13 : Rows :=
  (.pair (.pair (.pair (.pair (.row 7540 3360 3770 5050) (.row 7548 2516 5618 7098))
        (.pair (.row 7685 2555 6000 7685) (.row 7738 2173 6205 7098)))
      (.pair (.pair (.row 7800 3250 4060 5490) (.row 7930 3604 3721 4875))
        (.pair (.row 8092 3808 4046 4046) (.row 8112 2184 6344 7072))))
    (.pair (.pair (.pair (.row 8125 3050 4550 5000) (.row 8344 2366 8344 10150))
        (.pair (.row 8427 2968 4770 5618) (.row 8540 2555 6825 8540)))
      (.pair (.pair (.row 8700 2320 6500 7420) (.row 8880 5850 7930 13600))
        (.pair (.row 9010 2100 7930 9010) (.row 9248 3944 3944 5440)))))

private def seedBlock14 : Rows :=
  (.pair (.pair (.pair (.pair (.row 9250 3125 6825 9250) (.row 9434 1776 9434 10150))
        (.pair (.row 9464 3640 4732 4732) (.row 9802 3052 7446 9802)))
      (.pair (.pair (.row 10080 4200 4200 5040) (.row 10140 3770 4550 6240))
        (.pair (.row 10150 2030 10500 11830) (.row 10192 2548 7000 8092))))
    (.pair (.pair (.pair (.row 10248 3822 6344 9434) (.row 10500 1750 10150 10500))
        (.pair (.row 10660 5180 6000 10660) (.row 11830 4550 4550 5460)))
      (.pair (.pair (.row 12025 5330 9250 14280) (.row 12720 2400 13000 14840))
        (.pair (.row 13000 3125 13000 15725) (.row 13600 4440 5440 5800)))))

private def seedBlock15 : Rows :=
  (.pair (.pair (.pair (.row 13690 2590 8880 9250) (.row 13804 3808 7462 10150))
      (.pair (.row 13858 3731 6253 7072)
        (.pair (.row 13872 3468 6800 8092) (.row 14280 2380 10150 10150))))
    (.pair (.pair (.row 14416 3392 8092 10140) (.row 14840 2870 8700 9010))
      (.pair (.row 15725 5180 5525 5945)
        (.pair (.row 18655 4380 7175 8125) (.row 20400 5800 6660 10660)))))

private def seedTable : Rows :=
  (.pair (.pair (.pair (.pair seedBlock0 seedBlock1)
        (.pair seedBlock2 seedBlock3))
      (.pair (.pair seedBlock4 seedBlock5)
        (.pair seedBlock6 seedBlock7)))
    (.pair (.pair (.pair seedBlock8 seedBlock9)
        (.pair seedBlock10 seedBlock11))
      (.pair (.pair seedBlock12 seedBlock13)
        (.pair seedBlock14 seedBlock15))))

private theorem checked : seedTable.check seedTable.mask 20400 840 = true := by
  decide +kernel

/-- A concrete one-step witness: every 840·q is generated by the seed itself. -/
theorem scaling_seed_840 :
    ∃ s : Finset ℕ, s.Nonempty ∧ (∀ x ∈ s, 0 < x ∧ x ≤ 20400) ∧ Replicates s 840 := by
  exact ⟨TableSet seedTable 20400, table_certificate checked
    (q := 350) (by decide +kernel)⟩

/-- The beanstalk from 1 through 20400 is infinite. -/
theorem heronBeanstalk_20400_infinite : ¬ (HeronBeanstalk 20400).Finite := by
  obtain ⟨_,hn,hb,he⟩ := scaling_seed_840
  exact infinite_of_replication hn hb (by decide) he

/-- Negative answer to Question 1 of MathOverflow 515749. -/
theorem mathoverflow_515749_disproved : ∃ n, ¬ (HeronBeanstalk n).Finite :=
  ⟨20400, heronBeanstalk_20400_infinite⟩

theorem not_all_finite : ¬ ∀ n : ℕ, 1 ≤ n → (HeronBeanstalk n).Finite :=
  fun h => heronBeanstalk_20400_infinite (h 20400 (by decide))


/-! ## A smaller starting interval

Only the repeating block needs to be homogeneous. The initial derivations
can combine earlier values freely. A mask names a set of unscaled lengths.
Realised n d m says that each *positive* set bit q represents d*q in H_n.
-/

private def Realised (n d m : ℕ) : Prop :=
  ∀ q, 0 < q → m.testBit q = true → Grows n (d*q)

private theorem initial {n d b : ℕ} (hd : 0 < d) (hb : d*b ≤ n) :
    Realised n d (2^(b+1)-1) := by
  intro q hq h
  rw [Nat.testBit_two_pow_sub_one, decide_eq_true_eq] at h
  exact .base (Nat.mul_pos hd hq) (le_trans (Nat.mul_le_mul_left d (Nat.le_of_lt_succ h)) hb)

private theorem Realised.union {n d u v : ℕ} (a : Realised n d u) (b : Realised n d v) :
    Realised n d (u ||| v) := by
  intro q hq hm
  rw [Nat.testBit_or, Bool.or_eq_true] at hm
  exact hm.elim (a q hq) (b q hq)

private theorem Realised.next {w : Rows} {n d u b r : ℕ}
    (a : Realised n d u) (hd : 0 < d) (h : w.check u b r = true) :
    Realised n (d^2*r) w.mask := by
  intro q _ hq
  obtain ⟨_,_,x,y,z,hx,hy,hz,he⟩ := w.sound h hq
  have ha := he.2.1
  have hb := he.2.2.1
  have hc := he.2.2.2.1
  rw [mul_assoc]
  exact .area (a x (by omega) hx) (a y (by omega) hy) (a z (by omega) hz) (he.scale hd)

private theorem realised_infinite {w : Rows} {n d r b q : ℕ}
    (h : w.check w.mask b r = true) (hr : 2 ≤ r) (hq : w.mask.testBit q = true)
    (hd : 0 < d) (base : Realised n d w.mask) :
    ¬ (HeronBeanstalk n).Finite := by
  have hpos := (w.sound h hq).1
  have grow : ∀ j : ℕ, ∃ t : ℕ, j < t ∧ Realised n t w.mask := by
    intro j
    induction j with
    | zero => exact ⟨d,hd,base⟩
    | succ j ih =>
      obtain ⟨t,ht,hp⟩ := ih
      have ht' : 0 < t := by omega
      have h₁ : t ≤ t^2 := by simpa using Nat.pow_le_pow_right ht' (by decide : 1 ≤ 2)
      have h₂ := Nat.mul_le_mul_left (t^2) hr
      exact ⟨t^2*r, by omega, hp.next ht' h⟩
  intro hf
  obtain ⟨M,hM⟩ := hf.bddAbove
  obtain ⟨t,ht,hm⟩ := grow M
  have hub : t*q ≤ M := hM (hm q hpos hq)
  have hlo := Nat.mul_le_mul_left t (show 1 ≤ q from hpos)
  omega

private def initialMask : ℕ := 2^(3649+1)-1

private theorem initial_ok : Realised 3649 1 initialMask :=
  initial (b := 3649) (by decide) (by decide)

private def stage1Block0 : Rows :=
  (.pair (.pair (.row 3654 175 204 377)
      (.pair (.row 3750 75 100 125) (.row 4200 70 125 125)))
    (.pair (.pair (.row 4440 89 111 170) (.row 4680 102 104 106))
      (.pair (.row 6786 29 757 780) (.row 8814 339 340 677))))

private def stage1Table : Rows :=
  stage1Block0

private theorem stage1_checked : stage1Table.check initialMask 40000 1 = true := by
  decide +kernel

private def stage1Mask : ℕ := initialMask ||| stage1Table.mask

private theorem stage1_supplied : Realised 3649 1 stage1Mask :=
  initial_ok.union (initial_ok.next (by decide) stage1_checked)

private def stage2Block0 : Rows :=
  (.pair (.pair (.pair (.pair (.row 274 274 1374 1640) (.row 348 298 1168 1450))
        (.pair (.row 656 200 1476 1604) (.row 742 377 901 1172)))
      (.pair (.pair (.row 832 520 576 776) (.row 870 360 2262 2598))
        (.pair (.row 890 477 1157 1570) (.row 904 226 3400 3606))))
    (.pair (.pair (.pair (.row 928 444 754 850) (.row 986 519 901 1300))
        (.pair (.row 1022 949 2559 3500) (.row 1036 481 1224 1625)))
      (.pair (.pair (.row 1060 156 2594 2650) (.row 1066 533 725 848))
        (.pair (.row 1165 466 915 949) (.row 1168 674 730 1224)))))

private def stage2Block1 : Rows :=
  (.pair (.pair (.pair (.pair (.row 1183 689 689 1170) (.row 1190 623 1405 1972))
        (.pair (.row 1192 325 2262 2533) (.row 1230 615 732 867)))
      (.pair (.pair (.row 1246 377 1314 1513) (.row 1248 522 1086 1464))
        (.pair (.row 1312 656 900 1396) (.row 1352 1066 1066 2080))))
    (.pair (.pair (.pair (.row 1378 365 1808 2067) (.row 1480 725 740 1095))
        (.pair (.row 1484 530 1158 1492) (.row 1508 585 928 1097)))
      (.pair (.pair (.row 1515 1227 1515 2712) (.row 1526 763 1044 1681))
        (.pair (.row 1544 578 964 1158) (.row 1547 757 757 936)))))

private def stage2Block2 : Rows :=
  (.pair (.pair (.pair (.pair (.row 1582 1582 2041 3609) (.row 1586 732 901 1417))
        (.pair (.row 1590 481 1321 1590) (.row 1616 674 876 1010)))
      (.pair (.pair (.row 1624 738 812 970) (.row 1680 720 894 1326))
        (.pair (.row 1684 485 1684 2041) (.row 1700 530 1170 1360))))
    (.pair (.pair (.pair (.row 1708 488 1263 1385) (.row 1722 738 888 1326))
        (.pair (.row 1744 544 1308 1636) (.row 1750 520 1230 1250)))
      (.pair (.pair (.row 1762 881 962 1681) (.row 1764 750 882 1308))
        (.pair (.row 1768 724 884 1200) (.row 1776 732 888 1044)))))

private def stage2Block3 : Rows :=
  (.pair (.pair (.pair (.pair (.row 1780 890 970 1700) (.row 1788 507 1788 2175))
        (.pair (.row 1802 724 901 1095) (.row 1850 410 1625 1665)))
      (.pair (.pair (.row 1898 730 1514 2136) (.row 1904 772 928 1020))
        (.pair (.row 1908 780 954 1446) (.row 1972 867 925 928))))
    (.pair (.pair (.pair (.row 2000 900 1000 1700) (.row 2009 360 2009 2041))
        (.pair (.row 2023 901 901 1530) (.row 2030 807 1010 1547)))
      (.pair (.pair (.row 2037 776 2639 3375) (.row 2040 780 954 1326))
        (.pair (.row 2044 481 1533 1636) (.row 2091 750 1119 1599)))))

private def stage2Block4 : Rows :=
  (.pair (.pair (.pair (.pair (.row 2117 949 984 1717) (.row 2125 850 905 1305))
        (.pair (.row 2132 1025 1172 2067) (.row 2172 848 962 1086)))
      (.pair (.pair (.row 2184 544 2214 2650) (.row 2226 477 2192 2525))
        (.pair (.row 2240 812 1000 1212) (.row 2296 578 1480 1722))))
    (.pair (.pair (.pair (.row 2320 1321 2320 3609) (.row 2336 724 1168 1308))
        (.pair (.row 2359 337 2521 2534) (.row 2378 801 1189 1700)))
      (.pair (.pair (.row 2384 1192 1530 2642) (.row 2405 481 1810 1921))
        (.pair (.row 2422 679 1371 1730) (.row 2436 674 1332 1358)))))

private def stage2Block5 : Rows :=
  (.pair (.pair (.pair (.pair (.row 2440 949 976 1125) (.row 2450 735 1360 1825))
        (.pair (.row 2460 850 2460 3250) (.row 2471 706 1275 1549)))
      (.pair (.pair (.row 2482 949 1326 2105) (.row 2492 623 2281 2792))
        (.pair (.row 2496 936 1068 1068) (.row 2500 925 975 1300))))
    (.pair (.pair (.pair (.row 2520 870 1044 1326) (.row 2525 505 2120 2425))
        (.pair (.row 2533 1237 1490 2637) (.row 2534 724 2221 2847)))
      (.pair (.pair (.row 2544 724 1272 1396) (.row 2550 580 1625 1845))
        (.pair (.row 2555 865 1230 1825) (.row 2562 725 1281 1396)))))

private def stage2Block6 : Rows :=
  (.pair (.pair (.pair (.pair (.row 2583 861 1086 1455) (.row 2624 520 1832 1968))
        (.pair (.row 2625 750 1275 1575) (.row 2652 867 1125 1272)))
      (.pair (.pair (.row 2716 738 1358 1396) (.row 2730 750 1314 1464))
        (.pair (.row 2738 888 1258 1850) (.row 2756 738 1378 1700))))
    (.pair (.pair (.pair (.row 2768 962 1038 1460) (.row 2770 554 2824 3270))
        (.pair (.row 2788 962 1044 1394) (.row 2800 765 1565 2080)))
      (.pair (.pair (.row 2828 606 1684 1750) (.row 2842 812 1267 1575))
        (.pair (.row 2856 888 1305 1887) (.row 2870 565 1845 2000)))))

private def stage2Block7 : Rows :=
  (.pair (.pair (.pair (.pair (.row 2880 360 3000 3120) (.row 2910 725 1455 1700))
        (.pair (.row 2912 780 1544 2044) (.row 2941 519 3001 3400)))
      (.pair (.pair (.row 2958 870 1299 1299) (.row 2960 656 1625 1769))
        (.pair (.row 3000 900 1200 1500) (.row 3026 848 1513 2089))))
    (.pair (.pair (.pair (.row 3034 1697 1697 3330) (.row 3050 346 3471 3625))
        (.pair (.row 3052 965 1183 1308) (.row 3094 801 1396 1547)))
      (.pair (.pair (.row 3108 894 1326 1332) (.row 3115 949 1246 1305))
        (.pair (.row 3125 1125 1250 2125) (.row 3164 1200 1582 2642)))))

private def stage2Block8 : Rows :=
  (.pair (.pair (.pair (.pair (.row 3172 873 1952 2665) (.row 3208 725 1604 1681))
        (.pair (.row 3232 724 1616 1700) (.row 3262 466 2526 2600)))
      (.pair (.pair (.row 3276 936 1263 1623) (.row 3280 1321 2041 3280))
        (.pair (.row 3288 848 1396 1644) (.row 3315 765 1599 1614))))
    (.pair (.pair (.pair (.row 3360 1099 1776 2725) (.row 3362 738 1681 1681))
        (.pair (.row 3364 522 2320 2378) (.row 3367 777 1565 1802)))
      (.pair (.pair (.row 3370 1011 1201 1538) (.row 3374 964 1385 1989))
        (.pair (.row 3380 1170 1300 2210) (.row 3392 970 1696 2454)))))

private def stage2Block9 : Rows :=
  (.pair (.pair (.pair (.pair (.row 3400 890 1530 2080) (.row 3416 962 1708 2454))
        (.pair (.row 3434 1095 1717 2642) (.row 3444 1061 1189 1440)))
      (.pair (.pair (.row 3460 962 1308 1730) (.row 3480 981 1300 1769))
        (.pair (.row 3500 1015 1250 1515) (.row 3504 444 2847 2853))))
    (.pair (.pair (.pair (.row 3536 477 2669 2704) (.row 3538 976 1599 2305))
        (.pair (.row 3549 936 1443 1443) (.row 3552 1068 1332 2040)))
      (.pair (.pair (.row 3562 580 2329 2571) (.row 3570 765 1684 1801))
        (.pair (.row 3576 894 1685 2281) (.row 3598 738 1799 2089)))))

private def stage2Block10 : Rows :=
  (.pair (.pair (.pair (.pair (.row 3604 848 1542 1850) (.row 3640 679 1940 1989))
        (.pair (.row 3654 909 1614 2175) (.row 3660 1098 1335 2067)))
      (.pair (.pair (.row 3690 650 2214 2536) (.row 3700 1530 1850 3280))
        (.pair (.row 3738 650 2074 2136) (.row 3770 1165 1300 1305))))
    (.pair (.pair (.pair (.row 3774 1167 1275 1332) (.row 3783 807 1746 2103))
        (.pair (.row 3796 848 1898 2454) (.row 3808 812 1700 1968)))
      (.pair (.pair (.row 3816 1125 1272 1443) (.row 3836 1096 1275 1549))
        (.pair (.row 3856 964 2028 2792) (.row 3860 772 1921 2307)))))

private def stage2Block11 : Rows :=
  (.pair (.pair (.pair (.pair (.row 3874 745 2097 2522) (.row 3900 1170 1335 1335))
        (.pair (.row 3922 720 1961 2089) (.row 3934 848 1681 1967)))
      (.pair (.pair (.row 3936 732 1968 2220) (.row 3940 1182 1220 1538))
        (.pair (.row 3944 1038 1802 2600) (.row 4000 970 1530 2000))))
    (.pair (.pair (.pair (.row 4018 720 2041 2041) (.row 4032 1272 1272 2160))
        (.pair (.row 4040 776 2525 3099) (.row 4046 867 1700 2023)))
      (.pair (.pair (.row 4060 900 1625 1885) (.row 4080 520 2900 3060))
        (.pair (.row 4088 876 2164 2800) (.row 4100 650 2290 2460)))))

private def stage2Block12 : Rows :=
  (.pair (.pair (.pair (.pair (.row 4134 795 1878 2097) (.row 4144 1158 1358 1480))
        (.pair (.row 4148 661 3145 3636) (.row 4172 1192 1549 2443)))
      (.pair (.pair (.row 4176 549 2748 2847) (.row 4225 585 2600 2665))
        (.pair (.row 4236 1059 1443 1734) (.row 4242 909 1700 1801))))
    (.pair (.pair (.pair (.row 4250 1000 1850 2550) (.row 4270 1015 1525 1730))
        (.pair (.row 4284 1044 2665 3581) (.row 4292 1066 1450 1776)))
      (.pair (.pair (.row 4350 1095 1530 2175) (.row 4368 1308 1308 1440))
        (.pair (.row 4380 970 1700 2190) (.row 4382 801 2191 2642)))))

private def stage2Block13 : Rows :=
  (.pair (.pair (.pair (.pair (.row 4420 1201 1326 1825) (.row 4452 954 1722 1776))
        (.pair (.row 4520 1130 1450 1940) (.row 4539 801 2067 2334)))
      (.pair (.pair (.row 4550 1044 1681 2275) (.row 4578 1281 1308 1989))
        (.pair (.row 4590 1305 1476 2421) (.row 4592 656 2534 2550))))
    (.pair (.pair (.pair (.row 4624 801 2089 2312) (.row 4628 1514 1780 3114))
        (.pair (.row 4640 1044 2000 2756) (.row 4660 932 1830 1898)))
      (.pair (.pair (.row 4710 1230 1413 2067) (.row 4718 674 2583 2809))
        (.pair (.row 4732 1183 1443 1924) (.row 4736 656 2600 2664)))))

private def stage2Block14 : Rows :=
  (.pair (.pair (.pair (.pair (.row 4746 2040 6786 8814) (.row 4756 970 1872 2378))
        (.pair (.row 4758 1182 1464 1746) (.row 4760 1015 1700 1875)))
      (.pair (.pair (.row 4800 780 2220 2400) (.row 4810 1066 1665 1769))
        (.pair (.row 4844 724 2422 2454) (.row 4872 1015 1753 1872))))
    (.pair (.pair (.pair (.row 4879 763 2312 2501) (.row 4920 1230 1464 1734))
        (.pair (.row 4930 1450 1585 2745) (.row 4964 730 2452 2598)))
      (.pair (.pair (.row 4984 1212 1547 2225) (.row 5000 1250 1450 1800))
        (.pair (.row 5002 976 1853 2173) (.row 5032 1258 1450 2028)))))

private def stage2Block15 : Rows :=
  (.pair (.pair (.pair (.pair (.row 5040 900 2040 2100) (.row 5050 905 2020 2125))
        (.pair (.row 5068 1300 1481 1629) (.row 5075 1305 1480 1625)))
      (.pair (.pair (.row 5088 1129 1696 2295) (.row 5100 865 2250 2665))
        (.pair (.row 5110 975 2044 2581) (.row 5124 1170 1658 1708))))
    (.pair (.pair (.pair (.row 5125 565 3330 3485) (.row 5162 1131 1717 2314))
        (.pair (.row 5166 1385 1476 1549) (.row 5180 870 2146 2276)))
      (.pair (.pair (.row 5232 654 2886 3000) (.row 5288 661 2900 3049))
        (.pair (.row 5304 1326 1476 2190) (.row 5329 949 2190 2701)))))

private def stage2Block16 : Rows :=
  (.pair (.pair (.pair (.pair (.row 5340 1335 1443 2028) (.row 5365 1131 1717 2152))
        (.pair (.row 5432 674 3099 3395) (.row 5440 1360 1448 2088)))
      (.pair (.pair (.row 5460 1300 1530 1850) (.row 5476 962 2220 2738))
        (.pair (.row 5512 1172 1902 2650) (.row 5525 1480 1625 2745))))
    (.pair (.pair (.pair (.row 5550 1335 1665 2550) (.row 5568 732 2748 2784))
        (.pair (.row 5576 1326 1640 2474) (.row 5600 1170 1730 2000)))
      (.pair (.pair (.row 5607 1347 1590 2403) (.row 5618 954 2173 2173))
        (.pair (.row 5668 676 3074 3270) (.row 5726 1227 2192 3125)))))

private def stage2Block17 : Rows :=
  (.pair (.pair (.pair (.pair (.row 5740 870 2378 2492) (.row 5772 900 2454 2886))
        (.pair (.row 5811 807 2595 2682) (.row 5824 1168 1800 2072)))
      (.pair (.pair (.row 5901 1129 1962 1967) (.row 5916 1038 2175 2703))
        (.pair (.row 5936 1267 1696 2221) (.row 5950 1480 1530 1750))))
    (.pair (.pair (.pair (.row 6000 1500 1500 1800) (.row 6032 1170 1856 2194))
        (.pair (.row 6052 850 2581 2621) (.row 6068 1098 2000 2378)))
      (.pair (.pair (.row 6100 1220 1845 2425) (.row 6104 1526 2088 3362))
        (.pair (.row 6132 1158 1908 2190) (.row 6188 1514 1514 1872)))))

private def stage2Block18 : Rows :=
  (.pair (.pair (.pair (.pair (.row 6208 1164 1924 2312) (.row 6216 1110 2091 2091))
        (.pair (.row 6230 1201 1869 2180) (.row 6250 1300 1825 1875)))
      (.pair (.pair (.row 6280 890 2564 2826) (.row 6290 850 2665 2775))
        (.pair (.row 6307 1549 1549 1802) (.row 6344 1464 1802 2834))))
    (.pair (.pair (.pair (.row 6360 1354 1696 2250) (.row 6375 1275 1875 1950))
        (.pair (.row 6456 1345 1753 2022) (.row 6475 1256 1869 2125)))
      (.pair (.pair (.row 6524 1082 2796 3578) (.row 6594 1099 2172 2329))
        (.pair (.row 6630 975 2595 3060) (.row 6643 1275 1898 2443)))))

private def stage2Block19 : Rows :=
  (.pair (.pair (.pair (.pair (.row 6657 965 2522 2853) (.row 6678 1131 2703 3516))
        (.pair (.row 6720 1200 2040 2520) (.row 6724 738 3280 3362)))
      (.pair (.pair (.row 6728 1450 1682 2088) (.row 6734 1549 1623 1924))
        (.pair (.row 6748 1446 1682 2164) (.row 6780 1305 1983 2712))))
    (.pair (.pair (.pair (.row 6825 1385 1865 1950) (.row 6832 976 2526 2770))
        (.pair (.row 6868 1010 2452 2598) (.row 6888 1575 1623 1968)))
      (.pair (.pair (.row 6890 888 3074 3538) (.row 6970 1476 1781 1945))
        (.pair (.row 7070 1582 1717 1885) (.row 7076 1440 1769 2281)))))

private def stage2Block20 : Rows :=
  (.pair (.pair (.pair (.pair (.row 7098 1547 1781 1872) (.row 7105 1224 2581 3445))
        (.pair (.row 7120 1780 1940 3400) (.row 7140 1275 2100 2745)))
      (.pair (.pair (.row 7200 1440 2040 3000) (.row 7208 1448 1802 2190))
        (.pair (.row 7225 765 3400 3485) (.row 7240 1168 2271 2353))))
    (.pair (.pair (.pair (.row 7250 1450 1830 2120) (.row 7259 1544 1769 2665))
        (.pair (.row 7280 1230 2210 2800) (.row 7298 725 3636 3649)))
      (.pair (.pair (.row 7300 1685 1825 3060) (.row 7306 1576 1686 2138))
        (.pair (.row 7400 820 3250 3330) (.row 7412 1308 2378 3250)))))

private def stage2Block21 : Rows :=
  (.pair (.pair (.pair (.pair (.row 7420 1378 1968 2590) (.row 7446 1275 2628 3543))
        (.pair (.row 7476 1602 1788 1950) (.row 7500 1500 1950 1950)))
      (.pair (.pair (.row 7512 1878 2028 3606) (.row 7548 1658 1658 2160))
        (.pair (.row 7566 873 3198 3495) (.row 7616 1544 1856 2040))))
    (.pair (.pair (.pair (.row 7625 1525 1845 2120) (.row 7630 1263 2180 2443))
        (.pair (.row 7650 1335 2295 3120) (.row 7684 1448 1921 2281)))
      (.pair (.pair (.row 7770 1599 1776 2175) (.row 7844 1440 2089 2089))
        (.pair (.row 7880 1182 2402 2720) (.row 7888 1734 1850 1856)))))

private def stage2Block22 : Rows :=
  (.pair (.pair (.pair (.pair (.row 7930 1525 1972 2847) (.row 7966 1549 1865 2276))
        (.pair (.row 8106 1086 2702 3016) (.row 8109 1272 2313 2775)))
      (.pair (.pair (.row 8120 1575 1865 2320) (.row 8138 1565 1972 2097))
        (.pair (.row 8176 1192 2628 3236) (.row 8200 1360 2180 2460))))
    (.pair (.pair (.pair (.row 8288 1776 1801 2023) (.row 8414 1385 2221 2404))
        (.pair (.row 8484 890 3434 3516) (.row 8610 1500 2067 2583)))
      (.pair (.pair (.row 8806 1332 2425 2533) (.row 8840 1850 1850 2080))
        (.pair (.row 8874 1044 3065 3181) (.row 8876 1700 1902 2738)))))

private def stage2Block23 : Rows :=
  (.pair (.pair (.pair (.pair (.row 9000 1455 2295 3000) (.row 9040 949 3435 3616))
        (.pair (.row 9074 1396 2421 2465) (.row 9100 1460 2250 2590)))
      (.pair (.pair (.row 9156 1308 2550 2682) (.row 9180 1530 2250 2340))
        (.pair (.row 9184 1800 1972 2132) (.row 9198 1314 3246 4200))))
    (.pair (.pair (.pair (.row 9250 1460 2385 2405) (.row 9275 1802 1853 2595))
        (.pair (.row 9312 1872 1940 3172) (.row 9324 1845 1887 2262)))
      (.pair (.pair (.row 9464 1300 2704 3276) (.row 9618 1275 2748 2847))
        (.pair (.row 9640 1696 2410 3606) (.row 9744 1281 2784 2847)))))

private def stage2Block24 : Rows :=
  (.pair (.pair (.pair (.pair (.row 9750 1773 2000 2477) (.row 9758 1526 2312 2886))
        (.pair (.row 9835 1405 2809 3654) (.row 9860 1769 2180 3301)))
      (.pair (.pair (.row 9968 1780 2091 2359) (.row 10116 1686 2172 2886))
        (.pair (.row 10150 1845 2030 2425) (.row 10360 1332 2818 3250))))
    (.pair (.pair (.pair (.row 10500 1950 2100 2250) (.row 10556 1801 2262 3361))
        (.pair (.row 10660 1696 2281 2665) (.row 10710 1575 2550 2595)))
      (.pair (.pair (.row 10812 1272 3111 3567) (.row 10864 1476 2716 2792))
        (.pair (.row 10950 1845 2190 2535) (.row 10952 1850 2146 2664)))))

private def stage2Block25 : Rows :=
  (.pair (.pair (.pair (.pair (.row 11024 1476 2756 3400) (.row 11100 1830 2220 2610))
        (.pair (.row 11234 1744 2329 2777) (.row 11298 1750 2421 3361)))
      (.pair (.pair (.row 11312 1212 3368 3500) (.row 11424 1802 2314 2688))
        (.pair (.row 11426 1417 2955 3508) (.row 11543 1544 2813 3581))))
    (.pair (.pair (.pair (.row 11570 1686 2665 3649) (.row 11600 1940 2900 4440))
        (.pair (.row 11640 1450 2910 3400) (.row 11774 1450 3016 3654)))
      (.pair (.pair (.row 11788 1989 2221 3368) (.row 11830 2023 2192 2535))
        (.pair (.row 11834 1781 2425 3236) (.row 11895 1625 2745 3560)))))

private def stage2Block26 : Rows :=
  (.pair (.pair (.pair (.pair (.row 11900 2000 2210 2590) (.row 12000 1830 2400 3270))
        (.pair (.row 12002 2056 2118 2762) (.row 12064 2194 2194 2340)))
      (.pair (.pair (.row 12138 2023 2329 2448) (.row 12264 2034 2190 2784))
        (.pair (.row 12376 1750 2652 2738) (.row 12432 1788 2652 2664))))
    (.pair (.pair (.pair (.row 12460 1898 2492 2610) (.row 12505 2040 2221 3181))
        (.pair (.row 12614 1802 2520 3098) (.row 12656 1808 2583 2809)))
      (.pair (.pair (.row 12950 1810 2590 3000) (.row 13447 2034 2425 3451))
        (.pair (.row 13448 1476 3362 3362) (.row 13468 1889 2600 3449)))))

private def stage2Block27 : Rows :=
  (.pair (.pair (.pair (.pair (.row 13510 1700 2895 3125) (.row 13625 2405 2725 4680))
        (.pair (.row 13650 1575 3120 3495) (.row 13734 1708 2943 3125)))
      (.pair (.pair (.row 14000 1500 3400 3500) (.row 14126 1684 3027 3361))
        (.pair (.row 14144 2312 2320 2712) (.row 14504 2009 2600 3329))))
    (.pair (.pair (.pair (.row 14840 2080 2650 3750) (.row 15096 2334 2550 2664))
        (.pair (.row 15344 2192 2550 3098) (.row 15760 2364 2440 3076)))
      (.pair (.pair (.row 16562 2275 2639 3276) (.row 16660 2192 2738 3570))
        (.pair (.row 16835 2600 2669 2669) (.row 17000 2250 2720 3530)))))

private def stage2Block28 : Rows :=
  (.pair (.pair (.row 17374 2482 2809 2809)
      (.pair (.row 17563 2701 2702 2703) (.row 18020 2293 2848 3445)))
    (.pair (.pair (.row 18200 2305 3000 3145) (.row 20230 2210 3400 3570))
      (.pair (.row 20800 2320 3400 4680) (.row 24752 2704 3554 3570))))

private def stage2Table : Rows :=
  (.pair (.pair (.pair (.pair stage2Block0
          (.pair stage2Block1 stage2Block2))
        (.pair (.pair stage2Block3 stage2Block4)
          (.pair stage2Block5 stage2Block6)))
      (.pair (.pair stage2Block7
          (.pair stage2Block8 stage2Block9))
        (.pair (.pair stage2Block10 stage2Block11)
          (.pair stage2Block12 stage2Block13))))
    (.pair (.pair (.pair stage2Block14
          (.pair stage2Block15 stage2Block16))
        (.pair (.pair stage2Block17 stage2Block18)
          (.pair stage2Block19 stage2Block20)))
      (.pair (.pair (.pair stage2Block21 stage2Block22)
          (.pair stage2Block23 stage2Block24))
        (.pair (.pair stage2Block25 stage2Block26)
          (.pair stage2Block27 stage2Block28)))))

private theorem stage2_checked : stage2Table.check stage1Mask 40000 180 = true := by
  decide +kernel

private def stage2Mask : ℕ := stage2Table.mask

private theorem stage2_supplied : Realised 3649 180 stage2Mask :=
  stage1_supplied.next (by decide) stage2_checked

private def stage3Block0 : Rows :=
  (.pair (.pair (.pair (.pair (.row 104 348 1708 2000) (.row 274 274 3900 4046))
        (.pair (.row 574 1722 2912 4550) (.row 595 656 3050 3094)))
      (.pair (.pair (.row 596 1192 3052 4100) (.row 610 1312 1586 2226))
        (.pair (.row 615 870 2378 2492) (.row 730 1066 2336 2730))))
    (.pair (.pair (.pair (.row 742 1484 1684 2320) (.row 800 1060 3940 4800))
        (.pair (.row 808 1352 2828 3900) (.row 832 1744 1744 2912)))
      (.pair (.pair (.row 841 1508 2030 2958) (.row 870 1248 2378 2870))
        (.pair (.row 875 1750 1750 2800) (.row 890 1780 5726 7446)))))

private def stage3Block1 : Rows :=
  (.pair (.pair (.pair (.pair (.row 904 904 4640 5304) (.row 910 1547 2037 2240))
        (.pair (.row 915 1586 2044 2958) (.row 925 1312 2405 2533)))
      (.pair (.pair (.row 928 3504 3944 7400) (.row 980 1190 2800 2870))
        (.pair (.row 986 1776 1972 3052) (.row 1017 1582 4590 6032))))
    (.pair (.pair (.pair (.row 1022 1022 3416 3738) (.row 1037 2172 3026 5002))
        (.pair (.row 1040 1508 2320 2828) (.row 1043 1183 4172 5075)))
      (.pair (.pair (.row 1050 1750 2030 2520) (.row 1060 1060 3364 3576))
        (.pair (.row 1066 1508 2492 3280) (.row 1068 1780 2091 2359)))))

private def stage3Block2 : Rows :=
  (.pair (.pair (.pair (.pair (.row 1090 890 4578 5032) (.row 1110 1908 2125 3367))
        (.pair (.row 1120 1708 2240 3052) (.row 1148 2492 5772 8200)))
      (.pair (.pair (.row 1156 1972 1972 2856) (.row 1158 1544 8138 9618))
        (.pair (.row 1164 742 6208 6630) (.row 1165 1165 8200 9275))))
    (.pair (.pair (.pair (.row 1184 1480 2788 2788) (.row 1211 1700 2422 2738))
        (.pair (.row 1246 1246 5110 6104) (.row 1267 2534 10150 12656)))
      (.pair (.pair (.row 1300 1700 4040 5460) (.row 1325 1590 2870 2960))
        (.pair (.row 1352 1352 3900 4732) (.row 1358 1526 4242 5432)))))

private def stage3Block3 : Rows :=
  (.pair (.pair (.pair (.pair (.row 1369 1776 2738 2738) (.row 1378 1060 4732 5232))
        (.pair (.row 1392 832 6888 7400) (.row 1400 3480 4250 7630)))
      (.pair (.pair (.row 1414 1776 2828 3796) (.row 1428 1708 2856 3052))
        (.pair (.row 1440 1680 3000 3000) (.row 1450 4380 4930 9250))))
    (.pair (.pair (.pair (.row 1456 2184 2492 2492) (.row 1484 2544 2842 5002))
        (.pair (.row 1490 2125 2384 2941) (.row 1500 1750 2880 3370)))
      (.pair (.pair (.row 1526 2023 2555 3052) (.row 1530 2910 5304 8106))
        (.pair (.row 1547 2450 2788 4758) (.row 1554 2436 2960 4964)))))

private def stage3Block4 : Rows :=
  (.pair (.pair (.pair (.pair (.row 1560 2240 2500 3900) (.row 1582 1776 3164 4100))
        (.pair (.row 1586 1744 3660 4844) (.row 1590 1378 4088 4710)))
      (.pair (.pair (.row 1616 2544 4040 6344) (.row 1624 2044 2856 4060))
        (.pair (.row 1625 2125 2625 3700) (.row 1632 2436 2500 2624))))
    (.pair (.pair (.pair (.row 1638 2184 2562 3654) (.row 1640 2000 2756 3444))
        (.pair (.row 1644 1684 3288 3796) (.row 1680 2520 2800 4760)))
      (.pair (.pair (.row 1690 1547 3783 4420) (.row 1708 1750 3374 3416))
        (.pair (.row 1722 2378 2450 3208) (.row 1734 1700 3536 4284)))))

private def stage3Block5 : Rows :=
  (.pair (.pair (.pair (.pair (.row 1744 1744 3400 3576) (.row 1750 2450 7400 9750))
        (.pair (.row 1752 832 7300 7548) (.row 1764 2436 2436 3360)))
      (.pair (.pair (.row 1768 1768 3416 3552) (.row 1776 1484 4148 4736))
        (.pair (.row 1780 1762 3400 3738) (.row 1800 2040 3000 3360))))
    (.pair (.pair (.pair (.row 1802 1802 3364 3738) (.row 1808 904 6728 6832))
        (.pair (.row 1820 2172 2828 3400) (.row 1830 2030 3050 3460)))
      (.pair (.pair (.row 1850 1850 4046 5304) (.row 1855 4270 6890 11100))
        (.pair (.row 1898 1168 5811 6307) (.row 1908 1908 3444 3552)))))

private def stage3Block6 : Rows :=
  (.pair (.pair (.pair (.pair (.row 1928 1684 3856 4100) (.row 1950 3700 5460 9040))
        (.pair (.row 1968 1312 5068 5100) (.row 1972 928 7300 7548)))
      (.pair (.pair (.row 2000 1700 4000 4100) (.row 2009 2009 3367 3808))
        (.pair (.row 2023 1904 3570 4046) (.row 2028 2756 2756 2912))))
    (.pair (.pair (.pair (.row 2037 2037 3367 4046) (.row 2044 1036 6643 6657))
        (.pair (.row 2050 2460 2960 4420) (.row 2072 2492 3108 4760)))
      (.pair (.pair (.row 2074 2336 3050 3434) (.row 2080 2172 3232 4060))
        (.pair (.row 2100 2583 2800 3367) (.row 2117 2117 3367 3860)))))

private def stage3Block7 : Rows :=
  (.pair (.pair (.pair (.pair (.row 2132 2132 3738 5050) (.row 2142 1624 4550 5166))
        (.pair (.row 2146 2652 2800 4292) (.row 2184 2716 2716 3640)))
      (.pair (.pair (.row 2210 3050 3050 5460) (.row 2240 2800 2800 3360))
        (.pair (.row 2260 2525 3125 4520) (.row 2289 1904 4578 5726))))
    (.pair (.pair (.pair (.row 2296 1708 4592 5180) (.row 2312 1768 5100 6188))
        (.pair (.row 2320 1700 4640 5180) (.row 2331 2562 3108 3654)))
      (.pair (.pair (.row 2340 1908 4148 4760) (.row 2366 2912 3094 3094))
        (.pair (.row 2368 2384 3536 3552) (.row 2378 2910 2912 3362)))))

private def stage3Block8 : Rows :=
  (.pair (.pair (.pair (.pair (.row 2379 1378 6832 7650) (.row 2380 1312 6100 6188))
        (.pair (.row 2385 1898 4250 4452) (.row 2436 1764 4640 4964)))
      (.pair (.pair (.row 2450 2450 3640 5110) (.row 2460 3460 4100 7200))
        (.pair (.row 2466 3562 4270 7512) (.row 2471 2471 3367 4046))))
    (.pair (.pair (.pair (.row 2482 986 11570 12264) (.row 2492 1750 4984 5726))
        (.pair (.row 2500 2500 3400 3900) (.row 2520 2562 3360 4578)))
      (.pair (.pair (.row 2522 2492 3783 5365) (.row 2525 2652 5050 7298))
        (.pair (.row 2544 2738 3374 5088) (.row 2555 5110 5180 10150)))))

private def stage3Block9 : Rows :=
  (.pair (.pair (.pair (.pair (.row 2590 3026 3026 3552) (.row 2610 2910 6216 8874))
        (.pair (.row 2616 3052 4176 6724) (.row 2624 2624 3576 3640)))
      (.pair (.pair (.row 2650 1230 7250 7420) (.row 2652 2652 4640 6748))
        (.pair (.row 2670 2320 4100 5340) (.row 2720 3000 3052 4148))))
    (.pair (.pair (.pair (.row 2730 3094 3164 3570) (.row 2738 2960 3108 4292))
        (.pair (.row 2756 1788 5180 5512) (.row 2800 2800 3640 3640)))
      (.pair (.pair (.row 2809 2544 3922 3922) (.row 2828 1526 11312 12614))
        (.pair (.row 2870 2870 3416 4046) (.row 2886 1378 7650 8288)))))

private def stage3Block10 : Rows :=
  (.pair (.pair (.pair (.pair (.row 2900 2440 4060 5100) (.row 2912 2912 3416 4872))
        (.pair (.row 2940 2842 3500 4242) (.row 2958 1526 6630 7076)))
      (.pair (.pair (.row 2960 2960 3500 3900) (.row 2968 2482 4018 4736))
        (.pair (.row 2975 2870 3570 4060) (.row 2980 2460 4172 5288))))
    (.pair (.pair (.pair (.row 3000 3370 3370 3500) (.row 3030 3164 3434 3770))
        (.pair (.row 3034 1708 6000 6068) (.row 3052 3052 3552 3860)))
      (.pair (.pair (.row 3094 3094 3444 5110) (.row 3108 4284 5180 9184))
        (.pair (.row 3115 3115 3367 4732) (.row 3125 2125 5000 5125)))))

private def stage3Block11 : Rows :=
  (.pair (.pair (.pair (.pair (.row 3136 4592 5600 9968) (.row 3152 6344 7880 14144))
        (.pair (.row 3172 3172 3552 5476) (.row 3180 2756 3936 5180)))
      (.pair (.pair (.row 3248 2296 4872 5824) (.row 3250 2960 3900 4060))
        (.pair (.row 3276 3738 3738 6720) (.row 3339 1776 6678 7446))))
    (.pair (.pair (.pair (.row 3360 2716 4284 5600) (.row 3362 2788 4100 4592))
        (.pair (.row 3364 3364 3364 4640) (.row 3367 3094 4144 6230)))
      (.pair (.pair (.row 3370 3370 3860 6250) (.row 3392 2544 4592 4736))
        (.pair (.row 3400 3380 3380 4760) (.row 3416 3232 4088 6344)))))

private def stage3Block12 : Rows :=
  (.pair (.pair (.pair (.pair (.row 3451 2422 5075 6307) (.row 3480 2496 4756 5740))
        (.pair (.row 3485 2910 4100 4550) (.row 3535 5726 7070 12656)))
      (.pair (.pair (.row 3536 3232 3700 4628) (.row 3538 3538 3738 3860))
        (.pair (.row 3549 3367 3549 4732) (.row 3570 2800 5180 7140))))
    (.pair (.pair (.pair (.row 3598 3598 4046 6748) (.row 3616 3392 4292 6780))
        (.pair (.row 3625 3280 3770 4550) (.row 3640 3500 5824 8876)))
      (.pair (.pair (.row 3650 2960 4380 4420) (.row 3660 3172 4088 5916))
        (.pair (.row 3690 3000 4134 5166) (.row 3700 1850 6720 6970)))))

private def stage3Block13 : Rows :=
  (.pair (.pair (.pair (.pair (.row 3710 1904 7420 8484) (.row 3723 2482 5040 5618))
        (.pair (.row 3731 3172 4018 5550) (.row 3738 3208 5162 7650)))
      (.pair (.pair (.row 3744 2880 4368 5232) (.row 3750 2550 5000 5950))
        (.pair (.row 3796 3164 4040 4964) (.row 3808 4088 4760 8288))))
    (.pair (.pair (.pair (.row 3816 3416 3816 4640) (.row 3900 5340 5600 10660))
        (.pair (.row 3934 3364 3934 5050) (.row 3940 3364 3940 5304)))
      (.pair (.pair (.row 4005 3000 4539 5811) (.row 4033 3026 5476 7630))
        (.pair (.row 4040 4040 8200 12000) (.row 4046 3808 4046 4046)))))

private def stage3Block14 : Rows :=
  (.pair (.pair (.pair (.pair (.row 4060 3808 4060 6748) (.row 4068 3164 9180 12064))
        (.pair (.row 4088 3444 4088 4732) (.row 4100 1684 8200 8484)))
      (.pair (.pair (.row 4134 2044 7844 9040) (.row 4144 3416 4144 4872))
        (.pair (.row 4148 4148 4732 8200) (.row 4182 3052 4624 5772))))
    (.pair (.pair (.pair (.row 4242 3034 4844 5050) (.row 4250 1700 10500 11600))
        (.pair (.row 4270 2132 6832 7500) (.row 4284 3444 4284 4872)))
      (.pair (.pair (.row 4292 3108 4964 6728) (.row 4305 1582 9324 9758))
        (.pair (.row 4368 3640 4032 5432) (.row 4375 3500 4550 4550)))))

private def stage3Block15 : Rows :=
  (.pair (.pair (.pair (.pair (.row 4380 3460 4920 7300) (.row 4382 4382 4732 8414))
        (.pair (.row 4392 2652 5824 7076) (.row 4403 1750 8484 8806)))
      (.pair (.pair (.row 4420 3400 4380 5740) (.row 4432 2770 9074 11424))
        (.pair (.row 4450 3700 9040 12460) (.row 4452 3640 4452 6748))))
    (.pair (.pair (.pair (.row 4520 6780 9100 15760) (.row 4524 3480 4732 6868))
        (.pair (.row 4525 3315 5125 7240) (.row 4573 1378 11298 11600)))
      (.pair (.pair (.row 4575 1616 10950 11834) (.row 4578 3052 5075 5607))
        (.pair (.row 4592 4760 6888 11312) (.row 4624 3808 4148 5100)))))

private def stage3Block16 : Rows :=
  (.pair (.pair (.pair (.pair (.row 4625 3125 6825 9250) (.row 4641 4046 4060 4746))
        (.pair (.row 4704 3276 4844 5600) (.row 4732 3640 4732 4732)))
      (.pair (.pair (.row 4736 2960 5576 5576) (.row 4756 3364 4984 5100))
        (.pair (.row 4760 3640 4452 6188) (.row 4809 3374 9618 12656))))
    (.pair (.pair (.pair (.row 4810 3922 4520 7098) (.row 4823 2226 7966 9100))
        (.pair (.row 4844 3400 4844 5476) (.row 4850 2910 7625 9835)))
      (.pair (.pair (.row 4872 3500 4872 6748) (.row 4875 4250 5550 9100))
        (.pair (.row 4879 3367 4879 6104) (.row 4893 3262 5100 5618)))))

private def stage3Block17 : Rows :=
  (.pair (.pair (.pair (.pair (.row 4964 3050 5824 7446) (.row 5002 3552 5002 5110))
        (.pair (.row 5032 4144 4420 4756) (.row 5050 3380 7070 9750)))
      (.pair (.pair (.row 5068 3367 5068 5901) (.row 5075 2030 10500 11830))
        (.pair (.row 5110 7250 7446 14504) (.row 5162 4236 4592 4628))))
    (.pair (.pair (.pair (.row 5180 3900 4640 5180) (.row 5250 1750 10150 10500))
        (.pair (.row 5252 2828 6456 7684) (.row 5278 2800 8484 10556)))
      (.pair (.pair (.row 5300 4060 4420 6360) (.row 5330 4144 4756 7500))
        (.pair (.row 5365 1850 9750 9860) (.row 5406 3934 5365 8109)))))

private def stage3Block18 : Rows :=
  (.pair (.pair (.pair (.pair (.row 5432 3052 8484 10864) (.row 5440 3700 5068 5568))
        (.pair (.row 5460 4088 4732 5180) (.row 5475 4080 4810 5110)))
      (.pair (.pair (.row 5490 3936 4758 6678) (.row 5550 2534 7400 7566))
        (.pair (.row 5551 1586 11788 12002) (.row 5617 5726 6000 11234))))
    (.pair (.pair (.pair (.row 5668 5668 6748 12000) (.row 5772 5460 6052 10952))
        (.pair (.row 5820 2716 7684 9000) (.row 5858 6868 7412 14000)))
      (.pair (.pair (.row 5936 1544 14144 14840) (.row 5950 5110 5950 10360))
        (.pair (.row 5978 3108 6524 6832) (.row 6000 3900 5180 6280)))))

private def stage3Block19 : Rows :=
  (.pair (.pair (.pair (.pair (.row 6068 3874 5576 7770) (.row 6090 4060 5124 5936))
        (.pair (.row 6104 4046 5110 6104) (.row 6120 4380 4800 7140)))
      (.pair (.pair (.row 6188 2296 10556 11900) (.row 6250 3500 6250 6250))
        (.pair (.row 6273 4250 6068 9198) (.row 6351 4284 5329 5525))))
    (.pair (.pair (.pair (.row 6409 3562 6230 7888) (.row 6500 5365 5365 9750))
        (.pair (.row 6560 4000 5512 6888) (.row 6576 3836 10116 13448)))
      (.pair (.pair (.row 6678 4452 7098 10710) (.row 6728 4640 4872 6728))
        (.pair (.row 6755 6000 7930 13510) (.row 6786 3690 6216 7566)))))

private def stage3Block20 : Rows :=
  (.pair (.pair (.pair (.pair (.row 6790 2768 11543 13625) (.row 6832 3500 6748 6832))
        (.pair (.row 6888 3808 6104 6888) (.row 6970 4640 5050 6970)))
      (.pair (.pair (.row 7000 3640 7500 9860) (.row 7070 6475 11312 17563))
        (.pair (.row 7154 4144 6132 6188) (.row 7175 2870 11830 14000))))
    (.pair (.pair (.pair (.row 7208 3604 6728 7476) (.row 7252 4172 6188 6216))
        (.pair (.row 7280 3500 7140 7280) (.row 7300 3860 6360 7300)))
      (.pair (.pair (.row 7308 2562 9618 9744) (.row 7446 4964 5618 5618))
        (.pair (.row 7462 4592 5772 6100) (.row 7476 4984 6734 10710)))))

private def stage3Block21 : Rows :=
  (.pair (.pair (.pair (.pair (.row 7500 4550 5550 7400) (.row 7548 4718 5568 6290))
        (.pair (.row 7575 1515 16835 17000) (.row 7630 5180 5232 6052)))
      (.pair (.pair (.row 7686 3836 6825 7259) (.row 7800 4176 6724 9100))
        (.pair (.row 7917 5668 7250 12138) (.row 7950 4930 5460 6890))))
    (.pair (.pair (.pair (.row 8036 4018 6734 7616) (.row 8092 4760 6188 6188))
        (.pair (.row 8125 4225 6475 7500) (.row 8164 4250 6594 7076)))
      (.pair (.pair (.row 8177 3774 7300 7966) (.row 8200 3860 7140 8200))
        (.pair (.row 8235 4758 6132 8874) (.row 8274 3208 11426 13734)))))

private def stage3Block22 : Rows :=
  (.pair (.pair (.pair (.pair (.row 8281 4550 6188 7098) (.row 8344 4844 5811 7225))
        (.pair (.row 8400 5166 5600 6734) (.row 8450 3380 9750 11830)))
      (.pair (.pair (.row 8480 4760 6032 7208) (.row 8484 4718 6132 7070))
        (.pair (.row 8840 5440 6100 6100) (.row 8900 6630 7120 12950))))
    (.pair (.pair (.pair (.row 8925 4270 7140 7630) (.row 9150 4930 7930 11640))
        (.pair (.row 9184 4732 6748 9184) (.row 9275 6360 7105 12505)))
      (.pair (.pair (.row 9434 4350 7298 8288) (.row 9744 5432 8120 12432))
        (.pair (.row 9968 4046 8414 9968) (.row 10000 4800 7400 7400)))))

private def stage3Block23 : Rows :=
  (.pair (.pair (.pair (.pair (.row 10036 4660 7306 8106) (.row 10140 3900 8840 9100))
        (.pair (.row 10150 4550 7630 8120) (.row 10220 3874 17374 20800)))
      (.pair (.pair (.row 10250 5000 6890 8610) (.row 10413 5607 6375 9312))
        (.pair (.row 10812 4732 8200 10812) (.row 10864 5432 6832 9464))))
    (.pair (.pair (.pair (.row 10960 2440 15096 15344) (.row 11024 3576 10360 11024))
        (.pair (.row 11102 3416 11298 12614) (.row 11570 6250 7140 11570)))
      (.pair (.pair (.row 11774 4060 9744 10556) (.row 11956 5124 12376 16660))
        (.pair (.row 12180 4242 9968 11774) (.row 12264 5068 8176 9156)))))

private def stage3Block24 : Rows :=
  (.pair (.pair (.pair (.row 12580 4420 9640 11100)
        (.pair (.row 12818 5232 9860 13468) (.row 12950 6230 7770 11900)))
      (.pair (.row 13426 3836 14126 16562)
        (.pair (.row 13447 3367 13447 13650) (.row 13690 5180 9250 9250))))
    (.pair (.pair (.row 14365 5525 9100 11895)
        (.pair (.row 14500 4250 11600 12950) (.row 21350 4270 18200 20230)))
      (.pair (.row 21386 7548 18020 24752)
        (.pair (.row 21840 8176 9464 10360) (.row 21866 7076 10556 11600)))))

private def stage3Table : Rows :=
  (.pair (.pair (.pair (.pair stage3Block0
          (.pair stage3Block1 stage3Block2))
        (.pair stage3Block3
          (.pair stage3Block4 stage3Block5)))
      (.pair (.pair stage3Block6
          (.pair stage3Block7 stage3Block8))
        (.pair stage3Block9
          (.pair stage3Block10 stage3Block11))))
    (.pair (.pair (.pair stage3Block12
          (.pair stage3Block13 stage3Block14))
        (.pair stage3Block15
          (.pair stage3Block16 stage3Block17)))
      (.pair (.pair stage3Block18
          (.pair stage3Block19 stage3Block20))
        (.pair (.pair stage3Block21 stage3Block22)
          (.pair stage3Block23 stage3Block24)))))

private theorem stage3_checked : stage3Table.check stage2Mask 40000 1680 = true := by
  decide +kernel

private def stage3Mask : ℕ := stage3Table.mask

private theorem stage3_supplied : Realised 3649 54432000 stage3Mask :=
  stage2_supplied.next (by decide) stage3_checked

private def stage4Block0 : Rows :=
  (.pair (.pair (.pair (.pair (.row 350 875 915 1640) (.row 400 870 1120 1850))
        (.pair (.row 427 808 1022 1586) (.row 490 910 980 1050)))
      (.pair (.pair (.row 548 274 3900 4046) (.row 560 870 2590 3400))
        (.pair (.row 574 574 2366 2800) (.row 750 800 1625 1625))))
    (.pair (.pair (.pair (.row 780 910 1450 1800) (.row 841 986 1450 1624))
        (.pair (.row 848 574 2482 2544) (.row 854 1708 2590 4242)))
      (.pair (.pair (.row 896 1120 1456 1456) (.row 910 1050 1820 2590))
        (.pair (.row 925 925 2023 2652) (.row 952 1148 1428 1624)))))

private def stage4Block1 : Rows :=
  (.pair (.pair (.pair (.pair (.row 1000 1300 1400 1500) (.row 1020 1060 1638 1802))
        (.pair (.row 1066 1066 1750 1776) (.row 1090 1090 1776 2366)))
      (.pair (.pair (.row 1092 1428 1456 1484) (.row 1110 1110 1750 2320))
        (.pair (.row 1148 1246 1624 1722) (.row 1164 1164 2800 3796))))
    (.pair (.pair (.pair (.row 1168 1184 1752 1768) (.row 1184 1040 1928 2072))
        (.pair (.row 1220 1037 2037 2050) (.row 1230 870 2378 2492)))
      (.pair (.pair (.row 1241 104 21350 21386) (.row 1275 870 2870 3400))
        (.pair (.row 1300 1490 1560 1750) (.row 1312 1526 1590 2624)))))

private def stage4Block2 : Rows :=
  (.pair (.pair (.pair (.pair (.row 1325 615 3625 3710) (.row 1358 1358 1708 2366))
        (.pair (.row 1360 1500 1526 2074) (.row 1378 1325 1752 2117)))
      (.pair (.pair (.row 1392 832 5617 6351) (.row 1394 1050 2522 3152))
        (.pair (.row 1440 1560 1680 1800) (.row 1450 595 4380 4625))))
    (.pair (.pair (.pair (.row 1456 1456 1708 2436) (.row 1480 1414 1768 2146))
        (.pair (.row 1484 1484 3052 4368) (.row 1526 1590 1898 3052)))
      (.pair (.pair (.row 1530 925 3400 4005) (.row 1533 1267 2044 2289))
        (.pair (.row 1554 2142 2590 4592) (.row 1586 1484 1850 2074)))))

private def stage4Block3 : Rows :=
  (.pair (.pair (.pair (.pair (.row 1590 1378 1968 2590) (.row 1616 1352 2828 3900))
        (.pair (.row 1625 1400 3250 4450) (.row 1638 1638 1722 2100)))
      (.pair (.pair (.row 1680 1456 2044 2100) (.row 1700 1690 1690 2380))
        (.pair (.row 1708 1616 2044 3172) (.row 1750 1750 1750 2800))))
    (.pair (.pair (.pair (.row 1752 730 4182 4432) (.row 1764 1680 1764 2436))
        (.pair (.row 1768 1484 2028 2312) (.row 1776 1734 2072 3362)))
      (.pair (.pair (.row 1820 1547 2037 2240) (.row 1825 870 4520 5110))
        (.pair (.row 1830 1586 2044 2958) (.row 1850 915 4060 4625)))))

private def stage4Block4 : Rows :=
  (.pair (.pair (.pair (.pair (.row 1898 2028 2482 4250) (.row 1904 2044 2380 4144))
        (.pair (.row 1908 1708 1908 2320) (.row 1924 1802 1950 2072)))
      (.pair (.pair (.row 1937 596 5475 5551) (.row 1940 2000 3940 5820))
        (.pair (.row 1950 2670 2800 5330) (.row 1961 2296 3250 5406))))
    (.pair (.pair (.pair (.row 1962 2385 2616 4809) (.row 1968 1800 1972 2132))
        (.pair (.row 1972 1776 1972 3052) (.row 2000 1400 2500 2500)))
      (.pair (.pair (.row 2016 1680 2184 2184) (.row 2020 610 7175 7575))
        (.pair (.row 2023 2023 2023 3570) (.row 2028 1456 2340 2756)))))

private def stage4Block5 : Rows :=
  (.pair (.pair (.pair (.pair (.row 2030 875 4403 4872) (.row 2040 1632 2132 2900))
        (.pair (.row 2044 1722 2044 2366) (.row 2072 1554 2800 3934)))
      (.pair (.pair (.row 2074 2074 2366 4100) (.row 2080 1040 3400 3400))
        (.pair (.row 2100 1750 2080 3030) (.row 2117 1950 2023 2117))))
    (.pair (.pair (.pair (.row 2121 1267 2828 2975) (.row 2135 1066 3416 3750))
        (.pair (.row 2146 1554 2482 3364) (.row 2180 890 4578 5032)))
      (.pair (.pair (.row 2184 1624 2380 3276) (.row 2190 1530 5110 6500))
        (.pair (.row 2192 1644 2492 3536) (.row 2210 1750 2210 3180)))))

private def stage4Block6 : Rows :=
  (.pair (.pair (.pair (.pair (.row 2226 742 6790 7308) (.row 2240 1708 2240 3052))
        (.pair (.row 2275 1722 2378 3400) (.row 2296 2492 5772 8200)))
      (.pair (.pair (.row 2312 1972 1972 2720) (.row 2320 1560 2500 2900))
        (.pair (.row 2330 1165 8200 9275) (.row 2366 2366 2366 4368))))
    (.pair (.pair (.pair (.row 2378 2522 2522 4756) (.row 2405 1625 3370 4625))
        (.pair (.row 2424 1017 4033 4040) (.row 2436 1764 2482 2482)))
      (.pair (.pair (.row 2440 1624 3660 4964) (.row 2450 1680 2590 2590))
        (.pair (.row 2460 2050 3030 4760) (.row 2482 841 4964 5075)))))

private def stage4Block7 : Rows :=
  (.pair (.pair (.pair (.pair (.row 2492 1246 5110 6104) (.row 2522 1358 3152 3250))
        (.pair (.row 2525 1690 3535 4875) (.row 2544 1554 2756 3250)))
      (.pair (.pair (.row 2548 1582 2730 2968) (.row 2555 3625 3723 7252))
        (.pair (.row 2590 1950 2320 2590) (.row 2610 2385 2980 5075))))
    (.pair (.pair (.pair (.row 2625 875 5075 5250) (.row 2650 1590 2870 2960))
        (.pair (.row 2652 1750 2652 2738) (.row 2670 1898 2492 2610)))
      (.pair (.pair (.row 2716 1526 4242 5432) (.row 2730 2044 2366 2590))
        (.pair (.row 2738 1776 2738 2738) (.row 2745 1968 2379 3339)))))

private def stage4Block8 : Rows :=
  (.pair (.pair (.pair (.pair (.row 2756 2756 7446 10150) (.row 2788 1624 2886 3362))
        (.pair (.row 2800 2240 2380 2380) (.row 2809 1802 2650 2968)))
      (.pair (.pair (.row 2870 2028 2378 3094) (.row 2912 2184 2492 2492))
        (.pair (.row 2940 1820 2800 2940) (.row 2958 1456 4182 5162))))
    (.pair (.pair (.pair (.row 2960 2132 2368 2900) (.row 2968 1184 4452 4964))
        (.pair (.row 2975 2555 2975 5180) (.row 2980 2980 6000 8900)))
      (.pair (.pair (.row 3034 1158 4403 4525) (.row 3052 2023 2555 3052))
        (.pair (.row 3060 2184 2466 3750) (.row 3094 1456 3598 4046)))))

private def stage4Block9 : Rows :=
  (.pair (.pair (.pair (.pair (.row 3125 1750 3125 3125) (.row 3132 1392 3900 4452))
        (.pair (.row 3150 2100 2730 2730) (.row 3152 1950 2738 3152)))
      (.pair (.pair (.row 3172 1744 3660 4844) (.row 3180 2080 2650 3750))
        (.pair (.row 3198 1744 3094 3690) (.row 3200 2320 2320 3360))))
    (.pair (.pair (.pair (.row 3204 1068 6576 7308) (.row 3219 841 7686 8177))
        (.pair (.row 3250 1750 3250 4100) (.row 3264 2436 2500 2624)))
      (.pair (.pair (.row 3315 2482 2590 4392) (.row 3360 2520 2800 4760))
        (.pair (.row 3362 1968 3034 3034) (.row 3364 1972 2900 3248)))))

private def stage4Block10 : Rows :=
  (.pair (.pair (.pair (.pair (.row 3367 2023 2800 3367) (.row 3400 1820 3180 3400))
        (.pair (.row 3416 3416 5180 8484) (.row 3434 1414 4134 4148)))
      (.pair (.pair (.row 3480 2368 2482 3250) (.row 3485 2320 2525 3485))
        (.pair (.row 3500 2450 2670 2720) (.row 3504 832 7300 7548))))
    (.pair (.pair (.pair (.row 3536 2260 2652 3248) (.row 3538 1950 3052 3538))
        (.pair (.row 3552 1484 4148 4736) (.row 3570 2471 2471 3808)))
      (.pair (.pair (.row 3598 2738 3598 6000) (.row 3600 2610 3360 5550))
        (.pair (.row 3616 904 6728 6832) (.row 3625 1850 3370 3480)))))

private def stage4Block11 : Rows :=
  (.pair (.pair (.pair (.pair (.row 3640 1750 3570 3640) (.row 3700 1850 3485 3485))
        (.pair (.row 3706 1526 4182 4756) (.row 3710 1855 3367 3738)))
      (.pair (.pair (.row 3723 2482 2809 2809) (.row 3731 1358 5950 6888))
        (.pair (.row 3750 2650 2650 2800) (.row 3796 1267 5668 6351))))
    (.pair (.pair (.pair (.row 3808 2100 3052 3808) (.row 3816 2436 2652 3816))
        (.pair (.row 3848 2072 4100 5668) (.row 3885 2044 3339 3367)))
      (.pair (.pair (.row 3900 2870 3000 5330) (.row 3904 1808 3660 4292))
        (.pair (.row 3944 928 7300 7548) (.row 3975 1590 4250 4760)))))

private def stage4Block12 : Rows :=
  (.pair (.pair (.pair (.pair (.row 4000 1490 8840 10150) (.row 4018 2009 3367 3808))
        (.pair (.row 4056 2756 2756 2912) (.row 4074 2037 3367 4046)))
      (.pair (.pair (.row 4100 2460 2960 4420) (.row 4134 1850 5252 6678))
        (.pair (.row 4144 2492 3108 4760) (.row 4148 2320 3052 4148))))
    (.pair (.pair (.pair (.row 4182 1526 5002 5772) (.row 4242 1414 5936 6790))
        (.pair (.row 4250 4250 6000 10150) (.row 4264 2132 3738 5050)))
      (.pair (.pair (.row 4292 2652 2800 4292) (.row 4350 2610 2960 3250))
        (.pair (.row 4368 2044 4144 5460) (.row 4375 2800 2975 2975)))))

private def stage4Block13 : Rows :=
  (.pair (.pair (.pair (.pair (.row 4380 1950 4088 5162) (.row 4407 904 8274 8450))
        (.pair (.row 4420 1400 6970 7950) (.row 4440 2590 3000 3370)))
      (.pair (.pair (.row 4450 2670 2980 3250) (.row 4452 2650 3034 4704))
        (.pair (.row 4480 2968 4368 7000) (.row 4592 1708 4592 5180))))
    (.pair (.pair (.pair (.row 4624 2312 3400 3808) (.row 4640 2720 2900 3660))
        (.pair (.row 4641 3172 6273 9275) (.row 4704 2968 2968 3136)))
      (.pair (.pair (.row 4732 3094 3094 5460) (.row 4736 1184 6728 6888))
        (.pair (.row 4746 7917 13447 21350) (.row 4810 1752 4625 4823)))))

private def stage4Block14 : Rows :=
  (.pair (.pair (.pair (.pair (.row 4823 1855 4382 4893) (.row 4875 2800 3125 4875))
        (.pair (.row 4942 2471 3367 4046) (.row 4964 986 11570 12264)))
      (.pair (.pair (.row 4984 2296 3738 3934) (.row 5002 2650 3172 4182))
        (.pair (.row 5040 2296 3744 4040) (.row 5050 2210 4432 5858))))
    (.pair (.pair (.pair (.row 5075 1590 8840 10150) (.row 5096 3052 3052 3360))
        (.pair (.row 5100 2000 4380 4420) (.row 5110 5110 5180 10150)))
      (.pair (.pair (.row 5166 2331 3731 4270) (.row 5180 5950 7800 13690))
        (.pair (.row 5252 2828 3152 4524) (.row 5329 2482 3650 4088)))))

private def stage4Block15 : Rows :=
  (.pair (.pair (.pair (.pair (.row 5406 2366 4100 5406) (.row 5440 3000 3052 4148))
        (.pair (.row 5525 3250 5406 8344) (.row 5550 2590 3660 4850)))
      (.pair (.pair (.row 5618 2756 3710 5406) (.row 5712 2380 4068 4432))
        (.pair (.row 5740 2870 3416 4046) (.row 5772 3108 3152 4100))))
    (.pair (.pair (.pair (.row 5811 1043 10000 10413) (.row 5887 3451 3451 6090))
        (.pair (.row 5915 2366 4875 6409) (.row 5916 1968 5300 6188)))
      (.pair (.pair (.row 5950 2870 3570 4060) (.row 5978 4368 5978 10150))
        (.pair (.row 6000 2900 3480 4420) (.row 6068 1708 6000 6068)))))

private def stage4Block16 : Rows :=
  (.pair (.pair (.pair (.pair (.row 6100 2260 4575 5365) (.row 6216 4284 5180 9184))
        (.pair (.row 6230 3115 3367 4732) (.row 6250 2500 4250 5250)))
      (.pair (.pair (.row 6300 3360 3570 3570) (.row 6307 1211 9275 9744))
        (.pair (.row 6375 3250 3400 5250) (.row 6405 1586 6786 7000))))
    (.pair (.pair (.pair (.row 6500 2960 3900 4060) (.row 6630 3250 3570 4100))
        (.pair (.row 6664 3108 3808 4060) (.row 6678 2142 5278 5936)))
      (.pair (.pair (.row 6728 3364 3364 4872) (.row 6734 1369 8281 8480))
        (.pair (.row 6825 3535 6090 9275) (.row 6888 1440 8036 8164)))))

private def stage4Block17 : Rows :=
  (.pair (.pair (.pair (.pair (.row 7175 3115 4060 4305) (.row 7250 3400 3625 4575))
        (.pair (.row 7252 2590 4879 4879) (.row 7420 3710 5050 8200)))
      (.pair (.pair (.row 7450 2980 7630 10250) (.row 7462 3052 7462 10150))
        (.pair (.row 7514 3094 4182 4624) (.row 7548 2958 4292 5330))))
    (.pair (.pair (.pair (.row 7585 3034 6409 8925) (.row 7672 1156 12818 13426))
        (.pair (.row 7685 2900 4573 4823) (.row 7760 1500 10036 10864)))
      (.pair (.pair (.row 7800 3250 4060 5490) (.row 7844 4592 6500 10812))
        (.pair (.row 7930 1830 12950 14500) (.row 8036 1148 11774 11774)))))

private def stage4Block18 : Rows :=
  (.pair (.pair (.pair (.pair (.row 8092 3808 4046 4046) (.row 8125 2525 8125 10150))
        (.pair (.row 8164 1776 8164 8900) (.row 8176 2044 6832 7476)))
      (.pair (.pair (.row 8200 2870 4810 5440) (.row 8344 2366 8344 10150))
        (.pair (.row 8484 3034 4844 5050) (.row 8540 2132 6832 7500))))
    (.pair (.pair (.pair (.row 8610 2132 6786 7154) (.row 8700 3690 4060 4850))
        (.pair (.row 8750 2800 5250 5950) (.row 8760 2616 8164 10220)))
      (.pair (.pair (.row 8840 3480 4450 4810) (.row 8900 1780 10960 12180))
        (.pair (.row 8957 3549 11024 14365) (.row 9010 3710 9150 12580)))))

private def stage4Block19 : Rows :=
  (.pair (.pair (.pair (.pair (.row 9040 3616 4375 6409) (.row 9100 2960 5300 5460))
        (.pair (.row 9434 1776 9434 10150) (.row 9520 3640 4452 6188)))
      (.pair (.pair (.row 9898 4452 7070 11102) (.row 10115 3570 4760 5950))
        (.pair (.row 10150 2870 6090 7280) (.row 10660 4144 4756 7500))))
    (.pair (.pair (.pair (.row 11074 1582 11774 11956) (.row 11760 4060 4872 6188))
        (.pair (.row 11774 4060 5278 5278) (.row 12138 4403 4641 6188)))
      (.pair (.pair (.row 12950 4270 5180 6090) (.row 13690 4810 5180 5550))
        (.pair (.row 13725 3115 8235 10000) (.row 13804 3808 7462 10150)))))

private def stage4Block20 : Rows :=
  (.pair (.pair (.pair (.row 13858 1066 21840 21866) (.row 13872 3808 6120 7208))
      (.pair (.row 14196 3276 7462 7462)
        (.pair (.row 14416 3392 8092 10140) (.row 14500 6000 8900 14500))))
    (.pair (.pair (.row 14800 3700 6970 6970)
        (.pair (.row 17563 4893 6755 9968) (.row 18655 4380 7175 8125)))
      (.pair (.row 19856 4964 6728 8164)
        (.pair (.row 20400 6090 6250 6560) (.row 21756 5068 7252 8400)))))

private def stage4Table : Rows :=
  (.pair (.pair (.pair (.pair stage4Block0 stage4Block1)
        (.pair stage4Block2
          (.pair stage4Block3 stage4Block4)))
      (.pair (.pair stage4Block5 stage4Block6)
        (.pair stage4Block7
          (.pair stage4Block8 stage4Block9))))
    (.pair (.pair (.pair stage4Block10 stage4Block11)
        (.pair stage4Block12
          (.pair stage4Block13 stage4Block14)))
      (.pair (.pair stage4Block15
          (.pair stage4Block16 stage4Block17))
        (.pair stage4Block18
          (.pair stage4Block19 stage4Block20)))))

private theorem stage4_checked : stage4Table.check stage3Mask 40000 840 = true := by
  decide +kernel

private def stage4Mask : ℕ := stage4Table.mask

private theorem stage4_supplied : Realised 3649 2488787804160000000 stage4Mask :=
  stage3_supplied.next (by decide) stage4_checked

private def stage5Block0 : Rows :=
  (.pair (.pair (.pair (.pair (.row 350 490 1220 1230) (.row 574 574 2366 2800))
        (.pair (.row 609 1241 1241 2320) (.row 650 1090 1090 1820)))
      (.pair (.pair (.row 750 750 1700 1750) (.row 848 574 2482 2544))
        (.pair (.row 854 1708 2590 4242) (.row 882 1554 1554 2940))))
    (.pair (.pair (.pair (.row 896 896 1680 1904) (.row 910 910 2800 3570))
        (.pair (.row 1000 1000 1700 2100) (.row 1044 910 1962 2312)))
      (.pair (.pair (.row 1090 1090 1776 2366) (.row 1148 854 2296 2590))
        (.pair (.row 1190 400 5002 5002) (.row 1220 1312 1586 2226)))))

private def stage5Block1 : Rows :=
  (.pair (.pair (.pair (.pair (.row 1275 1480 1530 1750) (.row 1300 1220 1820 2000))
        (.pair (.row 1358 1358 1708 2366) (.row 1378 1325 1752 2117)))
      (.pair (.pair (.row 1400 910 2590 2800) (.row 1456 1092 2240 2492))
        (.pair (.row 1480 1480 1750 1950) (.row 1525 1110 2330 2440))))
    (.pair (.pair (.pair (.row 1526 1590 1898 3052) (.row 1530 1275 2100 2745))
        (.pair (.row 1554 427 6216 6307) (.row 1590 1378 1968 2590)))
      (.pair (.pair (.row 1600 1360 2000 2240) (.row 1616 1484 3706 5050))
        (.pair (.row 1624 1148 2436 2912) (.row 1680 1456 2044 2100)))))

private def stage5Block2 : Rows :=
  (.pair (.pair (.pair (.pair (.row 1690 1300 2210 2730) (.row 1700 1020 2800 2980))
        (.pair (.row 1708 1616 2044 3172) (.row 1734 2074 4624 6630)))
      (.pair (.pair (.row 1750 1750 1750 2100) (.row 1764 1680 1764 2436))
        (.pair (.row 1768 1484 2028 2312) (.row 1776 1924 1972 3504))))
    (.pair (.pair (.pair (.row 1820 560 6825 7175) (.row 1825 1480 2190 2210))
        (.pair (.row 1830 1586 2044 2958) (.row 1850 925 3360 3485)))
      (.pair (.pair (.row 1856 952 3504 3944) (.row 1898 1750 1898 2192))
        (.pair (.row 1904 896 3598 3598) (.row 1908 1708 1908 2320)))))

private def stage5Block3 : Rows :=
  (.pair (.pair (.pair (.pair (.row 1950 1625 2030 2745) (.row 1960 1680 2450 3710))
        (.pair (.row 1961 2296 3250 5406) (.row 1968 1148 3204 3848)))
      (.pair (.pair (.row 1972 1776 1972 3052) (.row 2000 1820 2000 3180))
        (.pair (.row 2023 2023 2023 3570) (.row 2028 1092 3172 3536))))
    (.pair (.pair (.pair (.row 2030 848 5978 6630) (.row 2040 1680 2210 3250))
        (.pair (.row 2044 1394 2555 3219) (.row 2072 6664 7844 14500)))
      (.pair (.pair (.row 2074 2074 2366 4100) (.row 2080 1700 2100 2960))
        (.pair (.row 2100 1616 2716 3900) (.row 2117 1950 2023 2117)))))

private def stage5Block4 : Rows :=
  (.pair (.pair (.pair (.pair (.row 2120 1300 3180 4000) (.row 2125 1825 2000 2975))
        (.pair (.row 2135 1066 3416 3750) (.row 2146 1554 2482 3364)))
      (.pair (.pair (.row 2173 1961 2135 3536) (.row 2184 1820 2016 2716))
        (.pair (.row 2190 1530 5110 6500) (.row 2192 548 7800 8092))))
    (.pair (.pair (.pair (.row 2197 1937 2028 2275) (.row 2210 1700 2190 2870))
        (.pair (.row 2240 1680 2240 2800) (.row 2296 2492 5772 8200)))
      (.pair (.pair (.row 2312 1700 2312 2652) (.row 2320 1940 4144 5916))
        (.pair (.row 2366 1820 2366 2366) (.row 2368 1480 2788 2788)))))

private def stage5Block5 : Rows :=
  (.pair (.pair (.pair (.pair (.row 2378 1680 2522 2522) (.row 2380 1972 2028 2800))
        (.pair (.row 2436 1764 2482 2482) (.row 2440 1700 2440 3180)))
      (.pair (.pair (.row 2450 1680 2590 2590) (.row 2460 1450 2870 3060))
        (.pair (.row 2482 841 4964 5075) (.row 2516 2072 2210 2378))))
    (.pair (.pair (.pair (.row 2520 2100 2100 3360) (.row 2522 1358 3152 3250))
        (.pair (.row 2544 1554 2756 3250) (.row 2548 1708 2548 2800)))
      (.pair (.pair (.row 2550 2000 2210 2590) (.row 2555 3625 3723 7252))
        (.pair (.row 2562 3848 13725 17563) (.row 2590 1950 2320 2590)))))

private def stage5Block6 : Rows :=
  (.pair (.pair (.pair (.pair (.row 2625 1820 2555 2625) (.row 2650 2030 2210 3180))
        (.pair (.row 2652 1750 2652 2738) (.row 2670 1898 2492 2610)))
      (.pair (.pair (.row 2704 1768 2912 4056) (.row 2725 2135 2180 3315))
        (.pair (.row 2730 2044 2366 2590) (.row 2738 1776 2738 2738))))
    (.pair (.pair (.pair (.row 2756 848 5772 6100) (.row 2800 560 8610 8750))
        (.pair (.row 2809 1378 3975 4823) (.row 2842 2450 11774 14196)))
      (.pair (.pair (.row 2856 1526 3150 3416) (.row 2870 2028 2378 3094))
        (.pair (.row 2886 350 13858 13872) (.row 2912 2184 2492 2492)))))

private def stage5Block7 : Rows :=
  (.pair (.pair (.pair (.pair (.row 2960 1700 2960 3180) (.row 2968 1184 4452 4964))
        (.pair (.row 3000 3250 3250 6300) (.row 3034 1937 2788 3885)))
      (.pair (.pair (.row 3050 1830 4420 5950) (.row 3052 2023 2555 3052))
        (.pair (.row 3060 3060 3180 6000) (.row 3094 2023 2625 2968))))
    (.pair (.pair (.pair (.row 3108 2436 2960 4964) (.row 3125 1750 3125 3125))
        (.pair (.row 3132 1392 3900 4452) (.row 3152 1950 2738 3152)))
      (.pair (.pair (.row 3172 2192 2436 3172) (.row 3180 2080 2650 3750))
        (.pair (.row 3250 1750 3250 4100) (.row 3264 1392 4592 5440)))))

private def stage5Block8 : Rows :=
  (.pair (.pair (.pair (.pair (.row 3276 1092 5712 6300) (.row 3360 3200 4964 8036))
        (.pair (.row 3364 2320 2436 3364) (.row 3367 2023 2800 3367)))
      (.pair (.pair (.row 3380 1820 3250 3250) (.row 3400 2960 5110 7930))
        (.pair (.row 3416 3416 5180 8484) (.row 3500 2100 2800 3500))))
    (.pair (.pair (.pair (.row 3536 1768 3416 3552) (.row 3538 1950 3052 3538))
        (.pair (.row 3549 1638 3731 3731) (.row 3570 2192 2738 3570)))
      (.pair (.pair (.row 3598 2738 3598 6000) (.row 3600 2610 3360 5550))
        (.pair (.row 3604 2080 3034 4134) (.row 3625 1950 3125 3625)))))

private def stage5Block9 : Rows :=
  (.pair (.pair (.pair (.pair (.row 3640 1750 3570 3640) (.row 3654 2450 3132 5002))
        (.pair (.row 3723 2482 2809 2809) (.row 3725 1590 7450 8840)))
      (.pair (.pair (.row 3731 1358 5950 6888) (.row 3750 2650 2650 2800))
        (.pair (.row 3770 2525 2525 3360) (.row 3796 1168 5811 6307))))
    (.pair (.pair (.pair (.row 3808 2100 3052 3808) (.row 3816 2436 2652 3816))
        (.pair (.row 3900 2040 3710 5050) (.row 3944 2146 3264 4450)))
      (.pair (.pair (.row 4018 574 11760 11774) (.row 4046 3094 3094 5712))
        (.pair (.row 4056 2756 2756 2912) (.row 4060 780 13804 14416)))))

private def stage5Block10 : Rows :=
  (.pair (.pair (.pair (.pair (.row 4100 2460 2960 4420) (.row 4134 1850 5252 6678))
        (.pair (.row 4148 2320 3052 4148) (.row 4160 2000 3504 3904)))
      (.pair (.pair (.row 4182 1526 5002 5772) (.row 4200 2590 2730 3640))
        (.pair (.row 4250 4250 6000 10150) (.row 4272 2424 3094 4450))))
    (.pair (.pair (.pair (.row 4350 2610 2960 3250) (.row 4368 2716 2716 3640))
        (.pair (.row 4375 2800 2975 2975) (.row 4380 2555 3600 5525)))
      (.pair (.pair (.row 4394 2366 3198 3536) (.row 4420 2210 6250 8200))
        (.pair (.row 4440 1820 4100 4440) (.row 4450 2670 2980 3250)))))

private def stage5Block11 : Rows :=
  (.pair (.pair (.pair (.pair (.row 4452 2650 3034 4704) (.row 4550 2730 2870 3500))
        (.pair (.row 4624 2312 3400 3808) (.row 4640 1700 4640 5180)))
      (.pair (.pair (.row 4662 1554 5166 5712) (.row 4732 2912 3094 3094))
        (.pair (.row 4736 1184 6728 6888) (.row 4745 1533 7760 8957))))
    (.pair (.pair (.pair (.row 4760 1092 7420 7672) (.row 4770 1898 4250 4452))
        (.pair (.row 4875 2800 3125 4875) (.row 4930 4292 7930 12138)))
      (.pair (.pair (.row 5002 2650 3172 4182) (.row 5040 2940 3204 3264))
        (.pair (.row 5050 3180 5050 7930) (.row 5096 3052 3052 3360)))))

private def stage5Block12 : Rows :=
  (.pair (.pair (.pair (.pair (.row 5110 5110 5180 10150) (.row 5124 1164 13804 14800))
        (.pair (.row 5180 5950 7800 13690) (.row 5194 2226 4018 4144)))
      (.pair (.pair (.row 5250 3150 3500 5950) (.row 5278 3710 8176 11774))
        (.pair (.row 5300 1230 7250 7420) (.row 5329 2555 3796 5329))))
    (.pair (.pair (.pair (.row 5330 2210 4100 4350) (.row 5406 2366 4100 5406))
        (.pair (.row 5440 2192 4368 5440) (.row 5480 1220 7548 7672)))
      (.pair (.pair (.row 5490 3060 3975 6405) (.row 5525 3250 5406 8344))
        (.pair (.row 5600 2800 3640 3640) (.row 5618 2756 3710 5406)))))

private def stage5Block13 : Rows :=
  (.pair (.pair (.pair (.pair (.row 5800 3200 3219 3731) (.row 5945 2670 5950 8200))
        (.pair (.row 5950 5002 5100 9898) (.row 5978 4368 5978 10150)))
      (.pair (.pair (.row 6000 3250 3600 5950) (.row 6068 1708 6000 6068))
        (.pair (.row 6090 2121 4984 5887) (.row 6150 2610 4250 5740))))
    (.pair (.pair (.pair (.row 6205 1825 18655 20400) (.row 6253 2405 4407 4732))
        (.pair (.row 6344 2968 3700 4148) (.row 6375 3125 4100 6375)))
      (.pair (.pair (.row 6500 2320 5180 6500) (.row 6630 3250 3570 4100))
        (.pair (.row 6660 3198 3552 4350) (.row 6734 3094 4144 6230)))))

private def stage5Block14 : Rows :=
  (.pair (.pair (.pair (.pair (.row 6784 2544 4592 4736) (.row 6825 2555 5180 6825))
        (.pair (.row 6888 1440 8036 8164) (.row 6890 3434 3434 4368)))
      (.pair (.pair (.row 7072 2968 4056 4624) (.row 7098 2912 4823 6825))
        (.pair (.row 7140 3150 3808 4942) (.row 7252 2590 4746 5096))))
    (.pair (.pair (.pair (.row 7280 3094 4074 4480) (.row 7298 3616 4641 7585))
        (.pair (.row 7420 3710 5050 8200) (.row 7446 2482 5040 5618)))
      (.pair (.pair (.row 7462 3052 7462 10150) (.row 7500 1450 8700 8750))
        (.pair (.row 7514 3094 4182 4624) (.row 7685 2555 6000 7685)))))

private def stage5Block15 : Rows :=
  (.pair (.pair (.pair (.pair (.row 7800 2080 7420 8700) (.row 7930 1830 12950 14500))
        (.pair (.row 8200 2870 4810 5440) (.row 8268 2044 7844 9040)))
      (.pair (.pair (.row 8344 2366 8344 10150) (.row 8484 2020 19856 21756))
        (.pair (.row 8540 2555 6825 8540) (.row 8700 2320 6500 7420))))
    (.pair (.pair (.pair (.row 8840 3480 4450 4810) (.row 8880 3816 4250 6734))
        (.pair (.row 9010 2100 7930 9010) (.row 9250 3700 4375 4875)))
      (.pair (.pair (.row 9434 1776 9434 10150) (.row 9464 3640 4732 4732))
        (.pair (.row 9492 3362 8164 11074) (.row 10150 2030 8750 9520)))))

private def stage5Block16 : Rows :=
  (.pair (.pair (.pair (.row 10192 2912 6216 7672) (.row 10660 5180 6000 10660))
      (.pair (.row 10675 2135 9100 10115)
        (.pair (.row 12950 2590 8610 9520) (.row 13690 4810 5180 5550))))
    (.pair (.pair (.row 13858 4264 5811 5915)
        (.pair (.row 13872 3944 5950 7514) (.row 14280 4942 4942 6300)))
      (.pair (.row 14500 6000 8900 14500)
        (.pair (.row 18655 4380 7175 8125) (.row 20400 4000 8760 8840)))))

private def stage5Table : Rows :=
  (.pair (.pair (.pair (.pair stage5Block0 stage5Block1)
        (.pair stage5Block2 stage5Block3))
      (.pair (.pair stage5Block4 stage5Block5)
        (.pair stage5Block6 stage5Block7)))
    (.pair (.pair (.pair stage5Block8 stage5Block9)
        (.pair stage5Block10 stage5Block11))
      (.pair (.pair stage5Block12 stage5Block13)
        (.pair stage5Block14
          (.pair stage5Block15 stage5Block16)))))

private theorem stage5_checked : stage5Table.check stage4Mask 40000 840 = true := by
  decide +kernel

private def stage5Mask : ℕ := stage5Table.mask

private theorem stage5_supplied : Realised 3649 5203014376673865791176704000000000000000 stage5Mask :=
  stage4_supplied.next (by decide) stage5_checked

private def stage6Block0 : Rows :=
  (.pair (.pair (.pair (.pair (.row 350 910 910 1680) (.row 530 650 1590 2000))
        (.pair (.row 650 1090 1090 1820) (.row 700 1190 1190 2100)))
      (.pair (.pair (.row 750 750 1700 1750) (.row 780 1300 2380 3600))
        (.pair (.row 800 1480 1480 2800) (.row 812 910 1526 1624))))
    (.pair (.pair (.pair (.row 848 574 2482 2544) (.row 875 1275 2450 3625))
        (.pair (.row 910 910 2800 3570) (.row 928 854 1856 1898)))
      (.pair (.pair (.row 984 1044 1700 2296) (.row 986 609 2725 2756))
        (.pair (.row 1000 1000 1700 2100) (.row 1020 750 3640 4250)))))

private def stage6Block1 : Rows :=
  (.pair (.pair (.pair (.pair (.row 1050 910 2100 2590) (.row 1092 1358 1358 1820))
        (.pair (.row 1120 1400 1400 1680) (.row 1148 1148 1700 2192)))
      (.pair (.pair (.row 1200 1000 2080 2520) (.row 1218 882 2320 2482))
        (.pair (.row 1225 1190 1750 1960) (.row 1275 1480 1530 1750))))
    (.pair (.pair (.pair (.row 1300 1220 1820 2000) (.row 1358 1358 1708 2366))
        (.pair (.row 1400 1400 1820 1820) (.row 1450 1220 2030 2550)))
      (.pair (.pair (.row 1456 1456 1708 2436) (.row 1480 1480 1750 1950))
        (.pair (.row 1526 1590 1898 3052) (.row 1530 2550 3600 6090)))))

private def stage6Block2 : Rows :=
  (.pair (.pair (.pair (.pair (.row 1590 1378 1968 2590) (.row 1624 1148 2436 2912))
        (.pair (.row 1680 1456 2044 2100) (.row 1682 2146 2146 4060)))
      (.pair (.pair (.row 1696 1624 1768 2544) (.row 1700 1690 1690 2380))
        (.pair (.row 1708 1616 2044 3172) (.row 1734 2074 4624 6630))))
    (.pair (.pair (.pair (.row 1750 1750 1750 2100) (.row 1768 1734 1750 2704))
        (.pair (.row 1776 2240 6068 8268) (.row 1785 1400 2590 3570)))
      (.pair (.pair (.row 1825 1480 2190 2210) (.row 1898 1750 1898 2192))
        (.pair (.row 1904 896 3598 3598) (.row 1950 2670 2800 5330)))))

private def stage6Block3 : Rows :=
  (.pair (.pair (.pair (.pair (.row 1972 1776 1972 3052) (.row 2000 1820 2000 3180))
        (.pair (.row 2023 1904 2023 2023) (.row 2028 1300 2704 3276)))
      (.pair (.pair (.row 2030 848 5978 6630) (.row 2072 1708 2072 2436))
        (.pair (.row 2074 2074 2366 4100) (.row 2100 1750 2030 2520))))
    (.pair (.pair (.pair (.row 2117 1950 2023 2117) (.row 2173 1961 2135 3536))
        (.pair (.row 2184 1624 2380 3276) (.row 2190 1530 5110 6500)))
      (.pair (.pair (.row 2197 2184 2522 4394) (.row 2210 1700 2190 2870))
        (.pair (.row 2220 1908 2125 3367) (.row 2296 1148 4732 5600)))))

private def stage6Block4 : Rows :=
  (.pair (.pair (.pair (.pair (.row 2312 1904 2074 2550) (.row 2320 1000 3900 4060))
        (.pair (.row 2366 1820 2366 2366) (.row 2378 1680 2522 2522)))
      (.pair (.pair (.row 2380 1972 2028 2800) (.row 2400 2120 2120 2240))
        (.pair (.row 2436 1764 2482 2482) (.row 2440 1700 2440 3180))))
    (.pair (.pair (.pair (.row 2460 1850 2312 2562) (.row 2482 1525 2912 3723))
        (.pair (.row 2516 2072 2210 2378) (.row 2520 2100 2100 2520)))
      (.pair (.pair (.row 2522 1358 3152 3250) (.row 2544 1554 2756 3250))
        (.pair (.row 2548 1708 2548 2800) (.row 2550 2000 2210 2590)))))

private def stage6Block5 : Rows :=
  (.pair (.pair (.pair (.pair (.row 2555 3625 3723 7252) (.row 2562 1904 2366 2562))
        (.pair (.row 2590 1950 2320 2590) (.row 2600 2120 2380 3900)))
      (.pair (.pair (.row 2650 1590 2870 2960) (.row 2704 1820 2704 3796))
        (.pair (.row 2730 2044 2366 2590) (.row 2738 1776 2738 2738))))
    (.pair (.pair (.pair (.row 2756 2756 7446 10150) (.row 2800 2240 2380 2380))
        (.pair (.row 2842 1708 2842 3570) (.row 2870 2028 2378 3094)))
      (.pair (.pair (.row 2886 350 13858 13872) (.row 2912 2184 2296 2800))
        (.pair (.row 2960 1700 2960 3180) (.row 2968 2544 2842 5002)))))

private def stage6Block6 : Rows :=
  (.pair (.pair (.pair (.pair (.row 3000 1600 3250 3250) (.row 3050 1830 4420 5950))
        (.pair (.row 3052 2023 2555 3052) (.row 3060 3060 3180 6000)))
      (.pair (.pair (.row 3094 2023 2625 2968) (.row 3108 1148 4550 4662))
        (.pair (.row 3125 1750 3125 3125) (.row 3152 1950 2738 3152))))
    (.pair (.pair (.pair (.row 3172 2192 2436 3172) (.row 3180 2080 2650 3750))
        (.pair (.row 3250 1750 3250 4100) (.row 3276 1776 3180 3276)))
      (.pair (.pair (.row 3360 2520 2800 4760) (.row 3362 1968 3034 3034))
        (.pair (.row 3364 2320 2436 3364) (.row 3367 2023 2800 3367)))))

private def stage6Block7 : Rows :=
  (.pair (.pair (.pair (.pair (.row 3392 2184 6784 8840) (.row 3400 2960 5110 7930))
        (.pair (.row 3468 1904 3060 3604) (.row 3480 2368 2482 3250)))
      (.pair (.pair (.row 3500 2100 2800 3500) (.row 3538 1950 3052 3538))
        (.pair (.row 3549 2184 3094 4550) (.row 3570 2192 2738 3570))))
    (.pair (.pair (.pair (.row 3598 2738 3598 6000) (.row 3600 2040 3000 3360))
        (.pair (.row 3604 2080 3034 4134) (.row 3625 1950 3125 3625)))
      (.pair (.pair (.row 3640 1750 3570 3640) (.row 3654 2450 3132 5002))
        (.pair (.row 3721 2440 2562 3538) (.row 3723 2482 2809 2809)))))

private def stage6Block8 : Rows :=
  (.pair (.pair (.pair (.pair (.row 3731 1358 5950 6888) (.row 3770 2028 3598 4930))
        (.pair (.row 3808 2100 3052 3808) (.row 3822 1456 5194 6090)))
      (.pair (.pair (.row 3900 2870 3000 5330) (.row 3944 2146 3264 4450))
        (.pair (.row 3975 1590 4250 4760) (.row 4046 2380 3094 3094))))
    (.pair (.pair (.pair (.row 4056 2756 2756 2912) (.row 4060 1972 3500 4272))
        (.pair (.row 4100 2460 2960 4420) (.row 4148 2320 3052 4148)))
      (.pair (.pair (.row 4182 1526 4624 5002) (.row 4200 2590 2730 3640))
        (.pair (.row 4250 4250 6000 10150) (.row 4368 2856 2912 2968)))))

private def stage6Block9 : Rows :=
  (.pair (.pair (.pair (.pair (.row 4380 2555 3600 5525) (.row 4394 2197 3367 3900))
        (.pair (.row 4420 1700 7280 8700) (.row 4440 1820 4100 4440)))
      (.pair (.pair (.row 4550 2730 2870 3500) (.row 4624 2312 3400 3808))
        (.pair (.row 4640 1700 4640 5180) (.row 4662 2562 3108 3654))))
    (.pair (.pair (.pair (.row 4732 2912 3094 3094) (.row 4760 2380 3500 3640))
        (.pair (.row 4770 1898 4250 4452) (.row 4875 2800 3125 4875)))
      (.pair (.pair (.row 4930 2550 3250 4060) (.row 5000 2800 3050 3750))
        (.pair (.row 5002 2650 3172 4182) (.row 5040 2520 3360 4200)))))

private def stage6Block10 : Rows :=
  (.pair (.pair (.pair (.pair (.row 5050 2652 5050 7298) (.row 5070 1950 4420 4550))
        (.pair (.row 5075 1590 8840 10150) (.row 5100 2000 4380 4420)))
      (.pair (.pair (.row 5110 5110 5180 10150) (.row 5180 5950 7800 13690))
        (.pair (.row 5329 2555 3796 5329) (.row 5330 2210 4100 4350))))
    (.pair (.pair (.pair (.row 5406 2366 4100 5406) (.row 5440 3000 3052 4148))
        (.pair (.row 5460 2030 4550 4760) (.row 5490 2436 5490 7446)))
      (.pair (.pair (.row 5525 3250 5406 8344) (.row 5551 2197 5978 7685))
        (.pair (.row 5600 2800 3640 3640) (.row 5618 2650 3604 4134)))))

private def stage6Block11 : Rows :=
  (.pair (.pair (.pair (.pair (.row 5800 2135 4640 4745) (.row 5850 2210 4450 5040))
        (.pair (.row 5936 2482 4018 4736) (.row 5945 2670 5950 8200)))
      (.pair (.pair (.row 5950 2870 3570 4060) (.row 5978 4368 5978 10150))
        (.pair (.row 6000 3250 3600 5950) (.row 6150 2320 6150 7930))))
    (.pair (.pair (.pair (.row 6205 1825 18655 20400) (.row 6222 2704 4046 5490))
        (.pair (.row 6240 2800 3944 4056) (.row 6253 2886 6890 9464)))
      (.pair (.pair (.row 6300 3360 3570 3570) (.row 6344 1708 6253 6375))
        (.pair (.row 6375 3125 4100 6375) (.row 6500 2960 3900 4060)))))

private def stage6Block12 : Rows :=
  (.pair (.pair (.pair (.pair (.row 6630 3250 3570 4100) (.row 6660 2550 4440 4770))
        (.pair (.row 6728 3364 3364 4640) (.row 6800 3380 3380 4760)))
      (.pair (.pair (.row 6825 2555 5180 6825) (.row 6890 3570 4100 6890))
        (.pair (.row 7000 3500 3500 5600) (.row 7072 2968 4056 4624))))
    (.pair (.pair (.pair (.row 7098 3367 3549 4732) (.row 7140 2800 5180 7140))
        (.pair (.row 7175 2870 4250 5480) (.row 7252 3108 7420 10192)))
      (.pair (.pair (.row 7300 2960 4380 4420) (.row 7420 1904 7420 8484))
        (.pair (.row 7446 2482 5040 5618) (.row 7462 3052 7462 10150)))))

private def stage6Block13 : Rows :=
  (.pair (.pair (.pair (.pair (.row 7540 3360 3770 5050) (.row 7548 2516 5618 7098))
        (.pair (.row 7685 2555 6000 7685) (.row 7738 2173 6205 7098)))
      (.pair (.pair (.row 7800 3250 4060 5490) (.row 7930 1830 12950 14500))
        (.pair (.row 8092 3808 4046 4046) (.row 8112 2184 6344 7072))))
    (.pair (.pair (.pair (.row 8125 3725 3900 4375) (.row 8344 2366 8344 10150))
        (.pair (.row 8427 2968 4770 5618) (.row 8540 2555 6825 8540)))
      (.pair (.pair (.row 8700 2320 6500 7420) (.row 8880 3816 4250 6734))
        (.pair (.row 9010 2100 7930 9010) (.row 9248 3944 3944 5440)))))

private def stage6Block14 : Rows :=
  (.pair (.pair (.pair (.pair (.row 9250 3125 6825 9250) (.row 9434 1776 9434 10150))
        (.pair (.row 9464 3640 4732 4732) (.row 9802 3172 5278 6630)))
      (.pair (.pair (.row 10080 4200 4200 5040) (.row 10140 3900 7280 10660))
        (.pair (.row 10150 2870 6090 7280) (.row 10192 3416 5096 5600))))
    (.pair (.pair (.pair (.row 10248 3808 4732 5124) (.row 10500 3640 5110 5250))
        (.pair (.row 10660 5180 6000 10660) (.row 11830 4550 4550 7280)))
      (.pair (.pair (.row 12025 5330 9250 14280) (.row 12720 4160 5300 7500))
        (.pair (.row 13000 3500 6500 8200) (.row 13600 4440 5440 5800)))))

private def stage6Block15 : Rows :=
  (.pair (.pair (.pair (.row 13690 2590 8880 9250) (.row 13804 3808 7462 10150))
      (.pair (.row 13858 3731 6253 7072)
        (.pair (.row 13872 3944 5950 7514) (.row 14280 2380 10150 10150))))
    (.pair (.pair (.row 14416 4160 6068 8268) (.row 14840 2870 8700 9010))
      (.pair (.row 15725 5180 5525 5945)
        (.pair (.row 18655 3367 9492 10675) (.row 20400 5800 6660 10660)))))

private def stage6Table : Rows :=
  (.pair (.pair (.pair (.pair stage6Block0 stage6Block1)
        (.pair stage6Block2 stage6Block3))
      (.pair (.pair stage6Block4 stage6Block5)
        (.pair stage6Block6 stage6Block7)))
    (.pair (.pair (.pair stage6Block8 stage6Block9)
        (.pair stage6Block10 stage6Block11))
      (.pair (.pair stage6Block12 stage6Block13)
        (.pair stage6Block14 stage6Block15))))

private theorem stage6_checked : stage6Table.check stage5Mask 40000 840 = true := by
  decide +kernel

private def stage6Mask : ℕ := stage6Table.mask

private theorem stage6_supplied : Realised 3649 22739941227254946386519608066533755123697439935037440000000000000000000000000000000 stage6Mask :=
  stage5_supplied.next (by decide) stage6_checked

/-- The initial construction reaches a common positive integer multiple of every seed value. -/
theorem heronBeanstalk_3649_infinite : ¬ (HeronBeanstalk 3649).Finite := by
  have ready := stage6_supplied
  have e : stage6Mask = seedTable.mask := by decide +kernel
  rw [e] at ready
  exact realised_infinite checked (by decide) (q := 350) (by decide +kernel) (by decide) ready

theorem infinite_for_all_ge_3649 {n : ℕ} (hn : 3649 ≤ n) : ¬ (HeronBeanstalk n).Finite :=
  fun hf => heronBeanstalk_3649_infinite (hf.subset (fun _ hx => Grows.mono hx hn))


/-! ## A separate certificate using only scalene triangles

This variant is strictly more restrictive. All sides at every step,
including the first, are required to be pairwise distinct. -/

inductive ScaleneGrows (n : ℕ) : ℕ → Prop
  | base {x} : 0 < x → x ≤ n → ScaleneGrows n x
  | area {a b c k} : ScaleneGrows n a → ScaleneGrows n b → ScaleneGrows n c →
      a < b → b < c → IsArea a b c k → ScaleneGrows n k

def ScaleneBeanstalk (n : ℕ) : Set ℕ := {x | ScaleneGrows n x}

theorem scalene_subset (n : ℕ) : ScaleneBeanstalk n ⊆ HeronBeanstalk n := by
  intro x h
  change ScaleneGrows n x at h
  change Grows n x
  induction h with
  | base hp hb => exact .base hp hb
  | area _ _ _ _ _ he ha hb hc => exact .area ha hb hc he

private def Rows.distinct (bits n r : ℕ) : Rows → Bool
  | .row q a b c => decide (0 < q ∧ q ≤ n ∧
      bits.testBit a = true ∧ bits.testBit b = true ∧ bits.testBit c = true ∧
      a < b ∧ b < c ∧ IsArea a b c (r*q))
  | .pair left right => left.distinct bits n r && right.distinct bits n r

private theorem Rows.distinct_sound {bits n r : ℕ} (w : Rows) (h : w.distinct bits n r = true)
    {q : ℕ} (hh : w.mask.testBit q = true) :
    0 < q ∧ q ≤ n ∧ ∃ a b c, bits.testBit a = true ∧ bits.testBit b = true ∧
      bits.testBit c = true ∧ a < b ∧ b < c ∧ IsArea a b c (r*q) := by
  induction w with
  | row t a b c =>
    simp only [Rows.mask, Nat.testBit_two_pow, decide_eq_true_eq] at hh
    subst q
    simp only [Rows.distinct, decide_eq_true_eq] at h
    exact ⟨h.1, h.2.1, a, b, c, h.2.2⟩
  | pair l r il ir =>
    simp only [Rows.mask, Nat.testBit_or, Bool.or_eq_true] at hh
    simp only [Rows.distinct, Bool.and_eq_true] at h
    exact hh.elim (il h.1) (ir h.2)

private theorem scalene_repeat {w : Rows} {n r q : ℕ}
    (h : w.distinct w.mask n r = true) (hr : 2 ≤ r) (hq : w.mask.testBit q = true) :
    ¬ (ScaleneBeanstalk n).Finite := by
  have hpos := (w.distinct_sound h hq).1
  have grow : ∀ j : ℕ, ∃ t : ℕ, j < t ∧
      ∀ x, w.mask.testBit x = true → ScaleneGrows n (t*x) := by
    intro j
    induction j with
    | zero =>
      refine ⟨1, by decide, fun x hx => ?_⟩
      rw [one_mul]
      have hh := w.distinct_sound h hx
      exact .base hh.1 hh.2.1
    | succ j ih =>
      obtain ⟨t,ht,hp⟩ := ih
      have ht' : 0 < t := by omega
      have h₁ : t ≤ t^2 := by simpa using Nat.pow_le_pow_right ht' (by decide : 1 ≤ 2)
      have h₂ := Nat.mul_le_mul_left (t^2) hr
      refine ⟨t^2*r, by omega, fun x hx => ?_⟩
      obtain ⟨_,_,a,b,c,ha,hb,hc,hab,hbc,he⟩ := w.distinct_sound h hx
      rw [mul_assoc]
      exact .area (hp a ha) (hp b hb) (hp c hc)
        (Nat.mul_lt_mul_of_pos_left hab ht') (Nat.mul_lt_mul_of_pos_left hbc ht') (he.scale ht')
  intro hf
  obtain ⟨M,hM⟩ := hf.bddAbove
  obtain ⟨t,ht,hm⟩ := grow M
  have hub : t*q ≤ M := hM (hm q hq)
  have hlo := Nat.mul_le_mul_left t (show 1 ≤ q from hpos)
  omega

private def strictBlock0 : Rows :=
  (.pair (.pair (.pair (.pair (.row 745 745 4575 5110) (.row 1060 1300 3180 4000))
        (.pair (.row 1120 1120 3640 4200) (.row 1220 1220 3900 4640)))
      (.pair (.pair (.row 1300 1820 2500 3480) (.row 1369 1369 3367 3552))
        (.pair (.row 1500 1500 3400 3500) (.row 1600 1120 4880 5200))))
    (.pair (.pair (.pair (.row 1624 1820 3052 3248) (.row 1632 1904 2952 3848))
        (.pair (.row 1696 2184 6784 8840) (.row 1750 2100 2800 3500)))
      (.pair (.pair (.row 1776 1924 4896 6500) (.row 1780 2730 6290 8900))
        (.pair (.row 1820 1750 3570 3640) (.row 1850 1850 3390 3640)))))

private def strictBlock1 : Rows :=
  (.pair (.pair (.pair (.pair (.row 1856 1632 4880 6032) (.row 1904 1904 3416 4200))
        (.pair (.row 1924 1850 3536 4234) (.row 1930 2912 3298 5790)))
      (.pair (.pair (.row 1968 1856 4920 6344) (.row 2037 2037 3367 4046))
        (.pair (.row 2040 2500 3280 5100) (.row 2050 2460 2960 4420))))
    (.pair (.pair (.pair (.row 2100 1820 4200 5180) (.row 2180 2180 3552 4732))
        (.pair (.row 2184 1750 7298 8788) (.row 2260 2600 3050 3390)))
      (.pair (.pair (.row 2380 2380 3500 3640) (.row 2436 2716 4060 6216))
        (.pair (.row 2450 2450 3640 5110) (.row 2460 2050 6720 8450)))))

private def strictBlock2 : Rows :=
  (.pair (.pair (.pair (.pair (.row 2500 2500 3400 3900) (.row 2600 2260 3900 4240))
        (.pair (.row 2716 2716 3416 4732) (.row 2730 2180 5040 6500)))
      (.pair (.pair (.row 2738 2960 3108 4292) (.row 2788 2100 5044 6304))
        (.pair (.row 2800 1820 5180 5600) (.row 2900 2040 6100 7540))))
    (.pair (.pair (.pair (.row 2912 2912 3416 4872) (.row 2925 3180 3390 3570))
        (.pair (.row 2952 2952 3552 5304) (.row 2960 2960 3500 3900)))
      (.pair (.pair (.row 3016 3016 4046 6250) (.row 3050 2260 4575 5365))
        (.pair (.row 3052 3180 3796 6104) (.row 3108 4284 5180 9184)))))

private def strictBlock3 : Rows :=
  (.pair (.pair (.pair (.pair (.row 3120 2460 4420 5600) (.row 3180 1750 16854 18496))
        (.pair (.row 3248 1624 8400 9464) (.row 3280 2600 4240 4920)))
      (.pair (.pair (.row 3298 2037 6565 7888) (.row 3332 3332 3360 4732))
        (.pair (.row 3360 2716 4284 5600) (.row 3364 1624 7076 7540))))
    (.pair (.pair (.pair (.row 3367 1369 8281 8480) (.row 3380 3380 3640 3900))
        (.pair (.row 3390 2260 5068 5328) (.row 3392 3248 3536 5088)))
      (.pair (.pair (.row 3400 3390 3400 5110) (.row 3416 1060 19604 20496))
        (.pair (.row 3480 4240 5220 9100) (.row 3500 3380 3480 4900)))))

private def strictBlock4 : Rows :=
  (.pair (.pair (.pair (.pair (.row 3536 3050 3934 5304) (.row 3552 3248 5328 8000))
        (.pair (.row 3570 2800 5180 7140) (.row 3640 1120 13650 14350)))
      (.pair (.pair (.row 3700 1850 6720 6970) (.row 3796 4056 4964 8500))
        (.pair (.row 3848 3016 4292 5124) (.row 3874 3390 3874 5476))))
    (.pair (.pair (.pair (.row 3885 2925 4640 6125) (.row 3900 1060 13780 14280))
        (.pair (.row 3934 3364 3934 5050) (.row 4000 3640 4000 6360)))
      (.pair (.pair (.row 4046 2380 5712 6188) (.row 4056 2600 5408 6552))
        (.pair (.row 4060 1696 11956 13260) (.row 4160 3364 4160 5476)))))

private def strictBlock5 : Rows :=
  (.pair (.pair (.pair (.pair (.row 4200 3500 4060 5040) (.row 4234 3900 4046 4234))
        (.pair (.row 4240 2600 6360 8000) (.row 4284 2716 7140 9184)))
      (.pair (.pair (.row 4292 3108 4964 6728) (.row 4368 3248 4760 6552))
        (.pair (.row 4394 3874 4056 4550) (.row 4420 3500 4420 6360))))
    (.pair (.pair (.pair (.row 4452 3640 4452 6748) (.row 4480 3360 4480 5600))
        (.pair (.row 4550 2960 5300 5460) (.row 4575 1220 14045 14625)))
      (.pair (.pair (.row 4624 3400 4624 5304) (.row 4640 3120 5000 5800))
        (.pair (.row 4732 2912 5460 6188) (.row 4760 3640 4452 6188)))))

private def strictBlock6 : Rows :=
  (.pair (.pair (.pair (.pair (.row 4872 3248 5068 6300) (.row 4880 3400 4880 6360))
        (.pair (.row 4896 3016 5600 6936) (.row 4900 3500 4760 5460)))
      (.pair (.pair (.row 4920 3700 4624 5124) (.row 4964 1600 10658 11102))
        (.pair (.row 5000 3400 5000 5600) (.row 5040 4452 6552 10500))))
    (.pair (.pair (.pair (.row 5044 2716 6304 6500) (.row 5050 745 24240 24505))
        (.pair (.row 5068 3367 5068 5901) (.row 5070 3380 5200 5460)))
      (.pair (.pair (.row 5088 3108 5512 6500) (.row 5100 4000 4420 5180))
        (.pair (.row 5110 7250 7446 14504) (.row 5124 3416 5166 6790)))))

private def strictBlock7 : Rows :=
  (.pair (.pair (.pair (.pair (.row 5166 5166 8736 13650) (.row 5180 3900 4640 5180))
        (.pair (.row 5200 3640 5000 6960) (.row 5220 5220 7140 12000)))
      (.pair (.pair (.row 5300 4060 4420 6360) (.row 5304 3500 5304 5476))
        (.pair (.row 5328 1776 10092 10332) (.row 5365 1850 9750 9860))))
    (.pair (.pair (.pair (.row 5408 4160 4368 6032) (.row 5460 3500 5460 5600))
        (.pair (.row 5476 2738 6734 7104) (.row 5512 1904 11236 12300)))
      (.pair (.pair (.row 5600 2800 6720 7280) (.row 5668 5668 6748 12000))
        (.pair (.row 5684 3416 5684 7140) (.row 5712 3416 5712 6104)))))

private def strictBlock8 : Rows :=
  (.pair (.pair (.pair (.pair (.row 5790 3400 5790 6250) (.row 5800 2380 8760 9860))
        (.pair (.row 5887 2436 10150 11774) (.row 5901 3934 5068 6734)))
      (.pair (.pair (.row 5920 3400 5920 6360) (.row 5936 5088 5684 10004))
        (.pair (.row 6032 3874 8480 11774) (.row 6100 1500 17080 18020))))
    (.pair (.pair (.pair (.row 6104 4046 5110 6104) (.row 6125 4200 6125 9275))
        (.pair (.row 6188 4452 4732 7000) (.row 6205 4234 25584 29750)))
      (.pair (.pair (.row 6216 2900 7252 7488) (.row 6240 3640 5800 7200))
        (.pair (.row 6250 3500 7500 10000) (.row 6290 4200 5050 6290)))))

private def strictBlock9 : Rows :=
  (.pair (.pair (.pair (.pair (.row 6300 3360 6300 7140) (.row 6304 3900 5476 6304))
        (.pair (.row 6344 5044 7888 12444) (.row 6360 4160 5300 7500)))
      (.pair (.pair (.row 6496 3640 6104 6496) (.row 6500 3500 6500 8200))
        (.pair (.row 6528 4640 5328 8528) (.row 6552 3552 6360 6552))))
    (.pair (.pair (.pair (.row 6565 3885 7225 10100) (.row 6596 5044 6936 11300))
        (.pair (.row 6720 5040 5600 9520) (.row 6728 4640 4872 6728)))
      (.pair (.pair (.row 6734 4046 5600 6734) (.row 6748 5044 8900 13496))
        (.pair (.row 6760 2600 9100 10140) (.row 6784 1968 11600 11872)))))

private def strictBlock10 : Rows :=
  (.pair (.pair (.pair (.pair (.row 6790 6790 13650 20300) (.row 6800 3640 6360 6800))
        (.pair (.row 6832 3500 6748 6832) (.row 6936 4896 12376 17000)))
      (.pair (.pair (.row 6960 3400 6960 8200) (.row 6970 4640 5050 6970))
        (.pair (.row 7000 4200 5600 7000) (.row 7076 3900 6104 7076))))
    (.pair (.pair (.pair (.row 7098 4368 6188 9100) (.row 7104 3848 9792 13000))
        (.pair (.row 7140 4760 5068 7308) (.row 7200 4200 6240 8760)))
      (.pair (.pair (.row 7208 3392 8092 10140) (.row 7225 3570 6970 8500))
        (.pair (.row 7250 3900 6250 7250) (.row 7252 3640 6748 7252)))))

private def strictBlock11 : Rows :=
  (.pair (.pair (.pair (.pair (.row 7280 3500 7140 7280) (.row 7298 4872 5050 7298))
        (.pair (.row 7308 2436 12600 14196) (.row 7400 3700 8092 10608)))
      (.pair (.pair (.row 7442 4880 5124 7076) (.row 7446 4964 5936 9540))
        (.pair (.row 7488 4056 6216 7200) (.row 7500 4200 6250 8450))))
    (.pair (.pair (.pair (.row 7540 4550 5800 6290) (.row 7644 3364 7644 8200))
        (.pair (.row 7800 4760 5800 6240) (.row 7808 2788 9412 9760)))
      (.pair (.pair (.row 7888 4292 6528 8900) (.row 8000 3400 8000 8200))
        (.pair (.row 8092 3332 8296 8364) (.row 8200 4920 5920 8840)))))

private def strictBlock12 : Rows :=
  (.pair (.pair (.pair (.pair (.row 8281 4550 6188 7098) (.row 8296 4640 6104 8296))
        (.pair (.row 8320 4640 8320 12000) (.row 8364 3052 9248 10004)))
      (.pair (.pair (.row 8400 5166 5600 6734) (.row 8450 4420 6500 7280))
        (.pair (.row 8480 4760 6032 7208) (.row 8500 8500 12000 20300))))
    (.pair (.pair (.pair (.row 8528 2900 10608 11972) (.row 8584 5304 5600 8584))
        (.pair (.row 8736 3392 8880 10192) (.row 8760 5110 7200 11050)))
      (.pair (.pair (.row 8788 4394 6734 7800) (.row 8840 3400 14560 17400))
        (.pair (.row 8880 3640 8200 8880) (.row 8900 1780 16820 17000)))))

private def strictBlock13 : Rows :=
  (.pair (.pair (.pair (.pair (.row 8904 4452 8092 11200) (.row 9048 7250 7298 13872))
        (.pair (.row 9100 4550 6970 9280) (.row 9184 4732 6748 9184)))
      (.pair (.pair (.row 9248 1904 17680 18496) (.row 9275 1930 17680 18550))
        (.pair (.row 9280 6960 9520 16000) (.row 9360 5100 6300 8880))))
    (.pair (.pair (.pair (.row 9412 6104 9412 14892) (.row 9464 3640 8736 9464))
        (.pair (.row 9520 4760 7000 7280) (.row 9540 3796 8500 8904)))
      (.pair (.pair (.row 9620 4292 11492 15000) (.row 9750 5600 6250 9750))
        (.pair (.row 9760 5124 6596 9280) (.row 9792 5328 6528 6960)))))

private def strictBlock14 : Rows :=
  (.pair (.pair (.pair (.pair (.row 9800 3640 10500 12740) (.row 9860 8584 15860 24276))
        (.pair (.row 10000 5600 6100 7500) (.row 10004 5300 6344 8364)))
      (.pair (.pair (.row 10045 3640 9275 10045) (.row 10080 5040 6720 8400))
        (.pair (.row 10092 4060 9048 11252) (.row 10100 6360 10100 15860))))
    (.pair (.pair (.pair (.row 10140 3900 8840 9100) (.row 10150 5110 7140 10150))
        (.pair (.row 10192 4732 7252 8400) (.row 10332 5600 6748 10332)))
      (.pair (.pair (.row 10500 2100 17500 18200) (.row 10600 2460 14500 14840))
        (.pair (.row 10608 5304 9280 13496) (.row 10658 5110 10658 14892)))))

private def strictBlock15 : Rows :=
  (.pair (.pair (.pair (.pair (.row 10680 4640 8200 10680) (.row 10812 4732 8200 10812))
        (.pair (.row 10920 4060 9100 9520) (.row 10980 4872 10980 14892)))
      (.pair (.pair (.row 11050 6500 10812 16688) (.row 11100 5790 6790 7400))
        (.pair (.row 11102 4394 11956 15370) (.row 11200 4480 8400 9520))))
    (.pair (.pair (.pair (.row 11236 4452 18020 22048) (.row 11252 5044 7500 9184))
        (.pair (.row 11300 2260 16820 17080) (.row 11310 4452 9860 12688)))
      (.pair (.pair (.row 11403 4575 11403 14892) (.row 11492 6188 6240 8788))
        (.pair (.row 11600 4060 9620 10680) (.row 11774 6496 10150 15834)))))

private def strictBlock16 : Rows :=
  (.pair (.pair (.pair (.pair (.row 11840 5920 7000 7800) (.row 11872 5936 9464 14280))
        (.pair (.row 11890 11600 12300 23660) (.row 11956 8736 11956 20300)))
      (.pair (.pair (.row 11972 4872 11972 15860) (.row 12000 5200 8000 8400))
        (.pair (.row 12300 4640 12300 15860) (.row 12376 5684 8528 12444))))
    (.pair (.pair (.pair (.row 12444 5408 8092 10980) (.row 12600 4200 10080 10920))
        (.pair (.row 12688 5936 7400 8296) (.row 12740 5110 8400 10150)))
      (.pair (.pair (.row 12750 6500 6800 10500) (.row 13000 5000 8760 9760))
        (.pair (.row 13104 2184 20496 21000) (.row 13260 6500 7140 8200)))))

private def strictBlock17 : Rows :=
  (.pair (.pair (.pair (.pair (.row 13496 5901 9275 13496) (.row 13650 4240 11100 12740))
        (.pair (.row 13780 7140 8200 13780) (.row 13872 5712 8500 11492)))
      (.pair (.pair (.row 14000 6760 6960 9800) (.row 14045 6360 9275 14045))
        (.pair (.row 14196 6734 7098 9464) (.row 14280 2380 20160 20300))))
    (.pair (.pair (.pair (.row 14350 4060 11890 12750) (.row 14450 6800 7140 9860))
        (.pair (.row 14500 2900 18200 19500) (.row 14504 6216 14840 20384)))
      (.pair (.pair (.row 14560 5070 11200 14450) (.row 14625 4575 12000 14625))
        (.pair (.row 14840 2450 24050 25440) (.row 14892 4964 10080 11236)))))

private def strictBlock18 : Rows :=
  (.pair (.pair (.pair (.pair (.row 15000 2900 17400 17500) (.row 15370 5110 12000 15370))
        (.pair (.row 15470 5180 11310 14450) (.row 15834 5887 9100 11403)))
      (.pair (.pair (.row 15860 7208 7442 9750) (.row 16000 5600 12000 16000))
        (.pair (.row 16688 4732 16688 20300) (.row 16820 6960 10150 15370))))
    (.pair (.pair (.pair (.row 16854 5936 9540 11236) (.row 16900 6500 8840 10140))
        (.pair (.row 17000 5100 11300 13000) (.row 17080 5110 13650 17080)))
      (.pair (.pair (.row 17400 4640 13000 14840) (.row 17500 4200 17500 20300))
        (.pair (.row 17680 6960 8900 9620) (.row 18020 4200 15860 18020)))))

private def strictBlock19 : Rows :=
  (.pair (.pair (.pair (.pair (.row 18200 5920 10600 10920) (.row 18496 6800 9248 10608))
        (.pair (.row 18550 6205 10045 11840) (.row 18868 3552 18868 20300)))
      (.pair (.pair (.row 19040 7280 8904 12376) (.row 19500 7000 9860 10140))
        (.pair (.row 19516 5668 11972 14504) (.row 19604 6104 14892 19604))))
    (.pair (.pair (.pair (.row 19680 3280 20800 21840) (.row 20160 8904 13104 21000))
        (.pair (.row 20300 4060 17500 19040) (.row 20384 6832 10192 11200)))
      (.pair (.pair (.row 20496 7644 12688 18868) (.row 20800 8320 8880 14000))
        (.pair (.row 21000 3500 20300 21000) (.row 21840 7000 10920 11200)))))

private def strictBlock20 : Rows :=
  (.pair (.pair (.pair (.row 22048 8200 9048 11872) (.row 23660 8788 9048 12740))
      (.pair (.row 24050 6290 15470 19680)
        (.pair (.row 24240 9360 10100 16900) (.row 24276 4284 19040 19516))))
    (.pair (.pair (.row 24505 11310 15470 26000) (.row 25440 8320 10600 15000))
      (.pair (.row 25584 7808 11252 12300)
        (.pair (.row 26000 6100 16000 19500) (.row 29750 9860 10140 14000)))))

private def strictTable : Rows :=
  (.pair (.pair (.pair (.pair strictBlock0 strictBlock1)
        (.pair strictBlock2
          (.pair strictBlock3 strictBlock4)))
      (.pair (.pair strictBlock5 strictBlock6)
        (.pair strictBlock7
          (.pair strictBlock8 strictBlock9))))
    (.pair (.pair (.pair strictBlock10 strictBlock11)
        (.pair strictBlock12
          (.pair strictBlock13 strictBlock14)))
      (.pair (.pair strictBlock15
          (.pair strictBlock16 strictBlock17))
        (.pair strictBlock18
          (.pair strictBlock19 strictBlock20)))))

private theorem strict_checked :
    strictTable.distinct strictTable.mask 29750 1680 = true := by
  decide +kernel

/-- Every rule in this independent 330-row seed has three distinct sides. -/
theorem scalene_seed_1680 : ∃ s : Finset ℕ, s.Nonempty ∧
    (∀ q ∈ s, 0 < q ∧ q ≤ 29750) ∧
    ∀ q ∈ s, ∃ a ∈ s, ∃ b ∈ s, ∃ c ∈ s, a < b ∧ b < c ∧ IsArea a b c (1680*q) := by
  have mem : ∀ x, x ∈ TableSet strictTable 29750 ↔ strictTable.mask.testBit x = true := by
    intro x
    simp only [TableSet, Finset.mem_filter, Finset.mem_range]
    exact ⟨And.right, fun hx =>
      ⟨Nat.lt_succ_of_le (strictTable.distinct_sound strict_checked hx).2.1, hx⟩⟩
  refine ⟨TableSet strictTable 29750, ⟨745,(mem 745).mpr (by decide +kernel)⟩, ?_, ?_⟩
  · intro x hx
    have p := strictTable.distinct_sound strict_checked ((mem x).mp hx)
    exact ⟨p.1,p.2.1⟩
  · intro x hx
    obtain ⟨_,_,a,b,c,ha,hb,hc,h⟩ := strictTable.distinct_sound strict_checked ((mem x).mp hx)
    exact ⟨a,(mem a).mpr ha,b,(mem b).mpr hb,c,(mem c).mpr hc,h⟩

/-- The construction still grows forever if isosceles triangles are forbidden. -/
theorem scalene_29750_infinite : ¬ (ScaleneBeanstalk 29750).Finite :=
  scalene_repeat strict_checked (by decide) (q := 745) (by decide +kernel)


/-! ## Entering the all-scalene cycle from a shorter interval

Every row in the finite initialisation also has three distinct sides.
The proof uses the same mask semantics as the unrestricted construction. -/

private theorem ScaleneGrows.mono {n m k : ℕ} (h : ScaleneGrows n k) (hn : n ≤ m) :
    ScaleneGrows m k := by
  induction h with
  | base ha hb => exact .base ha (le_trans hb hn)
  | area _ _ _ hab hbc he i j k => exact .area i j k hab hbc he

private def StrictRealised (n d m : ℕ) : Prop :=
  ∀ q, 0 < q → m.testBit q = true → ScaleneGrows n (d*q)

private theorem strictInitial {n d b : ℕ} (hd : 0 < d) (hb : d*b ≤ n) :
    StrictRealised n d (2^(b+1)-1) := by
  intro q hq h
  rw [Nat.testBit_two_pow_sub_one, decide_eq_true_eq] at h
  exact .base (Nat.mul_pos hd hq) (le_trans (Nat.mul_le_mul_left d (Nat.le_of_lt_succ h)) hb)

private theorem StrictRealised.union {n d u v : ℕ} (a : StrictRealised n d u) (b : StrictRealised n d v) :
    StrictRealised n d (u ||| v) := by
  intro q hq hm
  rw [Nat.testBit_or, Bool.or_eq_true] at hm
  exact hm.elim (a q hq) (b q hq)

private theorem StrictRealised.next {w : Rows} {n d u b r : ℕ}
    (a : StrictRealised n d u) (hd : 0 < d) (h : w.distinct u b r = true) :
    StrictRealised n (d^2*r) w.mask := by
  intro q _ hq
  obtain ⟨_,_,x,y,z,hx,hy,hz,hxy,hyz,he⟩ := w.distinct_sound h hq
  have ha := he.2.1
  have hb := he.2.2.1
  have hc := he.2.2.2.1
  rw [mul_assoc]
  exact .area (a x (by omega) hx) (a y (by omega) hy) (a z (by omega) hz)
    (Nat.mul_lt_mul_of_pos_left hxy hd) (Nat.mul_lt_mul_of_pos_left hyz hd) (he.scale hd)

private theorem strict_realised_infinite {w : Rows} {n d r b q : ℕ}
    (h : w.distinct w.mask b r = true) (hr : 2 ≤ r) (hq : w.mask.testBit q = true)
    (hd : 0 < d) (base : StrictRealised n d w.mask) :
    ¬ (ScaleneBeanstalk n).Finite := by
  have hpos := (w.distinct_sound h hq).1
  have grow : ∀ j : ℕ, ∃ t : ℕ, j < t ∧ StrictRealised n t w.mask := by
    intro j
    induction j with
    | zero => exact ⟨d,hd,base⟩
    | succ j ih =>
      obtain ⟨t,ht,hp⟩ := ih
      have ht' : 0 < t := by omega
      have h₁ : t ≤ t^2 := by simpa using Nat.pow_le_pow_right ht' (by decide : 1 ≤ 2)
      have h₂ := Nat.mul_le_mul_left (t^2) hr
      exact ⟨t^2*r, by omega, hp.next ht' h⟩
  intro hf
  obtain ⟨M,hM⟩ := hf.bddAbove
  obtain ⟨t,ht,hm⟩ := grow M
  have hub : t*q ≤ M := hM (hm q hpos hq)
  have hlo := Nat.mul_le_mul_left t (show 1 ≤ q from hpos)
  omega

private def strictStartMask : ℕ := 2^(7897+1)-1

private theorem strictStart_ok : StrictRealised 7897 1 strictStartMask :=
  strictInitial (b := 7897) (by decide) (by decide)

private def strictStage1Block0 : Rows :=
  (.pair (.pair (.row 8484 203 505 706) (.row 8700 136 145 241))
    (.pair (.row 10860 181 725 904) (.row 11154 143 169 260)))

private def strictStage1Table : Rows :=
  strictStage1Block0

private theorem strictStage1_checked : strictStage1Table.distinct strictStartMask 40000 1 = true := by
  decide +kernel

private def strictStage1Mask : ℕ := strictStartMask ||| strictStage1Table.mask

private theorem strictStage1_supplied : StrictRealised 7897 1 strictStage1Mask :=
  strictStart_ok.union (strictStart_ok.next (by decide) strictStage1_checked)

private def strictStage2Block0 : Rows :=
  (.pair (.pair (.pair (.pair (.row 554 831 2222 3041) (.row 725 780 925 1595))
        (.pair (.row 962 654 979 1105) (.row 1092 842 858 1160)))
      (.pair (.pair (.row 1218 1448 1479 2873) (.row 1275 935 975 1060))
        (.pair (.row 1281 2023 2145 4148) (.row 1312 780 1189 1639))))
    (.pair (.pair (.pair (.row 1335 803 1157 1604) (.row 1358 841 1067 1326))
        (.pair (.row 1370 680 1507 1923) (.row 1400 820 2030 2750)))
      (.pair (.pair (.row 1428 841 1122 1369) (.row 1431 825 2703 3468))
        (.pair (.row 1500 730 1430 1800) (.row 1526 654 2665 3221)))))

private def strictStage2Block1 : Rows :=
  (.pair (.pair (.pair (.pair (.row 1616 1313 2053 3300) (.row 1644 822 3721 4499))
        (.pair (.row 1682 754 1479 1595) (.row 1696 754 1496 1590)))
      (.pair (.pair (.row 1750 1000 1275 1925) (.row 1788 650 3034 3576))
        (.pair (.row 1808 1160 2742 3842) (.row 1830 671 1800 1921))))
    (.pair (.pair (.pair (.row 1850 1090 1275 2035) (.row 1856 416 2958 3026))
        (.pair (.row 1898 730 5709 6409) (.row 1918 411 3161 3278)))
      (.pair (.pair (.row 1930 1945 2910 4825) (.row 1967 1124 2845 3899))
        (.pair (.row 2022 3033 3041 6058) (.row 2034 808 1695 2017)))))

private def strictStage2Block2 : Rows :=
  (.pair (.pair (.pair (.pair (.row 2037 1067 1267 1740) (.row 2044 1157 1168 1595))
        (.pair (.row 2084 884 1563 1721) (.row 2132 1105 1681 2544)))
      (.pair (.pair (.row 2172 1629 2036 3575) (.row 2198 1762 2233 3925))
        (.pair (.row 2216 1662 4444 6082) (.row 2226 1378 2175 3443))))
    (.pair (.pair (.pair (.row 2250 1665 3975 5610) (.row 2260 1025 1921 2704))
        (.pair (.row 2262 957 1565 1768) (.row 2316 738 2089 2123)))
      (.pair (.pair (.row 2320 788 2262 2750) (.row 2328 1067 1602 2281))
        (.pair (.row 2330 1165 1563 2398) (.row 2380 935 1930 2525)))))

private def strictStage2Block3 : Rows :=
  (.pair (.pair (.pair (.pair (.row 2404 601 3126 3485) (.row 2405 1067 1597 2220))
        (.pair (.row 2436 957 1708 1801) (.row 2440 650 4880 5450)))
      (.pair (.pair (.row 2516 850 2626 3256) (.row 2526 842 3839 4581))
        (.pair (.row 2534 1267 1325 1752) (.row 2583 861 2076 2475))))
    (.pair (.pair (.pair (.row 2590 872 1961 2167) (.row 2625 1100 1625 2175))
        (.pair (.row 2688 1168 2440 3432) (.row 2700 825 2172 2403)))
      (.pair (.pair (.row 2701 1369 2756 4015) (.row 2758 1096 1687 2167))
        (.pair (.row 2788 1496 1906 3198) (.row 2809 1325 1749 2756)))))

private def strictStage2Block4 : Rows :=
  (.pair (.pair (.pair (.pair (.row 2828 925 2036 2121) (.row 2856 1768 1845 3443))
        (.pair (.row 2870 1275 1595 1640) (.row 2880 820 2600 3060)))
      (.pair (.pair (.row 2920 1325 1460 2055) (.row 2925 1125 1859 2516))
        (.pair (.row 2980 2417 2533 4884) (.row 3024 1122 1800 2262))))
    (.pair (.pair (.pair (.row 3030 1313 2145 3208) (.row 3045 1549 1595 2796))
        (.pair (.row 3052 1489 1526 1563) (.row 3108 1326 1639 2425)))
      (.pair (.pair (.row 3125 1375 1625 2500) (.row 3140 661 6908 7503))
        (.pair (.row 3152 1248 3218 4334) (.row 3172 1384 1586 2398)))))

private def strictStage2Block5 : Rows :=
  (.pair (.pair (.pair (.pair (.row 3180 1325 1665 1780) (.row 3198 984 2167 2249))
        (.pair (.row 3228 808 2690 2958) (.row 3248 2262 3850 6068)))
      (.pair (.pair (.row 3262 754 5181 5825) (.row 3264 680 3232 3432))
        (.pair (.row 3276 654 3393 3597) (.row 3277 339 6380 6389))))
    (.pair (.pair (.pair (.row 3280 2460 2500 4880) (.row 3298 1067 2334 3001))
        (.pair (.row 3330 807 3432 3975) (.row 3364 1189 1914 2465)))
      (.pair (.pair (.row 3367 1205 1859 2084) (.row 3368 842 2768 3126))
        (.pair (.row 3380 2145 2210 4225) (.row 3395 1025 4420 5335)))))

private def strictStage2Block6 : Rows :=
  (.pair (.pair (.pair (.pair (.row 3416 1220 1902 2002) (.row 3480 1025 2417 2958))
        (.pair (.row 3500 925 2500 2625) (.row 3504 1168 3300 4292)))
      (.pair (.pair (.row 3552 1576 2516 3900) (.row 3560 1042 2288 2670))
        (.pair (.row 3576 369 6485 6556) (.row 3604 1384 1802 1914))))
    (.pair (.pair (.pair (.row 3606 2440 3041 5409) (.row 3640 1060 2275 2425))
        (.pair (.row 3650 1205 3030 4015) (.row 3654 1418 1827 1859)))
      (.pair (.pair (.row 3660 935 2704 3111) (.row 3700 820 4705 5365))
        (.pair (.row 3706 1417 1749 2066) (.row 3710 1375 1855 2600)))))

private def strictStage2Block7 : Rows :=
  (.pair (.pair (.pair (.pair (.row 3728 820 3961 4539) (.row 3730 857 2873 2984))
        (.pair (.row 3770 1595 2050 3315) (.row 3796 1241 2022 2431)))
      (.pair (.pair (.row 3836 1507 1722 2525) (.row 3885 1157 2220 2563))
        (.pair (.row 3900 1165 2210 2475) (.row 3934 2030 2873 4777))))
    (.pair (.pair (.pair (.row 4018 1189 2289 2330) (.row 4046 1496 1785 2329))
        (.pair (.row 4060 1785 2525 4100) (.row 4068 1017 2937 3504)))
      (.pair (.pair (.row 4074 1067 2526 2809) (.row 4080 1628 1662 2210))
        (.pair (.row 4082 3783 4097 7850) (.row 4100 1385 2000 2665)))))

private def strictStage2Block8 : Rows :=
  (.pair (.pair (.pair (.pair (.row 4112 1028 5200 6108) (.row 4134 1378 2013 2225))
        (.pair (.row 4152 1418 2042 2076) (.row 4160 1604 1804 2000)))
      (.pair (.pair (.row 4176 1464 1914 2190) (.row 4225 1105 2535 2860))
        (.pair (.row 4242 1717 2827 4344) (.row 4250 1430 2055 2125))))
    (.pair (.pair (.pair (.row 4264 1804 1921 3315) (.row 4284 1156 2457 2813))
        (.pair (.row 4293 957 3660 4293) (.row 4305 1289 2220 2431)))
      (.pair (.pair (.row 4329 2460 2941 5291) (.row 4350 1595 1810 2535))
        (.pair (.row 4360 872 3327 3545) (.row 4369 1060 2859 3341)))))

private def strictStage2Block9 : Rows :=
  (.pair (.pair (.pair (.pair (.row 4382 1565 2123 3198) (.row 4392 1443 2013 2400))
        (.pair (.row 4403 1628 1799 2271) (.row 4470 2533 4056 6523)))
      (.pair (.pair (.row 4500 1125 2775 3300) (.row 4520 1370 2500 3390))
        (.pair (.row 4575 1105 2745 2860) (.row 4578 654 5989 6425))))
    (.pair (.pair (.pair (.row 4624 1156 2652 2992) (.row 4656 1544 2522 3678))
        (.pair (.row 4658 1096 2813 2941) (.row 4680 1485 2125 2330)))
      (.pair (.pair (.row 4736 1508 2192 2220) (.row 4746 1043 3277 3816))
        (.pair (.row 4760 1300 3850 4930) (.row 4770 1749 2535 3966)))))

private def strictStage2Block10 : Rows :=
  (.pair (.pair (.pair (.pair (.row 4797 1275 5108 6253) (.row 4850 1570 2055 2425))
        (.pair (.row 4886 888 3649 3839) (.row 4920 1201 2706 3005)))
      (.pair (.pair (.row 4930 1384 2465 3169) (.row 4932 1644 4581 6105))
        (.pair (.row 4942 2873 3226 6001) (.row 4964 1752 3314 4862))))
    (.pair (.pair (.pair (.row 4984 1780 2198 3498) (.row 4995 1749 1971 2220))
        (.pair (.row 5000 1625 2175 2200) (.row 5002 1525 2706 3821)))
      (.pair (.pair (.row 5032 1802 1850 2468) (.row 5040 1263 2640 2847))
        (.pair (.row 5050 1105 3030 3125) (.row 5068 1991 3867 5726)))))

private def strictStage2Block11 : Rows :=
  (.pair (.pair (.pair (.pair (.row 5075 1595 2220 2275) (.row 5096 3218 3855 7007))
        (.pair (.row 5100 1665 2125 2260) (.row 5124 1801 2013 2164)))
      (.pair (.pair (.row 5125 3075 3125 6100) (.row 5166 979 3485 3654))
        (.pair (.row 5180 975 4282 4907) (.row 5190 1625 2873 4152))))
    (.pair (.pair (.pair (.row 5200 1740 2000 2860) (.row 5248 712 5140 5412))
        (.pair (.row 5250 2030 3075 4895) (.row 5252 1717 2022 2725)))
      (.pair (.pair (.row 5256 1850 1971 3091) (.row 5274 1000 4981 5739))
        (.pair (.row 5278 1378 2625 3277) (.row 5292 1639 2268 3221)))))

private def strictStage2Block12 : Rows :=
  (.pair (.pair (.pair (.pair (.row 5304 1300 2694 3026) (.row 5328 1300 2706 3034))
        (.pair (.row 5329 1241 2847 3212) (.row 5340 1375 2621 3204)))
      (.pair (.pair (.row 5355 1595 2275 3060) (.row 5404 1351 3126 4015))
        (.pair (.row 5406 1601 3074 4335) (.row 5460 1925 2000 2235))))
    (.pair (.pair (.pair (.row 5512 1749 2125 3016) (.row 5516 1418 2600 2758))
        (.pair (.row 5525 1700 2249 3201) (.row 5551 1124 3451 3965)))
      (.pair (.pair (.row 5600 1950 2030 3280) (.row 5607 1263 2937 3276))
        (.pair (.row 5614 1203 3170 3647) (.row 5618 1749 3074 4505)))))

private def strictStage2Block13 : Rows :=
  (.pair (.pair (.pair (.pair (.row 5634 1418 2651 2817) (.row 5652 1413 2836 3601))
        (.pair (.row 5656 1684 2222 2694) (.row 5684 1708 2233 2555)))
      (.pair (.pair (.row 5792 1448 2652 3140) (.row 5800 2145 2785 4640))
        (.pair (.row 5850 1930 2035 2535) (.row 5858 1489 2600 2929))))
    (.pair (.pair (.pair (.row 5901 1967 4292 6105) (.row 5916 1326 4706 5800))
        (.pair (.row 5936 1808 2167 2809) (.row 5950 1855 2145 2600)))
      (.pair (.pair (.row 5954 1576 2519 2775) (.row 6032 1804 2220 2704))
        (.pair (.row 6060 803 5055 5252) (.row 6069 884 4539 4573)))))

private def strictStage2Block14 : Rows :=
  (.pair (.pair (.pair (.pair (.row 6100 2785 4880 7585) (.row 6104 1950 2192 2398))
        (.pair (.row 6123 1595 2644 2669) (.row 6132 1606 2521 3027)))
      (.pair (.pair (.row 6168 1285 3232 3707) (.row 6188 1625 2516 2931))
        (.pair (.row 6201 807 5100 5247) (.row 6222 1186 6127 7137))))
    (.pair (.pair (.pair (.row 6230 935 4405 4450) (.row 6258 2123 2198 2235))
        (.pair (.row 6273 1025 6732 7577) (.row 6290 2355 3256 5389)))
      (.pair (.pair (.row 6300 1665 2625 2640) (.row 6307 1628 2665 2703))
        (.pair (.row 6351 1513 2847 2900) (.row 6375 1125 4100 4675)))))

private def strictStage2Block15 : Rows :=
  (.pair (.pair (.pair (.pair (.row 6398 1157 3656 3899) (.row 6405 1100 3845 3965))
        (.pair (.row 6408 1413 3037 3560) (.row 6409 1028 4147 4395)))
      (.pair (.pair (.row 6412 1684 2519 3125) (.row 6438 888 4825 5017))
        (.pair (.row 6495 2076 2165 2509) (.row 6500 1625 2750 2775))))
    (.pair (.pair (.pair (.row 6524 1785 3649 5126) (.row 6586 2257 3414 5429))
        (.pair (.row 6630 1768 3883 5365) (.row 6660 1665 3828 5163)))
      (.pair (.pair (.row 6664 2022 2275 2563) (.row 6724 1681 2706 3485))
        (.pair (.row 6725 957 6068 6725) (.row 6734 1507 3029 3678)))))

private def strictStage2Block16 : Rows :=
  (.pair (.pair (.pair (.pair (.row 6747 697 6396 6401) (.row 6748 1687 2768 2775))
        (.pair (.row 6755 1351 3327 3428) (.row 6760 1300 3445 3575)))
      (.pair (.pair (.row 6780 925 4880 5085) (.row 6786 2127 2262 2475))
        (.pair (.row 6790 1409 3201 3640) (.row 6800 1700 2640 3140))))
    (.pair (.pair (.pair (.row 6825 2105 2145 2900) (.row 6832 1804 2562 3442))
        (.pair (.row 6867 1275 3924 4611) (.row 6890 1590 2959 3701)))
      (.pair (.pair (.row 6902 1752 2651 3451) (.row 6960 1325 3485 3600))
        (.pair (.row 6970 985 5945 6600) (.row 6990 1165 5291 6126)))))

private def strictStage2Block17 : Rows :=
  (.pair (.pair (.pair (.pair (.row 7056 2164 2192 2772) (.row 7059 2463 3620 5863))
        (.pair (.row 7076 2013 2482 2581) (.row 7098 1950 2431 3341)))
      (.pair (.pair (.row 7124 671 7124 7275) (.row 7152 2792 3278 5850))
        (.pair (.row 7154 2055 2398 3577) (.row 7206 1201 6126 7085))))
    (.pair (.pair (.pair (.row 7241 1959 2516 2785) (.row 7250 1160 4125 4285))
        (.pair (.row 7259 1708 2813 3179) (.row 7280 1940 2650 2670)))
      (.pair (.pair (.row 7300 730 7480 7850) (.row 7306 3169 3653 6666))
        (.pair (.row 7308 1788 2871 3867) (.row 7320 1924 2529 3355)))))

private def strictStage2Block18 : Rows :=
  (.pair (.pair (.pair (.pair (.row 7328 1508 3435 4217) (.row 7380 2190 2238 2952))
        (.pair (.row 7420 1950 2555 2915) (.row 7446 2066 2431 2847)))
      (.pair (.pair (.row 7462 2275 3608 5597) (.row 7476 1418 3738 4456))
        (.pair (.row 7488 1776 2788 3212) (.row 7514 1802 3179 4369))))
    (.pair (.pair (.pair (.row 7540 2145 2900 4525) (.row 7548 1665 3883 5108))
        (.pair (.row 7566 1921 2600 3201) (.row 7599 1788 2813 3445)))
      (.pair (.pair (.row 7602 1267 4040 4467) (.row 7625 915 6875 7460))
        (.pair (.row 7630 2055 2600 3815) (.row 7632 1749 2952 3747)))))

private def strictStage2Block19 : Rows :=
  (.pair (.pair (.pair (.pair (.row 7665 1533 3355 3428) (.row 7684 1695 3092 3883))
        (.pair (.row 7685 1537 6500 7863) (.row 7696 2220 2288 3188)))
      (.pair (.pair (.row 7720 1930 2650 3140) (.row 7735 1925 2652 3277))
        (.pair (.row 7756 1662 4088 5330) (.row 7770 1850 2805 3115))))
    (.pair (.pair (.pair (.row 7800 1430 3620 3750) (.row 7868 1801 3091 4100))
        (.pair (.row 7872 2260 5202 7298) (.row 7875 2425 2460 2465)))
      (.pair (.pair (.row 7884 1828 2847 3355) (.row 7910 1639 3221 3390))
        (.pair (.row 7956 1800 2958 3198) (.row 8000 3300 3400 6500)))))

private def strictStage2Block20 : Rows :=
  (.pair (.pair (.pair (.pair (.row 8010 2225 2385 3400) (.row 8046 1341 4026 4467))
        (.pair (.row 8066 2042 2805 4033) (.row 8080 2120 2525 3435)))
      (.pair (.pair (.row 8082 2509 2694 4675) (.row 8092 2380 2431 2669))
        (.pair (.row 8112 1326 4664 5450) (.row 8120 1930 2800 3190))))
    (.pair (.pair (.pair (.row 8136 2190 2529 3729) (.row 8160 1028 5252 5280))
        (.pair (.row 8176 1903 2847 3280) (.row 8180 2045 2650 3485)))
      (.pair (.pair (.row 8190 1749 3111 3390) (.row 8214 1961 2775 3256))
        (.pair (.row 8245 1649 3575 4476) (.row 8268 1552 4225 5247)))))

private def strictStage2Block21 : Rows :=
  (.pair (.pair (.pair (.pair (.row 8274 1991 2758 3567) (.row 8281 1417 5876 7007))
        (.pair (.row 8323 1628 3567 4375) (.row 8336 1768 3126 3442)))
      (.pair (.pair (.row 8420 2105 4756 6611) (.row 8484 2192 2555 3333))
        (.pair (.row 8500 2000 2805 3445) (.row 8502 1525 3816 4469))))
    (.pair (.pair (.pair (.row 8528 2273 2624 2847) (.row 8540 1850 3050 3640))
        (.pair (.row 8568 1902 3060 3198) (.row 8584 1924 3026 3190)))
      (.pair (.pair (.row 8610 2275 2519 3606) (.row 8655 2885 3597 6212))
        (.pair (.row 8700 2145 2725 3770) (.row 8730 2425 2665 2670)))))

private def strictStage2Block22 : Rows :=
  (.pair (.pair (.pair (.pair (.row 8736 1914 3016 3650) (.row 8738 2329 2554 3855))
        (.pair (.row 8750 1855 3125 3770) (.row 8760 1443 4015 4178)))
      (.pair (.pair (.row 8764 1326 4382 4456) (.row 8768 1042 6082 6576))
        (.pair (.row 8787 1111 5825 6396) (.row 8806 2222 2625 3293))))
    (.pair (.pair (.pair (.row 8823 1903 4628 6185) (.row 8880 2355 2960 4675))
        (.pair (.row 8900 1105 5340 5555) (.row 8925 2125 2860 3115)))
      (.pair (.pair (.row 8931 2273 2748 4105) (.row 9040 2050 3842 5408))
        (.pair (.row 9050 1810 3315 3925) (.row 9100 2165 2805 3280)))))

private def strictStage2Block23 : Rows :=
  (.pair (.pair (.pair (.pair (.row 9135 857 7308 7585) (.row 9140 2742 2984 5242))
        (.pair (.row 9150 3029 3846 6625) (.row 9156 1526 4026 4040)))
      (.pair (.pair (.row 9178 2249 2824 4105) (.row 9180 1758 4056 5202))
        (.pair (.row 9191 1313 4697 5100) (.row 9248 2210 2958 2992))))
    (.pair (.pair (.pair (.row 9256 2526 2704 4450) (.row 9265 2859 4444 7085))
        (.pair (.row 9275 2860 3125 5565) (.row 9280 2220 2900 4160)))
      (.pair (.pair (.row 9282 2225 2871 3094) (.row 9316 1552 3973 4155))
        (.pair (.row 9324 1950 3663 4947) (.row 9387 2533 2700 2813)))))

private def strictStage2Block24 : Rows :=
  (.pair (.pair (.pair (.pair (.row 9396 2196 2871 3285) (.row 9464 2431 2665 3094))
        (.pair (.row 9492 2002 3390 4552) (.row 9516 2192 2871 3721)))
      (.pair (.pair (.row 9520 2275 2792 3333) (.row 9540 2650 3400 5610))
        (.pair (.row 9590 2257 2805 3562) (.row 9620 2035 3120 3725))))
    (.pair (.pair (.pair (.row 9640 2153 4097 5800) (.row 9646 1749 3650 3929))
        (.pair (.row 9688 1930 3806 5044) (.row 9700 1940 5945 7635)))
      (.pair (.pair (.row 9744 1906 3451 3575) (.row 9802 2431 2847 3016))
        (.pair (.row 9891 1649 4004 4553) (.row 9894 1067 6649 7134)))))

private def strictStage2Block25 : Rows :=
  (.pair (.pair (.pair (.pair (.row 9919 2249 3052 3201) (.row 9928 1552 4234 4618))
        (.pair (.row 9968 3091 3738 6521) (.row 10000 2400 2750 3650)))
      (.pair (.pair (.row 10004 2501 3601 5610) (.row 10064 3256 4335 7369))
        (.pair (.row 10080 2750 2960 5070) (.row 10084 2521 5163 7442))))
    (.pair (.pair (.pair (.row 10088 2522 2706 4084) (.row 10092 1479 5104 5945))
        (.pair (.row 10104 2281 4631 6560) (.row 10114 2334 2959 3265)))
      (.pair (.pair (.row 10132 2050 3314 3576) (.row 10136 2534 2650 3504))
        (.pair (.row 10140 1625 4147 4628) (.row 10150 2555 2805 3050)))))

private def strictStage2Block26 : Rows :=
  (.pair (.pair (.pair (.pair (.row 10170 2055 3750 5085) (.row 10205 2175 3140 4105))
        (.pair (.row 10220 2555 2775 3140) (.row 10250 2665 4265 6600)))
      (.pair (.pair (.row 10283 2380 2931 4181) (.row 10324 2958 4895 7633))
        (.pair (.row 10332 2220 3179 4321) (.row 10360 1565 5525 6600))))
    (.pair (.pair (.pair (.row 10370 2120 3965 5475) (.row 10400 2640 2690 3250))
        (.pair (.row 10404 1479 4675 5066) (.row 10440 1800 3975 4785)))
      (.pair (.pair (.row 10455 3485 4292 7557) (.row 10464 2398 2952 3370))
        (.pair (.row 10500 2525 2800 4125) (.row 10504 2626 2775 3179)))))

private def strictStage2Block27 : Rows :=
  (.pair (.pair (.pair (.pair (.row 10556 2053 3498 3601) (.row 10600 1430 4930 5300))
        (.pair (.row 10656 1924 3656 4100) (.row 10658 1898 3723 4015)))
      (.pair (.pair (.row 10680 1780 4321 5291) (.row 10710 1925 3770 3825))
        (.pair (.row 10728 2400 4917 6987) (.row 10730 2035 3770 4925))))
    (.pair (.pair (.pair (.row 10804 2652 2701 3601) (.row 10920 2002 3660 3842))
        (.pair (.row 10950 2235 4279 5986) (.row 10960 1507 4810 4947)))
      (.pair (.pair (.row 11050 1565 4675 4810) (.row 11118 1853 6165 7678))
        (.pair (.row 11130 2600 2915 3395) (.row 11169 2013 3723 3900)))))

private def strictStage2Block28 : Rows :=
  (.pair (.pair (.pair (.pair (.row 11194 4825 6409 11154) (.row 11214 2670 3297 5247))
        (.pair (.row 11228 2807 2836 3179) (.row 11236 1802 4134 4664)))
      (.pair (.pair (.row 11258 2165 3443 3918) (.row 11268 3037 3663 6260))
        (.pair (.row 11272 1409 5956 6725) (.row 11298 2421 3400 4939))))
    (.pair (.pair (.pair (.row 11300 1695 4895 5840) (.row 11322 2706 2955 3219))
        (.pair (.row 11349 1203 6732 7275) (.row 11388 2404 3393 4861)))
      (.pair (.pair (.row 11403 1827 5973 7404) (.row 11424 2519 3140 4581))
        (.pair (.row 11480 2845 4125 6560) (.row 11492 2431 3250 3471)))))

private def strictStage2Block29 : Rows :=
  (.pair (.pair (.pair (.pair (.row 11508 3077 3899 6576) (.row 11543 2329 3297 4268))
        (.pair (.row 11560 1700 4505 4675) (.row 11600 2440 3190 3650)))
      (.pair (.pair (.row 11648 2600 2968 4112) (.row 11655 1443 5355 5412))
        (.pair (.row 11680 2836 2920 4756) (.row 11700 2563 3188 3375))))
    (.pair (.pair (.pair (.row 11716 2175 3589 4444) (.row 11752 2055 4499 5876))
        (.pair (.row 11767 1804 4879 5945) (.row 11788 2526 3161 3575)))
      (.pair (.pair (.row 11834 1649 4817 5368) (.row 11860 1538 5689 6523))
        (.pair (.row 11872 2836 2968 4796) (.row 11900 2800 2827 3723)))))

private def strictStage2Block30 : Rows :=
  (.pair (.pair (.pair (.pair (.row 11919 2329 4479 6260) (.row 11956 2562 3278 3400))
        (.pair (.row 12064 2836 3016 3300) (.row 12110 1586 5565 6401)))
      (.pair (.pair (.row 12120 2626 4290 6416) (.row 12132 2125 4147 5392))
        (.pair (.row 12180 2200 3770 4810) (.row 12200 2440 3315 3925))))
    (.pair (.pair (.pair (.row 12250 2145 3770 4375) (.row 12260 1226 6630 6856))
        (.pair (.row 12300 1845 4420 4625) (.row 12308 1252 6501 6697)))
      (.pair (.pair (.row 12336 2134 4034 5140) (.row 12402 2805 3074 3449))
        (.pair (.row 12411 1549 5740 6501) (.row 12467 1507 5772 6421)))))

private def strictStage2Block31 : Rows :=
  (.pair (.pair (.pair (.pair (.row 12516 2533 3445 3558) (.row 12600 2745 3030 4125))
        (.pair (.row 12656 1903 4407 4954) (.row 12670 2210 4487 5973)))
      (.pair (.pair (.row 12702 2509 4234 6105) (.row 12720 3169 3721 6360))
        (.pair (.row 12726 1375 6122 6363) (.row 12750 1285 6565 6600))))
    (.pair (.pair (.pair (.row 12769 1921 4407 4972) (.row 12810 3047 3050 3297))
        (.pair (.row 12816 3204 3504 6108) (.row 12818 2823 3161 4862)))
      (.pair (.pair (.row 12876 2750 3219 3601) (.row 12915 2293 3828 3965))
        (.pair (.row 12950 2035 4205 4760) (.row 12971 2271 3833 4796)))))

private def strictStage2Block32 : Rows :=
  (.pair (.pair (.pair (.pair (.row 13000 3140 3250 5610) (.row 13048 2563 3485 3738))
        (.pair (.row 13050 2210 3915 4675) (.row 13080 2834 3212 3546)))
      (.pair (.pair (.row 13140 2670 3400 3650) (.row 13172 2704 3471 3505))
        (.pair (.row 13188 2198 4321 5577) (.row 13192 2890 3027 3977))))
    (.pair (.pair (.pair (.row 13250 2915 4225 6610) (.row 13286 2249 3899 4510))
        (.pair (.row 13314 2125 4344 5389) (.row 13350 2670 3545 3575)))
      (.pair (.pair (.row 13448 2665 3567 3608) (.row 13488 2740 3442 5058))
        (.pair (.row 13494 2701 3393 3806) (.row 13496 1801 4947 5302)))))

private def strictStage2Block33 : Rows :=
  (.pair (.pair (.pair (.pair (.row 13520 2860 3380 5200) (.row 13580 2910 3400 5330))
        (.pair (.row 13650 2915 3390 3445) (.row 13653 2271 3977 4444)))
      (.pair (.pair (.row 13736 2431 3831 4040) (.row 13768 2084 5163 6521))
        (.pair (.row 13786 1921 5368 6497) (.row 13840 2440 3806 4134))))
    (.pair (.pair (.pair (.row 13920 2136 4420 4444) (.row 13974 2952 3425 3487))
        (.pair (.row 13980 2600 4930 6990) (.row 14000 2500 3710 4290)))
      (.pair (.pair (.row 14045 2915 3445 5300) (.row 14144 2873 3256 4479))
        (.pair (.row 14162 2425 3874 4359) (.row 14184 2529 6501 8700)))))

private def strictStage2Block34 : Rows :=
  (.pair (.pair (.pair (.pair (.row 14196 2873 3276 4147) (.row 14280 3060 3170 3850))
        (.pair (.row 14287 1924 4907 5181) (.row 14297 2465 3828 4553)))
      (.pair (.pair (.row 14304 1788 5368 5956) (.row 14356 2425 3966 4279))
        (.pair (.row 14450 2210 4335 4675) (.row 14560 3300 3380 5800))))
    (.pair (.pair (.pair (.row 14625 2500 4125 5525) (.row 14800 1744 6375 7369))
        (.pair (.row 14840 2706 3710 4084) (.row 14920 2218 4476 5242)))
      (.pair (.pair (.row 14952 3026 3558 5516) (.row 14988 2978 3747 5765))
        (.pair (.row 15130 2937 3562 5249) (.row 15132 2813 3575 4282)))))

private def strictStage2Block35 : Rows :=
  (.pair (.pair (.pair (.pair (.row 15138 2262 4437 4785) (.row 15184 2482 4044 4862))
        (.pair (.row 15236 1576 6446 6850) (.row 15250 2440 4285 5475)))
      (.pair (.pair (.row 15260 3161 3227 4862) (.row 15330 2525 4088 5213))
        (.pair (.row 15344 2192 4628 5236) (.row 15372 3026 3355 4599))))
    (.pair (.pair (.pair (.row 15379 2652 4225 5863) (.row 15476 2200 6122 7738))
        (.pair (.row 15496 2665 3891 5066) (.row 15540 3198 3256 4942)))
      (.pair (.pair (.row 15696 3120 3597 3747) (.row 15750 2625 3975 4950))
        (.pair (.row 15805 2725 4147 5772) (.row 15820 2260 4675 5495)))))

private def strictStage2Block36 : Rows :=
  (.pair (.pair (.pair (.pair (.row 15900 3140 3485 3975) (.row 15908 2134 6150 7624))
        (.pair (.row 16072 2618 4053 4879) (.row 16090 1609 6920 7561)))
      (.pair (.pair (.row 16132 1914 5825 6649) (.row 16156 3221 4375 6924))
        (.pair (.row 16184 3094 3468 4862) (.row 16218 2355 4581 5406))))
    (.pair (.pair (.pair (.row 16250 2650 4675 6425) (.row 16296 2910 3746 5104))
        (.pair (.row 16303 2145 5801 7124) (.row 16328 2330 5181 6569)))
      (.pair (.pair (.row 16350 3074 3575 4251) (.row 16352 2200 4954 5694))
        (.pair (.row 16380 3190 3656 3846) (.row 16428 3293 3663 3700)))))

private def strictStage2Block37 : Rows :=
  (.pair (.pair (.pair (.pair (.row 16592 3050 3597 4573) (.row 16695 3060 3855 3975))
        (.pair (.row 16800 3170 3600 5330) (.row 16835 3355 3700 3725)))
      (.pair (.pair (.row 16842 3094 3609 4525) (.row 16975 3277 3707 5820))
        (.pair (.row 16994 1479 7618 7897) (.row 17136 2700 4268 4592))))
    (.pair (.pair (.pair (.row 17178 3400 3681 3809) (.row 17262 2002 6165 7177))
        (.pair (.row 17340 2482 4862 6120) (.row 17370 2895 3975 4710)))
      (.pair (.pair (.row 17472 2624 5044 6732) (.row 17476 2120 5718 6682))
        (.pair (.row 17500 3400 3750 3850) (.row 17528 3130 4246 6396)))))

private def strictStage2Block38 : Rows :=
  (.pair (.pair (.pair (.pair (.row 17654 3005 3878 4947) (.row 17990 2431 6029 7710))
        (.pair (.row 18000 3375 3700 5725) (.row 18158 1902 6485 7177)))
      (.pair (.pair (.row 18300 2529 4810 5161) (.row 18312 2521 4796 5355))
        (.pair (.row 18495 3161 4785 7124) (.row 18500 1950 6290 6760))))
    (.pair (.pair (.pair (.row 18550 3445 4395 7000) (.row 18564 2834 4437 4697))
        (.pair (.row 18648 2703 4697 4810) (.row 18720 3768 3900 6732)))
      (.pair (.pair (.row 18818 2522 4947 5335) (.row 18896 3485 3601 4724))
        (.pair (.row 18921 2703 4628 5495) (.row 18928 3575 3809 4056)))))

private def strictStage2Block39 : Rows :=
  (.pair (.pair (.pair (.pair (.row 19032 3707 3768 3965) (.row 19080 2525 5088 5213))
        (.pair (.row 19188 3433 3783 4510) (.row 19236 2519 5936 7575)))
      (.pair (.pair (.row 19544 1776 7298 7678) (.row 19936 3029 4450 4809))
        (.pair (.row 20000 3300 4100 5800) (.row 20068 2768 4825 5863))))
    (.pair (.pair (.pair (.row 20072 2535 5597 6922) (.row 20176 3201 4160 5249))
        (.pair (.row 20272 3516 3878 4706) (.row 20288 2536 5672 7008)))
      (.pair (.pair (.row 20535 2701 5291 6660) (.row 20706 3278 4437 4525))
        (.pair (.row 20740 3504 4321 6625) (.row 20852 3701 4812 7711)))))

private def strictStage2Block40 : Rows :=
  (.pair (.pair (.pair (.pair (.row 20888 2238 6556 7618) (.row 20970 3541 3915 5126))
        (.pair (.row 21125 3575 4225 6500) (.row 21136 3126 5284 7442)))
      (.pair (.pair (.row 21210 3277 5005 7272) (.row 21696 3324 4360 5876))
        (.pair (.row 21798 2895 5709 7566) (.row 22048 2756 5280 5956))))
    (.pair (.pair (.pair (.row 22119 2475 6212 7373) (.row 22148 2860 5163 5537))
        (.pair (.row 22338 2847 5247 6360) (.row 22350 3874 4015 4611)))
      (.pair (.pair (.row 22536 2836 5302 5634) (.row 22600 2260 6875 7815))
        (.pair (.row 22644 2748 5449 6253) (.row 22750 2915 5185 5650)))))

private def strictStage2Block41 : Rows :=
  (.pair (.pair (.pair (.pair (.row 23202 3867 4467 7134) (.row 23205 2860 5597 6987))
        (.pair (.row 23236 2652 5809 6611) (.row 23290 2329 6856 7815)))
      (.pair (.pair (.row 23534 3567 4469 6314) (.row 23590 3370 4641 5989))
        (.pair (.row 23640 3560 4925 7275) (.row 23730 3654 4369 6215))))
    (.pair (.pair (.pair (.row 24198 3575 4469 5646) (.row 24208 4138 4450 7432))
        (.pair (.row 24234 2809 5694 6347) (.row 24649 2669 6123 6908)))
      (.pair (.pair (.row 24752 3961 4225 5126) (.row 24766 3176 5185 6401))
        (.pair (.row 25200 3390 4950 6360) (.row 25250 3845 4350 5555)))))

private def strictStage2Block42 : Rows :=
  (.pair (.pair (.pair (.pair (.row 25305 3285 5213 6748) (.row 25312 3766 4444 5650))
        (.pair (.row 25340 3115 5392 5973) (.row 25452 2775 6108 6363)))
      (.pair (.pair (.row 25830 3075 5565 6120) (.row 26250 4040 4375 5335))
        (.pair (.row 26572 3464 5070 5986) (.row 26894 3729 4879 6760))))
    (.pair (.pair (.pair (.row 26936 3766 4884 6890) (.row 26992 3400 5302 6722))
        (.pair (.row 27608 4350 4592 4862) (.row 27811 3973 4963 5100)))
      (.pair (.pair (.row 27825 4505 6895 10860) (.row 27880 4330 4510 5100))
        (.pair (.row 28252 4036 4963 5127) (.row 28548 3978 4954 5368)))))

private def strictStage2Block43 : Rows :=
  (.pair (.pair (.pair (.pair (.row 28574 3925 5141 7496) (.row 28808 3601 5550 7489))
        (.pair (.row 28854 3825 5199 5496) (.row 29600 3770 5480 5550)))
      (.pair (.pair (.row 29648 4112 4796 5916) (.row 30600 4134 4950 5916))
        (.pair (.row 31080 3700 5610 6230) (.row 32277 4524 4717 6341))))
    (.pair (.pair (.pair (.row 32487 3468 6185 7007) (.row 33184 4148 5300 7008))
        (.pair (.row 33756 4628 4947 5945) (.row 33936 4796 5200 8484)))
      (.pair (.pair (.row 33950 4205 5335 6630) (.row 34952 3855 6184 6409))
        (.pair (.row 35406 3934 5941 7065) (.row 36540 3327 7308 7635)))))

private def strictStage2Block44 : Rows :=
  (.pair (.pair (.row 37842 4697 5777 5850) (.row 37968 4972 5364 5936))
    (.pair (.row 38430 4895 5185 7000) (.row 38472 4724 5725 6039)))

private def strictStage2Table : Rows :=
  (.pair (.pair (.pair (.pair (.pair strictStage2Block0 strictStage2Block1)
          (.pair strictStage2Block2
            (.pair strictStage2Block3 strictStage2Block4)))
        (.pair (.pair strictStage2Block5
            (.pair strictStage2Block6 strictStage2Block7))
          (.pair strictStage2Block8
            (.pair strictStage2Block9 strictStage2Block10))))
      (.pair (.pair (.pair strictStage2Block11 strictStage2Block12)
          (.pair strictStage2Block13
            (.pair strictStage2Block14 strictStage2Block15)))
        (.pair (.pair strictStage2Block16
            (.pair strictStage2Block17 strictStage2Block18))
          (.pair strictStage2Block19
            (.pair strictStage2Block20 strictStage2Block21)))))
    (.pair (.pair (.pair (.pair strictStage2Block22 strictStage2Block23)
          (.pair strictStage2Block24
            (.pair strictStage2Block25 strictStage2Block26)))
        (.pair (.pair strictStage2Block27
            (.pair strictStage2Block28 strictStage2Block29))
          (.pair strictStage2Block30
            (.pair strictStage2Block31 strictStage2Block32))))
      (.pair (.pair (.pair strictStage2Block33
            (.pair strictStage2Block34 strictStage2Block35))
          (.pair strictStage2Block36
            (.pair strictStage2Block37 strictStage2Block38)))
        (.pair (.pair strictStage2Block39
            (.pair strictStage2Block40 strictStage2Block41))
          (.pair strictStage2Block42
            (.pair strictStage2Block43 strictStage2Block44))))))

private theorem strictStage2_checked : strictStage2Table.distinct strictStage1Mask 40000 330 = true := by
  decide +kernel

private def strictStage2Mask : ℕ := strictStage2Table.mask

private theorem strictStage2_supplied : StrictRealised 7897 330 strictStage2Mask :=
  strictStage1_supplied.next (by decide) strictStage2_checked

private def strictStage3Block0 : Rows :=
  (.pair (.pair (.pair (.pair (.row 692 1898 2590 4152) (.row 870 1275 3480 3885))
        (.pair (.row 904 1808 2583 2809) (.row 1042 2084 2925 4369)))
      (.pair (.pair (.row 1113 2226 2526 3480) (.row 1164 2328 2809 4369))
        (.pair (.row 1220 725 8540 8655) (.row 1272 2022 3172 3710))))
    (.pair (.pair (.pair (.row 1312 1312 5068 5100) (.row 1392 1428 5256 5916))
        (.pair (.row 1394 1526 4624 5002) (.row 1440 2700 5000 7420)))
      (.pair (.pair (.row 1500 1500 5250 5850) (.row 1560 2262 3480 4242))
        (.pair (.row 1602 1431 10680 11919) (.row 1625 1750 5000 5850)))))

private def strictStage3Block1 : Rows :=
  (.pair (.pair (.pair (.pair (.row 1635 1335 6867 7548) (.row 1700 3045 3125 3280))
        (.pair (.row 1776 2516 3560 4284) (.row 1780 2320 4100 5340)))
      (.pair (.pair (.row 1850 2590 3660 4850) (.row 1853 1850 6104 7306))
        (.pair (.row 1856 1856 5200 5936) (.row 1950 1930 5180 5850))))
    (.pair (.pair (.pair (.row 2000 2260 4500 4760) (.row 2023 2856 4046 5950))
        (.pair (.row 2037 3276 3395 5551) (.row 2125 3125 4100 6375)))
      (.pair (.pair (.row 2132 3140 5002 7602) (.row 2146 1218 15130 16132))
        (.pair (.row 2176 2688 4112 4624) (.row 2180 2526 4360 4886)))))

private def strictStage3Block2 : Rows :=
  (.pair (.pair (.pair (.pair (.row 2216 554 34952 35406) (.row 2220 3198 3552 4350))
        (.pair (.row 2240 3836 10556 14280) (.row 2260 2260 5068 5328)))
      (.pair (.pair (.row 2296 1400 10332 11228) (.row 2316 2172 5404 6032))
        (.pair (.row 2368 3248 5328 8000) (.row 2384 2980 16132 19032))))
    (.pair (.pair (.pair (.row 2516 2516 5618 7098) (.row 2548 2198 7098 8540))
        (.pair (.row 2550 3330 4080 4350) (.row 2562 2534 5124 5950)))
      (.pair (.pair (.row 2598 2034 6495 7059) (.row 2600 2920 4500 5180))
        (.pair (.row 2616 1644 9492 10464) (.row 2650 3604 3706 5190)))))

private def strictStage3Block3 : Rows :=
  (.pair (.pair (.pair (.pair (.row 2652 3228 4284 4656) (.row 2716 1358 11214 11872))
        (.pair (.row 2740 1370 10150 10400) (.row 2756 2216 6890 8066)))
      (.pair (.pair (.row 2828 2534 5656 5950) (.row 2847 5256 6230 11194))
        (.pair (.row 2870 2132 6786 7154) (.row 2886 3576 4329 4575))))
    (.pair (.pair (.pair (.row 2910 2037 7800 8787) (.row 2912 3052 6412 8736))
        (.pair (.row 2941 3125 6412 8823) (.row 2960 5180 6800 11700)))
      (.pair (.pair (.row 3024 3024 5124 5460) (.row 3034 3700 4134 5614))
        (.pair (.row 3050 1616 10950 11834) (.row 3052 3052 5075 5607)))))

private def strictStage3Block4 : Rows :=
  (.pair (.pair (.pair (.pair (.row 3060 3900 4080 6300) (.row 3094 4046 4060 4746))
        (.pair (.row 3108 1918 8806 9688) (.row 3145 10730 12600 23290)))
      (.pair (.pair (.row 3150 2625 14280 16695) (.row 3172 3728 6412 9516))
        (.pair (.row 3232 2034 8066 8080) (.row 3262 3262 5100 5618))))
    (.pair (.pair (.pair (.row 3264 4068 4080 6132) (.row 3288 3364 4932 6104))
        (.pair (.row 3298 3934 16350 20176) (.row 3328 3264 5936 8080)))
      (.pair (.pair (.row 3364 3364 5075 6409) (.row 3367 2856 5950 6734))
        (.pair (.row 3400 3730 4770 6800) (.row 3416 3416 5166 6790)))))

private def strictStage3Block5 : Rows :=
  (.pair (.pair (.pair (.pair (.row 3444 5166 8736 13650) (.row 3480 2526 6960 7566))
        (.pair (.row 3485 2625 6725 6970) (.row 3500 3710 5600 8190)))
      (.pair (.pair (.row 3504 3552 5256 5304) (.row 3536 5404 9928 15132))
        (.pair (.row 3552 3576 5304 5328) (.row 3576 3576 9156 12300))))
    (.pair (.pair (.pair (.row 3604 1696 12950 13974) (.row 3626 4305 4403 5278))
        (.pair (.row 3636 4995 8787 13488) (.row 3640 3500 5460 5600)))
      (.pair (.pair (.row 3650 2405 7665 8180) (.row 3700 4060 6660 10000))
        (.pair (.row 3710 1092 18158 18550) (.row 3712 4176 4736 5200)))))

private def strictStage3Block6 : Rows :=
  (.pair (.pair (.pair (.pair (.row 3738 2809 6725 7476) (.row 3744 3706 5274 5600))
        (.pair (.row 3757 4046 4930 5304) (.row 3770 3770 5100 6790)))
      (.pair (.pair (.row 3796 3504 5516 6100) (.row 3808 3052 6300 6832))
        (.pair (.row 3816 5256 8268 13188) (.row 3836 3836 5618 8082))))
    (.pair (.pair (.pair (.row 3842 4068 4850 6902) (.row 3848 1788 11492 12200))
        (.pair (.row 3860 2925 6725 7720) (.row 3874 3380 5858 6258)))
      (.pair (.pair (.row 3900 4470 4680 5250) (.row 3920 3710 5936 8274))
        (.pair (.row 3934 3934 5068 6734) (.row 3936 4578 4770 7872)))))

private def strictStage3Block7 : Rows :=
  (.pair (.pair (.pair (.pair (.row 3944 3650 5656 7514) (.row 3978 8268 9150 17262))
        (.pair (.row 4000 4060 5000 6060) (.row 4018 4018 5068 6790)))
      (.pair (.pair (.row 4046 3367 6069 6748) (.row 4060 4060 5124 5936))
        (.pair (.row 4074 4074 5124 7098) (.row 4080 4500 4578 6222))))
    (.pair (.pair (.pair (.row 4082 4082 8738 12300) (.row 4088 2216 9516 10220))
        (.pair (.row 4100 2870 8010 9620) (.row 4110 1830 11322 11508)))
      (.pair (.pair (.row 4144 4250 4942 6168) (.row 4148 3700 5652 6832))
        (.pair (.row 4152 7320 13494 20706) (.row 4160 3172 7328 9156)))))

private def strictStage3Block8 : Rows :=
  (.pair (.pair (.pair (.pair (.row 4172 4060 5252 7152) (.row 4176 2316 9516 10440))
        (.pair (.row 4200 2380 9590 10710) (.row 4234 4284 5329 5525)))
      (.pair (.pair (.row 4250 4250 5200 5850) (.row 4284 3152 9156 11492))
        (.pair (.row 4350 5190 7250 11860) (.row 4352 3248 6800 7872))))
    (.pair (.pair (.pair (.row 4384 4736 4932 7868) (.row 4403 4403 5075 7098))
        (.pair (.row 4420 3770 5950 6660) (.row 4432 2216 31080 33184)))
      (.pair (.pair (.row 4440 4242 5304 6438) (.row 4480 5040 5600 9520))
        (.pair (.row 4498 1930 12656 13494) (.row 4520 8000 10170 17990)))))

private def strictStage3Block9 : Rows :=
  (.pair (.pair (.pair (.pair (.row 4550 2380 10150 11130) (.row 4575 3330 6990 7320))
        (.pair (.row 4616 4658 24234 28808) (.row 4628 2701 8931 9968)))
      (.pair (.pair (.row 4632 2316 16428 18312) (.row 4640 4736 4964 6500))
        (.pair (.row 4660 1682 13980 14162) (.row 4662 1281 18648 18921))))
    (.pair (.pair (.pair (.row 4695 4264 5634 7630) (.row 4704 2380 9968 10332))
        (.pair (.row 4706 4225 5792 6273) (.row 4732 5096 6786 11050)))
      (.pair (.pair (.row 4736 4920 5032 6032) (.row 4756 4100 5916 7696))
        (.pair (.row 4760 4760 5068 7308) (.row 4808 2404 10400 11236)))))

private def strictStage3Block10 : Rows :=
  (.pair (.pair (.pair (.pair (.row 4810 3152 8502 10250) (.row 4820 2809 9640 11169))
        (.pair (.row 4844 4964 13840 18564) (.row 4872 2436 10500 11424)))
      (.pair (.pair (.row 4880 2440 14920 16800) (.row 4930 3654 6970 7124))
        (.pair (.row 4964 4964 5936 9540) (.row 4984 4984 6734 10710))))
    (.pair (.pair (.pair (.row 5000 3500 7800 9700) (.row 5044 3298 9802 12120))
        (.pair (.row 5050 3030 8420 8750) (.row 5068 10136 12726 22750)))
      (.pair (.pair (.row 5100 2250 11560 12110) (.row 5110 3500 7665 9275))
        (.pair (.row 5124 3836 6825 7259) (.row 5180 5075 5180 7665)))))

private def strictStage3Block11 : Rows :=
  (.pair (.pair (.pair (.pair (.row 5185 4392 6290 6398) (.row 5200 4176 6724 9100))
        (.pair (.row 5220 3885 6786 7599) (.row 5232 4284 9516 13080)))
      (.pair (.pair (.row 5250 5250 10710 15540) (.row 5304 4575 5901 7956))
        (.pair (.row 5307 7625 17136 24649) (.row 5328 3552 7602 8046))))
    (.pair (.pair (.pair (.row 5340 5340 17178 22338) (.row 5364 4470 24198 28548))
        (.pair (.row 5388 3576 8082 9894) (.row 5408 3640 8112 10088)))
      (.pair (.pair (.row 5424 6408 16352 22600) (.row 5432 4074 6734 8092))
        (.pair (.row 5440 5040 14144 18896) (.row 5460 5250 8736 13314)))))

private def strictStage3Block12 : Rows :=
  (.pair (.pair (.pair (.pair (.row 5476 3700 7696 9324) (.row 5480 5355 6725 10960))
        (.pair (.row 5496 962 28808 28854) (.row 5512 3368 8268 9140)))
      (.pair (.pair (.row 5540 4080 7756 10324) (.row 5550 4470 6630 6660))
        (.pair (.row 5551 5124 6307 9919) (.row 5568 4176 6780 7476))))
    (.pair (.pair (.pair (.row 5576 3052 9248 10004) (.row 5600 5166 5600 6734))
        (.pair (.row 5650 1830 15820 16250) (.row 5656 2828 11872 13580)))
      (.pair (.pair (.row 5684 5166 5684 6790) (.row 5694 4746 6060 7446))
        (.pair (.row 5712 3248 9100 10332) (.row 5740 5040 8323 12467)))))

private def strictStage3Block13 : Rows :=
  (.pair (.pair (.pair (.pair (.row 5760 5248 6060 6188) (.row 5790 1788 16842 17370))
        (.pair (.row 5824 5656 9744 14840) (.row 5901 1967 16303 17136)))
      (.pair (.pair (.row 5904 2436 12300 12816) (.row 5920 4760 10680 14800))
        (.pair (.row 5936 5250 5936 6734) (.row 5950 3710 8190 9520))))
    (.pair (.pair (.pair (.row 5954 5068 5954 8214) (.row 6032 4112 12818 16350))
        (.pair (.row 6052 4797 9265 13172) (.row 6060 6060 12300 18000)))
      (.pair (.pair (.row 6068 3368 10710 12818) (.row 6100 4160 7625 7735))
        (.pair (.row 6104 3052 10092 10400) (.row 6148 3364 12720 15236)))))

private def strictStage3Block14 : Rows :=
  (.pair (.pair (.pair (.pair (.row 6150 2526 12300 12726) (.row 6168 6168 9540 15132))
        (.pair (.row 6188 3262 9688 10710) (.row 6216 3108 10332 11424)))
      (.pair (.pair (.row 6230 6230 6790 11900) (.row 6250 2250 16250 17500))
        (.pair (.row 6304 5516 15900 21136) (.row 6344 3172 10084 10656))))
    (.pair (.pair (.pair (.row 6351 5850 6069 6351) (.row 6360 3180 10092 10728))
        (.pair (.row 6456 3228 16428 19080) (.row 6475 2590 13650 14840)))
      (.pair (.pair (.row 6500 3900 8420 9520) (.row 6516 7380 13172 20272))
        (.pair (.row 6540 4152 8730 11118) (.row 6554 3277 18312 21125)))))

private def strictStage3Block15 : Rows :=
  (.pair (.pair (.pair (.pair (.row 6596 8738 10250 18648) (.row 6630 4080 8190 9150))
        (.pair (.row 6720 5040 9464 13496) (.row 6728 5278 6438 8584)))
      (.pair (.pair (.row 6734 5551 6307 7308) (.row 6748 2583 13496 14287))
        (.pair (.row 6780 10170 13650 23640) (.row 6790 2250 17654 18896))))
    (.pair (.pair (.pair (.row 6825 5460 6405 9135) (.row 6832 2328 27608 29600))
        (.pair (.row 6850 3330 10370 10960) (.row 6868 2828 12308 12336)))
      (.pair (.pair (.row 6888 5600 6748 10332) (.row 6936 5100 7956 11424))
        (.pair (.row 6970 2870 12260 12750) (.row 7000 2380 15820 16800)))))

private def strictStage3Block16 : Rows :=
  (.pair (.pair (.pair (.pair (.row 7008 3504 10104 10920) (.row 7072 5304 9280 13496))
        (.pair (.row 7076 5936 7076 11388) (.row 7098 5100 7098 8082)))
      (.pair (.pair (.row 7104 5328 12720 17472) (.row 7124 1918 18720 18818))
        (.pair (.row 7140 5075 7280 7875) (.row 7208 3276 11236 12200))))
    (.pair (.pair (.pair (.row 7240 9050 16380 25250) (.row 7250 4250 8700 10250))
        (.pair (.row 7280 4060 9100 9520) (.row 7350 5460 10710 15330)))
      (.pair (.pair (.row 7380 4350 8610 9180) (.row 7400 5180 7320 9700))
        (.pair (.row 7420 7735 9275 16380) (.row 7446 4575 8736 11169)))))

private def strictStage3Block17 : Rows :=
  (.pair (.pair (.pair (.pair (.row 7456 4176 13048 16328) (.row 7462 4382 8610 9968))
        (.pair (.row 7476 5607 6747 9150) (.row 7488 5304 8568 12336)))
      (.pair (.pair (.row 7592 7300 7548 13768) (.row 7602 5936 6734 7602))
        (.pair (.row 7616 4984 8568 11648) (.row 7625 4770 11480 15250))))
    (.pair (.pair (.pair (.row 7684 4112 9492 10804) (.row 7735 4746 10150 13496))
        (.pair (.row 7738 7566 15476 22750) (.row 7770 5850 6960 7770)))
      (.pair (.pair (.row 7800 5460 7380 8160) (.row 7884 5328 7884 7956))
        (.pair (.row 7888 5916 10220 15184) (.row 7922 6201 6524 8245)))))

private def strictStage3Block18 : Rows :=
  (.pair (.pair (.pair (.pair (.row 7954 4100 9894 10114) (.row 8036 6300 6902 7462))
        (.pair (.row 8092 5950 6902 8568) (.row 8120 5684 7684 7800)))
      (.pair (.pair (.row 8125 5950 7250 7800) (.row 8148 4578 12726 16296))
        (.pair (.row 8160 3900 13980 16800) (.row 8164 2198 20970 22048))))
    (.pair (.pair (.pair (.row 8176 5607 8176 11767) (.row 8180 3650 17178 20072))
        (.pair (.row 8190 6132 7098 7770) (.row 8200 3280 12670 12750)))
      (.pair (.pair (.row 8245 3606 11560 11834) (.row 8268 3180 14196 15696))
        (.pair (.row 8274 4575 9894 12411) (.row 8288 2856 14800 15496)))))

private def strictStage3Block19 : Rows :=
  (.pair (.pair (.pair (.pair (.row 8296 2380 19032 20068) (.row 8400 5040 8540 9100))
        (.pair (.row 8430 3198 13314 13488) (.row 8480 5512 7872 10360)))
      (.pair (.pair (.row 8484 5328 8484 11388) (.row 8544 6408 7152 7800))
        (.pair (.row 8610 5901 8736 12915) (.row 8730 7599 11349 18300))))
    (.pair (.pair (.pair (.row 8738 5618 8738 12300) (.row 8768 6800 15344 21696))
        (.pair (.row 8900 3770 13140 15130) (.row 8904 4284 10556 11872)))
      (.pair (.pair (.row 8960 6032 7488 9520) (.row 8996 2330 20852 21798))
        (.pair (.row 9000 5460 8760 11700) (.row 9010 6230 10132 15138)))))

private def strictStage3Block20 : Rows :=
  (.pair (.pair (.pair (.pair (.row 9028 5634 8806 12200) (.row 9040 4520 10136 10656))
        (.pair (.row 9048 4305 10656 11919) (.row 9100 3640 12670 12810)))
      (.pair (.pair (.row 9140 9140 16592 25452) (.row 9156 6069 7665 9156))
        (.pair (.row 9184 2880 16072 16328) (.row 9248 6188 7548 10064))))
    (.pair (.pair (.pair (.row 9250 6290 7910 11700) (.row 9265 3796 12971 14625))
        (.pair (.row 9275 7770 11480 18550) (.row 9282 6902 12726 18928)))
      (.pair (.pair (.row 9320 6524 7684 8160) (.row 9412 12308 13172 25200))
        (.pair (.row 9464 6734 7098 9464) (.row 9472 4736 10136 10728)))))

private def strictStage3Block21 : Rows :=
  (.pair (.pair (.pair (.pair (.row 9492 5328 9492 12300) (.row 9520 5600 10360 14280))
        (.pair (.row 9540 4293 11300 11543) (.row 9590 4984 23205 27811)))
      (.pair (.pair (.row 9646 5166 9646 11900) (.row 9744 7280 7308 8092))
        (.pair (.row 9758 6412 7735 9387) (.row 9760 7320 13496 20176))))
    (.pair (.pair (.pair (.row 9894 6438 8112 8730) (.row 9898 4242 11788 12250))
        (.pair (.row 9928 4964 10080 11236) (.row 10000 5800 8750 11050)))
      (.pair (.pair (.row 10004 2788 18300 18928) (.row 10080 6664 8136 8528))
        (.pair (.row 10088 3900 13172 13192) (.row 10150 6524 8274 8750)))))

private def strictStage3Block22 : Rows :=
  (.pair (.pair (.pair (.pair (.row 10176 6832 7632 9280) (.row 10192 6664 8120 8736))
        (.pair (.row 10200 6660 8160 8700) (.row 10220 2044 26250 26894)))
      (.pair (.pair (.row 10250 5125 16800 21125) (.row 10275 4060 15805 18495))
        (.pair (.row 10353 6409 8180 9891) (.row 10360 5850 9280 12250))))
    (.pair (.pair (.pair (.row 10400 5180 10140 11680) (.row 10496 5248 10084 11236))
        (.pair (.row 10504 2828 19188 20000) (.row 10680 10680 15132 25452)))
      (.pair (.pair (.row 10682 6755 8281 9156) (.row 10710 5250 13314 17136))
        (.pair (.row 10812 5406 10092 11214) (.row 10864 3700 14952 15908)))))

private def strictStage3Block23 : Rows :=
  (.pair (.pair (.pair (.pair (.row 10865 5950 22350 27880) (.row 10960 6500 8768 12132))
        (.pair (.row 10985 3796 14625 15379) (.row 11024 5512 33184 38472)))
      (.pair (.pair (.row 11102 5278 12110 15372) (.row 11118 6960 8082 11118))
        (.pair (.row 11125 5800 10250 13350) (.row 11130 7308 11130 17178))))
    (.pair (.pair (.pair (.row 11228 5075 11228 11767) (.row 11236 5936 9540 11236))
        (.pair (.row 11258 6790 11258 16592) (.row 11300 8180 16090 23730)))
      (.pair (.pair (.row 11375 7735 7910 8925) (.row 11388 8010 9802 16352))
        (.pair (.row 11480 2870 23590 25200) (.row 11580 8736 9894 17370)))))

private def strictStage3Block24 : Rows :=
  (.pair (.pair (.pair (.pair (.row 11752 5068 11752 12300) (.row 11774 5075 27608 32277))
        (.pair (.row 11840 5328 11272 13000) (.row 11872 6790 11872 17178)))
      (.pair (.pair (.row 11900 6230 10710 14560) (.row 12000 5000 12600 14800))
        (.pair (.row 12180 6902 9492 9590) (.row 12200 9140 10360 18300))))
    (.pair (.pair (.pair (.row 12208 6104 10150 11214) (.row 12410 7300 8730 10250))
        (.pair (.row 12432 7476 9324 14280) (.row 12460 5607 11543 14000)))
      (.pair (.pair (.row 12500 6500 10000 10500) (.row 12625 5050 16835 20535))
        (.pair (.row 12656 6724 16328 22148) (.row 12688 7320 13736 19936)))))

private def strictStage3Block25 : Rows :=
  (.pair (.pair (.pair (.pair (.row 12818 5050 12876 13286) (.row 12824 6748 19236 25312))
        (.pair (.row 13172 6586 11236 15330) (.row 13192 6188 14356 19032)))
      (.pair (.pair (.row 13286 8176 8750 9646) (.row 13356 5292 12818 13250))
        (.pair (.row 13447 6800 10283 13653) (.row 13496 6748 14196 19544))))
    (.pair (.pair (.pair (.row 13560 7800 9150 10170) (.row 13580 7735 11130 16975))
        (.pair (.row 13650 6825 10455 13920) (.row 13664 6832 10332 13580)))
      (.pair (.pair (.row 13710 7602 9140 11258) (.row 13776 7476 9744 10332))
        (.pair (.row 13780 7420 10000 10140) (.row 13790 2758 25830 26572)))))

private def strictStage3Block26 : Rows :=
  (.pair (.pair (.pair (.pair (.row 13804 9135 9191 16184) (.row 13920 5100 13920 15540))
        (.pair (.row 13952 7720 9464 10464) (.row 13980 6990 17476 23534)))
      (.pair (.pair (.row 14045 7685 9275 12720) (.row 14112 7056 10500 14196))
        (.pair (.row 14144 5936 14144 18000) (.row 14416 7868 10730 16218))))
    (.pair (.pair (.pair (.row 14560 8176 9464 10360) (.row 14596 10004 14988 24208))
        (.pair (.row 14625 7300 10205 11655) (.row 14656 7328 10728 14920)))
      (.pair (.pair (.row 14690 7300 10170 12950) (.row 14746 10360 12769 22119))
        (.pair (.row 14800 5068 14800 15132) (.row 14892 6660 11298 12702)))))

private def strictStage3Block27 : Rows :=
  (.pair (.pair (.pair (.pair (.row 14924 7462 10150 11872) (.row 15024 9894 13650 22536))
        (.pair (.row 15204 6747 11403 12720) (.row 15370 7241 12064 16695)))
      (.pair (.pair (.row 15496 6760 11716 12516) (.row 15582 2436 32277 32487))
        (.pair (.row 15600 6780 11700 12720) (.row 15820 7910 10150 13580))))
    (.pair (.pair (.pair (.row 15860 6290 14450 18300) (.row 15900 8540 9540 11600))
        (.pair (.row 16020 7206 11214 13080) (.row 16132 3140 28252 29648)))
      (.pair (.pair (.row 16380 9282 9492 10710) (.row 16592 8764 10404 10600))
        (.pair (.row 16672 8336 11700 17476) (.row 16688 8120 10504 14304)))))

private def strictStage3Block28 : Rows :=
  (.pair (.pair (.pair (.pair (.row 16820 7540 11600 12180) (.row 16870 3367 25305 25312))
        (.pair (.row 16936 8568 10658 11050) (.row 16968 4578 33936 37842)))
      (.pair (.pair (.row 17000 8500 10400 11700) (.row 17056 3280 27608 28808))
        (.pair (.row 17080 8540 10332 11872) (.row 17284 9178 10370 10728))))
    (.pair (.pair (.pair (.row 17440 5000 18312 20288) (.row 17800 8900 11424 17476))
        (.pair (.row 17850 8610 10710 12180) (.row 18382 9191 19544 27825)))
      (.pair (.pair (.row 18550 3710 33950 36540) (.row 18632 9316 10084 13920))
        (.pair (.row 18648 9396 10400 11956) (.row 18780 8528 11268 15260)))))

private def strictStage3Block29 : Rows :=
  (.pair (.pair (.pair (.pair (.row 18818 6790 15132 18818) (.row 18868 9256 11130 16994))
        (.pair (.row 19180 11680 13050 23290) (.row 19240 5600 17340 18500)))
      (.pair (.pair (.row 19398 5406 33756 38430) (.row 19500 8880 11700 12180))
        (.pair (.row 19856 9928 11872 19080) (.row 20032 6408 17528 21136))))
    (.pair (.pair (.pair (.row 20300 8120 12670 15750) (.row 20503 12402 13736 24766))
        (.pair (.row 20720 10150 10360 15330) (.row 21210 17178 21210 37968)))
      (.pair (.pair (.row 21350 8540 12915 16975) (.row 21900 10170 10950 13920))
        (.pair (.row 22204 8484 15184 20740) (.row 22456 5614 23590 26936)))))

private def strictStage3Block30 : Rows :=
  (.pair (.pair (.pair (.row 22570 8806 13520 13786)
        (.pair (.row 22596 11298 13920 23202) (.row 22600 9040 12915 14045)))
      (.pair (.pair (.row 22750 8750 13650 14000) (.row 23200 7548 17500 22048))
        (.pair (.row 23872 10464 13448 20888) (.row 24649 6123 24649 28574))))
    (.pair (.pair (.pair (.row 25040 8764 23236 30600) (.row 25375 10150 12810 14840))
        (.pair (.row 26992 5166 26992 28574) (.row 27380 9620 14800 15540)))
      (.pair (.pair (.row 28368 10400 14184 19544) (.row 28712 10088 16156 22644))
        (.pair (.row 29638 13653 14297 25340) (.row 31720 12702 15250 24752)))))

private def strictStage3Table : Rows :=
  (.pair (.pair (.pair (.pair strictStage3Block0
          (.pair strictStage3Block1 strictStage3Block2))
        (.pair (.pair strictStage3Block3 strictStage3Block4)
          (.pair strictStage3Block5 strictStage3Block6)))
      (.pair (.pair (.pair strictStage3Block7 strictStage3Block8)
          (.pair strictStage3Block9 strictStage3Block10))
        (.pair (.pair strictStage3Block11 strictStage3Block12)
          (.pair strictStage3Block13 strictStage3Block14))))
    (.pair (.pair (.pair (.pair strictStage3Block15 strictStage3Block16)
          (.pair strictStage3Block17 strictStage3Block18))
        (.pair (.pair strictStage3Block19 strictStage3Block20)
          (.pair strictStage3Block21 strictStage3Block22)))
      (.pair (.pair (.pair strictStage3Block23 strictStage3Block24)
          (.pair strictStage3Block25 strictStage3Block26))
        (.pair (.pair strictStage3Block27 strictStage3Block28)
          (.pair strictStage3Block29 strictStage3Block30)))))

private theorem strictStage3_checked : strictStage3Table.distinct strictStage2Mask 40000 2520 = true := by
  decide +kernel

private def strictStage3Mask : ℕ := strictStage3Table.mask

private theorem strictStage3_supplied : StrictRealised 7897 274428000 strictStage3Mask :=
  strictStage2_supplied.next (by decide) strictStage3_checked

private def strictStage4Block0 : Rows :=
  (.pair (.pair (.pair (.pair (.row 1272 1272 3400 3808) (.row 1369 1850 2516 2886))
        (.pair (.row 1440 1780 2756 3024) (.row 1500 1500 3400 3500)))
      (.pair (.pair (.row 1680 1602 3650 4352) (.row 1696 904 6304 6360))
        (.pair (.row 1700 1560 3710 4250) (.row 1740 1700 3480 4100))))
    (.pair (.pair (.pair (.row 1776 2316 2716 2960) (.row 1820 3710 4550 8120))
        (.pair (.row 1850 1850 4046 5304) (.row 1950 1500 4420 4880)))
      (.pair (.pair (.row 1968 1312 5068 5100) (.row 1972 4234 6936 11102))
        (.pair (.row 2000 1700 4000 4100) (.row 2037 2037 3367 4046)))))

private def strictStage4Block1 : Rows :=
  (.pair (.pair (.pair (.pair (.row 2100 2240 3710 5250) (.row 2120 870 11258 11872))
        (.pair (.row 2125 2125 3500 4575) (.row 2146 1042 7098 7400)))
      (.pair (.pair (.row 2180 2180 3485 4575) (.row 2190 692 14416 14892))
        (.pair (.row 2226 2650 3034 4704) (.row 2260 1113 10865 11752))))
    (.pair (.pair (.pair (.row 2316 1856 4706 5790) (.row 2328 1164 12500 13496))
        (.pair (.row 2352 2548 3108 4144) (.row 2366 2912 4550 7098)))
      (.pair (.pair (.row 2368 2384 3536 3552) (.row 2380 2023 4695 6032))
        (.pair (.row 2384 2384 6104 8200) (.row 2440 2562 3298 4640)))))

private def strictStage4Block2 : Rows :=
  (.pair (.pair (.pair (.pair (.row 2492 2296 3738 3934) (.row 2496 2216 3816 4160))
        (.pair (.row 2500 4100 5000 8900) (.row 2516 2516 3416 3860)))
      (.pair (.pair (.row 2535 1950 4420 4550) (.row 2562 1164 13804 14800))
        (.pair (.row 2600 2260 3900 4760) (.row 2624 2296 3848 4352))))
    (.pair (.pair (.pair (.row 2650 2650 7456 9894) (.row 2652 2652 3364 4384))
        (.pair (.row 2704 2912 3172 3900) (.row 2712 1625 10353 11752)))
      (.pair (.pair (.row 2716 2716 3416 4732) (.row 2738 2516 3700 4144))
        (.pair (.row 2756 2650 3504 4234) (.row 2784 1856 5200 5936)))))

private def strictStage4Block3 : Rows :=
  (.pair (.pair (.pair (.pair (.row 2800 2240 4200 4760) (.row 2828 2912 8484 11228))
        (.pair (.row 2870 2870 3416 4046) (.row 2912 2912 3416 4872)))
      (.pair (.pair (.row 2925 2550 6060 8190) (.row 2941 2941 3364 4575))
        (.pair (.row 2960 2960 3500 3900) (.row 3000 2600 4000 4200))))
    (.pair (.pair (.pair (.row 3050 2220 4660 4880) (.row 3104 2176 4808 5432))
        (.pair (.row 3108 4284 5180 9184) (.row 3180 2756 3936 5180)))
      (.pair (.pair (.row 3232 3232 3500 5388) (.row 3248 2296 4872 5824))
        (.pair (.row 3298 3298 3500 4082) (.row 3328 2912 3936 4352)))))

private def strictStage4Block4 : Rows :=
  (.pair (.pair (.pair (.pair (.row 3360 2912 4088 4200) (.row 3364 1392 11774 12818))
        (.pair (.row 3367 3094 4144 6230) (.row 3372 4144 4706 8430)))
      (.pair (.pair (.row 3390 2260 5068 5328) (.row 3416 3232 4088 6344))
        (.pair (.row 3444 1440 8036 8164) (.row 3485 2910 4100 4550))))
    (.pair (.pair (.pair (.row 3495 3262 3842 4080) (.row 3500 3500 3860 6360))
        (.pair (.row 3504 3264 3848 4088) (.row 3536 3232 3700 4628)))
      (.pair (.pair (.row 3552 2368 5068 5364) (.row 3640 3094 4074 4480))
        (.pair (.row 3700 3145 4000 4695) (.row 3710 3710 5050 8200)))))

private def strictStage4Block5 : Rows :=
  (.pair (.pair (.pair (.pair (.row 3744 3576 3744 4200) (.row 3757 3604 3842 4046))
        (.pair (.row 3796 3500 3796 4384) (.row 3808 4088 4760 8288)))
      (.pair (.pair (.row 3816 3416 3816 4640) (.row 3900 3400 4060 6060))
        (.pair (.row 3920 3640 3920 4200) (.row 3934 3364 3934 5050))))
    (.pair (.pair (.pair (.row 3936 2260 5904 6596) (.row 3940 1392 12818 13790))
        (.pair (.row 4018 3444 4144 6188) (.row 4032 1780 7616 7884)))
      (.pair (.pair (.row 4046 3576 4046 6250) (.row 4056 2652 5200 6188))
        (.pair (.row 4060 3808 4060 6748) (.row 4080 3796 5044 8160)))))

private def strictStage4Block6 : Rows :=
  (.pair (.pair (.pair (.pair (.row 4082 1776 8164 8900) (.row 4088 3444 4088 4732))
        (.pair (.row 4100 2870 4810 5440) (.row 4122 2550 5496 5694)))
      (.pair (.pair (.row 4148 4148 4732 8200) (.row 4160 3364 4160 5476))
        (.pair (.row 4200 3500 4160 6060) (.row 4205 3770 4060 4350))))
    (.pair (.pair (.pair (.row 4234 3900 4046 4234) (.row 4250 3650 4000 5950))
        (.pair (.row 4264 2132 6780 6832) (.row 4284 3444 4284 4872)))
      (.pair (.pair (.row 4380 2616 8164 10220) (.row 4384 3288 4984 7072))
        (.pair (.row 4420 3860 4200 4420) (.row 4440 3816 4250 6734)))))

private def strictStage4Block7 : Rows :=
  (.pair (.pair (.pair (.pair (.row 4452 2960 12818 15582) (.row 4480 3416 4480 6104))
        (.pair (.row 4505 1635 9275 9320) (.row 4520 4520 15860 20300)))
      (.pair (.pair (.row 4524 3480 4732 6868) (.row 4570 3796 9140 12656))
        (.pair (.row 4575 1220 14045 14625) (.row 4624 3808 4148 5100))))
    (.pair (.pair (.pair (.row 4632 3860 12432 16132) (.row 4640 2000 7800 8120))
        (.pair (.row 4662 3738 4662 7140) (.row 4672 4088 14656 18632)))
      (.pair (.pair (.row 4695 3485 4695 5050) (.row 4732 3400 4732 5388))
        (.pair (.row 4736 2960 5424 5824) (.row 4756 3364 4984 5100)))))

private def strictStage4Block8 : Rows :=
  (.pair (.pair (.pair (.pair (.row 4760 4110 4250 7000) (.row 4800 3640 4440 5920))
        (.pair (.row 4810 3700 15600 19180) (.row 4844 3400 4844 5476)))
      (.pair (.pair (.row 4872 3500 4872 6748) (.row 4920 4100 6060 9520))
        (.pair (.row 4930 3842 4350 5408) (.row 4964 3050 5824 7446))))
    (.pair (.pair (.pair (.row 4984 3738 4498 6100) (.row 5000 3400 5000 5600))
        (.pair (.row 5032 4144 4420 4756) (.row 5044 2716 6304 6500)))
      (.pair (.pair (.row 5050 3710 9265 12625) (.row 5066 8400 8996 17284))
        (.pair (.row 5068 3367 5068 5901) (.row 5088 3108 5512 6500)))))

private def strictStage4Block9 : Rows :=
  (.pair (.pair (.pair (.pair (.row 5096 2548 7000 8092) (.row 5100 3860 4640 5100))
        (.pair (.row 5110 3650 4704 5954) (.row 5124 3808 4732 5124)))
      (.pair (.pair (.row 5180 3900 4640 5180) (.row 5185 3145 5551 6554))
        (.pair (.row 5220 5220 7140 12000) (.row 5248 3936 4736 7072))))
    (.pair (.pair (.pair (.row 5250 3640 5110 5250) (.row 5278 2716 9744 11900))
        (.pair (.row 5300 4060 4420 6360) (.row 5304 3500 5304 5476)))
      (.pair (.pair (.row 5328 3576 5304 5328) (.row 5330 3262 5512 6150))
        (.pair (.row 5340 3796 4984 5220) (.row 5364 3552 5364 5388)))))

private def strictStage4Block10 : Rows :=
  (.pair (.pair (.pair (.pair (.row 5365 1950 9250 9520) (.row 5432 3052 8484 10864))
        (.pair (.row 5440 3700 5068 5568) (.row 5460 4088 4732 5180)))
      (.pair (.pair (.row 5476 3108 6068 7400) (.row 5484 1394 13710 14144))
        (.pair (.row 5516 3050 6596 8274) (.row 5540 4575 5540 9275))))
    (.pair (.pair (.pair (.row 5568 4176 4736 5200) (.row 5600 4250 4480 6630))
        (.pair (.row 5650 4082 4732 5650) (.row 5684 3416 5684 7140)))
      (.pair (.pair (.row 5712 3416 5712 6104) (.row 5740 3934 5824 8610))
        (.pair (.row 5790 3400 5790 6250) (.row 5800 3480 5650 6230)))))

private def strictStage4Block11 : Rows :=
  (.pair (.pair (.pair (.pair (.row 5824 3264 7240 9464) (.row 5856 3328 6100 6188))
        (.pair (.row 5901 3934 5068 6734) (.row 5904 3936 5364 5460)))
      (.pair (.pair (.row 5920 3400 5920 6360) (.row 5936 2368 8904 9928))
        (.pair (.row 5950 5110 5950 10360) (.row 5960 4172 5440 8268))))
    (.pair (.pair (.pair (.row 5978 3626 6554 9028) (.row 6032 3874 8480 11774))
        (.pair (.row 6052 3444 6052 7592) (.row 6068 3874 5576 7770)))
      (.pair (.pair (.row 6100 4695 4760 5185) (.row 6104 4046 5110 6104))
        (.pair (.row 6120 3060 6780 7800) (.row 6148 4384 4732 6148)))))

private def strictStage4Block12 : Rows :=
  (.pair (.pair (.pair (.pair (.row 6168 4082 5110 6168) (.row 6188 4046 5250 5936))
        (.pair (.row 6250 1950 17000 18550) (.row 6290 3288 6554 6734)))
      (.pair (.pair (.row 6300 3150 6734 7616) (.row 6304 3900 5476 6304))
        (.pair (.row 6344 4384 4872 6344) (.row 6500 4250 5250 7400))))
    (.pair (.pair (.pair (.row 6554 4403 5307 5650) (.row 6576 4432 5432 5480))
        (.pair (.row 6596 5044 6936 11300) (.row 6630 4420 5540 8400)))
      (.pair (.pair (.row 6728 4640 4872 6728) (.row 6734 3738 6104 6734))
        (.pair (.row 6748 5044 8900 13496) (.row 6790 6790 13650 20300)))))

private def strictStage4Block13 : Rows :=
  (.pair (.pair (.pair (.pair (.row 6832 3500 6748 6832) (.row 6868 2828 8268 8296))
        (.pair (.row 6888 3808 6104 6888) (.row 6970 4640 5050 6970)))
      (.pair (.pair (.row 7000 7000 9140 15860) (.row 7072 3536 6832 7104))
        (.pair (.row 7076 3900 6104 7076) (.row 7104 4632 5432 5920))))
    (.pair (.pair (.pair (.row 7140 4384 5476 7140) (.row 7178 2650 9184 9894))
        (.pair (.row 7200 4760 5480 5760) (.row 7208 4160 6068 8268)))
      (.pair (.pair (.row 7225 3145 7735 8160) (.row 7250 3900 6250 7250))
        (.pair (.row 7252 4172 6188 6216) (.row 7280 3500 7140 7280)))))

private def strictStage4Block14 : Rows :=
  (.pair (.pair (.pair (.pair (.row 7298 2652 12656 14596) (.row 7320 3816 9184 12200))
        (.pair (.row 7350 4046 6104 7350) (.row 7400 3700 6780 7280)))
      (.pair (.pair (.row 7442 4148 6100 6832) (.row 7446 4964 5936 9540))
        (.pair (.row 7456 4088 9320 12688) (.row 7462 2716 11900 13776))))
    (.pair (.pair (.pair (.row 7476 4984 6734 10710) (.row 7500 4550 5550 7400))
        (.pair (.row 7514 3842 6630 7208) (.row 7540 4148 6148 7800)))
      (.pair (.pair (.row 7566 3978 18818 22600) (.row 7616 3808 6832 8400))
        (.pair (.row 7632 3816 6888 7104) (.row 7672 3757 7888 10275)))))

private def strictStage4Block15 : Rows :=
  (.pair (.pair (.pair (.pair (.row 7720 5824 6596 11580) (.row 7735 9590 11900 21350))
        (.pair (.row 7800 4820 5440 7380) (.row 7844 5124 6148 9928)))
      (.pair (.pair (.row 7878 3636 10864 13780) (.row 7888 4144 13192 16936))
        (.pair (.row 7930 2146 13664 14690) (.row 7954 5110 5304 7954))))
    (.pair (.pair (.pair (.row 8036 4018 6734 7616) (.row 8080 3400 16968 20032))
        (.pair (.row 8092 3808 7140 8092) (.row 8112 3848 7488 9464)))
      (.pair (.pair (.row 8120 3944 7000 8544) (.row 8148 5044 14112 18868))
        (.pair (.row 8160 5200 5440 8400) (.row 8164 5388 8164 12824)))))

private def strictStage4Block16 : Rows :=
  (.pair (.pair (.pair (.pair (.row 8190 2598 10710 11388) (.row 8200 3860 7140 8200))
        (.pair (.row 8268 3700 10504 13356) (.row 8281 4550 6188 7098)))
      (.pair (.pair (.row 8288 4984 6216 9520) (.row 8330 3808 7462 7770))
        (.pair (.row 8352 4176 6780 7476) (.row 8364 3052 9248 10004))))
    (.pair (.pair (.pair (.row 8480 4760 6032 7208) (.row 8484 2828 11872 13580))
        (.pair (.row 8528 8484 8900 17056) (.row 8540 5124 6230 9646)))
      (.pair (.pair (.row 8700 5220 5920 6500) (.row 8736 5712 5824 5936))
        (.pair (.row 8750 3500 8400 9100) (.row 8768 3836 13952 17284)))))

private def strictStage4Block17 : Rows :=
  (.pair (.pair (.pair (.pair (.row 8840 4930 6032 7602) (.row 8880 4760 10680 14800))
        (.pair (.row 8900 1780 16820 17000) (.row 8904 5250 5936 6734)))
      (.pair (.pair (.row 8925 3710 8190 9520) (.row 9010 5000 6554 9646))
        (.pair (.row 9040 5050 6250 9040) (.row 9150 4160 7625 7735))))
    (.pair (.pair (.pair (.row 9184 4732 6748 9184) (.row 9250 5110 6360 9250))
        (.pair (.row 9256 4984 6456 7072) (.row 9264 3712 9412 11580)))
      (.pair (.pair (.row 9265 1853 19500 20503) (.row 9275 2960 11130 12410))
        (.pair (.row 9345 6230 6790 11900) (.row 9360 3816 8296 9520)))))

private def strictStage4Block18 : Rows :=
  (.pair (.pair (.pair (.pair (.row 9412 6104 9412 14892) (.row 9472 4384 7456 9472))
        (.pair (.row 9492 4844 11300 15496) (.row 9520 4760 7000 7280)))
      (.pair (.pair (.row 9540 3900 9540 12000) (.row 9620 3504 9250 9646))
        (.pair (.row 9646 11872 17850 29638) (.row 9744 2562 12824 13286))))
    (.pair (.pair (.pair (.row 9750 4550 7250 9000) (.row 9797 5044 14746 19398))
        (.pair (.row 9810 4152 8730 11118) (.row 9894 8738 10250 18648)))
      (.pair (.pair (.row 9898 4732 9898 13650) (.row 9928 4964 6728 8164))
        (.pair (.row 10016 6596 9100 15024) (.row 10045 4550 7420 8610)))))

private def strictStage4Block19 : Rows :=
  (.pair (.pair (.pair (.pair (.row 10080 5124 6720 9156) (.row 10088 4628 7400 8148))
        (.pair (.row 10136 4498 7602 8480) (.row 10150 5110 7140 10150)))
      (.pair (.pair (.row 10176 5476 6748 10176) (.row 10192 4200 8176 9464))
        (.pair (.row 10220 10220 10360 20300) (.row 10275 5540 6790 6850))))
    (.pair (.pair (.pair (.row 10302 5050 7008 7738) (.row 10360 11900 15600 27380))
        (.pair (.row 10496 6104 6360 10496) (.row 10504 5656 6304 9048)))
      (.pair (.pair (.row 10608 5304 6728 8768) (.row 10634 5232 6868 8180))
        (.pair (.row 10680 4640 8200 10680) (.row 10730 2550 14560 15370)))))

private def strictStage4Block20 : Rows :=
  (.pair (.pair (.pair (.pair (.row 10804 4820 7592 9492) (.row 10812 4732 8200 10812))
        (.pair (.row 10880 4080 9040 10400) (.row 10900 2740 15820 17440)))
      (.pair (.pair (.row 10952 3108 13172 14800) (.row 11130 7735 9275 16380))
        (.pair (.row 11136 3712 10400 11872) (.row 11200 4480 8400 9520))))
    (.pair (.pair (.pair (.row 11236 5512 7420 10812) (.row 11300 2260 16820 17080))
        (.pair (.row 11312 5824 16968 22456) (.row 11322 6068 6868 10864)))
      (.pair (.pair (.row 11388 4384 11388 14596) (.row 11600 4880 8120 10200))
        (.pair (.row 11645 7922 10960 18382) (.row 11760 5684 7000 8484)))))

private def strictStage4Block21 : Rows :=
  (.pair (.pair (.pair (.pair (.row 11764 4616 8996 11300) (.row 11872 4964 8036 9472))
        (.pair (.row 11900 5740 7140 8120) (.row 12000 4520 9000 9520)))
      (.pair (.pair (.row 12180 5684 7684 7800) (.row 12200 4440 9320 9760))
        (.pair (.row 12208 6360 7592 12208) (.row 12246 8164 9156 16592))))
    (.pair (.pair (.pair (.row 12376 6188 6888 10220) (.row 12410 6554 8160 13286))
        (.pair (.row 12460 6230 6734 9464) (.row 12500 4250 10000 10250)))
      (.pair (.pair (.row 12625 4250 21210 25040) (.row 12675 5460 8125 10985))
        (.pair (.row 12720 5540 8480 11900) (.row 12726 5328 8484 11388)))))

private def strictStage4Block22 : Rows :=
  (.pair (.pair (.pair (.pair (.row 12810 4808 9010 10682) (.row 12824 5476 9140 12824))
        (.pair (.row 13125 6475 6825 9100) (.row 13195 5740 7770 10150)))
      (.pair (.pair (.row 13286 6540 7124 8176) (.row 13350 6060 7735 11125))
        (.pair (.row 13356 3500 12824 13356) (.row 13440 5824 8176 8400))))
    (.pair (.pair (.pair (.row 13447 3367 13447 13650) (.row 13496 5901 9275 13496))
        (.pair (.row 13580 9412 19500 28712) (.row 13650 7140 7280 7420)))
      (.pair (.pair (.row 13710 5050 13710 17800) (.row 14112 4200 14112 16968))
        (.pair (.row 14196 6734 7098 9464) (.row 14416 4616 11024 13192)))))

private def strictStage4Block23 : Rows :=
  (.pair (.pair (.pair (.pair (.row 14504 5180 9492 10192) (.row 14560 6188 8148 8960))
        (.pair (.row 14892 4964 10080 11236) (.row 14952 12460 16132 28368)))
      (.pair (.pair (.row 15132 3900 13172 13192) (.row 15370 5110 12000 15370))
        (.pair (.row 15496 2384 21900 22204) (.row 15600 5540 9540 10400))))
    (.pair (.pair (.pair (.row 15650 8245 11375 18780) (.row 16250 6100 9100 10000))
        (.pair (.row 16380 6516 8484 10200) (.row 16400 4172 16672 19500)))
      (.pair (.pair (.row 16660 5684 11480 15204) (.row 16688 4732 16688 20300))
        (.pair (.row 17080 5110 13650 17080) (.row 17400 7000 9320 13920)))))

private def strictStage4Block24 : Rows :=
  (.pair (.pair (.pair (.pair (.row 17690 2847 23872 25375) (.row 17800 5340 11300 11840))
        (.pair (.row 17850 6230 10710 14560) (.row 18292 2756 22596 23200)))
      (.pair (.pair (.row 18868 3552 18868 20300) (.row 19500 3900 16820 17080))
        (.pair (.row 20272 6100 15204 19856) (.row 20300 5740 12180 14560))))
    (.pair (.pair (.pair (.row 21509 6351 19240 24649) (.row 22750 6250 17800 22750))
        (.pair (.row 23800 10220 11900 20720) (.row 24600 5740 16020 19240)))
      (.pair (.pair (.row 25000 9100 10000 15900) (.row 25228 6104 13980 14596))
        (.pair (.row 26299 9282 9758 11900) (.row 26992 10088 17800 26992)))))

private def strictStage4Block25 : Rows :=
  (.pair (.pair (.row 27328 7000 13496 13664)
      (.pair (.row 27380 5550 19240 22570) (.row 27420 13710 18550 31720)))
    (.pair (.pair (.row 27608 7616 14924 20300) (.row 27825 9100 11130 16870))
      (.pair (.row 28712 14596 14892 28712) (.row 29600 7400 13560 14560))))

private def strictStage4Table : Rows :=
  (.pair (.pair (.pair (.pair strictStage4Block0
          (.pair strictStage4Block1 strictStage4Block2))
        (.pair strictStage4Block3
          (.pair strictStage4Block4 strictStage4Block5)))
      (.pair (.pair strictStage4Block6
          (.pair strictStage4Block7 strictStage4Block8))
        (.pair (.pair strictStage4Block9 strictStage4Block10)
          (.pair strictStage4Block11 strictStage4Block12))))
    (.pair (.pair (.pair strictStage4Block13
          (.pair strictStage4Block14 strictStage4Block15))
        (.pair strictStage4Block16
          (.pair strictStage4Block17 strictStage4Block18)))
      (.pair (.pair strictStage4Block19
          (.pair strictStage4Block20 strictStage4Block21))
        (.pair (.pair strictStage4Block22 strictStage4Block23)
          (.pair strictStage4Block24 strictStage4Block25)))))

private theorem strictStage4_checked : strictStage4Table.distinct strictStage3Mask 40000 1680 = true := by
  decide +kernel

private def strictStage4Mask : ℕ := strictStage4Table.mask

private theorem strictStage4_supplied : StrictRealised 7897 126522021669120000000 strictStage4Mask :=
  strictStage3_supplied.next (by decide) strictStage4_checked

private def strictStage5Block0 : Rows :=
  (.pair (.pair (.pair (.pair (.row 904 1696 2146 3390) (.row 1192 1272 5960 7072))
        (.pair (.row 1300 2120 2260 2380) (.row 1312 1968 2368 3536)))
      (.pair (.pair (.row 1369 1369 3367 3552) (.row 1490 2125 2384 2941))
        (.pair (.row 1500 1500 5050 6250) (.row 1616 2828 3372 5920))))
    (.pair (.pair (.pair (.row 1682 1972 3248 4524) (.row 1700 1740 3700 4760))
        (.pair (.row 1708 3416 5180 8484) (.row 1740 2000 2925 3485)))
      (.pair (.pair (.row 1764 3444 4200 7476) (.row 1820 2100 3640 5180))
        (.pair (.row 1850 1850 3390 3640) (.row 1950 2870 3000 5330)))))

private def strictStage5Block1 : Rows :=
  (.pair (.pair (.pair (.pair (.row 2000 2600 2800 3000) (.row 2037 2037 3367 4046))
        (.pair (.row 2100 1820 4200 5180) (.row 2180 2180 3552 4732)))
      (.pair (.pair (.row 2192 4800 21509 26299) (.row 2196 3744 5124 8700))
        (.pair (.row 2240 2704 2784 3920) (.row 2260 2600 3050 3390))))
    (.pair (.pair (.pair (.row 2296 2492 3248 3444) (.row 2320 1700 4640 5180))
        (.pair (.row 2368 2384 3536 3552) (.row 2378 1680 4756 5044)))
      (.pair (.pair (.row 2380 2380 3500 3640) (.row 2440 2562 3298 4640))
        (.pair (.row 2460 1740 4756 4984) (.row 2525 2652 5050 7298)))))

private def strictStage5Block2 : Rows :=
  (.pair (.pair (.pair (.pair (.row 2535 2535 3367 4082) (.row 2600 2260 3900 4760))
        (.pair (.row 2716 2716 3416 4732) (.row 2720 4264 7000 11136)))
      (.pair (.pair (.row 2756 2650 3504 4234) (.row 2788 2100 5044 6304))
        (.pair (.row 2800 1680 7000 8120) (.row 2856 2492 4284 5824))))
    (.pair (.pair (.pair (.row 2870 2870 3416 4046) (.row 2900 2440 4060 5100))
        (.pair (.row 2912 2912 3416 4872) (.row 2952 2316 4284 4920)))
      (.pair (.pair (.row 2960 2960 3500 3900) (.row 2989 2562 6188 8330))
        (.pair (.row 3000 3000 5600 8200) (.row 3016 2180 4732 5568)))))

private def strictStage5Block3 : Rows :=
  (.pair (.pair (.pair (.pair (.row 3050 2260 4575 5365) (.row 3052 3180 3796 6104))
        (.pair (.row 3108 4284 5180 9184) (.row 3145 2226 4810 4964)))
      (.pair (.pair (.row 3180 2756 3936 5180) (.row 3248 2380 4756 5856))
        (.pair (.row 3298 3298 3500 4082) (.row 3360 2912 4088 4200))))
    (.pair (.pair (.pair (.row 3364 2146 5278 5568) (.row 3367 1369 8281 8480))
        (.pair (.row 3390 2260 5068 5328) (.row 3392 3248 3536 5088)))
      (.pair (.pair (.row 3400 3640 5000 8160) (.row 3416 3232 4088 6344))
        (.pair (.row 3444 1440 8036 8164) (.row 3500 3710 5460 8750)))))

private def strictStage5Block4 : Rows :=
  (.pair (.pair (.pair (.pair (.row 3536 3050 3934 5304) (.row 3552 2368 5068 5364))
        (.pair (.row 3560 5032 10016 14952) (.row 3640 2535 5600 7225)))
      (.pair (.pair (.row 3700 2624 4810 5066) (.row 3712 2784 4520 4984))
        (.pair (.row 3796 3500 3796 4384) (.row 3808 4088 4760 8288))))
    (.pair (.pair (.pair (.row 3816 3416 3816 4640) (.row 3900 1950 6970 7720))
        (.pair (.row 3920 3640 3920 4200) (.row 3934 3364 3934 5050)))
      (.pair (.pair (.row 3936 2260 5904 6596) (.row 4000 2000 7000 7800))
        (.pair (.row 4032 2352 5856 5904) (.row 4046 1950 7298 8092)))))

private def strictStage5Block5 : Rows :=
  (.pair (.pair (.pair (.pair (.row 4060 3808 4060 6748) (.row 4082 1776 8164 8900))
        (.pair (.row 4088 3444 4088 4732) (.row 4148 4148 4732 8200)))
      (.pair (.pair (.row 4200 3232 5432 7800) (.row 4234 3900 4046 4234))
        (.pair (.row 4240 1700 8480 8900) (.row 4292 3108 4964 6728))))
    (.pair (.pair (.pair (.row 4368 3640 4032 5432) (.row 4384 2366 7298 8768))
        (.pair (.row 4394 2366 6500 7514) (.row 4420 2366 6290 6576)))
      (.pair (.pair (.row 4452 3640 4452 6748) (.row 4480 3416 4480 6104))
        (.pair (.row 4505 3640 4505 4575) (.row 4575 4570 5180 9150)))))

private def strictStage5Block6 : Rows :=
  (.pair (.pair (.pair (.pair (.row 4632 2738 7298 9264) (.row 4640 2000 7800 8120))
        (.pair (.row 4680 3936 4056 6120) (.row 4695 3485 4695 5050)))
      (.pair (.pair (.row 4732 2366 6734 7280) (.row 4756 3364 4984 5100))
        (.pair (.row 4760 3640 4452 6188) (.row 4768 2496 14416 16688))))
    (.pair (.pair (.pair (.row 4800 3640 4440 5920) (.row 4872 3500 4872 6748))
        (.pair (.row 4880 4080 5300 8540) (.row 4920 3700 4624 5124)))
      (.pair (.pair (.row 4930 3390 4930 5600) (.row 4964 3050 5824 7446))
        (.pair (.row 4984 2492 10220 12208) (.row 5000 2100 8200 8900)))))

private def strictStage5Block7 : Rows :=
  (.pair (.pair (.pair (.pair (.row 5032 5032 5600 10088) (.row 5040 4200 4632 7632))
        (.pair (.row 5044 2716 6304 6500) (.row 5050 3710 9265 12625)))
      (.pair (.pair (.row 5068 3367 5068 5901) (.row 5100 2380 7500 8480))
        (.pair (.row 5110 7250 7446 14504) (.row 5124 3808 4732 5124))))
    (.pair (.pair (.pair (.row 5166 3444 5100 6576) (.row 5180 3900 4640 5180))
        (.pair (.row 5185 3500 5650 7930) (.row 5220 3936 4524 5460)))
      (.pair (.pair (.row 5248 3936 4736 7072) (.row 5250 3640 5110 5250))
        (.pair (.row 5278 2716 9744 11900) (.row 5300 3180 5740 5920)))))

private def strictStage5Block8 : Rows :=
  (.pair (.pair (.pair (.pair (.row 5304 3500 5304 5476) (.row 5328 4284 5484 8880))
        (.pair (.row 5340 3796 4984 5220) (.row 5365 1950 9250 9520)))
      (.pair (.pair (.row 5408 3536 5824 8112) (.row 5432 3104 8120 10504))
        (.pair (.row 5440 3700 5068 5568) (.row 5460 4088 4732 5180))))
    (.pair (.pair (.pair (.row 5476 2738 6734 7104) (.row 5512 4100 4524 5936))
        (.pair (.row 5600 4160 8080 11760) (.row 5668 2516 9256 10900)))
      (.pair (.pair (.row 5684 3416 5684 7140) (.row 5740 4056 4756 6188))
        (.pair (.row 5772 5460 6052 10952) (.row 5790 5950 7720 13350)))))

private def strictStage5Block9 : Rows :=
  (.pair (.pair (.pair (.pair (.row 5820 5066 7566 12200) (.row 5824 5432 5800 10608))
        (.pair (.row 5856 3328 6100 6188) (.row 5901 3934 5068 6734)))
      (.pair (.pair (.row 5904 3936 5364 5460) (.row 5920 4264 4736 5800))
        (.pair (.row 5936 2368 8904 9928) (.row 5950 5110 5950 10360))))
    (.pair (.pair (.pair (.row 5960 5960 12000 17800) (.row 6032 3900 7076 10136))
        (.pair (.row 6090 4060 5124 5936) (.row 6100 4695 4760 5185)))
      (.pair (.pair (.row 6104 4046 5110 6104) (.row 6120 4380 4800 7140))
        (.pair (.row 6148 4384 4732 6148) (.row 6188 4046 5250 5936)))))

private def strictStage5Block10 : Rows :=
  (.pair (.pair (.pair (.pair (.row 6205 2190 10730 11900) (.row 6250 2500 8750 9750))
        (.pair (.row 6290 4200 5050 6290) (.row 6300 3360 6300 7140)))
      (.pair (.pair (.row 6304 3900 5476 6304) (.row 6344 4384 4872 6344))
        (.pair (.row 6360 4160 5300 7500) (.row 6375 4080 5330 7250))))
    (.pair (.pair (.pair (.row 6438 2146 12246 13580) (.row 6496 4520 4872 7072))
        (.pair (.row 6500 4250 5250 7400) (.row 6528 4872 5000 5248)))
      (.pair (.pair (.row 6560 2712 8200 8288) (.row 6734 4046 5600 6734))
        (.pair (.row 6748 5044 8900 13496) (.row 6790 6790 13650 20300)))))

private def strictStage5Block11 : Rows :=
  (.pair (.pair (.pair (.pair (.row 6800 4440 5440 5800) (.row 6832 3500 6748 6832))
        (.pair (.row 6902 3808 7462 10150) (.row 6936 3808 6120 7208)))
      (.pair (.pair (.row 6960 4736 4964 6500) (.row 6970 4640 5050 6970))
        (.pair (.row 7000 4200 5600 7000) (.row 7076 3900 6104 7076))))
    (.pair (.pair (.pair (.row 7140 4384 5476 7140) (.row 7200 3940 7000 9540))
        (.pair (.row 7208 4160 6068 8268) (.row 7225 3485 7140 7225)))
      (.pair (.pair (.row 7250 3900 6250 7250) (.row 7252 3640 6748 7252))
        (.pair (.row 7280 3500 7140 7280) (.row 7298 4872 5050 7298)))))

private def strictStage5Block12 : Rows :=
  (.pair (.pair (.pair (.pair (.row 7308 4122 5978 7540) (.row 7350 4046 6104 7350))
        (.pair (.row 7400 3700 8092 10608) (.row 7420 3710 6734 7476)))
      (.pair (.pair (.row 7442 4148 6100 6832) (.row 7446 4964 5936 9540))
        (.pair (.row 7540 4148 6148 7800) (.row 7592 2260 11312 11388))))
    (.pair (.pair (.pair (.row 7602 10136 12726 22750) (.row 7632 4872 5304 7632))
        (.pair (.row 7650 3900 7140 9360) (.row 7672 3757 7888 10275)))
      (.pair (.pair (.row 7720 3485 7720 9275) (.row 7800 3900 7720 10220))
        (.pair (.row 7844 5124 6148 9928) (.row 8000 4800 5960 8840)))))

private def strictStage5Block13 : Rows :=
  (.pair (.pair (.pair (.pair (.row 8036 4018 6734 7616) (.row 8092 3808 7140 8092))
        (.pair (.row 8120 2492 11312 12180) (.row 8148 5044 14112 18868)))
      (.pair (.pair (.row 8200 4920 5920 8840) (.row 8268 3700 10504 13356))
        (.pair (.row 8281 3367 8281 8736) (.row 8296 4672 6100 6868))))
    (.pair (.pair (.pair (.row 8364 5516 7200 11764) (.row 8400 5180 5460 7280))
        (.pair (.row 8468 4234 6734 7720) (.row 8480 4760 6032 7208)))
      (.pair (.pair (.row 8484 2828 11872 13580) (.row 8500 4250 7000 9150))
        (.pair (.row 8584 4844 5960 7844) (.row 8608 7672 10900 18292)))))

private def strictStage5Block14 : Rows :=
  (.pair (.pair (.pair (.pair (.row 8736 5712 5824 5936) (.row 8788 4420 10504 14196))
        (.pair (.row 8840 4420 12500 16400) (.row 8900 5340 5960 6500)))
      (.pair (.pair (.row 8904 5250 5936 6734) (.row 8925 3710 8190 9520))
        (.pair (.row 8960 3248 11312 13440) (.row 9010 5000 6554 9646))))
    (.pair (.pair (.pair (.row 9040 5050 6250 9040) (.row 9048 4984 6100 7844))
        (.pair (.row 9100 5460 5740 7000) (.row 9184 4732 6748 9184)))
      (.pair (.pair (.row 9248 5440 5712 7888) (.row 9250 5330 5920 7250))
        (.pair (.row 9252 6168 9540 15132) (.row 9275 2960 11130 12410)))))

private def strictStage5Block15 : Rows :=
  (.pair (.pair (.pair (.pair (.row 9280 5248 6032 7280) (.row 9312 2328 25000 26992))
        (.pair (.row 9360 4380 7200 8700) (.row 9409 5044 6790 9894)))
      (.pair (.pair (.row 9412 6104 9412 14892) (.row 9425 3000 11645 13195))
        (.pair (.row 9464 3757 10192 12675) (.row 9472 4384 7456 9472))))
    (.pair (.pair (.pair (.row 9492 4844 11300 15496) (.row 9520 4760 7000 7280))
        (.pair (.row 9540 3900 9540 12000) (.row 9744 2562 12824 13286)))
      (.pair (.pair (.row 9750 5600 6250 9750) (.row 9760 4148 8148 8200))
        (.pair (.row 9860 5100 6500 8120) (.row 9898 4732 9898 13650)))))

private def strictStage5Block16 : Rows :=
  (.pair (.pair (.pair (.pair (.row 9928 4964 6728 8164) (.row 10000 5600 6100 7500))
        (.pair (.row 10004 5300 6344 8364) (.row 10045 3640 9275 10045)))
      (.pair (.pair (.row 10080 6120 11760 17400) (.row 10100 4205 8080 8925))
        (.pair (.row 10136 5180 20272 25228) (.row 10140 5278 6500 7878))))
    (.pair (.pair (.pair (.row 10176 5476 6748 10176) (.row 10192 5096 6888 7616))
        (.pair (.row 10200 5920 6120 7000) (.row 10248 2328 27608 29600)))
      (.pair (.pair (.row 10332 4662 7462 8540) (.row 10360 11900 15600 27380))
        (.pair (.row 10485 3495 24600 27825) (.row 10500 6300 7000 11900)))))

private def strictStage5Block17 : Rows :=
  (.pair (.pair (.pair (.pair (.row 10556 5460 6554 7954) (.row 10608 5304 6728 8768))
        (.pair (.row 10658 3504 10220 10804) (.row 10660 4420 8200 8700)))
      (.pair (.pair (.row 10680 4640 8200 10680) (.row 10812 4732 8200 10812))
        (.pair (.row 10816 5824 6344 7800) (.row 10920 4100 9620 11760))))
    (.pair (.pair (.pair (.row 10950 4672 9797 13125) (.row 10980 5100 7320 9540))
        (.pair (.row 11050 5650 6630 8120) (.row 11100 5790 6790 7400)))
      (.pair (.pair (.row 11102 5516 6832 8148) (.row 11130 7735 9275 16380))
        (.pair (.row 11136 5600 7456 11136) (.row 11200 3640 10360 11200)))))

private def strictStage5Block18 : Rows :=
  (.pair (.pair (.pair (.pair (.row 11236 5300 7208 8268) (.row 11820 3940 23800 27420))
        (.pair (.row 11834 5856 7178 10634) (.row 11840 5920 7000 7800)))
      (.pair (.pair (.row 11872 4964 8036 9472) (.row 11890 2600 15370 15650))
        (.pair (.row 11895 5790 7930 11900) (.row 11900 5740 7140 8120))))
    (.pair (.pair (.pair (.row 11956 5124 12376 16660) (.row 11972 6068 7072 10804))
        (.pair (.row 12000 6500 7200 11900) (.row 12138 5950 7072 10302)))
      (.pair (.pair (.row 12376 6188 6888 10220) (.row 12410 6554 8160 13286))
        (.pair (.row 12460 4524 9256 10220) (.row 12688 6344 7104 10952)))))

private def strictStage5Block19 : Rows :=
  (.pair (.pair (.pair (.pair (.row 12720 5540 8480 11900) (.row 12740 5278 8120 9898))
        (.pair (.row 12750 5300 8190 9010) (.row 13192 6596 7000 8164)))
      (.pair (.pair (.row 13250 5950 7540 9010) (.row 13260 6500 7140 8200))
        (.pair (.row 13468 6188 8288 12460) (.row 13496 5901 9275 13496))))
    (.pair (.pair (.pair (.row 13580 9412 19500 28712) (.row 13650 5110 10360 13650))
        (.pair (.row 13710 5050 13710 17800) (.row 13725 4810 12810 16400)))
      (.pair (.pair (.row 14000 7000 7720 12720) (.row 14504 5180 9492 10192))
        (.pair (.row 14640 11322 16250 27328) (.row 14800 5960 8840 8880)))))

private def strictStage5Block20 : Rows :=
  (.pair (.pair (.pair (.pair (.row 14892 4964 10080 11236) (.row 15096 5032 11236 14196))
        (.pair (.row 15370 5110 12000 15370) (.row 15860 7208 7442 9750)))
      (.pair (.pair (.row 16400 5740 9620 10880) (.row 16688 4732 16688 20300))
        (.pair (.row 16820 7540 8120 8700) (.row 16900 7280 7930 9750))))
    (.pair (.pair (.pair (.row 16968 5068 11312 11900) (.row 17080 5110 13650 17080))
        (.pair (.row 17680 7000 8840 12720) (.row 18020 7280 9010 9150)))
      (.pair (.pair (.row 18868 3552 18868 20300) (.row 20160 8112 8352 11760))
        (.pair (.row 20300 5740 12180 14560) (.row 20706 7672 9345 13447)))))

private def strictStage5Block21 : Rows :=
  (.pair (.pair (.row 23680 8528 9472 11600) (.row 25584 9646 9810 10496))
    (.pair (.row 27450 6630 14560 17690) (.row 29750 7000 17850 22750)))

private def strictStage5Table : Rows :=
  (.pair (.pair (.pair (.pair strictStage5Block0 strictStage5Block1)
        (.pair strictStage5Block2
          (.pair strictStage5Block3 strictStage5Block4)))
      (.pair (.pair strictStage5Block5
          (.pair strictStage5Block6 strictStage5Block7))
        (.pair strictStage5Block8
          (.pair strictStage5Block9 strictStage5Block10))))
    (.pair (.pair (.pair strictStage5Block11 strictStage5Block12)
        (.pair strictStage5Block13
          (.pair strictStage5Block14 strictStage5Block15)))
      (.pair (.pair strictStage5Block16
          (.pair strictStage5Block17 strictStage5Block18))
        (.pair strictStage5Block19
          (.pair strictStage5Block20 strictStage5Block21)))))

private theorem strictStage5_checked : strictStage5Table.distinct strictStage4Mask 40000 1680 = true := by
  decide +kernel

private def strictStage5Mask : ℕ := strictStage5Table.mask

private theorem strictStage5_supplied : StrictRealised 7897 26893140904965334995679444992000000000000000 strictStage5Mask :=
  strictStage4_supplied.next (by decide) strictStage5_checked

private def strictStage6Block0 : Rows :=
  (.pair (.pair (.pair (.pair (.row 745 1490 1682 2192) (.row 1060 1300 3180 4000))
        (.pair (.row 1120 1708 2240 3052) (.row 1220 1700 2440 3180)))
      (.pair (.pair (.row 1300 1820 2460 2720) (.row 1369 1369 3367 3552))
        (.pair (.row 1500 1500 3400 3500) (.row 1600 2240 2440 3000))))
    (.pair (.pair (.pair (.row 1624 1820 3052 3248) (.row 1632 904 6120 6304))
        (.pair (.row 1696 904 6304 6360) (.row 1750 2100 2800 3500)))
      (.pair (.pair (.row 1776 3392 7592 10920) (.row 1780 3560 5044 8484))
        (.pair (.row 1820 2100 3640 5180) (.row 1850 1850 3390 3640)))))

private def strictStage6Block1 : Rows :=
  (.pair (.pair (.pair (.pair (.row 1856 1708 3712 3796) (.row 1904 2296 2856 3248))
        (.pair (.row 1924 1850 3536 4234) (.row 1930 2912 3298 5790)))
      (.pair (.pair (.row 1968 1312 5068 5100) (.row 2037 2037 3367 4046))
        (.pair (.row 2040 2600 2720 4200) (.row 2050 2460 2960 4420))))
    (.pair (.pair (.pair (.row 2100 1820 4200 5180) (.row 2180 2180 3552 4732))
        (.pair (.row 2184 2952 3808 6344) (.row 2260 2600 3050 3390)))
      (.pair (.pair (.row 2380 2380 3500 3640) (.row 2436 1764 4640 4964))
        (.pair (.row 2450 2380 3500 3920) (.row 2460 1740 4756 4984)))))

private def strictStage6Block2 : Rows :=
  (.pair (.pair (.pair (.pair (.row 2500 2600 3500 5100) (.row 2600 2440 3640 4000))
        (.pair (.row 2716 2716 3416 4732) (.row 2730 2180 5040 6500)))
      (.pair (.pair (.row 2738 2960 3108 4292) (.row 2788 2100 5044 6304))
        (.pair (.row 2800 1820 5180 5600) (.row 2900 2440 4060 5100))))
    (.pair (.pair (.pair (.row 2912 2912 3416 4872) (.row 2925 1950 5790 6960))
        (.pair (.row 2952 2952 4082 6250) (.row 2960 2960 3500 3900)))
      (.pair (.pair (.row 3016 3016 4046 6250) (.row 3050 2260 4575 5365))
        (.pair (.row 3052 3180 3796 6104) (.row 3108 6734 14000 20706)))))

private def strictStage6Block3 : Rows :=
  (.pair (.pair (.pair (.pair (.row 3120 2460 4420 5600) (.row 3180 2756 3936 5180))
        (.pair (.row 3248 2380 4756 5856) (.row 3280 2600 4240 4920)))
      (.pair (.pair (.row 3298 3298 3500 4082) (.row 3332 2100 5432 6188))
        (.pair (.row 3360 2912 4088 4200) (.row 3364 2378 4872 4930))))
    (.pair (.pair (.pair (.row 3367 1369 8281 8480) (.row 3380 2600 4420 5460))
        (.pair (.row 3390 2260 5068 5328) (.row 3392 7208 7672 14800)))
      (.pair (.pair (.row 3400 3390 3400 5110) (.row 3416 1708 7280 8092))
        (.pair (.row 3480 4240 5220 9100) (.row 3500 3500 7140 10360)))))

private def strictStage6Block4 : Rows :=
  (.pair (.pair (.pair (.pair (.row 3536 3050 3934 5304) (.row 3552 3248 5328 8000))
        (.pair (.row 3570 2800 5180 7140) (.row 3640 2535 5600 7225)))
      (.pair (.pair (.row 3700 3145 4000 4695) (.row 3796 3500 3796 4384))
        (.pair (.row 3848 3016 4292 5124) (.row 3874 1192 10950 11102))))
    (.pair (.pair (.pair (.row 3885 2989 4505 4756) (.row 3900 1950 6970 7720))
        (.pair (.row 3934 3364 3934 5050) (.row 4000 3640 4000 6360)))
      (.pair (.pair (.row 4046 1950 7298 8092) (.row 4056 2912 4680 5512))
        (.pair (.row 4060 3808 4060 6748) (.row 4160 3400 4200 5920)))))

private def strictStage6Block5 : Rows :=
  (.pair (.pair (.pair (.pair (.row 4200 3500 4060 5040) (.row 4234 3900 4046 4234))
        (.pair (.row 4240 1700 8480 8900) (.row 4284 2856 5124 6300)))
      (.pair (.pair (.row 4292 3934 6438 9928) (.row 4368 3640 4032 5432))
        (.pair (.row 4394 4368 5044 8788) (.row 4420 2720 5460 6100))))
    (.pair (.pair (.pair (.row 4452 3640 4452 6748) (.row 4480 3416 4480 6104))
        (.pair (.row 4550 1820 9520 10500) (.row 4575 1616 10950 11834)))
      (.pair (.pair (.row 4624 3808 4148 5100) (.row 4640 2000 7800 8120))
        (.pair (.row 4732 2912 5460 6188) (.row 4760 3640 4452 6188)))))

private def strictStage6Block6 : Rows :=
  (.pair (.pair (.pair (.pair (.row 4872 3500 4872 6748) (.row 4880 3400 4880 6360))
        (.pair (.row 4896 3016 5600 6936) (.row 4900 3500 4760 5460)))
      (.pair (.pair (.row 4920 2856 6560 8296) (.row 4964 3050 5824 7446))
        (.pair (.row 5000 3400 5000 5600) (.row 5040 4200 4632 7632))))
    (.pair (.pair (.pair (.row 5044 2716 6304 6500) (.row 5050 2320 10100 11820))
        (.pair (.row 5068 3367 5068 5901) (.row 5070 3900 7280 10660)))
      (.pair (.pair (.row 5088 3816 4768 4984) (.row 5100 4000 4420 5180))
        (.pair (.row 5110 7250 7446 14504) (.row 5124 3808 4732 5124)))))

private def strictStage6Block7 : Rows :=
  (.pair (.pair (.pair (.pair (.row 5166 5166 8736 13650) (.row 5180 3900 4640 5180))
        (.pair (.row 5200 3640 4920 5440) (.row 5220 5220 7140 12000)))
      (.pair (.pair (.row 5300 4060 4420 6360) (.row 5304 3500 5304 5476))
        (.pair (.row 5328 2196 9744 11100) (.row 5365 1950 9250 9520))))
    (.pair (.pair (.pair (.row 5408 3640 5408 7592) (.row 5460 4088 4732 5180))
        (.pair (.row 5476 3700 5032 5772) (.row 5512 5512 14892 20300)))
      (.pair (.pair (.row 5600 4480 7000 10920) (.row 5668 5668 6748 12000))
        (.pair (.row 5684 3416 5684 7140) (.row 5712 3052 6300 6832)))))

private def strictStage6Block8 : Rows :=
  (.pair (.pair (.pair (.pair (.row 5790 3400 5790 6250) (.row 5800 4060 5340 8000))
        (.pair (.row 5887 3248 6090 6902) (.row 5901 3934 5068 6734)))
      (.pair (.pair (.row 5920 3400 5920 6360) (.row 5936 2368 8904 9928))
        (.pair (.row 6032 3900 7076 10136) (.row 6100 4695 4760 5185))))
    (.pair (.pair (.pair (.row 6104 4046 5110 6104) (.row 6125 3500 5950 7350))
        (.pair (.row 6188 4046 5250 5936) (.row 6205 4234 25584 29750)))
      (.pair (.pair (.row 6216 4872 5920 9928) (.row 6240 2800 8000 9360))
        (.pair (.row 6250 2000 11100 11900) (.row 6290 4200 5050 6290)))))

private def strictStage6Block9 : Rows :=
  (.pair (.pair (.pair (.pair (.row 6300 3360 6300 7140) (.row 6304 3900 5476 6304))
        (.pair (.row 6344 4384 4872 6344) (.row 6360 2525 11840 13725)))
      (.pair (.pair (.row 6496 3640 6104 6496) (.row 6500 3500 6500 8200))
        (.pair (.row 6528 4872 5000 5248) (.row 6552 4368 5124 7308))))
    (.pair (.pair (.pair (.row 6565 2525 8925 9760) (.row 6596 4292 5408 5820))
        (.pair (.row 6720 5040 5600 9520) (.row 6728 4060 6032 8468)))
      (.pair (.pair (.row 6734 4046 5600 6734) (.row 6748 5044 8900 13496))
        (.pair (.row 6760 2600 9100 10140) (.row 6784 2296 9928 10176)))))

private def strictStage6Block10 : Rows :=
  (.pair (.pair (.pair (.pair (.row 6790 6790 13650 20300) (.row 6800 3640 6360 6800))
        (.pair (.row 6832 3500 6748 6832) (.row 6936 3808 6120 7208)))
      (.pair (.pair (.row 6960 4088 6032 6120) (.row 6970 4640 5050 6970))
        (.pair (.row 7000 4200 5600 7000) (.row 7076 3900 6104 7076))))
    (.pair (.pair (.pair (.row 7098 4368 6188 9100) (.row 7104 4632 5432 5920))
        (.pair (.row 7140 4384 5476 7140) (.row 7200 4800 5040 6960)))
      (.pair (.pair (.row 7208 3392 8092 10140) (.row 7225 4760 5185 6375))
        (.pair (.row 7250 3900 6250 7250) (.row 7252 3640 6748 7252)))))

private def strictStage6Block11 : Rows :=
  (.pair (.pair (.pair (.pair (.row 7280 3500 7140 7280) (.row 7298 4872 5050 7298))
        (.pair (.row 7308 3444 7308 8736) (.row 7400 3700 8092 10608)))
      (.pair (.pair (.row 7442 4148 6100 6832) (.row 7446 4964 5936 9540))
        (.pair (.row 7488 4368 5904 6528) (.row 7500 3700 7200 9100))))
    (.pair (.pair (.pair (.row 7540 4148 6148 7800) (.row 7644 4088 6300 7252))
        (.pair (.row 7800 3000 8840 9760) (.row 7808 2788 9412 9760)))
      (.pair (.pair (.row 7888 4292 6528 8900) (.row 8000 3400 8000 8200))
        (.pair (.row 8092 3808 7140 8092) (.row 8200 4920 5920 8840)))))

private def strictStage6Block12 : Rows :=
  (.pair (.pair (.pair (.pair (.row 8281 3367 8281 8736) (.row 8296 4640 6104 8296))
        (.pair (.row 8320 3360 14800 17680) (.row 8364 3052 9248 10004)))
      (.pair (.pair (.row 8400 5166 5600 6734) (.row 8450 4420 6500 7280))
        (.pair (.row 8480 4760 6032 7208) (.row 8500 5950 8000 13250))))
    (.pair (.pair (.pair (.row 8528 2900 10608 11972) (.row 8584 3400 8584 8736))
        (.pair (.row 8736 5068 5824 7308) (.row 8760 5110 7200 11050)))
      (.pair (.pair (.row 8788 4394 6734 7800) (.row 8840 4930 6032 7602))
        (.pair (.row 8880 4760 10680 14800) (.row 8900 5340 5960 6500)))))

private def strictStage6Block13 : Rows :=
  (.pair (.pair (.pair (.pair (.row 8904 5250 5936 6734) (.row 9048 4984 6100 7844))
        (.pair (.row 9100 5460 5740 7000) (.row 9184 4732 6748 9184)))
      (.pair (.pair (.row 9248 3536 10200 12376) (.row 9275 2960 11130 12410))
        (.pair (.row 9280 5248 6032 7280) (.row 9360 3816 8296 9520))))
    (.pair (.pair (.pair (.row 9412 6104 9412 14892) (.row 9464 3640 8736 9464))
        (.pair (.row 9520 4760 7000 7280) (.row 9540 3900 9540 12000)))
      (.pair (.pair (.row 9620 4452 7592 9860) (.row 9750 5600 6250 9750))
        (.pair (.row 9760 4148 8148 8200) (.row 9792 5328 6528 6960)))))

private def strictStage6Block14 : Rows :=
  (.pair (.pair (.pair (.pair (.row 9800 3640 10500 12740) (.row 9860 5100 6500 8120))
        (.pair (.row 10000 5000 6800 7800) (.row 10004 5300 6344 8364)))
      (.pair (.pair (.row 10045 3640 9275 10045) (.row 10080 5040 9464 13496))
        (.pair (.row 10092 5278 6438 8584) (.row 10100 6360 10100 15860))))
    (.pair (.pair (.pair (.row 10140 3900 8840 9100) (.row 10150 3180 17680 20300))
        (.pair (.row 10192 4732 7252 8400) (.row 10332 5600 6748 10332)))
      (.pair (.pair (.row 10500 6300 7000 11900) (.row 10600 2870 12410 12720))
        (.pair (.row 10608 5304 9280 13496) (.row 10658 5110 10658 14892)))))

private def strictStage6Block15 : Rows :=
  (.pair (.pair (.pair (.pair (.row 10680 4640 8200 10680) (.row 10812 4732 8200 10812))
        (.pair (.row 10920 4060 9100 9520) (.row 10980 4872 10980 14892)))
      (.pair (.pair (.row 11050 5820 6500 9520) (.row 11100 5790 6790 7400))
        (.pair (.row 11102 4394 11956 15370) (.row 11200 3640 10360 11200))))
    (.pair (.pair (.pair (.row 11236 5300 7208 8268) (.row 11252 4292 8900 9312))
        (.pair (.row 11300 2260 16820 17080) (.row 11310 4452 9860 12688)))
      (.pair (.pair (.row 11403 5936 6734 7602) (.row 11492 4732 8268 8840))
        (.pair (.row 11600 4880 8120 10200) (.row 11774 4060 9744 10556)))))

private def strictStage6Block16 : Rows :=
  (.pair (.pair (.pair (.pair (.row 11840 5920 7000 7800) (.row 11872 4964 8036 9472))
        (.pair (.row 11890 5340 11900 16400) (.row 11956 8736 11956 20300)))
      (.pair (.pair (.row 11972 4872 11972 15860) (.row 12000 5300 8480 11820))
        (.pair (.row 12300 6790 8200 13710) (.row 12376 5432 7800 8608))))
    (.pair (.pair (.pair (.row 12444 5408 8092 10980) (.row 12600 4200 10080 10920))
        (.pair (.row 12688 5936 7400 8296) (.row 12740 5278 8120 9898)))
      (.pair (.pair (.row 12750 6500 6800 10500) (.row 13000 5920 7800 8120))
        (.pair (.row 13104 5460 8364 11136) (.row 13260 6500 7140 8200)))))

private def strictStage6Block17 : Rows :=
  (.pair (.pair (.pair (.pair (.row 13496 5901 9275 13496) (.row 13650 7140 7280 7420))
        (.pair (.row 13780 6100 8480 12460) (.row 13872 4760 10608 13192)))
      (.pair (.pair (.row 14000 7000 7720 12720) (.row 14045 5300 9010 11130))
        (.pair (.row 14196 4732 10920 13468) (.row 14280 2380 20160 20300))))
    (.pair (.pair (.pair (.row 14350 4060 11890 12750) (.row 14450 6800 7140 9860))
        (.pair (.row 14500 6560 7540 9100) (.row 14504 5180 9492 10192)))
      (.pair (.pair (.row 14560 6188 8148 8960) (.row 14625 6500 7650 9250))
        (.pair (.row 14840 7420 10100 16400) (.row 14892 4964 10080 11236)))))

private def strictStage6Block18 : Rows :=
  (.pair (.pair (.pair (.pair (.row 15000 5100 10000 11900) (.row 15370 5110 12000 15370))
        (.pair (.row 15470 4880 10660 11900) (.row 15834 5684 9409 10485)))
      (.pair (.pair (.row 15860 7208 7442 9750) (.row 16000 7280 8000 12720))
        (.pair (.row 16688 4732 16688 20300) (.row 16820 4640 16820 20300))))
    (.pair (.pair (.pair (.row 16854 5936 9540 11236) (.row 16900 6500 8840 10140))
        (.pair (.row 17000 5440 10660 11100) (.row 17080 5110 13650 17080)))
      (.pair (.pair (.row 17400 7280 8468 9252) (.row 17500 5600 10500 11900))
        (.pair (.row 17680 7720 8400 8840) (.row 18020 4200 15860 18020)))))

private def strictStage6Block19 : Rows :=
  (.pair (.pair (.pair (.pair (.row 18200 5460 11200 12460) (.row 18496 6800 9248 10608))
        (.pair (.row 18550 6205 10045 11840) (.row 18868 3552 18868 20300)))
      (.pair (.pair (.row 19040 7280 8904 12376) (.row 19500 7000 9860 10140))
        (.pair (.row 19516 5668 11972 14504) (.row 19604 6344 10556 13260))))
    (.pair (.pair (.pair (.row 19680 7400 9248 10248) (.row 20160 4872 16968 20160))
        (.pair (.row 20300 5950 11890 14640) (.row 20384 6832 10192 11200)))
      (.pair (.pair (.row 20496 6832 10332 13580) (.row 20800 8480 9040 9520))
        (.pair (.row 21000 7540 9360 11900) (.row 21840 7000 10920 11200)))))

private def strictStage6Block20 : Rows :=
  (.pair (.pair (.pair (.row 22048 8200 9048 11872) (.row 23660 8788 9048 12740))
      (.pair (.row 24050 9010 9750 10360)
        (.pair (.row 24240 9360 10100 16900) (.row 24276 6734 12138 13496))))
    (.pair (.pair (.row 24505 8840 9425 11895) (.row 25440 5050 23680 27450))
      (.pair (.row 25584 8200 10816 15096)
        (.pair (.row 26000 8500 10500 14800) (.row 29750 9860 10140 14000)))))

private def strictStage6Table : Rows :=
  (.pair (.pair (.pair (.pair strictStage6Block0 strictStage6Block1)
        (.pair strictStage6Block2
          (.pair strictStage6Block3 strictStage6Block4)))
      (.pair (.pair strictStage6Block5 strictStage6Block6)
        (.pair strictStage6Block7
          (.pair strictStage6Block8 strictStage6Block9))))
    (.pair (.pair (.pair strictStage6Block10 strictStage6Block11)
        (.pair strictStage6Block12
          (.pair strictStage6Block13 strictStage6Block14)))
      (.pair (.pair strictStage6Block15
          (.pair strictStage6Block16 strictStage6Block17))
        (.pair strictStage6Block18
          (.pair strictStage6Block19 strictStage6Block20)))))

private theorem strictStage6_checked : strictStage6Table.distinct strictStage5Mask 40000 1680 = true := by
  decide +kernel

private def strictStage6Mask : ℕ := strictStage6Table.mask

private theorem strictStage6_supplied : StrictRealised 7897 1215044926593657125120567216876737962557184683769618518507520000000000000000000000000000000 strictStage6Mask :=
  strictStage5_supplied.next (by decide) strictStage6_checked

/-- The initial construction reaches a common positive integer multiple of every seed value. -/
theorem scalene_7897_infinite : ¬ (ScaleneBeanstalk 7897).Finite := by
  have ready := strictStage6_supplied
  have e : strictStage6Mask = strictTable.mask := by decide +kernel
  rw [e] at ready
  exact strict_realised_infinite strict_checked (by decide) (q := 745) (by decide +kernel) (by decide) ready

theorem scalene_infinite_for_all_ge_7897 {n : ℕ} (hn : 7897 ≤ n) : ¬ (ScaleneBeanstalk n).Finite :=
  fun hf => scalene_7897_infinite (hf.subset (fun _ hx => ScaleneGrows.mono hx hn))


/-! ## Finite certificates for the successive records

Each term stores a particular length and a proof that it grows from an
explicit starting interval. The table supplies lower bounds only. It does
not rely on the external computation having found every possible triangle.
-/

private structure Attained where
  start : ℕ
  value : ℕ
  proof : Grows start value

private def sourceLength (x : ℕ) (h : 0 < x := by decide) : Attained :=
  ⟨x, x, .base h (le_refl _)⟩

private def makeLength (n k : ℕ) (a b c : Attained)
    (h : a.start ≤ n ∧ b.start ≤ n ∧ c.start ≤ n ∧ IsArea a.value b.value c.value k) :
    Attained :=
  ⟨n, k, .area (a.proof.mono h.1) (b.proof.mono h.2.1) (c.proof.mono h.2.2.1) h.2.2.2⟩

private def length0000 : Attained :=
  makeLength 5 6 (sourceLength 3) (sourceLength 4) (sourceLength 5) (by decide +kernel)
private def length0001 : Attained :=
  makeLength 5 12 (sourceLength 5) (sourceLength 5) length0000 (by decide +kernel)
private def length0002 : Attained :=
  makeLength 10 48 (sourceLength 10) (sourceLength 10) length0001 (by decide +kernel)
private def length0003 : Attained :=
  makeLength 13 30 (sourceLength 5) length0001 (sourceLength 13) (by decide +kernel)
private def length0004 : Attained :=
  makeLength 13 432 length0003 length0003 length0002 (by decide +kernel)
private def length0005 : Attained :=
  makeLength 17 60 (sourceLength 10) (sourceLength 13) (sourceLength 13) (by decide +kernel)
private def length0006 : Attained :=
  makeLength 17 36 (sourceLength 9) (sourceLength 10) (sourceLength 17) (by decide +kernel)
private def length0007 : Attained :=
  makeLength 17 864 length0006 length0002 length0005 (by decide +kernel)
private def length0008 : Attained :=
  makeLength 20 24 length0000 (sourceLength 8) (sourceLength 10) (by decide +kernel)
private def length0009 : Attained :=
  makeLength 20 120 (sourceLength 16) (sourceLength 17) (sourceLength 17) (by decide +kernel)
private def length0010 : Attained :=
  makeLength 20 192 (sourceLength 20) (sourceLength 20) length0008 (by decide +kernel)
private def length0011 : Attained :=
  makeLength 20 6912 length0009 length0009 length0010 (by decide +kernel)
private def length0012 : Attained :=
  makeLength 25 168 (sourceLength 14) (sourceLength 25) (sourceLength 25) (by decide +kernel)
private def length0013 : Attained :=
  makeLength 25 300 (sourceLength 25) (sourceLength 25) length0003 (by decide +kernel)
private def length0014 : Attained :=
  makeLength 25 24192 length0012 length0013 length0013 (by decide +kernel)
private def length0015 : Attained :=
  makeLength 26 84 (sourceLength 13) (sourceLength 14) (sourceLength 15) (by decide +kernel)
private def length0016 : Attained :=
  makeLength 26 150 (sourceLength 15) (sourceLength 20) (sourceLength 25) (by decide +kernel)
private def length0017 : Attained :=
  makeLength 26 6048 length0015 length0016 length0016 (by decide +kernel)
private def length0018 : Attained :=
  makeLength 26 204 (sourceLength 17) (sourceLength 25) (sourceLength 26) (by decide +kernel)
private def length0019 : Attained :=
  makeLength 26 240 (sourceLength 20) (sourceLength 26) (sourceLength 26) (by decide +kernel)
private def length0020 : Attained :=
  makeLength 26 10800 length0016 length0016 length0019 (by decide +kernel)
private def length0021 : Attained :=
  makeLength 26 17280 length0010 length0018 length0018 (by decide +kernel)
private def length0022 : Attained :=
  makeLength 26 31352832 length0017 length0020 length0020 (by decide +kernel)
private def length0023 : Attained :=
  makeLength 26 55987200 length0020 length0020 length0021 (by decide +kernel)
private def length0024 : Attained :=
  makeLength 26 (2^23*3^15*7) length0022 length0023 length0023 (by decide +kernel)
private def length0025 : Attained :=
  makeLength 52 468 (sourceLength 25) (sourceLength 39) (sourceLength 40) (by decide +kernel)
private def length0026 : Attained :=
  makeLength 52 756 (sourceLength 39) (sourceLength 42) (sourceLength 45) (by decide +kernel)
private def length0027 : Attained :=
  makeLength 52 600 length0003 (sourceLength 40) (sourceLength 50) (by decide +kernel)
private def length0028 : Attained :=
  makeLength 52 672 (sourceLength 28) (sourceLength 50) (sourceLength 50) (by decide +kernel)
private def length0029 : Attained :=
  makeLength 52 780 (sourceLength 39) (sourceLength 41) (sourceLength 50) (by decide +kernel)
private def length0030 : Attained :=
  makeLength 52 60480 length0013 length0025 length0028 (by decide +kernel)
private def length0031 : Attained :=
  makeLength 52 72576 length0010 length0026 length0029 (by decide +kernel)
private def length0032 : Attained :=
  makeLength 52 624 (sourceLength 25) (sourceLength 51) (sourceLength 52) (by decide +kernel)
private def length0033 : Attained :=
  makeLength 52 720 (sourceLength 37) (sourceLength 39) (sourceLength 52) (by decide +kernel)
private def length0034 : Attained :=
  makeLength 52 108000 length0013 length0033 length0029 (by decide +kernel)
private def length0035 : Attained :=
  makeLength 52 146016 length0025 length0032 length0029 (by decide +kernel)
private def length0036 : Attained :=
  makeLength 52 172800 length0027 length0027 length0033 (by decide +kernel)
private def length0037 : Attained :=
  makeLength 52 3135283200 length0030 length0034 length0034 (by decide +kernel)
private def length0038 : Attained :=
  makeLength 52 3762339840 length0031 length0034 length0035 (by decide +kernel)
private def length0039 : Attained :=
  makeLength 52 5598720000 length0034 length0034 length0036 (by decide +kernel)
private def length0040 : Attained :=
  makeLength 52 (2^28*3^15*5^2*7^2) length0037 length0037 length0038 (by decide +kernel)
private def length0041 : Attained :=
  makeLength 52 (2^27*3^15*5^4*7) length0037 length0039 length0039 (by decide +kernel)
private def length0042 : Attained :=
  makeLength 52 (2^57*3^31*5^4*7^3) length0040 length0041 length0041 (by decide +kernel)
private def length0043 : Attained :=
  makeLength 65 420 (sourceLength 29) (sourceLength 29) (sourceLength 42) (by decide +kernel)
private def length0044 : Attained :=
  makeLength 65 504 (sourceLength 29) (sourceLength 35) length0002 (by decide +kernel)
private def length0045 : Attained :=
  makeLength 65 1200 (sourceLength 50) (sourceLength 50) length0005 (by decide +kernel)
private def length0046 : Attained :=
  makeLength 65 960 (sourceLength 40) (sourceLength 52) (sourceLength 52) (by decide +kernel)
private def length0047 : Attained :=
  makeLength 65 1020 (sourceLength 41) (sourceLength 51) (sourceLength 58) (by decide +kernel)
private def length0048 : Attained :=
  makeLength 65 432000 length0046 length0047 length0047 (by decide +kernel)
private def length0049 : Attained :=
  makeLength 65 750 (sourceLength 25) length0005 (sourceLength 65) (by decide +kernel)
private def length0050 : Attained :=
  makeLength 65 1014 (sourceLength 39) (sourceLength 52) (sourceLength 65) (by decide +kernel)
private def length0051 : Attained :=
  makeLength 65 151200 length0043 length0049 length0049 (by decide +kernel)
private def length0052 : Attained :=
  makeLength 65 181440 length0044 length0049 length0050 (by decide +kernel)
private def length0053 : Attained :=
  makeLength 65 270000 length0049 length0049 length0045 (by decide +kernel)
private def length0054 : Attained :=
  makeLength 65 365040 length0029 length0050 length0050 (by decide +kernel)
private def length0055 : Attained :=
  makeLength 65 (2^11*3^7*5^4*7) length0051 length0053 length0053 (by decide +kernel)
private def length0056 : Attained :=
  makeLength 65 (2^12*3^8*5^3*7) length0052 length0053 length0054 (by decide +kernel)
private def length0057 : Attained :=
  makeLength 65 (2^10*3^7*5^6) length0053 length0053 length0048 (by decide +kernel)
private def length0058 : Attained :=
  makeLength 65 (2^24*3^15*5^6*7^2) length0055 length0055 length0056 (by decide +kernel)
private def length0059 : Attained :=
  makeLength 65 (2^23*3^15*5^8*7) length0055 length0057 length0057 (by decide +kernel)
private def length0060 : Attained :=
  makeLength 65 (2^49*3^31*5^12*7^3) length0058 length0059 length0059 (by decide +kernel)
private def length0061 : Attained :=
  makeLength 68 936 (sourceLength 29) (sourceLength 65) (sourceLength 68) (by decide +kernel)
private def length0062 : Attained :=
  makeLength 68 269568 length0027 length0061 length0046 (by decide +kernel)
private def length0063 : Attained :=
  makeLength 68 7569469440 length0035 length0035 length0062 (by decide +kernel)
private def length0064 : Attained :=
  makeLength 68 (2^28*3^16*5^3*7) length0038 length0039 length0063 (by decide +kernel)
private def length0065 : Attained :=
  makeLength 68 (2^56*3^31*5^6*7^2) length0041 length0041 length0064 (by decide +kernel)
private def length0066 : Attained :=
  makeLength 68 (2^115*3^63*5^8*7^5) length0042 length0065 length0065 (by decide +kernel)
private def length0067 : Attained :=
  makeLength 70 96 length0001 (sourceLength 16) (sourceLength 20) (by decide +kernel)
private def length0068 : Attained :=
  makeLength 70 84672 length0043 length0043 length0044 (by decide +kernel)
private def length0069 : Attained :=
  makeLength 70 156 (sourceLength 15) (sourceLength 26) (sourceLength 37) (by decide +kernel)
private def length0070 : Attained :=
  makeLength 70 384 length0008 (sourceLength 32) (sourceLength 40) (by decide +kernel)
private def length0071 : Attained :=
  makeLength 70 145152 length0070 length0029 length0029 (by decide +kernel)
private def length0072 : Attained :=
  makeLength 70 816 (sourceLength 34) (sourceLength 50) (sourceLength 52) (by decide +kernel)
private def length0073 : Attained :=
  makeLength 70 90720 length0013 length0032 length0026 (by decide +kernel)
private def length0074 : Attained :=
  makeLength 70 1170 (sourceLength 51) (sourceLength 52) (sourceLength 53) (by decide +kernel)
private def length0075 : Attained :=
  makeLength 70 408 (sourceLength 20) (sourceLength 51) (sourceLength 65) (by decide +kernel)
private def length0076 : Attained :=
  makeLength 70 1008 (sourceLength 32) (sourceLength 65) (sourceLength 65) (by decide +kernel)
private def length0077 : Attained :=
  makeLength 70 78624 length0069 length0076 length0047 (by decide +kernel)
private def length0078 : Attained :=
  makeLength 70 120960 length0075 length0027 length0028 (by decide +kernel)
private def length0079 : Attained :=
  makeLength 70 235872 length0028 length0049 length0074 (by decide +kernel)
private def length0080 : Attained :=
  makeLength 70 3072577536 length0077 length0068 length0073 (by decide +kernel)
private def length0081 : Attained :=
  makeLength 70 5486745600 length0073 length0078 length0051 (by decide +kernel)
private def length0082 : Attained :=
  makeLength 70 7023034368 length0078 length0078 length0071 (by decide +kernel)
private def length0083 : Attained :=
  makeLength 70 (2^12*3^7*5^2*7^2) length0051 length0051 length0052 (by decide +kernel)
private def length0084 : Attained :=
  makeLength 70 (2^25*3^15*7^5) length0080 length0081 length0081 (by decide +kernel)
private def length0085 : Attained :=
  makeLength 70 241920 length0027 length0072 length0061 (by decide +kernel)
private def length0086 : Attained :=
  makeLength 70 (2^12*3^8*7^2*13) length0051 length0079 length0085 (by decide +kernel)
private def length0087 : Attained :=
  makeLength 70 (2^27*3^15*5*7^4) length0082 length0083 length0086 (by decide +kernel)
private def length0088 : Attained :=
  makeLength 70 2016 (sourceLength 58) (sourceLength 70) length0067 (by decide +kernel)
private def length0089 : Attained :=
  makeLength 70 157248 length0047 length0047 length0088 (by decide +kernel)
private def length0090 : Attained :=
  makeLength 70 8778792960 length0078 length0089 length0089 (by decide +kernel)
private def length0091 : Attained :=
  makeLength 70 (2^24*3^15*5^2*7^4) length0081 length0081 length0090 (by decide +kernel)
private def length0092 : Attained :=
  makeLength 70 (2^51*3^31*7^9) length0084 length0091 length0091 (by decide +kernel)
private def length0093 : Attained :=
  makeLength 70 (2^50*3^31*5^2*7^8) length0091 length0091 length0087 (by decide +kernel)
private def length0094 : Attained :=
  makeLength 70 (2^103*3^63*7^17) length0092 length0093 length0093 (by decide +kernel)
private def length0095 : Attained :=
  makeLength 73 480 (sourceLength 32) (sourceLength 34) (sourceLength 34) (by decide +kernel)
private def length0096 : Attained :=
  makeLength 73 768 (sourceLength 40) (sourceLength 40) length0002 (by decide +kernel)
private def length0097 : Attained :=
  makeLength 73 110592 length0095 length0095 length0096 (by decide +kernel)
private def length0098 : Attained :=
  makeLength 73 216000 length0027 length0029 length0029 (by decide +kernel)
private def length0099 : Attained :=
  makeLength 73 1080 length0002 (sourceLength 51) (sourceLength 51) (by decide +kernel)
private def length0100 : Attained :=
  makeLength 73 345600 length0033 length0046 length0045 (by decide +kernel)
private def length0101 : Attained :=
  makeLength 73 (2^14*3^7*5^4) length0098 length0098 length0100 (by decide +kernel)
private def length0102 : Attained :=
  makeLength 73 (2^15*3^7*5^2*7) length0078 length0098 length0098 (by decide +kernel)
private def length0103 : Attained :=
  makeLength 73 (2^31*3^15*5^4*7) length0102 length0101 length0101 (by decide +kernel)
private def length0104 : Attained :=
  makeLength 73 292032 length0029 length0029 length0061 (by decide +kernel)
private def length0105 : Attained :=
  makeLength 73 435456 length0061 length0076 length0099 (by decide +kernel)
private def length0106 : Attained :=
  makeLength 73 (2^16*3^8*5*7) length0071 length0098 length0104 (by decide +kernel)
private def length0107 : Attained :=
  makeLength 73 (2^32*3^15*5^2*7^2) length0102 length0102 length0106 (by decide +kernel)
private def length0108 : Attained :=
  makeLength 73 (2^65*3^31*5^4*7^3) length0107 length0103 length0103 (by decide +kernel)
private def length0109 : Attained :=
  makeLength 73 984 (sourceLength 41) (sourceLength 50) (sourceLength 73) (by decide +kernel)
private def length0110 : Attained :=
  makeLength 73 449280 length0061 length0109 length0045 (by decide +kernel)
private def length0111 : Attained :=
  makeLength 73 (2^19*3^8*7) length0097 length0105 length0110 (by decide +kernel)
private def length0112 : Attained :=
  makeLength 73 (2^32*3^15*7*17*31) length0101 length0101 length0111 (by decide +kernel)
private def length0113 : Attained :=
  makeLength 73 (2^66*3^31*7^3*17*31) length0103 length0103 length0112 (by decide +kernel)
private def length0114 : Attained :=
  makeLength 73 (2^134*3^63*7^7*17*31) length0108 length0108 length0113 (by decide +kernel)
private def length0115 : Attained :=
  makeLength 80 540 length0003 (sourceLength 39) (sourceLength 39) (by decide +kernel)
private def length0116 : Attained :=
  makeLength 80 129600 length0115 length0027 length0047 (by decide +kernel)
private def length0117 : Attained :=
  makeLength 80 1500 (sourceLength 50) (sourceLength 65) (sourceLength 65) (by decide +kernel)
private def length0118 : Attained :=
  makeLength 80 324000 length0033 length0047 length0117 (by decide +kernel)
private def length0119 : Attained :=
  makeLength 80 421200 length0049 length0074 length0045 (by decide +kernel)
private def length0120 : Attained :=
  makeLength 80 576 length0006 (sourceLength 40) (sourceLength 68) (by decide +kernel)
private def length0121 : Attained :=
  makeLength 80 311040 length0033 length0061 length0061 (by decide +kernel)
private def length0122 : Attained :=
  makeLength 80 326592 length0120 length0074 length0074 (by decide +kernel)
private def length0123 : Attained :=
  makeLength 80 (2^12*3^9*5^2*7) length0073 length0121 length0118 (by decide +kernel)
private def length0124 : Attained :=
  makeLength 80 (2^13*3^10*5*7) length0116 length0062 length0122 (by decide +kernel)
private def length0125 : Attained :=
  makeLength 80 (2^26*3^19*5^2*7^2) length0123 length0123 length0124 (by decide +kernel)
private def length0126 : Attained :=
  makeLength 80 2160 length0005 (sourceLength 78) (sourceLength 78) (by decide +kernel)
private def length0127 : Attained :=
  makeLength 80 486000 length0074 length0074 length0126 (by decide +kernel)
private def length0128 : Attained :=
  makeLength 80 (2^11*3^9*5^4) length0116 length0119 length0127 (by decide +kernel)
private def length0129 : Attained :=
  makeLength 80 (2^25*3^19*5^4*7) length0123 length0128 length0128 (by decide +kernel)
private def length0130 : Attained :=
  makeLength 80 (2^53*3^39*5^4*7^3) length0125 length0129 length0129 (by decide +kernel)
private def length0131 : Attained :=
  makeLength 80 1872 (sourceLength 50) (sourceLength 78) (sourceLength 80) (by decide +kernel)
private def length0132 : Attained :=
  makeLength 80 657072 length0074 length0074 length0131 (by decide +kernel)
private def length0133 : Attained :=
  makeLength 80 (2^11*3^9*5*13^2) length0062 length0119 length0132 (by decide +kernel)
private def length0134 : Attained :=
  makeLength 80 (2^26*3^20*5^3*7) length0124 length0128 length0133 (by decide +kernel)
private def length0135 : Attained :=
  makeLength 80 (2^52*3^39*5^6*7^2) length0129 length0129 length0134 (by decide +kernel)
private def length0136 : Attained :=
  makeLength 80 (2^107*3^79*5^8*7^5) length0130 length0135 length0135 (by decide +kernel)
private def length0137 : Attained :=
  makeLength 85 90 length0001 (sourceLength 17) (sourceLength 25) (by decide +kernel)
private def length0138 : Attained :=
  makeLength 85 210 (sourceLength 17) (sourceLength 25) (sourceLength 28) (by decide +kernel)
private def length0139 : Attained :=
  makeLength 85 336 (sourceLength 26) (sourceLength 28) length0003 (by decide +kernel)
private def length0140 : Attained :=
  makeLength 85 30240 length0018 length0013 length0139 (by decide +kernel)
private def length0141 : Attained :=
  makeLength 85 360 (sourceLength 25) (sourceLength 29) length0006 (by decide +kernel)
private def length0142 : Attained :=
  makeLength 85 43200 length0013 length0013 length0141 (by decide +kernel)
private def length0143 : Attained :=
  makeLength 85 501645312 length0014 length0142 length0142 (by decide +kernel)
private def length0144 : Attained :=
  makeLength 85 144 (sourceLength 18) (sourceLength 20) (sourceLength 34) (by decide +kernel)
private def length0145 : Attained :=
  makeLength 85 27648 length0019 length0019 length0070 (by decide +kernel)
private def length0146 : Attained :=
  makeLength 85 31104 length0144 length0025 length0115 (by decide +kernel)
private def length0147 : Attained :=
  makeLength 85 306 (sourceLength 20) (sourceLength 37) (sourceLength 51) (by decide +kernel)
private def length0148 : Attained :=
  makeLength 85 15120 length0069 length0138 length0147 (by decide +kernel)
private def length0149 : Attained :=
  makeLength 85 288 (sourceLength 10) (sourceLength 58) length0005 (by decide +kernel)
private def length0150 : Attained :=
  makeLength 85 32400 length0137 length0049 length0029 (by decide +kernel)
private def length0151 : Attained :=
  makeLength 85 51840 length0149 length0075 length0027 (by decide +kernel)
private def length0152 : Attained :=
  makeLength 85 470292480 length0146 length0077 length0034 (by decide +kernel)
private def length0153 : Attained :=
  makeLength 85 1222760448 length0021 length0035 length0051 (by decide +kernel)
private def length0154 : Attained :=
  makeLength 85 390 (sourceLength 13) (sourceLength 68) (sourceLength 75) (by decide +kernel)
private def length0155 : Attained :=
  makeLength 85 54000 length0013 length0154 length0154 (by decide +kernel)
private def length0156 : Attained :=
  makeLength 85 391910400 length0148 length0151 length0155 (by decide +kernel)
private def length0157 : Attained :=
  makeLength 85 699840000 length0150 length0142 length0155 (by decide +kernel)
private def length0158 : Attained :=
  makeLength 85 783820800 length0140 length0155 length0155 (by decide +kernel)
private def length0159 : Attained :=
  makeLength 85 (2^22*3^15*5^2*7^2) length0156 length0156 length0152 (by decide +kernel)
private def length0160 : Attained :=
  makeLength 85 (2^25*3^15*5*7^2) length0143 length0158 length0153 (by decide +kernel)
private def length0161 : Attained :=
  makeLength 85 (2^21*3^15*5^4*7) length0156 length0157 length0157 (by decide +kernel)
private def length0162 : Attained :=
  makeLength 85 (2^46*3^31*5^2*7^4) length0159 length0159 length0160 (by decide +kernel)
private def length0163 : Attained :=
  makeLength 85 (2^45*3^31*5^4*7^3) length0159 length0161 length0161 (by decide +kernel)
private def length0164 : Attained :=
  makeLength 85 (2^93*3^63*5^4*7^7) length0162 length0163 length0163 (by decide +kernel)
private def length0165 : Attained :=
  makeLength 85 900 (sourceLength 45) (sourceLength 50) (sourceLength 85) (by decide +kernel)
private def length0166 : Attained :=
  makeLength 85 56160 length0069 length0072 length0165 (by decide +kernel)
private def length0167 : Attained :=
  makeLength 85 752467968 length0145 length0166 length0166 (by decide +kernel)
private def length0168 : Attained :=
  makeLength 85 (2^22*3^15*7*17*31) length0157 length0157 length0167 (by decide +kernel)
private def length0169 : Attained :=
  makeLength 85 (2^46*3^31*7^3*17*31) length0161 length0161 length0168 (by decide +kernel)
private def length0170 : Attained :=
  makeLength 85 (2^94*3^63*7^7*17*31) length0163 length0163 length0169 (by decide +kernel)
private def length0171 : Attained :=
  makeLength 85 (2^190*3^127*7^15*17*31) length0164 length0164 length0170 (by decide +kernel)
private def length0172 : Attained :=
  makeLength 89 276480 length0096 length0072 length0072 (by decide +kernel)
private def length0173 : Attained :=
  makeLength 89 1260 (sourceLength 53) (sourceLength 53) length0137 (by decide +kernel)
private def length0174 : Attained :=
  makeLength 89 1440 (sourceLength 50) (sourceLength 58) (sourceLength 72) (by decide +kernel)
private def length0175 : Attained :=
  makeLength 89 302400 length0027 length0047 length0173 (by decide +kernel)
private def length0176 : Attained :=
  makeLength 89 (2^17*3^7*5^2*7) length0085 length0048 length0048 (by decide +kernel)
private def length0177 : Attained :=
  makeLength 89 1836 (sourceLength 51) (sourceLength 75) (sourceLength 78) (by decide +kernel)
private def length0178 : Attained :=
  makeLength 89 2028 (sourceLength 65) (sourceLength 65) (sourceLength 78) (by decide +kernel)
private def length0179 : Attained :=
  makeLength 89 544320 length0061 length0173 length0177 (by decide +kernel)
private def length0180 : Attained :=
  makeLength 89 (2^13*3^8*5^3*7) length0098 length0110 length0179 (by decide +kernel)
private def length0181 : Attained :=
  makeLength 89 3000 (sourceLength 80) (sourceLength 85) (sourceLength 85) (by decide +kernel)
private def length0182 : Attained :=
  makeLength 89 540000 length0165 length0045 length0117 (by decide +kernel)
private def length0183 : Attained :=
  makeLength 89 (2^11*3^7*5^6) length0118 length0048 length0182 (by decide +kernel)
private def length0184 : Attained :=
  makeLength 89 (2^13*3^7*5^4*7) length0175 length0182 length0182 (by decide +kernel)
private def length0185 : Attained :=
  makeLength 89 1560 (sourceLength 52) (sourceLength 61) (sourceLength 87) (by decide +kernel)
private def length0186 : Attained :=
  makeLength 89 2220 (sourceLength 61) (sourceLength 74) (sourceLength 87) (by decide +kernel)
private def length0187 : Attained :=
  makeLength 89 561600 length0165 length0185 length0186 (by decide +kernel)
private def length0188 : Attained :=
  makeLength 89 1460160 length0185 length0178 length0178 (by decide +kernel)
private def length0189 : Attained :=
  makeLength 89 1512000 length0174 length0186 length0186 (by decide +kernel)
private def length0190 : Attained :=
  makeLength 89 (2^16*3^8*5^2*7) length0172 length0187 length0187 (by decide +kernel)
private def length0191 : Attained :=
  makeLength 89 (2^13*3^8*5^2*7*13) length0036 length0188 length0189 (by decide +kernel)
private def length0192 : Attained :=
  makeLength 89 (2^29*3^15*5^5*7^2) length0176 length0184 length0191 (by decide +kernel)
private def length0193 : Attained :=
  makeLength 89 (2^26*3^15*5^4*7*17*31) length0183 length0183 length0190 (by decide +kernel)
private def length0194 : Attained :=
  makeLength 89 3120 (sourceLength 78) (sourceLength 89) (sourceLength 89) (by decide +kernel)
private def length0195 : Attained :=
  makeLength 89 518400 length0141 length0181 length0194 (by decide +kernel)
private def length0196 : Attained :=
  makeLength 89 (2^12*3^7*5^4*7) length0051 length0195 length0182 (by decide +kernel)
private def length0197 : Attained :=
  makeLength 89 (2^26*3^15*5^6*7^2) length0196 length0196 length0180 (by decide +kernel)
private def length0198 : Attained :=
  makeLength 89 (2^25*3^15*5^8*7) length0196 length0183 length0183 (by decide +kernel)
private def length0199 : Attained :=
  makeLength 89 (2^54*3^31*5^10*7^4) length0197 length0197 length0192 (by decide +kernel)
private def length0200 : Attained :=
  makeLength 89 (2^53*3^31*5^12*7^3) length0197 length0198 length0198 (by decide +kernel)
private def length0201 : Attained :=
  makeLength 89 (2^54*3^31*5^8*7^3*17*31) length0198 length0198 length0193 (by decide +kernel)
private def length0202 : Attained :=
  makeLength 89 (2^109*3^63*5^20*7^7) length0199 length0200 length0200 (by decide +kernel)
private def length0203 : Attained :=
  makeLength 89 (2^110*3^63*5^16*7^7*17*31) length0200 length0200 length0201 (by decide +kernel)
private def length0204 : Attained :=
  makeLength 89 (2^222*3^127*5^32*7^15*17*31) length0202 length0202 length0203 (by decide +kernel)
private def length0205 : Attained :=
  makeLength 102 216 (sourceLength 18) length0008 length0003 (by decide +kernel)
private def length0206 : Attained :=
  makeLength 102 62208 length0141 length0141 length0004 (by decide +kernel)
private def length0207 : Attained :=
  makeLength 102 252 (sourceLength 15) (sourceLength 34) (sourceLength 35) (by decide +kernel)
private def length0208 : Attained :=
  makeLength 102 67392 length0013 length0025 length0095 (by decide +kernel)
private def length0209 : Attained :=
  makeLength 102 86400 length0141 length0095 length0027 (by decide +kernel)
private def length0210 : Attained :=
  makeLength 102 96768 length0139 length0027 length0027 (by decide +kernel)
private def length0211 : Attained :=
  makeLength 102 1254113280 length0142 length0208 length0210 (by decide +kernel)
private def length0212 : Attained :=
  makeLength 102 1755758592 length0030 length0030 length0031 (by decide +kernel)
private def length0213 : Attained :=
  makeLength 102 54432 length0207 length0115 length0033 (by decide +kernel)
private def length0214 : Attained :=
  makeLength 102 82944 length0004 length0095 length0072 (by decide +kernel)
private def length0215 : Attained :=
  makeLength 102 1003290624 length0014 length0214 length0209 (by decide +kernel)
private def length0216 : Attained :=
  makeLength 102 1975228416 length0213 length0031 length0073 (by decide +kernel)
private def length0217 : Attained :=
  makeLength 102 1881169920 length0206 length0089 length0098 (by decide +kernel)
private def length0218 : Attained :=
  makeLength 102 103680 length0205 length0046 length0109 (by decide +kernel)
private def length0219 : Attained :=
  makeLength 102 1567641600 length0140 length0218 length0034 (by decide +kernel)
private def length0220 : Attained :=
  makeLength 102 (2^26*3^15*5^2*7^2) length0219 length0219 length0217 (by decide +kernel)
private def length0221 : Attained :=
  makeLength 102 (2^24*3^15*5*7^3) length0158 length0153 length0212 (by decide +kernel)
private def length0222 : Attained :=
  makeLength 102 510 (sourceLength 17) (sourceLength 87) (sourceLength 100) (by decide +kernel)
private def length0223 : Attained :=
  makeLength 102 39312 length0069 length0222 length0222 (by decide +kernel)
private def length0224 : Attained :=
  makeLength 102 124848 length0222 length0222 length0072 (by decide +kernel)
private def length0225 : Attained :=
  makeLength 102 183600 length0222 length0049 length0029 (by decide +kernel)
private def length0226 : Attained :=
  makeLength 102 1598994432 length0150 length0089 length0225 (by decide +kernel)
private def length0227 : Attained :=
  makeLength 102 2037934080 length0223 length0034 length0224 (by decide +kernel)
private def length0228 : Attained :=
  makeLength 102 (2^25*3^16*7^3) length0143 length0216 length0227 (by decide +kernel)
private def length0229 : Attained :=
  makeLength 102 (2^23*3^15*5^3*7^2) length0158 length0217 length0227 (by decide +kernel)
private def length0230 : Attained :=
  makeLength 102 (2^26*3^16*7^3) length0215 length0227 length0227 (by decide +kernel)
private def length0231 : Attained :=
  makeLength 102 (2^49*3^31*5^2*7^5) length0221 length0229 length0229 (by decide +kernel)
private def length0232 : Attained :=
  makeLength 102 (2^48*3^31*5^4*7^4) length0229 length0229 length0220 (by decide +kernel)
private def length0233 : Attained :=
  makeLength 102 (2^99*3^63*5^4*7^9) length0231 length0232 length0232 (by decide +kernel)
private def length0234 : Attained :=
  makeLength 102 1224 (sourceLength 40) (sourceLength 74) (sourceLength 102) (by decide +kernel)
private def length0235 : Attained :=
  makeLength 102 235008 length0095 length0234 length0185 (by decide +kernel)
private def length0236 : Attained :=
  makeLength 102 1630347264 length0073 length0035 length0235 (by decide +kernel)
private def length0237 : Attained :=
  makeLength 102 (2^26*3^15*7^2*13) length0158 length0226 length0236 (by decide +kernel)
private def length0238 : Attained :=
  makeLength 102 (2^28*3^15*5*7^2) length0211 length0236 length0236 (by decide +kernel)
private def length0239 : Attained :=
  makeLength 102 (2^23*3^15*7^2*13^2) length0153 length0236 length0227 (by decide +kernel)
private def length0240 : Attained :=
  makeLength 102 (2^50*3^32*5*7^5) length0228 length0229 length0239 (by decide +kernel)
private def length0241 : Attained :=
  makeLength 102 (2^53*3^32*7^5) length0237 length0238 length0230 (by decide +kernel)
private def length0242 : Attained :=
  makeLength 102 (2^100*3^63*5^2*7^10) length0231 length0231 length0240 (by decide +kernel)
private def length0243 : Attained :=
  makeLength 102 (2^100*3^63*7^9*17*31) length0232 length0232 length0241 (by decide +kernel)
private def length0244 : Attained :=
  makeLength 102 (2^201*3^127*5^4*7^19) length0242 length0233 length0233 (by decide +kernel)
private def length0245 : Attained :=
  makeLength 102 (2^202*3^127*7^19*17*31) length0233 length0233 length0243 (by decide +kernel)
private def length0246 : Attained :=
  makeLength 102 (2^406*3^255*7^39*17*31) length0244 length0244 length0245 (by decide +kernel)
private def length0247 : Attained :=
  makeLength 104 36288 length0069 length0095 length0115 (by decide +kernel)
private def length0248 : Attained :=
  makeLength 104 108864 length0025 length0044 length0115 (by decide +kernel)
private def length0249 : Attained :=
  makeLength 104 308448 length0029 length0072 length0173 (by decide +kernel)
private def length0250 : Attained :=
  makeLength 104 453600 length0029 length0045 length0173 (by decide +kernel)
private def length0251 : Attained :=
  makeLength 104 75600 length0138 length0033 length0049 (by decide +kernel)
private def length0252 : Attained :=
  makeLength 104 2743372800 length0251 length0251 length0073 (by decide +kernel)
private def length0253 : Attained :=
  makeLength 104 7900913664 length0248 length0071 length0052 (by decide +kernel)
private def length0254 : Attained :=
  makeLength 104 546 (sourceLength 29) (sourceLength 52) (sourceLength 75) (by decide +kernel)
private def length0255 : Attained :=
  makeLength 104 1350 (sourceLength 45) length0005 (sourceLength 75) (by decide +kernel)
private def length0256 : Attained :=
  makeLength 104 226800 length0154 length0045 length0255 (by decide +kernel)
private def length0257 : Attained :=
  makeLength 104 1092 (sourceLength 35) (sourceLength 65) (sourceLength 82) (by decide +kernel)
private def length0258 : Attained :=
  makeLength 104 511056 length0050 length0257 length0074 (by decide +kernel)
private def length0259 : Attained :=
  makeLength 104 522 (sourceLength 29) length0005 (sourceLength 85) (by decide +kernel)
private def length0260 : Attained :=
  makeLength 104 1734 (sourceLength 51) (sourceLength 68) (sourceLength 85) (by decide +kernel)
private def length0261 : Attained :=
  makeLength 104 393120 length0254 length0117 length0260 (by decide +kernel)
private def length0262 : Attained :=
  makeLength 104 (2^13*3^7*7^2*17) length0078 length0249 length0261 (by decide +kernel)
private def length0263 : Attained :=
  makeLength 104 (2^28*3^16*7^4) length0253 length0090 length0262 (by decide +kernel)
private def length0264 : Attained :=
  makeLength 104 714 (sourceLength 51) (sourceLength 53) (sourceLength 100) (by decide +kernel)
private def length0265 : Attained :=
  makeLength 104 87696 length0259 length0264 length0045 (by decide +kernel)
private def length0266 : Attained :=
  makeLength 104 9797760000 length0034 length0225 length0256 (by decide +kernel)
private def length0267 : Attained :=
  makeLength 104 (2^10*3^7*5*7^2*29) length0265 length0250 length0258 (by decide +kernel)
private def length0268 : Attained :=
  makeLength 104 (2^25*3^15*7^4*17) length0252 length0262 length0267 (by decide +kernel)
private def length0269 : Attained :=
  makeLength 104 (2^23*3^15*5^4*7^3) length0081 length0266 length0266 (by decide +kernel)
private def length0270 : Attained :=
  makeLength 104 (2^49*3^31*5^4*7^7) length0091 length0269 length0269 (by decide +kernel)
private def length0271 : Attained :=
  makeLength 104 (2^50*3^31*7^7*17*31) length0269 length0269 length0263 (by decide +kernel)
private def length0272 : Attained :=
  makeLength 104 (2^101*3^63*5^4*7^15) length0093 length0270 length0270 (by decide +kernel)
private def length0273 : Attained :=
  makeLength 104 (2^102*3^63*7^15*17*31) length0270 length0270 length0271 (by decide +kernel)
private def length0274 : Attained :=
  makeLength 104 (2^206*3^127*7^31*17*31) length0272 length0272 length0273 (by decide +kernel)
private def length0275 : Attained :=
  makeLength 104 3264 (sourceLength 68) (sourceLength 100) (sourceLength 104) (by decide +kernel)
private def length0276 : Attained :=
  makeLength 104 314496 length0173 length0178 length0275 (by decide +kernel)
private def length0277 : Attained :=
  makeLength 104 5267275776 length0247 length0175 length0276 (by decide +kernel)
private def length0278 : Attained :=
  makeLength 104 (2^29*3^15*7^4) length0277 length0082 length0090 (by decide +kernel)
private def length0279 : Attained :=
  makeLength 104 (2^53*3^31*5*7^8) length0278 length0268 length0268 (by decide +kernel)
private def length0280 : Attained :=
  makeLength 104 (2^102*3^63*5^2*7^16) length0093 length0093 length0279 (by decide +kernel)
private def length0281 : Attained :=
  makeLength 104 (2^205*3^127*5^4*7^31) length0280 length0272 length0272 (by decide +kernel)
private def length0282 : Attained :=
  makeLength 104 (2^414*3^255*7^63*17*31) length0281 length0281 length0274 (by decide +kernel)
private def length0283 : Attained :=
  makeLength 112 840 (sourceLength 34) (sourceLength 50) (sourceLength 56) (by decide +kernel)
private def length0284 : Attained :=
  makeLength 112 1344 (sourceLength 52) (sourceLength 56) length0005 (by decide +kernel)
private def length0285 : Attained :=
  makeLength 112 338688 length0283 length0283 length0284 (by decide +kernel)
private def length0286 : Attained :=
  makeLength 112 1680 (sourceLength 58) (sourceLength 58) length0015 (by decide +kernel)
private def length0287 : Attained :=
  makeLength 112 378000 length0049 length0047 length0074 (by decide +kernel)
private def length0288 : Attained :=
  makeLength 112 514080 length0050 length0050 length0174 (by decide +kernel)
private def length0289 : Attained :=
  makeLength 112 4389396480 length0210 length0051 length0079 (by decide +kernel)
private def length0290 : Attained :=
  makeLength 112 6145155072 length0068 length0051 length0051 (by decide +kernel)
private def length0291 : Attained :=
  makeLength 112 (2^12*3^9*5*7^2) length0052 length0079 length0079 (by decide +kernel)
private def length0292 : Attained :=
  makeLength 112 (2^27*3^15*7^5) length0290 length0083 length0083 (by decide +kernel)
private def length0293 : Attained :=
  makeLength 112 5706215424 length0077 length0085 length0249 (by decide +kernel)
private def length0294 : Attained :=
  makeLength 112 105840 length0043 length0254 length0254 (by decide +kernel)
private def length0295 : Attained :=
  makeLength 112 136080 length0259 length0259 length0033 (by decide +kernel)
private def length0296 : Attained :=
  makeLength 112 2184 length0005 (sourceLength 73) (sourceLength 91) (by decide +kernel)
private def length0297 : Attained :=
  makeLength 112 362880 length0007 length0296 length0181 (by decide +kernel)
private def length0298 : Attained :=
  makeLength 112 (2^10*3^7*5^2*7^3) length0294 length0297 length0287 (by decide +kernel)
private def length0299 : Attained :=
  makeLength 112 (2^11*3^7*5^3*7^2) length0051 length0297 length0261 (by decide +kernel)
private def length0300 : Attained :=
  makeLength 112 2730 (sourceLength 61) (sourceLength 91) (sourceLength 100) (by decide +kernel)
private def length0301 : Attained :=
  makeLength 112 257040 length0264 length0033 length0050 (by decide +kernel)
private def length0302 : Attained :=
  makeLength 112 8230118400 length0295 length0051 length0301 (by decide +kernel)
private def length0303 : Attained :=
  makeLength 112 9985876992 length0077 length0301 length0301 (by decide +kernel)
private def length0304 : Attained :=
  makeLength 112 (2^10*3^7*5^3*7^2) length0078 length0256 length0301 (by decide +kernel)
private def length0305 : Attained :=
  makeLength 112 (2^15*3^7*5*7^2) length0224 length0285 length0119 (by decide +kernel)
private def length0306 : Attained :=
  makeLength 112 (2^22*3^15*5^2*7^5) length0289 length0267 length0298 (by decide +kernel)
private def length0307 : Attained :=
  makeLength 112 (2^21*3^15*5^4*7^4) length0302 length0083 length0304 (by decide +kernel)
private def length0308 : Attained :=
  makeLength 112 (2^26*3^16*7^5) length0293 length0305 length0291 (by decide +kernel)
private def length0309 : Attained :=
  makeLength 112 (2^23*3^16*7^5*13) length0303 length0267 length0291 (by decide +kernel)
private def length0310 : Attained :=
  makeLength 112 (2^45*3^31*5^4*7^9) length0306 length0307 length0307 (by decide +kernel)
private def length0311 : Attained :=
  makeLength 112 (2^46*3^31*7^9*17*31) length0307 length0307 length0308 (by decide +kernel)
private def length0312 : Attained :=
  makeLength 112 (2^94*3^63*7^19*17*31) length0310 length0310 length0311 (by decide +kernel)
private def length0313 : Attained :=
  makeLength 112 2142 (sourceLength 65) (sourceLength 68) (sourceLength 105) (by decide +kernel)
private def length0314 : Attained :=
  makeLength 112 275184 length0254 length0286 length0313 (by decide +kernel)
private def length0315 : Attained :=
  makeLength 112 7681443840 length0077 length0256 length0314 (by decide +kernel)
private def length0316 : Attained :=
  makeLength 112 (2^23*3^15*5^2*7^5) length0315 length0304 length0304 (by decide +kernel)
private def length0317 : Attained :=
  makeLength 112 (2^49*3^31*5*7^10) length0292 length0316 length0309 (by decide +kernel)
private def length0318 : Attained :=
  makeLength 112 3360 (sourceLength 68) (sourceLength 100) (sourceLength 112) (by decide +kernel)
private def length0319 : Attained :=
  makeLength 112 508032 length0264 length0300 length0318 (by decide +kernel)
private def length0320 : Attained :=
  makeLength 112 (2^11*3^7*7^3*13) length0077 length0319 length0288 (by decide +kernel)
private def length0321 : Attained :=
  makeLength 112 (2^23*3^16*5*7^5) length0253 length0320 length0299 (by decide +kernel)
private def length0322 : Attained :=
  makeLength 112 (2^46*3^31*5^2*7^10) length0306 length0306 length0321 (by decide +kernel)
private def length0323 : Attained :=
  makeLength 112 (2^94*3^63*5^2*7^20) length0322 length0322 length0317 (by decide +kernel)
private def length0324 : Attained :=
  makeLength 112 (2^93*3^63*5^4*7^19) length0322 length0310 length0310 (by decide +kernel)
private def length0325 : Attained :=
  makeLength 112 (2^189*3^127*5^4*7^39) length0323 length0324 length0324 (by decide +kernel)
private def length0326 : Attained :=
  makeLength 112 (2^190*3^127*7^39*17*31) length0324 length0324 length0312 (by decide +kernel)
private def length0327 : Attained :=
  makeLength 112 (2^382*3^255*7^79*17*31) length0325 length0325 length0326 (by decide +kernel)
private def length0328 : Attained :=
  makeLength 116 381024 length0026 length0076 length0173 (by decide +kernel)
private def length0329 : Attained :=
  makeLength 116 (2^12*3^7*5*7^3) length0051 length0079 length0285 (by decide +kernel)
private def length0330 : Attained :=
  makeLength 116 (2^12*3^7*7^3*13) length0089 length0288 length0288 (by decide +kernel)
private def length0331 : Attained :=
  makeLength 116 9601804800 length0294 length0256 length0175 (by decide +kernel)
private def length0332 : Attained :=
  makeLength 116 (2^20*3^15*5^2*7^6) length0331 length0331 length0329 (by decide +kernel)
private def length0333 : Attained :=
  makeLength 116 725760 length0076 length0117 length0178 (by decide +kernel)
private def length0334 : Attained :=
  makeLength 116 (2^11*3^7*5^2*7^3) length0287 length0287 length0333 (by decide +kernel)
private def length0335 : Attained :=
  makeLength 116 (2^13*3^8*7^3) length0210 length0328 length0261 (by decide +kernel)
private def length0336 : Attained :=
  makeLength 116 255528 length0254 length0074 length0185 (by decide +kernel)
private def length0337 : Attained :=
  makeLength 116 189000 length0222 length0049 length0283 (by decide +kernel)
private def length0338 : Attained :=
  makeLength 116 4608866304 length0265 length0294 length0071 (by decide +kernel)
private def length0339 : Attained :=
  makeLength 116 (2^8*3^7*5^4*7^2) length0337 length0337 length0256 (by decide +kernel)
private def length0340 : Attained :=
  makeLength 116 (2^22*3^15*5*7^6) length0303 length0303 length0335 (by decide +kernel)
private def length0341 : Attained :=
  makeLength 116 (2^19*3^15*5^4*7^5) length0331 length0339 length0339 (by decide +kernel)
private def length0342 : Attained :=
  makeLength 116 (2^24*3^16*7^6) length0338 length0334 length0330 (by decide +kernel)
private def length0343 : Attained :=
  makeLength 116 (2^41*3^31*5^4*7^11) length0332 length0341 length0341 (by decide +kernel)
private def length0344 : Attained :=
  makeLength 116 (2^42*3^31*7^11*17*31) length0341 length0341 length0342 (by decide +kernel)
private def length0345 : Attained :=
  makeLength 116 (2^86*3^63*7^23*17*31) length0343 length0343 length0344 (by decide +kernel)
private def length0346 : Attained :=
  makeLength 116 3150 (sourceLength 65) (sourceLength 100) (sourceLength 105) (by decide +kernel)
private def length0347 : Attained :=
  makeLength 116 1590 (sourceLength 53) (sourceLength 109) length0069 (by decide +kernel)
private def length0348 : Attained :=
  makeLength 116 205632 length0264 length0046 length0347 (by decide +kernel)
private def length0349 : Attained :=
  makeLength 116 (2^13*3^7*5*7^3) length0348 length0175 length0285 (by decide +kernel)
private def length0350 : Attained :=
  makeLength 116 (2^23*3^15*5*7^6) length0315 length0335 length0320 (by decide +kernel)
private def length0351 : Attained :=
  makeLength 116 (2^42*3^31*5^2*7^12) length0332 length0332 length0350 (by decide +kernel)
private def length0352 : Attained :=
  makeLength 116 (2^85*3^63*5^4*7^23) length0351 length0343 length0343 (by decide +kernel)
private def length0353 : Attained :=
  makeLength 116 (2^174*3^127*7^47*17*31) length0352 length0352 length0345 (by decide +kernel)
private def length0354 : Attained :=
  makeLength 116 3480 (sourceLength 65) (sourceLength 109) (sourceLength 116) (by decide +kernel)
private def length0355 : Attained :=
  makeLength 116 642600 length0222 length0346 length0354 (by decide +kernel)
private def length0356 : Attained :=
  makeLength 116 (2^10*3^8*7^3*17) length0336 length0105 length0355 (by decide +kernel)
private def length0357 : Attained :=
  makeLength 116 (2^22*3^15*7^6*13) length0303 length0349 length0356 (by decide +kernel)
private def length0358 : Attained :=
  makeLength 116 (2^45*3^31*5*7^12) length0340 length0342 length0357 (by decide +kernel)
private def length0359 : Attained :=
  makeLength 116 (2^86*3^63*5^2*7^24) length0351 length0351 length0358 (by decide +kernel)
private def length0360 : Attained :=
  makeLength 116 (2^173*3^127*5^4*7^47) length0359 length0352 length0352 (by decide +kernel)
private def length0361 : Attained :=
  makeLength 116 (2^350*3^255*7^95*17*31) length0360 length0360 length0353 (by decide +kernel)
private def length0362 : Attained :=
  makeLength 117 169344 length0044 length0028 length0283 (by decide +kernel)
private def length0363 : Attained :=
  makeLength 117 217728 length0044 length0099 length0174 (by decide +kernel)
private def length0364 : Attained :=
  makeLength 117 (2^15*3^7*7^3) length0362 length0175 length0175 (by decide +kernel)
private def length0365 : Attained :=
  makeLength 117 (2^14*3^9*7^2) length0052 length0052 length0363 (by decide +kernel)
private def length0366 : Attained :=
  makeLength 117 (2^12*3^7*5^3*7^2) length0085 length0250 length0288 (by decide +kernel)
private def length0367 : Attained :=
  makeLength 117 (2^25*3^16*5*7^5) length0365 length0330 length0366 (by decide +kernel)
private def length0368 : Attained :=
  makeLength 117 1800 (sourceLength 52) (sourceLength 73) (sourceLength 75) (by decide +kernel)
private def length0369 : Attained :=
  makeLength 117 870912 length0076 length0368 length0368 (by decide +kernel)
private def length0370 : Attained :=
  makeLength 117 (2^10*3^9*5^2*7^2) length0256 length0256 length0297 (by decide +kernel)
private def length0371 : Attained :=
  makeLength 117 (2^10*3^7*5^2*7^2*17) length0301 length0287 length0261 (by decide +kernel)
private def length0372 : Attained :=
  makeLength 117 (2^22*3^16*5^4*7^4) length0370 length0299 length0371 (by decide +kernel)
private def length0373 : Attained :=
  makeLength 117 (2^11*3^7*7^2*13^2) length0079 length0276 length0261 (by decide +kernel)
private def length0374 : Attained :=
  makeLength 117 (2^26*3^16*5*7^5) length0335 length0299 length0373 (by decide +kernel)
private def length0375 : Attained :=
  makeLength 117 (2^11*3^8*5*7^2*13) length0336 length0355 length0369 (by decide +kernel)
private def length0376 : Attained :=
  makeLength 117 (2^25*3^16*7^5*13) length0364 length0299 length0375 (by decide +kernel)
private def length0377 : Attained :=
  makeLength 117 1638 (sourceLength 35) (sourceLength 100) (sourceLength 117) (by decide +kernel)
private def length0378 : Attained :=
  makeLength 117 272160 length0025 length0255 length0377 (by decide +kernel)
private def length0379 : Attained :=
  makeLength 117 447552 length0049 length0377 length0186 (by decide +kernel)
private def length0380 : Attained :=
  makeLength 117 (2^14*3^8*5*7^2) length0089 length0297 length0379 (by decide +kernel)
private def length0381 : Attained :=
  makeLength 117 (2^12*3^8*5^2*7^2) length0378 length0175 length0288 (by decide +kernel)
private def length0382 : Attained :=
  makeLength 117 (2^23*3^16*5^2*7^5) length0267 length0298 length0380 (by decide +kernel)
private def length0383 : Attained :=
  makeLength 117 (2^27*3^17*7^5) length0335 length0381 length0381 (by decide +kernel)
private def length0384 : Attained :=
  makeLength 117 (2^48*3^33*5^2*7^10) length0382 length0382 length0374 (by decide +kernel)
private def length0385 : Attained :=
  makeLength 117 (2^51*3^33*5*7^10) length0367 length0383 length0376 (by decide +kernel)
private def length0386 : Attained :=
  makeLength 117 (2^47*3^33*5^4*7^9) length0382 length0372 length0372 (by decide +kernel)
private def length0387 : Attained :=
  makeLength 117 (2^48*3^33*7^9*17*31) length0372 length0372 length0383 (by decide +kernel)
private def length0388 : Attained :=
  makeLength 117 (2^98*3^67*5^2*7^20) length0384 length0384 length0385 (by decide +kernel)
private def length0389 : Attained :=
  makeLength 117 (2^97*3^67*5^4*7^19) length0384 length0386 length0386 (by decide +kernel)
private def length0390 : Attained :=
  makeLength 117 (2^98*3^67*7^19*17*31) length0386 length0386 length0387 (by decide +kernel)
private def length0391 : Attained :=
  makeLength 117 (2^197*3^135*5^4*7^39) length0388 length0389 length0389 (by decide +kernel)
private def length0392 : Attained :=
  makeLength 117 (2^198*3^135*7^39*17*31) length0389 length0389 length0390 (by decide +kernel)
private def length0393 : Attained :=
  makeLength 117 (2^398*3^271*7^79*17*31) length0391 length0391 length0392 (by decide +kernel)
private def length0394 : Attained :=
  makeLength 130 3024 (sourceLength 42) length0144 length0016 (by decide +kernel)
private def length0395 : Attained :=
  makeLength 130 387072 length0028 length0045 length0045 (by decide +kernel)
private def length0396 : Attained :=
  makeLength 130 290304 length0032 length0046 length0076 (by decide +kernel)
private def length0397 : Attained :=
  makeLength 130 604800 length0283 length0117 length0117 (by decide +kernel)
private def length0398 : Attained :=
  makeLength 130 (2^17*3^7*7^3) length0285 length0397 length0397 (by decide +kernel)
private def length0399 : Attained :=
  makeLength 130 1920 (sourceLength 64) (sourceLength 68) (sourceLength 68) (by decide +kernel)
private def length0400 : Attained :=
  makeLength 130 1354752 length0286 length0286 length0088 (by decide +kernel)
private def length0401 : Attained :=
  makeLength 130 2700 (sourceLength 75) (sourceLength 75) length0137 (by decide +kernel)
private def length0402 : Attained :=
  makeLength 130 580608 length0032 length0399 length0126 (by decide +kernel)
private def length0403 : Attained :=
  makeLength 130 (2^17*3^9*7^2) length0105 length0402 length0333 (by decide +kernel)
private def length0404 : Attained :=
  makeLength 130 (2^16*3^7*5^2*7^2) length0397 length0397 length0333 (by decide +kernel)
private def length0405 : Attained :=
  makeLength 130 (2^35*3^15*7^5) length0398 length0404 length0404 (by decide +kernel)
private def length0406 : Attained :=
  makeLength 130 846720 length0283 length0088 length0296 (by decide +kernel)
private def length0407 : Attained :=
  makeLength 130 (2^15*3^7*5^2*7^3) length0406 length0189 length0189 (by decide +kernel)
private def length0408 : Attained :=
  makeLength 130 2340 (sourceLength 65) (sourceLength 72) (sourceLength 97) (by decide +kernel)
private def length0409 : Attained :=
  makeLength 130 943488 length0284 length0117 length0408 (by decide +kernel)
private def length0410 : Attained :=
  makeLength 130 (2^17*3^7*5*7^2) length0395 length0397 length0409 (by decide +kernel)
private def length0411 : Attained :=
  makeLength 130 (2^16*3^9*5*7^2) length0333 length0409 length0409 (by decide +kernel)
private def length0412 : Attained :=
  makeLength 130 1050 (sourceLength 35) (sourceLength 75) (sourceLength 100) (by decide +kernel)
private def length0413 : Attained :=
  makeLength 130 2400 length0005 (sourceLength 80) (sourceLength 100) (by decide +kernel)
private def length0414 : Attained :=
  makeLength 130 2688 (sourceLength 56) (sourceLength 100) (sourceLength 100) (by decide +kernel)
private def length0415 : Attained :=
  makeLength 130 907200 length0029 length0413 length0401 (by decide +kernel)
private def length0416 : Attained :=
  makeLength 130 967680 length0045 length0131 length0414 (by decide +kernel)
private def length0417 : Attained :=
  makeLength 130 1684800 length0117 length0408 length0413 (by decide +kernel)
private def length0418 : Attained :=
  makeLength 130 3468 (sourceLength 85) (sourceLength 85) (sourceLength 102) (by decide +kernel)
private def length0419 : Attained :=
  makeLength 130 499392 length0047 length0047 length0234 (by decide +kernel)
private def length0420 : Attained :=
  makeLength 130 1572480 length0257 length0181 length0418 (by decide +kernel)
private def length0421 : Attained :=
  makeLength 130 (2^14*3^8*5^2*7^2) length0052 length0189 length0420 (by decide +kernel)
private def length0422 : Attained :=
  makeLength 130 (2^19*3^7*5*7^2) length0419 length0400 length0417 (by decide +kernel)
private def length0423 : Attained :=
  makeLength 130 1740 (sourceLength 41) (sourceLength 87) (sourceLength 104) (by decide +kernel)
private def length0424 : Attained :=
  makeLength 130 2496 (sourceLength 50) (sourceLength 102) (sourceLength 104) (by decide +kernel)
private def length0425 : Attained :=
  makeLength 130 2520 (sourceLength 50) (sourceLength 104) (sourceLength 126) (by decide +kernel)
private def length0426 : Attained :=
  makeLength 130 701568 length0061 length0117 length0423 (by decide +kernel)
private def length0427 : Attained :=
  makeLength 130 1451520 length0045 length0424 length0394 (by decide +kernel)
private def length0428 : Attained :=
  makeLength 130 1814400 length0185 length0413 length0425 (by decide +kernel)
private def length0429 : Attained :=
  makeLength 130 (2^17*3^8*5*7^2) length0397 length0426 length0369 (by decide +kernel)
private def length0430 : Attained :=
  makeLength 130 (2^15*3^7*5^3*7^2) length0397 length0427 length0420 (by decide +kernel)
private def length0431 : Attained :=
  makeLength 130 1100736 length0412 length0313 length0296 (by decide +kernel)
private def length0432 : Attained :=
  makeLength 130 (2^15*3^7*5*7^3) length0276 length0415 length0431 (by decide +kernel)
private def length0433 : Attained :=
  makeLength 130 4080 (sourceLength 82) (sourceLength 102) (sourceLength 116) (by decide +kernel)
private def length0434 : Attained :=
  makeLength 130 (2^14*3^7*5*7^3) length0396 length0379 length0379 (by decide +kernel)
private def length0435 : Attained :=
  makeLength 130 2250 length0005 (sourceLength 85) (sourceLength 125) (by decide +kernel)
private def length0436 : Attained :=
  makeLength 130 786240 length0264 length0435 length0424 (by decide +kernel)
private def length0437 : Attained :=
  makeLength 130 (2^14*3^7*5^3*7^2) length0397 length0436 length0436 (by decide +kernel)
private def length0438 : Attained :=
  makeLength 130 (2^30*3^15*5^2*7^5) length0434 length0429 length0437 (by decide +kernel)
private def length0439 : Attained :=
  makeLength 130 (2^29*3^15*5^4*7^4) length0421 length0404 length0437 (by decide +kernel)
private def length0440 : Attained :=
  makeLength 130 (2^31*3^15*5^2*7^5) length0432 length0437 length0437 (by decide +kernel)
private def length0441 : Attained :=
  makeLength 130 (2^61*3^31*5^4*7^9) length0438 length0439 length0439 (by decide +kernel)
private def length0442 : Attained :=
  makeLength 130 1632 (sourceLength 40) (sourceLength 102) (sourceLength 130) (by decide +kernel)
private def length0443 : Attained :=
  makeLength 130 4032 (sourceLength 64) (sourceLength 130) (sourceLength 130) (by decide +kernel)
private def length0444 : Attained :=
  makeLength 130 1233792 length0185 length0442 length0425 (by decide +kernel)
private def length0445 : Attained :=
  makeLength 130 1257984 length0032 length0443 length0433 (by decide +kernel)
private def length0446 : Attained :=
  makeLength 130 (2^16*3^7*7^2*13) length0276 length0416 length0444 (by decide +kernel)
private def length0447 : Attained :=
  makeLength 130 (2^15*3^7*7^3*13) length0426 length0445 length0428 (by decide +kernel)
private def length0448 : Attained :=
  makeLength 130 (2^15*3^7*7^2*13^2) length0409 length0445 length0420 (by decide +kernel)
private def length0449 : Attained :=
  makeLength 130 (2^31*3^16*5*7^5) length0403 length0447 length0430 (by decide +kernel)
private def length0450 : Attained :=
  makeLength 130 (2^34*3^16*7^5) length0446 length0422 length0411 (by decide +kernel)
private def length0451 : Attained :=
  makeLength 130 (2^31*3^16*7^5*13) length0410 length0448 length0407 (by decide +kernel)
private def length0452 : Attained :=
  makeLength 130 (2^62*3^31*5^2*7^10) length0438 length0438 length0449 (by decide +kernel)
private def length0453 : Attained :=
  makeLength 130 (2^65*3^31*5*7^10) length0405 length0440 length0451 (by decide +kernel)
private def length0454 : Attained :=
  makeLength 130 (2^62*3^31*7^9*17*31) length0439 length0439 length0450 (by decide +kernel)
private def length0455 : Attained :=
  makeLength 130 (2^126*3^63*5^2*7^20) length0452 length0452 length0453 (by decide +kernel)
private def length0456 : Attained :=
  makeLength 130 (2^125*3^63*5^4*7^19) length0452 length0441 length0441 (by decide +kernel)
private def length0457 : Attained :=
  makeLength 130 (2^126*3^63*7^19*17*31) length0441 length0441 length0454 (by decide +kernel)
private def length0458 : Attained :=
  makeLength 130 (2^253*3^127*5^4*7^39) length0455 length0456 length0456 (by decide +kernel)
private def length0459 : Attained :=
  makeLength 130 (2^254*3^127*7^39*17*31) length0456 length0456 length0457 (by decide +kernel)
private def length0460 : Attained :=
  makeLength 130 (2^510*3^255*7^79*17*31) length0458 length0458 length0459 (by decide +kernel)
private def length0461 : Attained :=
  makeLength 145 1512 (sourceLength 42) length0137 length0009 (by decide +kernel)
private def length0462 : Attained :=
  makeLength 145 483840 length0072 length0045 length0284 (by decide +kernel)
private def length0463 : Attained :=
  makeLength 145 756000 length0047 length0117 length0286 (by decide +kernel)
private def length0464 : Attained :=
  makeLength 145 (2^13*3^7*5^3*7^2) length0462 length0288 length0288 (by decide +kernel)
private def length0465 : Attained :=
  makeLength 145 (2^11*3^7*5^4*7^2) length0250 length0397 length0463 (by decide +kernel)
private def length0466 : Attained :=
  makeLength 145 2100 (sourceLength 65) (sourceLength 70) (sourceLength 75) (by decide +kernel)
private def length0467 : Attained :=
  makeLength 145 (2^14*3^8*7^3) length0089 length0462 length0179 (by decide +kernel)
private def length0468 : Attained :=
  makeLength 145 211680 length0043 length0076 length0257 (by decide +kernel)
private def length0469 : Attained :=
  makeLength 145 423360 length0283 length0257 length0257 (by decide +kernel)
private def length0470 : Attained :=
  makeLength 145 (2^12*3^7*5^2*7^3) length0468 length0333 length0463 (by decide +kernel)
private def length0471 : Attained :=
  makeLength 145 (2^13*3^7*5^2*7^3) length0469 length0463 length0463 (by decide +kernel)
private def length0472 : Attained :=
  makeLength 145 1209600 length0185 length0286 length0368 (by decide +kernel)
private def length0473 : Attained :=
  makeLength 145 1415232 length0185 length0177 length0186 (by decide +kernel)
private def length0474 : Attained :=
  makeLength 145 (2^13*3^8*7^3*13) length0469 length0472 length0473 (by decide +kernel)
private def length0475 : Attained :=
  makeLength 145 (2^29*3^15*5*7^6) length0398 length0471 length0474 (by decide +kernel)
private def length0476 : Attained :=
  makeLength 145 254016 length0207 length0466 length0296 (by decide +kernel)
private def length0477 : Attained :=
  makeLength 145 1693440 length0286 length0296 length0296 (by decide +kernel)
private def length0478 : Attained :=
  makeLength 145 1022112 length0257 length0408 length0194 (by decide +kernel)
private def length0479 : Attained :=
  makeLength 145 (2^11*3^7*5*7^2*13^2) length0261 length0409 length0478 (by decide +kernel)
private def length0480 : Attained :=
  makeLength 145 359856 length0264 length0412 length0257 (by decide +kernel)
private def length0481 : Attained :=
  makeLength 145 (2^14*3^9*7^3) length0476 length0369 length0415 (by decide +kernel)
private def length0482 : Attained :=
  makeLength 145 (2^16*3^8*7^3) length0363 length0420 length0477 (by decide +kernel)
private def length0483 : Attained :=
  makeLength 145 (2^26*3^15*7^5*17*31) length0465 length0465 length0482 (by decide +kernel)
private def length0484 : Attained :=
  makeLength 145 1524096 length0461 length0088 length0425 (by decide +kernel)
private def length0485 : Attained :=
  makeLength 145 (2^14*3^7*5^2*7^3) length0469 length0427 length0189 (by decide +kernel)
private def length0486 : Attained :=
  makeLength 145 719712 length0283 length0313 length0300 (by decide +kernel)
private def length0487 : Attained :=
  makeLength 145 (2^13*3^8*5*7^3) length0249 length0397 length0486 (by decide +kernel)
private def length0488 : Attained :=
  makeLength 145 (2^27*3^15*5^2*7^6) length0487 length0432 length0471 (by decide +kernel)
private def length0489 : Attained :=
  makeLength 145 (2^26*3^16*5^3*7^5) length0487 length0465 length0479 (by decide +kernel)
private def length0490 : Attained :=
  makeLength 145 (2^32*3^15*7^6) length0432 length0432 length0482 (by decide +kernel)
private def length0491 : Attained :=
  makeLength 145 (2^60*3^31*7^12) length0475 length0475 length0490 (by decide +kernel)
private def length0492 : Attained :=
  makeLength 145 3060 (sourceLength 61) (sourceLength 102) (sourceLength 109) (by decide +kernel)
private def length0493 : Attained :=
  makeLength 145 707616 length0025 length0394 length0492 (by decide +kernel)
private def length0494 : Attained :=
  makeLength 145 1134000 length0347 length0347 length0286 (by decide +kernel)
private def length0495 : Attained :=
  makeLength 145 1360800 length0173 length0435 length0435 (by decide +kernel)
private def length0496 : Attained :=
  makeLength 145 (2^12*3^7*5^2*7^2*17) length0288 length0463 length0436 (by decide +kernel)
private def length0497 : Attained :=
  makeLength 145 (2^12*3^8*5^2*7^3) length0261 length0472 length0495 (by decide +kernel)
private def length0498 : Attained :=
  makeLength 145 (2^26*3^15*5^4*7^5) length0464 length0496 length0497 (by decide +kernel)
private def length0499 : Attained :=
  makeLength 145 (2^12*3^7*5*7^3*13) length0480 length0494 length0445 (by decide +kernel)
private def length0500 : Attained :=
  makeLength 145 (2^15*3^8*5*7^3) length0397 length0445 length0484 (by decide +kernel)
private def length0501 : Attained :=
  makeLength 145 (2^26*3^15*5^2*7^5*13) length0496 length0496 length0500 (by decide +kernel)
private def length0502 : Attained :=
  makeLength 145 (2^30*3^16*7^6) length0467 length0485 length0447 (by decide +kernel)
private def length0503 : Attained :=
  makeLength 145 (2^54*3^31*5^4*7^11) length0501 length0488 length0489 (by decide +kernel)
private def length0504 : Attained :=
  makeLength 145 (2^55*3^31*7^11*17*31) length0502 length0483 length0498 (by decide +kernel)
private def length0505 : Attained :=
  makeLength 145 (2^112*3^63*7^23*17*31) length0503 length0503 length0504 (by decide +kernel)
private def length0506 : Attained :=
  makeLength 145 876 (sourceLength 73) (sourceLength 74) (sourceLength 145) (by decide +kernel)
private def length0507 : Attained :=
  makeLength 145 1332 (sourceLength 40) (sourceLength 111) (sourceLength 145) (by decide +kernel)
private def length0508 : Attained :=
  makeLength 145 2448 (sourceLength 34) (sourceLength 145) (sourceLength 145) (by decide +kernel)
private def length0509 : Attained :=
  makeLength 145 4524 (sourceLength 82) (sourceLength 111) (sourceLength 145) (by decide +kernel)
private def length0510 : Attained :=
  makeLength 145 526176 length0466 length0508 length0509 (by decide +kernel)
private def length0511 : Attained :=
  makeLength 145 628992 length0506 length0174 length0423 (by decide +kernel)
private def length0512 : Attained :=
  makeLength 145 1028160 length0507 length0442 length0423 (by decide +kernel)
private def length0513 : Attained :=
  makeLength 145 (2^12*3^7*7^3*29) length0510 length0486 length0472 (by decide +kernel)
private def length0514 : Attained :=
  makeLength 145 (2^12*3^8*7^3*17) length0288 length0511 length0493 (by decide +kernel)
private def length0515 : Attained :=
  makeLength 145 (2^14*3^7*7^3*13) length0276 length0512 length0512 (by decide +kernel)
private def length0516 : Attained :=
  makeLength 145 (2^27*3^16*5*7^6) length0470 length0513 length0481 (by decide +kernel)
private def length0517 : Attained :=
  makeLength 145 (2^27*3^15*7^6*17) length0434 length0514 length0499 (by decide +kernel)
private def length0518 : Attained :=
  makeLength 145 (2^28*3^15*7^6*13) length0470 length0514 length0515 (by decide +kernel)
private def length0519 : Attained :=
  makeLength 145 (2^55*3^31*5^2*7^12) length0516 length0475 length0488 (by decide +kernel)
private def length0520 : Attained :=
  makeLength 145 (2^56*3^31*7^12*17) length0517 length0488 length0518 (by decide +kernel)
private def length0521 : Attained :=
  makeLength 145 (2^58*3^31*5*7^12) length0475 length0518 length0518 (by decide +kernel)
private def length0522 : Attained :=
  makeLength 145 (2^112*3^63*5^2*7^24) length0519 length0519 length0521 (by decide +kernel)
private def length0523 : Attained :=
  makeLength 145 (2^115*3^63*5*7^24) length0491 length0520 length0520 (by decide +kernel)
private def length0524 : Attained :=
  makeLength 145 (2^111*3^63*5^4*7^23) length0519 length0503 length0503 (by decide +kernel)
private def length0525 : Attained :=
  makeLength 145 (2^226*3^127*5^2*7^48) length0522 length0522 length0523 (by decide +kernel)
private def length0526 : Attained :=
  makeLength 145 (2^225*3^127*5^4*7^47) length0522 length0524 length0524 (by decide +kernel)
private def length0527 : Attained :=
  makeLength 145 (2^226*3^127*7^47*17*31) length0524 length0524 length0505 (by decide +kernel)
private def length0528 : Attained :=
  makeLength 145 (2^453*3^255*5^4*7^95) length0525 length0526 length0526 (by decide +kernel)
private def length0529 : Attained :=
  makeLength 145 (2^454*3^255*7^95*17*31) length0526 length0526 length0527 (by decide +kernel)
private def length0530 : Attained :=
  makeLength 145 (2^910*3^511*7^191*17*31) length0528 length0528 length0529 (by decide +kernel)
private def length0531 : Attained :=
  makeLength 148 180 (sourceLength 13) length0003 (sourceLength 37) (by decide +kernel)
private def length0532 : Attained :=
  makeLength 148 677376 length0076 length0284 length0286 (by decide +kernel)
private def length0533 : Attained :=
  makeLength 148 3780 (sourceLength 87) (sourceLength 87) length0009 (by decide +kernel)
private def length0534 : Attained :=
  makeLength 148 (2^19*3^7*7^3) length0532 length0472 length0472 (by decide +kernel)
private def length0535 : Attained :=
  makeLength 148 1161216 length0096 length0394 length0194 (by decide +kernel)
private def length0536 : Attained :=
  makeLength 148 2268000 length0117 length0194 length0533 (by decide +kernel)
private def length0537 : Attained :=
  makeLength 148 (2^18*3^7*7^3) length0285 length0535 length0472 (by decide +kernel)
private def length0538 : Attained :=
  makeLength 148 (2^16*3^7*7^4) length0406 length0406 length0400 (by decide +kernel)
private def length0539 : Attained :=
  makeLength 148 (2^33*3^15*7^7) length0538 length0407 length0407 (by decide +kernel)
private def length0540 : Attained :=
  makeLength 148 4680 (sourceLength 97) (sourceLength 97) length0144 (by decide +kernel)
private def length0541 : Attained :=
  makeLength 148 2044224 length0178 length0296 length0408 (by decide +kernel)
private def length0542 : Attained :=
  makeLength 148 (2^16*3^7*5*7^3) length0397 length0409 length0400 (by decide +kernel)
private def length0543 : Attained :=
  makeLength 148 3773952 length0414 length0181 length0540 (by decide +kernel)
private def length0544 : Attained :=
  makeLength 148 2880 (sourceLength 74) (sourceLength 78) (sourceLength 104) (by decide +kernel)
private def length0545 : Attained :=
  makeLength 148 2056320 length0178 length0178 length0544 (by decide +kernel)
private def length0546 : Attained :=
  makeLength 148 2116800 length0466 length0466 length0425 (by decide +kernel)
private def length0547 : Attained :=
  makeLength 148 3048192 length0425 length0425 length0394 (by decide +kernel)
private def length0548 : Attained :=
  makeLength 148 (2^13*3^7*5*7^3*17) length0478 length0478 length0427 (by decide +kernel)
private def length0549 : Attained :=
  makeLength 148 (2^14*3^8*5^2*7^3) length0415 length0545 length0546 (by decide +kernel)
private def length0550 : Attained :=
  makeLength 148 (2^16*3^7*5^2*7^3) length0420 length0477 length0428 (by decide +kernel)
private def length0551 : Attained :=
  makeLength 148 (2^13*3^7*5*7^4) length0532 length0486 length0486 (by decide +kernel)
private def length0552 : Attained :=
  makeLength 148 (2^14*3^7*5*7^4) length0406 length0431 length0431 (by decide +kernel)
private def length0553 : Attained :=
  makeLength 148 (2^29*3^15*5^2*7^7) length0552 length0549 length0550 (by decide +kernel)
private def length0554 : Attained :=
  makeLength 148 5040 (sourceLength 106) (sourceLength 106) length0531 (by decide +kernel)
private def length0555 : Attained :=
  makeLength 148 5460 (sourceLength 109) (sourceLength 109) length0009 (by decide +kernel)
private def length0556 : Attained :=
  makeLength 148 2856 (sourceLength 73) (sourceLength 80) (sourceLength 119) (by decide +kernel)
private def length0557 : Attained :=
  makeLength 148 1016064 length0461 length0286 length0556 (by decide +kernel)
private def length0558 : Attained :=
  makeLength 148 3386880 length0414 length0556 length0556 (by decide +kernel)
private def length0559 : Attained :=
  makeLength 148 (2^16*3^8*5*7^3) length0557 length0189 length0541 (by decide +kernel)
private def length0560 : Attained :=
  makeLength 148 (2^14*3^7*5^2*7^4) length0546 length0546 length0558 (by decide +kernel)
private def length0561 : Attained :=
  makeLength 148 3444 (sourceLength 65) (sourceLength 106) (sourceLength 123) (by decide +kernel)
private def length0562 : Attained :=
  makeLength 148 1270080 length0026 length0318 length0561 (by decide +kernel)
private def length0563 : Attained :=
  makeLength 148 (2^14*3^9*7^4) length0562 length0562 length0484 (by decide +kernel)
private def length0564 : Attained :=
  makeLength 148 (2^13*3^8*5^2*7^3) length0436 length0472 length0562 (by decide +kernel)
private def length0565 : Attained :=
  makeLength 148 4056 (sourceLength 78) (sourceLength 104) (sourceLength 130) (by decide +kernel)
private def length0566 : Attained :=
  makeLength 148 5100 (sourceLength 85) (sourceLength 125) (sourceLength 130) (by decide +kernel)
private def length0567 : Attained :=
  makeLength 148 1965600 length0029 length0554 length0566 (by decide +kernel)
private def length0568 : Attained :=
  makeLength 148 2515968 length0186 length0275 length0566 (by decide +kernel)
private def length0569 : Attained :=
  makeLength 148 3931200 length0185 length0566 length0566 (by decide +kernel)
private def length0570 : Attained :=
  makeLength 148 4112640 length0556 length0544 length0565 (by decide +kernel)
private def length0571 : Attained :=
  makeLength 148 (2^13*3^7*5^3*7^3) length0469 length0569 length0570 (by decide +kernel)
private def length0572 : Attained :=
  makeLength 148 (2^14*3^7*5*7^3*13) length0486 length0536 length0568 (by decide +kernel)
private def length0573 : Attained :=
  makeLength 148 (2^13*3^7*7^3*13^2) length0431 length0567 length0567 (by decide +kernel)
private def length0574 : Attained :=
  makeLength 148 (2^14*3^7*7^3*13^2) length0431 length0543 length0569 (by decide +kernel)
private def length0575 : Attained :=
  makeLength 148 (2^31*3^16*7^7) length0537 length0563 length0572 (by decide +kernel)
private def length0576 : Attained :=
  makeLength 148 (2^28*3^15*5^2*7^7) length0551 length0559 length0571 (by decide +kernel)
private def length0577 : Attained :=
  makeLength 148 (2^27*3^15*5^4*7^6) length0564 length0407 length0571 (by decide +kernel)
private def length0578 : Attained :=
  makeLength 148 (2^32*3^16*7^7) length0534 length0572 length0572 (by decide +kernel)
private def length0579 : Attained :=
  makeLength 148 (2^29*3^16*7^7*13) length0542 length0574 length0560 (by decide +kernel)
private def length0580 : Attained :=
  makeLength 148 (2^61*3^31*5*7^14) length0539 length0553 length0579 (by decide +kernel)
private def length0581 : Attained :=
  makeLength 148 (2^57*3^31*5^4*7^13) length0576 length0577 length0577 (by decide +kernel)
private def length0582 : Attained :=
  makeLength 148 (2^58*3^31*7^13*17*31) length0577 length0577 length0578 (by decide +kernel)
private def length0583 : Attained :=
  makeLength 148 (2^118*3^63*7^27*17*31) length0581 length0581 length0582 (by decide +kernel)
private def length0584 : Attained :=
  makeLength 148 5250 (sourceLength 85) (sourceLength 125) (sourceLength 140) (by decide +kernel)
private def length0585 : Attained :=
  makeLength 148 5046 (sourceLength 87) (sourceLength 116) (sourceLength 145) (by decide +kernel)
private def length0586 : Attained :=
  makeLength 148 471744 length0047 length0507 length0296 (by decide +kernel)
private def length0587 : Attained :=
  makeLength 148 3084480 length0234 length0585 length0584 (by decide +kernel)
private def length0588 : Attained :=
  makeLength 148 (2^14*3^8*7^3*17) length0512 length0445 length0473 (by decide +kernel)
private def length0589 : Attained :=
  makeLength 148 (2^16*3^7*7^3*13) length0511 length0545 length0545 (by decide +kernel)
private def length0590 : Attained :=
  makeLength 148 (2^13*3^9*7^3*13) length0586 length0547 length0587 (by decide +kernel)
private def length0591 : Attained :=
  makeLength 148 (2^30*3^15*5*7^7) length0447 length0552 length0588 (by decide +kernel)
private def length0592 : Attained :=
  makeLength 148 (2^29*3^16*5*7^7) length0485 length0589 length0563 (by decide +kernel)
private def length0593 : Attained :=
  makeLength 148 (2^28*3^16*7^7*17) length0548 length0589 length0590 (by decide +kernel)
private def length0594 : Attained :=
  makeLength 148 (2^58*3^31*5^2*7^14) length0576 length0576 length0592 (by decide +kernel)
private def length0595 : Attained :=
  makeLength 148 (2^118*3^63*5^2*7^28) length0594 length0594 length0580 (by decide +kernel)
private def length0596 : Attained :=
  makeLength 148 (2^117*3^63*5^4*7^27) length0594 length0581 length0581 (by decide +kernel)
private def length0597 : Attained :=
  makeLength 148 (2^237*3^127*5^4*7^55) length0595 length0596 length0596 (by decide +kernel)
private def length0598 : Attained :=
  makeLength 148 (2^238*3^127*7^55*17*31) length0596 length0596 length0583 (by decide +kernel)
private def length0599 : Attained :=
  makeLength 148 (2^478*3^255*7^111*17*31) length0597 length0597 length0598 (by decide +kernel)
private def length0600 : Attained :=
  makeLength 148 3936 (sourceLength 82) (sourceLength 100) (sourceLength 146) (by decide +kernel)
private def length0601 : Attained :=
  makeLength 148 2358720 length0177 length0600 length0555 (by decide +kernel)
private def length0602 : Attained :=
  makeLength 148 2040 (sourceLength 73) (sourceLength 85) (sourceLength 148) (by decide +kernel)
private def length0603 : Attained :=
  makeLength 148 883008 length0506 length0602 length0408 (by decide +kernel)
private def length0604 : Attained :=
  makeLength 148 (2^14*3^7*7^3*73) length0603 length0545 length0601 (by decide +kernel)
private def length0605 : Attained :=
  makeLength 148 (2^31*3^15*5*7^7) length0552 length0589 length0604 (by decide +kernel)
private def length0606 : Attained :=
  makeLength 148 (2^28*3^15*5*7^7*13) length0564 length0604 length0573 (by decide +kernel)
private def length0607 : Attained :=
  makeLength 148 (2^63*3^31*7^14) length0575 length0539 length0605 (by decide +kernel)
private def length0608 : Attained :=
  makeLength 148 (2^59*3^31*7^14*17) length0591 length0593 length0606 (by decide +kernel)
private def length0609 : Attained :=
  makeLength 148 (2^121*3^63*5*7^28) length0607 length0608 length0608 (by decide +kernel)
private def length0610 : Attained :=
  makeLength 148 (2^238*3^127*5^2*7^56) length0595 length0595 length0609 (by decide +kernel)
private def length0611 : Attained :=
  makeLength 148 (2^477*3^255*5^4*7^111) length0610 length0597 length0597 (by decide +kernel)
private def length0612 : Attained :=
  makeLength 148 (2^958*3^511*7^223*17*31) length0611 length0611 length0599 (by decide +kernel)
private def length0613 : Attained :=
  makeLength 170 4800 (sourceLength 100) (sourceLength 100) length0009 (by decide +kernel)
private def length0614 : Attained :=
  makeLength 170 (2^13*3^9*5^2*7^2) length0179 length0333 length0415 (by decide +kernel)
private def length0615 : Attained :=
  makeLength 170 (2^30*3^17*7^5) length0467 length0403 length0421 (by decide +kernel)
private def length0616 : Attained :=
  makeLength 170 (2^17*3^8*7^3) length0426 length0406 length0535 (by decide +kernel)
private def length0617 : Attained :=
  makeLength 170 (2^15*3^8*7^2*29) length0426 length0427 length0545 (by decide +kernel)
private def length0618 : Attained :=
  makeLength 170 (2^29*3^15*5^2*7^5) length0464 length0464 length0429 (by decide +kernel)
private def length0619 : Attained :=
  makeLength 170 (2^15*3^8*7^3) length0261 length0105 length0486 (by decide +kernel)
private def length0620 : Attained :=
  makeLength 170 (2^12*3^7*5*7^3*17) length0486 length0333 length0478 (by decide +kernel)
private def length0621 : Attained :=
  makeLength 170 (2^14*3^8*5*7^3) length0319 length0463 length0478 (by decide +kernel)
private def length0622 : Attained :=
  makeLength 170 (2^29*3^17*7^6) length0481 length0482 length0621 (by decide +kernel)
private def length0623 : Attained :=
  makeLength 170 (2^30*3^15*7^6) length0434 length0434 length0619 (by decide +kernel)
private def length0624 : Attained :=
  makeLength 170 (2^12*3^9*5*7^3) length0250 length0493 length0557 (by decide +kernel)
private def length0625 : Attained :=
  makeLength 170 (2^13*3^8*5*7^2*13) length0379 length0478 length0495 (by decide +kernel)
private def length0626 : Attained :=
  makeLength 170 (2^14*3^7*7^2*13^2) length0436 length0436 length0409 (by decide +kernel)
private def length0627 : Attained :=
  makeLength 170 (2^29*3^16*7^5*13) length0398 length0464 length0625 (by decide +kernel)
private def length0628 : Attained :=
  makeLength 170 (2^28*3^15*5^3*7^5) length0464 length0625 length0542 (by decide +kernel)
private def length0629 : Attained :=
  makeLength 170 (2^60*3^31*5*7^11) length0618 length0627 length0490 (by decide +kernel)
private def length0630 : Attained :=
  makeLength 170 (2^31*3^15*5*7^6) length0432 length0616 length0447 (by decide +kernel)
private def length0631 : Attained :=
  makeLength 170 4872 (sourceLength 78) (sourceLength 125) (sourceLength 145) (by decide +kernel)
private def length0632 : Attained :=
  makeLength 170 1336608 length0506 length0492 length0194 (by decide +kernel)
private def length0633 : Attained :=
  makeLength 170 (2^13*3^7*7^3*13) length0089 length0557 length0512 (by decide +kernel)
private def length0634 : Attained :=
  makeLength 170 (2^16*3^8*5*7^2) length0379 length0586 length0511 (by decide +kernel)
private def length0635 : Attained :=
  makeLength 170 (2^12*3^8*5*7^2*17) length0079 length0632 length0189 (by decide +kernel)
private def length0636 : Attained :=
  makeLength 170 (2^18*3^7*5*7^2) length0462 length0511 length0511 (by decide +kernel)
private def length0637 : Attained :=
  makeLength 170 (2^13*3^7*7^2*13^2) length0586 length0511 length0436 (by decide +kernel)
private def length0638 : Attained :=
  makeLength 170 (2^28*3^15*5*7^6) length0434 length0633 length0633 (by decide +kernel)
private def length0639 : Attained :=
  makeLength 170 (2^33*3^16*7^5) length0446 length0636 length0482 (by decide +kernel)
private def length0640 : Attained :=
  makeLength 170 (2^28*3^15*7^5*13^2) length0637 length0515 length0625 (by decide +kernel)
private def length0641 : Attained :=
  makeLength 170 (2^29*3^15*5*7^5*17) length0637 length0637 length0429 (by decide +kernel)
private def length0642 : Attained :=
  makeLength 170 (2^27*3^16*5^3*7^5) length0635 length0437 length0620 (by decide +kernel)
private def length0643 : Attained :=
  makeLength 170 (2^30*3^15*5*7^5*13) length0515 length0437 length0617 (by decide +kernel)
private def length0644 : Attained :=
  makeLength 170 (2^32*3^16*7^6) length0619 length0407 length0589 (by decide +kernel)
private def length0645 : Attained :=
  makeLength 170 (2^62*3^31*7^11) length0623 length0639 length0438 (by decide +kernel)
private def length0646 : Attained :=
  makeLength 170 (2^58*3^31*5^2*7^11) length0638 length0449 length0628 (by decide +kernel)
private def length0647 : Attained :=
  makeLength 170 (2^62*3^32*7^11) length0615 length0643 length0630 (by decide +kernel)
private def length0648 : Attained :=
  makeLength 170 (2^60*3^31*7^11*13) length0641 length0641 length0644 (by decide +kernel)
private def length0649 : Attained :=
  makeLength 170 (2^60*3^32*5*7^11) length0502 length0628 length0640 (by decide +kernel)
private def length0650 : Attained :=
  makeLength 170 (2^123*3^63*7^22) length0645 length0648 length0649 (by decide +kernel)
private def length0651 : Attained :=
  makeLength 170 (2^121*3^63*5*7^22) length0629 length0647 length0648 (by decide +kernel)
private def length0652 : Attained :=
  makeLength 170 822528 length0602 length0544 length0631 (by decide +kernel)
private def length0653 : Attained :=
  makeLength 170 (2^13*3^7*5*7^2*13) length0089 length0652 length0415 (by decide +kernel)
private def length0654 : Attained :=
  makeLength 170 (2^18*3^7*7^2*17) length0652 length0472 length0445 (by decide +kernel)
private def length0655 : Attained :=
  makeLength 170 (2^28*3^16*5^2*7^5) length0653 length0404 length0614 (by decide +kernel)
private def length0656 : Attained :=
  makeLength 170 (2^31*3^15*7^5*13) length0621 length0626 length0654 (by decide +kernel)
private def length0657 : Attained :=
  makeLength 170 (2^59*3^32*5*7^11) length0618 length0656 length0622 (by decide +kernel)
private def length0658 : Attained :=
  makeLength 170 (2^57*3^31*5^4*7^10) length0655 length0438 length0628 (by decide +kernel)
private def length0659 : Attained :=
  makeLength 170 (2^118*3^63*5^2*7^22) length0646 length0646 length0657 (by decide +kernel)
private def length0660 : Attained :=
  makeLength 170 (2^117*3^63*5^4*7^21) length0646 length0658 length0658 (by decide +kernel)
private def length0661 : Attained :=
  makeLength 170 (2^118*3^63*7^21*17*31) length0658 length0658 length0647 (by decide +kernel)
private def length0662 : Attained :=
  makeLength 170 (2^238*3^127*5^2*7^44) length0659 length0659 length0651 (by decide +kernel)
private def length0663 : Attained :=
  makeLength 170 (2^237*3^127*5^4*7^43) length0659 length0660 length0660 (by decide +kernel)
private def length0664 : Attained :=
  makeLength 170 (2^238*3^127*7^43*17*31) length0660 length0660 length0661 (by decide +kernel)
private def length0665 : Attained :=
  makeLength 170 (2^477*3^255*5^4*7^87) length0662 length0663 length0663 (by decide +kernel)
private def length0666 : Attained :=
  makeLength 170 (2^478*3^255*7^87*17*31) length0663 length0663 length0664 (by decide +kernel)
private def length0667 : Attained :=
  makeLength 170 (2^958*3^511*7^175*17*31) length0665 length0665 length0666 (by decide +kernel)
private def length0668 : Attained :=
  makeLength 170 3276 (sourceLength 61) length0009 (sourceLength 157) (by decide +kernel)
private def length0669 : Attained :=
  makeLength 170 2088 (sourceLength 58) length0009 (sourceLength 170) (by decide +kernel)
private def length0670 : Attained :=
  makeLength 170 4440 (sourceLength 89) (sourceLength 111) (sourceLength 170) (by decide +kernel)
private def length0671 : Attained :=
  makeLength 170 1403136 length0669 length0556 length0613 (by decide +kernel)
private def length0672 : Attained :=
  makeLength 170 1790208 length0117 length0668 length0670 (by decide +kernel)
private def length0673 : Attained :=
  makeLength 170 (2^13*3^7*7^3*17) length0348 length0562 length0671 (by decide +kernel)
private def length0674 : Attained :=
  makeLength 170 (2^14*3^8*7^2*37) length0378 length0672 length0567 (by decide +kernel)
private def length0675 : Attained :=
  makeLength 170 (2^15*3^7*5*7^2*17) length0603 length0512 length0672 (by decide +kernel)
private def length0676 : Attained :=
  makeLength 170 (2^28*3^15*5*7^5*17) length0673 length0634 length0637 (by decide +kernel)
private def length0677 : Attained :=
  makeLength 170 (2^28*3^17*7^5*13) length0635 length0624 length0674 (by decide +kernel)
private def length0678 : Attained :=
  makeLength 170 (2^32*3^15*7^5*13) length0446 length0675 length0675 (by decide +kernel)
private def length0679 : Attained :=
  makeLength 170 (2^58*3^32*7^11*17) length0676 length0656 length0677 (by decide +kernel)
private def length0680 : Attained :=
  makeLength 170 (2^58*3^31*5*7^11*13) length0517 length0642 length0678 (by decide +kernel)
private def length0681 : Attained :=
  makeLength 170 (2^119*3^63*7^22*17) length0629 length0679 length0680 (by decide +kernel)
private def length0682 : Attained :=
  makeLength 170 (2^241*3^127*5*7^44) length0650 length0681 length0681 (by decide +kernel)
private def length0683 : Attained :=
  makeLength 170 (2^478*3^255*5^2*7^88) length0662 length0662 length0682 (by decide +kernel)
private def length0684 : Attained :=
  makeLength 170 (2^957*3^511*5^4*7^175) length0683 length0665 length0665 (by decide +kernel)
private def length0685 : Attained :=
  makeLength 170 (2^1918*3^1023*7^351*17*31) length0684 length0684 length0667 (by decide +kernel)
private def length0686 : Attained :=
  makeLength 174 1728 length0005 length0005 length0067 (by decide +kernel)
private def length0687 : Attained :=
  makeLength 174 691200 length0045 length0045 length0174 (by decide +kernel)
private def length0688 : Attained :=
  makeLength 174 995328 length0174 length0174 length0686 (by decide +kernel)
private def length0689 : Attained :=
  makeLength 174 1080000 length0117 length0117 length0368 (by decide +kernel)
private def length0690 : Attained :=
  makeLength 174 1555200 length0368 length0368 length0126 (by decide +kernel)
private def length0691 : Attained :=
  makeLength 174 (2^17*3^8*5^2*7) length0110 length0687 length0333 (by decide +kernel)
private def length0692 : Attained :=
  makeLength 174 622080 length0033 length0686 length0131 (by decide +kernel)
private def length0693 : Attained :=
  makeLength 174 1078272 length0045 length0131 length0399 (by decide +kernel)
private def length0694 : Attained :=
  makeLength 174 2419200 length0286 length0181 length0181 (by decide +kernel)
private def length0695 : Attained :=
  makeLength 174 864000 length0045 length0185 length0185 (by decide +kernel)
private def length0696 : Attained :=
  makeLength 174 1168128 length0185 length0185 length0131 (by decide +kernel)
private def length0697 : Attained :=
  makeLength 174 (2^19*3^7*5^2*7) length0462 length0695 length0695 (by decide +kernel)
private def length0698 : Attained :=
  makeLength 174 (2^20*3^8*5*7) length0402 length0695 length0696 (by decide +kernel)
private def length0699 : Attained :=
  makeLength 174 (2^16*3^8*5^3*7) length0333 length0689 length0188 (by decide +kernel)
private def length0700 : Attained :=
  makeLength 174 (2^40*3^15*5^2*7^2) length0697 length0697 length0698 (by decide +kernel)
private def length0701 : Attained :=
  makeLength 174 584064 length0032 length0178 length0408 (by decide +kernel)
private def length0702 : Attained :=
  makeLength 174 1728000 length0399 length0181 length0540 (by decide +kernel)
private def length0703 : Attained :=
  makeLength 174 1382400 length0174 length0399 length0413 (by decide +kernel)
private def length0704 : Attained :=
  makeLength 174 2160000 length0368 length0413 length0181 (by decide +kernel)
private def length0705 : Attained :=
  makeLength 174 3456000 length0413 length0194 length0194 (by decide +kernel)
private def length0706 : Attained :=
  makeLength 174 (2^18*3^8*5^2*7) length0110 length0703 length0690 (by decide +kernel)
private def length0707 : Attained :=
  makeLength 174 (2^17*3^7*5^2*7^2) length0333 length0416 length0472 (by decide +kernel)
private def length0708 : Attained :=
  makeLength 174 (2^22*3^7*7^2) length0416 length0416 length0535 (by decide +kernel)
private def length0709 : Attained :=
  makeLength 174 (2^21*3^7*5^2*7) length0416 length0702 length0702 (by decide +kernel)
private def length0710 : Attained :=
  makeLength 174 (2^15*3^8*5^3*7) length0692 length0420 length0704 (by decide +kernel)
private def length0711 : Attained :=
  makeLength 174 (2^16*3^7*5^3*7^2) length0472 length0420 length0420 (by decide +kernel)
private def length0712 : Attained :=
  makeLength 174 3840 (sourceLength 80) (sourceLength 104) (sourceLength 104) (by decide +kernel)
private def length0713 : Attained :=
  makeLength 174 1296000 length0117 length0423 length0126 (by decide +kernel)
private def length0714 : Attained :=
  makeLength 174 2115072 length0423 length0424 length0401 (by decide +kernel)
private def length0715 : Attained :=
  makeLength 174 2336256 length0131 length0424 length0194 (by decide +kernel)
private def length0716 : Attained :=
  makeLength 174 (2^17*3^7*5^3*7) length0110 length0713 length0420 (by decide +kernel)
private def length0717 : Attained :=
  makeLength 174 (2^19*3^8*7*13) length0172 length0715 length0694 (by decide +kernel)
private def length0718 : Attained :=
  makeLength 174 (2^15*3^9*5*7*17) length0409 length0713 length0714 (by decide +kernel)
private def length0719 : Attained :=
  makeLength 174 (2^17*3^9*5^2*7) length0333 length0713 length0713 (by decide +kernel)
private def length0720 : Attained :=
  makeLength 174 (2^22*3^8*5*7) length0535 length0702 length0715 (by decide +kernel)
private def length0721 : Attained :=
  makeLength 174 (2^40*3^15*5*7^3) length0697 length0717 length0708 (by decide +kernel)
private def length0722 : Attained :=
  makeLength 174 (2^36*3^15*5^4*7^2) length0716 length0716 length0706 (by decide +kernel)
private def length0723 : Attained :=
  makeLength 174 (2^35*3^17*5^2*7^3) length0429 length0699 length0699 (by decide +kernel)
private def length0724 : Attained :=
  makeLength 174 5376 (sourceLength 104) (sourceLength 112) length0009 (by decide +kernel)
private def length0725 : Attained :=
  makeLength 174 1152 (sourceLength 20) (sourceLength 116) length0009 (by decide +kernel)
private def length0726 : Attained :=
  makeLength 174 2073600 length0126 length0413 length0433 (by decide +kernel)
private def length0727 : Attained :=
  makeLength 174 (2^16*3^7*5^4*7) length0397 length0726 length0704 (by decide +kernel)
private def length0728 : Attained :=
  makeLength 174 (2^35*3^15*5^4*7^3) length0707 length0727 length0727 (by decide +kernel)
private def length0729 : Attained :=
  makeLength 174 4920 (sourceLength 89) (sourceLength 116) (sourceLength 123) (by decide +kernel)
private def length0730 : Attained :=
  makeLength 174 718848 length0070 length0540 length0729 (by decide +kernel)
private def length0731 : Attained :=
  makeLength 174 2903040 length0234 length0729 length0724 (by decide +kernel)
private def length0732 : Attained :=
  makeLength 174 (2^19*3^8*5*7) length0100 length0730 length0369 (by decide +kernel)
private def length0733 : Attained :=
  makeLength 174 829440 length0725 length0442 length0413 (by decide +kernel)
private def length0734 : Attained :=
  makeLength 174 1416960 length0109 length0565 length0613 (by decide +kernel)
private def length0735 : Attained :=
  makeLength 174 1880064 length0442 length0413 length0424 (by decide +kernel)
private def length0736 : Attained :=
  makeLength 174 (2^19*3^7*7*13) length0333 length0696 length0735 (by decide +kernel)
private def length0737 : Attained :=
  makeLength 174 (2^17*3^7*5*7*17) length0701 length0701 length0733 (by decide +kernel)
private def length0738 : Attained :=
  makeLength 174 (2^17*3^7*7^2*17) length0462 length0444 length0420 (by decide +kernel)
private def length0739 : Attained :=
  makeLength 174 (2^18*3^7*7^2*13) length0397 length0444 length0445 (by decide +kernel)
private def length0740 : Attained :=
  makeLength 174 (2^21*3^8*5*7) length0688 length0568 length0705 (by decide +kernel)
private def length0741 : Attained :=
  makeLength 174 (2^18*3^7*5^3*7) length0333 length0734 length0702 (by decide +kernel)
private def length0742 : Attained :=
  makeLength 174 (2^37*3^15*5^3*7^2) length0737 length0737 length0706 (by decide +kernel)
private def length0743 : Attained :=
  makeLength 174 (2^39*3^15*5*7^3) length0736 length0706 length0739 (by decide +kernel)
private def length0744 : Attained :=
  makeLength 174 (2^37*3^15*5^2*7^3) length0716 length0716 length0740 (by decide +kernel)
private def length0745 : Attained :=
  makeLength 174 (2^35*3^15*5^3*7^3) length0737 length0716 length0422 (by decide +kernel)
private def length0746 : Attained :=
  makeLength 174 359424 length0032 length0399 length0508 (by decide +kernel)
private def length0747 : Attained :=
  makeLength 174 501120 length0506 length0234 length0423 (by decide +kernel)
private def length0748 : Attained :=
  makeLength 174 1752192 length0029 length0509 length0540 (by decide +kernel)
private def length0749 : Attained :=
  makeLength 174 1909440 length0109 length0509 length0566 (by decide +kernel)
private def length0750 : Attained :=
  makeLength 174 (2^16*3^7*5^3*7) length0747 length0747 length0687 (by decide +kernel)
private def length0751 : Attained :=
  makeLength 174 (2^17*3^7*7*13^2) length0110 length0420 length0748 (by decide +kernel)
private def length0752 : Attained :=
  makeLength 174 (2^36*3^15*5*7^3*17) length0738 length0698 length0751 (by decide +kernel)
private def length0753 : Attained :=
  makeLength 174 (2^38*3^15*5^2*7^3) length0636 length0740 length0741 (by decide +kernel)
private def length0754 : Attained :=
  makeLength 174 (2^72*3^31*5^4*7^6) length0745 length0745 length0753 (by decide +kernel)
private def length0755 : Attained :=
  makeLength 174 (2^75*3^31*5^3*7^6) length0721 length0752 length0752 (by decide +kernel)
private def length0756 : Attained :=
  makeLength 174 1503360 length0061 length0354 length0600 (by decide +kernel)
private def length0757 : Attained :=
  makeLength 174 1658880 length0007 length0712 length0600 (by decide +kernel)
private def length0758 : Attained :=
  makeLength 174 (2^20*3^7*5^2*7) length0462 length0757 length0702 (by decide +kernel)
private def length0759 : Attained :=
  makeLength 174 (2^19*3^7*5*7*17) length0696 length0696 length0757 (by decide +kernel)
private def length0760 : Attained :=
  makeLength 174 (2^16*3^7*5^2*7*29) length0756 length0545 length0705 (by decide +kernel)
private def length0761 : Attained :=
  makeLength 174 (2^34*3^15*5^5*7^2) length0691 length0727 length0760 (by decide +kernel)
private def length0762 : Attained :=
  makeLength 174 (2^37*3^15*5^2*7^2*17) length0750 length0759 length0760 (by decide +kernel)
private def length0763 : Attained :=
  makeLength 174 (2^34*3^15*5^4*7^3) length0697 length0760 length0711 (by decide +kernel)
private def length0764 : Attained :=
  makeLength 174 (2^71*3^31*5^6*7^5) length0745 length0761 length0761 (by decide +kernel)
private def length0765 : Attained :=
  makeLength 174 (2^145*3^63*5^8*7^11) length0754 length0764 length0764 (by decide +kernel)
private def length0766 : Attained :=
  makeLength 174 998784 length0234 length0442 length0602 (by decide +kernel)
private def length0767 : Attained :=
  makeLength 174 1498176 length0177 length0602 length0418 (by decide +kernel)
private def length0768 : Attained :=
  makeLength 174 1997568 length0602 length0602 length0508 (by decide +kernel)
private def length0769 : Attained :=
  makeLength 174 2937600 length0602 length0181 length0194 (by decide +kernel)
private def length0770 : Attained :=
  makeLength 174 (2^17*3^7*5*7*13) length0276 length0695 length0766 (by decide +kernel)
private def length0771 : Attained :=
  makeLength 174 (2^18*3^7*5*7*17) length0652 length0733 length0696 (by decide +kernel)
private def length0772 : Attained :=
  makeLength 174 (2^19*3^7*5*7*13) length0511 length0702 length0768 (by decide +kernel)
private def length0773 : Attained :=
  makeLength 174 (2^17*3^7*5^2*7*13) length0110 length0731 length0769 (by decide +kernel)
private def length0774 : Attained :=
  makeLength 174 (2^16*3^7*5*7*13*17) length0767 length0189 length0715 (by decide +kernel)
private def length0775 : Attained :=
  makeLength 174 (2^35*3^16*5^2*7^3) length0770 length0697 length0429 (by decide +kernel)
private def length0776 : Attained :=
  makeLength 174 (2^35*3^15*5*7^2*13^2) length0770 length0717 length0751 (by decide +kernel)
private def length0777 : Attained :=
  makeLength 174 (2^36*3^16*5^2*7^3) length0770 length0758 length0719 (by decide +kernel)
private def length0778 : Attained :=
  makeLength 174 (2^39*3^16*5^2*7^2) length0737 length0773 length0709 (by decide +kernel)
private def length0779 : Attained :=
  makeLength 174 (2^37*3^16*5^2*7^3) length0404 length0720 length0774 (by decide +kernel)
private def length0780 : Attained :=
  makeLength 174 (2^71*3^31*5^4*7^6) length0775 length0744 length0745 (by decide +kernel)
private def length0781 : Attained :=
  makeLength 174 (2^74*3^31*5^3*7^6) length0743 length0777 length0752 (by decide +kernel)
private def length0782 : Attained :=
  makeLength 174 (2^73*3^31*5^3*7^5*17) length0776 length0776 length0752 (by decide +kernel)
private def length0783 : Attained :=
  makeLength 174 2808 (sourceLength 45) (sourceLength 130) (sourceLength 149) (by decide +kernel)
private def length0784 : Attained :=
  makeLength 174 3600 length0137 (sourceLength 100) (sourceLength 170) (by decide +kernel)
private def length0785 : Attained :=
  makeLength 174 1002240 length0109 length0669 length0424 (by decide +kernel)
private def length0786 : Attained :=
  makeLength 174 1036800 length0027 length0354 length0784 (by decide +kernel)
private def length0787 : Attained :=
  makeLength 174 (2^21*3^7*5*7) length0746 length0786 length0445 (by decide +kernel)
private def length0788 : Attained :=
  makeLength 174 (2^17*3^8*5*7*13) length0652 length0785 length0693 (by decide +kernel)
private def length0789 : Attained :=
  makeLength 174 (2^17*3^8*5^3*7) length0785 length0189 length0749 (by decide +kernel)
private def length0790 : Attained :=
  makeLength 174 (2^39*3^15*5^2*7^2) length0732 length0787 length0697 (by decide +kernel)
private def length0791 : Attained :=
  makeLength 174 (2^38*3^15*5^3*7^2) length0787 length0706 length0771 (by decide +kernel)
private def length0792 : Attained :=
  makeLength 174 (2^34*3^17*5^2*7^2*13) length0710 length0718 length0788 (by decide +kernel)
private def length0793 : Attained :=
  makeLength 174 (2^35*3^15*5^3*7^2*13) length0770 length0759 length0789 (by decide +kernel)
private def length0794 : Attained :=
  makeLength 174 (2^36*3^15*5^3*7^3) length0716 length0771 length0788 (by decide +kernel)
private def length0795 : Attained :=
  makeLength 174 (2^35*3^15*5^2*7^2*13^2) length0788 length0772 length0773 (by decide +kernel)
private def length0796 : Attained :=
  makeLength 174 (2^73*3^32*5^4*7^5) length0790 length0723 length0793 (by decide +kernel)
private def length0797 : Attained :=
  makeLength 174 (2^74*3^32*5^4*7^5) length0700 length0793 length0793 (by decide +kernel)
private def length0798 : Attained :=
  makeLength 174 (2^73*3^31*5^4*7^6) length0777 length0753 length0794 (by decide +kernel)
private def length0799 : Attained :=
  makeLength 174 (2^76*3^31*5^4*7^5) length0791 length0762 length0779 (by decide +kernel)
private def length0800 : Attained :=
  makeLength 174 (2^71*3^32*5^4*7^5*13) length0742 length0795 length0728 (by decide +kernel)
private def length0801 : Attained :=
  makeLength 174 (2^144*3^63*5^8*7^11) length0780 length0797 length0764 (by decide +kernel)
private def length0802 : Attained :=
  makeLength 174 (2^149*3^63*5^6*7^11) length0781 length0797 length0799 (by decide +kernel)
private def length0803 : Attained :=
  makeLength 174 (2^145*3^64*5^6*7^11*13) length0755 length0764 length0800 (by decide +kernel)
private def length0804 : Attained :=
  makeLength 174 (2^293*3^127*5^13*7^22) length0802 length0765 length0803 (by decide +kernel)
private def length0805 : Attained :=
  makeLength 174 6240 (sourceLength 104) (sourceLength 122) (sourceLength 174) (by decide +kernel)
private def length0806 : Attained :=
  makeLength 174 1202688 length0783 length0354 length0805 (by decide +kernel)
private def length0807 : Attained :=
  makeLength 174 (2^18*3^7*5*7*13) length0511 length0695 length0806 (by decide +kernel)
private def length0808 : Attained :=
  makeLength 174 (2^36*3^15*5^2*7^2*17) length0737 length0716 length0807 (by decide +kernel)
private def length0809 : Attained :=
  makeLength 174 (2^36*3^15*5*7^2*13^2) length0807 length0751 length0751 (by decide +kernel)
private def length0810 : Attained :=
  makeLength 174 (2^71*3^32*5^5*7^5) length0808 length0792 length0763 (by decide +kernel)
private def length0811 : Attained :=
  makeLength 174 (2^73*3^31*5^5*7^5) length0808 length0722 length0753 (by decide +kernel)
private def length0812 : Attained :=
  makeLength 174 (2^74*3^31*5^3*7^5*17) length0752 length0778 length0809 (by decide +kernel)
private def length0813 : Attained :=
  makeLength 174 (2^147*3^63*5^7*7^11) length0782 length0811 length0755 (by decide +kernel)
private def length0814 : Attained :=
  makeLength 174 (2^143*3^63*5^10*7^10) length0810 length0811 length0764 (by decide +kernel)
private def length0815 : Attained :=
  makeLength 174 (2^148*3^64*5^6*7^11) length0796 length0812 length0798 (by decide +kernel)
private def length0816 : Attained :=
  makeLength 174 (2^290*3^127*5^14*7^22) length0801 length0801 length0813 (by decide +kernel)
private def length0817 : Attained :=
  makeLength 174 (2^289*3^127*5^16*7^21) length0801 length0814 length0814 (by decide +kernel)
private def length0818 : Attained :=
  makeLength 174 (2^290*3^127*5^12*7^21*17*31) length0814 length0814 length0815 (by decide +kernel)
private def length0819 : Attained :=
  makeLength 174 (2^582*3^255*5^26*7^44) length0816 length0816 length0804 (by decide +kernel)
private def length0820 : Attained :=
  makeLength 174 (2^581*3^255*5^28*7^43) length0816 length0817 length0817 (by decide +kernel)
private def length0821 : Attained :=
  makeLength 174 (2^582*3^255*5^24*7^43*17*31) length0817 length0817 length0818 (by decide +kernel)
private def length0822 : Attained :=
  makeLength 174 (2^1165*3^511*5^52*7^87) length0819 length0820 length0820 (by decide +kernel)
private def length0823 : Attained :=
  makeLength 174 (2^1166*3^511*5^48*7^87*17*31) length0820 length0820 length0821 (by decide +kernel)
private def length0824 : Attained :=
  makeLength 174 (2^2334*3^1023*5^96*7^175*17*31) length0822 length0822 length0823 (by decide +kernel)
private def length0825 : Attained :=
  makeLength 185 5400 length0137 length0009 length0016 (by decide +kernel)
private def length0826 : Attained :=
  makeLength 185 3456 (sourceLength 72) length0067 length0009 (by decide +kernel)
private def length0827 : Attained :=
  makeLength 185 5616 (sourceLength 78) length0019 length0147 (by decide +kernel)
private def length0828 : Attained :=
  makeLength 185 1741824 length0131 length0088 length0126 (by decide +kernel)
private def length0829 : Attained :=
  makeLength 185 (2^21*3^7*7^3) length0400 length0694 length0694 (by decide +kernel)
private def length0830 : Attained :=
  makeLength 185 3628800 length0185 length0613 length0825 (by decide +kernel)
private def length0831 : Attained :=
  makeLength 185 1088640 length0234 length0368 length0088 (by decide +kernel)
private def length0832 : Attained :=
  makeLength 185 (2^17*3^7*5^3*7^2) length0545 length0545 length0830 (by decide +kernel)
private def length0833 : Attained :=
  makeLength 185 3483648 length0174 length0554 length0827 (by decide +kernel)
private def length0834 : Attained :=
  makeLength 185 7257600 length0194 length0613 length0554 (by decide +kernel)
private def length0835 : Attained :=
  makeLength 185 (2^19*3^9*5*7^2) length0427 length0833 length0543 (by decide +kernel)
private def length0836 : Attained :=
  makeLength 185 2709504 length0088 length0414 length0318 (by decide +kernel)
private def length0837 : Attained :=
  makeLength 185 5419008 length0318 length0318 length0724 (by decide +kernel)
private def length0838 : Attained :=
  makeLength 185 (2^18*3^7*7^4) length0477 length0477 length0836 (by decide +kernel)
private def length0839 : Attained :=
  makeLength 185 (2^20*3^7*5*7^3) length0694 length0543 length0837 (by decide +kernel)
private def length0840 : Attained :=
  makeLength 185 5760 (sourceLength 100) (sourceLength 116) length0144 (by decide +kernel)
private def length0841 : Attained :=
  makeLength 185 6720 (sourceLength 116) (sourceLength 116) length0012 (by decide +kernel)
private def length0842 : Attained :=
  makeLength 185 2806272 length0131 length0181 length0354 (by decide +kernel)
private def length0843 : Attained :=
  makeLength 185 3024000 length0413 length0425 length0354 (by decide +kernel)
private def length0844 : Attained :=
  makeLength 185 4838400 length0413 length0433 length0554 (by decide +kernel)
private def length0845 : Attained :=
  makeLength 185 (2^15*3^7*5^4*7^2) length0428 length0694 length0843 (by decide +kernel)
private def length0846 : Attained :=
  makeLength 185 (2^17*3^7*5^2*7^3) length0477 length0843 length0843 (by decide +kernel)
private def length0847 : Attained :=
  makeLength 185 (2^21*3^8*5*7^2) length0694 length0842 length0833 (by decide +kernel)
private def length0848 : Attained :=
  makeLength 185 (2^37*3^15*5^2*7^5) length0832 length0832 length0847 (by decide +kernel)
private def length0849 : Attained :=
  makeLength 185 (2^33*3^15*5^4*7^5) length0550 length0845 length0845 (by decide +kernel)
private def length0850 : Attained :=
  makeLength 185 4284 (sourceLength 85) (sourceLength 104) (sourceLength 117) (by decide +kernel)
private def length0851 : Attained :=
  makeLength 185 2878848 length0286 length0850 length0555 (by decide +kernel)
private def length0852 : Attained :=
  makeLength 185 4626720 length0408 length0850 length0827 (by decide +kernel)
private def length0853 : Attained :=
  makeLength 185 (2^19*3^8*7^3) length0420 length0828 length0851 (by decide +kernel)
private def length0854 : Attained :=
  makeLength 185 (2^14*3^8*5^2*7^2*13) length0463 length0852 length0844 (by decide +kernel)
private def length0855 : Attained :=
  makeLength 185 (2^39*3^17*7^5) length0853 length0835 length0847 (by decide +kernel)
private def length0856 : Attained :=
  makeLength 185 (2^18*3^9*7^3) length0557 length0833 length0830 (by decide +kernel)
private def length0857 : Attained :=
  makeLength 185 (2^20*3^7*5^2*7^2) length0694 length0694 length0731 (by decide +kernel)
private def length0858 : Attained :=
  makeLength 185 4200 (sourceLength 70) (sourceLength 125) (sourceLength 125) (by decide +kernel)
private def length0859 : Attained :=
  makeLength 185 6000 (sourceLength 100) (sourceLength 130) (sourceLength 130) (by decide +kernel)
private def length0860 : Attained :=
  makeLength 185 1935360 length0442 length0413 length0414 (by decide +kernel)
private def length0861 : Attained :=
  makeLength 185 2467584 length0178 length0826 length0566 (by decide +kernel)
private def length0862 : Attained :=
  makeLength 185 6991488 length0556 length0566 length0566 (by decide +kernel)
private def length0863 : Attained :=
  makeLength 185 8225280 length0565 length0565 length0840 (by decide +kernel)
private def length0864 : Attained :=
  makeLength 185 (2^18*3^7*5*7^3) length0445 length0477 length0861 (by decide +kernel)
private def length0865 : Attained :=
  makeLength 185 (2^16*3^7*7^2*13^2) length0420 length0420 length0568 (by decide +kernel)
private def length0866 : Attained :=
  makeLength 185 (2^17*3^8*5*7^3) length0444 length0694 length0851 (by decide +kernel)
private def length0867 : Attained :=
  makeLength 185 (2^16*3^7*7^2*17^2) length0545 length0545 length0861 (by decide +kernel)
private def length0868 : Attained :=
  makeLength 185 (2^18*3^7*5^3*7^2) length0860 length0830 length0570 (by decide +kernel)
private def length0869 : Attained :=
  makeLength 185 (2^34*3^15*5^2*7^6) length0550 length0550 length0866 (by decide +kernel)
private def length0870 : Attained :=
  makeLength 185 (2^38*3^15*5^2*7^5) length0864 length0847 length0868 (by decide +kernel)
private def length0871 : Attained :=
  makeLength 185 (2^69*3^31*5^4*7^11) length0869 length0849 length0849 (by decide +kernel)
private def length0872 : Attained :=
  makeLength 185 3744 (sourceLength 58) (sourceLength 130) (sourceLength 136) (by decide +kernel)
private def length0873 : Attained :=
  makeLength 185 8568 (sourceLength 130) (sourceLength 136) length0138 (by decide +kernel)
private def length0874 : Attained :=
  makeLength 185 4402944 length0296 length0841 length0873 (by decide +kernel)
private def length0875 : Attained :=
  makeLength 185 4717440 length0556 length0354 length0872 (by decide +kernel)
private def length0876 : Attained :=
  makeLength 185 (2^16*3^7*7^3*29) length0426 length0874 length0875 (by decide +kernel)
private def length0877 : Attained :=
  makeLength 185 (2^19*3^7*5*7^3) length0445 length0830 length0874 (by decide +kernel)
private def length0878 : Attained :=
  makeLength 185 (2^17*3^8*7^3*13) length0836 length0843 length0875 (by decide +kernel)
private def length0879 : Attained :=
  makeLength 185 (2^35*3^16*5*7^6) length0550 length0876 length0856 (by decide +kernel)
private def length0880 : Attained :=
  makeLength 185 (2^39*3^15*7^6) length0853 length0829 length0877 (by decide +kernel)
private def length0881 : Attained :=
  makeLength 185 (2^37*3^15*5*7^6) length0829 length0846 length0878 (by decide +kernel)
private def length0882 : Attained :=
  makeLength 185 (2^35*3^15*5^2*7^6) length0866 length0877 length0846 (by decide +kernel)
private def length0883 : Attained :=
  makeLength 185 (2^70*3^31*5^2*7^12) length0869 length0869 length0879 (by decide +kernel)
private def length0884 : Attained :=
  makeLength 185 (2^71*3^31*5^2*7^12) length0879 length0881 length0882 (by decide +kernel)
private def length0885 : Attained :=
  makeLength 185 (2^141*3^63*5^4*7^23) length0883 length0871 length0871 (by decide +kernel)
private def length0886 : Attained :=
  makeLength 185 4368 (sourceLength 73) length0009 (sourceLength 145) (by decide +kernel)
private def length0887 : Attained :=
  makeLength 185 9000 (sourceLength 125) (sourceLength 145) length0531 (by decide +kernel)
private def length0888 : Attained :=
  makeLength 185 5757696 length0556 length0858 length0886 (by decide +kernel)
private def length0889 : Attained :=
  makeLength 185 8176896 length0565 length0886 length0540 (by decide +kernel)
private def length0890 : Attained :=
  makeLength 185 (2^14*3^7*7^2*17^2) length0512 length0512 length0444 (by decide +kernel)
private def length0891 : Attained :=
  makeLength 185 (2^19*3^8*5*7^3) length0861 length0844 length0888 (by decide +kernel)
private def length0892 : Attained :=
  makeLength 185 (2^35*3^15*5*7^6) length0890 length0838 length0854 (by decide +kernel)
private def length0893 : Attained :=
  makeLength 185 (2^35*3^15*5*7^5*13) length0589 length0832 length0867 (by decide +kernel)
private def length0894 : Attained :=
  makeLength 185 (2^71*3^32*5^2*7^11) length0893 length0848 length0879 (by decide +kernel)
private def length0895 : Attained :=
  makeLength 185 8769600 length0600 length0509 length0555 (by decide +kernel)
private def length0896 : Attained :=
  makeLength 185 (2^17*3^7*5^2*7^2*17) length0189 length0863 length0895 (by decide +kernel)
private def length0897 : Attained :=
  makeLength 185 3495744 length0602 length0418 length0850 (by decide +kernel)
private def length0898 : Attained :=
  makeLength 185 2177280 length0368 length0508 length0783 (by decide +kernel)
private def length0899 : Attained :=
  makeLength 185 (2^18*3^8*5^2*7^2) length0898 length0694 length0570 (by decide +kernel)
private def length0900 : Attained :=
  makeLength 185 5110560 length0194 length0668 length0509 (by decide +kernel)
private def length0901 : Attained :=
  makeLength 185 6936 (sourceLength 102) (sourceLength 136) (sourceLength 170) (by decide +kernel)
private def length0902 : Attained :=
  makeLength 185 2830464 length0669 length0872 length0825 (by decide +kernel)
private def length0903 : Attained :=
  makeLength 185 6289920 length0296 length0859 length0901 (by decide +kernel)
private def length0904 : Attained :=
  makeLength 185 (2^17*3^7*7^3*13) length0671 length0568 length0830 (by decide +kernel)
private def length0905 : Attained :=
  makeLength 185 (2^16*3^8*5*7^2*13) length0671 length0545 length0902 (by decide +kernel)
private def length0906 : Attained :=
  makeLength 185 (2^15*3^8*7^2*13^2) length0632 length0900 length0903 (by decide +kernel)
private def length0907 : Attained :=
  makeLength 185 (2^16*3^7*7^3*37) length0672 length0546 length0601 (by decide +kernel)
private def length0908 : Attained :=
  makeLength 185 (2^16*3^9*5*7^3) length0428 length0861 length0902 (by decide +kernel)
private def length0909 : Attained :=
  makeLength 185 (2^16*3^8*7^3*17) length0545 length0568 length0902 (by decide +kernel)
private def length0910 : Attained :=
  makeLength 185 (2^18*3^8*5*7^3) length0672 length0833 length0874 (by decide +kernel)
private def length0911 : Attained :=
  makeLength 185 (2^18*3^7*5*7^2*29) length0671 length0834 length0889 (by decide +kernel)
private def length0912 : Attained :=
  makeLength 185 (2^34*3^16*5*7^6) length0589 length0866 length0907 (by decide +kernel)
private def length0913 : Attained :=
  makeLength 185 (2^34*3^15*5^3*7^5) length0711 length0905 length0877 (by decide +kernel)
private def length0914 : Attained :=
  makeLength 185 (2^36*3^15*5*7^6) length0864 length0904 length0904 (by decide +kernel)
private def length0915 : Attained :=
  makeLength 185 (2^34*3^15*7^5*13^2) length0865 length0904 length0905 (by decide +kernel)
private def length0916 : Attained :=
  makeLength 185 (2^36*3^15*5*7^5*13) length0865 length0907 length0899 (by decide +kernel)
private def length0917 : Attained :=
  makeLength 185 (2^34*3^17*5*7^6) length0853 length0908 length0909 (by decide +kernel)
private def length0918 : Attained :=
  makeLength 185 (2^37*3^15*5^3*7^5) length0857 length0910 length0911 (by decide +kernel)
private def length0919 : Attained :=
  makeLength 185 (2^69*3^31*5^2*7^12) length0912 length0914 length0869 (by decide +kernel)
private def length0920 : Attained :=
  makeLength 185 (2^69*3^32*5^3*7^11) length0913 length0916 length0917 (by decide +kernel)
private def length0921 : Attained :=
  makeLength 185 10092 (sourceLength 145) (sourceLength 145) (sourceLength 174) (by decide +kernel)
private def length0922 : Attained :=
  makeLength 185 4088448 length0296 length0540 length0805 (by decide +kernel)
private def length0923 : Attained :=
  makeLength 185 4959360 length0109 length0921 length0921 (by decide +kernel)
private def length0924 : Attained :=
  makeLength 185 7862400 length0354 length0805 length0887 (by decide +kernel)
private def length0925 : Attained :=
  makeLength 185 (2^17*3^7*7^2*13^2) length0445 length0922 length0875 (by decide +kernel)
private def length0926 : Attained :=
  makeLength 185 (2^16*3^8*5^3*7^2) length0831 length0844 length0923 (by decide +kernel)
private def length0927 : Attained :=
  makeLength 185 (2^15*3^8*5^2*7^2*13) length0428 length0923 length0903 (by decide +kernel)
private def length0928 : Attained :=
  makeLength 185 (2^16*3^8*7^2*13^2) length0409 length0924 length0889 (by decide +kernel)
private def length0929 : Attained :=
  makeLength 185 (2^38*3^16*5*7^5) length0853 length0832 length0925 (by decide +kernel)
private def length0930 : Attained :=
  makeLength 185 (2^35*3^17*5^2*7^5) length0866 length0926 length0926 (by decide +kernel)
private def length0931 : Attained :=
  makeLength 185 (2^33*3^16*5^2*7^5*13) length0877 length0845 length0927 (by decide +kernel)
private def length0932 : Attained :=
  makeLength 185 (2^37*3^15*5*7^5*17) length0925 length0925 length0847 (by decide +kernel)
private def length0933 : Attained :=
  makeLength 185 (2^71*3^31*5*7^11*17) length0915 length0915 length0929 (by decide +kernel)
private def length0934 : Attained :=
  makeLength 185 (2^72*3^32*5^2*7^11) length0893 length0870 length0930 (by decide +kernel)
private def length0935 : Attained :=
  makeLength 185 (2^69*3^32*5^2*7^11*13) length0881 length0849 length0931 (by decide +kernel)
private def length0936 : Attained :=
  makeLength 185 (2^140*3^63*5^4*7^23) length0919 length0934 length0871 (by decide +kernel)
private def length0937 : Attained :=
  makeLength 185 9744 (sourceLength 136) (sourceLength 145) (sourceLength 183) (by decide +kernel)
private def length0938 : Attained :=
  makeLength 185 3290112 length0433 length0840 length0937 (by decide +kernel)
private def length0939 : Attained :=
  makeLength 185 (2^17*3^7*5*7^2*13) length0511 length0938 length0830 (by decide +kernel)
private def length0940 : Attained :=
  makeLength 185 (2^15*3^7*5*7^2*17^2) length0938 length0897 length0897 (by decide +kernel)
private def length0941 : Attained :=
  makeLength 185 (2^35*3^15*5^2*7^5*13) length0939 length0891 length0896 (by decide +kernel)
private def length0942 : Attained :=
  makeLength 185 (2^37*3^15*7^6*13) length0906 length0839 length0940 (by decide +kernel)
private def length0943 : Attained :=
  makeLength 185 (2^71*3^31*5^3*7^11) length0892 length0941 length0932 (by decide +kernel)
private def length0944 : Attained :=
  makeLength 185 (2^75*3^32*5*7^11) length0855 length0942 length0918 (by decide +kernel)
private def length0945 : Attained :=
  makeLength 185 (2^145*3^63*5^2*7^23) length0943 length0943 length0944 (by decide +kernel)
private def length0946 : Attained :=
  makeLength 185 (2^139*3^63*5^6*7^22) length0920 length0943 length0871 (by decide +kernel)
private def length0947 : Attained :=
  makeLength 185 (2^281*3^127*5^8*7^45) length0936 length0946 length0946 (by decide +kernel)
private def length0948 : Attained :=
  makeLength 185 3900 (sourceLength 75) (sourceLength 130) (sourceLength 185) (by decide +kernel)
private def length0949 : Attained :=
  makeLength 185 4209408 length0126 length0948 length0509 (by decide +kernel)
private def length0950 : Attained :=
  makeLength 185 (2^16*3^7*5*7^3*13) length0843 length0949 length0862 (by decide +kernel)
private def length0951 : Attained :=
  makeLength 185 (2^35*3^15*7^6*17) length0864 length0909 length0950 (by decide +kernel)
private def length0952 : Attained :=
  makeLength 185 (2^35*3^15*7^5*13^2) length0939 length0950 length0928 (by decide +kernel)
private def length0953 : Attained :=
  makeLength 185 (2^73*3^31*5*7^12) length0880 length0951 length0951 (by decide +kernel)
private def length0954 : Attained :=
  makeLength 185 (2^72*3^31*5*7^11*17) length0951 length0929 length0952 (by decide +kernel)
private def length0955 : Attained :=
  makeLength 185 (2^143*3^63*5^3*7^23) length0933 length0943 length0953 (by decide +kernel)
private def length0956 : Attained :=
  makeLength 185 (2^144*3^64*5^2*7^23) length0894 length0954 length0884 (by decide +kernel)
private def length0957 : Attained :=
  makeLength 185 (2^141*3^64*5^2*7^23*13) length0953 length0871 length0935 (by decide +kernel)
private def length0958 : Attained :=
  makeLength 185 (2^282*3^127*5^6*7^46) length0936 length0936 length0955 (by decide +kernel)
private def length0959 : Attained :=
  makeLength 185 (2^285*3^127*5^5*7^46) length0945 length0885 length0957 (by decide +kernel)
private def length0960 : Attained :=
  makeLength 185 (2^282*3^127*5^4*7^45*17*31) length0946 length0946 length0956 (by decide +kernel)
private def length0961 : Attained :=
  makeLength 185 (2^566*3^255*5^10*7^92) length0958 length0958 length0959 (by decide +kernel)
private def length0962 : Attained :=
  makeLength 185 (2^565*3^255*5^12*7^91) length0958 length0947 length0947 (by decide +kernel)
private def length0963 : Attained :=
  makeLength 185 (2^566*3^255*5^8*7^91*17*31) length0947 length0947 length0960 (by decide +kernel)
private def length0964 : Attained :=
  makeLength 185 (2^1133*3^511*5^20*7^183) length0961 length0962 length0962 (by decide +kernel)
private def length0965 : Attained :=
  makeLength 185 (2^1134*3^511*5^16*7^183*17*31) length0962 length0962 length0963 (by decide +kernel)
private def length0966 : Attained :=
  makeLength 185 (2^2270*3^1023*5^32*7^367*17*31) length0964 length0964 length0965 (by decide +kernel)
private def length0967 : Attained :=
  makeLength 195 7344 (sourceLength 102) length0016 length0069 (by decide +kernel)
private def length0968 : Attained :=
  makeLength 195 7741440 length0275 length0613 length0724 (by decide +kernel)
private def length0969 : Attained :=
  makeLength 195 6048000 length0354 length0354 length0613 (by decide +kernel)
private def length0970 : Attained :=
  makeLength 195 (2^17*3^7*5*7^4) length0836 length0851 length0851 (by decide +kernel)
private def length0971 : Attained :=
  makeLength 195 (2^20*3^7*7^4) length0558 length0558 length0837 (by decide +kernel)
private def length0972 : Attained :=
  makeLength 195 (2^19*3^7*5^2*7^3) length0558 length0969 length0969 (by decide +kernel)
private def length0973 : Attained :=
  makeLength 195 2540160 length0461 length0561 length0561 (by decide +kernel)
private def length0974 : Attained :=
  makeLength 195 (2^16*3^7*5*7^4) length0400 length0973 length0851 (by decide +kernel)
private def length0975 : Attained :=
  makeLength 195 (2^16*3^9*7^4) length0973 length0973 length0547 (by decide +kernel)
private def length0976 : Attained :=
  makeLength 195 4233600 length0425 length0318 length0858 (by decide +kernel)
private def length0977 : Attained :=
  makeLength 195 8467200 length0858 length0858 length0554 (by decide +kernel)
private def length0978 : Attained :=
  makeLength 195 8112 (sourceLength 130) (sourceLength 130) length0069 (by decide +kernel)
private def length0979 : Attained :=
  makeLength 195 6096384 length0394 length0443 length0554 (by decide +kernel)
private def length0980 : Attained :=
  makeLength 195 (2^18*3^7*7^3*13) length0445 length0570 length0570 (by decide +kernel)
private def length0981 : Attained :=
  makeLength 195 (2^16*3^8*5^2*7^3) length0860 length0569 length0569 (by decide +kernel)
private def length0982 : Attained :=
  makeLength 195 8709120 length0872 length0554 length0967 (by decide +kernel)
private def length0983 : Attained :=
  makeLength 195 (2^16*3^7*7^4*17) length0851 length0976 length0874 (by decide +kernel)
private def length0984 : Attained :=
  makeLength 195 (2^16*3^7*5^3*7^3) length0843 length0570 length0875 (by decide +kernel)
private def length0985 : Attained :=
  makeLength 195 (2^18*3^7*5*7^4) length0558 length0874 length0874 (by decide +kernel)
private def length0986 : Attained :=
  makeLength 195 (2^22*3^8*7^3) length0568 length0968 length0982 (by decide +kernel)
private def length0987 : Attained :=
  makeLength 195 (2^34*3^16*7^8) length0975 length0970 length0983 (by decide +kernel)
private def length0988 : Attained :=
  makeLength 195 (2^35*3^15*5^2*7^7) length0970 length0984 length0984 (by decide +kernel)
private def length0989 : Attained :=
  makeLength 195 (2^35*3^15*5*7^8) length0971 length0983 length0983 (by decide +kernel)
private def length0990 : Attained :=
  makeLength 195 8064 (sourceLength 116) (sourceLength 140) length0010 (by decide +kernel)
private def length0991 : Attained :=
  makeLength 195 8400 (sourceLength 130) (sourceLength 140) length0016 (by decide +kernel)
private def length0992 : Attained :=
  makeLength 195 5806080 length0275 length0827 length0991 (by decide +kernel)
private def length0993 : Attained :=
  makeLength 195 (2^18*3^7*5^2*7^3) length0477 length0992 length0969 (by decide +kernel)
private def length0994 : Attained :=
  makeLength 195 (2^39*3^15*7^7) length0993 length0993 length0986 (by decide +kernel)
private def length0995 : Attained :=
  makeLength 195 6552 (sourceLength 91) (sourceLength 145) length0531 (by decide +kernel)
private def length0996 : Attained :=
  makeLength 195 7140 (sourceLength 111) (sourceLength 136) (sourceLength 145) (by decide +kernel)
private def length0997 : Attained :=
  makeLength 195 1886976 length0072 length0540 length0631 (by decide +kernel)
private def length0998 : Attained :=
  makeLength 195 4354560 length0508 length0443 length0827 (by decide +kernel)
private def length0999 : Attained :=
  makeLength 195 6350400 length0533 length0858 length0996 (by decide +kernel)
private def length1000 : Attained :=
  makeLength 195 6773760 length0318 length0886 length0886 (by decide +kernel)
private def length1001 : Attained :=
  makeLength 195 7197120 length0561 length0850 length0631 (by decide +kernel)
private def length1002 : Attained :=
  makeLength 195 10160640 length0858 length0631 length0017 (by decide +kernel)
private def length1003 : Attained :=
  makeLength 195 10221120 length0509 length0509 length0995 (by decide +kernel)
private def length1004 : Attained :=
  makeLength 195 (2^18*3^8*7^4) length0547 length0558 length0888 (by decide +kernel)
private def length1005 : Attained :=
  makeLength 195 (2^17*3^8*5^2*7^3) length0569 length0998 length1001 (by decide +kernel)
private def length1006 : Attained :=
  makeLength 195 (2^16*3^7*5^2*7^4) length0976 length0976 length1000 (by decide +kernel)
private def length1007 : Attained :=
  makeLength 195 (2^17*3^7*5^3*7^3) length0570 length0969 length1000 (by decide +kernel)
private def length1008 : Attained :=
  makeLength 195 (2^18*3^7*5*7^3*17) length0888 length0992 length0889 (by decide +kernel)
private def length1009 : Attained :=
  makeLength 195 (2^34*3^15*5^2*7^7) length0974 length0891 length0984 (by decide +kernel)
private def length1010 : Attained :=
  makeLength 195 (2^33*3^16*5*7^8) length1004 length0983 length1006 (by decide +kernel)
private def length1011 : Attained :=
  makeLength 195 7200 (sourceLength 104) (sourceLength 146) length0016 (by decide +kernel)
private def length1012 : Attained :=
  makeLength 195 3066336 length0178 length0194 length0668 (by decide +kernel)
private def length1013 : Attained :=
  makeLength 195 5503680 length0668 length0561 length0858 (by decide +kernel)
private def length1014 : Attained :=
  makeLength 195 6216 (sourceLength 85) (sourceLength 148) (sourceLength 159) (by decide +kernel)
private def length1015 : Attained :=
  makeLength 195 6426 (sourceLength 153) (sourceLength 159) length0013 (by decide +kernel)
private def length1016 : Attained :=
  makeLength 195 5080320 length0296 length0554 length1014 (by decide +kernel)
private def length1017 : Attained :=
  makeLength 195 9906624 length0346 length1015 length0995 (by decide +kernel)
private def length1018 : Attained :=
  makeLength 195 12579840 length0565 length1014 length1011 (by decide +kernel)
private def length1019 : Attained :=
  makeLength 195 (2^15*3^8*7^3*13^2) length0568 length1017 length1003 (by decide +kernel)
private def length1020 : Attained :=
  makeLength 195 5070 (sourceLength 65) length0069 (sourceLength 169) (by decide +kernel)
private def length1021 : Attained :=
  makeLength 195 6132672 length0424 length1020 length1020 (by decide +kernel)
private def length1022 : Attained :=
  makeLength 195 (2^15*3^7*7^3*13^2) length0420 length1013 length1021 (by decide +kernel)
private def length1023 : Attained :=
  makeLength 195 (2^33*3^15*5*7^7*17) length1022 length1022 length0983 (by decide +kernel)
private def length1024 : Attained :=
  makeLength 195 (2^68*3^31*5^2*7^15) length1009 length1023 length1010 (by decide +kernel)
private def length1025 : Attained :=
  makeLength 195 3204 (sourceLength 89) (sourceLength 97) (sourceLength 170) (by decide +kernel)
private def length1026 : Attained :=
  makeLength 195 13982976 length0433 length0901 length0873 (by decide +kernel)
private def length1027 : Attained :=
  makeLength 195 (2^17*3^7*5*7^3*17) length0997 length1018 length1026 (by decide +kernel)
private def length1028 : Attained :=
  makeLength 195 (2^36*3^15*7^7*13) length0980 length1027 length1027 (by decide +kernel)
private def length1029 : Attained :=
  makeLength 195 (2^34*3^16*5^2*7^7) length0981 length1027 length1006 (by decide +kernel)
private def length1030 : Attained :=
  makeLength 195 6300 (sourceLength 102) (sourceLength 125) (sourceLength 173) (by decide +kernel)
private def length1031 : Attained :=
  makeLength 195 12954816 length0850 length1030 length0995 (by decide +kernel)
private def length1032 : Attained :=
  makeLength 195 8880 (sourceLength 122) (sourceLength 148) (sourceLength 174) (by decide +kernel)
private def length1033 : Attained :=
  makeLength 195 4064256 length0109 length0873 length1032 (by decide +kernel)
private def length1034 : Attained :=
  makeLength 195 7160832 length0181 length0995 length1032 (by decide +kernel)
private def length1035 : Attained :=
  makeLength 195 (2^16*3^7*5*7^3*17) length0851 length0731 length0922 (by decide +kernel)
private def length1036 : Attained :=
  makeLength 195 (2^17*3^9*7^4) length0547 length1033 length1016 (by decide +kernel)
private def length1037 : Attained :=
  makeLength 195 (2^15*3^9*5*7^4) length1033 length0999 length1017 (by decide +kernel)
private def length1038 : Attained :=
  makeLength 195 (2^16*3^7*7^3*13^2) length0922 length0874 length0875 (by decide +kernel)
private def length1039 : Attained :=
  makeLength 195 (2^20*3^8*5*7^3) length1033 length0969 length0889 (by decide +kernel)
private def length1040 : Attained :=
  makeLength 195 (2^34*3^15*7^7*13) length0904 length1035 length1035 (by decide +kernel)
private def length1041 : Attained :=
  makeLength 195 (2^33*3^15*5^3*7^7) length1035 length0984 length0985 (by decide +kernel)
private def length1042 : Attained :=
  makeLength 195 (2^34*3^15*5*7^7*17) length0983 length0891 length1038 (by decide +kernel)
private def length1043 : Attained :=
  makeLength 195 (2^35*3^15*5*7^7*17) length1038 length1038 length1039 (by decide +kernel)
private def length1044 : Attained :=
  makeLength 195 10920 (sourceLength 149) length0069 (sourceLength 175) (by decide +kernel)
private def length1045 : Attained :=
  makeLength 195 11515392 length0318 length0873 length1044 (by decide +kernel)
private def length1046 : Attained :=
  makeLength 195 (2^20*3^8*7^4) length0979 length1000 length1045 (by decide +kernel)
private def length1047 : Attained :=
  makeLength 195 (2^20*3^7*5*7^4) length0837 length1002 length1045 (by decide +kernel)
private def length1048 : Attained :=
  makeLength 195 (2^37*3^15*7^7*13) length0980 length1046 length1008 (by decide +kernel)
private def length1049 : Attained :=
  makeLength 195 (2^70*3^31*5*7^15) length0987 length1042 length1048 (by decide +kernel)
private def length1050 : Attained :=
  makeLength 195 8736 length0009 (sourceLength 146) (sourceLength 182) (by decide +kernel)
private def length1051 : Attained :=
  makeLength 195 13547520 length0318 length0990 length1050 (by decide +kernel)
private def length1052 : Attained :=
  makeLength 195 17611776 length0858 length0873 length1050 (by decide +kernel)
private def length1053 : Attained :=
  makeLength 195 (2^16*3^8*7^4*13) length0546 length1031 length1051 (by decide +kernel)
private def length1054 : Attained :=
  makeLength 195 (2^34*3^17*5*7^7) length0907 length1007 length1053 (by decide +kernel)
private def length1055 : Attained :=
  makeLength 195 5712 (sourceLength 85) (sourceLength 140) (sourceLength 183) (by decide +kernel)
private def length1056 : Attained :=
  makeLength 195 10980 (sourceLength 136) (sourceLength 169) (sourceLength 183) (by decide +kernel)
private def length1057 : Attained :=
  makeLength 195 8739360 length0418 length0566 length1055 (by decide +kernel)
private def length1058 : Attained :=
  makeLength 195 16450560 length1055 length0840 length0978 (by decide +kernel)
private def length1059 : Attained :=
  makeLength 195 20563200 length0566 length0991 length1056 (by decide +kernel)
private def length1060 : Attained :=
  makeLength 195 (2^15*3^7*5^2*7^3*13) length0999 length1003 length1058 (by decide +kernel)
private def length1061 : Attained :=
  makeLength 195 (2^17*3^7*7^4*13) length1012 length1000 length1057 (by decide +kernel)
private def length1062 : Attained :=
  makeLength 195 (2^19*3^8*7^3*17) length0830 length1052 length1059 (by decide +kernel)
private def length1063 : Attained :=
  makeLength 195 (2^33*3^16*5^2*7^7) length0877 length1037 length1060 (by decide +kernel)
private def length1064 : Attained :=
  makeLength 195 (2^37*3^15*5*7^7) length0980 length1005 length1061 (by decide +kernel)
private def length1065 : Attained :=
  makeLength 195 (2^33*3^17*7^7*13) length1037 length1019 length1062 (by decide +kernel)
private def length1066 : Attained :=
  makeLength 195 (2^70*3^32*7^15) length1040 length1064 length1054 (by decide +kernel)
private def length1067 : Attained :=
  makeLength 195 (2^67*3^31*5^4*7^14) length1063 length0988 length1041 (by decide +kernel)
private def length1068 : Attained :=
  makeLength 195 (2^68*3^32*7^15*17) length1023 length1028 length1065 (by decide +kernel)
private def length1069 : Attained :=
  makeLength 195 (2^137*3^63*5^4*7^29) length1024 length1067 length1067 (by decide +kernel)
private def length1070 : Attained :=
  makeLength 195 (2^16*3^8*7^3*29) length0545 length0949 length0923 (by decide +kernel)
private def length1071 : Attained :=
  makeLength 195 (2^34*3^15*7^7*29) length1070 length0983 length0972 (by decide +kernel)
private def length1072 : Attained :=
  makeLength 195 (2^69*3^31*7^15*13) length1071 length1028 length1029 (by decide +kernel)
private def length1073 : Attained :=
  makeLength 195 (2^140*3^63*5*7^30) length1049 length1072 length1072 (by decide +kernel)
private def length1074 : Attained :=
  makeLength 195 10080 (sourceLength 140) (sourceLength 194) length0147 (by decide +kernel)
private def length1075 : Attained :=
  makeLength 195 8128512 length0286 length0937 length1074 (by decide +kernel)
private def length1076 : Attained :=
  makeLength 195 (2^19*3^7*7^3*13) length0445 length1075 length0863 (by decide +kernel)
private def length1077 : Attained :=
  makeLength 195 2436 (sourceLength 29) (sourceLength 182) (sourceLength 195) (by decide +kernel)
private def length1078 : Attained :=
  makeLength 195 6132 (sourceLength 73) (sourceLength 170) (sourceLength 195) (by decide +kernel)
private def length1079 : Attained :=
  makeLength 195 3507840 length1077 length1025 length0613 (by decide +kernel)
private def length1080 : Attained :=
  makeLength 195 6604416 length1077 length0555 length1055 (by decide +kernel)
private def length1081 : Attained :=
  makeLength 195 6943104 length0561 length0858 length1078 (by decide +kernel)
private def length1082 : Attained :=
  makeLength 195 (2^17*3^7*7^3*29) length0997 length0843 length1079 (by decide +kernel)
private def length1083 : Attained :=
  makeLength 195 (2^16*3^8*5*7^4) length0484 length1000 length1081 (by decide +kernel)
private def length1084 : Attained :=
  makeLength 195 (2^16*3^8*7^3*37) length0420 length1081 length1034 (by decide +kernel)
private def length1085 : Attained :=
  makeLength 195 (2^16*3^7*5*7^4*13) length1080 length1081 length0977 (by decide +kernel)
private def length1086 : Attained :=
  makeLength 195 (2^35*3^15*7^7*13) length1082 length1076 length1005 (by decide +kernel)
private def length1087 : Attained :=
  makeLength 195 (2^34*3^17*7^8) length1083 length1083 length1036 (by decide +kernel)
private def length1088 : Attained :=
  makeLength 195 (2^34*3^15*5*7^7*13) length1076 length1084 length1006 (by decide +kernel)
private def length1089 : Attained :=
  makeLength 195 (2^37*3^16*7^8) length0983 length1085 length1047 (by decide +kernel)
private def length1090 : Attained :=
  makeLength 195 (2^69*3^32*5*7^15) length1009 length1028 length1087 (by decide +kernel)
private def length1091 : Attained :=
  makeLength 195 (2^72*3^32*7^15) length0994 length1088 length1088 (by decide +kernel)
private def length1092 : Attained :=
  makeLength 195 (2^70*3^31*7^15*13) length1086 length1042 length1042 (by decide +kernel)
private def length1093 : Attained :=
  makeLength 195 (2^70*3^31*5^2*7^15) length1088 length0989 length1029 (by decide +kernel)
private def length1094 : Attained :=
  makeLength 195 (2^71*3^31*7^15*13) length1086 length1089 length1043 (by decide +kernel)
private def length1095 : Attained :=
  makeLength 195 (2^138*3^63*5^2*7^30) length1024 length1024 length1090 (by decide +kernel)
private def length1096 : Attained :=
  makeLength 195 (2^141*3^63*5*7^30) length1049 length1091 length1092 (by decide +kernel)
private def length1097 : Attained :=
  makeLength 195 (2^142*3^64*7^30) length1066 length1093 length1094 (by decide +kernel)
private def length1098 : Attained :=
  makeLength 195 (2^140*3^63*7^30*13) length1024 length1068 length1092 (by decide +kernel)
private def length1099 : Attained :=
  makeLength 195 (2^278*3^127*5^2*7^60) length1095 length1095 length1096 (by decide +kernel)
private def length1100 : Attained :=
  makeLength 195 (2^281*3^127*5*7^60) length1073 length1097 length1098 (by decide +kernel)
private def length1101 : Attained :=
  makeLength 195 (2^277*3^127*5^4*7^59) length1095 length1069 length1069 (by decide +kernel)
private def length1102 : Attained :=
  makeLength 195 (2^278*3^127*7^59*17*31) length1069 length1069 length1097 (by decide +kernel)
private def length1103 : Attained :=
  makeLength 195 (2^558*3^255*5^2*7^120) length1099 length1099 length1100 (by decide +kernel)
private def length1104 : Attained :=
  makeLength 195 (2^557*3^255*5^4*7^119) length1099 length1101 length1101 (by decide +kernel)
private def length1105 : Attained :=
  makeLength 195 (2^558*3^255*7^119*17*31) length1101 length1101 length1102 (by decide +kernel)
private def length1106 : Attained :=
  makeLength 195 (2^1117*3^511*5^4*7^239) length1103 length1104 length1104 (by decide +kernel)
private def length1107 : Attained :=
  makeLength 195 (2^1118*3^511*7^239*17*31) length1104 length1104 length1105 (by decide +kernel)
private def length1108 : Attained :=
  makeLength 195 (2^2238*3^1023*7^479*17*31) length1106 length1106 length1107 (by decide +kernel)
private def length1109 : Attained :=
  makeLength 200 234 (sourceLength 15) (sourceLength 41) (sourceLength 52) (by decide +kernel)
private def length1110 : Attained :=
  makeLength 200 7560 (sourceLength 42) length0154 length0075 (by decide +kernel)
private def length1111 : Attained :=
  makeLength 200 3096576 length0424 length0414 length0544 (by decide +kernel)
private def length1112 : Attained :=
  makeLength 200 4935168 length0194 length0275 length0554 (by decide +kernel)
private def length1113 : Attained :=
  makeLength 200 10886400 length0540 length0554 length0825 (by decide +kernel)
private def length1114 : Attained :=
  makeLength 200 12192768 length0554 length0554 length0017 (by decide +kernel)
private def length1115 : Attained :=
  makeLength 200 7620480 length0850 length0850 length1110 (by decide +kernel)
private def length1116 : Attained :=
  makeLength 200 4523904 length0544 length0561 length0418 (by decide +kernel)
private def length1117 : Attained :=
  makeLength 200 (2^17*3^7*5*7^3*11) length0851 length0543 length1116 (by decide +kernel)
private def length1118 : Attained :=
  makeLength 200 10584000 length0858 length0555 length0555 (by decide +kernel)
private def length1119 : Attained :=
  makeLength 200 7392 (sourceLength 130) (sourceLength 130) (sourceLength 132) (by decide +kernel)
private def length1120 : Attained :=
  makeLength 200 4644864 length0424 length0712 length0443 (by decide +kernel)
private def length1121 : Attained :=
  makeLength 200 9676800 length0318 length0859 length0859 (by decide +kernel)
private def length1122 : Attained :=
  makeLength 200 10838016 length0443 length0724 length0841 (by decide +kernel)
private def length1123 : Attained :=
  makeLength 200 11612160 length0443 length0859 length0978 (by decide +kernel)
private def length1124 : Attained :=
  makeLength 200 12096000 length0433 length0859 length0841 (by decide +kernel)
private def length1125 : Attained :=
  makeLength 200 (2^18*3^8*5^2*7^3) length0830 length0863 length0977 (by decide +kernel)
private def length1126 : Attained :=
  makeLength 200 (2^20*3^7*5^2*7^3) length0558 length1123 length1124 (by decide +kernel)
private def length1127 : Attained :=
  makeLength 200 (2^37*3^15*5^2*7^7) length0985 length1125 length1126 (by decide +kernel)
private def length1128 : Attained :=
  makeLength 200 9240 (sourceLength 137) (sourceLength 137) length0138 (by decide +kernel)
private def length1129 : Attained :=
  makeLength 200 9072000 length0492 length0859 length0996 (by decide +kernel)
private def length1130 : Attained :=
  makeLength 200 9313920 length0556 length0995 length1119 (by decide +kernel)
private def length1131 : Attained :=
  makeLength 200 13208832 length0858 length0995 length0841 (by decide +kernel)
private def length1132 : Attained :=
  makeLength 200 18627840 length0886 length0873 length1128 (by decide +kernel)
private def length1133 : Attained :=
  makeLength 200 (2^19*3^7*5*7^4) length0837 length0888 length0888 (by decide +kernel)
private def length1134 : Attained :=
  makeLength 200 (2^19*3^9*5*7^3) length0543 length1113 length1131 (by decide +kernel)
private def length1135 : Attained :=
  makeLength 200 (2^22*3^7*7^4) length1000 length1000 length1122 (by decide +kernel)
private def length1136 : Attained :=
  makeLength 200 (2^19*3^7*5*7^3*17) length0889 length0889 length1123 (by decide +kernel)
private def length1137 : Attained :=
  makeLength 200 (2^18*3^7*5^2*7^4) length0977 length0977 length1002 (by decide +kernel)
private def length1138 : Attained :=
  makeLength 200 (2^21*3^7*5^2*7^3) length1000 length1124 length1124 (by decide +kernel)
private def length1139 : Attained :=
  makeLength 200 (2^36*3^15*5^2*7^6*11) length1117 length1007 length1125 (by decide +kernel)
private def length1140 : Attained :=
  makeLength 200 (2^36*3^15*5^4*7^6) length1007 length1007 length1125 (by decide +kernel)
private def length1141 : Attained :=
  makeLength 200 (2^38*3^17*5^2*7^6) length1125 length1125 length1134 (by decide +kernel)
private def length1142 : Attained :=
  makeLength 200 (2^38*3^16*5^2*7^7) length1125 length1136 length1137 (by decide +kernel)
private def length1143 : Attained :=
  makeLength 200 13934592 length0443 length1011 length1011 (by decide +kernel)
private def length1144 : Attained :=
  makeLength 200 (2^21*3^9*7^3) length0834 length0834 length1143 (by decide +kernel)
private def length1145 : Attained :=
  makeLength 200 4896 (sourceLength 80) (sourceLength 148) length0018 (by decide +kernel)
private def length1146 : Attained :=
  makeLength 200 17418240 length1145 length1011 length0990 (by decide +kernel)
private def length1147 : Attained :=
  makeLength 200 (2^17*3^9*5^2*7^3) length1129 length1129 length1146 (by decide +kernel)
private def length1148 : Attained :=
  makeLength 200 8636544 length0318 length1014 length0873 (by decide +kernel)
private def length1149 : Attained :=
  makeLength 200 (2^16*3^7*7^3*17^2) length0570 length0862 length1148 (by decide +kernel)
private def length1150 : Attained :=
  makeLength 200 (2^23*3^8*7^3) length1111 length1114 length1018 (by decide +kernel)
private def length1151 : Attained :=
  makeLength 200 7488 (sourceLength 100) length0069 (sourceLength 160) (by decide +kernel)
private def length1152 : Attained :=
  makeLength 200 12265344 length0509 length0555 length1151 (by decide +kernel)
private def length1153 : Attained :=
  makeLength 200 (2^16*3^9*5*7^3*17) length1148 length0982 length1152 (by decide +kernel)
private def length1154 : Attained :=
  makeLength 200 (2^36*3^16*5^2*7^6*13) length0984 length1153 length1138 (by decide +kernel)
private def length1155 : Attained :=
  makeLength 200 14280 (sourceLength 169) (sourceLength 169) length0019 (by decide +kernel)
private def length1156 : Attained :=
  makeLength 200 9360 (sourceLength 116) (sourceLength 170) length1109 (by decide +kernel)
private def length1157 : Attained :=
  makeLength 200 10487232 length0492 length0901 length0996 (by decide +kernel)
private def length1158 : Attained :=
  makeLength 200 (2^17*3^8*5*7^3*11) length0843 length1152 length1026 (by decide +kernel)
private def length1159 : Attained :=
  makeLength 200 (2^19*3^7*5*7^3*13) length0874 length1124 length1026 (by decide +kernel)
private def length1160 : Attained :=
  makeLength 200 (2^19*3^8*5^2*7^3) length0903 length1121 length1002 (by decide +kernel)
private def length1161 : Attained :=
  makeLength 200 (2^35*3^15*5^3*7^6*11) length1007 length1158 length1159 (by decide +kernel)
private def length1162 : Attained :=
  makeLength 200 (2^39*3^15*5^2*7^7) length1133 length1160 length1138 (by decide +kernel)
private def length1163 : Attained :=
  makeLength 200 (2^74*3^31*5^5*7^13) length1140 length1154 length1162 (by decide +kernel)
private def length1164 : Attained :=
  makeLength 200 5304 (sourceLength 65) (sourceLength 173) length0018 (by decide +kernel)
private def length1165 : Attained :=
  makeLength 200 12337920 length0613 length1164 length1014 (by decide +kernel)
private def length1166 : Attained :=
  makeLength 200 (2^18*3^7*5^3*7^3) length0903 length0977 length1165 (by decide +kernel)
private def length1167 : Attained :=
  makeLength 200 (2^18*3^7*5^2*7^3*11) length1121 length1165 length1132 (by decide +kernel)
private def length1168 : Attained :=
  makeLength 200 22643712 length0805 length0967 length1032 (by decide +kernel)
private def length1169 : Attained :=
  makeLength 200 (2^22*3^7*5*7^3) length1120 length1034 length1034 (by decide +kernel)
private def length1170 : Attained :=
  makeLength 200 (2^17*3^7*7^3*13^2) length0874 length0924 length0924 (by decide +kernel)
private def length1171 : Attained :=
  makeLength 200 (2^37*3^16*5^3*7^6) length1039 length1008 length1166 (by decide +kernel)
private def length1172 : Attained :=
  makeLength 200 (2^41*3^15*5^2*7^6) length1039 length1169 length1126 (by decide +kernel)
private def length1173 : Attained :=
  makeLength 200 10710 (sourceLength 148) (sourceLength 153) (sourceLength 175) (by decide +kernel)
private def length1174 : Attained :=
  makeLength 200 12600 (sourceLength 145) (sourceLength 175) length0019 (by decide +kernel)
private def length1175 : Attained :=
  makeLength 200 27518400 length0584 length1173 length1044 (by decide +kernel)
private def length1176 : Attained :=
  makeLength 200 (2^19*3^8*7^3*13) length0903 length1045 length1146 (by decide +kernel)
private def length1177 : Attained :=
  makeLength 200 (2^21*3^8*5*7^3) length1112 length1121 length1045 (by decide +kernel)
private def length1178 : Attained :=
  makeLength 200 (2^40*3^15*5*7^7) length0972 length1176 length1135 (by decide +kernel)
private def length1179 : Attained :=
  makeLength 200 (2^37*3^15*5*7^7*17) length1170 length1170 length1177 (by decide +kernel)
private def length1180 : Attained :=
  makeLength 200 12480 length0069 (sourceLength 178) (sourceLength 178) (by decide +kernel)
private def length1181 : Attained :=
  makeLength 200 16353792 length0886 length1156 length1180 (by decide +kernel)
private def length1182 : Attained :=
  makeLength 200 (2^16*3^7*5*7^3*13*17) length1157 length1118 length1181 (by decide +kernel)
private def length1183 : Attained :=
  makeLength 200 (2^20*3^7*5*7^3*17) length1045 length1123 length1181 (by decide +kernel)
private def length1184 : Attained :=
  makeLength 200 20321280 length1014 length0995 length1050 (by decide +kernel)
private def length1185 : Attained :=
  makeLength 200 (2^16*3^7*5*7^3*13^2) length0924 length1152 length1052 (by decide +kernel)
private def length1186 : Attained :=
  makeLength 200 (2^22*3^8*5*7^3) length1034 length1143 length1052 (by decide +kernel)
private def length1187 : Attained :=
  makeLength 200 (2^19*3^7*5^3*7^3) length0863 length1124 length1051 (by decide +kernel)
private def length1188 : Attained :=
  makeLength 200 (2^37*3^16*5^2*7^7) length1006 length1186 length1182 (by decide +kernel)
private def length1189 : Attained :=
  makeLength 200 (2^76*3^31*5^3*7^14) length1178 length1188 length1179 (by decide +kernel)
private def length1190 : Attained :=
  makeLength 200 11225088 length0413 length1156 length0937 (by decide +kernel)
private def length1191 : Attained :=
  makeLength 200 (2^17*3^7*7^3*17^2) length0888 length1165 length1058 (by decide +kernel)
private def length1192 : Attained :=
  makeLength 200 (2^20*3^8*7^3*13) length0888 length1113 length1190 (by decide +kernel)
private def length1193 : Attained :=
  makeLength 200 (2^18*3^7*5^2*7^3*13) length0903 length1059 length1059 (by decide +kernel)
private def length1194 : Attained :=
  makeLength 200 (2^35*3^17*5*7^6*13) length0878 length1062 length1147 (by decide +kernel)
private def length1195 : Attained :=
  makeLength 200 (2^36*3^15*5*7^6*13^2) length1170 length1170 length1192 (by decide +kernel)
private def length1196 : Attained :=
  makeLength 200 (2^37*3^15*5*7^7*13) length1061 length1166 length1191 (by decide +kernel)
private def length1197 : Attained :=
  makeLength 200 (2^41*3^17*5*7^6) length1150 length1062 length1062 (by decide +kernel)
private def length1198 : Attained :=
  makeLength 200 (2^37*3^16*5^2*7^6*11) length1039 length1167 length1193 (by decide +kernel)
private def length1199 : Attained :=
  makeLength 200 (2^77*3^33*5^2*7^13) length1171 length1171 length1197 (by decide +kernel)
private def length1200 : Attained :=
  makeLength 200 (2^77*3^31*5^2*7^13*11) length1172 length1196 length1198 (by decide +kernel)
private def length1201 : Attained :=
  makeLength 200 (2^74*3^31*5^2*7^13*13^2) length1195 length1196 length1154 (by decide +kernel)
private def length1202 : Attained :=
  makeLength 200 7956 (sourceLength 104) (sourceLength 153) (sourceLength 185) (by decide +kernel)
private def length1203 : Attained :=
  makeLength 200 5963328 length0492 length0948 length0631 (by decide +kernel)
private def length1204 : Attained :=
  makeLength 200 17478720 length0566 length0901 length1202 (by decide +kernel)
private def length1205 : Attained :=
  makeLength 200 (2^19*3^7*7^4*13) length1021 length1051 length1204 (by decide +kernel)
private def length1206 : Attained :=
  makeLength 200 (2^17*3^8*5*7^3*29) length1203 length1168 length1175 (by decide +kernel)
private def length1207 : Attained :=
  makeLength 200 (2^39*3^16*5*7^7) length1144 length1205 length1187 (by decide +kernel)
private def length1208 : Attained :=
  makeLength 200 (2^35*3^15*5^3*7^6*17) length1027 length1206 length1187 (by decide +kernel)
private def length1209 : Attained :=
  makeLength 200 (2^75*3^31*5^3*7^14) length1127 length1207 length1196 (by decide +kernel)
private def length1210 : Attained :=
  makeLength 200 (2^72*3^31*5^4*7^13*13) length1208 length1208 length1142 (by decide +kernel)
private def length1211 : Attained :=
  makeLength 200 (2^72*3^32*5^4*7^13*11) length1141 length1208 length1208 (by decide +kernel)
private def length1212 : Attained :=
  makeLength 200 (2^147*3^63*5^6*7^27*11) length1210 length1210 length1189 (by decide +kernel)
private def length1213 : Attained :=
  makeLength 200 14732928 length0631 length1074 length1155 (by decide +kernel)
private def length1214 : Attained :=
  makeLength 200 (2^16*3^8*7^4*11) length0888 length1130 length1213 (by decide +kernel)
private def length1215 : Attained :=
  makeLength 200 (2^35*3^16*5*7^7*11) length1214 length1007 length1149 (by decide +kernel)
private def length1216 : Attained :=
  makeLength 200 12432 (sourceLength 148) (sourceLength 175) (sourceLength 195) (by decide +kernel)
private def length1217 : Attained :=
  makeLength 200 14196 (sourceLength 169) (sourceLength 182) (sourceLength 195) (by decide +kernel)
private def length1218 : Attained :=
  makeLength 200 12277440 length1077 length1174 length1217 (by decide +kernel)
private def length1219 : Attained :=
  makeLength 200 14394240 length1078 length0996 length1216 (by decide +kernel)
private def length1220 : Attained :=
  makeLength 200 (2^17*3^7*7^4*17) length0546 length1045 length1218 (by decide +kernel)
private def length1221 : Attained :=
  makeLength 200 (2^16*3^8*5^2*7^4) length1115 length0977 length1219 (by decide +kernel)
private def length1222 : Attained :=
  makeLength 200 (2^36*3^15*5*7^7*17) length1220 length1039 length1170 (by decide +kernel)
private def length1223 : Attained :=
  makeLength 200 (2^35*3^15*5^2*7^7*13) length1221 length1185 length1183 (by decide +kernel)
private def length1224 : Attained :=
  makeLength 200 (2^73*3^31*5^2*7^14*11) length1215 length1222 length1223 (by decide +kernel)
private def length1225 : Attained :=
  makeLength 200 (2^72*3^32*5^3*7^13*11) length1194 length1222 length1161 (by decide +kernel)
private def length1226 : Attained :=
  makeLength 200 (2^72*3^31*5^4*7^13*11) length1139 length1208 length1223 (by decide +kernel)
private def length1227 : Attained :=
  makeLength 200 (2^73*3^31*5^2*7^13*17^2) length1222 length1208 length1208 (by decide +kernel)
private def length1228 : Attained :=
  makeLength 200 (2^146*3^63*5^6*7^27*11) length1225 length1209 length1210 (by decide +kernel)
private def length1229 : Attained :=
  makeLength 200 (2^149*3^63*5^5*7^27*11) length1224 length1227 length1201 (by decide +kernel)
private def length1230 : Attained :=
  makeLength 200 (2^145*3^63*5^8*7^26*11) length1226 length1210 length1163 (by decide +kernel)
private def length1231 : Attained :=
  makeLength 200 (2^147*3^64*5^4*7^27*11*13) length1210 length1227 length1211 (by decide +kernel)
private def length1232 : Attained :=
  makeLength 200 (2^294*3^127*5^10*7^54*11^2) length1228 length1228 length1229 (by decide +kernel)
private def length1233 : Attained :=
  makeLength 200 (2^293*3^127*5^12*7^53*11^2) length1228 length1230 length1230 (by decide +kernel)
private def length1234 : Attained :=
  makeLength 200 (2^589*3^255*5^20*7^107*11^4) length1232 length1233 length1233 (by decide +kernel)
private def length1235 : Attained :=
  makeLength 200 4452 (sourceLength 65) (sourceLength 159) (sourceLength 200) (by decide +kernel)
private def length1236 : Attained :=
  makeLength 200 3144960 length0442 length0948 length1235 (by decide +kernel)
private def length1237 : Attained :=
  makeLength 200 (2^17*3^7*5^2*7^3*13) length1236 length1184 length1059 (by decide +kernel)
private def length1238 : Attained :=
  makeLength 200 (2^39*3^16*5^2*7^6) length1027 length1237 length1138 (by decide +kernel)
private def length1239 : Attained :=
  makeLength 200 (2^74*3^31*5^3*7^13*17) length1222 length1238 length1195 (by decide +kernel)
private def length1240 : Attained :=
  makeLength 200 (2^75*3^32*5^4*7^13) length1238 length1208 length1223 (by decide +kernel)
private def length1241 : Attained :=
  makeLength 200 (2^151*3^63*5^4*7^27*11) length1209 length1200 length1240 (by decide +kernel)
private def length1242 : Attained :=
  makeLength 200 (2^150*3^64*5^4*7^27*11) length1199 length1239 length1239 (by decide +kernel)
private def length1243 : Attained :=
  makeLength 200 (2^297*3^127*5^9*7^54*11^2) length1241 length1212 length1231 (by decide +kernel)
private def length1244 : Attained :=
  makeLength 200 (2^294*3^127*5^8*7^53*11^2*17*31) length1230 length1230 length1242 (by decide +kernel)
private def length1245 : Attained :=
  makeLength 200 (2^590*3^255*5^18*7^108*11^4) length1232 length1232 length1243 (by decide +kernel)
private def length1246 : Attained :=
  makeLength 200 (2^590*3^255*5^16*7^107*11^4*17*31) length1233 length1233 length1244 (by decide +kernel)
private def length1247 : Attained :=
  makeLength 200 (2^1181*3^511*5^36*7^215*11^8) length1245 length1234 length1234 (by decide +kernel)
private def length1248 : Attained :=
  makeLength 200 (2^1182*3^511*5^32*7^215*11^8*17*31) length1234 length1234 length1246 (by decide +kernel)
private def length1249 : Attained :=
  makeLength 200 (2^2366*3^1023*5^64*7^431*11^16*17*31) length1247 length1247 length1248 (by decide +kernel)

private def recordLengths : List Attained :=
  [length1249, length1108, length0966, length0824, length0685,
   length0612, length0530, length0460, length0393, length0361,
   length0327, length0282, length0246, length0204, length0171,
   length0136, length0114, length0094, length0066, length0060,
   length0042, length0024, length0014, length0011, length0007,
   length0004, length0002, length0001, (sourceLength 4), (sourceLength 3),
   (sourceLength 2), (sourceLength 1)]

private def selectBound (n : ℕ) : List Attained → ℕ
  | [] => 1
  | a :: l => if a.start ≤ n then a.value else selectBound n l

private theorem selectBound_mem {n : ℕ} (hn : 1 ≤ n) (l : List Attained) :
    Grows n (selectBound n l) := by
  induction l with
  | nil => exact Grows.base (by decide : 0 < 1) hn
  | cons a l ih =>
    rw [selectBound]
    split
    · next h => exact a.proof.mono h
    · exact ih

/-- A piecewise-constant sequence of certified lower bounds. -/
def recordedLowerBound (n : ℕ) : ℕ := selectBound n recordLengths

/-- Each tabulated value is attained, with no assumption that the closure is finite. -/
theorem recordedLowerBound_mem {n : ℕ} (hn : 1 ≤ n) :
    recordedLowerBound n ∈ HeronBeanstalk n :=
  selectBound_mem hn recordLengths
/-! ## Eighth powers from three rounds of integer triangles

These are finite growth mechanisms. They describe particular jumps of the
running maximum without assuming that any finite search was exhaustive.
-/

private theorem emitScaled {n d a b c m q : ℕ} (hd : 0 < d)
    (ha : Grows n (d*a)) (hb : Grows n (d*b)) (hc : Grows n (d*c))
    (e : IsArea a b c (m*q)) : Grows n (m*d^2*q) := by
  rw [show m*d^2*q = d^2*(m*q) by ring]
  exact .area ha hb hc (e.scale hd)

private theorem finishPair {n d : ℕ} (hd : 0 < d)
    (h₁ : Grows n (d*14)) (h₂ : Grows n (d*25)) : Grows n (168*d^2) := by
  rw [Nat.mul_comm]
  exact .area h₁ h₂ h₂ ((by decide +kernel : IsArea 14 25 25 168).scale hd)

/-- The five-length pattern that occurs at n = 26 with d = 6. -/
theorem jump_pattern_26 {n d : ℕ} (hd : 0 < d)
    (h₁ : Grows n (d*14)) (h₂ : Grows n (d*25)) (h₃ : Grows n (d*32))
    (h₄ : Grows n (d*34)) (h₅ : Grows n (d*40)) :
    168*12^6*d^8 ∈ HeronBeanstalk n := by
  have a : Grows n (12*d^2*14) := emitScaled hd h₁ h₂ h₂ (by decide +kernel)
  have b : Grows n (12*d^2*25) := emitScaled hd h₂ h₂ h₅ (by decide +kernel)
  have c : Grows n (12*d^2*40) := emitScaled hd h₃ h₄ h₄ (by decide +kernel)
  change Grows n _
  rw [show 168*12^6*d^8 = 168*(12*(12*d^2)^2)^2 by ring]
  refine finishPair (by positivity) ?_ ?_
  · exact emitScaled (by positivity) a b b (by decide +kernel)
  · exact emitScaled (by positivity) b b c (by decide +kernel)

/-- A second five-length pattern, used at n = 52 with d = 864. -/
theorem jump_pattern_52 {n d : ℕ} (hd : 0 < d)
    (h₁ : Grows n (d*70)) (h₂ : Grows n (d*84)) (h₃ : Grows n (d*125))
    (h₄ : Grows n (d*169)) (h₅ : Grows n (d*200)) :
    168^3*60^4*d^8 ∈ HeronBeanstalk n := by
  have a : Grows n (60*d^2*70) := emitScaled hd h₁ h₃ h₃ (by decide +kernel)
  have b : Grows n (60*d^2*84) := emitScaled hd h₂ h₃ h₄ (by decide +kernel)
  have c : Grows n (60*d^2*125) := emitScaled hd h₃ h₃ h₅ (by decide +kernel)
  change Grows n _
  rw [show 168^3*60^4*d^8 = 168*(168*(60*d^2)^2)^2 by ring]
  refine finishPair (by positivity) ?_ ?_
  · exact emitScaled (by positivity) a a b (by decide +kernel)
  · exact emitScaled (by positivity) a c c (by decide +kernel)

/-- Two choices of each base give the same pair of isosceles areas.
This three-round mechanism recurs among the large records. -/
theorem eighth_power_jump {n d : ℕ} (hd : 0 < d)
    (ha : Grows n (d*350)) (hb : Grows n (d*625))
    (hc : Grows n (d*420) ∨ Grows n (d*560))
    (he : Grows n (d*672) ∨ Grows n (d*1054)) :
    177072*168^6*d^8 ∈ HeronBeanstalk n := by
  have a : Grows n (168*d^2*350) := by
    rcases hc with h | h
    · exact emitScaled hd ha ha h (by decide +kernel)
    · exact emitScaled hd ha ha h (by decide +kernel)
  have b : Grows n (168*d^2*625) := emitScaled hd ha hb hb (by decide +kernel)
  have c : Grows n (168*d^2*1054) := by
    rcases he with h | h
    · exact emitScaled hd hb hb h (by decide +kernel)
    · exact emitScaled hd hb hb h (by decide +kernel)
  have u : Grows n (168*(168*d^2)^2*625) := emitScaled (by positivity) a b b (by decide +kernel)
  have v : Grows n (168*(168*d^2)^2*1054) := emitScaled (by positivity) b b c (by decide +kernel)
  change Grows n _
  rw [show 177072*168^6*d^8 = (168*(168*d^2)^2)^2*177072 by ring]
  exact .area u u v ((by decide +kernel : IsArea 625 625 1054 177072).scale (by positivity))


private theorem attainedAt {n x : ℕ} (a : Attained)
    (h : a.start ≤ n ∧ a.value = x) : Grows n x := by
  rw [← h.2]
  exact a.proof.mono h.1

/-- At each of these endpoints the certified entry has a four-length source
for the eighth-power construction. No claim of maximality is required. -/
theorem recorded_eighth_power_sources {n : ℕ}
    (hn : n ∈ [73, 85, 89, 102, 104, 112, 116, 117, 130, 145, 148, 170, 174, 185, 195, 200]) :
    ∃ d : ℕ, 0 < d ∧ Grows n (d*350) ∧ Grows n (d*625) ∧
      (Grows n (d*420) ∨ Grows n (d*560)) ∧
      (Grows n (d*672) ∨ Grows n (d*1054)) ∧
      recordedLowerBound n = 177072*168^6*d^8 := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · refine ⟨(2^14*3^7), by decide +kernel, ?_, ?_, Or.inl ?_, Or.inl ?_, by decide +kernel⟩
    · exact attainedAt length0102 (by decide +kernel)
    · exact attainedAt length0101 (by decide +kernel)
    · exact attainedAt length0106 (by decide +kernel)
    · exact attainedAt length0111 (by decide +kernel)
  · refine ⟨(2^21*3^15*7), by decide +kernel, ?_, ?_, Or.inr ?_, Or.inr ?_, by decide +kernel⟩
    · exact attainedAt length0159 (by decide +kernel)
    · exact attainedAt length0161 (by decide +kernel)
    · exact attainedAt length0160 (by decide +kernel)
    · exact attainedAt length0168 (by decide +kernel)
  · refine ⟨(2^25*3^15*5^4*7), by decide +kernel, ?_, ?_, Or.inr ?_, Or.inr ?_, by decide +kernel⟩
    · exact attainedAt length0197 (by decide +kernel)
    · exact attainedAt length0198 (by decide +kernel)
    · exact attainedAt length0192 (by decide +kernel)
    · exact attainedAt length0193 (by decide +kernel)
  · refine ⟨(2^48*3^31*7^4), by decide +kernel, ?_, ?_, Or.inl ?_, Or.inl ?_, by decide +kernel⟩
    · exact attainedAt length0231 (by decide +kernel)
    · exact attainedAt length0232 (by decide +kernel)
    · exact attainedAt length0240 (by decide +kernel)
    · exact attainedAt length0241 (by decide +kernel)
  · refine ⟨(2^49*3^31*7^7), by decide +kernel, ?_, ?_, Or.inr ?_, Or.inr ?_, by decide +kernel⟩
    · exact attainedAt length0093 (by decide +kernel)
    · exact attainedAt length0270 (by decide +kernel)
    · exact attainedAt length0279 (by decide +kernel)
    · exact attainedAt length0271 (by decide +kernel)
  · refine ⟨(2^45*3^31*7^9), by decide +kernel, ?_, ?_, Or.inr ?_, Or.inr ?_, by decide +kernel⟩
    · exact attainedAt length0322 (by decide +kernel)
    · exact attainedAt length0310 (by decide +kernel)
    · exact attainedAt length0317 (by decide +kernel)
    · exact attainedAt length0311 (by decide +kernel)
  · refine ⟨(2^41*3^31*7^11), by decide +kernel, ?_, ?_, Or.inr ?_, Or.inr ?_, by decide +kernel⟩
    · exact attainedAt length0351 (by decide +kernel)
    · exact attainedAt length0343 (by decide +kernel)
    · exact attainedAt length0358 (by decide +kernel)
    · exact attainedAt length0344 (by decide +kernel)
  · refine ⟨(2^47*3^33*7^9), by decide +kernel, ?_, ?_, Or.inr ?_, Or.inr ?_, by decide +kernel⟩
    · exact attainedAt length0384 (by decide +kernel)
    · exact attainedAt length0386 (by decide +kernel)
    · exact attainedAt length0385 (by decide +kernel)
    · exact attainedAt length0387 (by decide +kernel)
  · refine ⟨(2^61*3^31*7^9), by decide +kernel, ?_, ?_, Or.inr ?_, Or.inr ?_, by decide +kernel⟩
    · exact attainedAt length0452 (by decide +kernel)
    · exact attainedAt length0441 (by decide +kernel)
    · exact attainedAt length0453 (by decide +kernel)
    · exact attainedAt length0454 (by decide +kernel)
  · refine ⟨(2^111*3^63*7^23), by decide +kernel, ?_, ?_, Or.inr ?_, Or.inr ?_, by decide +kernel⟩
    · exact attainedAt length0522 (by decide +kernel)
    · exact attainedAt length0524 (by decide +kernel)
    · exact attainedAt length0523 (by decide +kernel)
    · exact attainedAt length0505 (by decide +kernel)
  · refine ⟨(2^117*3^63*7^27), by decide +kernel, ?_, ?_, Or.inr ?_, Or.inr ?_, by decide +kernel⟩
    · exact attainedAt length0595 (by decide +kernel)
    · exact attainedAt length0596 (by decide +kernel)
    · exact attainedAt length0609 (by decide +kernel)
    · exact attainedAt length0583 (by decide +kernel)
  · refine ⟨(2^237*3^127*7^43), by decide +kernel, ?_, ?_, Or.inr ?_, Or.inr ?_, by decide +kernel⟩
    · exact attainedAt length0662 (by decide +kernel)
    · exact attainedAt length0663 (by decide +kernel)
    · exact attainedAt length0682 (by decide +kernel)
    · exact attainedAt length0664 (by decide +kernel)
  · refine ⟨(2^289*3^127*5^12*7^21), by decide +kernel, ?_, ?_, Or.inr ?_, Or.inr ?_, by decide +kernel⟩
    · exact attainedAt length0816 (by decide +kernel)
    · exact attainedAt length0817 (by decide +kernel)
    · exact attainedAt length0804 (by decide +kernel)
    · exact attainedAt length0818 (by decide +kernel)
  · refine ⟨(2^281*3^127*5^4*7^45), by decide +kernel, ?_, ?_, Or.inr ?_, Or.inr ?_, by decide +kernel⟩
    · exact attainedAt length0958 (by decide +kernel)
    · exact attainedAt length0947 (by decide +kernel)
    · exact attainedAt length0959 (by decide +kernel)
    · exact attainedAt length0960 (by decide +kernel)
  · refine ⟨(2^277*3^127*7^59), by decide +kernel, ?_, ?_, Or.inr ?_, Or.inr ?_, by decide +kernel⟩
    · exact attainedAt length1099 (by decide +kernel)
    · exact attainedAt length1101 (by decide +kernel)
    · exact attainedAt length1100 (by decide +kernel)
    · exact attainedAt length1102 (by decide +kernel)
  · refine ⟨(2^293*3^127*5^8*7^53*11^2), by decide +kernel, ?_, ?_, Or.inr ?_, Or.inr ?_, by decide +kernel⟩
    · exact attainedAt length1232 (by decide +kernel)
    · exact attainedAt length1233 (by decide +kernel)
    · exact attainedAt length1243 (by decide +kernel)
    · exact attainedAt length1244 (by decide +kernel)

theorem record_25_mem : 24192 ∈ HeronBeanstalk 25 := by
  have eq : recordedLowerBound 25 = 24192 := by decide +kernel
  rw [← eq]
  exact recordedLowerBound_mem (by decide)

theorem record_26_mem : (2^23*3^15*7) ∈ HeronBeanstalk 26 := by
  have eq : recordedLowerBound 26 = (2^23*3^15*7) := by decide +kernel
  rw [← eq]
  exact recordedLowerBound_mem (by decide)

theorem record_52_mem : (2^57*3^31*5^4*7^3) ∈ HeronBeanstalk 52 := by
  have eq : recordedLowerBound 52 = (2^57*3^31*5^4*7^3) := by decide +kernel
  rw [← eq]
  exact recordedLowerBound_mem (by decide)

theorem record_70_mem : (2^103*3^63*7^17) ∈ HeronBeanstalk 70 := by
  have eq : recordedLowerBound 70 = (2^103*3^63*7^17) := by decide +kernel
  rw [← eq]
  exact recordedLowerBound_mem (by decide)

theorem record_73_mem : (2^134*3^63*7^7*17*31) ∈ HeronBeanstalk 73 := by
  have eq : recordedLowerBound 73 = (2^134*3^63*7^7*17*31) := by decide +kernel
  rw [← eq]
  exact recordedLowerBound_mem (by decide)

theorem record_148_mem : (2^958*3^511*7^223*17*31) ∈ HeronBeanstalk 148 := by
  have eq : recordedLowerBound 148 = (2^958*3^511*7^223*17*31) := by decide +kernel
  rw [← eq]
  exact recordedLowerBound_mem (by decide)

theorem record_170_mem : (2^1918*3^1023*7^351*17*31) ∈ HeronBeanstalk 170 := by
  have eq : recordedLowerBound 170 = (2^1918*3^1023*7^351*17*31) := by decide +kernel
  rw [← eq]
  exact recordedLowerBound_mem (by decide)

theorem record_174_mem : (2^2334*3^1023*5^96*7^175*17*31) ∈ HeronBeanstalk 174 := by
  have eq : recordedLowerBound 174 = (2^2334*3^1023*5^96*7^175*17*31) := by decide +kernel
  rw [← eq]
  exact recordedLowerBound_mem (by decide)

theorem record_185_mem : (2^2270*3^1023*5^32*7^367*17*31) ∈ HeronBeanstalk 185 := by
  have eq : recordedLowerBound 185 = (2^2270*3^1023*5^32*7^367*17*31) := by decide +kernel
  rw [← eq]
  exact recordedLowerBound_mem (by decide)

theorem record_195_mem : (2^2238*3^1023*7^479*17*31) ∈ HeronBeanstalk 195 := by
  have eq : recordedLowerBound 195 = (2^2238*3^1023*7^479*17*31) := by decide +kernel
  rw [← eq]
  exact recordedLowerBound_mem (by decide)

theorem record_200_mem : (2^2366*3^1023*5^64*7^431*11^16*17*31) ∈ HeronBeanstalk 200 := by
  have eq : recordedLowerBound 200 = (2^2366*3^1023*5^64*7^431*11^16*17*31) := by decide +kernel
  rw [← eq]
  exact recordedLowerBound_mem (by decide)
/-! ## Explicit homogeneous returns using scalene triangles throughout

The two finite sets below are specified independently of the one-step
seed. These proofs certify a return at the indicated depth. The checks
of the absence of shorter returns are separate finite computations.
-/

/-- A homogeneous layer in which all three sides are distinct at every join. -/
inductive ScaleneLayer (s : Finset ℕ) : ℕ → ℕ → Prop
  | leaf {x} : x ∈ s → ScaleneLayer s 0 x
  | join {j a b c k} :
      ScaleneLayer s j a → ScaleneLayer s j b → ScaleneLayer s j c →
      a < b → b < c → IsArea a b c k → ScaleneLayer s (j+1) k

theorem ScaleneLayer.layer {s : Finset ℕ} {j x : ℕ} (h : ScaleneLayer s j x) :
    Layer s j x := by
  induction h with
  | leaf hm => exact .leaf hm
  | join _ _ _ _ _ e u v w => exact .join u v w e

private def InLayer (s : Finset ℕ) (j d bits : ℕ) : Prop :=
  ∀ x, bits.testBit x = true → ScaleneLayer s j (d*x)

private theorem inLayer_zero {w : Rows} {bits b r : ℕ} (chk : w.distinct bits b r = true) :
    InLayer (TableSet w b) 0 1 w.mask := by
  intro x hx
  rw [one_mul]
  exact .leaf (Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (w.distinct_sound chk hx).2.1), hx⟩)

private theorem InLayer.advance {s : Finset ℕ} {j d bits b r : ℕ} {w : Rows}
    (a : InLayer s j d bits) (hd : 0 < d) (chk : w.distinct bits b r = true) :
    InLayer s (j+1) (d^2*r) w.mask := by
  intro q hq
  obtain ⟨_,_,x,y,z,hx,hy,hz,hxy,hyz,he⟩ := w.distinct_sound chk hq
  rw [mul_assoc]
  exact .join (a x hx) (a y hy) (a z hz)
    (Nat.mul_lt_mul_of_pos_left hxy hd) (Nat.mul_lt_mul_of_pos_left hyz hd) (he.scale hd)

private theorem layer_returns {w : Rows} {j d bits b r q : ℕ}
    (chk : w.distinct bits b r = true) (hq : w.mask.testBit q = true)
    (h : InLayer (TableSet w b) j d w.mask) :
    (TableSet w b).Nonempty ∧ (∀ x ∈ TableSet w b, 0 < x ∧ x ≤ b) ∧
      ∀ x ∈ TableSet w b, ScaleneLayer (TableSet w b) j (d*x) := by
  have mq := w.distinct_sound chk hq
  refine ⟨⟨q, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le mq.2.1), hq⟩⟩,
    ?_, fun x hx => h x (Finset.mem_filter.mp hx).2⟩
  intro x hx
  have hh := w.distinct_sound chk (Finset.mem_filter.mp hx).2
  exact ⟨hh.1, hh.2.1⟩


private def cycle2Stage1Block0 : Rows :=
  (.pair (.pair (.pair (.pair (.row 745 745 4575 5110) (.row 1060 1300 3180 4000))
        (.pair (.row 1220 1220 3900 4640) (.row 1300 2500 3480 5780)))
      (.pair (.pair (.row 1369 1369 3367 3552) (.row 1456 2716 2900 5304))
        (.pair (.row 1560 2600 4760 7200) (.row 1600 1120 4880 5200))))
    (.pair (.pair (.pair (.row 1624 2260 2436 3536) (.row 1696 2184 6784 8840))
        (.pair (.row 1750 2100 2800 3500) (.row 1780 2730 6290 8900)))
      (.pair (.pair (.row 1930 2912 3298 5790) (.row 1950 2380 2900 3120))
        (.pair (.row 2037 2037 3367 4046) (.row 2040 2460 6800 9100)))))

private def cycle2Stage1Block1 : Rows :=
  (.pair (.pair (.pair (.pair (.row 2050 2460 2960 4420) (.row 2100 1750 9520 11130))
        (.pair (.row 2184 1750 7298 8788) (.row 2220 2220 3500 4640)))
      (.pair (.pair (.row 2260 2600 3050 3390) (.row 2366 2912 4550 7098))
        (.pair (.row 2380 2380 3500 3640) (.row 2436 2716 4060 6216))))
    (.pair (.pair (.pair (.row 2450 2450 3640 5110) (.row 2460 2050 6720 8450))
        (.pair (.row 2500 2050 4200 4250) (.row 2525 3180 5050 7930)))
      (.pair (.pair (.row 2535 1950 4420 4550) (.row 2550 1120 8670 9250))
        (.pair (.row 2600 2260 3900 4760) (.row 2716 2716 3416 4732)))))

private def cycle2Stage1Block2 : Rows :=
  (.pair (.pair (.pair (.pair (.row 2720 4200 4880 8840) (.row 2730 2050 4810 5880))
        (.pair (.row 2738 2960 3108 4292) (.row 2788 2100 5044 6304)))
      (.pair (.pair (.row 2900 3500 16820 20280) (.row 2912 2436 5068 6832))
        (.pair (.row 2925 1950 5790 6960) (.row 2960 2500 5460 7400))))
    (.pair (.pair (.pair (.row 3000 2600 4000 4200) (.row 3050 2260 4575 5365))
        (.pair (.row 3052 3180 3796 6104) (.row 3108 4284 5180 9184)))
      (.pair (.pair (.row 3120 2460 4420 5600) (.row 3152 1930 6304 7446))
        (.pair (.row 3172 7950 10004 17914) (.row 3180 1750 16854 18496)))))

private def cycle2Stage1Block3 : Rows :=
  (.pair (.pair (.pair (.pair (.row 3248 1624 7000 7616) (.row 3298 2037 6565 7888))
        (.pair (.row 3332 2450 12614 14924) (.row 3360 2380 9100 11200)))
      (.pair (.pair (.row 3364 2436 9860 12064) (.row 3367 1369 8281 8480))
        (.pair (.row 3380 1950 6760 7930) (.row 3390 2260 5068 5328))))
    (.pair (.pair (.pair (.row 3392 3248 3536 5088) (.row 3400 1930 6800 7930))
        (.pair (.row 3416 1060 19604 20496) (.row 3480 7000 8160 15080)))
      (.pair (.pair (.row 3500 3380 3480 4900) (.row 3536 3050 3934 5304))
        (.pair (.row 3552 3248 5328 8000) (.row 3640 1120 13650 14350)))))

private def cycle2Stage1Block4 : Rows :=
  (.pair (.pair (.pair (.pair (.row 3796 4056 4964 8500) (.row 3874 3390 3874 5476))
        (.pair (.row 3900 1060 13780 14280) (.row 3920 2800 4760 5880)))
      (.pair (.pair (.row 3934 3364 3934 5050) (.row 3936 3016 5576 7808))
        (.pair (.row 4000 2800 6000 8000) (.row 4046 1950 7298 8092))))
    (.pair (.pair (.pair (.row 4056 2184 6344 7072) (.row 4060 1696 11956 13260))
        (.pair (.row 4080 3796 5044 8160) (.row 4144 3416 4144 4872)))
      (.pair (.pair (.row 4160 3364 4160 5476) (.row 4200 1120 14280 14840))
        (.pair (.row 4234 3900 4046 4234) (.row 4240 2600 6360 8000)))))

private def cycle2Stage1Block5 : Rows :=
  (.pair (.pair (.pair (.pair (.row 4284 2716 7140 9184) (.row 4292 3108 4964 6728))
        (.pair (.row 4350 1930 7930 8700) (.row 4368 3248 4760 6552)))
      (.pair (.pair (.row 4420 3500 4420 6360) (.row 4452 3640 4452 6748))
        (.pair (.row 4480 2912 6000 7888) (.row 4575 1220 14045 14625))))
    (.pair (.pair (.pair (.row 4640 3120 5000 5800) (.row 4732 2912 5460 6188))
        (.pair (.row 4736 3552 8480 11648) (.row 4760 1750 9520 10150)))
      (.pair (.pair (.row 4872 2184 8120 9184) (.row 4880 3400 4880 6360))
        (.pair (.row 4896 3120 5712 7488) (.row 4900 3500 4760 5460)))))

private def cycle2Stage1Block6 : Rows :=
  (.pair (.pair (.pair (.pair (.row 4920 2260 7380 8000) (.row 4930 2380 8528 10092))
        (.pair (.row 4964 3050 5824 7446) (.row 5000 2100 8200 8900)))
      (.pair (.pair (.row 5032 4144 5746 9150) (.row 5040 4452 6552 10500))
        (.pair (.row 5044 2716 6304 6500) (.row 5050 745 24240 24505))))
    (.pair (.pair (.pair (.row 5068 3367 5068 5901) (.row 5070 1300 13260 13520))
        (.pair (.row 5088 3108 5512 6500) (.row 5100 2380 7500 8480)))
      (.pair (.pair (.row 5110 7250 7446 14504) (.row 5180 3900 4640 5180))
        (.pair (.row 5220 4200 9860 13780) (.row 5300 4060 4420 6360)))))

private def cycle2Stage1Block7 : Rows :=
  (.pair (.pair (.pair (.pair (.row 5304 3500 5304 5476) (.row 5328 2220 8064 8364))
        (.pair (.row 5365 1950 9250 9520) (.row 5408 3536 5200 5824)))
      (.pair (.pair (.row 5460 3500 5460 5600) (.row 5476 3108 12580 15392))
        (.pair (.row 5512 5512 14892 20300) (.row 5600 2800 6720 7280))))
    (.pair (.pair (.pair (.row 5668 5668 6748 12000) (.row 5684 3416 5684 7140))
        (.pair (.row 5712 2460 7808 8092) (.row 5746 3380 6188 8112)))
      (.pair (.pair (.row 5790 3400 5790 6250) (.row 5800 2380 8760 9860))
        (.pair (.row 5887 2436 10150 11774) (.row 5901 3934 5068 6734)))))

private def cycle2Stage1Block8 : Rows :=
  (.pair (.pair (.pair (.pair (.row 5920 3400 5920 6360) (.row 5936 5088 5684 10004))
        (.pair (.row 6000 2600 8000 9000) (.row 6032 3874 8480 11774)))
      (.pair (.pair (.row 6048 4200 4872 6048) (.row 6104 4046 5110 6104))
        (.pair (.row 6125 2450 8400 8750) (.row 6205 4234 25584 29750))))
    (.pair (.pair (.pair (.row 6216 2900 7252 7488) (.row 6250 1950 17000 18550))
        (.pair (.row 6290 4200 5050 6290) (.row 6304 3900 5476 6304)))
      (.pair (.pair (.row 6344 5044 7888 12444) (.row 6360 4160 5300 7500))
        (.pair (.row 6496 3640 6104 6496) (.row 6500 1220 18020 18200)))))

private def cycle2Stage1Block9 : Rows :=
  (.pair (.pair (.pair (.pair (.row 6528 4640 5328 8528) (.row 6552 3552 6360 6552))
        (.pair (.row 6565 3885 7225 10100) (.row 6720 5040 5600 9520)))
      (.pair (.pair (.row 6728 4640 4872 6728) (.row 6734 4046 5600 6734))
        (.pair (.row 6748 5044 8900 13496) (.row 6784 4368 13568 17680))))
    (.pair (.pair (.pair (.row 6800 3480 7400 9520) (.row 6832 3500 6748 6832))
        (.pair (.row 6970 4640 5050 6970) (.row 7000 2800 9100 10500)))
      (.pair (.pair (.row 7072 3536 6832 7104) (.row 7098 3796 14196 17680))
        (.pair (.row 7104 4920 5032 6032) (.row 7140 4760 5068 7308)))))

private def cycle2Stage1Block10 : Rows :=
  (.pair (.pair (.pair (.pair (.row 7200 4200 6240 8760) (.row 7208 3392 8092 10140))
        (.pair (.row 7225 4250 5780 6630) (.row 7250 2500 9750 10150)))
      (.pair (.pair (.row 7252 3640 6748 7252) (.row 7280 3500 7140 7280))
        (.pair (.row 7298 4872 5050 7298) (.row 7308 2436 12600 14196))))
    (.pair (.pair (.pair (.row 7380 3900 6360 7380) (.row 7442 4270 6344 8906))
        (.pair (.row 7446 4964 5936 9540) (.row 7488 4056 6216 7200)))
      (.pair (.pair (.row 7500 4200 6250 8450) (.row 7540 4550 5800 6290))
        (.pair (.row 7616 4200 6104 7616) (.row 7625 3050 9750 11600)))))

private def cycle2Stage1Block11 : Rows :=
  (.pair (.pair (.pair (.pair (.row 7644 3364 7644 8200) (.row 7735 2450 16900 18870))
        (.pair (.row 7800 4760 5800 6240) (.row 7888 4292 6528 8900)))
      (.pair (.pair (.row 7930 3390 7930 8200) (.row 8000 3400 8000 8200))
        (.pair (.row 8064 6048 6496 11648) (.row 8092 5100 16762 21658))))
    (.pair (.pair (.pair (.row 8148 5044 14112 18868) (.row 8200 4920 5920 8840))
        (.pair (.row 8281 3367 8281 8736) (.row 8296 4640 6104 8296)))
      (.pair (.pair (.row 8320 4640 8320 12000) (.row 8364 3052 9248 10004))
        (.pair (.row 8400 5180 5460 7280) (.row 8450 4420 6500 7280)))))

private def cycle2Stage1Block12 : Rows :=
  (.pair (.pair (.pair (.pair (.row 8480 4760 6032 7208) (.row 8500 4250 7000 9150))
        (.pair (.row 8584 3400 8584 8736) (.row 8656 6748 8656 14892)))
      (.pair (.pair (.row 8700 4640 16380 20740) (.row 8736 4144 9464 12600))
        (.pair (.row 8750 3500 8400 9100) (.row 8760 5110 7200 11050))))
    (.pair (.pair (.pair (.row 8788 4394 6734 7800) (.row 8840 3400 14560 17400))
        (.pair (.row 8900 1780 16820 17000) (.row 8904 4452 8092 11200)))
      (.pair (.pair (.row 8906 5476 8906 13650) (.row 8925 2730 15470 17500))
        (.pair (.row 9000 4200 9000 12000) (.row 9048 7250 7298 13872)))))

private def cycle2Stage1Block13 : Rows :=
  (.pair (.pair (.pair (.pair (.row 9100 2380 18500 20280) (.row 9150 4160 7625 7735))
        (.pair (.row 9184 4732 6748 9184) (.row 9250 4250 7400 7950)))
      (.pair (.pair (.row 9275 1930 17680 18550) (.row 9360 5300 11600 16380))
        (.pair (.row 9412 6104 9412 14892) (.row 9464 3640 8736 9464))))
    (.pair (.pair (.pair (.row 9520 4760 7000 7280) (.row 9540 3796 8500 8904))
        (.pair (.row 9600 4000 8320 10080) (.row 9750 4550 7250 9000)))
      (.pair (.pair (.row 9760 5248 6344 8904) (.row 9860 5100 6500 8120))
        (.pair (.row 10000 5000 6800 7800) (.row 10004 5300 6344 8364)))))

private def cycle2Stage1Block14 : Rows :=
  (.pair (.pair (.pair (.pair (.row 10045 3640 9275 10045) (.row 10080 4368 9000 11832))
        (.pair (.row 10100 6360 10100 15860) (.row 10140 3900 8840 9100)))
      (.pair (.pair (.row 10150 3180 17680 20300) (.row 10176 5476 6748 10176))
        (.pair (.row 10192 4732 7252 8400) (.row 10200 4000 8760 8840))))
    (.pair (.pair (.pair (.row 10370 8500 10004 18096) (.row 10400 4880 7280 8000))
        (.pair (.row 10500 2100 17500 18200) (.row 10600 2460 14500 14840)))
      (.pair (.pair (.row 10608 6344 12600 18496) (.row 10658 5110 10658 14892))
        (.pair (.row 10660 4420 8200 8700) (.row 10812 4732 8200 10812)))))

private def cycle2Stage1Block15 : Rows :=
  (.pair (.pair (.pair (.pair (.row 10816 2912 12688 13520) (.row 10880 6000 6104 8296))
        (.pair (.row 10920 4060 9100 9520) (.row 10980 4872 10980 14892)))
      (.pair (.pair (.row 11050 6500 10812 16688) (.row 11102 4394 11956 15370))
        (.pair (.row 11130 7735 9275 16380) (.row 11200 6000 19720 25480))))
    (.pair (.pair (.pair (.row 11236 4452 18020 22048) (.row 11252 5044 7500 9184))
        (.pair (.row 11271 3536 12614 14790) (.row 11300 2260 16820 17080)))
      (.pair (.pair (.row 11310 4452 9860 12688) (.row 11403 4575 11403 14892))
        (.pair (.row 11492 6188 6240 8788) (.row 11544 6216 6304 8200)))))

private def cycle2Stage1Block16 : Rows :=
  (.pair (.pair (.pair (.pair (.row 11600 2380 18500 19720) (.row 11774 6496 10150 15834))
        (.pair (.row 11840 5920 7000 7800) (.row 11872 5936 9464 14280)))
      (.pair (.pair (.row 11890 11600 12300 23660) (.row 11956 8736 11956 20300))
        (.pair (.row 11972 4872 11972 15860) (.row 12000 5200 8000 8400))))
    (.pair (.pair (.pair (.row 12064 6032 8092 12500) (.row 12168 5304 7800 8736))
        (.pair (.row 12300 4640 12300 15860) (.row 12376 5684 8528 12444)))
      (.pair (.pair (.row 12444 5408 8092 10980) (.row 12500 3500 12000 12500))
        (.pair (.row 12580 5180 13000 17340) (.row 12600 6720 10500 16380)))))

private def cycle2Stage1Block17 : Rows :=
  (.pair (.pair (.pair (.pair (.row 12614 3416 12614 13650) (.row 12688 5936 7400 8296))
        (.pair (.row 12740 4270 11200 13650) (.row 12750 6500 6800 10500)))
      (.pair (.pair (.row 12992 6496 6800 8656) (.row 13000 2600 16800 17000))
        (.pair (.row 13104 2184 20496 21000) (.row 13260 6500 7140 8200))))
    (.pair (.pair (.pair (.row 13328 6216 7616 8120) (.row 13496 5901 9275 13496))
        (.pair (.row 13568 6496 7072 10176) (.row 13600 5920 8700 12580)))
      (.pair (.pair (.row 13650 7380 9520 15860) (.row 13664 3416 14560 16184))
        (.pair (.row 13780 7140 8200 13780) (.row 13872 8296 18496 26520)))))

private def cycle2Stage1Block18 : Rows :=
  (.pair (.pair (.pair (.pair (.row 14000 6760 6960 9800) (.row 14045 6360 9275 14045))
        (.pair (.row 14196 6734 7098 9464) (.row 14280 2380 20160 20300)))
      (.pair (.pair (.row 14450 5780 8500 9520) (.row 14500 6800 7250 9150))
        (.pair (.row 14504 6216 14840 20384) (.row 14560 5070 11200 14450))))
    (.pair (.pair (.pair (.row 14625 4575 12000 14625) (.row 14840 2450 24050 25440))
        (.pair (.row 14892 4964 10080 11236) (.row 14924 6104 14924 20300)))
      (.pair (.pair (.row 15000 2900 17400 17500) (.row 15096 5032 11236 14196))
        (.pair (.row 15370 5110 12000 15370) (.row 15470 5180 11310 14450)))))

private def cycle2Stage1Block19 : Rows :=
  (.pair (.pair (.pair (.pair (.row 15744 7200 7888 8528) (.row 15834 5887 9100 11403))
        (.pair (.row 15860 7208 7442 9750) (.row 16380 11130 13650 24360)))
      (.pair (.pair (.row 16688 4732 16688 20300) (.row 16762 4046 14892 16762))
        (.pair (.row 16820 4640 16820 20300) (.row 16854 5936 9540 11236))))
    (.pair (.pair (.pair (.row 16900 3640 15860 16900) (.row 17000 5050 13650 17000))
        (.pair (.row 17080 5110 13650 17080) (.row 17340 5780 10092 11872)))
      (.pair (.pair (.row 17400 4640 13000 14840) (.row 17500 4200 17500 20300))
        (.pair (.row 17680 6000 14840 19720) (.row 18020 4200 15860 18020)))))

private def cycle2Stage1Block20 : Rows :=
  (.pair (.pair (.pair (.pair (.row 18200 3640 19040 21000) (.row 18496 7072 9520 13872))
        (.pair (.row 18500 6250 13650 18500) (.row 18550 6205 10045 11840)))
      (.pair (.pair (.row 18868 3552 18868 20300) (.row 18870 6970 9100 11310))
        (.pair (.row 19040 3500 19040 20300) (.row 19604 5304 15860 19604))))
    (.pair (.pair (.pair (.row 19680 2720 24600 25160) (.row 19720 4640 20280 23800))
        (.pair (.row 20160 8904 13104 21000) (.row 20280 4160 16380 16900)))
      (.pair (.pair (.row 20300 4060 17500 19040) (.row 20384 6832 10192 11200))
        (.pair (.row 20496 7644 12688 18868) (.row 21000 3500 20300 21000)))))

private def cycle2Stage1Block21 : Rows :=
  (.pair (.pair (.pair (.pair (.row 21250 9100 12500 20400) (.row 22048 8200 9048 11872))
        (.pair (.row 22100 8670 8750 13520) (.row 22848 4368 24752 28000)))
      (.pair (.pair (.row 22984 5304 14924 16900) (.row 23800 4760 24360 28000))
        (.pair (.row 24050 6290 15470 19680) (.row 24240 9360 10100 16900))))
    (.pair (.pair (.pair (.row 24276 4284 19040 19516) (.row 24360 8120 16800 23800))
        (.pair (.row 24505 11310 15470 26000) (.row 24600 9000 9860 10660)))
      (.pair (.pair (.row 25160 8400 10100 12580) (.row 25440 8320 10600 15000))
        (.pair (.row 25584 8200 10816 15096) (.row 26000 5000 21840 25160)))))

private def cycle2Stage1Block22 : Rows :=
  (.pair (.pair (.row 27608 7616 14924 20300)
      (.pair (.row 28000 5600 18200 21000) (.row 28536 8200 11832 15392)))
    (.pair (.pair (.row 28730 13260 13780 26000) (.row 28832 6784 16184 20280))
      (.pair (.row 29036 8364 11956 13000) (.row 29750 9100 11130 15470))))

private def cycle2Stage1Table : Rows :=
  (.pair (.pair (.pair (.pair cycle2Stage1Block0 cycle2Stage1Block1)
        (.pair cycle2Stage1Block2
          (.pair cycle2Stage1Block3 cycle2Stage1Block4)))
      (.pair (.pair cycle2Stage1Block5
          (.pair cycle2Stage1Block6 cycle2Stage1Block7))
        (.pair cycle2Stage1Block8
          (.pair cycle2Stage1Block9 cycle2Stage1Block10))))
    (.pair (.pair (.pair cycle2Stage1Block11
          (.pair cycle2Stage1Block12 cycle2Stage1Block13))
        (.pair cycle2Stage1Block14
          (.pair cycle2Stage1Block15 cycle2Stage1Block16)))
      (.pair (.pair cycle2Stage1Block17
          (.pair cycle2Stage1Block18 cycle2Stage1Block19))
        (.pair cycle2Stage1Block20
          (.pair cycle2Stage1Block21 cycle2Stage1Block22)))))

private def cycle2Stage2Block0 : Rows :=
  (.pair (.pair (.pair (.pair (.row 745 745 4575 5110) (.row 1060 1300 3180 4000))
        (.pair (.row 1120 2040 3920 5800) (.row 1220 1220 3900 4640)))
      (.pair (.pair (.row 1300 1560 4060 5300) (.row 1369 1369 3367 3552))
        (.pair (.row 1624 2260 2436 3536) (.row 1696 2184 6784 8840))))
    (.pair (.pair (.pair (.row 1750 2550 4900 7250) (.row 1780 2730 6290 8900))
        (.pair (.row 1930 2912 3298 5790) (.row 1950 2380 2900 3120)))
      (.pair (.pair (.row 2037 2037 3367 4046) (.row 2050 2460 2960 4420))
        (.pair (.row 2100 1750 9520 11130) (.row 2184 1750 7298 8788)))))

private def cycle2Stage2Block1 : Rows :=
  (.pair (.pair (.pair (.pair (.row 2220 2220 3500 4640) (.row 2260 2600 3050 3390))
        (.pair (.row 2380 2380 3500 3640) (.row 2436 2716 4060 6216)))
      (.pair (.pair (.row 2450 2380 3500 3920) (.row 2460 2050 6720 8450))
        (.pair (.row 2500 2100 8500 10400) (.row 2600 2260 3900 4240))))
    (.pair (.pair (.pair (.row 2716 2716 3416 4732) (.row 2720 4080 4240 8000))
        (.pair (.row 2730 2366 3936 4930) (.row 2800 3000 9860 12740)))
      (.pair (.pair (.row 2900 3500 16820 20280) (.row 2912 1456 7616 8400))
        (.pair (.row 2960 2960 3500 3900) (.row 3016 2460 4144 5044)))))

private def cycle2Stage2Block2 : Rows :=
  (.pair (.pair (.pair (.pair (.row 3050 2260 4575 5365) (.row 3052 3180 3796 6104))
        (.pair (.row 3108 4284 5180 9184) (.row 3120 1560 6728 6832)))
      (.pair (.pair (.row 3180 1750 16854 18496) (.row 3248 1624 7000 7616))
        (.pair (.row 3298 2037 6565 7888) (.row 3364 2436 9860 12064))))
    (.pair (.pair (.pair (.row 3367 1369 8281 8480) (.row 3380 2600 4420 5460))
        (.pair (.row 3390 2260 5068 5328) (.row 3392 3248 3536 5088)))
      (.pair (.pair (.row 3400 1930 6800 7930) (.row 3416 1060 19604 20496))
        (.pair (.row 3480 4240 5220 9100) (.row 3500 3380 3480 4900)))))

private def cycle2Stage2Block3 : Rows :=
  (.pair (.pair (.pair (.pair (.row 3536 3050 3934 5304) (.row 3552 3248 5328 8000))
        (.pair (.row 3640 2535 5600 7225) (.row 3796 4056 4964 8500)))
      (.pair (.pair (.row 3874 3390 3874 5476) (.row 3885 2925 4640 6125))
        (.pair (.row 3900 1060 13780 14280) (.row 3934 3364 3934 5050))))
    (.pair (.pair (.pair (.row 4000 1560 13600 14840) (.row 4046 1950 7298 8092))
        (.pair (.row 4056 2184 6344 7072) (.row 4060 1696 11956 13260)))
      (.pair (.pair (.row 4144 3416 4144 4872) (.row 4160 2500 10400 12580))
        (.pair (.row 4200 3360 4760 7000) (.row 4234 3900 4046 4234)))))

private def cycle2Stage2Block4 : Rows :=
  (.pair (.pair (.pair (.pair (.row 4250 5100 5300 10000) (.row 4270 4350 10370 14560))
        (.pair (.row 4284 2716 7140 9184) (.row 4292 3108 4964 6728)))
      (.pair (.pair (.row 4368 3248 4760 6552) (.row 4394 3120 4732 5668))
        (.pair (.row 4420 3500 4420 6360) (.row 4452 3640 4452 6748))))
    (.pair (.pair (.pair (.row 4550 2960 5300 5460) (.row 4575 1220 14045 14625))
        (.pair (.row 4640 3120 5000 5800) (.row 4732 2366 6734 7280)))
      (.pair (.pair (.row 4760 1750 9520 10150) (.row 4810 3152 5180 5668))
        (.pair (.row 4872 3500 4872 6748) (.row 4880 3400 4880 6360)))))

private def cycle2Stage2Block5 : Rows :=
  (.pair (.pair (.pair (.pair (.row 4900 3500 4760 5460) (.row 4920 2260 7380 8000))
        (.pair (.row 4964 1600 10658 11102) (.row 5000 2100 8200 8900)))
      (.pair (.pair (.row 5032 4144 5746 9150) (.row 5040 4452 6552 10500))
        (.pair (.row 5044 2716 6304 6500) (.row 5050 745 24240 24505))))
    (.pair (.pair (.pair (.row 5068 3367 5068 5901) (.row 5070 3900 7280 10660))
        (.pair (.row 5088 3108 5512 6500) (.row 5100 2380 7500 8480)))
      (.pair (.pair (.row 5110 7250 7446 14504) (.row 5180 3900 4640 5180))
        (.pair (.row 5200 2380 7500 8320) (.row 5248 3936 4736 7072)))))

private def cycle2Stage2Block6 : Rows :=
  (.pair (.pair (.pair (.pair (.row 5300 4060 4420 6360) (.row 5304 3500 5304 5476))
        (.pair (.row 5328 2220 8064 8364) (.row 5365 1950 9250 9520)))
      (.pair (.pair (.row 5408 4160 4368 6032) (.row 5460 3500 5460 5600))
        (.pair (.row 5476 2738 6734 7104) (.row 5512 5512 14892 20300))))
    (.pair (.pair (.pair (.row 5576 5600 22984 28536) (.row 5600 4480 7000 10920))
        (.pair (.row 5668 5668 6748 12000) (.row 5684 3416 5684 7140)))
      (.pair (.pair (.row 5712 2184 12376 14000) (.row 5746 4732 6500 10608))
        (.pair (.row 5780 2550 8840 10370) (.row 5790 3400 5790 6250)))))

private def cycle2Stage2Block7 : Rows :=
  (.pair (.pair (.pair (.pair (.row 5800 2380 8760 9860) (.row 5824 1456 13664 14000))
        (.pair (.row 5880 4060 4900 6720) (.row 5887 2436 10150 11774)))
      (.pair (.pair (.row 5901 3934 5068 6734) (.row 5920 3400 5920 6360))
        (.pair (.row 5936 5088 5684 10004) (.row 6000 2600 8000 9000))))
    (.pair (.pair (.pair (.row 6032 3874 8480 11774) (.row 6048 4200 4872 6048))
        (.pair (.row 6104 4046 5110 6104) (.row 6188 4452 4732 7000)))
      (.pair (.pair (.row 6205 4234 25584 29750) (.row 6216 2900 7252 7488))
        (.pair (.row 6240 3640 5800 7200) (.row 6250 1950 17000 18550)))))

private def cycle2Stage2Block8 : Rows :=
  (.pair (.pair (.pair (.pair (.row 6290 4200 5050 6290) (.row 6304 3152 7104 8656))
        (.pair (.row 6344 5044 7888 12444) (.row 6360 4160 5300 7500)))
      (.pair (.pair (.row 6496 3640 6104 6496) (.row 6500 1220 18020 18200))
        (.pair (.row 6528 4736 4896 5600) (.row 6552 3552 6360 6552))))
    (.pair (.pair (.pair (.row 6565 2525 8925 9760) (.row 6630 2500 9520 10660))
        (.pair (.row 6720 5040 5600 9520) (.row 6728 4640 4872 6728)))
      (.pair (.pair (.row 6734 4046 5600 6734) (.row 6748 5044 8900 13496))
        (.pair (.row 6760 2600 9100 10140) (.row 6784 4368 13568 17680)))))

private def cycle2Stage2Block9 : Rows :=
  (.pair (.pair (.pair (.pair (.row 6800 3640 6360 6800) (.row 6832 3500 6748 6832))
        (.pair (.row 6960 3796 6496 8500) (.row 6970 4640 5050 6970)))
      (.pair (.pair (.row 7000 3640 7500 9860) (.row 7072 3536 6832 7104))
        (.pair (.row 7098 3796 14196 17680) (.row 7104 4920 5032 6032))))
    (.pair (.pair (.pair (.row 7140 4760 5068 7308) (.row 7200 1780 13600 13780))
        (.pair (.row 7208 3392 8092 10140) (.row 7225 2380 10370 11050)))
      (.pair (.pair (.row 7250 2500 9750 10150) (.row 7252 3640 6748 7252))
        (.pair (.row 7280 3500 7140 7280) (.row 7298 4872 5050 7298)))))

private def cycle2Stage2Block10 : Rows :=
  (.pair (.pair (.pair (.pair (.row 7308 2436 12600 14196) (.row 7380 3900 6360 7380))
        (.pair (.row 7400 10400 14840 25160) (.row 7442 3172 9150 11102)))
      (.pair (.pair (.row 7446 4964 5936 9540) (.row 7488 4056 6216 7200))
        (.pair (.row 7500 4200 6250 8450) (.row 7616 4200 6104 7616))))
    (.pair (.pair (.pair (.row 7625 3050 9750 11600) (.row 7644 3364 7644 8200))
        (.pair (.row 7735 2450 16900 18870) (.row 7800 3000 8840 9760)))
      (.pair (.pair (.row 7808 2788 9412 9760) (.row 7888 4292 6528 8900))
        (.pair (.row 7930 3390 7930 8200) (.row 7950 3180 8500 9520)))))

private def cycle2Stage2Block11 : Rows :=
  (.pair (.pair (.pair (.pair (.row 8000 3400 8000 8200) (.row 8064 3360 8064 8736))
        (.pair (.row 8092 3332 8296 8364) (.row 8112 2912 9412 10140)))
      (.pair (.pair (.row 8120 1560 27608 28832) (.row 8160 3000 14560 17000))
        (.pair (.row 8200 4920 5920 8840) (.row 8281 3367 8281 8736))))
    (.pair (.pair (.pair (.row 8296 4640 6104 8296) (.row 8320 4640 8320 12000))
        (.pair (.row 8364 3052 10004 11544) (.row 8400 5180 5460 7280)))
      (.pair (.pair (.row 8450 4420 6500 7280) (.row 8480 4760 6032 7208))
        (.pair (.row 8500 8500 12000 20300) (.row 8528 2900 10608 11972)))))

private def cycle2Stage2Block12 : Rows :=
  (.pair (.pair (.pair (.pair (.row 8584 3400 8584 8736) (.row 8656 6748 8656 14892))
        (.pair (.row 8670 3536 8364 8500) (.row 8700 5220 5920 6500)))
      (.pair (.pair (.row 8736 4144 9464 12600) (.row 8750 3500 8400 9100))
        (.pair (.row 8760 5110 7200 11050) (.row 8788 4732 6500 9048))))
    (.pair (.pair (.pair (.row 8840 3400 14560 17400) (.row 8900 1780 16820 17000))
        (.pair (.row 8904 4452 8092 11200) (.row 8906 5476 8906 13650)))
      (.pair (.pair (.row 9000 4200 9000 12000) (.row 9048 7250 7298 13872))
        (.pair (.row 9100 2380 18500 20280) (.row 9150 4160 7625 7735)))))

private def cycle2Stage2Block13 : Rows :=
  (.pair (.pair (.pair (.pair (.row 9184 4732 6748 9184) (.row 9248 3536 10200 12376))
        (.pair (.row 9250 5110 6360 9250) (.row 9275 1930 17680 18550)))
      (.pair (.pair (.row 9360 3000 13104 15096) (.row 9412 6104 9412 14892))
        (.pair (.row 9464 3640 8736 9464) (.row 9520 4760 7000 7280))))
    (.pair (.pair (.pair (.row 9540 3796 8500 8904) (.row 9750 5600 6250 9750))
        (.pair (.row 9800 3640 10500 12740) (.row 9860 8584 15860 24276)))
      (.pair (.pair (.row 10004 5300 6344 8364) (.row 10045 3640 9275 10045))
        (.pair (.row 10080 3360 10920 12600) (.row 10092 4060 9048 11252)))))

private def cycle2Stage2Block14 : Rows :=
  (.pair (.pair (.pair (.pair (.row 10100 6360 10100 15860) (.row 10140 3900 8840 9100))
        (.pair (.row 10150 3180 17680 20300) (.row 10176 5476 6748 10176)))
      (.pair (.pair (.row 10192 4732 7252 8400) (.row 10500 2100 17500 18200))
        (.pair (.row 10600 2460 14500 14840) (.row 10658 5110 10658 14892))))
    (.pair (.pair (.pair (.row 10660 4420 8200 8700) (.row 10812 4732 8200 10812))
        (.pair (.row 10816 5408 7280 10608) (.row 10980 4872 10980 14892)))
      (.pair (.pair (.row 11050 6500 10812 16688) (.row 11130 7735 9275 16380))
        (.pair (.row 11200 4480 8400 9520) (.row 11236 4452 18020 22048)))))

private def cycle2Stage2Block15 : Rows :=
  (.pair (.pair (.pair (.pair (.row 11310 2900 13260 14000) (.row 11403 4575 11403 14892))
        (.pair (.row 11600 2380 18500 19720) (.row 11648 4736 8480 8736)))
      (.pair (.pair (.row 11774 6496 10150 15834) (.row 11832 3936 10600 12376))
        (.pair (.row 11840 5920 7000 7800) (.row 11872 5936 9464 14280))))
    (.pair (.pair (.pair (.row 11956 8736 11956 20300) (.row 11972 4872 11972 15860))
        (.pair (.row 12000 5800 7000 9600) (.row 12064 6032 8092 12500)))
      (.pair (.pair (.row 12300 4640 12300 15860) (.row 12444 5408 8092 10980))
        (.pair (.row 12500 3500 12000 12500) (.row 12580 5180 13000 17340)))))

private def cycle2Stage2Block16 : Rows :=
  (.pair (.pair (.pair (.pair (.row 12600 4200 10080 10920) (.row 12614 3416 12614 13650))
        (.pair (.row 12688 9600 19604 29036) (.row 13000 4200 18500 22100)))
      (.pair (.pair (.row 13104 2184 20496 21000) (.row 13260 6500 7140 8200))
        (.pair (.row 13496 5901 9275 13496) (.row 13520 4420 10400 10660))))
    (.pair (.pair (.pair (.row 13568 6496 7072 10176) (.row 13650 7380 9520 15860))
        (.pair (.row 13780 7140 8200 13780) (.row 13872 5712 8500 11492)))
      (.pair (.pair (.row 14045 4240 15370 18550) (.row 14112 5040 10192 12992))
        (.pair (.row 14196 6734 7098 9464) (.row 14280 2380 20160 20300)))))

private def cycle2Stage2Block17 : Rows :=
  (.pair (.pair (.pair (.pair (.row 14350 4060 11890 12750) (.row 14450 4420 12750 15470))
        (.pair (.row 14500 6800 7250 9150) (.row 14504 6216 14840 20384)))
      (.pair (.pair (.row 14560 5070 11200 14450) (.row 14625 4575 12000 14625))
        (.pair (.row 14790 2960 20300 22100) (.row 14840 2450 24050 25440))))
    (.pair (.pair (.pair (.row 14892 4964 10080 11236) (.row 14924 6104 14924 20300))
        (.pair (.row 15000 2900 17400 17500) (.row 15080 6720 7540 10100)))
      (.pair (.pair (.row 15096 5032 11236 14196) (.row 15370 5110 12000 15370))
        (.pair (.row 15392 5032 12376 15744) (.row 15470 5180 11310 14450)))))

private def cycle2Stage2Block18 : Rows :=
  (.pair (.pair (.pair (.pair (.row 15834 5887 9100 11403) (.row 15860 7208 7442 9750))
        (.pair (.row 16184 7225 7616 11271) (.row 16380 11130 13650 24360)))
      (.pair (.pair (.row 16688 4732 16688 20300) (.row 16762 4046 14892 16762))
        (.pair (.row 16800 6720 9520 14000) (.row 16820 4640 16820 20300))))
    (.pair (.pair (.pair (.row 16854 5936 9540 11236) (.row 16900 3640 15860 16900))
        (.pair (.row 17000 5050 13650 17000) (.row 17080 5110 13650 17080)))
      (.pair (.pair (.row 17340 10176 11774 21250) (.row 17400 4640 13000 14840))
        (.pair (.row 17500 4200 17500 20300) (.row 17680 6000 14840 19720)))))

private def cycle2Stage2Block19 : Rows :=
  (.pair (.pair (.pair (.pair (.row 17914 7098 22048 28730) (.row 18020 4200 15860 18020))
        (.pair (.row 18096 5000 12168 12992) (.row 18200 3640 19040 21000)))
      (.pair (.pair (.row 18496 7072 9520 13872) (.row 18500 6250 13650 18500))
        (.pair (.row 18550 6205 10045 11840) (.row 18868 3552 18868 20300))))
    (.pair (.pair (.pair (.row 18870 6970 9100 11310) (.row 19040 3500 19040 20300))
        (.pair (.row 19516 5668 11972 14504) (.row 19604 5304 15860 19604)))
      (.pair (.pair (.row 19680 2720 24600 25160) (.row 19720 4640 20280 23800))
        (.pair (.row 20160 8904 13104 21000) (.row 20280 4160 16380 16900)))))

private def cycle2Stage2Block20 : Rows :=
  (.pair (.pair (.pair (.pair (.row 20300 4060 17500 19040) (.row 20384 6832 10192 11200))
        (.pair (.row 20400 4080 16820 17500) (.row 20496 7644 12688 18868)))
      (.pair (.pair (.row 20740 7000 11300 15860) (.row 21000 3500 20300 21000))
        (.pair (.row 21658 8148 9100 13328) (.row 21840 7000 10920 11200))))
    (.pair (.pair (.pair (.row 22048 8200 9048 11872) (.row 23660 8788 9048 12740))
        (.pair (.row 23800 4760 24360 28000) (.row 24050 6290 15470 19680)))
      (.pair (.pair (.row 24240 9360 10100 16900) (.row 24360 6748 17500 22848))
        (.pair (.row 24505 11310 15470 26000) (.row 24600 9000 9860 10660)))))

private def cycle2Stage2Block21 : Rows :=
  (.pair (.pair (.pair (.row 24752 8092 10500 11872) (.row 25160 8400 10100 12580))
      (.pair (.row 25440 8320 10600 15000) (.row 25480 6496 14504 18200)))
    (.pair (.pair (.row 25584 8200 10816 15096) (.row 26000 9250 13600 21250))
      (.pair (.row 26520 8750 10880 11310)
        (.pair (.row 28000 5600 18200 21000) (.row 29750 9100 11130 15470)))))

private def cycle2Stage2Table : Rows :=
  (.pair (.pair (.pair (.pair cycle2Stage2Block0 cycle2Stage2Block1)
        (.pair cycle2Stage2Block2
          (.pair cycle2Stage2Block3 cycle2Stage2Block4)))
      (.pair (.pair cycle2Stage2Block5
          (.pair cycle2Stage2Block6 cycle2Stage2Block7))
        (.pair cycle2Stage2Block8
          (.pair cycle2Stage2Block9 cycle2Stage2Block10))))
    (.pair (.pair (.pair cycle2Stage2Block11 cycle2Stage2Block12)
        (.pair cycle2Stage2Block13
          (.pair cycle2Stage2Block14 cycle2Stage2Block15)))
      (.pair (.pair cycle2Stage2Block16
          (.pair cycle2Stage2Block17 cycle2Stage2Block18))
        (.pair cycle2Stage2Block19
          (.pair cycle2Stage2Block20 cycle2Stage2Block21)))))

private theorem cycle2Stage1_ok :
    cycle2Stage1Table.distinct cycle2Stage2Table.mask 29750 1680 = true := by
  decide +kernel

private theorem cycle2Stage2_ok :
    cycle2Stage2Table.distinct cycle2Stage1Table.mask 29750 1680 = true := by
  decide +kernel

def scalenePeriodTwo : Finset ℕ := TableSet cycle2Stage2Table 29750

/-- The specified starting set returns in 2 homogeneous rounds using only scalene triangles. -/
theorem scalene_period_2_return :
    scalenePeriodTwo.Nonempty ∧ (∀ x ∈ scalenePeriodTwo, 0 < x ∧ x ≤ 29750) ∧
      ∀ x ∈ scalenePeriodTwo, ScaleneLayer scalenePeriodTwo 2 (4741632000*x) := by
  have h₀ := inLayer_zero cycle2Stage2_ok
  have h₁ : InLayer scalenePeriodTwo 1 1680 cycle2Stage1Table.mask :=
    h₀.advance (by decide +kernel) cycle2Stage1_ok
  have h₂ : InLayer scalenePeriodTwo 2 4741632000 cycle2Stage2Table.mask :=
    h₁.advance (by decide +kernel) cycle2Stage2_ok
  exact layer_returns cycle2Stage2_ok (q := 745) (by decide +kernel) h₂

private def cycle3Stage1Block0 : Rows :=
  (.pair (.pair (.pair (.pair (.row 580 1740 2380 4000) (.row 745 745 4575 5110))
        (.pair (.row 976 600 6832 7208) (.row 1040 1250 5200 6290)))
      (.pair (.pair (.row 1060 1300 3180 4000) (.row 1220 1220 3900 4640))
        (.pair (.row 1300 1560 4060 5300) (.row 1360 3400 4800 8120))))
    (.pair (.pair (.pair (.row 1369 1369 3367 3552) (.row 1456 2716 2900 5304))
        (.pair (.row 1560 2600 4760 7200) (.row 1624 2260 2436 3536)))
      (.pair (.pair (.row 1696 2184 6784 8840) (.row 1700 1740 3700 4760))
        (.pair (.row 1750 2100 2800 3500) (.row 1776 1924 4896 6500)))))

private def cycle3Stage1Block1 : Rows :=
  (.pair (.pair (.pair (.pair (.row 1780 2730 6290 8900) (.row 1850 2220 5300 7280))
        (.pair (.row 1856 2800 13456 16224) (.row 1904 1904 3416 4200)))
      (.pair (.pair (.row 1930 2912 3298 5790) (.row 1960 1960 4200 5600))
        (.pair (.row 1968 1856 4920 6344) (.row 2000 2000 3400 4200))))
    (.pair (.pair (.pair (.row 2037 2037 3367 4046) (.row 2050 2460 2960 4420))
        (.pair (.row 2080 1856 4144 5200) (.row 2184 1750 7298 8788)))
      (.pair (.pair (.row 2220 2220 3500 4640) (.row 2260 2600 3050 3390))
        (.pair (.row 2340 1060 13600 14500) (.row 2366 2912 4550 7098)))))

private def cycle3Stage1Block2 : Rows :=
  (.pair (.pair (.pair (.pair (.row 2380 2380 3500 3640) (.row 2436 2716 4060 6216))
        (.pair (.row 2450 2450 3640 5110) (.row 2460 2050 6720 8450)))
      (.pair (.pair (.row 2500 2050 4200 4250) (.row 2535 1950 4420 4550))
        (.pair (.row 2600 2260 3900 4760) (.row 2650 2730 8480 11050))))
    (.pair (.pair (.pair (.row 2716 2716 3416 4732) (.row 2720 4200 4880 8840))
        (.pair (.row 2730 1960 4930 5850) (.row 2738 1924 5550 6734)))
      (.pair (.pair (.row 2800 1960 4880 4920) (.row 2870 2870 3416 4046))
        (.pair (.row 2900 3500 16820 20280) (.row 2912 2436 5068 6832)))))

private def cycle3Stage1Block3 : Rows :=
  (.pair (.pair (.pair (.pair (.row 2925 1930 5180 5850) (.row 2960 2500 5460 7400))
        (.pair (.row 3000 2400 4250 4550) (.row 3016 2460 4144 5044)))
      (.pair (.pair (.row 3050 2260 4575 5365) (.row 3052 3180 3796 6104))
        (.pair (.row 3108 4284 5180 9184) (.row 3180 1750 16854 18496))))
    (.pair (.pair (.pair (.row 3248 1624 7000 7616) (.row 3250 1300 8400 8500))
        (.pair (.row 3298 2037 6565 7888) (.row 3332 2450 12614 14924)))
      (.pair (.pair (.row 3360 2380 9100 11200) (.row 3364 2900 3944 4524))
        (.pair (.row 3367 1369 8281 8480) (.row 3380 2600 4420 5460)))))

private def cycle3Stage1Block4 : Rows :=
  (.pair (.pair (.pair (.pair (.row 3390 2260 5068 5328) (.row 3392 3248 3536 5088))
        (.pair (.row 3400 3390 3400 5110) (.row 3416 1060 19604 20496)))
      (.pair (.pair (.row 3500 3380 3480 4900) (.row 3536 3050 3934 5304))
        (.pair (.row 3552 3248 5328 8000) (.row 3570 2800 5180 7140))))
    (.pair (.pair (.pair (.row 3640 1120 13650 14350) (.row 3796 4056 4964 8500))
        (.pair (.row 3874 3390 3874 5476) (.row 3885 2925 4640 6125)))
      (.pair (.pair (.row 3900 1250 20880 21970) (.row 3934 3364 3934 5050))
        (.pair (.row 3944 3552 3944 6104) (.row 4000 1560 13600 14840)))))

private def cycle3Stage1Block5 : Rows :=
  (.pair (.pair (.pair (.pair (.row 4046 1950 7298 8092) (.row 4056 3016 4550 5746))
        (.pair (.row 4060 1696 11956 13260) (.row 4080 3360 4420 6500)))
      (.pair (.pair (.row 4144 3416 4144 4872) (.row 4160 3400 4200 5920))
        (.pair (.row 4200 1120 14280 14840) (.row 4234 3900 4046 4234))))
    (.pair (.pair (.pair (.row 4240 2600 6360 8000) (.row 4284 2716 7140 9184))
        (.pair (.row 4420 3500 4420 6360) (.row 4440 5180 6800 11700)))
      (.pair (.pair (.row 4452 3640 4452 6748) (.row 4520 4520 15860 20300))
        (.pair (.row 4575 1220 14045 14625) (.row 4640 2000 7800 8120)))))

private def cycle3Stage1Block6 : Rows :=
  (.pair (.pair (.pair (.pair (.row 4732 2912 5460 6188) (.row 4760 1750 9520 10150))
        (.pair (.row 4872 2184 8120 9184) (.row 4880 3400 4880 6360)))
      (.pair (.pair (.row 4920 3700 4624 5124) (.row 4930 3390 4930 5600))
        (.pair (.row 4964 3050 5824 7446) (.row 5000 2100 8200 8900))))
    (.pair (.pair (.pair (.row 5032 4144 5746 9150) (.row 5040 4056 4176 5880))
        (.pair (.row 5044 2716 6304 6500) (.row 5050 745 24240 24505)))
      (.pair (.pair (.row 5068 3367 5068 5901) (.row 5070 3380 5200 5460))
        (.pair (.row 5088 3944 4368 5512) (.row 5100 4000 4420 5180)))))

private def cycle3Stage1Block7 : Rows :=
  (.pair (.pair (.pair (.pair (.row 5110 7250 7446 14504) (.row 5124 3416 5166 6790))
        (.pair (.row 5166 5166 8736 13650) (.row 5180 3900 4640 5180)))
      (.pair (.pair (.row 5200 3380 5180 6000) (.row 5220 1740 10920 11700))
        (.pair (.row 5250 3640 5110 5250) (.row 5300 4060 4420 6360))))
    (.pair (.pair (.pair (.row 5304 3500 5304 5476) (.row 5328 2220 8064 8364))
        (.pair (.row 5365 1950 9250 9520) (.row 5408 3536 5200 5824)))
      (.pair (.pair (.row 5460 3500 5460 5600) (.row 5476 2738 6734 7104))
        (.pair (.row 5490 2800 8900 10980) (.row 5512 1904 11236 12300)))))

private def cycle3Stage1Block8 : Rows :=
  (.pair (.pair (.pair (.pair (.row 5600 2800 6720 7280) (.row 5650 2260 11600 13260))
        (.pair (.row 5661 3774 5124 5790) (.row 5684 3416 5684 7140)))
      (.pair (.pair (.row 5712 2184 12376 14000) (.row 5790 3400 5790 6250))
        (.pair (.row 5824 1904 14800 16224) (.row 5850 3390 5850 6360))))
    (.pair (.pair (.pair (.row 5887 2436 10150 11774) (.row 5901 3934 5068 6734))
        (.pair (.row 5920 3400 5920 6360) (.row 5936 5088 5684 10004)))
      (.pair (.pair (.row 6000 2600 8000 9000) (.row 6032 3874 8480 11774))
        (.pair (.row 6084 1924 13000 14196) (.row 6104 4046 5110 6104)))))

private def cycle3Stage1Block9 : Rows :=
  (.pair (.pair (.pair (.pair (.row 6120 6120 6360 12000) (.row 6125 4200 6125 9275))
        (.pair (.row 6188 4046 5250 5936) (.row 6205 4234 25584 29750)))
      (.pair (.pair (.row 6216 2900 7252 7488) (.row 6222 2650 8906 10404))
        (.pair (.row 6240 2800 8000 9360) (.row 6250 1950 17000 18550))))
    (.pair (.pair (.pair (.row 6290 4200 5050 6290) (.row 6304 3900 5476 6304))
        (.pair (.row 6344 5044 7888 12444) (.row 6360 2400 13000 14840)))
      (.pair (.pair (.row 6496 3640 6104 6496) (.row 6500 1220 18020 18200))
        (.pair (.row 6552 2184 11424 12600) (.row 6565 3885 7225 10100)))))

private def cycle3Stage1Block10 : Rows :=
  (.pair (.pair (.pair (.pair (.row 6630 2500 9520 10660) (.row 6720 5040 5600 9520))
        (.pair (.row 6728 3944 6496 9048) (.row 6734 4046 5600 6734)))
      (.pair (.pair (.row 6748 5044 8900 13496) (.row 6760 2600 9100 10140))
        (.pair (.row 6784 1968 11600 11872) (.row 6790 6790 13650 20300))))
    (.pair (.pair (.pair (.row 6800 3480 7400 9520) (.row 6832 3500 6748 6832))
        (.pair (.row 6960 3400 6960 8200) (.row 6970 4640 5050 6970)))
      (.pair (.pair (.row 7000 4200 5600 7000) (.row 7076 3900 6104 7076))
        (.pair (.row 7098 3796 14196 17680) (.row 7104 4920 5032 6032)))))

private def cycle3Stage1Block11 : Rows :=
  (.pair (.pair (.pair (.pair (.row 7140 4760 5068 7308) (.row 7175 2870 11830 14000))
        (.pair (.row 7200 4800 5040 6960) (.row 7208 3392 8092 10140)))
      (.pair (.pair (.row 7225 4250 6630 9520) (.row 7250 2500 9750 10150))
        (.pair (.row 7252 3640 6748 7252) (.row 7280 3500 7140 7280))))
    (.pair (.pair (.pair (.row 7298 4872 5050 7298) (.row 7308 2436 12600 14196))
        (.pair (.row 7400 3700 8092 10608) (.row 7442 4880 5124 7076)))
      (.pair (.pair (.row 7446 4964 5936 9540) (.row 7488 4056 6216 7200))
        (.pair (.row 7500 3700 7200 9100) (.row 7616 4200 6104 7616)))))

private def cycle3Stage1Block12 : Rows :=
  (.pair (.pair (.pair (.pair (.row 7644 3364 7644 8200) (.row 7800 3380 9860 12240))
        (.pair (.row 7872 4176 6800 9184) (.row 7888 3016 19856 22600)))
      (.pair (.pair (.row 8000 3280 8320 8400) (.row 8064 3360 8064 8736))
        (.pair (.row 8092 3332 8296 8364) (.row 8120 1560 27608 28832))))
    (.pair (.pair (.pair (.row 8125 4250 10100 13650) (.row 8200 4920 5920 8840))
        (.pair (.row 8281 3367 8281 8736) (.row 8296 4640 6104 8296)))
      (.pair (.pair (.row 8320 3360 14800 17680) (.row 8364 3052 9248 10004))
        (.pair (.row 8400 5166 5600 6734) (.row 8450 3380 9750 11830)))))

private def cycle3Stage1Block13 : Rows :=
  (.pair (.pair (.pair (.pair (.row 8480 4760 6032 7208) (.row 8500 4250 7000 9150))
        (.pair (.row 8700 5220 5920 6500) (.row 8736 4144 9464 12600)))
      (.pair (.pair (.row 8750 3500 8400 9100) (.row 8788 4732 6500 9048))
        (.pair (.row 8840 3400 14560 17400) (.row 8900 1780 16820 17000))))
    (.pair (.pair (.pair (.row 8904 4452 8092 11200) (.row 8906 5476 8906 13650))
        (.pair (.row 9048 7250 7298 13872) (.row 9100 6790 7250 13260)))
      (.pair (.pair (.row 9184 4732 6748 9184) (.row 9248 1904 17680 18496))
        (.pair (.row 9250 5110 6360 9250) (.row 9275 1930 17680 18550)))))

private def cycle3Stage1Block14 : Rows :=
  (.pair (.pair (.pair (.pair (.row 9360 5200 6120 7400) (.row 9464 3640 8736 9464))
        (.pair (.row 9520 4760 7000 7280) (.row 9540 3796 8500 8904)))
      (.pair (.pair (.row 9750 2000 16900 17500) (.row 9800 1960 18200 19040))
        (.pair (.row 9840 4100 13440 16900) (.row 9860 5100 6500 8120))))
    (.pair (.pair (.pair (.row 10004 5300 6344 8364) (.row 10045 3640 9275 10045))
        (.pair (.row 10080 3360 10920 12600) (.row 10100 6360 10100 15860)))
      (.pair (.pair (.row 10140 3900 8840 9100) (.row 10150 3180 17680 20300))
        (.pair (.row 10192 4732 7252 8400) (.row 10200 5920 6120 7000)))))

private def cycle3Stage1Block15 : Rows :=
  (.pair (.pair (.pair (.pair (.row 10404 4284 8364 10200) (.row 10500 2100 17500 18200))
        (.pair (.row 10600 2460 14500 14840) (.row 10660 4420 8200 8700)))
      (.pair (.pair (.row 10816 5408 7280 10608) (.row 10920 4060 9100 9520))
        (.pair (.row 10980 4872 10980 14892) (.row 11200 3360 14000 16240))))
    (.pair (.pair (.pair (.row 11236 4452 18020 22048) (.row 11271 3536 12614 14790))
        (.pair (.row 11310 2900 13260 14000) (.row 11403 4575 11403 14892)))
      (.pair (.pair (.row 11492 4524 9620 12376) (.row 11600 4880 8120 10200))
        (.pair (.row 11700 4420 8900 10080) (.row 11774 6496 10150 15834)))))

private def cycle3Stage1Block16 : Rows :=
  (.pair (.pair (.pair (.pair (.row 11830 3640 11830 13650) (.row 11840 5920 7000 7800))
        (.pair (.row 11872 5936 9464 14280) (.row 11934 4452 10608 13500)))
      (.pair (.pair (.row 11956 8736 11956 20300) (.row 12000 4520 9000 9520))
        (.pair (.row 12064 6032 8092 12500) (.row 12240 5100 8400 10980))))
    (.pair (.pair (.pair (.row 12300 4640 12300 15860) (.row 12444 5408 8092 10980))
        (.pair (.row 12580 5180 13000 17340) (.row 12600 4200 10080 10920)))
      (.pair (.pair (.row 12614 3416 12614 13650) (.row 12688 5936 7400 8296))
        (.pair (.row 13000 2600 16800 17000) (.row 13104 2184 20496 21000)))))

private def cycle3Stage1Block17 : Rows :=
  (.pair (.pair (.pair (.pair (.row 13260 6500 7140 8200) (.row 13456 6496 7076 8700))
        (.pair (.row 13496 5901 9275 13496) (.row 13600 5920 8700 12580)))
      (.pair (.pair (.row 13650 5180 11830 15750) (.row 13664 3416 14560 16184))
        (.pair (.row 13872 8296 18496 26520) (.row 14000 6760 6960 9800))))
    (.pair (.pair (.pair (.row 14045 6360 9275 14045) (.row 14196 6734 7098 9464))
        (.pair (.row 14280 2380 20160 20300) (.row 14450 6800 7140 9860)))
      (.pair (.pair (.row 14500 6800 7250 9150) (.row 14504 6216 14840 20384))
        (.pair (.row 14560 5070 11200 14450) (.row 14625 4575 12000 14625)))))

private def cycle3Stage1Block18 : Rows :=
  (.pair (.pair (.pair (.pair (.row 14790 2960 20300 22100) (.row 14840 2450 24050 25440))
        (.pair (.row 14892 4964 10080 11236) (.row 14924 6104 14924 20300)))
      (.pair (.pair (.row 15000 2900 17400 17500) (.row 15096 5032 11236 14196))
        (.pair (.row 15300 5460 9540 10200) (.row 15470 4760 11830 14350))))
    (.pair (.pair (.pair (.row 15600 6500 8120 10980) (.row 15750 4200 13650 15750))
        (.pair (.row 15834 5887 9100 11403) (.row 15860 7208 7442 9750)))
      (.pair (.pair (.row 16184 4760 11424 12376) (.row 16224 5200 10816 13104))
        (.pair (.row 16240 7616 8120 13496) (.row 16800 6720 9520 14000)))))

private def cycle3Stage1Block19 : Rows :=
  (.pair (.pair (.pair (.pair (.row 16820 4640 16820 20300) (.row 16854 5936 9540 11236))
        (.pair (.row 16900 3640 15860 16900) (.row 17000 3400 21000 23200)))
      (.pair (.pair (.row 17400 4640 13000 14840) (.row 17500 4200 17500 20300))
        (.pair (.row 17680 6960 8900 9620) (.row 18020 4200 15860 18020))))
    (.pair (.pair (.pair (.row 18200 3640 19040 21000) (.row 18496 6800 9248 10608))
        (.pair (.row 18550 6205 10045 11840) (.row 18868 3552 18868 20300)))
      (.pair (.pair (.row 18870 6970 9100 11310) (.row 19040 3500 19040 20300))
        (.pair (.row 19500 7000 9860 10140) (.row 19604 5304 15860 19604)))))

private def cycle3Stage1Block20 : Rows :=
  (.pair (.pair (.pair (.pair (.row 19680 3280 20800 21840) (.row 19720 4640 20280 23800))
        (.pair (.row 19856 3364 19856 20300) (.row 20128 6496 12444 16900)))
      (.pair (.pair (.row 20160 8904 13104 21000) (.row 20280 8450 9360 15470))
        (.pair (.row 20300 4060 17500 19040) (.row 20384 6832 10192 11200))))
    (.pair (.pair (.pair (.row 20496 7644 12688 18868) (.row 21000 3500 20300 21000))
        (.pair (.row 21840 7000 10920 11200) (.row 22048 8200 9048 11872)))
      (.pair (.pair (.row 22100 4520 18020 20300) (.row 22600 4520 23200 26520))
        (.pair (.row 23660 8788 9048 12740) (.row 23800 4760 24360 28000)))))

private def cycle3Stage1Block21 : Rows :=
  (.pair (.pair (.pair (.row 24050 6290 15470 19680)
        (.pair (.row 24240 9360 10100 16900) (.row 24360 8120 16800 23800)))
      (.pair (.row 24505 11310 15470 26000)
        (.pair (.row 24600 9000 9860 10660) (.row 25160 8400 10100 12580))))
    (.pair (.pair (.row 25440 8320 10600 15000)
        (.pair (.row 25584 8200 10816 15096) (.row 26000 9250 13600 21250)))
      (.pair (.pair (.row 27608 7616 14924 20300) (.row 28832 6784 16184 20280))
        (.pair (.row 28900 6970 14280 14450) (.row 29750 9860 10140 14000)))))

private def cycle3Stage1Table : Rows :=
  (.pair (.pair (.pair (.pair cycle3Stage1Block0 cycle3Stage1Block1)
        (.pair cycle3Stage1Block2
          (.pair cycle3Stage1Block3 cycle3Stage1Block4)))
      (.pair (.pair cycle3Stage1Block5
          (.pair cycle3Stage1Block6 cycle3Stage1Block7))
        (.pair cycle3Stage1Block8
          (.pair cycle3Stage1Block9 cycle3Stage1Block10))))
    (.pair (.pair (.pair cycle3Stage1Block11 cycle3Stage1Block12)
        (.pair cycle3Stage1Block13
          (.pair cycle3Stage1Block14 cycle3Stage1Block15)))
      (.pair (.pair cycle3Stage1Block16
          (.pair cycle3Stage1Block17 cycle3Stage1Block18))
        (.pair cycle3Stage1Block19
          (.pair cycle3Stage1Block20 cycle3Stage1Block21)))))

private def cycle3Stage2Block0 : Rows :=
  (.pair (.pair (.pair (.pair (.row 745 745 4575 5110) (.row 820 1040 2650 2870))
        (.pair (.row 1020 1700 2080 2340) (.row 1060 1300 3180 4000)))
      (.pair (.pair (.row 1220 1220 3900 4640) (.row 1250 1700 2500 2800))
        (.pair (.row 1300 1560 4060 5300) (.row 1369 1369 3367 3552))))
    (.pair (.pair (.pair (.row 1456 2716 2900 5304) (.row 1560 2600 4760 7200))
        (.pair (.row 1624 2260 2436 3536) (.row 1696 2184 6784 8840)))
      (.pair (.pair (.row 1750 2450 7400 9750) (.row 1780 2730 6290 8900))
        (.pair (.row 1820 1750 3570 3640) (.row 1850 1850 3390 3640)))))

private def cycle3Stage2Block1 : Rows :=
  (.pair (.pair (.pair (.pair (.row 1856 2800 13456 16224) (.row 1904 1904 3416 4200))
        (.pair (.row 1930 2912 3298 5790) (.row 1960 1960 4200 5600)))
      (.pair (.pair (.row 1968 1856 4920 6344) (.row 2000 1040 9100 9860))
        (.pair (.row 2037 2037 3367 4046) (.row 2050 2460 2960 4420))))
    (.pair (.pair (.pair (.row 2184 1456 5068 5124) (.row 2220 2220 3500 4640))
        (.pair (.row 2260 2600 3050 3390) (.row 2380 2380 3500 3640)))
      (.pair (.pair (.row 2400 2000 4160 5040) (.row 2436 2716 4060 6216))
        (.pair (.row 2450 2450 3640 5110) (.row 2460 2050 6720 8450)))))

private def cycle3Stage2Block2 : Rows :=
  (.pair (.pair (.pair (.pair (.row 2500 2500 3400 3900) (.row 2535 2366 3796 5070))
        (.pair (.row 2600 2260 3900 4240) (.row 2716 2716 3416 4732)))
      (.pair (.pair (.row 2730 1960 4930 5850) (.row 2738 1776 5180 5476))
        (.pair (.row 2800 1960 4880 4920) (.row 2870 2870 3416 4046))))
    (.pair (.pair (.pair (.row 2900 3500 16820 20280) (.row 2912 1456 7616 8400))
        (.pair (.row 2925 1930 5180 5850) (.row 2928 976 11236 11700)))
      (.pair (.pair (.row 2958 1968 5300 6188) (.row 2960 2500 5460 7400))
        (.pair (.row 3000 2080 4920 5000) (.row 3050 2260 4575 5365)))))

private def cycle3Stage2Block3 : Rows :=
  (.pair (.pair (.pair (.pair (.row 3052 3180 3796 6104) (.row 3108 4284 5180 9184))
        (.pair (.row 3120 1360 7800 8120) (.row 3180 1750 16854 18496)))
      (.pair (.pair (.row 3248 1624 7000 7616) (.row 3280 2600 4240 4920))
        (.pair (.row 3298 2037 6565 7888) (.row 3332 2450 12614 14924))))
    (.pair (.pair (.pair (.row 3360 2380 9100 11200) (.row 3364 2436 9860 12064))
        (.pair (.row 3367 1369 8281 8480) (.row 3380 2600 4420 5460)))
      (.pair (.pair (.row 3390 2260 5068 5328) (.row 3392 3248 3536 5088))
        (.pair (.row 3400 2600 4760 6240) (.row 3416 1060 19604 20496)))))

private def cycle3Stage2Block4 : Rows :=
  (.pair (.pair (.pair (.pair (.row 3480 4240 5220 9100) (.row 3500 580 20280 20300))
        (.pair (.row 3536 3050 3934 5304) (.row 3552 3248 5328 8000)))
      (.pair (.pair (.row 3640 2535 5600 7225) (.row 3660 5661 8125 13664))
        (.pair (.row 3700 1850 6720 6970) (.row 3796 4056 4964 8500))))
    (.pair (.pair (.pair (.row 3874 3390 3874 5476) (.row 3885 2925 4640 6125))
        (.pair (.row 3900 3250 4060 5490) (.row 3934 3364 3934 5050)))
      (.pair (.pair (.row 3944 3552 3944 6104) (.row 4000 1560 13600 14840))
        (.pair (.row 4046 2380 5712 6188) (.row 4056 2600 5408 6552)))))

private def cycle3Stage2Block5 : Rows :=
  (.pair (.pair (.pair (.pair (.row 4060 1696 11956 13260) (.row 4144 3416 4144 4872))
        (.pair (.row 4160 3364 4160 5476) (.row 4176 2050 11934 13664)))
      (.pair (.pair (.row 4200 3360 4760 7000) (.row 4234 3900 4046 4234))
        (.pair (.row 4240 1700 8480 8900) (.row 4250 1700 10500 11600))))
    (.pair (.pair (.pair (.row 4292 3108 4964 6728) (.row 4420 3500 4420 6360))
        (.pair (.row 4452 3640 4452 6748) (.row 4500 1560 13650 14790)))
      (.pair (.pair (.row 4520 4520 15860 20300) (.row 4524 2500 6084 6496))
        (.pair (.row 4575 1220 14045 14625) (.row 4624 1904 8296 8840)))))

private def cycle3Stage2Block6 : Rows :=
  (.pair (.pair (.pair (.pair (.row 4640 2000 7800 8120) (.row 4732 2366 6734 7280))
        (.pair (.row 4760 1750 9520 10150) (.row 4872 2184 8120 9184)))
      (.pair (.pair (.row 4880 3400 4880 6360) (.row 4900 3500 4760 5460))
        (.pair (.row 4920 1360 12300 12580) (.row 4930 3390 4930 5600))))
    (.pair (.pair (.pair (.row 4964 3050 5824 7446) (.row 5032 3248 6222 8450))
        (.pair (.row 5040 4452 6552 10500) (.row 5044 2716 6304 6500)))
      (.pair (.pair (.row 5050 745 24240 24505) (.row 5068 3367 5068 5901))
        (.pair (.row 5070 3380 5200 5460) (.row 5088 3108 5512 6500)))))

private def cycle3Stage2Block7 : Rows :=
  (.pair (.pair (.pair (.pair (.row 5100 2380 7500 8480) (.row 5110 7250 7446 14504))
        (.pair (.row 5124 3416 5166 6790) (.row 5166 5166 8736 13650)))
      (.pair (.pair (.row 5180 3900 4640 5180) (.row 5200 2380 7500 8320))
        (.pair (.row 5220 5220 7140 12000) (.row 5250 1750 10150 10500))))
    (.pair (.pair (.pair (.row 5300 4060 4420 6360) (.row 5304 3500 5304 5476))
        (.pair (.row 5328 2220 8064 8364) (.row 5330 5180 6000 10660)))
      (.pair (.pair (.row 5365 1850 9750 9860) (.row 5408 3536 5200 5824))
        (.pair (.row 5460 3500 5460 5600) (.row 5476 2738 6734 7104)))))

private def cycle3Stage2Block8 : Rows :=
  (.pair (.pair (.pair (.pair (.row 5512 1904 11236 12300) (.row 5600 2800 6720 7280))
        (.pair (.row 5650 2260 11600 13260) (.row 5684 3416 5684 7140)))
      (.pair (.pair (.row 5712 3416 5712 6104) (.row 5790 3400 5790 6250))
        (.pair (.row 5824 1456 13664 14000) (.row 5850 2460 10500 12240))))
    (.pair (.pair (.pair (.row 5880 2184 9184 9800) (.row 5887 2436 10150 11774))
        (.pair (.row 5901 3934 5068 6734) (.row 5920 3400 5920 6360)))
      (.pair (.pair (.row 5936 5088 5684 10004) (.row 6000 3000 6800 7000))
        (.pair (.row 6032 3874 8480 11774) (.row 6084 3900 5304 6084)))))

private def cycle3Stage2Block9 : Rows :=
  (.pair (.pair (.pair (.pair (.row 6104 4046 5110 6104) (.row 6120 6120 6360 12000))
        (.pair (.row 6125 2450 8400 8750) (.row 6188 4046 5250 5936)))
      (.pair (.pair (.row 6205 4234 25584 29750) (.row 6216 2900 7252 7488))
        (.pair (.row 6222 2650 8906 10404) (.row 6250 2500 8750 9750))))
    (.pair (.pair (.pair (.row 6290 4200 5050 6290) (.row 6304 3900 5476 6304))
        (.pair (.row 6344 5044 7888 12444) (.row 6360 4160 5300 7500)))
      (.pair (.pair (.row 6496 3640 6104 6496) (.row 6500 1220 18020 18200))
        (.pair (.row 6528 3248 6800 7872) (.row 6565 3885 7225 10100)))))

private def cycle3Stage2Block10 : Rows :=
  (.pair (.pair (.pair (.pair (.row 6630 2500 9520 10660) (.row 6660 4440 5250 5850))
        (.pair (.row 6720 5040 5600 9520) (.row 6734 4046 5600 6734)))
      (.pair (.pair (.row 6748 5044 8900 13496) (.row 6750 2340 9840 10500))
        (.pair (.row 6760 2600 9100 10140) (.row 6784 1968 11600 11872))))
    (.pair (.pair (.pair (.row 6790 6790 13650 20300) (.row 6832 3500 6748 6832))
        (.pair (.row 6960 3400 6960 8200) (.row 6970 4640 5050 6970)))
      (.pair (.pair (.row 7000 2800 9100 10500) (.row 7076 3900 6104 7076))
        (.pair (.row 7098 3796 14196 17680) (.row 7104 4920 5032 6032)))))

private def cycle3Stage2Block11 : Rows :=
  (.pair (.pair (.pair (.pair (.row 7140 4760 5068 7308) (.row 7200 3000 8120 8320))
        (.pair (.row 7208 3392 8092 10140) (.row 7225 3570 6970 8500)))
      (.pair (.pair (.row 7250 2500 9750 10150) (.row 7252 3640 6748 7252))
        (.pair (.row 7280 3500 7140 7280) (.row 7298 4872 5050 7298))))
    (.pair (.pair (.pair (.row 7308 2436 12600 14196) (.row 7400 4440 10600 14560))
        (.pair (.row 7442 4880 5124 7076) (.row 7446 4964 5936 9540)))
      (.pair (.pair (.row 7488 4056 6216 7200) (.row 7616 4200 6104 7616))
        (.pair (.row 7625 3050 9750 11600) (.row 7644 3364 7644 8200)))))

private def cycle3Stage2Block12 : Rows :=
  (.pair (.pair (.pair (.pair (.row 7735 2450 16900 18870) (.row 7800 3380 9860 12240))
        (.pair (.row 7888 3016 19856 22600) (.row 8000 2080 18200 19720)))
      (.pair (.pair (.row 8064 3360 8064 8736) (.row 8092 3332 8296 8364))
        (.pair (.row 8120 1560 27608 28832) (.row 8160 3000 14560 17000))))
    (.pair (.pair (.pair (.row 8200 4920 5920 8840) (.row 8281 3367 8281 8736))
        (.pair (.row 8296 4640 6104 8296) (.row 8320 4640 8320 12000)))
      (.pair (.pair (.row 8364 3052 9248 10004) (.row 8400 5166 5600 6734))
        (.pair (.row 8450 3380 9750 11830) (.row 8480 4760 6032 7208)))))

private def cycle3Stage2Block13 : Rows :=
  (.pair (.pair (.pair (.pair (.row 8500 8500 12000 20300) (.row 8700 5220 5920 6500))
        (.pair (.row 8736 4144 9464 12600) (.row 8750 3500 8400 9100)))
      (.pair (.pair (.row 8840 3400 14560 17400) (.row 8900 1780 16820 17000))
        (.pair (.row 8904 4452 8092 11200) (.row 8906 5476 8906 13650))))
    (.pair (.pair (.pair (.row 9048 7250 7298 13872) (.row 9100 6790 7250 13260))
        (.pair (.row 9184 4732 6748 9184) (.row 9248 1904 17680 18496)))
      (.pair (.pair (.row 9250 5110 6360 9250) (.row 9275 1930 17680 18550))
        (.pair (.row 9360 3000 13104 15096) (.row 9464 3640 8736 9464)))))

private def cycle3Stage2Block14 : Rows :=
  (.pair (.pair (.pair (.pair (.row 9520 4760 7000 7280) (.row 9540 3796 8500 8904))
        (.pair (.row 9750 2000 16900 17500) (.row 9800 1960 18200 19040)))
      (.pair (.pair (.row 9860 5100 6500 8120) (.row 10000 5000 6800 7800))
        (.pair (.row 10004 5300 6344 8364) (.row 10045 3640 9275 10045))))
    (.pair (.pair (.pair (.row 10080 3360 10920 12600) (.row 10100 6360 10100 15860))
        (.pair (.row 10140 2340 16900 18200) (.row 10150 3180 17680 20300)))
      (.pair (.pair (.row 10192 4732 7252 8400) (.row 10200 4060 8500 9840))
        (.pair (.row 10404 4284 8364 10200) (.row 10600 2460 14500 14840)))))

private def cycle3Stage2Block15 : Rows :=
  (.pair (.pair (.pair (.pair (.row 10608 6344 12600 18496) (.row 10660 4420 8200 8700))
        (.pair (.row 10816 5824 6344 7800) (.row 10880 6000 6104 8296)))
      (.pair (.pair (.row 10920 4060 9100 9520) (.row 10980 4872 10980 14892))
        (.pair (.row 11050 5650 6630 8120) (.row 11200 3360 14000 16240))))
    (.pair (.pair (.pair (.row 11236 4452 18020 22048) (.row 11271 3536 12614 14790))
        (.pair (.row 11310 2900 13260 14000) (.row 11403 4575 11403 14892)))
      (.pair (.pair (.row 11492 6188 6240 8788) (.row 11600 4880 8120 10200))
        (.pair (.row 11774 6496 10150 15834) (.row 11830 3640 11830 13650)))))

private def cycle3Stage2Block16 : Rows :=
  (.pair (.pair (.pair (.pair (.row 11840 5920 7000 7800) (.row 11872 5936 9464 14280))
        (.pair (.row 11890 11600 12300 23660) (.row 11956 8736 11956 20300)))
      (.pair (.pair (.row 12000 5200 8000 8400) (.row 12240 5100 8400 10980))
        (.pair (.row 12300 4640 12300 15860) (.row 12444 5408 8092 10980))))
    (.pair (.pair (.pair (.row 12480 2720 15600 16240) (.row 12500 4000 14500 17500))
        (.pair (.row 12600 4200 10080 10920) (.row 12614 3416 12614 13650)))
      (.pair (.pair (.row 12688 5936 7400 8296) (.row 12750 6500 6800 10500))
        (.pair (.row 13000 2600 16800 17000) (.row 13104 2184 20496 21000)))))

private def cycle3Stage2Block17 : Rows :=
  (.pair (.pair (.pair (.pair (.row 13120 5200 8480 9840) (.row 13260 6500 7140 8200))
        (.pair (.row 13328 6216 7616 8120) (.row 13456 6496 7076 8700)))
      (.pair (.pair (.row 13496 5901 9275 13496) (.row 13600 5920 8700 12580))
        (.pair (.row 13650 5180 11830 15750) (.row 13664 3416 14560 16184))))
    (.pair (.pair (.pair (.row 13804 6784 7175 11271) (.row 13872 5712 8500 11492))
        (.pair (.row 14000 6760 6960 9800) (.row 14045 6360 9275 14045)))
      (.pair (.pair (.row 14196 6734 7098 9464) (.row 14280 2380 20160 20300))
        (.pair (.row 14450 6800 7140 9860) (.row 14500 2900 18200 19500)))))

private def cycle3Stage2Block18 : Rows :=
  (.pair (.pair (.pair (.pair (.row 14504 6216 14840 20384) (.row 14560 5070 11200 14450))
        (.pair (.row 14625 4575 12000 14625) (.row 14840 2450 24050 25440)))
      (.pair (.pair (.row 14892 4964 10080 11236) (.row 14924 6104 14924 20300))
        (.pair (.row 15000 2900 17400 17500) (.row 15096 5032 11236 14196))))
    (.pair (.pair (.pair (.row 15300 5460 9540 10200) (.row 15470 5180 11310 14450))
        (.pair (.row 15600 4160 14840 17400) (.row 15750 4200 13650 15750)))
      (.pair (.pair (.row 15834 5887 9100 11403) (.row 15860 7208 7442 9750))
        (.pair (.row 16184 7225 7616 11271) (.row 16224 5200 10816 13104)))))

private def cycle3Stage2Block19 : Rows :=
  (.pair (.pair (.pair (.pair (.row 16240 7616 8120 13496) (.row 16800 6720 9520 14000))
        (.pair (.row 16820 4640 16820 20300) (.row 16854 5936 9540 11236)))
      (.pair (.pair (.row 16900 3640 15860 16900) (.row 17000 5050 13650 17000))
        (.pair (.row 17340 4420 13600 15300) (.row 17400 4640 13000 14840))))
    (.pair (.pair (.pair (.row 17500 4200 17500 20300) (.row 17680 6000 14840 19720))
        (.pair (.row 18020 4200 15860 18020) (.row 18200 3640 19040 21000)))
      (.pair (.pair (.row 18496 7616 8296 10200) (.row 18500 7400 8750 9750))
        (.pair (.row 18550 6205 10045 11840) (.row 18868 3552 18868 20300)))))

private def cycle3Stage2Block20 : Rows :=
  (.pair (.pair (.pair (.pair (.row 19040 3500 19040 20300) (.row 19500 3400 19500 20300))
        (.pair (.row 19604 5304 15860 19604) (.row 19680 2720 24600 25160)))
      (.pair (.pair (.row 19720 4640 20280 23800) (.row 19856 3364 19856 20300))
        (.pair (.row 20128 6496 12444 16900) (.row 20160 8904 13104 21000))))
    (.pair (.pair (.pair (.row 20280 8450 9360 15470) (.row 20300 4060 17500 19040))
        (.pair (.row 20384 6832 10192 11200) (.row 20400 4080 16820 17500)))
      (.pair (.pair (.row 20496 7644 12688 18868) (.row 20800 8480 9520 15600))
        (.pair (.row 20880 7500 13496 19604) (.row 21000 3500 20300 21000)))))

private def cycle3Stage2Block21 : Rows :=
  (.pair (.pair (.pair (.pair (.row 21250 3900 26000 28900) (.row 21840 7000 10920 11200))
        (.pair (.row 21970 3380 21840 22100) (.row 22048 8200 9048 11872)))
      (.pair (.pair (.row 22100 4520 18020 20300) (.row 22848 6104 12600 13664))
        (.pair (.row 23200 5512 20128 24360) (.row 24050 6290 15470 19680))))
    (.pair (.pair (.pair (.row 24240 9360 10100 16900) (.row 24360 8120 16800 23800))
        (.pair (.row 24505 11310 15470 26000) (.row 25440 8320 10600 15000)))
      (.pair (.pair (.row 25584 8200 10816 15096) (.row 26000 5000 21840 25160))
        (.pair (.row 26520 4872 20128 22600) (.row 27608 7616 14924 20300)))))

private def cycle3Stage2Block22 : Rows :=
  (.pair (.row 28000 5600 18200 21000)
    (.pair (.row 28832 6784 16184 20280) (.row 29750 9860 10140 14000)))

private def cycle3Stage2Table : Rows :=
  (.pair (.pair (.pair (.pair cycle3Stage2Block0 cycle3Stage2Block1)
        (.pair cycle3Stage2Block2
          (.pair cycle3Stage2Block3 cycle3Stage2Block4)))
      (.pair (.pair cycle3Stage2Block5
          (.pair cycle3Stage2Block6 cycle3Stage2Block7))
        (.pair cycle3Stage2Block8
          (.pair cycle3Stage2Block9 cycle3Stage2Block10))))
    (.pair (.pair (.pair cycle3Stage2Block11
          (.pair cycle3Stage2Block12 cycle3Stage2Block13))
        (.pair cycle3Stage2Block14
          (.pair cycle3Stage2Block15 cycle3Stage2Block16)))
      (.pair (.pair cycle3Stage2Block17
          (.pair cycle3Stage2Block18 cycle3Stage2Block19))
        (.pair cycle3Stage2Block20
          (.pair cycle3Stage2Block21 cycle3Stage2Block22)))))

private def cycle3Stage3Block0 : Rows :=
  (.pair (.pair (.pair (.pair (.row 600 1020 2000 2380) (.row 745 745 4575 5110))
        (.pair (.row 1060 1300 3180 4000) (.row 1120 1456 3000 3944)))
      (.pair (.pair (.row 1220 1220 3900 4640) (.row 1250 1250 4200 5050))
        (.pair (.row 1300 1560 4060 5300) (.row 1369 1369 3367 3552))))
    (.pair (.pair (.pair (.row 1560 2600 4760 7200) (.row 1624 1820 3052 3248))
        (.pair (.row 1696 2184 6784 8840) (.row 1740 1300 4500 4640)))
      (.pair (.pair (.row 1750 2450 7400 9750) (.row 1780 2730 6290 8900))
        (.pair (.row 1856 2800 13456 16224) (.row 1904 1904 3416 4200)))))

private def cycle3Stage3Block1 : Rows :=
  (.pair (.pair (.pair (.pair (.row 1924 1850 3536 4234) (.row 1930 2912 3298 5790))
        (.pair (.row 1950 2380 2900 3120) (.row 1960 1960 4200 5600)))
      (.pair (.pair (.row 1968 1856 4920 6344) (.row 2000 820 8320 8500))
        (.pair (.row 2037 2037 3367 4046) (.row 2050 2460 2960 4420))))
    (.pair (.pair (.pair (.row 2100 1820 4200 5180) (.row 2184 1456 5068 5124))
        (.pair (.row 2220 2220 3500 4640) (.row 2260 2600 3050 3390)))
      (.pair (.pair (.row 2380 2380 3500 3640) (.row 2400 2000 4160 5040))
        (.pair (.row 2436 2716 4060 6216) (.row 2450 2450 3640 5110)))))

private def cycle3Stage3Block2 : Rows :=
  (.pair (.pair (.pair (.pair (.row 2460 2050 6720 8450) (.row 2500 2050 4200 4250))
        (.pair (.row 2600 2260 3900 4240) (.row 2650 2730 8480 11050)))
      (.pair (.pair (.row 2716 2716 3416 4732) (.row 2730 1960 4930 5850))
        (.pair (.row 2738 2960 3108 4292) (.row 2800 1820 5180 5600))))
    (.pair (.pair (.pair (.row 2870 2870 3416 4046) (.row 2900 3500 16820 20280))
        (.pair (.row 2912 1456 7616 8400) (.row 2925 1930 5180 5850)))
      (.pair (.pair (.row 2960 2500 5460 7400) (.row 3016 2460 4144 5044))
        (.pair (.row 3050 2260 4575 5365) (.row 3052 3180 3796 6104)))))

private def cycle3Stage3Block3 : Rows :=
  (.pair (.pair (.pair (.pair (.row 3180 1750 16854 18496) (.row 3248 1624 7000 7616))
        (.pair (.row 3280 2600 4240 4920) (.row 3298 2037 6565 7888)))
      (.pair (.pair (.row 3332 2450 12614 14924) (.row 3360 2380 9100 11200))
        (.pair (.row 3364 2900 3944 4524) (.row 3367 1369 8281 8480))))
    (.pair (.pair (.pair (.row 3380 2600 4420 5460) (.row 3390 2260 5068 5328))
        (.pair (.row 3392 3248 3536 5088) (.row 3400 3390 3400 5110)))
      (.pair (.pair (.row 3416 1060 19604 20496) (.row 3480 4240 5220 9100))
        (.pair (.row 3500 3380 3480 4900) (.row 3536 3050 3934 5304)))))

private def cycle3Stage3Block4 : Rows :=
  (.pair (.pair (.pair (.pair (.row 3552 3248 5328 8000) (.row 3640 2535 5600 7225))
        (.pair (.row 3700 1850 6720 6970) (.row 3774 2958 4292 5330)))
      (.pair (.pair (.row 3796 4056 4964 8500) (.row 3874 3390 3874 5476))
        (.pair (.row 3885 2925 4640 6125) (.row 3900 1250 20880 21970))))
    (.pair (.pair (.pair (.row 3934 3364 3934 5050) (.row 3944 3552 3944 6104))
        (.pair (.row 4000 1560 13600 14840) (.row 4046 2380 5712 6188)))
      (.pair (.pair (.row 4056 3536 6084 9100) (.row 4060 1696 11956 13260))
        (.pair (.row 4100 820 16800 16820) (.row 4144 3416 4144 4872)))))

private def cycle3Stage3Block5 : Rows :=
  (.pair (.pair (.pair (.pair (.row 4176 2928 4872 6120) (.row 4200 3360 4760 7000))
        (.pair (.row 4234 3900 4046 4234) (.row 4250 5100 5300 10000)))
      (.pair (.pair (.row 4284 2716 7140 9184) (.row 4368 1904 8120 8904))
        (.pair (.row 4420 3500 4420 6360) (.row 4452 3640 4452 6748))))
    (.pair (.pair (.pair (.row 4520 4520 15860 20300) (.row 4524 2500 6084 6496))
        (.pair (.row 4550 2960 5300 5460) (.row 4575 1220 14045 14625)))
      (.pair (.pair (.row 4624 1904 8296 8840) (.row 4640 2000 7800 8120))
        (.pair (.row 4732 2912 5460 6188) (.row 4760 1750 9520 10150)))))

private def cycle3Stage3Block6 : Rows :=
  (.pair (.pair (.pair (.pair (.row 4800 4880 10880 15600) (.row 4872 2184 8120 9184))
        (.pair (.row 4880 3400 4880 6360) (.row 4896 3120 5712 7488)))
      (.pair (.pair (.row 4900 3500 4760 5460) (.row 4920 3700 4624 5124))
        (.pair (.row 4930 3390 4930 5600) (.row 4964 3050 5824 7446))))
    (.pair (.pair (.pair (.row 5032 3248 6222 8450) (.row 5040 4056 4176 5880))
        (.pair (.row 5044 2716 6304 6500) (.row 5050 745 24240 24505)))
      (.pair (.pair (.row 5068 3367 5068 5901) (.row 5070 3380 5200 5460))
        (.pair (.row 5088 3108 5512 6500) (.row 5100 4000 4420 5180)))))

private def cycle3Stage3Block7 : Rows :=
  (.pair (.pair (.pair (.pair (.row 5110 7250 7446 14504) (.row 5124 3416 5166 6790))
        (.pair (.row 5166 5166 8736 13650) (.row 5180 3900 4640 5180)))
      (.pair (.pair (.row 5200 3120 8120 10600) (.row 5220 5220 7140 12000))
        (.pair (.row 5250 3640 5110 5250) (.row 5300 4060 4420 6360))))
    (.pair (.pair (.pair (.row 5304 3500 5304 5476) (.row 5328 2220 8064 8364))
        (.pair (.row 5365 1850 9750 9860) (.row 5408 3536 5200 5824)))
      (.pair (.pair (.row 5460 3500 5460 5600) (.row 5476 2738 6734 7104))
        (.pair (.row 5512 1904 11236 12300) (.row 5550 4060 6660 10000)))))

private def cycle3Stage3Block8 : Rows :=
  (.pair (.pair (.pair (.pair (.row 5600 2800 6720 7280) (.row 5684 3416 5684 7140))
        (.pair (.row 5746 4732 6500 10608) (.row 5790 3400 5790 6250)))
      (.pair (.pair (.row 5824 1456 13664 14000) (.row 5850 3390 5850 6360))
        (.pair (.row 5880 2184 9184 9800) (.row 5887 2436 10150 11774))))
    (.pair (.pair (.pair (.row 5901 3934 5068 6734) (.row 5920 3400 5920 6360))
        (.pair (.row 5936 5088 5684 10004) (.row 6000 3000 10100 12500)))
      (.pair (.pair (.row 6032 3874 8480 11774) (.row 6104 4046 5110 6104))
        (.pair (.row 6120 6120 6360 12000) (.row 6125 2450 8400 8750)))))

private def cycle3Stage3Block9 : Rows :=
  (.pair (.pair (.pair (.pair (.row 6188 4046 5250 5936) (.row 6205 4234 25584 29750))
        (.pair (.row 6216 2900 7252 7488) (.row 6250 2500 8750 9750)))
      (.pair (.pair (.row 6290 4200 5050 6290) (.row 6304 3900 5476 6304))
        (.pair (.row 6344 5044 7888 12444) (.row 6360 2400 13000 14840))))
    (.pair (.pair (.pair (.row 6496 3640 6104 6496) (.row 6500 1220 18020 18200))
        (.pair (.row 6565 3885 7225 10100) (.row 6630 2500 9520 10660)))
      (.pair (.pair (.row 6720 5040 5600 9520) (.row 6734 4046 5600 6734))
        (.pair (.row 6748 5044 8900 13496) (.row 6760 2600 9100 10140)))))

private def cycle3Stage3Block10 : Rows :=
  (.pair (.pair (.pair (.pair (.row 6784 1968 11600 11872) (.row 6790 6790 13650 20300))
        (.pair (.row 6800 3480 7400 9520) (.row 6832 3500 6748 6832)))
      (.pair (.pair (.row 6960 3400 6960 8200) (.row 6970 4640 5050 6970))
        (.pair (.row 7000 4200 5600 7000) (.row 7076 3900 6104 7076))))
    (.pair (.pair (.pair (.row 7098 3796 14196 17680) (.row 7104 4920 5032 6032))
        (.pair (.row 7140 4760 5068 7308) (.row 7200 3000 8120 8320)))
      (.pair (.pair (.row 7208 3392 8092 10140) (.row 7225 4250 6630 9520))
        (.pair (.row 7250 2500 9750 10150) (.row 7252 3640 6748 7252)))))

private def cycle3Stage3Block11 : Rows :=
  (.pair (.pair (.pair (.pair (.row 7280 3500 7140 7280) (.row 7298 4872 5050 7298))
        (.pair (.row 7308 2436 12600 14196) (.row 7400 3700 8092 10608)))
      (.pair (.pair (.row 7442 4880 5124 7076) (.row 7446 4964 5936 9540))
        (.pair (.row 7488 4056 6216 7200) (.row 7616 4200 6104 7616))))
    (.pair (.pair (.pair (.row 7644 3364 7644 8200) (.row 7800 3380 9860 12240))
        (.pair (.row 7888 4292 6528 8900) (.row 8000 3280 8320 8400)))
      (.pair (.pair (.row 8064 3360 8064 8736) (.row 8092 3332 8296 8364))
        (.pair (.row 8120 1560 27608 28832) (.row 8200 4920 5920 8840)))))

private def cycle3Stage3Block12 : Rows :=
  (.pair (.pair (.pair (.pair (.row 8281 3367 8281 8736) (.row 8296 4640 6104 8296))
        (.pair (.row 8320 4640 8320 12000) (.row 8364 3052 9248 10004)))
      (.pair (.pair (.row 8400 5166 5600 6734) (.row 8450 1820 16900 17680))
        (.pair (.row 8480 4760 6032 7208) (.row 8500 8500 12000 20300))))
    (.pair (.pair (.pair (.row 8700 5220 5920 6500) (.row 8736 4144 9464 12600))
        (.pair (.row 8788 4732 6500 9048) (.row 8840 3400 14560 17400)))
      (.pair (.pair (.row 8900 1780 16820 17000) (.row 8904 4452 8092 11200))
        (.pair (.row 8906 5476 8906 13650) (.row 9000 5460 6000 9540)))))

private def cycle3Stage3Block13 : Rows :=
  (.pair (.pair (.pair (.pair (.row 9048 7250 7298 13872) (.row 9100 2380 18500 20280))
        (.pair (.row 9150 4160 7625 7735) (.row 9184 4732 6748 9184)))
      (.pair (.pair (.row 9248 1904 17680 18496) (.row 9250 5110 6360 9250))
        (.pair (.row 9275 1930 17680 18550) (.row 9360 3000 13104 15096))))
    (.pair (.pair (.pair (.row 9464 3640 8736 9464) (.row 9520 4760 7000 7280))
        (.pair (.row 9540 3796 8500 8904) (.row 9620 4292 11492 15000)))
      (.pair (.pair (.row 9750 2000 16900 17500) (.row 9800 1960 18200 19040))
        (.pair (.row 9860 5100 6500 8120) (.row 10004 5300 6344 8364)))))

private def cycle3Stage3Block14 : Rows :=
  (.pair (.pair (.pair (.pair (.row 10045 3640 9275 10045) (.row 10080 3360 10920 12600))
        (.pair (.row 10100 6360 10100 15860) (.row 10140 3900 8840 9100)))
      (.pair (.pair (.row 10150 3180 17680 20300) (.row 10192 4732 7252 8400))
        (.pair (.row 10200 5920 6120 7000) (.row 10404 5304 7140 10404))))
    (.pair (.pair (.pair (.row 10600 2460 14500 14840) (.row 10608 6344 12600 18496))
        (.pair (.row 10660 4420 8200 8700) (.row 10816 5408 7280 10608)))
      (.pair (.pair (.row 10920 4060 9100 9520) (.row 10980 4872 10980 14892))
        (.pair (.row 11050 5650 6630 8120) (.row 11200 3360 14000 16240)))))

private def cycle3Stage3Block15 : Rows :=
  (.pair (.pair (.pair (.pair (.row 11236 4452 18020 22048) (.row 11310 2900 13260 14000))
        (.pair (.row 11403 4575 11403 14892) (.row 11424 2928 13120 13328)))
      (.pair (.pair (.row 11600 2380 18500 19720) (.row 11700 4420 8900 10080))
        (.pair (.row 11774 6496 10150 15834) (.row 11830 3640 11830 13650))))
    (.pair (.pair (.pair (.row 11840 5920 7000 7800) (.row 11872 5936 9464 14280))
        (.pair (.row 11956 8736 11956 20300) (.row 12000 2000 20400 20800)))
      (.pair (.pair (.row 12240 5100 8400 10980) (.row 12300 4640 12300 15860))
        (.pair (.row 12376 5124 13804 18200) (.row 12444 5408 8092 10980)))))

private def cycle3Stage3Block16 : Rows :=
  (.pair (.pair (.pair (.pair (.row 12500 2050 20800 21250) (.row 12580 5180 13000 17340))
        (.pair (.row 12600 4200 10080 10920) (.row 12614 3416 12614 13650)))
      (.pair (.pair (.row 12688 5936 7400 8296) (.row 12740 5110 8400 10150))
        (.pair (.row 13000 2600 16800 17000) (.row 13104 2184 20496 21000))))
    (.pair (.pair (.pair (.row 13260 6500 7140 8200) (.row 13440 2800 16240 16800))
        (.pair (.row 13456 6496 7076 8700) (.row 13496 5901 9275 13496)))
      (.pair (.pair (.row 13500 6750 12500 18550) (.row 13600 5200 9520 12480))
        (.pair (.row 13650 5180 11830 15750) (.row 13872 5712 8500 11492)))))

private def cycle3Stage3Block17 : Rows :=
  (.pair (.pair (.pair (.pair (.row 14000 6760 6960 9800) (.row 14045 6360 9275 14045))
        (.pair (.row 14196 6734 7098 9464) (.row 14280 2380 20160 20300)))
      (.pair (.pair (.row 14350 4060 11890 12750) (.row 14450 4420 12750 15470))
        (.pair (.row 14500 2900 18200 19500) (.row 14504 6216 14840 20384))))
    (.pair (.pair (.pair (.row 14560 5070 11200 14450) (.row 14625 4575 12000 14625))
        (.pair (.row 14790 2960 20300 22100) (.row 14800 3660 16240 18500)))
      (.pair (.pair (.row 14840 2450 24050 25440) (.row 14892 4964 10080 11236))
        (.pair (.row 14924 6104 14924 20300) (.row 15000 2900 17400 17500)))))

private def cycle3Stage3Block18 : Rows :=
  (.pair (.pair (.pair (.pair (.row 15096 5032 11236 14196) (.row 15470 5180 11310 14450))
        (.pair (.row 15750 4200 13650 15750) (.row 15834 5887 9100 11403)))
      (.pair (.pair (.row 15860 7208 7442 9750) (.row 16184 7225 7616 11271))
        (.pair (.row 16224 5200 10816 13104) (.row 16240 7616 8120 13496))))
    (.pair (.pair (.pair (.row 16800 6720 9520 14000) (.row 16820 4640 16820 20300))
        (.pair (.row 16854 5936 9540 11236) (.row 16900 3640 15860 16900)))
      (.pair (.pair (.row 17000 3400 21000 23200) (.row 17340 4420 13600 15300))
        (.pair (.row 17400 4640 13000 14840) (.row 17500 4200 17500 20300)))))

private def cycle3Stage3Block19 : Rows :=
  (.pair (.pair (.pair (.pair (.row 17680 6000 14840 19720) (.row 18020 4200 15860 18020))
        (.pair (.row 18200 3640 19040 21000) (.row 18496 7616 8296 10200)))
      (.pair (.pair (.row 18550 6205 10045 11840) (.row 18868 3552 18868 20300))
        (.pair (.row 19040 3500 19040 20300) (.row 19604 5304 15860 19604))))
    (.pair (.pair (.pair (.row 19680 3280 20800 21840) (.row 19856 3364 19856 20300))
        (.pair (.row 20160 8904 13104 21000) (.row 20280 8450 9360 15470)))
      (.pair (.pair (.row 20300 4060 17500 19040) (.row 20384 6832 10192 11200))
        (.pair (.row 20496 7644 12688 18868) (.row 20800 8480 9520 15600)))))

private def cycle3Stage3Block20 : Rows :=
  (.pair (.pair (.pair (.pair (.row 20880 8160 8700 10980) (.row 21000 3500 20300 21000))
        (.pair (.row 21250 9100 12500 20400) (.row 21840 7000 10920 11200)))
      (.pair (.pair (.row 21970 3380 21840 22100) (.row 22048 8200 9048 11872))
        (.pair (.row 22100 4520 18020 20300) (.row 22600 4520 23200 26520))))
    (.pair (.pair (.pair (.row 23200 5512 20128 24360) (.row 23800 4760 24360 28000))
        (.pair (.row 24050 6290 15470 19680) (.row 24240 9360 10100 16900)))
      (.pair (.pair (.row 24360 6748 17500 22848) (.row 24505 11310 15470 26000))
        (.pair (.row 25440 8320 10600 15000) (.row 25584 8200 10816 15096)))))

private def cycle3Stage3Block21 : Rows :=
  (.pair (.pair (.row 26000 9250 13600 21250)
      (.pair (.row 26520 8750 10880 11310) (.row 27608 7616 14924 20300)))
    (.pair (.row 28000 5600 18200 21000)
      (.pair (.row 28832 6784 16184 20280) (.row 29750 9860 10140 14000))))

private def cycle3Stage3Table : Rows :=
  (.pair (.pair (.pair (.pair cycle3Stage3Block0 cycle3Stage3Block1)
        (.pair cycle3Stage3Block2
          (.pair cycle3Stage3Block3 cycle3Stage3Block4)))
      (.pair (.pair cycle3Stage3Block5
          (.pair cycle3Stage3Block6 cycle3Stage3Block7))
        (.pair cycle3Stage3Block8
          (.pair cycle3Stage3Block9 cycle3Stage3Block10))))
    (.pair (.pair (.pair cycle3Stage3Block11 cycle3Stage3Block12)
        (.pair cycle3Stage3Block13
          (.pair cycle3Stage3Block14 cycle3Stage3Block15)))
      (.pair (.pair cycle3Stage3Block16
          (.pair cycle3Stage3Block17 cycle3Stage3Block18))
        (.pair cycle3Stage3Block19
          (.pair cycle3Stage3Block20 cycle3Stage3Block21)))))

private theorem cycle3Stage1_ok :
    cycle3Stage1Table.distinct cycle3Stage3Table.mask 29750 1680 = true := by
  decide +kernel

private theorem cycle3Stage2_ok :
    cycle3Stage2Table.distinct cycle3Stage1Table.mask 29750 1680 = true := by
  decide +kernel

private theorem cycle3Stage3_ok :
    cycle3Stage3Table.distinct cycle3Stage2Table.mask 29750 1680 = true := by
  decide +kernel

def scalenePeriodThree : Finset ℕ := TableSet cycle3Stage3Table 29750

/-- The specified starting set returns in 3 homogeneous rounds using only scalene triangles. -/
theorem scalene_period_3_return :
    scalenePeriodThree.Nonempty ∧ (∀ x ∈ scalenePeriodThree, 0 < x ∧ x ≤ 29750) ∧
      ∀ x ∈ scalenePeriodThree, ScaleneLayer scalenePeriodThree 3 (37771564359352320000000*x) := by
  have h₀ := inLayer_zero cycle3Stage3_ok
  have h₁ : InLayer scalenePeriodThree 1 1680 cycle3Stage1Table.mask :=
    h₀.advance (by decide +kernel) cycle3Stage1_ok
  have h₂ : InLayer scalenePeriodThree 2 4741632000 cycle3Stage2Table.mask :=
    h₁.advance (by decide +kernel) cycle3Stage2_ok
  have h₃ : InLayer scalenePeriodThree 3 37771564359352320000000 cycle3Stage3Table.mask :=
    h₂.advance (by decide +kernel) cycle3Stage3_ok
  exact layer_returns cycle3Stage3_ok (q := 600) (by decide +kernel) h₃

/-! ## Smaller starting sets with different multipliers in successive layers -/

private def InOrdinaryLayer (s : Finset ℕ) (j d bits : ℕ) : Prop :=
  ∀ x, bits.testBit x = true → Layer s j (d*x)

private theorem ordinary_layer_zero {w : Rows} {bits b r : ℕ} (chk : w.check bits b r = true) :
    InOrdinaryLayer (TableSet w b) 0 1 w.mask := by
  intro x hx
  rw [one_mul]
  exact .leaf (Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (w.sound chk hx).2.1), hx⟩)

private theorem InOrdinaryLayer.advance {s : Finset ℕ} {j d bits b r : ℕ} {w : Rows}
    (a : InOrdinaryLayer s j d bits) (hd : 0 < d) (chk : w.check bits b r = true) :
    InOrdinaryLayer s (j+1) (d^2*r) w.mask := by
  intro q hq
  obtain ⟨_,_,x,y,z,hx,hy,hz,he⟩ := w.sound chk hq
  rw [mul_assoc]
  exact .join (a x hx) (a y hy) (a z hz) (he.scale hd)

private theorem ordinary_layer_returns {w : Rows} {j d bits b r q : ℕ}
    (chk : w.check bits b r = true) (hq : w.mask.testBit q = true)
    (h : InOrdinaryLayer (TableSet w b) j d w.mask) :
    (TableSet w b).Nonempty ∧ (∀ x ∈ TableSet w b, 0 < x ∧ x ≤ b) ∧
      ∀ x ∈ TableSet w b, Layer (TableSet w b) j (d*x) := by
  have mq := w.sound chk hq
  refine ⟨⟨q, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le mq.2.1), hq⟩⟩,
    ?_, fun x hx => h x (Finset.mem_filter.mp hx).2⟩
  intro x hx
  have hh := w.sound chk (Finset.mem_filter.mp hx).2
  exact ⟨hh.1, hh.2.1⟩


private def mixedCycle2Stage1Block0 : Rows :=
  (.pair (.pair (.pair (.pair (.row 800 800 840 1160) (.row 952 476 2436 2800))
        (.pair (.row 1040 1700 1700 3360) (.row 1060 650 1590 2000)))
      (.pair (.pair (.row 1124 562 2320 2738) (.row 1190 700 1785 2275))
        (.pair (.row 1272 636 1700 1904) (.row 1300 1970 1970 3900))))
    (.pair (.pair (.pair (.row 1560 700 2000 2340) (.row 1600 2260 2260 4480))
        (.pair (.row 1624 636 3536 4060) (.row 1640 562 2912 3250)))
      (.pair (.pair (.row 1696 1092 3392 4420) (.row 1734 850 1768 2142))
        (.pair (.row 1750 1225 3700 4875) (.row 1768 1130 1326 1624)))))

private def mixedCycle2Stage1Block1 : Rows :=
  (.pair (.pair (.pair (.pair (.row 1850 925 2023 2652) (.row 1856 476 3700 3944))
        (.pair (.row 1924 925 1768 2117) (.row 1960 1750 1750 3360)))
      (.pair (.pair (.row 1968 1172 4452 5576) (.row 2000 1200 1750 2650))
        (.pair (.row 2023 952 1785 2023) (.row 2050 1230 1480 2210))))
    (.pair (.pair (.pair (.row 2080 840 3700 4420) (.row 2184 636 2960 3164))
        (.pair (.row 2240 1484 2184 3500) (.row 2296 812 2378 2550)))
      (.pair (.pair (.row 2312 1190 2482 3468) (.row 2320 1160 4100 5180))
        (.pair (.row 2344 1172 1950 2738) (.row 2450 1225 2555 3570)))))

private def mixedCycle2Stage1Block2 : Rows :=
  (.pair (.pair (.pair (.pair (.row 2500 1250 1950 2800) (.row 2525 1326 2525 3649))
        (.pair (.row 2555 2555 2590 5075) (.row 2716 1358 1708 2366)))
      (.pair (.pair (.row 2738 888 2590 2738) (.row 2784 986 3744 4550))
        (.pair (.row 2870 1435 1750 2555) (.row 2900 1750 8410 10140))))
    (.pair (.pair (.pair (.row 2958 984 2650 3094) (.row 2960 1250 2730 3700))
        (.pair (.row 2968 1484 3052 4368) (.row 3016 1230 2072 2522)))
      (.pair (.pair (.row 3052 763 3367 3500) (.row 3108 2142 2590 4592))
        (.pair (.row 3120 1230 2210 2800) (.row 3125 1000 3625 4375)))))

private def mixedCycle2Stage1Block3 : Rows :=
  (.pair (.pair (.pair (.pair (.row 3172 1586 1776 2738) (.row 3180 875 8427 9248))
        (.pair (.row 3200 1600 1680 2320) (.row 3248 812 3500 3808)))
      (.pair (.pair (.row 3360 1190 4550 5600) (.row 3362 861 3649 4100))
        (.pair (.row 3364 812 3538 3770) (.row 3392 1624 1768 2544))))
    (.pair (.pair (.pair (.row 3400 2590 3400 5910) (.row 3416 530 9802 10248))
        (.pair (.row 3468 1190 2652 3298) (.row 3500 1750 3570 5180)))
      (.pair (.pair (.row 3536 1734 1750 2704) (.row 3552 1734 2072 3362))
        (.pair (.row 3710 1855 2525 4100) (.row 3770 1680 1885 2525)))))

private def mixedCycle2Stage1Block4 : Rows :=
  (.pair (.pair (.pair (.pair (.row 3796 2028 2482 4250) (.row 3808 1148 5772 6800))
        (.pair (.row 3900 1700 2030 3030) (.row 3922 2296 3250 5406)))
      (.pair (.pair (.row 3940 1682 1970 2652) (.row 4000 780 6800 7420))
        (.pair (.row 4046 2023 2023 3570) (.row 4056 1092 3172 3536))))
    (.pair (.pair (.pair (.row 4060 848 5978 6630) (.row 4144 1708 2072 2436))
        (.pair (.row 4200 560 7140 7420) (.row 4234 1950 2023 2117)))
      (.pair (.pair (.row 4270 2175 5185 7280) (.row 4284 1358 3570 4592))
        (.pair (.row 4292 1554 2482 3364) (.row 4368 952 4060 4452)))))

private def mixedCycle2Stage1Block5 : Rows :=
  (.pair (.pair (.pair (.pair (.row 4392 1326 2912 3538) (.row 4394 1586 2366 2600))
        (.pair (.row 4420 1750 2210 3180) (.row 4480 1708 2240 3052)))
      (.pair (.pair (.row 4520 2260 7930 10150) (.row 4550 1480 2650 2730))
        (.pair (.row 4592 1148 4732 5600) (.row 4640 1000 3900 4060))))
    (.pair (.pair (.pair (.row 4680 1680 3900 5340) (.row 4732 2366 2366 4368))
        (.pair (.row 4756 1680 2522 2522) (.row 4760 875 4760 5075)))
      (.pair (.pair (.row 4810 1961 2260 3549) (.row 4844 1700 2422 2738))
        (.pair (.row 4872 1092 4060 4592) (.row 4880 1700 2440 3180)))))

private def mixedCycle2Stage1Block6 : Rows :=
  (.pair (.pair (.pair (.pair (.row 4896 2380 3172 5328) (.row 4900 2030 2030 2800))
        (.pair (.row 4920 2050 3030 4760) (.row 4964 800 5329 5551)))
      (.pair (.pair (.row 5000 700 6500 6800) (.row 5002 1776 2501 2555))
        (.pair (.row 5044 1358 3152 3250) (.row 5050 1160 5050 5910))))
    (.pair (.pair (.pair (.row 5070 650 6630 6760) (.row 5088 1554 2756 3250))
        (.pair (.row 5096 1274 3500 4046) (.row 5100 2000 2210 2590)))
      (.pair (.pair (.row 5110 3625 3723 7252) (.row 5124 1904 2366 2562))
        (.pair (.row 5180 1950 2320 2590) (.row 5250 1885 2340 2975)))))

private def mixedCycle2Stage1Block7 : Rows :=
  (.pair (.pair (.pair (.pair (.row 5300 2030 2210 3180) (.row 5304 1484 3536 4500))
        (.pair (.row 5408 2262 2912 4810) (.row 5440 1000 10248 11152)))
      (.pair (.pair (.row 5460 1750 4662 6188) (.row 5476 2738 2738 5180))
        (.pair (.row 5512 2756 7446 10150) (.row 5600 2240 3500 5460))))
    (.pair (.pair (.pair (.row 5661 861 5661 5910) (.row 5684 1708 2842 3570))
        (.pair (.row 5740 2028 2378 3094) (.row 5824 2184 2296 2800)))
      (.pair (.pair (.row 5920 1700 2960 3180) (.row 5936 2544 2842 5002))
        (.pair (.row 5950 2555 2975 5180) (.row 6000 3250 3250 6300)))))

private def mixedCycle2Stage1Block8 : Rows :=
  (.pair (.pair (.pair (.pair (.row 6060 2340 2525 4225) (.row 6084 2262 2262 3276))
        (.pair (.row 6090 2030 2562 2968) (.row 6100 1830 4420 5950)))
      (.pair (.pair (.row 6104 2023 2555 3052) (.row 6188 2023 2625 2968))
        (.pair (.row 6216 1148 4550 4662) (.row 6240 800 6760 7000))))
    (.pair (.pair (.pair (.row 6250 1250 4375 4875) (.row 6300 2730 2730 5040))
        (.pair (.row 6304 1950 2738 3152) (.row 6328 1776 3164 4100)))
      (.pair (.pair (.row 6344 2522 3944 6222) (.row 6360 1200 6500 7420))
        (.pair (.row 6464 1682 3232 3570) (.row 6496 2260 2436 3536)))))

private def mixedCycle2Stage1Block9 : Rows :=
  (.pair (.pair (.pair (.pair (.row 6500 4250 4250 8400) (.row 6552 1776 3180 3276))
        (.pair (.row 6720 840 7000 7280) (.row 6724 2296 2501 3075)))
      (.pair (.pair (.row 6728 2320 2436 3364) (.row 6734 2023 2800 3367))
        (.pair (.row 6784 984 5800 5936) (.row 6800 2960 5110 7930))))
    (.pair (.pair (.pair (.row 6890 1640 5406 6734) (.row 6936 1734 3400 4046))
        (.pair (.row 6970 1230 5950 6760) (.row 7072 2260 2652 3248)))
      (.pair (.pair (.row 7076 1950 3052 3538) (.row 7098 2184 3094 4550))
        (.pair (.row 7140 1190 5075 5075) (.row 7200 1970 3500 4770)))))

private def mixedCycle2Stage1Block10 : Rows :=
  (.pair (.pair (.pair (.pair (.row 7208 1696 4046 5070) (.row 7250 1250 4875 5075))
        (.pair (.row 7298 2436 2525 3649) (.row 7308 2450 3132 5002)))
      (.pair (.pair (.row 7400 2220 5300 7280) (.row 7420 1435 4350 4505))
        (.pair (.row 7442 2440 2562 3538) (.row 7446 2482 2968 4770))))
    (.pair (.pair (.pair (.row 7540 2525 2525 3770) (.row 7616 2296 2856 3248))
        (.pair (.row 7644 2142 4592 6370) (.row 7800 480 15250 15470)))
      (.pair (.pair (.row 7888 1508 9928 11300) (.row 8000 1600 5800 7000))
        (.pair (.row 8092 1904 3570 4046) (.row 8112 3172 7072 10140)))))

private def mixedCycle2Stage1Block11 : Rows :=
  (.pair (.pair (.pair (.pair (.row 8120 780 13804 14416) (.row 8125 2650 2975 4875))
        (.pair (.row 8200 820 11600 12180) (.row 8296 2320 3052 4148)))
      (.pair (.pair (.row 8320 560 14144 14416) (.row 8364 1526 5002 5772))
        (.pair (.row 8450 2600 2730 3770) (.row 8500 4250 6000 10150))))
    (.pair (.pair (.pair (.row 8619 2600 2873 3367) (.row 8736 2072 4732 6300))
        (.pair (.row 8788 2756 3094 5070) (.row 8840 1700 7280 8700)))
      (.pair (.pair (.row 8904 3108 4592 7420) (.row 9100 1190 9250 10140))
        (.pair (.row 9184 1708 4592 5180) (.row 9248 2312 3400 3808)))))

private def mixedCycle2Stage1Block12 : Rows :=
  (.pair (.pair (.pair (.pair (.row 9280 1160 7280 7800) (.row 9464 3094 3094 5460))
        (.pair (.row 9520 1225 6697 7072) (.row 9540 1950 4770 6000)))
      (.pair (.pair (.row 9620 1110 14500 15470) (.row 9750 2275 3625 4500))
        (.pair (.row 9760 2624 3172 4452) (.row 10004 2650 3172 4182))))
    (.pair (.pair (.pair (.row 10080 1680 5460 6300) (.row 10100 3180 5050 7930))
        (.pair (.row 10140 1950 4420 4550) (.row 10150 2555 3570 5075)))
      (.pair (.pair (.row 10220 5110 5180 10150) (.row 10360 5950 7800 13690))
        (.pair (.row 10400 2260 3900 4760) (.row 10600 1230 7250 7420)))))

private def mixedCycle2Stage1Block13 : Rows :=
  (.pair (.pair (.pair (.pair (.row 10658 2555 5329 7446) (.row 10660 2210 4100 4350))
        (.pair (.row 10680 2320 4100 5340) (.row 10812 2366 4100 5406)))
      (.pair (.pair (.row 10920 2030 4550 4760) (.row 10980 2436 5490 7446))
        (.pair (.row 11050 3250 5406 8344) (.row 11100 1855 5185 5920))))
    (.pair (.pair (.pair (.row 11102 2197 5978 7685) (.row 11200 1680 7000 8120))
        (.pair (.row 11236 2173 4452 4505) (.row 11300 1130 8410 8540)))
      (.pair (.pair (.row 11492 2262 4810 6188) (.row 11544 3108 3152 4100))
        (.pair (.row 11600 2030 4810 5340) (.row 11700 1680 5910 5910)))))

private def mixedCycle2Stage1Block14 : Rows :=
  (.pair (.pair (.pair (.pair (.row 11820 1970 11900 13710) (.row 11840 2960 3500 3900))
        (.pair (.row 11872 2968 4732 7140) (.row 11890 5800 6150 11830)))
      (.pair (.pair (.row 11900 2870 3570 4060) (.row 11956 4368 5978 10150))
        (.pair (.row 12000 1600 6300 6500) (.row 12300 2320 6150 7930))))
    (.pair (.pair (.pair (.row 12444 2704 4046 5490) (.row 12480 1360 7800 8120))
        (.pair (.row 12600 3570 3570 6300) (.row 12614 1708 6307 6825)))
      (.pair (.pair (.row 12688 2968 3700 4148) (.row 12992 1624 8400 9464))
        (.pair (.row 13000 2320 5180 6500) (.row 13260 3250 3570 4100)))))

private def mixedCycle2Stage1Block15 : Rows :=
  (.pair (.pair (.pair (.pair (.row 13394 1682 6697 6825) (.row 13440 2968 4480 6552))
        (.pair (.row 13448 1148 10660 11152) (.row 13456 3248 3538 4350)))
      (.pair (.pair (.row 13572 3510 4148 6902) (.row 13600 2960 4350 6290))
        (.pair (.row 13650 2555 5180 6825) (.row 13664 1708 7280 8092))))
    (.pair (.pair (.pair (.row 13725 2405 6405 8200) (.row 13804 2422 5075 6307))
        (.pair (.row 13872 4148 9248 13260) (.row 14000 3500 3500 5600)))
      (.pair (.pair (.row 14144 3468 3500 5408) (.row 14208 3248 5328 8000))
        (.pair (.row 14280 2800 5180 7140) (.row 14450 2890 4760 6630)))))

private def mixedCycle2Stage1Block16 : Rows :=
  (.pair (.pair (.pair (.pair (.row 14504 3108 7420 10192) (.row 14800 1830 8120 9250))
        (.pair (.row 14840 1225 12025 12720) (.row 14892 2482 5040 5618)))
      (.pair (.pair (.row 14924 3052 7462 10150) (.row 15000 2800 4500 5300))
        (.pair (.row 15022 1904 6825 7511) (.row 15370 2555 6000 7685))))
    (.pair (.pair (.pair (.row 15540 2800 7770 10150) (.row 15600 5340 5600 10660))
        (.pair (.row 15860 3604 3721 4875) (.row 16000 2800 6000 8000)))
      (.pair (.pair (.row 16128 3360 4368 4368) (.row 16184 4046 4046 7140))
        (.pair (.row 16400 2870 4810 5440) (.row 16562 2184 6370 6734)))))

private def mixedCycle2Stage1Block17 : Rows :=
  (.pair (.pair (.pair (.pair (.row 16688 2366 8344 10150) (.row 16800 3360 4760 7000))
        (.pair (.row 16820 2320 8410 10150) (.row 16854 2968 4770 5618)))
      (.pair (.pair (.row 16960 2600 6360 8000) (.row 17080 2555 6825 8540))
        (.pair (.row 17340 2890 5046 5936) (.row 17400 2320 6500 7420))))
    (.pair (.pair (.pair (.row 17472 3248 4760 6552) (.row 17500 4550 4550 8400))
        (.pair (.row 17850 1830 8200 8330) (.row 18096 2500 6084 6496)))
      (.pair (.pair (.row 18200 2960 5300 5460) (.row 18368 2296 9464 11200))
        (.pair (.row 18496 2856 5576 6800) (.row 18500 3700 4375 4875)))))

private def mixedCycle2Stage1Block18 : Rows :=
  (.pair (.pair (.pair (.pair (.row 18868 1776 9434 10150) (.row 18928 2366 6734 7280))
        (.pair (.row 19040 1750 9520 10150) (.row 19500 1950 8410 8540)))
      (.pair (.pair (.row 19604 2652 7930 9802) (.row 19720 2320 10140 11900))
        (.pair (.row 19856 1682 9928 10150) (.row 20160 4452 6552 10500))))
    (.pair (.pair (.pair (.row 20280 3900 7280 10660) (.row 20300 2030 10500 11830))
        (.pair (.row 20384 3164 5460 5936) (.row 20496 3822 6344 9434)))
      (.pair (.pair (.row 21000 1750 10150 10500) (.row 21320 5180 6000 10660))
        (.pair (.row 21460 1950 9250 9520) (.row 22100 4335 4375 6760)))))

private def mixedCycle2Stage1Block19 : Rows :=
  (.pair (.pair (.pair (.pair (.row 22600 2260 11600 13260) (.row 23200 4060 5340 8000))
        (.pair (.row 23660 4550 4550 7280) (.row 23800 1435 14035 14280)))
      (.pair (.pair (.row 23912 3164 6405 7511) (.row 25480 4060 7280 10500))
        (.pair (.row 26520 2500 9520 10660) (.row 26880 5040 5600 9520))))
    (.pair (.pair (.pair (.row 26936 4046 5600 6734) (.row 27144 4760 5046 5746))
        (.pair (.row 27380 3700 6290 7770) (.row 27420 2555 13710 15725)))
      (.pair (.pair (.row 27608 3808 7462 10150) (.row 28070 2320 14035 15725))
        (.pair (.row 28420 4760 5075 6405) (.row 28560 2380 10150 10150)))))

private def mixedCycle2Stage1Block20 : Rows :=
  (.pair (.pair (.pair (.row 28832 3392 8092 10140) (.row 31450 5180 5525 5945))
      (.pair (.row 33600 4480 7420 10500) (.row 33640 4060 8700 11600)))
    (.pair (.pair (.row 33708 5618 5618 5936) (.row 33800 4420 7280 10140))
      (.pair (.row 36992 4760 7072 9928) (.row 37740 4225 12180 15725))))

private def mixedCycle2Stage1Table : Rows :=
  (.pair (.pair (.pair (.pair mixedCycle2Stage1Block0 mixedCycle2Stage1Block1)
        (.pair mixedCycle2Stage1Block2
          (.pair mixedCycle2Stage1Block3 mixedCycle2Stage1Block4)))
      (.pair (.pair mixedCycle2Stage1Block5 mixedCycle2Stage1Block6)
        (.pair mixedCycle2Stage1Block7
          (.pair mixedCycle2Stage1Block8 mixedCycle2Stage1Block9))))
    (.pair (.pair (.pair mixedCycle2Stage1Block10 mixedCycle2Stage1Block11)
        (.pair mixedCycle2Stage1Block12
          (.pair mixedCycle2Stage1Block13 mixedCycle2Stage1Block14)))
      (.pair (.pair mixedCycle2Stage1Block15
          (.pair mixedCycle2Stage1Block16 mixedCycle2Stage1Block17))
        (.pair mixedCycle2Stage1Block18
          (.pair mixedCycle2Stage1Block19 mixedCycle2Stage1Block20)))))

private def mixedCycle2Stage2Block0 : Rows :=
  (.pair (.pair (.pair (.pair (.row 476 952 4872 5600) (.row 480 1040 4144 4896))
        (.pair (.row 530 1300 3180 4000) (.row 560 1960 5920 7800)))
      (.pair (.pair (.row 562 1124 4640 5476) (.row 636 1272 3400 3808))
        (.pair (.row 650 3940 3940 7800) (.row 700 2240 3500 5460))))
    (.pair (.pair (.pair (.row 763 2023 2555 3052) (.row 780 2240 2500 3900))
        (.pair (.row 800 2960 2960 5600) (.row 812 1272 7072 8120)))
      (.pair (.pair (.row 820 1124 5824 6500) (.row 840 952 6328 6720))
        (.pair (.row 848 2184 6784 8840) (.row 850 1190 4810 4880)))))

private def mixedCycle2Stage2Block1 : Rows :=
  (.pair (.pair (.pair (.pair (.row 861 1850 3362 4392) (.row 875 2450 7400 9750))
        (.pair (.row 888 1924 4896 6500) (.row 925 1850 4046 5304)))
      (.pair (.pair (.row 952 1768 5096 6464) (.row 984 1856 4920 6344))
        (.pair (.row 986 4234 6936 11102) (.row 1000 2000 3400 4200))))
    (.pair (.pair (.pair (.row 1092 1750 7298 8788) (.row 1110 1300 5740 5920))
        (.pair (.row 1130 2525 3125 4520) (.row 1148 1624 4756 5100)))
      (.pair (.pair (.row 1160 2320 8200 10360) (.row 1172 2344 3900 5476))
        (.pair (.row 1190 800 10004 10004) (.row 1200 2320 3500 4420)))))

private def mixedCycle2Stage2Block2 : Rows :=
  (.pair (.pair (.pair (.pair (.row 1225 2450 5110 7140) (.row 1230 2050 6720 8450))
        (.pair (.row 1250 2500 3900 5600) (.row 1274 3500 4872 8092)))
      (.pair (.pair (.row 1326 3172 6300 9248) (.row 1358 2716 3416 4732))
        (.pair (.row 1360 4200 4880 8840) (.row 1435 2870 3500 5110))))
    (.pair (.pair (.pair (.row 1480 2500 5460 7400) (.row 1484 2968 6104 8736))
        (.pair (.row 1508 3016 4046 6250) (.row 1526 3180 3796 6104)))
      (.pair (.pair (.row 1554 4284 5180 9184) (.row 1586 3172 3552 5476))
        (.pair (.row 1590 1750 16854 18496) (.row 1600 3200 3360 4640)))))

private def mixedCycle2Stage2Block3 : Rows :=
  (.pair (.pair (.pair (.pair (.row 1624 2296 4872 5824) (.row 1640 2080 5300 5740))
        (.pair (.row 1680 2968 4480 6552) (.row 1682 4292 4292 8120)))
      (.pair (.pair (.row 1696 3248 3536 5088) (.row 1700 800 19720 20280))
        (.pair (.row 1708 1060 19604 20496) (.row 1734 1734 6970 7616))))
    (.pair (.pair (.pair (.row 1750 3500 7140 10360) (.row 1768 3468 3500 5408))
        (.pair (.row 1776 3468 4144 6724) (.row 1785 1190 10080 10150)))
      (.pair (.pair (.row 1830 5661 8125 13664) (.row 1855 3710 5050 8200))
        (.pair (.row 1885 3360 3770 5050) (.row 1904 2296 11544 13600)))))

private def mixedCycle2Stage2Block4 : Rows :=
  (.pair (.pair (.pair (.pair (.row 1950 3400 4060 6060) (.row 1961 4592 6500 10812))
        (.pair (.row 1970 3364 3940 5304) (.row 2000 1560 13600 14840)))
      (.pair (.pair (.row 2023 4046 4046 7140) (.row 2028 3536 6084 9100))
        (.pair (.row 2030 1696 11956 13260) (.row 2050 2870 4810 5440))))
    (.pair (.pair (.pair (.row 2072 3416 4144 4872) (.row 2117 3900 4046 4234))
        (.pair (.row 2142 2716 7140 9184) (.row 2173 3922 4270 7072)))
      (.pair (.pair (.row 2175 2320 6500 7420) (.row 2184 3248 4760 6552))
        (.pair (.row 2197 4368 5044 8788) (.row 2210 3500 4420 6360)))))

private def mixedCycle2Stage2Block5 : Rows :=
  (.pair (.pair (.pair (.pair (.row 2220 5180 6800 11700) (.row 2240 3416 4480 6104))
        (.pair (.row 2260 4520 15860 20300) (.row 2262 2500 6084 6496)))
      (.pair (.pair (.row 2275 2960 5300 5460) (.row 2296 2296 9464 11200))
        (.pair (.row 2312 3400 5304 7616) (.row 2320 2000 7800 8120))))
    (.pair (.pair (.pair (.row 2340 3120 9540 12300) (.row 2366 4732 4732 8736))
        (.pair (.row 2378 3360 5044 5044) (.row 2380 1750 9520 10150)))
      (.pair (.pair (.row 2405 3922 4520 7098) (.row 2422 3400 4844 5476))
        (.pair (.row 2436 4964 4964 9280) (.row 2440 3400 4880 6360)))))

private def mixedCycle2Stage2Block6 : Rows :=
  (.pair (.pair (.pair (.pair (.row 2450 4060 4060 5600) (.row 2482 1600 10658 11102))
        (.pair (.row 2500 3400 5600 7800) (.row 2501 3552 5002 5110)))
      (.pair (.pair (.row 2522 2716 6304 6500) (.row 2525 2320 10100 11820))
        (.pair (.row 2544 3108 5512 6500) (.row 2550 4000 4420 5180))))
    (.pair (.pair (.pair (.row 2555 7250 7446 14504) (.row 2562 3808 4732 5124))
        (.pair (.row 2590 3900 4640 5180) (.row 2600 3120 8120 10600)))
      (.pair (.pair (.row 2624 13456 13456 26880) (.row 2625 3770 4680 5950))
        (.pair (.row 2650 4060 4420 6360) (.row 2652 3500 5304 5476)))))

private def mixedCycle2Stage2Block7 : Rows :=
  (.pair (.pair (.pair (.pair (.row 2704 3536 5824 8112) (.row 2730 3500 5460 5600))
        (.pair (.row 2738 5476 5476 10360) (.row 2756 5512 14892 20300)))
      (.pair (.pair (.row 2800 4480 4760 4760) (.row 2842 3416 5684 7140))
        (.pair (.row 2856 2968 6552 7616) (.row 2870 4056 4756 6188))))
    (.pair (.pair (.pair (.row 2873 4394 4394 6240) (.row 2890 4420 4760 5100))
        (.pair (.row 2912 4368 4592 5600) (.row 2960 3400 5920 6360)))
      (.pair (.pair (.row 2968 5088 5684 10004) (.row 2975 5110 5950 10360))
        (.pair (.row 3030 4680 5050 8450) (.row 3052 4046 5110 6104)))))

private def mixedCycle2Stage2Block8 : Rows :=
  (.pair (.pair (.pair (.pair (.row 3075 3770 6970 9760) (.row 3094 4046 5250 5936))
        (.pair (.row 3108 800 26936 27144) (.row 3132 2784 7800 8904)))
      (.pair (.pair (.row 3152 3900 5476 6304) (.row 3164 3552 6328 8200))
        (.pair (.row 3172 5044 7888 12444) (.row 3180 2525 11840 13725))))
    (.pair (.pair (.pair (.row 3232 3364 6464 7140) (.row 3248 4520 4872 7072))
        (.pair (.row 3250 8500 8500 16800) (.row 3276 4368 5124 7308)))
      (.pair (.pair (.row 3298 5044 6936 11300) (.row 3360 1640 14280 14800))
        (.pair (.row 3362 2296 10004 10660) (.row 3364 4640 4872 6728)))))

private def mixedCycle2Stage2Block9 : Rows :=
  (.pair (.pair (.pair (.pair (.row 3367 4046 5600 6734) (.row 3392 1968 11600 11872))
        (.pair (.row 3400 5920 10220 15860) (.row 3468 3468 6800 8092)))
      (.pair (.pair (.row 3500 4900 14800 19500) (.row 3510 10140 10980 21000))
        (.pair (.row 3536 4520 5304 6496) (.row 3538 3900 6104 7076))))
    (.pair (.pair (.pair (.row 3549 4368 6188 9100) (.row 3570 10150 10150 20160))
        (.pair (.row 3604 3392 8092 10140) (.row 3625 2500 9750 10150)))
      (.pair (.pair (.row 3649 4872 5050 7298) (.row 3700 6970 6970 13440))
        (.pair (.row 3721 4880 5124 7076) (.row 3723 4964 5936 9540)))))

private def mixedCycle2Stage2Block10 : Rows :=
  (.pair (.pair (.pair (.pair (.row 3744 4056 6216 7200) (.row 3770 5050 5050 7540))
        (.pair (.row 3808 4200 6104 7616) (.row 3822 3364 7644 8200)))
      (.pair (.pair (.row 3900 5740 6000 10660) (.row 3944 3016 19856 22600))
        (.pair (.row 4046 3808 7140 8092) (.row 4060 1560 27608 28832))))
    (.pair (.pair (.pair (.row 4100 16820 16820 33600) (.row 4148 4640 6104 8296))
        (.pair (.row 4182 3052 10004 11544) (.row 4225 3120 9100 9620)))
      (.pair (.pair (.row 4250 8500 12000 20300) (.row 4335 3536 8364 8500))
        (.pair (.row 4350 4810 6090 8000) (.row 4368 4732 11900 16128)))))

private def mixedCycle2Stage2Block11 : Rows :=
  (.pair (.pair (.pair (.pair (.row 4375 5600 5950 5950) (.row 4420 6100 6100 10920))
        (.pair (.row 4452 6216 9184 14840) (.row 4480 5936 8736 14000)))
      (.pair (.pair (.row 4500 5460 6000 9540) (.row 4505 6890 11300 17850))
        (.pair (.row 4550 4550 6970 9280) (.row 4592 3416 9184 10360))))
    (.pair (.pair (.pair (.row 4662 5124 6216 7308) (.row 4732 6188 6188 10920))
        (.pair (.row 4760 2450 13394 14144) (.row 4770 3900 9540 12000)))
      (.pair (.pair (.row 4810 4292 11492 15000) (.row 4875 5600 6250 9750))
        (.pair (.row 5002 5300 6344 8364) (.row 5040 3360 10920 12600)))))

private def mixedCycle2Stage2Block12 : Rows :=
  (.pair (.pair (.pair (.pair (.row 5046 2958 11890 12992) (.row 5050 6360 10100 15860))
        (.pair (.row 5070 3900 8840 9100) (.row 5075 5110 7140 10150)))
      (.pair (.pair (.row 5110 10220 10360 20300) (.row 5180 11900 15600 27380))
        (.pair (.row 5185 8500 10004 18096) (.row 5300 5460 16960 22100))))
    (.pair (.pair (.pair (.row 5328 8364 8364 16128) (.row 5329 5110 10658 14892))
        (.pair (.row 5340 4640 8200 10680) (.row 5406 4732 8200 10812)))
      (.pair (.pair (.row 5408 5824 6344 7800) (.row 5440 6000 6104 8296))
        (.pair (.row 5460 4060 9100 9520) (.row 5490 4872 10980 14892)))))

private def mixedCycle2Stage2Block13 : Rows :=
  (.pair (.pair (.pair (.pair (.row 5525 6500 10812 16688) (.row 5551 4394 11956 15370))
        (.pair (.row 5576 2312 17400 18368) (.row 5600 6000 19720 25480)))
      (.pair (.pair (.row 5618 5512 7420 10812) (.row 5661 6216 8619 13725))
        (.pair (.row 5746 6188 6240 8788) (.row 5772 6216 6304 8200))))
    (.pair (.pair (.pair (.row 5800 4060 9620 10680) (.row 5910 3940 23800 27420))
        (.pair (.row 5920 5000 10920 14800) (.row 5936 5936 9464 14280)))
      (.pair (.pair (.row 5945 11600 12300 23660) (.row 5950 5740 7140 8120))
        (.pair (.row 5978 8736 11956 20300) (.row 6000 6000 11200 16400)))))

private def mixedCycle2Stage2Block14 : Rows :=
  (.pair (.pair (.pair (.pair (.row 6084 5304 7800 8736) (.row 6150 4640 12300 15860))
        (.pair (.row 6188 5124 13804 18200) (.row 6222 5408 8092 10980)))
      (.pair (.pair (.row 6290 5180 13000 17340) (.row 6300 7140 7140 12600))
        (.pair (.row 6307 3416 12614 13650) (.row 6344 5936 7400 8296))))
    (.pair (.pair (.pair (.row 6360 3500 33708 36992) (.row 6370 4270 11200 13650))
        (.pair (.row 6405 3172 13572 14000) (.row 6496 3248 16800 18928)))
      (.pair (.pair (.row 6500 4200 18500 22100) (.row 6552 2184 20496 21000))
        (.pair (.row 6630 6300 10600 15860) (.row 6697 3364 13394 13650)))))

private def mixedCycle2Stage2Block15 : Rows :=
  (.pair (.pair (.pair (.pair (.row 6734 2738 16562 16960) (.row 6760 4420 10400 10660))
        (.pair (.row 6800 5100 16960 21460) (.row 6825 5110 10360 13650)))
      (.pair (.pair (.row 6902 4844 10150 12614) (.row 7000 7420 10920 17500))
        (.pair (.row 7072 5936 8112 9248) (.row 7140 5600 10360 14280))))
    (.pair (.pair (.pair (.row 7250 2900 18200 19500) (.row 7252 6216 14840 20384))
        (.pair (.row 7280 5070 11200 14450) (.row 7420 7420 10100 16400)))
      (.pair (.pair (.row 7446 4964 10080 11236) (.row 7462 6104 14924 20300))
        (.pair (.row 7511 3808 13650 15022) (.row 7685 5110 12000 15370)))))

private def mixedCycle2Stage2Block16 : Rows :=
  (.pair (.pair (.pair (.pair (.row 7770 5600 15540 20300) (.row 7800 10680 11200 21320))
        (.pair (.row 7930 7208 7442 9750) (.row 8000 5600 12000 16000)))
      (.pair (.pair (.row 8092 8092 8092 14280) (.row 8120 3392 23912 26520))
        (.pair (.row 8200 1640 33600 33640) (.row 8330 11900 16800 28420))))
    (.pair (.pair (.pair (.row 8344 4732 16688 20300) (.row 8400 6720 9520 14000))
        (.pair (.row 8410 4640 16820 20300) (.row 8427 5936 9540 11236)))
      (.pair (.pair (.row 8540 5110 13650 17080) (.row 8700 4640 13000 14840))
        (.pair (.row 9248 7072 13872 19856) (.row 9250 6250 13650 18500)))))

private def mixedCycle2Stage2Block17 : Rows :=
  (.pair (.pair (.pair (.pair (.row 9434 3552 18868 20300) (.row 9464 9464 9464 17472))
        (.pair (.row 9520 3500 19040 20300) (.row 9802 5304 15860 19604)))
      (.pair (.pair (.row 9928 3364 19856 20300) (.row 10140 7540 9100 12480))
        (.pair (.row 10150 4060 21000 23660) (.row 10192 4144 23800 26936))))
    (.pair (.pair (.pair (.row 10248 7644 12688 18868) (.row 10500 3500 20300 21000))
        (.pair (.row 10660 10360 12000 21320) (.row 11152 6496 11544 13448)))
      (.pair (.pair (.row 11200 9520 9520 16800) (.row 11300 4520 23200 26520))
        (.pair (.row 11600 8120 10680 16000) (.row 11830 9100 9100 10920)))))

private def mixedCycle2Stage2Block18 : Rows :=
  (.pair (.pair (.pair (.pair (.row 11900 2870 28070 28560) (.row 12025 10660 18500 28560))
        (.pair (.row 12180 8120 16800 23800) (.row 12720 8320 10600 15000)))
      (.pair (.pair (.row 13260 5000 19040 21320) (.row 13690 9620 10360 11100))
        (.pair (.row 13710 5110 27420 31450) (.row 13804 7616 14924 20300))))
    (.pair (.pair (.pair (.row 14035 4640 28070 31450) (.row 14144 7072 13664 14208))
        (.pair (.row 14280 4760 20300 20300) (.row 14416 6784 16184 20280)))
      (.pair (.pair (.row 14500 5000 19500 20300) (.row 15250 6100 19500 23200))
        (.pair (.row 15470 4900 33800 37740) (.row 15725 10360 11050 11890)))))

private def mixedCycle2Stage2Table : Rows :=
  (.pair (.pair (.pair (.pair mixedCycle2Stage2Block0 mixedCycle2Stage2Block1)
        (.pair mixedCycle2Stage2Block2 mixedCycle2Stage2Block3))
      (.pair (.pair mixedCycle2Stage2Block4 mixedCycle2Stage2Block5)
        (.pair mixedCycle2Stage2Block6
          (.pair mixedCycle2Stage2Block7 mixedCycle2Stage2Block8))))
    (.pair (.pair (.pair mixedCycle2Stage2Block9 mixedCycle2Stage2Block10)
        (.pair mixedCycle2Stage2Block11
          (.pair mixedCycle2Stage2Block12 mixedCycle2Stage2Block13)))
      (.pair (.pair mixedCycle2Stage2Block14 mixedCycle2Stage2Block15)
        (.pair mixedCycle2Stage2Block16
          (.pair mixedCycle2Stage2Block17 mixedCycle2Stage2Block18)))))

private theorem mixedCycle2Stage1_ok :
    mixedCycle2Stage1Table.check mixedCycle2Stage2Table.mask 37740 420 = true := by
  decide +kernel

private theorem mixedCycle2Stage2_ok :
    mixedCycle2Stage2Table.check mixedCycle2Stage1Table.mask 15725 3360 = true := by
  decide +kernel

def mixedPeriodTwo : Finset ℕ := TableSet mixedCycle2Stage2Table 15725

/-- The initial set lies in the interval through 15,725 and returns after 2 rounds. -/
theorem mixed_period_2_return :
    mixedPeriodTwo.Nonempty ∧ (∀ x ∈ mixedPeriodTwo, 0 < x ∧ x ≤ 15725) ∧
      ∀ x ∈ mixedPeriodTwo, Layer mixedPeriodTwo 2 (592704000*x) := by
  have h₀ := ordinary_layer_zero mixedCycle2Stage2_ok
  have h₁ : InOrdinaryLayer mixedPeriodTwo 1 420 mixedCycle2Stage1Table.mask :=
    h₀.advance (by decide +kernel) mixedCycle2Stage1_ok
  have h₂ : InOrdinaryLayer mixedPeriodTwo 2 592704000 mixedCycle2Stage2Table.mask :=
    h₁.advance (by decide +kernel) mixedCycle2Stage2_ok
  exact ordinary_layer_returns mixedCycle2Stage2_ok (q := 476) (by decide +kernel) h₂

private def mixedCycle3Stage1Block0 : Rows :=
  (.pair (.pair (.pair (.pair (.row 700 910 910 1680) (.row 952 476 2436 2800))
        (.pair (.row 1000 910 1000 1590) (.row 1060 650 1590 2000)))
      (.pair (.pair (.row 1092 812 1190 1638) (.row 1105 875 1105 1590))
        (.pair (.row 1148 574 2366 2800) (.row 1300 780 2030 2650))))
    (.pair (.pair (.pair (.row 1400 1190 1190 2100) (.row 1460 730 1700 1950))
        (.pair (.row 1500 650 2000 2250) (.row 1560 1300 2380 3600)))
      (.pair (.pair (.row 1600 2260 2260 4480) (.row 1624 910 1526 1624))
        (.pair (.row 1640 1040 2516 3444) (.row 1680 1260 1400 2380)))))

private def mixedCycle3Stage1Block1 : Rows :=
  (.pair (.pair (.pair (.pair (.row 1696 574 2482 2544) (.row 1700 910 1590 1700))
        (.pair (.row 1750 1050 1400 1750) (.row 1820 910 2800 3570)))
      (.pair (.pair (.row 1856 1192 1392 2120) (.row 1972 2117 3468 5551))
        (.pair (.row 2050 1230 1480 2210) (.row 2132 1066 1750 1776))))
    (.pair (.pair (.pair (.row 2184 1358 1358 1820) (.row 2196 1098 2652 3570))
        (.pair (.row 2240 1484 2184 3500) (.row 2296 812 2378 2550)))
      (.pair (.pair (.row 2344 1172 1950 2738) (.row 2380 1190 1750 1820))
        (.pair (.row 2384 1192 3052 4100) (.row 2436 1358 2030 3108)))))

private def mixedCycle3Stage1Block2 : Rows :=
  (.pair (.pair (.pair (.pair (.row 2450 1190 1750 1960) (.row 2716 1358 1708 2366))
        (.pair (.row 2800 910 2590 2800) (.row 2870 1435 1750 2555)))
      (.pair (.pair (.row 2960 1480 1750 1950) (.row 2968 1484 3052 4368))
        (.pair (.row 3024 1554 1638 2184) (.row 3052 1590 1898 3052))))
    (.pair (.pair (.pair (.row 3108 2142 2590 4592) (.row 3120 1950 2020 3710))
        (.pair (.row 3172 1586 1776 2738) (.row 3180 875 8427 9248)))
      (.pair (.pair (.row 3248 812 4200 4732) (.row 3280 1040 2650 2870))
        (.pair (.row 3360 1190 4550 5600) (.row 3364 2146 2146 4060)))))

private def mixedCycle3Stage1Block3 : Rows :=
  (.pair (.pair (.pair (.pair (.row 3380 1040 3770 4550) (.row 3392 1624 1768 2544))
        (.pair (.row 3400 1020 2870 3250) (.row 3416 530 9802 10248)))
      (.pair (.pair (.row 3468 867 3485 3808) (.row 3500 1750 1750 2800))
        (.pair (.row 3536 1484 2028 2312) (.row 3552 1624 2664 4000))))
    (.pair (.pair (.pair (.row 3570 1400 2590 3570) (.row 3750 1400 2250 2650))
        (.pair (.row 3796 2028 2482 4250) (.row 3808 3598 3598 7140)))
      (.pair (.pair (.row 3816 1708 1908 2320) (.row 3900 530 6890 7140))
        (.pair (.row 4000 800 4440 4760) (.row 4040 2020 4100 6000)))))

private def mixedCycle3Stage1Block4 : Rows :=
  (.pair (.pair (.pair (.pair (.row 4046 2023 2023 3570) (.row 4056 1768 3042 4550))
        (.pair (.row 4060 848 5978 6630) (.row 4144 1708 2072 2436)))
      (.pair (.pair (.row 4148 2074 2366 4100) (.row 4160 2146 2146 3900))
        (.pair (.row 4200 2870 2870 5600) (.row 4234 1950 2023 2117))))
    (.pair (.pair (.pair (.row 4284 1358 3570 4592) (.row 4350 1160 3250 3710))
        (.pair (.row 4394 1066 4550 5304) (.row 4420 1750 2210 3180)))
      (.pair (.pair (.row 4440 1908 2125 3367) (.row 4480 1708 2240 3052))
        (.pair (.row 4520 2260 7930 10150) (.row 4592 1148 4732 5600)))))

private def mixedCycle3Stage1Block5 : Rows :=
  (.pair (.pair (.pair (.pair (.row 4624 2516 2516 4760) (.row 4640 1000 3900 4060))
        (.pair (.row 4680 1680 3900 5340) (.row 4732 2366 2366 4368)))
      (.pair (.pair (.row 4756 1680 2522 2522) (.row 4760 875 4760 5075))
        (.pair (.row 4800 1020 4100 4480) (.row 4844 1700 2422 2738))))
    (.pair (.pair (.pair (.row 4872 2482 2482 4640) (.row 4880 1700 2440 3180))
        (.pair (.row 4964 800 5329 5551) (.row 5000 1700 2800 3900)))
      (.pair (.pair (.row 5032 2072 2210 2378) (.row 5044 1358 3152 3250))
        (.pair (.row 5088 1554 2756 3250) (.row 5100 2210 2590 4380)))))

private def mixedCycle3Stage1Block6 : Rows :=
  (.pair (.pair (.pair (.pair (.row 5110 3625 3723 7252) (.row 5124 1904 2366 2562))
        (.pair (.row 5180 1950 2320 2590) (.row 5220 2100 4930 6890)))
      (.pair (.pair (.row 5250 875 5075 5250) (.row 5300 2030 2210 3180))
        (.pair (.row 5304 1750 2652 2738) (.row 5408 1664 2886 3770))))
    (.pair (.pair (.pair (.row 5476 2146 2146 3108) (.row 5512 2756 7446 10150))
        (.pair (.row 5600 2240 3500 5460) (.row 5661 1369 3915 4706)))
      (.pair (.pair (.row 5684 1708 2842 3570) (.row 5740 2028 2378 3094))
        (.pair (.row 5790 1700 2895 3125) (.row 5800 4380 4930 9250)))))

private def mixedCycle3Stage1Block7 : Rows :=
  (.pair (.pair (.pair (.pair (.row 5824 2184 2296 2800) (.row 5920 1700 2960 3180))
        (.pair (.row 5936 2544 2842 5002) (.row 6084 2886 2886 5460)))
      (.pair (.pair (.row 6104 2023 2555 3052) (.row 6188 2450 2788 4758))
        (.pair (.row 6216 1148 4550 4662) (.row 6250 3125 3125 6000))))
    (.pair (.pair (.pair (.row 6304 1950 2738 3152) (.row 6328 1776 3164 4100))
        (.pair (.row 6344 2522 3944 6222) (.row 6360 1200 6500 7420)))
      (.pair (.pair (.row 6496 1820 3052 3248) (.row 6500 1300 4250 4250))
        (.pair (.row 6528 2320 2664 4264) (.row 6560 2000 2756 3444)))))

private def mixedCycle3Stage1Block8 : Rows :=
  (.pair (.pair (.pair (.pair (.row 6720 820 7140 7400) (.row 6724 2378 2378 3444))
        (.pair (.row 6728 1392 4060 4292) (.row 6734 2023 2800 3367)))
      (.pair (.pair (.row 6760 1300 4550 5070) (.row 6784 2184 6784 8840))
        (.pair (.row 6790 3395 6825 10150) (.row 6888 1904 3052 3444))))
    (.pair (.pair (.pair (.row 7000 1400 4550 5250) (.row 7020 1200 5070 5490))
        (.pair (.row 7072 2260 2652 3248) (.row 7076 1950 3052 3538)))
      (.pair (.pair (.row 7140 5075 5075 10080) (.row 7196 2738 3598 6000))
        (.pair (.row 7200 1260 5340 6000) (.row 7208 1696 4046 5070)))))

private def mixedCycle3Stage1Block9 : Rows :=
  (.pair (.pair (.pair (.pair (.row 7250 1950 3125 3625) (.row 7280 1820 5600 7140))
        (.pair (.row 7400 2220 5300 7280) (.row 7442 2440 2562 3538)))
      (.pair (.pair (.row 7446 2482 2968 4770) (.row 7462 2296 2886 3050))
        (.pair (.row 7488 2028 3108 3600) (.row 7500 2650 2650 2800))))
    (.pair (.pair (.pair (.row 7540 2028 3598 4930) (.row 7616 2100 3052 3808))
        (.pair (.row 7632 2436 2652 3816) (.row 7644 1682 3822 4100)))
      (.pair (.pair (.row 7650 1950 3570 4680) (.row 7830 3180 3915 6825))
        (.pair (.row 7888 928 7300 7548) (.row 7950 1590 4250 4760)))))

private def mixedCycle3Stage1Block10 : Rows :=
  (.pair (.pair (.pair (.pair (.row 8092 1904 3570 4046) (.row 8112 3172 7072 10140))
        (.pair (.row 8125 2125 5050 6825) (.row 8148 2522 7056 9434)))
      (.pair (.pair (.row 8160 2000 4100 5460) (.row 8200 820 8410 8410))
        (.pair (.row 8296 2320 3052 4148) (.row 8364 1526 5002 5772))))
    (.pair (.pair (.pair (.row 8410 2030 3625 3625) (.row 8450 910 8450 8840))
        (.pair (.row 8500 4250 6000 10150) (.row 8584 1700 4292 4368)))
      (.pair (.pair (.row 8736 2072 4732 6300) (.row 8750 1750 4200 4550))
        (.pair (.row 8760 2555 3600 5525) (.row 8840 1700 7280 8700)))))

private def mixedCycle3Stage1Block11 : Rows :=
  (.pair (.pair (.pair (.pair (.row 8880 2380 5340 7400) (.row 8904 3108 4592 7420))
        (.pair (.row 8960 2800 2800 4480) (.row 9100 1190 9250 10140)))
      (.pair (.pair (.row 9125 1825 4250 4875) (.row 9184 3444 5824 9100))
        (.pair (.row 9248 2312 3808 5304) (.row 9280 1160 7280 7800))))
    (.pair (.pair (.pair (.row 9324 2562 3108 3654) (.row 9408 2968 2968 5040))
        (.pair (.row 9412 3052 4706 7446) (.row 9464 3094 3094 5460)))
      (.pair (.pair (.row 9540 1950 4770 6000) (.row 9620 2146 5746 7500))
        (.pair (.row 9750 1000 8450 8750) (.row 9860 2550 3250 4060)))))

private def mixedCycle3Stage1Block12 : Rows :=
  (.pair (.pair (.pair (.pair (.row 10004 2650 3172 4182) (.row 10080 1680 5460 6300))
        (.pair (.row 10100 3180 5050 7930) (.row 10140 1950 4420 4550)))
      (.pair (.pair (.row 10150 1590 8840 10150) (.row 10370 4250 5002 9048))
        (.pair (.row 10500 1050 8750 9100) (.row 10600 1435 6205 6360))))
    (.pair (.pair (.pair (.row 10608 3172 6300 9248) (.row 10658 2555 5329 7446))
        (.pair (.row 10680 2320 4100 5340) (.row 10752 2688 3808 5600)))
      (.pair (.pair (.row 10812 2366 4100 5406) (.row 10880 2176 4264 4440))
        (.pair (.row 10920 2030 4550 4760) (.row 10980 2436 5490 7446)))))

private def mixedCycle3Stage1Block13 : Rows :=
  (.pair (.pair (.pair (.pair (.row 11050 3250 5406 8344) (.row 11102 2197 5978 7685))
        (.pair (.row 11152 1156 8700 9184) (.row 11200 2240 4200 4760)))
      (.pair (.pair (.row 11236 2756 3710 5406) (.row 11648 1400 8344 9184))
        (.pair (.row 11700 1260 8450 9010) (.row 11840 2960 3500 3900))))
    (.pair (.pair (.pair (.row 11872 2968 4732 7140) (.row 11900 2870 3570 4060))
        (.pair (.row 11956 4368 5978 10150) (.row 11972 2436 5986 7930)))
      (.pair (.pair (.row 12000 3250 3600 5950) (.row 12240 2550 4200 5490))
        (.pair (.row 12300 2320 6150 7930) (.row 12444 2704 4046 5490)))))

private def mixedCycle3Stage1Block14 : Rows :=
  (.pair (.pair (.pair (.pair (.row 12506 2886 6890 9464) (.row 12600 3570 3570 6300))
        (.pair (.row 12614 1708 6307 6825) (.row 12688 1708 6253 6375)))
      (.pair (.pair (.row 13195 3395 6697 9802) (.row 13260 3250 3570 4100))
        (.pair (.row 13394 1682 6697 6825) (.row 13468 1369 8281 8480))))
    (.pair (.pair (.pair (.row 13650 3395 3395 5040) (.row 13664 1708 7280 8092))
        (.pair (.row 13780 3570 4100 6890) (.row 13804 2422 5075 6307)))
      (.pair (.pair (.row 14000 3710 5460 8750) (.row 14112 2184 6300 7644))
        (.pair (.row 14144 3468 3500 5408) (.row 14196 1638 7280 7462)))))

private def mixedCycle3Stage1Block15 : Rows :=
  (.pair (.pair (.pair (.pair (.row 14280 1190 10080 10150) (.row 14350 2030 5945 6375))
        (.pair (.row 14500 3280 3770 4550) (.row 14504 3108 7420 10192)))
      (.pair (.pair (.row 14560 2535 5600 7225) (.row 14600 2960 4380 4420))
        (.pair (.row 14840 3710 5050 8200) (.row 14892 2482 5040 5618))))
    (.pair (.pair (.pair (.row 14924 3052 7462 10150) (.row 15022 1904 6825 7511))
        (.pair (.row 15028 1700 7446 7514) (.row 15096 2516 5618 7098)))
      (.pair (.pair (.row 15370 2555 6000 7685) (.row 15476 2173 6205 7098))
        (.pair (.row 15600 3250 4060 5490) (.row 15680 2100 7280 8540)))))

private def mixedCycle3Stage1Block16 : Rows :=
  (.pair (.pair (.pair (.pair (.row 15860 3604 3721 4875) (.row 16184 4046 4046 7140))
        (.pair (.row 16250 3050 4550 5000) (.row 16428 3108 4625 6253)))
      (.pair (.pair (.row 16688 2366 8344 10150) (.row 16800 3500 4060 5040))
        (.pair (.row 16820 2320 8410 10150) (.row 16854 2968 4770 5618))))
    (.pair (.pair (.pair (.row 17080 2555 6825 8540) (.row 17400 2320 6500 7420))
        (.pair (.row 18020 2100 7930 9010) (.row 18200 2960 5300 5460)))
      (.pair (.pair (.row 18496 1904 8296 8840) (.row 18500 3125 6825 9250))
        (.pair (.row 18868 1776 9434 10150) (.row 18928 4732 4732 8736)))))

private def mixedCycle3Stage1Block17 : Rows :=
  (.pair (.pair (.pair (.pair (.row 19040 1750 9520 10150) (.row 19604 2652 7930 9802))
        (.pair (.row 19856 1682 9928 10150) (.row 19992 4060 4662 7462)))
      (.pair (.pair (.row 20128 3248 6222 8450) (.row 20160 4200 4200 5040))
        (.pair (.row 20280 3770 4524 5746) (.row 20300 2030 8750 9520))))
    (.pair (.pair (.pair (.row 20384 3164 5460 5936) (.row 20496 3822 6344 9434))
        (.pair (.row 20500 3250 5300 6150) (.row 21000 3770 4680 5950)))
      (.pair (.pair (.row 21840 3500 5460 5600) (.row 22100 2260 9010 10150))
        (.pair (.row 22386 3731 5075 5936) (.row 22400 4250 4480 6630)))))

private def mixedCycle3Stage1Block18 : Rows :=
  (.pair (.pair (.pair (.pair (.row 23660 4550 4550 7280) (.row 23912 3164 6405 7511))
        (.pair (.row 24050 3770 5365 6405) (.row 24276 3808 6307 8925)))
      (.pair (.pair (.row 25440 4160 5300 7500) (.row 26000 3500 6500 8200))
        (.pair (.row 26520 3770 5950 6660) (.row 27380 2590 8880 9250))))
    (.pair (.pair (.pair (.row 27608 3808 7462 10150) (.row 27716 3731 6253 7072))
        (.pair (.row 27744 3944 5950 7514) (.row 27840 3600 6500 7540)))
      (.pair (.pair (.row 28420 4760 5075 6405) (.row 28832 3392 8092 10140))
        (.pair (.row 29680 2870 8700 9010) (.row 31800 4930 5460 6890)))))

private def mixedCycle3Stage1Block19 : Rows :=
  (.pair (.row 32375 4165 6565 7400)
    (.pair (.row 33708 5618 5618 5936) (.row 36992 4760 7072 9928)))

private def mixedCycle3Stage1Table : Rows :=
  (.pair (.pair (.pair (.pair mixedCycle3Stage1Block0 mixedCycle3Stage1Block1)
        (.pair mixedCycle3Stage1Block2
          (.pair mixedCycle3Stage1Block3 mixedCycle3Stage1Block4)))
      (.pair (.pair mixedCycle3Stage1Block5 mixedCycle3Stage1Block6)
        (.pair mixedCycle3Stage1Block7
          (.pair mixedCycle3Stage1Block8 mixedCycle3Stage1Block9))))
    (.pair (.pair (.pair mixedCycle3Stage1Block10 mixedCycle3Stage1Block11)
        (.pair mixedCycle3Stage1Block12
          (.pair mixedCycle3Stage1Block13 mixedCycle3Stage1Block14)))
      (.pair (.pair mixedCycle3Stage1Block15 mixedCycle3Stage1Block16)
        (.pair mixedCycle3Stage1Block17
          (.pair mixedCycle3Stage1Block18 mixedCycle3Stage1Block19)))))

private def mixedCycle3Stage2Block0 : Rows :=
  (.pair (.pair (.pair (.pair (.row 350 1820 1820 3360) (.row 400 1000 3360 4040))
        (.pair (.row 476 952 4872 5600) (.row 530 1300 3180 4000)))
      (.pair (.pair (.row 560 1680 2240 2800) (.row 574 1148 4732 5600))
        (.pair (.row 650 1560 4060 5300) (.row 714 1092 6188 7000))))
    (.pair (.pair (.pair (.row 730 1460 3400 3900) (.row 750 1500 3400 3500))
        (.pair (.row 780 1400 4000 4680) (.row 800 4520 4520 8960)))
      (.pair (.pair (.row 812 1820 3052 3248) (.row 820 6724 13780 20496))
        (.pair (.row 848 2184 6784 8840) (.row 850 1820 3180 3400)))))

private def mixedCycle3Stage2Block1 : Rows :=
  (.pair (.pair (.pair (.pair (.row 875 2450 7400 9750) (.row 910 1820 5600 7140))
        (.pair (.row 928 952 7400 7888) (.row 984 2344 8904 11152)))
      (.pair (.pair (.row 1000 1600 5800 7000) (.row 1008 3024 3248 5824))
        (.pair (.row 1014 3172 7072 10140) (.row 1025 8410 8410 16800))))
    (.pair (.pair (.pair (.row 1040 4200 6760 10880) (.row 1050 1820 4200 5180))
        (.pair (.row 1066 2132 3500 3552) (.row 1098 2196 5304 7140)))
      (.pair (.pair (.row 1110 1300 5740 5920) (.row 1148 1624 4756 5100))
        (.pair (.row 1160 1700 4640 5180) (.row 1172 2344 3900 5476)))))

private def mixedCycle3Stage2Block2 : Rows :=
  (.pair (.pair (.pair (.pair (.row 1190 10004 10004 19992) (.row 1192 2384 6104 8200))
        (.pair (.row 1218 2716 4060 6216) (.row 1225 2450 5110 7140)))
      (.pair (.pair (.row 1230 2050 6720 8450) (.row 1275 1700 5790 6790))
        (.pair (.row 1300 1640 7000 8160) (.row 1352 3380 9412 12688))))
    (.pair (.pair (.pair (.row 1358 2716 3416 4732) (.row 1392 1972 7488 9100))
        (.pair (.row 1400 1820 5180 5600) (.row 1435 2870 3500 5110)))
      (.pair (.pair (.row 1450 3500 16820 20280) (.row 1480 2960 3500 3900))
        (.pair (.row 1484 2968 6104 8736) (.row 1500 1560 6560 7000)))))

private def mixedCycle3Stage2Block3 : Rows :=
  (.pair (.pair (.pair (.pair (.row 1526 3180 3796 6104) (.row 1530 3570 4800 7950))
        (.pair (.row 1554 4284 5180 9184) (.row 1586 3172 3552 5476)))
      (.pair (.pair (.row 1590 1750 16854 18496) (.row 1624 1624 7000 7616))
        (.pair (.row 1680 2380 9100 11200) (.row 1682 1624 7076 7540))))
    (.pair (.pair (.pair (.row 1696 3248 3536 5088) (.row 1700 3380 3380 4800))
        (.pair (.row 1708 1060 19604 20496) (.row 1734 4148 9248 13260)))
      (.pair (.pair (.row 1750 3500 3500 5600) (.row 1764 1092 13804 14504))
        (.pair (.row 1768 3468 3500 5408) (.row 1776 3468 4144 6724)))))

private def mixedCycle3Stage2Block4 : Rows :=
  (.pair (.pair (.pair (.pair (.row 1820 8750 13664 22386) (.row 1825 1460 20500 21840))
        (.pair (.row 1830 5661 8125 13664) (.row 1898 4056 4964 8500)))
      (.pair (.pair (.row 1904 7196 7196 14280) (.row 1908 3416 3816 4640))
        (.pair (.row 1950 1060 13780 14280) (.row 1961 4592 6500 10812))))
    (.pair (.pair (.pair (.row 2000 2800 5000 5000) (.row 2020 4040 8200 12000))
        (.pair (.row 2023 4046 4046 7140) (.row 2028 3536 6084 9100)))
      (.pair (.pair (.row 2030 1696 11956 13260) (.row 2072 3416 4144 4872))
        (.pair (.row 2074 4148 4732 8200) (.row 2080 3400 4200 5920)))))

private def mixedCycle3Stage2Block5 : Rows :=
  (.pair (.pair (.pair (.pair (.row 2100 5740 5740 11200) (.row 2117 3900 4046 4234))
        (.pair (.row 2135 4350 10370 14560) (.row 2142 2716 7140 9184)))
      (.pair (.pair (.row 2146 3108 4964 6728) (.row 2173 1972 7462 7950))
        (.pair (.row 2197 2132 9100 10608) (.row 2210 3500 4420 6360))))
    (.pair (.pair (.pair (.row 2240 3416 4480 6104) (.row 2260 4520 15860 20300))
        (.pair (.row 2296 2296 9464 11200) (.row 2320 3120 5000 5800)))
      (.pair (.pair (.row 2366 4732 4732 8736) (.row 2378 3360 5044 5044))
        (.pair (.row 2380 2800 7140 9100) (.row 2422 3400 4844 5476)))))

private def mixedCycle3Stage2Block6 : Rows :=
  (.pair (.pair (.pair (.pair (.row 2436 4964 4964 9280) (.row 2440 3400 4880 6360))
        (.pair (.row 2482 1600 10658 11102) (.row 2500 4000 4200 5800)))
      (.pair (.pair (.row 2516 4144 4420 4756) (.row 2522 2716 6304 6500))
        (.pair (.row 2544 3108 5512 6500) (.row 2548 2436 11956 14000))))
    (.pair (.pair (.pair (.row 2550 4420 5180 8760) (.row 2555 7250 7446 14504))
        (.pair (.row 2562 3808 4732 5124) (.row 2590 3900 4640 5180)))
      (.pair (.pair (.row 2600 4160 4440 7000) (.row 2625 1750 10150 10500))
        (.pair (.row 2650 4060 4420 6360) (.row 2652 3500 5304 5476)))))

private def mixedCycle3Stage2Block7 : Rows :=
  (.pair (.pair (.pair (.pair (.row 2665 4144 4756 7500) (.row 2704 3536 5824 8112))
        (.pair (.row 2730 2450 7540 7650) (.row 2738 3552 5476 5476)))
      (.pair (.pair (.row 2756 5512 14892 20300) (.row 2800 4480 7000 10920))
        (.pair (.row 2842 3416 5684 7140) (.row 2870 4056 4756 6188))))
    (.pair (.pair (.pair (.row 2886 700 27716 27744) (.row 2895 3400 5790 6250))
        (.pair (.row 2900 8760 9860 18500) (.row 2940 1400 14280 14560)))
      (.pair (.pair (.row 2960 3400 5920 6360) (.row 2968 5088 5684 10004))
        (.pair (.row 3042 3900 6084 8736) (.row 3050 1500 17080 18020)))))

private def mixedCycle3Stage2Block8 : Rows :=
  (.pair (.pair (.pair (.pair (.row 3052 4046 5110 6104) (.row 3094 4046 5250 5936))
        (.pair (.row 3108 2296 9100 9324) (.row 3125 6250 6250 12000)))
      (.pair (.pair (.row 3152 3900 5476 6304) (.row 3164 3552 6328 8200))
        (.pair (.row 3172 5044 7888 12444) (.row 3180 4160 5300 7500))))
    (.pair (.pair (.pair (.row 3248 4520 4872 7072) (.row 3250 8500 8500 16800))
        (.pair (.row 3360 1680 14000 14560) (.row 3362 4756 4756 6888)))
      (.pair (.pair (.row 3364 4640 4872 6728) (.row 3367 4046 5600 6734))
        (.pair (.row 3395 6790 13650 20300) (.row 3400 4760 4800 6760)))))

private def mixedCycle3Stage2Block9 : Rows :=
  (.pair (.pair (.pair (.pair (.row 3444 3808 6104 6888) (.row 3445 3280 10812 13468))
        (.pair (.row 3480 3796 6496 8500) (.row 3500 2800 9100 10500)))
      (.pair (.pair (.row 3536 4520 5304 6496) (.row 3538 3900 6104 7076))
        (.pair (.row 3549 7462 7462 14560) (.row 3570 10150 10150 20160))))
    (.pair (.pair (.pair (.row 3598 5476 7196 12000) (.row 3600 4200 8760 12240))
        (.pair (.row 3604 3392 8092 10140) (.row 3625 3900 6250 7250)))
      (.pair (.pair (.row 3640 3500 7140 7280) (.row 3654 2436 12600 14196))
        (.pair (.row 3700 4440 10600 14560) (.row 3721 4880 5124 7076)))))

private def mixedCycle3Stage2Block10 : Rows :=
  (.pair (.pair (.pair (.pair (.row 3723 4964 5936 9540) (.row 3750 4200 6250 8450))
        (.pair (.row 3770 4056 7196 9860) (.row 3808 4200 6104 7616)))
      (.pair (.pair (.row 3816 4872 5304 7632) (.row 3822 3364 7644 8200))
        (.pair (.row 3900 3380 9860 12240) (.row 3915 6360 7830 13650))))
    (.pair (.pair (.pair (.row 3944 1856 14600 15096) (.row 4000 4800 7000 10600))
        (.pair (.row 4032 3468 9408 11700) (.row 4046 3808 7140 8092)))
      (.pair (.pair (.row 4056 6344 14144 20280) (.row 4060 1560 27608 28832))
        (.pair (.row 4074 5044 14112 18868) (.row 4080 4000 8200 10920)))))

private def mixedCycle3Stage2Block11 : Rows :=
  (.pair (.pair (.pair (.pair (.row 4095 3750 10680 13650) (.row 4100 1640 16820 16820))
        (.pair (.row 4148 4640 6104 8296) (.row 4182 3052 9248 10004)))
      (.pair (.pair (.row 4225 4420 7280 10140) (.row 4250 8500 12000 20300))
        (.pair (.row 4292 3400 8584 8736) (.row 4350 5220 5920 6500))))
    (.pair (.pair (.pair (.row 4368 4144 9464 12600) (.row 4375 5600 8750 13650))
        (.pair (.row 4380 5110 7200 11050) (.row 4420 3400 14560 17400)))
      (.pair (.pair (.row 4440 4440 7000 9280) (.row 4452 6216 9184 14840))
        (.pair (.row 4480 5936 8736 14000) (.row 4505 1105 31800 32375)))))

private def mixedCycle3Stage2Block12 : Rows :=
  (.pair (.pair (.pair (.pair (.row 4550 2380 18500 20280) (.row 4592 6888 11648 18200))
        (.pair (.row 4624 4624 7616 10608) (.row 4706 6104 9412 14892)))
      (.pair (.pair (.row 4732 5824 9100 14196) (.row 4736 2960 10752 11152))
        (.pair (.row 4760 2450 13394 14144) (.row 4770 3900 9540 12000))))
    (.pair (.pair (.pair (.row 4875 5600 6250 9750) (.row 4880 4148 8148 8200))
        (.pair (.row 4930 8584 15860 24276) (.row 5002 5300 6344 8364)))
      (.pair (.pair (.row 5040 3360 10920 12600) (.row 5050 6360 10100 15860))
        (.pair (.row 5070 3900 8840 9100) (.row 5075 5110 7140 10150)))))

private def mixedCycle3Stage2Block13 : Rows :=
  (.pair (.pair (.pair (.pair (.row 5096 6104 6104 6720) (.row 5180 11900 15600 27380))
        (.pair (.row 5304 6344 12600 18496) (.row 5329 5110 10658 14892)))
      (.pair (.pair (.row 5340 4640 8200 10680) (.row 5406 4732 8200 10812))
        (.pair (.row 5460 6188 6328 7140) (.row 5490 4872 10980 14892))))
    (.pair (.pair (.pair (.row 5525 6500 10812 16688) (.row 5550 5790 6790 7400))
        (.pair (.row 5551 4394 11956 15370) (.row 5600 5600 7280 7280)))
      (.pair (.pair (.row 5618 5512 10812 15476) (.row 5800 4060 9620 10680))
        (.pair (.row 5850 6360 7140 11700) (.row 5936 5936 9464 14280)))))

private def mixedCycle3Stage2Block14 : Rows :=
  (.pair (.pair (.pair (.pair (.row 5978 8736 11956 20300) (.row 5986 4872 11972 15860))
        (.pair (.row 6000 6500 7200 11900) (.row 6060 4040 13468 16428)))
      (.pair (.pair (.row 6084 4056 11700 14196) (.row 6150 4640 12300 15860))
        (.pair (.row 6222 5408 8092 10980) (.row 6240 5800 7280 8760))))
    (.pair (.pair (.pair (.row 6300 7140 7140 12600) (.row 6307 3416 12614 13650))
        (.pair (.row 6344 5936 7400 8296) (.row 6360 3500 33708 36992)))
      (.pair (.pair (.row 6496 3248 16800 18928) (.row 6500 4200 18500 22100))
        (.pair (.row 6552 2184 20496 21000) (.row 6630 6500 7140 8200)))))

private def mixedCycle3Stage2Block15 : Rows :=
  (.pair (.pair (.pair (.pair (.row 6697 3364 13394 13650) (.row 6786 7020 8296 13804))
        (.pair (.row 6825 6790 6790 10080) (.row 6832 3416 14560 16184)))
      (.pair (.pair (.row 6890 7140 8200 13780) (.row 6902 4844 10150 12614))
        (.pair (.row 7000 7000 7000 11200) (.row 7098 4732 10920 13468))))
    (.pair (.pair (.pair (.row 7140 2380 20160 20300) (.row 7250 6560 7540 9100))
        (.pair (.row 7252 6216 14840 20384) (.row 7280 6188 8148 8960)))
      (.pair (.pair (.row 7300 5920 8760 8840) (.row 7350 3570 14350 15680))
        (.pair (.row 7420 2450 24050 25440) (.row 7446 4964 10080 11236)))))

private def mixedCycle3Stage2Block16 : Rows :=
  (.pair (.pair (.pair (.pair (.row 7462 6104 14924 20300) (.row 7511 3808 13650 15022))
        (.pair (.row 7514 5304 13804 18020) (.row 7548 5032 11236 14196)))
      (.pair (.pair (.row 7685 5110 12000 15370) (.row 7930 7208 7442 9750))
        (.pair (.row 8000 4000 14000 15600) (.row 8120 3392 23912 26520))))
    (.pair (.pair (.pair (.row 8200 5740 9620 10880) (.row 8330 11900 16800 28420))
        (.pair (.row 8344 4732 16688 20300) (.row 8410 4640 16820 20300)))
      (.pair (.pair (.row 8427 5936 9540 11236) (.row 8450 9620 9620 18200))
        (.pair (.row 8540 5110 13650 17080) (.row 8568 4844 12600 14924)))))

private def mixedCycle3Stage2Block17 : Rows :=
  (.pair (.pair (.pair (.pair (.row 8750 9100 9100 16800) (.row 9010 4200 15860 18020))
        (.pair (.row 9100 5920 10600 10920) (.row 9184 4592 18928 22400)))
      (.pair (.pair (.row 9248 7888 7888 10880) (.row 9250 6250 13650 18500))
        (.pair (.row 9434 3552 18868 20300) (.row 9464 4732 13468 14560))))
    (.pair (.pair (.pair (.row 9520 3500 19040 20300) (.row 9802 5304 15860 19604))
        (.pair (.row 9928 3364 19856 20300) (.row 10150 4060 21000 23660)))
      (.pair (.pair (.row 10192 6328 10920 11872) (.row 10248 7644 12688 18868))
        (.pair (.row 10250 6500 10600 12300) (.row 10500 3500 20300 21000)))))

private def mixedCycle3Stage2Block18 : Rows :=
  (.pair (.pair (.pair (.pair (.row 10920 7000 10920 11200) (.row 11193 7462 10150 11872))
        (.pair (.row 11200 8960 14000 21840) (.row 11830 9100 9100 14560)))
      (.pair (.pair (.row 12025 8880 9125 13195) (.row 12720 4800 26000 29680))
        (.pair (.row 13468 8092 11200 13468) (.row 13572 7632 11972 13804))))
    (.pair (.pair (.pair (.row 13804 7616 14924 20300) (.row 13858 7462 12506 14144))
        (.pair (.row 13872 7888 11900 15028) (.row 14416 6784 16184 20280)))
      (.pair (.pair (.row 16800 8960 14840 21000) (.row 16820 14500 14500 27840))
        (.pair (.row 16854 11236 11236 11872) (.row 18496 6528 19040 20128)))))

private def mixedCycle3Stage2Block19 : Rows :=
  (.pair (.row 18655 8760 14350 16250) (.row 20400 11840 12240 14000))

private def mixedCycle3Stage2Table : Rows :=
  (.pair (.pair (.pair (.pair mixedCycle3Stage2Block0 mixedCycle3Stage2Block1)
        (.pair mixedCycle3Stage2Block2
          (.pair mixedCycle3Stage2Block3 mixedCycle3Stage2Block4)))
      (.pair (.pair mixedCycle3Stage2Block5 mixedCycle3Stage2Block6)
        (.pair mixedCycle3Stage2Block7
          (.pair mixedCycle3Stage2Block8 mixedCycle3Stage2Block9))))
    (.pair (.pair (.pair mixedCycle3Stage2Block10 mixedCycle3Stage2Block11)
        (.pair mixedCycle3Stage2Block12
          (.pair mixedCycle3Stage2Block13 mixedCycle3Stage2Block14)))
      (.pair (.pair mixedCycle3Stage2Block15 mixedCycle3Stage2Block16)
        (.pair mixedCycle3Stage2Block17
          (.pair mixedCycle3Stage2Block18 mixedCycle3Stage2Block19)))))

private def mixedCycle3Stage3Block0 : Rows :=
  (.pair (.pair (.pair (.pair (.row 476 574 2886 3400) (.row 530 650 1590 2000))
        (.pair (.row 574 574 2366 2800) (.row 650 850 2020 2730)))
      (.pair (.pair (.row 730 730 1700 1950) (.row 780 1300 2380 3600))
        (.pair (.row 800 2260 2260 4480) (.row 812 910 1526 1624))))
    (.pair (.pair (.pair (.row 820 3362 6890 10248) (.row 848 574 2482 2544))
        (.pair (.row 867 850 1768 2142) (.row 875 1225 3700 4875)))
      (.pair (.pair (.row 910 910 2800 3570) (.row 928 476 3700 3944))
        (.pair (.row 1000 800 2900 3500) (.row 1020 1230 3400 4550)))))

private def mixedCycle3Stage3Block1 : Rows :=
  (.pair (.pair (.pair (.pair (.row 1040 1040 3180 4100) (.row 1050 910 2100 2590))
        (.pair (.row 1066 1066 1750 1776) (.row 1098 1098 2652 3570)))
      (.pair (.pair (.row 1105 850 3640 4350) (.row 1148 812 2378 2550))
        (.pair (.row 1156 476 4420 4624) (.row 1160 1160 4100 5180))))
    (.pair (.pair (.pair (.row 1172 1172 1950 2738) (.row 1190 400 5002 5002))
        (.pair (.row 1192 1192 3052 4100) (.row 1200 1160 1750 2210)))
      (.pair (.pair (.row 1230 1025 3360 4225) (.row 1260 1530 2940 4350))
        (.pair (.row 1300 820 3500 4080) (.row 1358 1358 1708 2366)))))

private def mixedCycle3Stage3Block2 : Rows :=
  (.pair (.pair (.pair (.pair (.row 1369 1480 1554 2146) (.row 1392 928 2600 2968))
        (.pair (.row 1400 1820 1820 3360) (.row 1435 1435 1750 2555)))
      (.pair (.pair (.row 1480 1480 1750 1950) (.row 1484 1484 3052 4368))
        (.pair (.row 1526 1590 1898 3052) (.row 1554 2142 2590 4592))))
    (.pair (.pair (.pair (.row 1586 1586 1776 2738) (.row 1590 875 8427 9248))
        (.pair (.row 1624 812 3500 3808) (.row 1638 714 5550 6084)))
      (.pair (.pair (.row 1664 3152 3152 6240) (.row 1680 1190 4550 5600))
        (.pair (.row 1682 2146 2146 4060) (.row 1696 1624 1768 2544)))))

private def mixedCycle3Stage3Block3 : Rows :=
  (.pair (.pair (.pair (.pair (.row 1700 1820 2500 4080) (.row 1708 530 9802 10248))
        (.pair (.row 1750 1750 3570 5180) (.row 1768 1734 1750 2704)))
      (.pair (.pair (.row 1776 1734 2072 3362) (.row 1820 4375 6832 11193))
        (.pair (.row 1825 730 10250 10920) (.row 1898 2028 2482 4250))))
    (.pair (.pair (.pair (.row 1904 3598 3598 7140) (.row 1908 1708 1908 2320))
        (.pair (.row 1950 530 6890 7140) (.row 1960 1400 2380 2940)))
      (.pair (.pair (.row 2000 800 4440 4760) (.row 2020 2020 4100 6000))
        (.pair (.row 2023 2023 2023 3570) (.row 2028 1768 3042 4550)))))

private def mixedCycle3Stage3Block4 : Rows :=
  (.pair (.pair (.pair (.pair (.row 2030 848 5978 6630) (.row 2072 1708 2072 2436))
        (.pair (.row 2074 2074 2366 4100) (.row 2100 560 7140 7420)))
      (.pair (.pair (.row 2117 1950 2023 2117) (.row 2120 1300 3180 4000))
        (.pair (.row 2125 2625 3050 5525) (.row 2142 1358 3570 4592))))
    (.pair (.pair (.pair (.row 2146 1554 2482 3364) (.row 2173 1961 2135 3536))
        (.pair (.row 2176 1392 2960 3808) (.row 2184 560 6902 7098)))
      (.pair (.pair (.row 2197 1066 4550 5304) (.row 2210 1750 2210 3180))
        (.pair (.row 2220 2590 3400 5850) (.row 2240 1708 2240 3052)))))

private def mixedCycle3Stage3Block5 : Rows :=
  (.pair (.pair (.pair (.pair (.row 2250 1530 2800 3770) (.row 2260 2260 7930 10150))
        (.pair (.row 2296 1148 4732 5600) (.row 2312 2516 2516 4760)))
      (.pair (.pair (.row 2320 1000 3900 4060) (.row 2366 2366 2366 4368))
        (.pair (.row 2378 1680 2522 2522) (.row 2380 875 4760 5075))))
    (.pair (.pair (.pair (.row 2422 1700 2422 2738) (.row 2436 1764 2482 2482))
        (.pair (.row 2440 1700 2440 3180) (.row 2450 1050 7420 8330)))
      (.pair (.pair (.row 2482 800 5329 5551) (.row 2516 2072 2210 2378))
        (.pair (.row 2522 1358 3152 3250) (.row 2535 1040 4095 4225)))))

private def mixedCycle3Stage3Block6 : Rows :=
  (.pair (.pair (.pair (.pair (.row 2544 1554 2756 3250) (.row 2550 2210 2590 4380))
        (.pair (.row 2555 3625 3723 7252) (.row 2562 1904 2366 2562)))
      (.pair (.pair (.row 2590 1950 2320 2590) (.row 2650 2030 2210 3180))
        (.pair (.row 2652 1750 2652 2738) (.row 2664 1110 4032 4182))))
    (.pair (.pair (.pair (.row 2688 1008 4480 4592) (.row 2704 1352 3900 4732))
        (.pair (.row 2738 2738 2738 5180) (.row 2756 2756 7446 10150)))
      (.pair (.pair (.row 2788 1624 2886 3362) (.row 2800 2240 3500 5460))
        (.pair (.row 2842 1708 2842 3570) (.row 2870 2028 2378 3094)))))

private def mixedCycle3Stage3Block7 : Rows :=
  (.pair (.pair (.pair (.pair (.row 2886 350 13858 13872) (.row 2895 1700 2895 3125))
        (.pair (.row 2960 1700 2960 3180) (.row 2968 2544 2842 5002)))
      (.pair (.pair (.row 3042 2886 2886 5460) (.row 3050 750 8540 9010))
        (.pair (.row 3052 2023 2555 3052) (.row 3094 2023 2625 2968))))
    (.pair (.pair (.pair (.row 3108 400 13468 13572) (.row 3125 3125 3125 6000))
        (.pair (.row 3152 1950 2738 3152) (.row 3164 1776 3164 4100)))
      (.pair (.pair (.row 3172 2522 3944 6222) (.row 3180 2080 2650 3750))
        (.pair (.row 3248 2260 2436 3536) (.row 3250 1300 4250 4250)))))

private def mixedCycle3Stage3Block8 : Rows :=
  (.pair (.pair (.pair (.pair (.row 3280 2000 2756 3444) (.row 3367 2023 2800 3367))
        (.pair (.row 3392 984 5800 5936) (.row 3395 3395 6825 10150)))
      (.pair (.pair (.row 3444 1904 3052 3444) (.row 3468 1734 3400 4046))
        (.pair (.row 3485 1014 7514 8200) (.row 3500 1820 3750 4930))))
    (.pair (.pair (.pair (.row 3538 1950 3052 3538) (.row 3570 1190 5075 5075))
        (.pair (.row 3598 2738 3598 6000) (.row 3600 1500 5040 6060)))
      (.pair (.pair (.row 3604 1696 4046 5070) (.row 3625 1950 3125 3625))
        (.pair (.row 3654 1218 6300 7098) (.row 3710 1435 4350 4505)))))

private def mixedCycle3Stage3Block9 : Rows :=
  (.pair (.pair (.pair (.pair (.row 3721 2440 2562 3538) (.row 3723 2482 2968 4770))
        (.pair (.row 3731 2296 2886 3050) (.row 3770 2028 3598 4930)))
      (.pair (.pair (.row 3808 2100 3052 3808) (.row 3816 2436 2652 3816))
        (.pair (.row 3822 1682 3822 4100) (.row 3900 1500 4420 4880))))
    (.pair (.pair (.pair (.row 3915 3180 3915 6825) (.row 3944 928 7300 7548))
        (.pair (.row 4000 1700 4000 4100) (.row 4046 1904 3570 4046)))
      (.pair (.pair (.row 4060 780 13804 14416) (.row 4100 8410 8410 16800))
        (.pair (.row 4148 2320 3052 4148) (.row 4160 2080 6360 8200)))))

private def mixedCycle3Stage3Block10 : Rows :=
  (.pair (.pair (.pair (.pair (.row 4165 1190 7350 8120) (.row 4182 1526 4624 5002))
        (.pair (.row 4200 2590 2730 3640) (.row 4250 4250 6000 10150)))
      (.pair (.pair (.row 4264 1450 5304 5986) (.row 4292 1700 4292 4368))
        (.pair (.row 4368 2072 4732 6300) (.row 4380 2555 3600 5525))))
    (.pair (.pair (.pair (.row 4420 3050 3050 5460) (.row 4440 1820 4100 4440))
        (.pair (.row 4480 2968 4368 7000) (.row 4524 2704 2900 3444)))
      (.pair (.pair (.row 4550 910 8540 8750) (.row 4592 1708 4592 5180))
        (.pair (.row 4625 2665 2960 3625) (.row 4640 3480 4760 8000)))))

private def mixedCycle3Stage3Block11 : Rows :=
  (.pair (.pair (.pair (.pair (.row 4662 2562 3108 3654) (.row 4680 1500 6552 7548))
        (.pair (.row 4706 3052 4706 7446) (.row 4732 3094 3094 5460)))
      (.pair (.pair (.row 4758 1098 7300 7462) (.row 4760 2380 3500 3640))
        (.pair (.row 4770 1950 4770 6000) (.row 4875 1000 8450 8750))))
    (.pair (.pair (.pair (.row 4930 2550 3250 4060) (.row 5000 3700 3700 7000))
        (.pair (.row 5002 2650 3172 4182) (.row 5040 1680 5460 6300)))
      (.pair (.pair (.row 5050 3180 5050 7930) (.row 5070 1950 4420 4550))
        (.pair (.row 5075 2555 3570 5075) (.row 5250 1050 8750 9100)))))

private def mixedCycle3Stage3Block12 : Rows :=
  (.pair (.pair (.pair (.pair (.row 5300 1230 7250 7420) (.row 5304 3172 6300 9248))
        (.pair (.row 5329 2555 5329 7446) (.row 5340 2320 4100 5340)))
      (.pair (.pair (.row 5365 1275 7280 7685) (.row 5406 2366 4100 5406))
        (.pair (.row 5408 2704 3640 5304) (.row 5460 2030 4550 4760))))
    (.pair (.pair (.pair (.row 5490 2436 5490 7446) (.row 5525 3250 5406 8344))
        (.pair (.row 5551 2197 5978 7685) (.row 5600 1680 7000 8120)))
      (.pair (.pair (.row 5618 2173 4452 4505) (.row 5746 2886 3536 3770))
        (.pair (.row 5772 3108 3152 4100) (.row 5824 1400 8344 9184)))))

private def mixedCycle3Stage3Block13 : Rows :=
  (.pair (.pair (.pair (.pair (.row 5936 2968 4732 7140) (.row 5945 5800 6150 11830))
        (.pair (.row 5950 2870 3570 4060) (.row 5978 4368 5978 10150)))
      (.pair (.pair (.row 5986 2436 5986 7930) (.row 6000 2900 3480 4420))
        (.pair (.row 6150 2320 6150 7930) (.row 6205 1825 18655 20400))))
    (.pair (.pair (.pair (.row 6222 2704 4046 5490) (.row 6253 2886 6890 9464))
        (.pair (.row 6300 3570 3570 6300) (.row 6307 1708 6307 6825)))
      (.pair (.pair (.row 6344 2968 3700 4148) (.row 6360 1750 16854 18496))
        (.pair (.row 6375 2650 4095 4505) (.row 6405 1586 6786 7000)))))

private def mixedCycle3Stage3Block14 : Rows :=
  (.pair (.pair (.pair (.pair (.row 6500 2320 5180 6500) (.row 6565 3445 3625 6060))
        (.pair (.row 6630 3250 3570 4100) (.row 6660 2550 4440 4770)))
      (.pair (.pair (.row 6697 1682 6697 6825) (.row 6784 2544 4592 4736))
        (.pair (.row 6825 2555 5180 6825) (.row 6890 3570 4100 6890))))
    (.pair (.pair (.pair (.row 7056 2548 6552 8540) (.row 7072 2968 4056 4624))
        (.pair (.row 7098 3367 3549 4732) (.row 7140 2800 5180 7140)))
      (.pair (.pair (.row 7225 3400 3570 4930) (.row 7252 3108 7420 10192))
        (.pair (.row 7280 3094 4074 4480) (.row 7300 2960 4380 4420)))))

private def mixedCycle3Stage3Block15 : Rows :=
  (.pair (.pair (.pair (.pair (.row 7400 1830 8120 9250) (.row 7420 1225 12025 12720))
        (.pair (.row 7446 2482 5040 5618) (.row 7462 3052 7462 10150)))
      (.pair (.pair (.row 7500 3400 5850 8750) (.row 7511 1904 6825 7511))
        (.pair (.row 7514 2652 6902 9010) (.row 7540 3360 3770 5050))))
    (.pair (.pair (.pair (.row 7548 2516 5618 7098) (.row 7644 2366 6902 8568))
        (.pair (.row 7685 2555 6000 7685) (.row 7800 3400 4060 6060)))
      (.pair (.pair (.row 7930 3604 3721 4875) (.row 8092 4046 4046 7140))
        (.pair (.row 8200 820 16800 16820) (.row 8281 3094 5096 7098)))))

private def mixedCycle3Stage3Block16 : Rows :=
  (.pair (.pair (.pair (.pair (.row 8296 4148 4732 8200) (.row 8344 2366 8344 10150))
        (.pair (.row 8410 2320 8410 10150) (.row 8427 2968 4770 5618)))
      (.pair (.pair (.row 8450 1820 7930 8450) (.row 8480 2600 6360 8000))
        (.pair (.row 8540 2555 6825 8540) (.row 8700 2320 6500 7420))))
    (.pair (.pair (.pair (.row 8736 3248 4760 6552) (.row 8750 2100 8750 10150))
        (.pair (.row 8840 3500 4420 6360) (.row 8880 3700 5490 8450)))
      (.pair (.pair (.row 8925 1830 8200 8330) (.row 9010 2100 7930 9010))
        (.pair (.row 9048 2500 6084 6496) (.row 9100 1820 9520 10500)))))

private def mixedCycle3Stage3Block17 : Rows :=
  (.pair (.pair (.pair (.row 9184 2296 9464 11200)
        (.pair (.row 9248 3400 4624 5304) (.row 9250 3125 6825 9250)))
      (.pair (.row 9434 1776 9434 10150)
        (.pair (.row 9464 3640 4732 4732) (.row 9520 1750 9520 10150))))
    (.pair (.pair (.row 9802 2652 7930 9802)
        (.pair (.row 9928 1682 9928 10150) (.row 10080 4452 6552 10500)))
      (.pair (.pair (.row 10140 3770 4550 6240) (.row 10150 2030 10500 11830))
        (.pair (.row 10192 3164 5460 5936) (.row 10248 3822 6344 9434)))))

private def mixedCycle3Stage3Table : Rows :=
  (.pair (.pair (.pair (.pair mixedCycle3Stage3Block0 mixedCycle3Stage3Block1)
        (.pair mixedCycle3Stage3Block2 mixedCycle3Stage3Block3))
      (.pair (.pair mixedCycle3Stage3Block4 mixedCycle3Stage3Block5)
        (.pair mixedCycle3Stage3Block6
          (.pair mixedCycle3Stage3Block7 mixedCycle3Stage3Block8))))
    (.pair (.pair (.pair mixedCycle3Stage3Block9 mixedCycle3Stage3Block10)
        (.pair mixedCycle3Stage3Block11 mixedCycle3Stage3Block12))
      (.pair (.pair mixedCycle3Stage3Block13 mixedCycle3Stage3Block14)
        (.pair mixedCycle3Stage3Block15
          (.pair mixedCycle3Stage3Block16 mixedCycle3Stage3Block17)))))

private theorem mixedCycle3Stage1_ok :
    mixedCycle3Stage1Table.check mixedCycle3Stage3Table.mask 36992 420 = true := by
  decide +kernel

private theorem mixedCycle3Stage2_ok :
    mixedCycle3Stage2Table.check mixedCycle3Stage1Table.mask 20400 3360 = true := by
  decide +kernel

private theorem mixedCycle3Stage3_ok :
    mixedCycle3Stage3Table.check mixedCycle3Stage2Table.mask 10248 840 = true := by
  decide +kernel

def mixedPeriodThree : Finset ℕ := TableSet mixedCycle3Stage3Table 10248

/-- The initial set lies in the interval through 10,248 and returns after 3 rounds. -/
theorem mixed_period_3_return :
    mixedPeriodThree.Nonempty ∧ (∀ x ∈ mixedPeriodThree, 0 < x ∧ x ≤ 10248) ∧
      ∀ x ∈ mixedPeriodThree, Layer mixedPeriodThree 3 (295090346557440000000*x) := by
  have h₀ := ordinary_layer_zero mixedCycle3Stage3_ok
  have h₁ : InOrdinaryLayer mixedPeriodThree 1 420 mixedCycle3Stage1Table.mask :=
    h₀.advance (by decide +kernel) mixedCycle3Stage1_ok
  have h₂ : InOrdinaryLayer mixedPeriodThree 2 592704000 mixedCycle3Stage2Table.mask :=
    h₁.advance (by decide +kernel) mixedCycle3Stage2_ok
  have h₃ : InOrdinaryLayer mixedPeriodThree 3 295090346557440000000 mixedCycle3Stage3Table.mask :=
    h₂.advance (by decide +kernel) mixedCycle3Stage3_ok
  exact ordinary_layer_returns mixedCycle3Stage3_ok (q := 476) (by decide +kernel) h₃


#print axioms isArea_iff_heron
#print axioms no_two_orientations
#print axioms no_three_element_seed
#print axioms two_element_extinction
#print axioms no_two_element_cycle
#print axioms Layer.realise
#print axioms infinite_of_integer_cycle
#print axioms infinite_of_replication
#print axioms scaling_seed_840
#print axioms heronBeanstalk_20400_infinite
#print axioms mathoverflow_515749_disproved
#print axioms not_all_finite
#print axioms heronBeanstalk_3649_infinite
#print axioms infinite_for_all_ge_3649
#print axioms RationalCycle.integral
#print axioms infinite_of_rational_cycle
#print axioms no_rational_two_cycle
#print axioms no_rational_three_seed
#print axioms scalene_subset
#print axioms scalene_seed_1680
#print axioms scalene_29750_infinite

#print axioms scalene_7897_infinite
#print axioms scalene_infinite_for_all_ge_7897
#print axioms recordedLowerBound_mem
#print axioms jump_pattern_26
#print axioms jump_pattern_52
#print axioms eighth_power_jump
#print axioms recorded_eighth_power_sources
#print axioms record_25_mem
#print axioms record_26_mem
#print axioms record_52_mem
#print axioms record_70_mem
#print axioms record_73_mem
#print axioms record_148_mem
#print axioms record_170_mem
#print axioms record_174_mem
#print axioms record_185_mem
#print axioms record_195_mem
#print axioms record_200_mem
#print axioms ScaleneLayer.layer
#print axioms scalene_period_2_return
#print axioms scalene_period_3_return
#print axioms mixed_period_2_return
#print axioms mixed_period_3_return

end M6Mo515749Codex
