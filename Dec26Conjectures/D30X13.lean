import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
Math.SE 2067831, thinkaboutit, https://math.stackexchange.com/questions/2067831.
The worked examples take the older term modulo the newer term.
The displayed recurrence reverses these operands, treated separately below.
-/
namespace D30X13

/-- Sum of the remainders after the two starting entries, stopping at zero. -/
def score (a b : ℕ) : ℕ :=
  if _h : b = 0 then 0 else a % b + score b (a % b)
termination_by b
decreasing_by exact Nat.mod_lt _ (Nat.pos_of_ne_zero _h)

/-- A score within d of its first entry forces the quadratic form to have magnitude at most 5d². -/
theorem bounds (a b : ℕ) (h : b ≤ a) :
    score a b ≤ a ∧ ∀ d : ℕ, a ≤ score a b + d →
      a^2 ≤ a*b + b^2 + 5*d^2 ∧ a*b + b^2 ≤ a^2 + 5*d^2 := by
  induction b using Nat.strong_induction_on generalizing a with
  | ind b ih =>
    by_cases hb : b = 0
    · subst b
      rw [score, dite_eq_left rfl]
      refine ⟨by omega, fun d hd => ?_⟩
      simp only [Nat.zero_add] at hd
      constructor <;> nlinarith [Nat.pow_le_pow_left hd 2]
    have bp : 0 < b := by omega
    have hr := Nat.mod_lt a bp
    obtain ⟨hs, hi⟩ := ih (a % b) hr b hr.le
    rw [score, dite_eq_right hb]
    by_cases he : a = b + a % b
    · refine ⟨by omega, fun d hd => ?_⟩
      obtain ⟨hl, hu⟩ := hi d (by omega)
      constructor <;> nlinarith [congrArg (fun z : ℕ => z^2) he, congrArg (fun z : ℕ => z*b) he]
    have hq : 2 ≤ a / b := by
      have h1 : 1 ≤ a / b := (Nat.le_div_iff_mul_le bp).2 (by simpa)
      have hm := Nat.mod_add_div a b
      by_contra! h2
      rw [show a / b = 1 by omega, Nat.mul_one] at hm
      omega
    have ha : 2*b + a % b ≤ a := by
      have := Nat.mul_le_mul_left b hq
      rw [Nat.mul_comm b 2] at this
      have := Nat.mod_add_div a b
      omega
    refine ⟨by omega, fun d hd => ?_⟩
    have hbd : b ≤ d := by omega
    have had : a ≤ d + 2*b := by omega
    constructor
    · nlinarith [Nat.mul_le_mul_right d had,
        Nat.mul_le_mul_left d hbd,
        Nat.pow_le_pow_left hbd 2, Nat.mul_le_mul_left a (show a ≤ d + 2*b by omega),
        Nat.mul_le_mul_right b had]
    · nlinarith [Nat.mul_le_mul_left a (show 2*b ≤ a by omega)]


private theorem step (x y : ℕ) (hy : y < x) :
    score (x+y) x = y + score x y := by
  rw [score, dite_eq_right (by omega : x ≠ 0), Nat.add_mod_left, Nat.mod_eq_of_lt hy]

/-- There is a pair with larger entry between t and 2t whose multiples have
deficit twice the multiplier. The proof constructs consecutive Fibonacci numbers. -/
theorem scaled_pair (t : ℕ) (ht : 0 < t) :
    ∃ f g : ℕ, t ≤ f ∧ f ≤ 2*t ∧ 0 < g ∧ g < f ∧
      ∀ k : ℕ, score (k*f) (k*g) + 2*k = k*f := by
  induction t with
  | zero => omega
  | succ t ih =>
    by_cases h : t = 0
    · subst t
      refine ⟨2, 1, by decide, by decide, by decide, by decide, fun k => ?_⟩
      by_cases hz : k = 0
      · subst k
        simp [score]
      rw [Nat.mul_one, score, dite_eq_right hz, Nat.mul_mod_right, score, dite_eq_left rfl]
      omega
    obtain ⟨f,g,hf,hm,hg,hgf,hk⟩ := ih (by omega)
    by_cases htf : t < f
    · exact ⟨f,g,by omega,by omega,hg,hgf,hk⟩
    refine ⟨f+g,f,by omega,by omega,by omega,by omega,fun k => ?_⟩
    by_cases hz : k = 0
    · subst k
      simp [score]
    rw [Nat.mul_add, step _ _ (Nat.mul_lt_mul_of_pos_left hgf (by omega : 0 < k))]
    have := hk k
    omega

/-- There is always a feasible score within 4t of the cap when c ≤ t². -/
theorem near_cap (c t : ℕ) (ht : 0 < t) (hc : c ≤ t^2) :
    ∃ a b : ℕ, b ≤ a ∧ a ≤ c ∧ c ≤ score a b + 4*t := by
  obtain ⟨f,g,hf,hm,_,hgf,hk⟩ := scaled_pair t ht
  have hp : 0 < f := by omega
  have hq : c / f ≤ t := by
    by_contra! hn
    have := Nat.mul_lt_mul_of_pos_right hn hp
    have := Nat.div_mul_le_self c f
    nlinarith
  have hrem := Nat.mod_lt c hp
  have he := Nat.mod_add_div c f
  rw [Nat.mul_comm f] at he
  refine ⟨c / f * f, c / f * g, Nat.mul_le_mul_left _ hgf.le, by omega, ?_⟩
  have := hk (c / f)
  omega

/-- The candidate region is an interval of first entries and a quadratic band
for the second entry. It can be tested without performing Euclid's algorithm. -/
def candidate (c t a b : ℕ) : Prop :=
  b ≤ a ∧ a ≤ c ∧ c ≤ a + 4*t ∧
  a^2 ≤ a*b + b^2 + 80*t^2 ∧ a*b + b^2 ≤ a^2 + 80*t^2

private theorem keep (c t a b : ℕ) (hb : b ≤ a) (ha : a ≤ c)
    (hs : c ≤ score a b + 4*t) : candidate c t a b := by
  obtain ⟨h, hh⟩ := bounds a b hb
  have hz := hh (4*t) (by omega)
  rw [show 5*(4*t)^2 = 80*t^2 by ring] at hz
  exact ⟨hb,ha,by omega,hz⟩

/-- Maximising on the candidate region gives exactly the global maximisers,
including every tie. Take t to be the ceiling of the square root, at least one. -/
theorem search_exact (c t a b : ℕ) (ht : 0 < t) (hc : c ≤ t^2) :
    (b ≤ a ∧ a ≤ c ∧ ∀ x y : ℕ, y ≤ x → x ≤ c → score x y ≤ score a b) ↔
    (candidate c t a b ∧ ∀ x y : ℕ, candidate c t x y → score x y ≤ score a b) := by
  obtain ⟨u,v,hv,hu,hw⟩ := near_cap c t ht hc
  constructor
  · rintro ⟨hb,ha,hm⟩
    have := hm u v hv hu
    exact ⟨keep c t a b hb ha (by omega), fun x y h => hm x y h.1 h.2.1⟩
  · rintro ⟨h,hm⟩
    refine ⟨h.1,h.2.1, fun x y hy hx => ?_⟩
    have := hm u v (keep c t u v hv hu hw)
    by_cases hs : c ≤ score x y + 4*t
    · exact hm x y (keep c t x y hy hx hs)
    omega

/-- At most 481 consecutive integer slots per row for t ≥ 9, when
t is the ceiling square root. The same bound holds for smaller t. -/
theorem row_width (c t a b z : ℕ) (hc : c ≤ t^2) (hl : t^2 ≤ c + 2*t)
    (hb : candidate c t a b) (hz : candidate c t a z) : z ≤ b + 480 := by
  obtain ⟨_,ha,hw,hb1,hb2⟩ := hb
  obtain ⟨hz0,_,_,hz1,hz2⟩ := hz
  by_cases ht : t < 9
  · have := Nat.pow_le_pow_left (show t ≤ 8 by omega) 2
    omega
  have h3 : t^2 ≤ 3*a := by nlinarith
  by_contra! h
  have hp : 0 < a := by omega
  have hh := Nat.mul_lt_mul_of_pos_left h hp
  have hs := Nat.pow_le_pow_left (show b ≤ z by omega) 2
  nlinarith

/-- Sum for the printed order of operands. For b < a the first remainder
is b and the next is zero. At a = b the first remainder is already zero. -/
def printed (a b : ℕ) : ℕ := if a = 0 then 0 else b % a

/-- The closed form satisfies the printed recurrence on every allowed start. -/
theorem printed_recurrence (a b : ℕ) (h : b ≤ a) :
    printed a b = if a = 0 then 0 else b % a + printed b (b % a) := by
  rcases h.eq_or_lt with he | hl
  · subst b
    simp [printed]
  · have ha : a ≠ 0 := by omega
    simp [printed, ha, Nat.mod_eq_of_lt hl]

/-- For the printed recurrence the best sum is c minus one, truncated at zero. -/
theorem printed_best (c : ℕ) :
    printed c (c-1) = c-1 ∧ ∀ a b : ℕ, b ≤ a → a ≤ c → printed a b ≤ c-1 := by
  constructor
  · unfold printed
    split
    · omega
    · exact Nat.mod_eq_of_lt (by omega)
  · intro a b _ ha
    unfold printed
    split
    · omega
    · have := Nat.mod_lt b (by omega : 0 < a)
      omega

#print axioms bounds
#print axioms scaled_pair
#print axioms near_cap
#print axioms search_exact
#print axioms row_width
#print axioms printed_recurrence
#print axioms printed_best
end D30X13
