import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
A fixed-row refinement for https://oeis.org/A261133 and https://oeis.org/A049828.
The limiting ratio was already proved by Robert Leshner, open-math-agents PR 52013.
Here every winning index lies in a band of uniformly bounded width.
-/
namespace D30X13Row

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


/-- Conversely the square of the deficit is at most four times the absolute
quadratic form, expressed with a doubled threshold to avoid rounding. -/
theorem converse (a b : ℕ) (h : b ≤ a) (m : ℕ)
    (hl : 2*a^2 ≤ 2*(a*b+b^2)+m) (hu : 2*(a*b+b^2) ≤ 2*a^2+m) :
    (a - score a b)^2 ≤ 2*m := by
  induction b using Nat.strong_induction_on generalizing a with
  | ind b ih =>
    by_cases hb : 2*b ≤ a
    · have h1 := Nat.mul_le_mul_left a hb
      have h2 := Nat.pow_le_pow_left hb 2
      have h3 := Nat.pow_le_pow_left (Nat.sub_le a (score a b)) 2
      nlinarith
    have hp : b ≠ 0 := by omega
    have he : a = b + a % b := by
      rw [Nat.mod_eq_sub_mod h, Nat.mod_eq_of_lt (by omega : a-b < b)]
      omega
    have hr := Nat.mod_lt a (Nat.pos_of_ne_zero hp)
    have h1 := congrArg (fun z : ℕ => z^2) he
    have h2 := congrArg (fun z : ℕ => z*b) he
    have hi := ih (a%b) hr b hr.le (by nlinarith) (by nlinarith)
    rw [score, dite_eq_right hp, show a - (a%b + score b (a%b)) = b - score b (a%b) by omega]
    exact hi

private theorem trial (a : ℕ) (ha : 0 < a) :
    ∃ b : ℕ, 0 < b ∧ b ≤ a ∧ (a - score a b)^2 ≤ 6*a := by
  have hx : ∃ b : ℕ, a^2 ≤ a*b+b^2 := ⟨a,by nlinarith⟩
  let k := Nat.find hx
  have hik : a^2 ≤ a*k+k^2 := Nat.find_spec hx
  have hka : k ≤ a := Nat.find_min' hx (by nlinarith)
  have hk : 0 < k := by
    by_contra! h0
    rw [show k = 0 by omega] at hik
    nlinarith
  let j := k-1
  have hj : j+1=k := by unfold j; omega
  have hjk : j < k := by omega
  have hlo : ¬ a^2 ≤ a*j+j^2 := Nat.find_min hx hjk
  by_cases hz : 2*(a*k+k^2) ≤ 2*a^2 + 3*a
  · refine ⟨k,hk,hka,?_⟩
    have := converse a k hka (3*a) (by omega) hz
    omega
  · have hpos : 0 < j := by
      by_contra! hh
      rw [show k = 1 by omega] at hz
      nlinarith
    refine ⟨j,hpos,by omega,?_⟩
    have hf : 2*a^2 ≤ 2*(a*j+j^2)+3*a := by
      rw [← hj] at hz hka
      nlinarith
    have := converse a j (by omega) (3*a) hf (by omega)
    omega

/-- In each positive row, every index attaining its maximum, including the
largest one in A261133, lies in the band |a²−ab−b²| ≤ 30a. -/
theorem fixed_row (a b : ℕ) (hb : 0 < b) (h : b ≤ a)
    (win : ∀ k : ℕ, 0 < k → k ≤ a → score a k ≤ score a b) :
    (a - score a b)^2 ≤ 6*a ∧
    a^2 ≤ a*b+b^2+30*a ∧ a*b+b^2 ≤ a^2+30*a := by
  obtain ⟨k,hk,hka,hw⟩ := trial a (by omega)
  have hs := win k hk hka
  have hd := Nat.pow_le_pow_left (show a-score a b ≤ a-score a k by omega) 2
  have hi := (bounds a b h).2 (a-score a b) (by omega)
  omega

/-- Every maximising index is at distance strictly less than 19 from
a times the reciprocal golden ratio, uniformly in the row. -/
theorem bounded_error (a b : ℕ) (hb : 0 < b) (h : b ≤ a)
    (win : ∀ k : ℕ, 0 < k → k ≤ a → score a k ≤ score a b) :
    |(b : ℝ) - (Real.sqrt 5 - 1)/2 * a| < 19 := by
  obtain ⟨_,hl,hu⟩ := fixed_row a b hb h win
  have hl' : (a : ℝ)^2 ≤ a*b + (b : ℝ)^2 + 30*a := by exact_mod_cast hl
  have hu' : (a : ℝ)*b + (b : ℝ)^2 ≤ (a : ℝ)^2 + 30*a := by exact_mod_cast hu
  have ha : 0 < (a : ℝ) := by exact_mod_cast (show 0 < a by omega)
  have hp : 0 < (b : ℝ) := by exact_mod_cast hb
  let r := (Real.sqrt 5 - 1) / 2
  have he : r^2 + r = 1 := by
    unfold r
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5)]
  have hr : (3:ℝ)/5 ≤ r := by
    have hn : -(1:ℝ)/2 ≤ r := by unfold r; linarith [Real.sqrt_nonneg 5]
    nlinarith
  have hq : (8:ℝ)/5 * a ≤ (b:ℝ) + a + r*a := by
    nlinarith [mul_le_mul_of_nonneg_right hr ha.le]
  have ht := congrArg (fun z : ℝ => z * (a:ℝ)^2) he
  change |(b:ℝ) - r*a| < 19
  rw [abs_lt]
  constructor
  · by_contra! hh
    have hm := mul_le_mul_of_nonneg_right hh (show (0:ℝ) ≤ (b:ℝ)+a+r*a by linarith)
    linarith
  · by_contra! hh
    have hm := mul_le_mul_of_nonneg_right hh (show (0:ℝ) ≤ (b:ℝ)+a+r*a by linarith)
    linarith

#print axioms bounded_error
#print axioms bounds
#print axioms converse
#print axioms fixed_row
end D30X13Row
