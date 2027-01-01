import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic.NormNum.Prime

/-!
# A counterexample to OEIS A388277

Antti Karttunen's conjecture of 30 November 2026, https://oeis.org/A388277.
The proof evaluates two multiplicative functions on the prime powers of twice
the witness. The only arithmetic after that is reduction of the fraction.
-/

namespace N1P4

/-- The numerator of the sum of positive divisors of n divided by n,
after cancellation of the common factor. Only positive n are needed here. -/
def reducedNumerator (n : ℕ) : ℕ :=
  let s := n.divisors.sum (fun d => d)
  s / Nat.gcd s n

/-- A388277 consists of odd k for which the number of divisors of 2k
is at least the reduced numerator of its abundancy index. -/
def InA388277 (k : ℕ) : Prop :=
  k % 2 = 1 ∧ reducedNumerator (2 * k) ≤ (2 * k).divisors.card

/-- The odd integer used to disprove divisibility by three. -/
def witness : ℕ := 13251004376149173877215157354043875

open ArithmeticFunction

/-- A certificate that the sum and the count of the divisors of n are s and t. -/
private def Values (n s t : ℕ) : Prop :=
  sigma 1 n = s ∧ sigma 0 n = t

private theorem primePower {p : ℕ} (hp : p.Prime) (e : ℕ) :
    Values (p ^ e) ((p ^ (e + 1) - 1) / (p - 1)) (e + 1) :=
  ⟨(sigma_one_apply_prime_pow hp).trans (Nat.geomSum_eq hp.two_le (e + 1)),
    sigma_zero_apply_prime_pow hp⟩

private theorem combine {m n s t u v : ℕ} (a : Values m s t) (b : Values n u v)
    (h : Nat.gcd m n = 1) : Values (m * n) (s * u) (t * v) := by
  unfold Values
  rw [isMultiplicative_sigma.map_mul_of_coprime h, isMultiplicative_sigma.map_mul_of_coprime h,
    a.1, a.2, b.1, b.2]
  exact ⟨rfl, rfl⟩

private theorem evaluation :
    Values (2 * witness) 82345899490555513538124633282048000 580608 := by
  have v1 := primePower Nat.prime_two 1
  have v2 := combine v1 (primePower (p := 5) (by norm_num) 3) (by decide)
  have v3 := combine v2 (primePower (p := 7) (by norm_num) 6) (by decide)
  have v4 := combine v3 (primePower (p := 11) (by norm_num) 2) (by decide)
  have v5 := combine v4 (primePower (p := 13) (by norm_num) 3) (by decide)
  have v6 := combine v5 (primePower (p := 17) (by norm_num) 2) (by decide)
  have v7 := combine v6 (primePower (p := 19) (by norm_num) 1) (by decide)
  have v8 := combine v7 (primePower (p := 29) (by norm_num) 2) (by decide)
  have v9 := combine v8 (primePower (p := 67) (by norm_num) 1) (by decide)
  have v10 := combine v9 (primePower (p := 109) (by norm_num) 1) (by decide)
  have v11 := combine v10 (primePower (p := 263) (by norm_num) 2) (by decide)
  have v12 := combine v11 (primePower (p := 307) (by norm_num) 1) (by decide)
  have v13 := combine v12 (primePower (p := 4733) (by norm_num) 1) (by decide)
  exact v13

private theorem reduceValues {n s t : ℕ} (h : Values n s t) :
    reducedNumerator n = s / Nat.gcd s n ∧ n.divisors.card = t := by
  unfold reducedNumerator
  rw [← sigma_one_apply, ← sigma_zero_apply, h.1, h.2]
  exact ⟨rfl, rfl⟩

/-- Exact numerator and divisor count at twice the witness. -/
theorem counts :
    reducedNumerator (2 * witness) = 165888 ∧ (2 * witness).divisors.card = 580608 :=
  reduceValues evaluation

/-- The witness belongs to A388277 but is not divisible by 3. -/
theorem counterexample : InA388277 witness ∧ ¬ 3 ∣ witness := by
  refine ⟨⟨by decide, ?_⟩, by decide⟩
  exact counts.1.le.trans ((by decide : 165888 ≤ 580608).trans counts.2.ge)

/-- Karttunen's claim that all terms of A388277 are multiples of 3 is false. -/
theorem conjecture_false : ¬ (∀ k : ℕ, InA388277 k → 3 ∣ k) :=
  fun h => counterexample.2 (h witness counterexample.1)

#print axioms counts
#print axioms counterexample
#print axioms conjecture_false

end N1P4
