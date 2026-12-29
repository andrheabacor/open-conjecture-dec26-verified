import Dec26Conjectures.D30X3
import Mathlib.RingTheory.PowerSeries.Basic

/-!
# A cubic for the integer-polynomial diagonal in D30X3

The series variable is PowerSeries.X. The parameter is Polynomial.X.
The argument works by formal coefficient induction and uses no root choices.
-/
namespace D30X3.Series
noncomputable section
open PowerSeries

/-- Series in z with coefficients that are integer polynomials in the parameter. -/
abbrev S := PowerSeries (Polynomial ℤ)

/-- Ordinary generating function of gap d in the triangle. In particular G 0 sums
the diagonal polynomials, starting with their constant initial element. -/
def G (d : ℕ) : S := mk fun i => row i d

/-- The variable parameter, viewed as a constant series. -/
def Q : S := C Polynomial.X

/-- The series variable. -/
def z : S := X

/-- Replace gap zero by its homogeneous boundary value, leaving positive gaps alone. -/
def T : ℕ → S
  | 0 => G 0 - z * G 1
  | d+1 => G (d+1)

private theorem diag : G 0 = 1 + z * (Q * G 0 + G 1) := by
  apply PowerSeries.ext
  intro n
  cases n with
  | zero => simp only [G, z, coeff_mk, initial, map_add, coeff_zero_one, coeff_zero_X_mul, add_zero]
  | succ n =>
    simp only [G, z, Q, map_add, coeff_one, Nat.succ_ne_zero, ite_false, zero_add,
      coeff_succ_X_mul, coeff_C_mul, coeff_mk, diagonal]

private theorem jump (d : ℕ) :
    G (d+1) = G d + z * ((if d = 0 then 1 else 2) * G (d+1) + G (d+2) -
      z^2 * G (d+3)) := by
  apply PowerSeries.ext
  intro n
  cases n with
  | zero => simp only [G, z, coeff_mk, initial, map_add, coeff_zero_X_mul, add_zero]
  | succ n =>
    simp only [G, z, map_add, coeff_succ_X_mul, map_sub, coeff_X_pow_mul', coeff_mk,
      off_diagonal]
    by_cases h : d = 0 <;> simp [h, coeff_mk] <;> ring

private theorem homogeneous (d : ℕ) :
    T (d+1) = T d + z * (2*T (d+1) + T (d+2) - z^2*T (d+3)) := by
  have h := jump d
  cases d with
  | zero =>
    simp only [T, ite_true, one_mul] at *
    calc
      G 1 = _ := h
      _ = _ := by ring
  | succ d =>
    simp only [Nat.succ_ne_zero, ite_false] at h
    exact h

/-- A difference testing whether adjacent gap series have the same ratio. -/
private def diff (d : ℕ) : S := T (d+1)*T 0 - T d*T 1

private theorem diff_step (d : ℕ) :
    diff (d+1) = diff d + z * (2*diff (d+1) + diff (d+2) - z^2*diff (d+3)) := by
  unfold diff
  calc
    _ = (T (d+1) + z * (2*T (d+2) + T (d+3) - z^2*T (d+4))) * T 0 -
        (T d + z * (2*T (d+1) + T (d+2) - z^2*T (d+3))) * T 1 :=
      congrArg₂ (· - ·) (congrArg (· * T 0) (homogeneous (d+1)))
        (congrArg (· * T 1) (homogeneous d))
    _ = _ := by ring

private theorem vanish (n : ℕ) : ∀ d, coeff n (diff d) = 0 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro d
    induction d with
    | zero => simp [diff, mul_comm]
    | succ d hd =>
      rw [diff_step, map_add, hd, zero_add]
      cases n with
      | zero => exact coeff_zero_X_mul _
      | succ n =>
        rw [z, coeff_succ_X_mul, map_sub, map_add, coeff_X_pow_mul']
        simp [ih n (by omega), ih (n-2) (by omega)]

/-- All modified gap series form a geometric progression, without dividing series. -/
theorem geometric (d : ℕ) : T (d+1)*T 0 = T d*T 1 := by
  apply sub_eq_zero.mp
  change diff d = 0
  apply PowerSeries.ext
  intro n
  rw [vanish, map_zero]

private theorem cubic_aux :
    z*(T 0)^3 = (1-2*z)*(z*T 1)*(T 0)^2 - (z*T 1)^2*T 0 + z*(z*T 1)^3 := by
  have h2 : T 2 * T 0 = T 1 * T 1 := geometric 1
  have h3 : T 3 * T 0 = T 2 * T 1 := geometric 2
  have h : T 1 = T 0 + z * (2*T 1 + T 2 - z^2*T 3) := homogeneous 0
  calc
    _ = z*(T 0)^3 + z*(T 0)^2*(T 1 - (T 0 + z * (2*T 1 + T 2 - z^2*T 3)))
        + (z^2*T 0 - z^4*T 1) * (T 2*T 0 - T 1*T 1)
        - z^4*T 0 * (T 3*T 0 - T 2*T 1) := by
      rw [← h, h3, h2]
      ring
    _ = _ := by ring

/-- The ordinary generating function F of the diagonal polynomials satisfies a cubic
over the integers in the series variable z and the parameter Q. -/
theorem diagonal_cubic :
    let F := G 0
    let A := 1 + z * Q * F
    let B := F - A
    z*A^3 = (1-2*z)*B*A^2 - B^2*A + z*B^3 := by
  have ha : T 0 = 1 + z * Q * G 0 := by
    calc
      T 0 = (1 + z * (Q * G 0 + G 1)) - z * G 1 := congrArg (· - z * G 1) diag
      _ = _ := by ring
  have hb : G 0 - T 0 = z * T 1 := by rw [T, T, sub_sub_cancel]
  dsimp only
  rw [← ha, hb]
  exact cubic_aux

end
end D30X3.Series

#print axioms D30X3.Series.geometric
#print axioms D30X3.Series.diagonal_cubic
