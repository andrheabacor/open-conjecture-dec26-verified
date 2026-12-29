import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Tactic.Ring

/-!
# MathOverflow 479037, the length 3m question

For the second question of https://mathoverflow.net/questions/479037, the diagonal
comes from a scalar integer-polynomial triangle. The cancellation in `bridge` removes
all intermediate columns. The first question (length 2m) is not claimed here.
-/

namespace D30X3

open Polynomial
noncomputable section

/-- The scaled cell at offset d from column i+1 after pass i, computed symbolically
with indeterminate X. Its interpretation in the in-place algorithm is proved below. -/
def cell : ℕ → ℕ → ℤ[X]
  | 0, _ => 1
  | i+1, 0 => X * cell i 0 + cell i 2
  | i+1, d+1 => cell (i+1) d + cell i (d+2+(d+2)%3)
termination_by i d => (i,d)

/-- The triangular table in gap coordinates. Entry (i,d) has row i and column i+d.
The diagonal uses the first cell of a pass, then we retain every third cell. -/
def row (i : ℕ) : ℕ → ℤ[X]
  | 0 => cell i 0
  | r+1 => cell i (3*r+2)

/-- A symmetric table of integer polynomials, with the smaller index as the row. -/
def R (n k : ℕ) : ℤ[X] := row (min n k) (max n k - min n k)

/-- The boundary row is constant. -/
theorem initial (d : ℕ) : row 0 d = 1 := by
  cases d <;> simp [row, cell]

/-- The new diagonal uses just the preceding diagonal and its neighbour. -/
theorem diagonal (i : ℕ) : row (i+1) 0 = X * row i 0 + row i 1 := by
  rw [row, cell, row, row]

private theorem step₀ (i r : ℕ) :
    cell (i+1) (3*r+3) = cell (i+1) (3*r+2) + cell i (3*r+5) := by
  rw [cell]
  congr 2
  omega

private theorem step₁ (i r : ℕ) :
    cell (i+1) (3*r+1) = cell (i+1) (3*r) + cell i (3*r+4) := by
  rw [cell]
  congr 2
  omega

private theorem step₂ (i r : ℕ) :
    cell (i+1) (3*r+2) = cell (i+1) (3*r+1) + cell i (3*r+3) := by
  rw [cell]
  congr 2
  omega

private theorem bridge (i r : ℕ) :
    cell i (3*r+4) + cell i (3*r+3) =
    row i (r+1) + row i (r+2) -
      (if 2 ≤ i then row (i-2) (r+3) else 0) := by
  rw [row, row, show 3*(r+1)+2 = 3*r+5 by omega]
  cases i with
  | zero => simp [cell]
  | succ i =>
    have h := step₂ i (r+1)
    rw [show 3*(r+1)+2 = 3*r+5 by omega, show 3*(r+1)+1 = 3*r+4 by omega,
        show 3*(r+1)+3 = 3*r+6 by omega] at h
    rw [h, step₀ i r]
    cases i with
    | zero =>
      simp only [show ¬ 2 ≤ 1 by omega, ite_false, cell.eq_1]
      ring
    | succ i =>
      have h' := step₀ i (r+1)
      rw [show 3*(r+1)+3 = 3*r+6 by omega, show 3*(r+1)+2 = 3*r+5 by omega,
          show 3*(r+1)+5 = 3*r+8 by omega] at h'
      rw [h', ite_eq_left (by omega), show i+1+1-2 = i by omega, row, show 3*(r+2)+2 = 3*r+8 by omega]
      ring

/-- A closed recurrence using only table entries. In row i+1 and gap r+1, the
coefficient of the preceding row at the same gap is 1 next to the diagonal and
2 farther out. The subtraction starts in row 3. -/
theorem off_diagonal (i r : ℕ) :
    row (i+1) (r+1) =
    row (i+1) r + (if r = 0 then 1 else 2 : ℤ[X]) * row i (r+1) + row i (r+2) -
      (if 2 ≤ i then row (i-2) (r+3) else 0) := by
  have h : cell (i+1) (3*r) = row (i+1) r + (if r = 0 then 0 else row i (r+1)) := by
    cases r with
    | zero => simp [row]
    | succ r =>
      simp only [Nat.succ_ne_zero, ite_false, row]
      rw [show 3*(r+1) = 3*r+3 by omega, step₀]
  rw [row, step₂, step₁, h, add_assoc, bridge]
  split <;> ring

variable {K : Type*} [Field K]

/-- One update of the length 3m algorithm. At step j the vector already contains
the new value at j-1 but still has the old value at j + ((j-i) mod 3). -/
def update (q : K) (i : ℕ) (v : ℕ → K) (j : ℕ) : ℕ → K :=
  Function.update v j (q⁻¹ * v (j + (j - i) % 3) + v (j - 1))

/-- Perform the first l updates of pass i, in order from i+1 to i+l. -/
def sweep (q : K) (i : ℕ) (v : ℕ → K) (l : ℕ) : ℕ → K :=
  (List.range' (i+1) l).foldl (update q i) v

/-- The working vector and the recorded outputs after the first p passes.
Indices start at 1. Pass i ends at 3m-2i, hence has 3m-3i updates. -/
def state (q : K) (m p : ℕ) : (ℕ → K) × (ℕ → K) :=
  (List.range' 1 p).foldl
    (fun s i =>
      let v := sweep q i s.1 (3*m - 3*i)
      (v, Function.update s.2 (i+1) (q ^ i * v (i+1))))
    (fun _ => 1, fun n => if n = 1 then 1 else 0)

/-- The requested length-m output after all m-1 passes. -/
def run (q : K) (m : ℕ) : ℕ → K := (state q m (m-1)).2

private theorem state_succ (q : K) (m p : ℕ) :
    state q m (p+1) =
      let v := sweep q (p+1) (state q m p).1 (3*m - 3*(p+1))
      (v, Function.update (state q m p).2 (p+2) (q^(p+1) * v (p+2))) := by
  simp only [state, List.range'_concat, List.foldl_append, List.foldl_cons,
    List.foldl_nil, one_mul, Nat.add_comm 1 p]

private theorem sweep_succ (q : K) (i : ℕ) (v : ℕ → K) (l : ℕ) :
    sweep q i v (l+1) = update q i (sweep q i v l) (i+1+l) := by
  simp only [sweep, List.range'_concat, List.foldl_append, List.foldl_cons,
    List.foldl_nil, one_mul]

private theorem unchanged (q : K) (i : ℕ) (v : ℕ → K) (l j : ℕ)
    (h : j ≤ i ∨ i+l < j) : sweep q i v l j = v j := by
  induction l with
  | zero => rfl
  | succ l ih =>
    rw [sweep_succ, update, Function.update_of_ne (by omega)]
    exact ih (by omega)

private theorem written (q : K) (i : ℕ) (v : ℕ → K) (l j : ℕ)
    (h : i < j) (hj : j ≤ i+l) :
    sweep q i v l j = q⁻¹ * v (j+(j-i)%3) + sweep q i v l (j-1) := by
  induction l with
  | zero => omega
  | succ l ih =>
    rw [sweep_succ, update, Function.update_of_ne (show j-1 ≠ i+1+l by omega)]
    by_cases he : j = i+1+l
    · subst j
      rw [Function.update_self, unchanged _ _ _ _ _ (by omega)]
    · rw [Function.update_of_ne he]
      exact ih (by omega)

/-- Every scaled cell inside the active window is the evaluation of its integer
polynomial. In particular, no entry beyond column 3m is needed for these cells. -/
theorem scaled (q : K) (hq : q ≠ 0) (m i d : ℕ) (hd : 3*i+d < 3*m) :
    q^i * (state q m i).1 (i+1+d) =
      eval₂RingHom (Int.castRingHom K) q (cell i d) := by
  let φ := eval₂RingHom (Int.castRingHom K) q
  have hx : φ X = q := eval₂_X _ _
  change _ = φ _
  induction i generalizing d with
  | zero =>
    rw [cell, map_one, pow_zero, one_mul]
    rfl
  | succ i hi =>
    rw [state_succ]
    let v := (state q m i).1
    let w := sweep q (i+1) v (3*m - 3*(i+1))
    change q^(i+1) * w (i+1+1+d) = φ _
    have eq (d : ℕ) (h : 3*(i+1)+d < 3*m) :
        q^(i+1) * w (i+1+1+d) =
          φ (cell i (d+1+(d+1)%3)) + q^(i+1) * w (i+1+d) := by
      have old : q^i * v (i+1+(d+1+(d+1)%3)) = φ (cell i (d+1+(d+1)%3)) :=
        hi _ (by omega)
      rw [← old]
      unfold w
      rw [written _ _ _ _ _ (by omega) (by omega), mul_add, ← mul_assoc,
          show q^(i+1) * q⁻¹ = q^i by rw [pow_succ, mul_assoc, mul_inv_cancel₀ hq, mul_one],
          show i+1+1+d-1 = i+1+d by omega,
          show i+1+1+d+(i+1+1+d-(i+1))%3 = i+1+(d+1+(d+1)%3) by omega]
    induction d with
    | zero =>
      rw [eq _ hd, cell.eq_2, map_add, map_mul, hx, add_comm]
      have left : w (i+1+0) = v (i+1) := unchanged _ _ _ _ _ (by omega)
      rw [left, pow_succ', mul_assoc]
      exact congrArg (· + φ (cell i 2)) (congrArg (q * ·) (hi 0 (by omega)))
    | succ d ih =>
      rw [eq _ hd, cell.eq_3, map_add, add_comm]
      rw [show i+1+(d+1) = i+1+1+d by omega, ih (by omega)]

private theorem recorded (q : K) (hq : q ≠ 0) (m p n : ℕ)
    (hp : p < m) (hn : 1 ≤ n) (hnp : n ≤ p+1) :
    (state q m p).2 n = eval₂RingHom (Int.castRingHom K) q (row (n-1) 0) := by
  induction p with
  | zero =>
    have : n = 1 := by omega
    subst n
    rw [show 1-1 = (0 : ℕ) by rfl, initial, map_one]
    rfl
  | succ p ih =>
    by_cases h : n = p+2
    · subst n
      rw [show p+2-1 = p+1 by omega, row, ← scaled q hq m (p+1) 0 (by omega),
          state_succ]
      exact Function.update_self _ _ _
    · rw [state_succ]
      simp only [Function.update_of_ne h]
      exact ih (by omega) (by omega)

/-- Yes to the second question of MO 479037. For every length m and every nonzero
field parameter q, the nth output of the mod-3 algorithm is R(n-1,n-1) evaluated at q. -/
theorem mod_three_diagonal (q : K) (hq : q ≠ 0) (m n : ℕ) (hn : 1 ≤ n) (hm : n ≤ m) :
    run q m n = eval₂ (Int.castRingHom K) q (R (n-1) (n-1)) := by
  rw [R, min_self, max_self, Nat.sub_self]
  exact recorded q hq m (m-1) n (by omega) hn (by omega)

end
end D30X3

#print axioms D30X3.initial
#print axioms D30X3.diagonal
#print axioms D30X3.off_diagonal
#print axioms D30X3.scaled
#print axioms D30X3.mod_three_diagonal
