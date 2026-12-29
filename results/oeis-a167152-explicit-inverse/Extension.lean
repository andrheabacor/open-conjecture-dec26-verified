
import Dec26Conjectures.D30X4
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

/-! Supplement to OEIS A167152(4). The indices found by all_indices
have no natural density. We count half-open prefixes, ignoring index zero. -/

namespace D30X4.Density
open scoped Classical

/-- Number of positive indices below n for which the output ends in nine. -/
noncomputable def count (b : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => count b n + if 0 < n ∧ b n % 10 = 9 then 1 else 0

/-- Natural density expressed by sublinear error from a real slope. -/
def HasDensity (b : ℕ → ℕ) : Prop :=
  ∃ r : ℝ, ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    |(count b n : ℝ) - r*n| ≤ ε*n

private theorem rule (x : ℕ) (h : 10 ≤ x) :
    rank x = (rank (cut x) + (x-9))/2 := by
  rw [← fastRank_eq, fastRank, dite_eq_right (by omega), fastRank_eq]

private theorem local_test {b : ℕ → ℕ} (hb : IsLexEarliest b)
    (x i : ℕ) (hx : 11 ≤ x)
    (h₀ : cut (x-1) = i) (h₁ : cut x = i) (h₂ : cut (x+1) = i)
    (hv : leastDS i < x) :
    (0 < x ∧ b x % 10 = 9) ↔ ((rank i + x)%2 = 1 ∨ x%10 = 8) := by
  have nines : (∃ m k : ℕ, 0 < m ∧ 0 < k ∧ b x = m * 10^k-1) ↔ b x%10 = 9 := by
    constructor
    · rintro ⟨m,k,hm,hk,e⟩
      obtain ⟨d,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
      rw [e, Nat.pow_succ, ← Nat.mul_assoc]
      have : 0 < m*10^d := Nat.mul_pos hm (Nat.pow_pos (by decide))
      omega
    · intro h
      exact ⟨b x/10+1,1,by omega,by decide,by rw [pow_one]; omega⟩
  have nr : ¬ reserved (x+1) := by
    unfold reserved
    rw [h₂]
    rintro ⟨_,e⟩
    omega
  rw [← nines, all_indices hb x (by omega)]
  simp only [nr, not_false_eq_true, and_true, jump, rule (x-1) (by omega),
    rule x (by omega), h₀,h₁]
  omega




private theorem ten {b : ℕ → ℕ} {x r : ℕ} (hx : x%10 = 0)
    (h : ∀ y, x ≤ y → y < x+10 →
      ((0 < y ∧ b y % 10 = 9) ↔ ((r + y)%2 = 1 ∨ y%10 = 8))) :
    count b (x+10) = count b x + (if r%2 = 0 then 6 else 5) := by
  have step (j : ℕ) (hj : j < 10) :
      count b (x+(j+1)) = count b (x+j) +
        (if (r%2+j)%2 = 1 ∨ j = 8 then 1 else 0) := by
    rw [← Nat.add_assoc, count]
    have t := h (x+j) (by omega) (by omega)
    have p : (0 < x+j ∧ b (x+j) % 10 = 9) ↔ ((r%2+j)%2 = 1 ∨ j = 8) := by
      rw [t]
      omega
    simp only [p]
  rw [step 9 (by decide),
      step 8 (by decide),
      step 7 (by decide),
      step 6 (by decide),
      step 5 (by decide),
      step 4 (by decide),
      step 3 (by decide),
      step 2 (by decide),
      step 1 (by decide),
      step 0 (by decide)]
  rcases show r%2 = 0 ∨ r%2 = 1 by omega with e | e <;> simp [e]

private theorem many {b : ℕ → ℕ} {s r : ℕ} (hs : s%10 = 0) (m : ℕ)
    (h : ∀ y, s ≤ y → y < s+10*m →
      ((0 < y ∧ b y % 10 = 9) ↔ ((r + y)%2 = 1 ∨ y%10 = 8))) :
    count b (s+10*m) = count b s + (if r%2 = 0 then 6 else 5)*m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h₁ := ih (fun y lo hi => h y lo (by omega))
    have h₂ := ten (b := b) (r := r) (x := s+10*m) (by omega)
      (fun y lo hi => h y (by omega) (by omega))
    rw [show s+10*(m+1) = s+10*m+10 by omega, h₂, h₁, Nat.mul_succ]
    omega


private theorem band {b : ℕ → ℕ} (hb : IsLexEarliest b)
    (e j s : ℕ) (hj : j < 9) (hs : s = (j+1)*10^(e+2)) (hd : s%10 = 0) :
    count b (s+10*10^e) = count b s +
      (if rank (9*(e+2)+j)%2 = 0 then 6 else 5)*10^e := by
  have pos : 0 < 10^e := Nat.pow_pos (by decide)
  have exp : 10^(e+2) = 100*10^e := by
    rw [Nat.pow_add, Nat.mul_comm]
  have lo : 10^(e+2) ≤ s := by rw [hs,Nat.succ_mul]; omega
  have val := least_digits (9*(e+2)+j)
  rw [show (9*(e+2)+j)%9 = j by omega, show (9*(e+2)+j)/9 = e+2 by omega, ← hs] at val
  apply many hd
  intro x hx ht
  have op (y : ℕ) (l : s ≤ y+1) (u : y ≤ x+1) :
      cut y = 9*(e+2)+j := by
    apply cut_digits y (e+2) j (y+1-s) hj (by omega)
    rw [← hs]
    omega
  exact local_test hb x _ (by omega) (op _ (by omega) (by omega))
    (op _ (by omega) (by omega)) (op _ (by omega) (by omega)) (by omega)

/-- At arbitrarily large scales m, the two intervals from 100m to 110m
and 300m to 310m, right endpoints excluded, have exactly 5m and 6m
selected indices in some order. -/
theorem bands {b : ℕ → ℕ} (hb : IsLexEarliest b) (N : ℕ) :
    ∃ m : ℕ, N < m ∧
      ((count b (110*m) = count b (100*m)+5*m ∧
        count b (310*m) = count b (300*m)+6*m) ∨
       (count b (110*m) = count b (100*m)+6*m ∧
        count b (310*m) = count b (300*m)+5*m)) := by
  let e := 10*N+8
  refine ⟨10^e, ?_, ?_⟩
  · have : e < 10^e := Nat.lt_pow_self (by decide)
    unfold e at *
    omega
  have ex : 10^(e+2) = 100*10^e := by rw [Nat.pow_add, Nat.mul_comm]
  have h₀ := band hb e 0 (100*10^e) (by decide) (by rw [ex]; omega) (by omega)
  have h₂ := band hb e 2 (300*10^e) (by decide) (by rw [ex]; omega) (by omega)
  let i := 9*(e+2)
  have hi : 10 ≤ i := by unfold i; omega
  have mod : i%10 = 0 := by unfold i e; omega
  have same : cut (i+2) = cut i := by
    conv_lhs => rw [cut]
    conv_rhs => rw [cut]
    rw [ite_eq_right (by omega), ite_eq_right (by omega),
      show (i+2-9)/10 = (i-9)/10 by omega]
  have adj : rank (i+2) = rank i + 1 := by
    rw [rule _ (by omega), rule i hi, same]
    omega
  change count b _ = _ + (if rank i % 2 = 0 then 6 else 5)*10^e at h₀
  rw [adj] at h₂
  rcases show rank i%2 = 0 ∨ rank i%2 = 1 by omega with H|H
  · rw [ite_eq_left H] at h₀
    rw [ite_eq_right (by omega)] at h₂
    right
    rw [show 110*10^e = 100*10^e+10*10^e by omega,
      show 310*10^e = 300*10^e+10*10^e by omega]
    exact ⟨h₀,h₂⟩
  · rw [ite_eq_right (by omega)] at h₀
    rw [ite_eq_left (by omega)] at h₂
    left
    rw [show 110*10^e = 100*10^e+10*10^e by omega,
      show 310*10^e = 300*10^e+10*10^e by omega]
    exact ⟨h₀,h₂⟩


/-- The set of positive indices n such that b(n) ends in nine has no
natural density. This concerns the index set, not the image of b. -/
theorem no_density {b : ℕ → ℕ} (hb : IsLexEarliest b) : ¬ HasDensity b := by
  rintro ⟨r,hr⟩
  obtain ⟨N,h⟩ := hr (1/1000) (by norm_num)
  obtain ⟨m,hm,g⟩ := bands hb N
  have a₀ := abs_le.mp (h (100*m) (by omega))
  have a₁ := abs_le.mp (h (110*m) (by omega))
  have b₀ := abs_le.mp (h (300*m) (by omega))
  have b₁ := abs_le.mp (h (310*m) (by omega))
  have pos : 0 < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  rcases g with ⟨u,v⟩|⟨u,v⟩ <;>
    rw [u] at a₁ <;> rw [v] at b₁ <;>
    push_cast at a₀ a₁ b₀ b₁ <;> linarith

#print axioms bands
#print axioms no_density

end D30X4.Density

