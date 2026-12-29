import Dec26Conjectures.PmA2
import Mathlib.Tactic.NormNum
open Dec26.PmA2
/-- Concrete case with a negative shift, everything unfolded: colourings of [1,21], shifts -4 and 4. -/
example (χ : ℤ → Bool) : ∃ x₁ x₂ y₁ y₂ z : ℤ, (1 ≤ x₁ ∧ x₁ ≤ 21) ∧ (1 ≤ x₂ ∧ x₂ ≤ 21) ∧
    (1 ≤ y₁ ∧ y₁ ≤ 21) ∧ (1 ≤ y₂ ∧ y₂ ≤ 21) ∧ (1 ≤ z ∧ z ≤ 21) ∧ x₁ + x₂ - 4 = z ∧ y₁ + y₂ + 4 = z ∧
    χ x₁ = χ z ∧ χ x₂ = χ z ∧ χ y₁ = χ z ∧ χ y₂ = χ z := by
  obtain ⟨a, b, d, e, z, ha, hb, hd, he, hz, h1, h2, r⟩ :=
    (rado_common_sum 4 (-4) (by norm_num) (by norm_num) (by decide)).1 χ
  simp only [Set.mem_Icc] at ha hb hd he hz
  refine ⟨a, b, d, e, z, ?_, ?_, ?_, ?_, ?_, ?_, ?_, r⟩ <;> omega
/-- The same as colourings of the finite set only, so values outside [1,N] cannot matter. -/
example (k : ℕ) (c : ℤ) (N : ℕ) : Forces c k N ↔ ∀ f : Set.Icc (1:ℤ) N → Bool,
    ∃ x₁ x₂ y₁ y₂ z : Set.Icc (1:ℤ) N, (x₁:ℤ) + x₂ + c = z ∧ (y₁:ℤ) + y₂ + k = z ∧
      f x₁ = f z ∧ f x₂ = f z ∧ f y₁ = f z ∧ f y₂ = f z := by
  classical
  constructor
  · intro h f
    obtain ⟨a, b, d, e, z, ha, hb, hd, he, hz, h1, h2, h3, h4, h5, h6⟩ :=
      h (fun x => if hx : x ∈ Set.Icc (1:ℤ) N then f ⟨x, hx⟩ else false)
    simp only [dif_pos ha, dif_pos hb, dif_pos hd, dif_pos he, dif_pos hz] at h3 h4 h5 h6
    exact ⟨⟨a, ha⟩, ⟨b, hb⟩, ⟨d, hd⟩, ⟨e, he⟩, ⟨z, hz⟩, h1, h2, h3, h4, h5, h6⟩
  · intro h χ
    obtain ⟨a, b, d, e, z, h1, h2, h3, h4, h5, h6⟩ := h (fun x => χ x)
    exact ⟨a, b, d, e, z, a.2, b.2, d.2, e.2, z.2, h1, h2, h3, h4, h5, h6⟩
/-- 4k+4 numbers are not enough at the smallest shift. -/
example (k : ℕ) : ¬ Forces (-(k:ℤ)) k (4*k+4) := fun h => by
  have := (rado_common_sum k (-k) le_rfl (by omega) ⟨k, by ring⟩).2 h
  omega
/-- Forcing is monotone in N, so "least N" is a true threshold. -/
example (c k : ℤ) (M N : ℕ) (hMN : M ≤ N) (h : Forces c k M) : Forces c k N := fun χ => by
  obtain ⟨a, b, d, e, z, ha, hb, hd, he, hz, r⟩ := h χ
  simp only [Set.mem_Icc] at ha hb hd he hz
  refine ⟨a, b, d, e, z, ?_, ?_, ?_, ?_, ?_, r⟩ <;> simp only [Set.mem_Icc] <;> omega
/-- Three equations with shifts 0, 2, 4. -/
example : IsLeast {n : ℕ | Forces₃ 0 2 4 n} 21 :=
  rado_common_sum_three 0 2 4 (by norm_num) (by norm_num) (by norm_num) (by decide) (by decide) 21
    (by norm_num)
