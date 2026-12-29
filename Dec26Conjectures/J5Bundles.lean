import Mathlib.Combinatorics.SimpleGraph.Connectivity.EdgeConnectivity
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Int.ModEq
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto
import Mathlib.Tactic.IntervalCases
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Tutte
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Data.Fin.Tuple.Basic

/-!
# Connected edge partitions via pairs of cycles

For every size s ≥ 3, group the cycles of a spanning 2-factor into singles
and adjacent pairs. Every cut respecting groups must be large or contain a bundle of s−1 edges.
The groups can be joined by small cuts internally. See Conjecture 1.1,
Barát, Blázsik, Máčajová and Mazák, arXiv:2612.40746v1.

The orientation proof and edge-list machinery are adapted from the project's
PmD6 file. The new step is to join two lists using their common matching
edge regardless of which list owns it, and orient only between groups. Bundles already covering every residue
can be enlarged by a multiple of s before orienting, then reduced afterwards.
-/

namespace J5Bundles

section FileA
section Norm

/-- Distance from `z` to the nearest multiple of `2k`. -/
def N (k : ℕ) (z : ℤ) : ℤ := min (z % (2 * k)) (2 * k - z % (2 * k))

variable {k : ℕ}

lemma N_spec (hk : 0 < k) (z : ℤ) : 0 ≤ N k z ∧ N k z ≤ k ∧
    ((∃ j : ℤ, z = N k z + 2 * k * j) ∨ ∃ j : ℤ, z = - N k z + 2 * k * j) := by
  have h2 : (0 : ℤ) < 2 * k := by omega
  have h0 := Int.emod_nonneg z h2.ne'
  have h1 := Int.emod_lt_of_pos z h2
  have h3 := Int.emod_add_mul_ediv z (2 * k)
  unfold N
  rcases le_total (z % (2 * k)) (2 * k - z % (2 * k)) with h | h
  · rw [min_eq_left h]
    exact ⟨h0, by omega, Or.inl ⟨z / (2 * k), h3.symm⟩⟩
  · rw [min_eq_right h]
    exact ⟨by omega, by omega, Or.inr ⟨z / (2 * k) + 1, by linear_combination -h3⟩⟩

lemma N_congr {x y j : ℤ} (h : x = y + 2 * k * j) : N k x = N k y := by
  unfold N; rw [h, Int.add_mul_emod_self_left]

lemma N_neg (z : ℤ) : N k (-z) = N k z := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [N, min_comm]
  have h2 : (0 : ℤ) < 2 * k := by omega
  by_cases h : z % (2 * k) = 0
  · have : (-z) % (2 * k) = 0 := by
      rw [← Int.dvd_iff_emod_eq_zero] at h ⊢; exact (dvd_neg).mpr h
    unfold N; rw [h, this]
  · have h3 := Int.emod_add_mul_ediv z (2 * k)
    have h0 := Int.emod_nonneg z h2.ne'
    have h1 := Int.emod_lt_of_pos z h2
    have : (-z) % (2 * k) = 2 * k - z % (2 * k) := by
      have e : -z = (2 * k - z % (2 * k)) + 2 * k * (-(z / (2 * k)) - 1) := by
        linear_combination h3
      rw [e, Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by omega) (by omega)]
    unfold N; rw [this, min_comm]; congr 1; ring

lemma N_small {r : ℤ} (h0 : 0 ≤ r) (h1 : r ≤ k) : N k r = r := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have : r = 0 := by simp at h1; omega
    subst this; simp [N]
  unfold N; rw [Int.emod_eq_of_lt h0 (by omega)]; omega

lemma N_le_nn {r : ℤ} (hk : 0 < k) (h0 : 0 ≤ r) : N k r ≤ r := by
  have h2 : (0 : ℤ) < 2 * k := by omega
  have : r % (2 * k) ≤ r := by
    have h3 := Int.emod_add_mul_ediv r (2 * k)
    have h4 := Int.ediv_nonneg h0 h2.le
    have := mul_nonneg h2.le h4
    omega
  exact (min_le_left _ _).trans this

lemma N_add (hk : 0 < k) (x y : ℤ) : N k (x + y) ≤ N k x + N k y := by
  obtain ⟨a0, a1, a2⟩ := N_spec hk x
  obtain ⟨b0, b1, b2⟩ := N_spec hk y
  have aux : ∀ u v : ℤ, 0 ≤ u → u ≤ k → 0 ≤ v → v ≤ k → N k (u - v) ≤ u + v := by
    intro u v hu _ hv _
    rcases le_total v u with h | h
    · exact (N_le_nn hk (by omega)).trans (by omega)
    · rw [← N_neg]; exact (N_le_nn hk (by omega)).trans (by omega)
  generalize N k x = u at *
  generalize N k y = v at *
  rcases a2 with ⟨i, hi⟩ | ⟨i, hi⟩ <;> rcases b2 with ⟨j, hj⟩ | ⟨j, hj⟩
  · rw [N_congr (y := u + v) (j := i + j) (by rw [hi, hj]; ring)]
    exact N_le_nn hk (by omega)
  · rw [N_congr (y := u - v) (j := i + j) (by rw [hi, hj]; ring)]
    exact aux u v a0 a1 b0 b1
  · rw [N_congr (y := v - u) (j := i + j) (by rw [hi, hj]; ring)]
    linarith [aux v u b0 b1 a0 a1]
  · rw [N_congr (y := -(u + v)) (j := i + j) (by rw [hi, hj]; ring), N_neg]
    exact N_le_nn hk (by omega)

lemma N_one (hk : 0 < k) : N k 1 = 1 := N_small (by omega) (by omega)

lemma N_step (hk : 0 < k) (x : ℤ) : N k (x + 1) ≤ N k x + 1 ∧ N k (x - 1) ≤ N k x + 1 := by
  have h1 := N_add hk x 1
  have h2 := N_add hk x (-1)
  rw [N_neg, N_one hk] at h2
  rw [N_one hk] at h1
  exact ⟨h1, h2⟩

lemma N_par (hk : 0 < k) (z : ℤ) : ∃ j, N k z = z + 2 * j := by
  obtain ⟨-, -, ⟨j, h⟩ | ⟨j, h⟩⟩ := N_spec hk z
  · exact ⟨-(k * j), by linear_combination -h⟩
  · exact ⟨N k z - k * j, by linear_combination -h⟩

end Norm

section Defs
variable {V : Type*} [DecidableEq V]

/-- Number of edges leaving `A`: `m x y` edges join `x` and `y`; the outer vertex sends `b x` edges
to `x` and receives `a x` edges from `x`. -/
def D (W : Finset V) (m : V → V → ℤ) (a b : V → ℤ) (A : Finset V) : ℤ :=
  ∑ x ∈ A, ∑ y ∈ W \ A, m x y + ∑ x ∈ A, (a x + b x)

/-- The hypotheses of the orientation theorem. `m` is a symmetric multiplicity function on the
vertex set `W`; one more vertex has its edges already directed (`a`: towards it, `b`: away from it);
`t x` is the wanted value of outdegree minus indegree at `x`, modulo `2k`. -/
structure Hyp (k : ℕ) (W : Finset V) (m : V → V → ℤ) (a b t : V → ℤ) (v0 : V) : Prop where
  sym : ∀ x y, m x y = m y x
  diag : ∀ x, m x x = 0
  nn : ∀ x y, 0 ≤ m x y
  an : ∀ x, 0 ≤ a x
  bn : ∀ x, 0 ≤ b x
  par : ∀ x ∈ W, ∃ j, t x = ∑ y ∈ W, m x y + a x + b x + 2 * j
  tot : ∃ j, ∑ x ∈ W, t x = ∑ x ∈ W, (a x - b x) + 2 * k * j
  one : ∑ x ∈ W, (a x + b x) ≤ 2 * k - 2 + N k (∑ x ∈ W, t x)
  two : ∀ A ⊆ W, A.Nonempty → A ≠ W →
    2 * k - 2 + N k (∑ x ∈ A, t x) ≤ D W m a b A ∨ (A = {v0} ∧ N k (t v0) = 0)

/-- The conclusion: an orientation with the wanted excesses. `f x y` edges go from `x` to `y`. -/
def Con (k : ℕ) (W : Finset V) (m : V → V → ℤ) (a b t : V → ℤ) : Prop :=
  ∃ f : V → V → ℤ, (∀ x y, 0 ≤ f x y) ∧ (∀ x ∈ W, ∀ y ∈ W, f x y + f y x = m x y) ∧
    ∀ x ∈ W, ∃ j, ∑ y ∈ W, (f x y - f y x) = t x - a x + b x + 2 * k * j

/-- indicator -/
def e (x u : V) : ℤ := if u = x then 1 else 0

lemma e_self (x : V) : e x x = 1 := by simp [e]
lemma e_ne {x u : V} (h : u ≠ x) : e x u = 0 := by simp [e, h]
lemma e_cases (x u : V) : e x u = 0 ∨ e x u = 1 := by unfold e; split_ifs <;> simp
lemma sum_e {x : V} (A : Finset V) : ∑ u ∈ A, e x u = if x ∈ A then 1 else 0 := by
  unfold e; rw [Finset.sum_ite_eq']

/-- one edge between `x` and `y` -/
def E (x y u v : V) : ℤ := e x u * e y v + e y u * e x v

lemma E_sym (x y u v : V) : E x y u v = E x y v u := by unfold E; ring
lemma E_diag {x y : V} (h : x ≠ y) (u : V) : E x y u u = 0 := by
  unfold E e; split_ifs <;> simp_all
lemma E_le {x y : V} (h : x ≠ y) {m : V → V → ℤ} (sym : ∀ x y, m x y = m y x)
    (nn : ∀ x y, 0 ≤ m x y) (h1 : 1 ≤ m x y) (u v : V) : 0 ≤ m u v - E x y u v := by
  have h3 := nn u v
  have h2 := sym x y
  simp only [E, e]
  split_ifs <;> first | omega | (subst_vars; first | omega | contradiction)
lemma E_nn (x y u v : V) : 0 ≤ E x y u v := by
  unfold E e; split_ifs <;> simp

/-- membership as a number -/
def i (A : Finset V) (x : V) : ℤ := if x ∈ A then 1 else 0

lemma i_mem {A : Finset V} {x : V} (h : x ∈ A) : i A x = 1 := by simp [i, h]
lemma i_not {A : Finset V} {x : V} (h : x ∉ A) : i A x = 0 := by simp [i, h]

lemma sum_ei {x : V} (A : Finset V) : ∑ u ∈ A, e x u = i A x := sum_e A

lemma sdiff_i {W A : Finset V} {x : V} (hx : x ∈ W) : i (W \ A) x = 1 - i A x := by
  unfold i; by_cases h : x ∈ A <;> simp [h, hx]

lemma cutE {W A : Finset V} {x y : V} (hx : x ∈ W) (hy : y ∈ W) :
    ∑ u ∈ A, ∑ v ∈ W \ A, E x y u v = i A x * (1 - i A y) + i A y * (1 - i A x) := by
  unfold E
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, sum_ei, sdiff_i hx,
    sdiff_i hy]

lemma degE {W : Finset V} {x y : V} (hx : x ∈ W) (hy : y ∈ W) (u : V) :
    ∑ v ∈ W, E x y u v = e x u + e y u := by
  unfold E
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, sum_ei, i_mem hx, i_mem hy, mul_one]

lemma D_add (W : Finset V) (m δ : V → V → ℤ) (a α b β : V → ℤ) (A : Finset V) :
    D W (fun u v => m u v + δ u v) (fun u => a u + α u) (fun u => b u + β u) A =
      D W m a b A + ∑ u ∈ A, ∑ v ∈ W \ A, δ u v + ∑ u ∈ A, (α u + β u) := by
  unfold D; simp only [Finset.sum_add_distrib]; ring

lemma D_single {W : Finset V} {m : V → V → ℤ} {a b : V → ℤ} {x : V} (hx : x ∈ W)
    (d : m x x = 0) : D W m a b {x} = ∑ y ∈ W, m x y + (a x + b x) := by
  unfold D
  rw [Finset.sum_singleton, Finset.sum_singleton, Finset.sdiff_singleton_eq_erase,
    ← Finset.add_sum_erase _ _ hx, d, zero_add]

/-- total multiplicity -/
def M (W : Finset V) (m : V → V → ℤ) : ℤ := ∑ x ∈ W, ∑ y ∈ W, m x y

omit [DecidableEq V] in
lemma M_add (W : Finset V) (m δ : V → V → ℤ) :
    M W (fun u v => m u v + δ u v) = M W m + M W δ := by
  unfold M; simp only [Finset.sum_add_distrib]

/-- the induction hypothesis: all smaller instances are solvable -/
def IH (V : Type*) [DecidableEq V] (k : ℕ) (n : ℤ) : Prop := ∀ (W : Finset V) (m : V → V → ℤ) (a b t : V → ℤ) (v0 : V),
  Hyp k W m a b t v0 → W.card + M W m < n → Con k W m a b t

/-- all nontrivial cuts have slack -/
def Sl (k : ℕ) (W : Finset V) (m : V → V → ℤ) (a b t : V → ℤ) : Prop :=
  ∀ A ⊆ W, 2 ≤ A.card → A ≠ W → 2 * k + N k (∑ x ∈ A, t x) ≤ D W m a b A

omit [DecidableEq V] in
lemma Con_lift {k : ℕ} {W : Finset V} {m δ : V → V → ℤ} {a α b β t θ : V → ℤ}
    {f h : V → V → ℤ} (h0 : ∀ x y, 0 ≤ f x y + h x y)
    (h1 : ∀ x ∈ W, ∀ y ∈ W, f x y + f y x = m x y + δ x y)
    (h2 : ∀ x ∈ W, ∃ j, ∑ y ∈ W, (f x y - f y x) = (t x + θ x) - (a x + α x) + (b x + β x) + 2 * k * j)
    (h3 : ∀ x ∈ W, ∀ y ∈ W, h x y + h y x = - δ x y)
    (h4 : ∀ x ∈ W, ∑ y ∈ W, (h x y - h y x) = - θ x + α x - β x) : Con k W m a b t := by
  refine ⟨fun u v => f u v + h u v, h0, fun x hx y hy => ?_, fun x hx => ?_⟩
  · linear_combination h1 x hx y hy + h3 x hx y hy
  · obtain ⟨j, hj⟩ := h2 x hx
    refine ⟨j, ?_⟩
    have e : ∑ y ∈ W, (f x y + h x y - (f y x + h y x)) =
        ∑ y ∈ W, (f x y - f y x) + ∑ y ∈ W, (h x y - h y x) := by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ => by ring
    rw [e, hj, h4 x hx]; ring

end Defs
end FileA

section FileB
variable {V : Type*} [DecidableEq V] {k : ℕ} {W : Finset V} {m : V → V → ℤ} {a b t : V → ℤ}

/-- splitting off a pair of edges `xy`, `xz` at `x` -/
lemma split_pair {x y z : V} (H : Hyp k W m a b t x) (S : Sl k W m a b t)
    (ih : IH V k (W.card + M W m)) (hx : x ∈ W) (hy : y ∈ W) (hz : z ∈ W) (n0 : N k (t x) = 0)
    (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z) (m1 : 1 ≤ m x y) (m2 : 1 ≤ m x z) :
    Con k W m a b t := by
  let δ : V → V → ℤ := fun u v => E y z u v - E x y u v - E x z u v
  have cδ : ∀ A : Finset V, ∑ u ∈ A, ∑ v ∈ W \ A, δ u v =
      (i A y * (1 - i A z) + i A z * (1 - i A y)) - (i A x * (1 - i A y) + i A y * (1 - i A x))
        - (i A x * (1 - i A z) + i A z * (1 - i A x)) := by
    intro A
    simp only [δ, Finset.sum_sub_distrib, cutE hy hz, cutE hx hy, cutE hx hz]
  have dδ : ∀ u, ∑ v ∈ W, δ u v = - 2 * e x u := by
    intro u
    simp only [δ, Finset.sum_sub_distrib, degE hy hz, degE hx hy, degE hx hz]; ring
  have Mδ : M W δ = -2 := by
    unfold M
    simp only [dδ, ← Finset.mul_sum, sum_ei, i_mem hx]; norm_num
  have H' : Hyp k W (fun u v => m u v + δ u v) a b t x := by
    refine ⟨?_, ?_, ?_, H.an, H.bn, ?_, H.tot, H.one, ?_⟩
    · intro u v; simp only [δ]; rw [H.sym u v, E_sym y z, E_sym x y, E_sym x z]
    · intro u; simp only [δ, H.diag, E_diag yz, E_diag xy, E_diag xz]; norm_num
    · intro u v
      have h3 := H.nn u v
      have h4 := H.sym x y
      have h5 := H.sym x z
      simp only [δ, E, e]
      split_ifs <;> first | omega | (subst_vars; first | omega | contradiction)
    · intro u hu
      obtain ⟨j, hj⟩ := H.par u hu
      refine ⟨j + e x u, ?_⟩
      rw [Finset.sum_add_distrib, dδ, hj]; ring
    · intro A hA ne nW
      have hD := D_add W m δ a (fun _ => 0) b (fun _ => 0) A
      simp only [add_zero, Finset.sum_const_zero] at hD
      rw [hD, cδ]
      by_cases c : 2 ≤ A.card
      · left
        have := S A hA c nW
        by_cases h1 : x ∈ A <;> by_cases h2 : y ∈ A <;> by_cases h3 : z ∈ A <;>
          simp only [i, h1, h2, h3, ite_true, ite_false] <;> omega
      · obtain ⟨w, rfl⟩ := Finset.card_eq_one.mp (by have := ne.card_pos; omega : A.card = 1)
        rcases H.two _ hA ne nW with h | h
        · by_cases hw : w = x
          · subst hw; exact Or.inr ⟨rfl, n0⟩
          · left
            have h1 : x ∉ ({w} : Finset V) := by simpa using Ne.symm hw
            by_cases h2 : y ∈ ({w} : Finset V) <;> by_cases h3 : z ∈ ({w} : Finset V) <;>
              simp only [i, h1, h2, h3, ite_true, ite_false] <;> try omega
            simp only [Finset.mem_singleton] at h2 h3
            exact absurd (h2.trans h3.symm) yz
        · exact Or.inr h
  obtain ⟨f, f0, f1, f2⟩ := ih W _ a b t x H' (by rw [M_add, Mδ]; omega)
  have hyz : 1 ≤ f y z ∨ 1 ≤ f z y := by
    have h2 : f y z + f z y = m y z + δ y z := f1 y hy z hz
    have h3 := H.nn y z
    have : δ y z = 1 := by
      simp [δ, E, e, xy.symm, xz.symm, yz.symm]
    omega
  rcases hyz with h | h
  · refine Con_lift (δ := δ) (α := fun _ => 0) (β := fun _ => 0) (θ := fun _ => 0) (f := f)
      (h := fun u v => e y u * e x v + e x u * e z v - e y u * e z v) ?_ f1 ?_ ?_ ?_
    · intro u v
      have := f0 u v
      simp only [e]
      split_ifs <;> first | omega | (subst_vars; omega)
    · simpa using f2
    · intro u _ v _; simp only [δ, E]; ring
    · intro u _
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
        sum_ei, i_mem hx, i_mem hy, i_mem hz]; ring
  · refine Con_lift (δ := δ) (α := fun _ => 0) (β := fun _ => 0) (θ := fun _ => 0) (f := f)
      (h := fun u v => e z u * e x v + e x u * e y v - e z u * e y v) ?_ f1 ?_ ?_ ?_
    · intro u v
      have := f0 u v
      simp only [e]
      split_ifs <;> first | omega | (subst_vars; omega)
    · simpa using f2
    · intro u _ v _; simp only [δ, E]; ring
    · intro u _
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
        sum_ei, i_mem hx, i_mem hy, i_mem hz]; ring

lemma sum_add_e {x : V} (hx : x ∈ W) (g : V → ℤ) (c : ℤ) :
    ∑ u ∈ W, (g u + c * e x u) = ∑ u ∈ W, g u + c := by
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, sum_ei, i_mem hx, mul_one]

/-- splitting off an edge `xy` with an edge directed from the outer vertex to `x` -/
lemma split_in {x y : V} (H : Hyp k W m a b t x) (S : Sl k W m a b t)
    (ih : IH V k (W.card + M W m)) (hx : x ∈ W) (hy : y ∈ W) (n0 : N k (t x) = 0)
    (xy : x ≠ y) (m1 : 1 ≤ m x y) (b1 : 1 ≤ b x) : Con k W m a b t := by
  let δ : V → V → ℤ := fun u v => - E x y u v
  let β : V → ℤ := fun u => e y u - e x u
  have cδ : ∀ A : Finset V, ∑ u ∈ A, ∑ v ∈ W \ A, δ u v =
      - (i A x * (1 - i A y) + i A y * (1 - i A x)) := by
    intro A; simp only [δ, Finset.sum_neg_distrib, cutE hx hy]
  have dδ : ∀ u, ∑ v ∈ W, δ u v = - (e x u + e y u) := by
    intro u; simp only [δ, Finset.sum_neg_distrib, degE hx hy]
  have Mδ : M W δ = -2 := by
    unfold M
    simp only [dδ, Finset.sum_neg_distrib, Finset.sum_add_distrib, sum_ei, i_mem hx, i_mem hy]
    norm_num
  have sβ : ∀ A : Finset V, ∑ u ∈ A, β u = i A y - i A x := by
    intro A; simp only [β, Finset.sum_sub_distrib, sum_ei]
  have H' : Hyp k W (fun u v => m u v + δ u v) a (fun u => b u + β u) t x := by
    refine ⟨?_, ?_, ?_, H.an, ?_, ?_, ?_, ?_, ?_⟩
    · intro u v; simp only [δ]; rw [H.sym u v, E_sym x y]
    · intro u; simp only [δ, H.diag, E_diag xy]; norm_num
    · intro u v
      have := E_le xy H.sym H.nn m1 u v
      simp only [δ]; omega
    · intro u
      have := H.bn u
      simp only [β, e]
      split_ifs <;> first | omega | (subst_vars; omega)
    · intro u hu
      obtain ⟨j, hj⟩ := H.par u hu
      refine ⟨j + e x u, ?_⟩
      rw [Finset.sum_add_distrib, dδ, hj]; simp only [β]; ring
    · obtain ⟨j, hj⟩ := H.tot
      refine ⟨j, ?_⟩
      have : ∑ u ∈ W, (a u - (b u + β u)) = ∑ u ∈ W, (a u - b u) - ∑ u ∈ W, β u := by
        rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ => by ring
      rw [this, sβ, i_mem hx, i_mem hy, hj]; ring
    · have h := H.one
      have : ∑ u ∈ W, (a u + (b u + β u)) = ∑ u ∈ W, (a u + b u) + ∑ u ∈ W, β u := by
        rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ => by ring
      rw [this, sβ, i_mem hx, i_mem hy]; omega
    · intro A hA ne nW
      have hD := D_add W m δ a (fun _ => 0) b β A
      simp only [add_zero, zero_add] at hD
      rw [hD, cδ, sβ]
      by_cases c : 2 ≤ A.card
      · left
        have := S A hA c nW
        by_cases h1 : x ∈ A <;> by_cases h2 : y ∈ A <;>
          simp only [i, h1, h2, ite_true, ite_false] <;> omega
      · obtain ⟨w, rfl⟩ := Finset.card_eq_one.mp (by have := ne.card_pos; omega : A.card = 1)
        by_cases hw : w = x
        · subst hw; exact Or.inr ⟨rfl, n0⟩
        rcases H.two _ hA ne nW with h | h
        · left
          have h1 : x ∉ ({w} : Finset V) := by simpa using Ne.symm hw
          by_cases h2 : y ∈ ({w} : Finset V) <;>
            simp only [i, h1, h2, ite_true, ite_false] <;> omega
        · exact Or.inr h
  obtain ⟨f, f0, f1, f2⟩ := ih W _ a _ t x H' (by rw [M_add, Mδ]; omega)
  refine Con_lift (δ := δ) (α := fun _ => 0) (β := β) (θ := fun _ => 0) (f := f)
    (h := fun u v => e x u * e y v) ?_ f1 ?_ ?_ ?_
  · intro u v
    have h1 := f0 u v
    have h2 := e_cases x u
    have h3 := e_cases y v
    rcases h2 with h2 | h2 <;> rcases h3 with h3 | h3 <;> rw [h2, h3] <;> omega
  · simpa using f2
  · intro u _ v _; simp only [δ, E]; ring
  · intro u _
    simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
      sum_ei, i_mem hx, i_mem hy, β]; ring

/-- reversing all directions -/
lemma Hyp.rev {v0 : V} (H : Hyp k W m a b t v0) : Hyp k W m b a (fun x => - t x) v0 := by
  have ab : ∀ A : Finset V, ∑ x ∈ A, (b x + a x) = ∑ x ∈ A, (a x + b x) := fun A =>
    Finset.sum_congr rfl fun _ _ => by ring
  refine ⟨H.sym, H.diag, H.nn, H.bn, H.an, ?_, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨j, hj⟩ := H.par x hx
    exact ⟨-(j + ∑ y ∈ W, m x y + a x + b x), by rw [hj]; ring⟩
  · obtain ⟨j, hj⟩ := H.tot
    refine ⟨-j, ?_⟩
    rw [Finset.sum_neg_distrib, hj, Finset.sum_sub_distrib, Finset.sum_sub_distrib]; ring
  · rw [ab, Finset.sum_neg_distrib, N_neg]; exact H.one
  · intro A hA ne nW
    rw [Finset.sum_neg_distrib, N_neg, N_neg]
    have : D W m b a A = D W m a b A := by unfold D; rw [ab]
    rw [this]; exact H.two A hA ne nW

lemma Sl.rev (S : Sl k W m a b t) : Sl k W m b a (fun x => - t x) := by
  intro A hA c nW
  have : D W m b a A = D W m a b A := by
    unfold D; congr 1; exact Finset.sum_congr rfl fun _ _ => by ring
  rw [this, Finset.sum_neg_distrib, N_neg]; exact S A hA c nW

omit [DecidableEq V] in
lemma Con.rev (h : Con k W m b a (fun x => - t x)) : Con k W m a b t := by
  obtain ⟨f, f0, f1, f2⟩ := h
  refine ⟨fun u v => f v u, fun x y => f0 y x, fun x hx y hy => by
    rw [add_comm]; exact f1 x hx y hy, fun x hx => ?_⟩
  obtain ⟨j, hj⟩ := f2 x hx
  refine ⟨-j, ?_⟩
  have : ∑ y ∈ W, (f y x - f x y) = - ∑ y ∈ W, (f x y - f y x) := by
    rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun _ _ => by ring
  rw [this, hj]; ring
end FileB

section FileC
variable {V : Type*} [DecidableEq V] {k : ℕ} {W : Finset V} {m : V → V → ℤ} {a b t : V → ℤ}

lemma even_M (sym : ∀ x y, m x y = m y x) (diag : ∀ x, m x x = 0) (A : Finset V) :
    ∃ j, M A m = 2 * j := by
  induction A using Finset.induction_on with
  | empty => exact ⟨0, by simp [M]⟩
  | insert x A hx ih =>
    obtain ⟨j, hj⟩ := ih
    refine ⟨j + ∑ y ∈ A, m x y, ?_⟩
    unfold M at hj ⊢
    rw [Finset.sum_insert hx, Finset.sum_insert hx, diag]
    have : ∑ u ∈ A, ∑ v ∈ insert x A, m u v = ∑ u ∈ A, m x u + ∑ u ∈ A, ∑ v ∈ A, m u v := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun u _ => by rw [Finset.sum_insert hx, sym u x]
    rw [this, hj]; ring

lemma sum_split {A : Finset V} (hA : A ⊆ W) (g : V → ℤ) :
    ∑ x ∈ W, g x = ∑ x ∈ A, g x + ∑ x ∈ W \ A, g x := by
  rw [add_comm, Finset.sum_sdiff hA]

lemma par_sum {v0 : V} (H : Hyp k W m a b t v0) {A : Finset V} (hA : A ⊆ W) :
    ∃ j, ∑ x ∈ A, t x = D W m a b A + 2 * j := by
  obtain ⟨j, hj⟩ := even_M H.sym H.diag A
  have h := H.par
  choose! g hg using h
  refine ⟨j + ∑ x ∈ A, g x, ?_⟩
  rw [Finset.sum_congr rfl fun x hx => hg x (hA hx)]
  unfold D
  unfold M at hj
  have : ∀ x, ∑ y ∈ W, m x y = ∑ y ∈ A, m x y + ∑ y ∈ W \ A, m x y := fun x => sum_split hA _
  simp only [this, Finset.sum_add_distrib, ← Finset.mul_sum, hj]; ring

omit [DecidableEq V] in
lemma nev {S : Finset V} {a0 x : V} (h : a0 ∉ S) (hx : x ∈ S) : x ≠ a0 := by
  rintro rfl; exact h hx

/-- distributing a number over bounded summands -/
lemma distr (A : Finset V) (c : V → ℤ) (hc : ∀ x, 0 ≤ c x) : ∀ G : ℤ, 0 ≤ G → G ≤ ∑ x ∈ A, c x →
    ∃ h : V → ℤ, (∀ x, 0 ≤ h x ∧ h x ≤ c x) ∧ ∑ x ∈ A, h x = G := by
  induction A using Finset.induction_on with
  | empty => intro G h0 h1; exact ⟨fun _ => 0, fun x => ⟨le_rfl, hc x⟩, by simp at h1 ⊢; omega⟩
  | insert x A hx ih =>
    intro G h0 h1
    rw [Finset.sum_insert hx] at h1
    have cx := hc x
    have cA : 0 ≤ ∑ x ∈ A, c x := Finset.sum_nonneg fun y _ => hc y
    obtain ⟨h, hh, hs⟩ := ih (min G (∑ x ∈ A, c x)) (by omega) (min_le_right _ _)
    refine ⟨fun y => if y = x then G - min G (∑ x ∈ A, c x) else h y, fun y => ?_, ?_⟩
    · dsimp only; split_ifs with hy
      · subst hy; omega
      · exact hh y
    · rw [Finset.sum_insert hx, ite_eq_left rfl]
      have : ∑ y ∈ A, (if y = x then G - min G (∑ x ∈ A, c x) else h y) = ∑ y ∈ A, h y :=
        Finset.sum_congr rfl fun y hy => ite_eq_right (nev hx hy)
      rw [this, hs]; ring

/-- the contracted multiplicities -/
def qm (A : Finset V) (a0 : V) (m : V → V → ℤ) (u v : V) : ℤ :=
  if u = v then 0 else if u = a0 then ∑ z ∈ A, m z v else if v = a0 then ∑ z ∈ A, m u z else m u v

/-- the contracted weights -/
def qw (A : Finset V) (a0 : V) (t : V → ℤ) (u : V) : ℤ := if u = a0 then ∑ z ∈ A, t z else t u

lemma qw_sum {A B : Finset V} {a0 : V} (h : a0 ∉ B) (t : V → ℤ) :
    ∑ u ∈ B, qw A a0 t u = ∑ u ∈ B, t u :=
  Finset.sum_congr rfl fun _ hu => ite_eq_right (nev h hu)

lemma qm1 {A : Finset V} {a0 v : V} (h : a0 ≠ v) : qm A a0 m a0 v = ∑ z ∈ A, m z v := by
  unfold qm; rw [ite_eq_right h, ite_eq_left rfl]
lemma qm2 {A : Finset V} {a0 u : V} (h : u ≠ a0) : qm A a0 m u a0 = ∑ z ∈ A, m u z := by
  unfold qm; rw [ite_eq_right h, ite_eq_right h, ite_eq_left rfl]
lemma qm3 {A : Finset V} {a0 u v : V} (h : u ≠ a0) (h' : v ≠ a0) (d : ∀ x, m x x = 0) :
    qm A a0 m u v = m u v := by
  unfold qm; split_ifs with h1
  · rw [h1, d]
  · rfl

lemma qD1 {A B : Finset V} {a0 : V} (hA : A ⊆ W) (d : ∀ x, m x x = 0) (ha : a0 ∈ A)
    (hB : B ⊆ W \ A) :
    D (insert a0 (W \ A)) (qm A a0 m) (qw A a0 a) (qw A a0 b) B = D W m a b B := by
  have aB : a0 ∉ B := fun h => (Finset.mem_sdiff.mp (hB h)).2 ha
  have a1 : a0 ∉ (W \ A) \ B := fun h => (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp h).1).2 ha
  have e1 : insert a0 (W \ A) \ B = insert a0 ((W \ A) \ B) := Finset.insert_sdiff_of_notMem _ aB
  have e2 : W \ B = A ∪ ((W \ A) \ B) := by
    ext x; have := @hA x; have := @hB x
    simp only [Finset.mem_sdiff, Finset.mem_union] at *; tauto
  have e3 : Disjoint A ((W \ A) \ B) := by
    rw [Finset.disjoint_left]; intro x h h'
    exact (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp h').1).2 h
  unfold D
  rw [e1, e2, Finset.sum_add_distrib, Finset.sum_add_distrib, qw_sum aB, qw_sum aB]
  congr 1
  refine Finset.sum_congr rfl fun u hu => ?_
  have hu' : u ≠ a0 := fun h => aB (h ▸ hu)
  rw [Finset.sum_insert a1, Finset.sum_union e3, qm2 hu']
  congr 1
  exact Finset.sum_congr rfl fun v hv => qm3 hu' (nev a1 hv) d

lemma qD2 {A B : Finset V} {a0 : V} (d : ∀ x, m x x = 0) (ha : a0 ∈ A)
    (hB : B ⊆ W \ A) :
    D (insert a0 (W \ A)) (qm A a0 m) (qw A a0 a) (qw A a0 b) (insert a0 B) = D W m a b (A ∪ B) := by
  have aB : a0 ∉ B := fun h => (Finset.mem_sdiff.mp (hB h)).2 ha
  have a1 : a0 ∉ (W \ A) \ B := fun h => (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp h).1).2 ha
  have e1 : insert a0 (W \ A) \ insert a0 B = (W \ A) \ B := by
    ext x; simp only [Finset.mem_sdiff, Finset.mem_insert]
    by_cases h : x = a0
    · subst h; simp [ha]
    · simp [h]
  have e2 : W \ (A ∪ B) = (W \ A) \ B := by
    ext x; simp only [Finset.mem_sdiff, Finset.mem_union]; tauto
  have e3 : Disjoint A B := by
    rw [Finset.disjoint_left]; intro x h h'; exact (Finset.mem_sdiff.mp (hB h')).2 h
  unfold D
  rw [e1, e2, Finset.sum_insert aB, Finset.sum_insert aB, Finset.sum_union e3, Finset.sum_union e3]
  have s1 : ∑ y ∈ (W \ A) \ B, qm A a0 m a0 y = ∑ x ∈ A, ∑ y ∈ (W \ A) \ B, m x y := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun v hv => qm1 (nev a1 hv).symm
  have s2 : ∑ x ∈ B, ∑ y ∈ (W \ A) \ B, qm A a0 m x y = ∑ x ∈ B, ∑ y ∈ (W \ A) \ B, m x y :=
    Finset.sum_congr rfl fun u hu => Finset.sum_congr rfl fun v hv =>
      qm3 (nev aB hu) (nev a1 hv) d
  have s3 : ∑ x ∈ B, (qw A a0 a x + qw A a0 b x) = ∑ x ∈ B, (a x + b x) := by
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, qw_sum aB, qw_sum aB]
  have s4 : qw A a0 a a0 + qw A a0 b a0 = ∑ x ∈ A, (a x + b x) := by
    unfold qw; rw [ite_eq_left rfl, ite_eq_left rfl, Finset.sum_add_distrib]
  rw [s1, s2, s3, s4]

lemma M_split {A : Finset V} (hA : A ⊆ W) (sym : ∀ x y, m x y = m y x) :
    M W m = M A m + 2 * ∑ x ∈ A, ∑ y ∈ W \ A, m x y + M (W \ A) m := by
  unfold M
  rw [sum_split hA]
  have : ∀ x, ∑ y ∈ W, m x y = ∑ y ∈ A, m x y + ∑ y ∈ W \ A, m x y := fun x => sum_split hA _
  simp only [this, Finset.sum_add_distrib]
  have : ∑ x ∈ W \ A, ∑ y ∈ A, m x y = ∑ x ∈ A, ∑ y ∈ W \ A, m x y := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => sym _ _
  rw [this]; ring

/-- a cut without slack can be used to split the problem into two smaller ones -/
lemma contract {v0 : V} (hk : 0 < k) (H : Hyp k W m a b t v0) (ih : IH V k (W.card + M W m))
    {A : Finset V} (hA : A ⊆ W) (c : 2 ≤ A.card) (nW : A ≠ W)
    (tight : D W m a b A < 2 * k + N k (∑ x ∈ A, t x)) : Con k W m a b t := by
  obtain ⟨a0, ha⟩ := Finset.card_pos.mp (by omega : 0 < A.card)
  have aW : a0 ∉ W \ A := fun h => (Finset.mem_sdiff.mp h).2 ha
  have nnS : ∀ A B : Finset V, 0 ≤ ∑ x ∈ A, ∑ y ∈ B, m x y := fun A B =>
    Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => H.nn x y
  have cW : (W \ A).card + A.card = W.card := Finset.card_sdiff_add_card_eq_card hA
  have ltW : A.card < W.card := Finset.card_lt_card (hA.ssubset_of_ne nW)
  have MW := M_split hA H.sym
  have st : ∑ u ∈ insert a0 (W \ A), qw A a0 t u = ∑ u ∈ W, t u := by
    rw [Finset.sum_insert aW, qw_sum aW, sum_split hA t]; unfold qw; rw [ite_eq_left rfl]
  have H1 : Hyp k (insert a0 (W \ A)) (qm A a0 m) (qw A a0 a) (qw A a0 b) (qw A a0 t) v0 := by
    have wnn : ∀ g : V → ℤ, (∀ x, 0 ≤ g x) → ∀ x, 0 ≤ qw A a0 g x := by
      intro g hg x; unfold qw; split_ifs
      · exact Finset.sum_nonneg fun y _ => hg y
      · exact hg x
    refine ⟨?_, ?_, ?_, wnn a H.an, wnn b H.bn, ?_, ?_, ?_, ?_⟩
    · intro u v
      unfold qm
      by_cases h1 : u = v
      · subst h1; rfl
      · rw [ite_eq_right h1, ite_eq_right (Ne.symm h1)]
        by_cases h2 : u = a0
        · have h3 : v ≠ a0 := fun h => h1 (h2.trans h.symm)
          rw [ite_eq_left h2, ite_eq_right h3, ite_eq_left h2]
          exact Finset.sum_congr rfl fun _ _ => H.sym _ _
        · rw [ite_eq_right h2, ite_eq_right h2]
          split_ifs
          · exact Finset.sum_congr rfl fun _ _ => H.sym _ _
          · exact H.sym _ _
    · intro u; simp [qm]
    · intro u v; unfold qm; split_ifs
      · exact le_rfl
      · exact Finset.sum_nonneg fun _ _ => H.nn _ _
      · exact Finset.sum_nonneg fun _ _ => H.nn _ _
      · exact H.nn _ _
    · intro u hu
      rw [Finset.sum_insert aW]
      by_cases h : u = a0
      · subst h
        obtain ⟨j, hj⟩ := par_sum H hA
        refine ⟨j, ?_⟩
        have : ∑ y ∈ W \ A, qm A u m u y = ∑ x ∈ A, ∑ y ∈ W \ A, m x y := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun v hv => qm1 (nev aW hv).symm
        rw [this]
        have q0 : qm A u m u u = 0 := by simp [qm]
        rw [q0]; unfold qw; rw [ite_eq_left rfl, ite_eq_left rfl, ite_eq_left rfl, hj]
        unfold D; rw [Finset.sum_add_distrib]; ring
      · have hu' : u ∈ W \ A := (Finset.mem_insert.mp hu).resolve_left h
        obtain ⟨j, hj⟩ := H.par u (Finset.mem_sdiff.mp hu').1
        refine ⟨j, ?_⟩
        have : ∑ y ∈ W \ A, qm A a0 m u y = ∑ y ∈ W \ A, m u y :=
          Finset.sum_congr rfl fun v hv => qm3 h (nev aW hv) H.diag
        rw [this, qm2 h]; unfold qw; rw [ite_eq_right h, ite_eq_right h, ite_eq_right h, hj, sum_split hA (m u)]
    · obtain ⟨j, hj⟩ := H.tot
      refine ⟨j, ?_⟩
      rw [st, hj, Finset.sum_insert aW, sum_split hA]
      have : ∑ x ∈ W \ A, (qw A a0 a x - qw A a0 b x) = ∑ x ∈ W \ A, (a x - b x) := by
        rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, qw_sum aW, qw_sum aW]
      rw [this]; unfold qw; rw [ite_eq_left rfl, ite_eq_left rfl, Finset.sum_sub_distrib]
    · rw [st, Finset.sum_insert aW]
      have : ∑ x ∈ W \ A, (qw A a0 a x + qw A a0 b x) = ∑ x ∈ W \ A, (a x + b x) := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, qw_sum aW, qw_sum aW]
      rw [this]; unfold qw; rw [ite_eq_left rfl, ite_eq_left rfl, ← Finset.sum_add_distrib, ← sum_split hA]
      exact H.one
    · intro B hB ne nB
      by_cases h : a0 ∈ B
      · have hB0 : B.erase a0 ⊆ W \ A := by
          intro x hx
          rw [Finset.mem_erase] at hx
          exact (Finset.mem_insert.mp (hB hx.2)).resolve_left hx.1
        have e1 : insert a0 (B.erase a0) = B := Finset.insert_erase h
        have dj : Disjoint A (B.erase a0) := by
          rw [Finset.disjoint_left]; intro x h h'; exact (Finset.mem_sdiff.mp (hB0 h')).2 h
        have hq := qD2 (a := a) (b := b) H.diag ha hB0
        rw [e1] at hq
        have hs : ∑ x ∈ B, qw A a0 t x = ∑ x ∈ A ∪ B.erase a0, t x := by
          rw [Finset.sum_union dj, ← qw_sum (A := A) (B := B.erase a0) (a0 := a0) (by simp),
            ← Finset.add_sum_erase _ _ h]
          congr 1; unfold qw; rw [ite_eq_left rfl]
        rw [hq, hs]
        rcases H.two (A ∪ B.erase a0) (Finset.union_subset hA (hB0.trans Finset.sdiff_subset))
          ⟨a0, Finset.mem_union_left _ ha⟩ (by
            intro h
            apply nB
            rw [← e1]; congr 1
            refine Finset.Subset.antisymm hB0 fun x hx => ?_
            rw [Finset.mem_sdiff, ← h, Finset.mem_union] at hx
            exact hx.1.resolve_left hx.2) with g | g
        · exact Or.inl g
        · exfalso
          have := Finset.card_le_card (Finset.subset_union_left (s₁ := A) (s₂ := B.erase a0))
          rw [g.1, Finset.card_singleton] at this; omega
      · have hB0 : B ⊆ W \ A := fun x hx =>
          (Finset.mem_insert.mp (hB hx)).resolve_left (fun e => h (e ▸ hx))
        rw [qD1 hA H.diag ha hB0, qw_sum h]
        rcases H.two B (hB0.trans Finset.sdiff_subset) ne (by
          rintro rfl; exact h (hA ha)) with g | g
        · exact Or.inl g
        · refine Or.inr ⟨g.1, ?_⟩
          have : v0 ≠ a0 := by rintro rfl; rw [g.1] at h; simp at h
          unfold qw; rw [ite_eq_right this]; exact g.2
  obtain ⟨f1, p0, p1, p2⟩ := ih _ _ _ _ _ _ H1 (by
    have h1 : M (insert a0 (W \ A)) (qm A a0 m) =
        2 * ∑ x ∈ A, ∑ y ∈ W \ A, m x y + M (W \ A) m := by
      rw [M_split (A := {a0}) (by simp) (by
        intro x y; exact H1.sym x y)]
      have e1 : insert a0 (W \ A) \ {a0} = W \ A := by
        rw [Finset.sdiff_singleton_eq_erase, Finset.erase_insert aW]
      have q0 : qm A a0 m a0 a0 = 0 := by simp [qm]
      rw [e1, Finset.sum_singleton]
      have s1 : ∑ y ∈ W \ A, qm A a0 m a0 y = ∑ x ∈ A, ∑ y ∈ W \ A, m x y := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun v hv => qm1 (nev aW hv).symm
      have s2 : M (W \ A) (qm A a0 m) = M (W \ A) m :=
        Finset.sum_congr rfl fun u hu => Finset.sum_congr rfl fun v hv =>
          qm3 (nev aW hu) (nev aW hv) H.diag
      rw [s1, s2]; unfold M; rw [Finset.sum_singleton, Finset.sum_singleton, q0]; ring
    have h2 := nnS A A
    rw [Finset.card_insert_of_notMem aW, h1, MW]
    unfold M at h2 ⊢; push_cast; omega)
  have hdis : ∀ y, ∃ h : V → ℤ, (∀ z, 0 ≤ h z ∧ h z ≤ m z y) ∧
      (y ∈ W \ A → ∑ z ∈ A, h z = f1 a0 y) := by
    intro y
    by_cases hy : y ∈ W \ A
    · have h1 := p1 a0 (Finset.mem_insert_self _ _) y (Finset.mem_insert_of_mem hy)
      rw [qm1 (nev aW hy).symm] at h1
      obtain ⟨h, h2, h3⟩ := distr A (fun z => m z y) (fun z => H.nn z y) (f1 a0 y) (p0 _ _)
        (by have := p0 y a0; omega)
      exact ⟨h, h2, fun _ => h3⟩
    · exact ⟨fun _ => 0, fun z => ⟨le_rfl, H.nn z y⟩, fun h => absurd h hy⟩
  choose h hb hs using hdis
  have hs' : ∀ y ∈ W \ A, ∑ z ∈ A, (m z y - h y z) = f1 y a0 := by
    intro y hy
    have h1 := p1 a0 (Finset.mem_insert_self _ _) y (Finset.mem_insert_of_mem hy)
    rw [qm1 (nev aW hy).symm] at h1
    rw [Finset.sum_sub_distrib, hs y hy]; omega
  let a2 : V → ℤ := fun x => a x + ∑ y ∈ W \ A, h y x
  let b2 : V → ℤ := fun x => b x + ∑ y ∈ W \ A, (m x y - h y x)
  have ab2 : ∀ x, a2 x + b2 x = a x + b x + ∑ y ∈ W \ A, m x y := by
    intro x; simp only [a2, b2, Finset.sum_sub_distrib]; ring
  have DB : ∀ B ⊆ A, D A m a2 b2 B = D W m a b B := by
    intro B hB
    unfold D
    simp only [ab2, Finset.sum_add_distrib]
    have e1 : W \ B = (A \ B) ∪ (W \ A) := by
      ext x; have := @hA x; have := @hB x
      simp only [Finset.mem_sdiff, Finset.mem_union]; tauto
    have e2 : Disjoint (A \ B) (W \ A) := by
      rw [Finset.disjoint_left]; intro x h h'
      exact (Finset.mem_sdiff.mp h').2 (Finset.mem_sdiff.mp h).1
    rw [e1]; simp only [Finset.sum_union e2, Finset.sum_add_distrib]; ring
  have H2 : Hyp k A m a2 b2 t v0 := by
    refine ⟨H.sym, H.diag, H.nn, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro x; exact add_nonneg (H.an x) (Finset.sum_nonneg fun y _ => (hb y x).1)
    · intro x
      refine add_nonneg (H.bn x) (Finset.sum_nonneg fun y _ => ?_)
      have := hb y x; omega
    · intro x hx
      obtain ⟨j, hj⟩ := H.par x (hA hx)
      refine ⟨j, ?_⟩
      have := ab2 x
      rw [hj, sum_split hA]; linear_combination -this
    · obtain ⟨j, hj⟩ := p2 a0 (Finset.mem_insert_self _ _)
      rw [Finset.sum_insert aW] at hj
      refine ⟨-j, ?_⟩
      have h1 : ∑ x ∈ A, (a2 x - b2 x) = ∑ x ∈ A, a x - ∑ x ∈ A, b x +
          ∑ y ∈ W \ A, (f1 a0 y - f1 y a0) := by
        have : ∀ y ∈ W \ A, f1 a0 y - f1 y a0 = ∑ z ∈ A, h y z - ∑ z ∈ A, (m z y - h y z) :=
          fun y hy => by rw [hs y hy, hs' y hy]
        rw [Finset.sum_congr rfl this, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
          Finset.sum_comm (s := W \ A), Finset.sum_comm (s := W \ A)]
        simp only [a2, b2, Finset.sum_add_distrib]; ring
      have w : ∀ g, qw A a0 g a0 = ∑ x ∈ A, g x := fun g => ite_eq_left rfl
      rw [w, w, w] at hj
      rw [h1]; linear_combination -hj
    · obtain ⟨j, hj⟩ := par_sum H hA
      obtain ⟨j', hj'⟩ := N_par hk (∑ x ∈ A, t x)
      have : ∑ x ∈ A, (a2 x + b2 x) = D W m a b A := by
        simp only [ab2]; unfold D; rw [Finset.sum_add_distrib]; ring
      rw [this]; omega
    · intro B hB ne nB
      rw [DB B hB]
      exact H.two B (hB.trans hA) ne (fun h => nW (Finset.Subset.antisymm hA (h ▸ hB)))
  obtain ⟨f2, q0, q1, q2⟩ := ih _ _ _ _ _ _ H2 (by
    have h2 := nnS A (W \ A)
    have h3 := nnS (W \ A) (W \ A)
    rw [MW]; unfold M at h3 ⊢; omega)
  refine ⟨fun u v => if u ∈ A then (if v ∈ A then f2 u v else h v u) else
    if v ∈ A then m v u - h u v else f1 u v, ?_, ?_, ?_⟩
  · intro u v; dsimp only
    have := hb u v; have := hb v u; have := q0 u v; have := p0 u v
    split_ifs <;> omega
  · intro u hu v hv; dsimp only
    by_cases h1 : u ∈ A <;> by_cases h2 : v ∈ A <;> simp only [h1, h2, ite_true, ite_false]
    · exact q1 u h1 v h2
    · ring
    · rw [H.sym u v]; ring
    · have hu' : u ∈ W \ A := Finset.mem_sdiff.mpr ⟨hu, h1⟩
      have hv' : v ∈ W \ A := Finset.mem_sdiff.mpr ⟨hv, h2⟩
      rw [p1 u (Finset.mem_insert_of_mem hu') v (Finset.mem_insert_of_mem hv'),
        qm3 (nev aW hu') (nev aW hv') H.diag]
  · intro x hx
    rw [sum_split hA]
    by_cases h1 : x ∈ A
    · obtain ⟨j, hj⟩ := q2 x h1
      refine ⟨j, ?_⟩
      have s1 : ∑ y ∈ A, ((if x ∈ A then (if y ∈ A then f2 x y else h y x) else
          if y ∈ A then m y x - h x y else f1 x y) - (if y ∈ A then (if x ∈ A then f2 y x else h x y)
          else if x ∈ A then m x y - h y x else f1 y x)) = ∑ y ∈ A, (f2 x y - f2 y x) :=
        Finset.sum_congr rfl fun y hy => by simp only [h1, hy, ite_true]
      have s2 : ∑ y ∈ W \ A, ((if x ∈ A then (if y ∈ A then f2 x y else h y x) else
          if y ∈ A then m y x - h x y else f1 x y) - (if y ∈ A then (if x ∈ A then f2 y x else h x y)
          else if x ∈ A then m x y - h y x else f1 y x)) = ∑ y ∈ W \ A, (h y x - (m x y - h y x)) :=
        Finset.sum_congr rfl fun y hy => by
          simp only [h1, (Finset.mem_sdiff.mp hy).2, ite_true, ite_false]
      rw [s1, s2, hj, Finset.sum_sub_distrib]
      simp only [a2, b2]; ring
    · have hx' : x ∈ W \ A := Finset.mem_sdiff.mpr ⟨hx, h1⟩
      obtain ⟨j, hj⟩ := p2 x (Finset.mem_insert_of_mem hx')
      have hxa : x ≠ a0 := fun h => aW (h ▸ hx')
      have w : ∀ g, qw A a0 g x = g x := fun g => ite_eq_right hxa
      rw [w, w, w, Finset.sum_insert aW] at hj
      refine ⟨j, ?_⟩
      have s1 : ∑ y ∈ A, ((if x ∈ A then (if y ∈ A then f2 x y else h y x) else
          if y ∈ A then m y x - h x y else f1 x y) - (if y ∈ A then (if x ∈ A then f2 y x else h x y)
          else if x ∈ A then m x y - h y x else f1 y x)) = f1 x a0 - f1 a0 x := by
        rw [← hs x hx', ← hs' x hx', ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun y hy => by simp only [h1, hy, ite_true, ite_false]
      have s2 : ∑ y ∈ W \ A, ((if x ∈ A then (if y ∈ A then f2 x y else h y x) else
          if y ∈ A then m y x - h x y else f1 x y) - (if y ∈ A then (if x ∈ A then f2 y x else h x y)
          else if x ∈ A then m x y - h y x else f1 y x)) = ∑ y ∈ W \ A, (f1 x y - f1 y x) :=
        Finset.sum_congr rfl fun y hy => by
          simp only [h1, (Finset.mem_sdiff.mp hy).2, ite_false]
      rw [s1, s2, hj]
end FileC

section FileF
variable {V : Type*} [DecidableEq V] {k : ℕ} {W : Finset V} {m : V → V → ℤ} {a b t : V → ℤ}

lemma N_zero (hk : 0 < k) {z : ℤ} (h : N k z = 0) : ∃ j, z = 2 * k * j := by
  obtain ⟨-, -, ⟨j, hj⟩ | ⟨j, hj⟩⟩ := N_spec hk z <;> exact ⟨j, by rw [h] at hj; linarith⟩

/-- a vertex with wanted excess `0` whose edges all go to one other vertex can be removed -/
lemma leaf_remove {x y : V} (hk : 0 < k) (H : Hyp k W m a b t x)
    (ih : IH V k (W.card + M W m)) (hx : x ∈ W) (hy : y ∈ W) (n0 : N k (t x) = 0) (xy : y ≠ x)
    (a0 : a x = 0) (b0 : b x = 0) (hz : ∀ z ∈ W, z ≠ y → m x z = 0) : Con k W m a b t := by
  obtain ⟨c, hc⟩ := N_zero hk n0
  have sW : ∑ z ∈ W, m x z = m x y := Finset.sum_eq_single y hz (fun h => absurd hy h)
  obtain ⟨d, hd⟩ : ∃ d, m x y = 2 * d := by
    obtain ⟨j, hj⟩ := H.par x hx
    rw [sW, a0, b0, hc] at hj
    exact ⟨k * c - j, by linarith⟩
  have d0 : 0 ≤ d := by have := H.nn x y; omega
  have hy' : y ∈ W.erase x := Finset.mem_erase.mpr ⟨xy, hy⟩
  have hz' : ∀ z ∈ W, z ≠ y → m z x = 0 := fun z h1 h2 => by rw [H.sym]; exact hz z h1 h2
  have sd : ∀ A ⊆ W.erase x, W \ A = insert x (W.erase x \ A) := by
    intro A hA; ext z
    simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]
    by_cases h : z = x
    · subst h; simp [hx]; exact fun h => by have := hA h; simp at this
    · simp [h]
  have xn : ∀ A : Finset V, x ∉ W.erase x \ A := fun A h => by simp at h
  have H' : Hyp k (W.erase x) m a b t x := by
    refine ⟨H.sym, H.diag, H.nn, H.an, H.bn, ?_, ?_, ?_, ?_⟩
    · intro u hu
      have hu' := Finset.mem_erase.mp hu
      obtain ⟨j, hj⟩ := H.par u hu'.2
      rw [← Finset.add_sum_erase _ _ hx] at hj
      by_cases h : u = y
      · subst h; exact ⟨j + d, by rw [hj, H.sym u x, hd]; ring⟩
      · exact ⟨j, by rw [hj, hz' u hu'.2 h]; ring⟩
    · obtain ⟨j, hj⟩ := H.tot
      rw [← Finset.add_sum_erase _ _ hx, ← Finset.add_sum_erase _ _ hx, a0, b0, hc] at hj
      exact ⟨j - c, by linear_combination hj⟩
    · have h := H.one
      rw [← Finset.add_sum_erase _ _ hx, ← Finset.add_sum_erase _ _ hx, a0, b0,
        N_congr (y := ∑ u ∈ W.erase x, t u) (j := c) (by rw [hc]; ring)] at h
      linarith
    · intro A hA ne nW
      have xA : x ∉ A := fun h => by have := hA h; simp at this
      have hAW := hA.trans (Finset.erase_subset _ _)
      left
      by_cases h : y ∈ A
      · have h1 : insert x A ≠ W := fun e => nW (by rw [← e, Finset.erase_insert xA])
        have e2 : W \ insert x A = W.erase x \ A := by
          rw [Finset.sdiff_insert, sd A hA, Finset.erase_insert (xn A)]
        have e3 : D W m a b (insert x A) = D (W.erase x) m a b A := by
          unfold D
          rw [e2, Finset.sum_insert xA, Finset.sum_insert xA, a0, b0]
          have : ∑ z ∈ W.erase x \ A, m x z = 0 := Finset.sum_eq_zero fun z hz1 => by
            rw [Finset.mem_sdiff, Finset.mem_erase] at hz1
            exact hz z hz1.1.2 (fun e => hz1.2 (e ▸ h))
          rw [this]; ring
        rcases H.two (insert x A) (Finset.insert_subset hx hAW) (Finset.insert_nonempty _ _) h1
          with g | g
        · rw [e3, Finset.sum_insert xA, N_congr (y := ∑ u ∈ A, t u) (j := c) (by rw [hc]; ring)] at g
          exact g
        · exfalso
          have : y ∈ ({x} : Finset V) := g.1 ▸ Finset.mem_insert_of_mem h
          exact xy (by simpa using this)
      · have e3 : D W m a b A = D (W.erase x) m a b A := by
          unfold D
          rw [sd A hA]
          congr 1
          refine Finset.sum_congr rfl fun u hu => ?_
          rw [Finset.sum_insert (xn A), hz' u (hAW hu) (fun e => h (e ▸ hu)), zero_add]
        rcases H.two A hAW ne (fun e => xA (e ▸ hx)) with g | g
        · rwa [e3] at g
        · exact absurd (g.1 ▸ Finset.mem_singleton_self x) xA
  have cl := Finset.card_erase_lt_of_mem hx
  obtain ⟨f, f0, f1, f2⟩ := ih _ _ _ _ _ _ H' (by
    have h1 := M_split (A := {x}) (by simpa using hx) H.sym
    have h2 : 0 ≤ ∑ u ∈ ({x} : Finset V), ∑ y ∈ W \ {x}, m u y :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => H.nn _ _
    have h3 : 0 ≤ M {x} m := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => H.nn _ _
    rw [Finset.sdiff_singleton_eq_erase] at h1
    rw [Finset.sdiff_singleton_eq_erase] at h2
    omega)
  refine ⟨fun u v => if u = x ∨ v = x then d * E x y u v else f u v, ?_, ?_, ?_⟩
  · intro u v; dsimp only; split_ifs
    · exact mul_nonneg d0 (E_nn _ _ _ _)
    · exact f0 _ _
  · intro u hu v hv; dsimp only
    by_cases h1 : u = x
    · subst h1
      rw [ite_eq_left (Or.inl rfl), ite_eq_left (Or.inr rfl), E_sym u y v u]
      by_cases h2 : v = y
      · subst h2; rw [hd]; simp [E, e, xy.symm]; ring
      · rw [hz v hv h2]
        by_cases h3 : v = u
        · subst h3; simp [E, e, xy.symm]
        · simp [E, e, h2, h3]
    · by_cases h2 : v = x
      · subst h2
        rw [ite_eq_left (Or.inr rfl), ite_eq_left (Or.inl rfl), E_sym v y v u]
        by_cases h2 : u = y
        · subst h2; rw [H.sym, hd]; simp [E, e, xy.symm, xy]; ring
        · rw [hz' u hu h2]; simp [E, e, h2, h1]
      · rw [ite_eq_right (by tauto), ite_eq_right (by tauto)]
        exact f1 u (Finset.mem_erase.mpr ⟨h1, hu⟩) v (Finset.mem_erase.mpr ⟨h2, hv⟩)
  · intro u hu; dsimp only
    by_cases h1 : u = x
    · refine ⟨-c, ?_⟩
      rw [Finset.sum_eq_zero, h1, a0, b0, hc]
      · ring
      · intro v _
        rw [ite_eq_left (Or.inl h1), ite_eq_left (Or.inr h1), E_sym x y v u, sub_self]
    · obtain ⟨j, hj⟩ := f2 u (Finset.mem_erase.mpr ⟨h1, hu⟩)
      refine ⟨j, ?_⟩
      rw [← Finset.add_sum_erase _ _ hx, ite_eq_left (Or.inr rfl), ite_eq_left (Or.inl rfl),
        E_sym x y x u, sub_self, zero_add, ← hj]
      refine Finset.sum_congr rfl fun v hv => ?_
      have hv' := (Finset.mem_erase.mp hv).1
      rw [ite_eq_right (by tauto), ite_eq_right (by tauto)]

/-- vertices with wanted excess `0` -/
lemma zero_step {x : V} (k0 : 0 < k) (H : Hyp k W m a b t x) (S : Sl k W m a b t)
    (ih : IH V k (W.card + M W m)) (c2 : 2 ≤ W.card) (hx : x ∈ W) (n0 : N k (t x) = 0) :
    Con k W m a b t := by
  have ax := H.an x
  have bx := H.bn x
  have ne : ∀ y, 1 ≤ m x y → x ≠ y := by rintro y h rfl; rw [H.diag] at h; omega
  by_cases h1 : ∃ y ∈ W, 1 ≤ m x y
  · obtain ⟨y, hy, m1⟩ := h1
    by_cases h2 : 1 ≤ b x
    · exact split_in H S ih hx hy n0 (ne y m1) m1 h2
    by_cases h3 : 1 ≤ a x
    · exact Con.rev (split_in H.rev S.rev ih hx hy (by rw [N_neg]; exact n0) (ne y m1) m1 h3)
    by_cases h4 : ∃ z ∈ W, z ≠ y ∧ 1 ≤ m x z
    · obtain ⟨z, hz, zy, m2⟩ := h4
      exact split_pair H S ih hx hy hz n0 (ne y m1) (ne z m2) zy.symm m1 m2
    · push Not at h4
      exact leaf_remove k0 H ih hx hy n0 (ne y m1).symm (by omega) (by omega) fun z hz hzy => by
        have := h4 z hz hzy; have := H.nn x z; omega
  · push Not at h1
    have hm : ∀ z ∈ W, m x z = 0 := fun z hz => by
      have := h1 z hz; have := H.nn x z; omega
    obtain ⟨y, hy, yx⟩ := Finset.exists_mem_ne (by omega : 1 < W.card) x
    by_cases h2 : a x + b x = 0
    · exact leaf_remove k0 H ih hx hy n0 yx (by omega) (by omega) fun z hz _ => hm z hz
    · exfalso
      have hB : (W \ {x}).Nonempty := ⟨y, by simp [hy, yx]⟩
      have hs : ({x} : Finset V) ⊆ W := by simpa using hx
      obtain ⟨c, hc⟩ := N_zero k0 n0
      have h3 := H.one
      rw [sum_split hs, sum_split hs, Finset.sum_singleton, Finset.sum_singleton,
        N_congr (y := ∑ u ∈ W \ {x}, t u) (j := c) (by rw [hc]; ring)] at h3
      rcases H.two (W \ {x}) Finset.sdiff_subset hB (fun h => by
        have := h.symm ▸ hx; simp at this) with g | g
      · have : D W m a b (W \ {x}) = ∑ u ∈ W \ {x}, (a u + b u) := by
          unfold D
          rw [Finset.sdiff_sdiff_eq_self hs, Finset.sum_eq_zero, zero_add]
          intro u hu
          rw [Finset.sum_singleton, H.sym]; exact hm u (Finset.mem_sdiff.mp hu).1
        omega
      · have : x ∈ W \ {x} := by rw [g.1]; exact Finset.mem_singleton_self x
        simp at this
end FileF

section FileG
variable {V : Type*} [DecidableEq V] {k : ℕ} {W : Finset V} {m : V → V → ℤ} {a b t : V → ℤ}

lemma Hyp.strict {v0 : V} (H : Hyp k W m a b t v0) (nz : ∀ x ∈ W, N k (t x) ≠ 0) {A : Finset V}
    (hA : A ⊆ W) (ne : A.Nonempty) (nW : A ≠ W) :
    2 * k - 2 + N k (∑ x ∈ A, t x) ≤ D W m a b A := by
  rcases H.two A hA ne nW with g | g
  · exact g
  · have : v0 ∈ W := hA (by rw [g.1]; exact Finset.mem_singleton_self _)
    exact absurd g.2 (nz v0 this)

/-- without the outer vertex the graph is connected -/
lemma conn {v0 : V} (hk : 3 ≤ k) (H : Hyp k W m a b t v0) (nz : ∀ x ∈ W, N k (t x) ≠ 0)
    {A : Finset V} (hA : A ⊆ W) (ne : A.Nonempty) (nW : A ≠ W) :
    ∃ x ∈ A, ∃ y ∈ W \ A, 1 ≤ m x y := by
  by_contra hcon
  push Not at hcon
  have z : ∀ x ∈ A, ∀ y ∈ W \ A, m x y = 0 := fun x hx y hy => by
    have := hcon x hx y hy; have := H.nn x y; omega
  have ne' : (W \ A).Nonempty := by
    rw [Finset.sdiff_nonempty]; exact fun h => nW (Finset.Subset.antisymm hA h)
  have h1 := H.strict nz hA ne nW
  have h2 := H.strict nz (A := W \ A) Finset.sdiff_subset ne' (fun h => by
    obtain ⟨x, hx⟩ := ne
    have := h.symm ▸ hA hx; exact (Finset.mem_sdiff.mp this).2 hx)
  have h3 := H.one
  rw [sum_split hA, sum_split hA t] at h3
  have h4 := N_add (by omega : 0 < k) (∑ x ∈ A, t x) (∑ x ∈ W \ A, t x)
  have e1 : D W m a b A = ∑ x ∈ A, (a x + b x) := by
    unfold D
    rw [Finset.sum_eq_zero fun x hx => Finset.sum_eq_zero fun y hy => z x hx y hy, zero_add]
  have e2 : D W m a b (W \ A) = ∑ x ∈ W \ A, (a x + b x) := by
    unfold D
    rw [Finset.sdiff_sdiff_eq_self hA, Finset.sum_eq_zero fun x hx => Finset.sum_eq_zero fun y hy => by
      rw [H.sym]; exact z y hy x hx, zero_add]
  omega

lemma M_E {x y : V} (hx : x ∈ W) (hy : y ∈ W) : M W (fun u v => - E x y u v) = -2 := by
  unfold M
  simp only [Finset.sum_neg_distrib, degE hx hy, Finset.sum_add_distrib, sum_ei, i_mem hx, i_mem hy]
  norm_num

/-- an edge can be routed through the outer vertex if that one has small degree -/
lemma through {v0 x y : V} (hk : 3 ≤ k) (H : Hyp k W m a b t v0) (nz : ∀ x ∈ W, N k (t x) ≠ 0)
    (ih : IH V k (W.card + M W m)) (hx : x ∈ W) (hy : y ∈ W) (m1 : 1 ≤ m x y)
    (small : ∑ x ∈ W, (a x + b x) ≤ k - 1) : Con k W m a b t := by
  have xy : x ≠ y := by rintro rfl; rw [H.diag] at m1; omega
  have H' : Hyp k W (fun u v => m u v + - E x y u v) (fun u => a u + e x u) (fun u => b u + e y u)
      t v0 := by
    have s1 : ∀ A : Finset V, ∑ u ∈ A, (a u + e x u + (b u + e y u)) =
        ∑ u ∈ A, (a u + b u) + i A x + i A y := by
      intro A; simp only [Finset.sum_add_distrib, sum_ei]; ring
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro u v; rw [H.sym u v, E_sym x y]
    · intro u; simp only [H.diag, E_diag xy]; norm_num
    · intro u v
      have := E_le xy H.sym H.nn m1 u v
      omega
    · intro u; have := H.an u; have := e_cases x u; omega
    · intro u; have := H.bn u; have := e_cases y u; omega
    · intro u hu
      obtain ⟨j, hj⟩ := H.par u hu
      refine ⟨j, ?_⟩
      rw [Finset.sum_add_distrib, Finset.sum_neg_distrib, degE hx hy, hj]; ring
    · obtain ⟨j, hj⟩ := H.tot
      refine ⟨j, ?_⟩
      rw [hj]
      simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, sum_ei, i_mem hx, i_mem hy]; ring
    · rw [s1, i_mem hx, i_mem hy]
      have := (N_spec (by omega : 0 < k) (∑ u ∈ W, t u)).1
      omega
    · intro A hA ne nW
      left
      have := H.strict nz hA ne nW
      rw [D_add W m (fun u v => - E x y u v) a (e x) b (e y) A]
      simp only [Finset.sum_neg_distrib, cutE hx hy, Finset.sum_add_distrib, sum_ei]
      by_cases h1 : x ∈ A <;> by_cases h2 : y ∈ A <;>
        simp only [i, h1, h2, ite_true, ite_false] <;> omega
  obtain ⟨f, f0, f1, f2⟩ := ih W _ _ _ t v0 H' (by rw [M_add, M_E hx hy]; omega)
  refine Con_lift (δ := fun u v => - E x y u v) (α := e x) (β := e y) (θ := fun _ => 0) (f := f)
    (h := fun u v => e x u * e y v) ?_ f1 ?_ ?_ ?_
  · intro u v
    have := f0 u v
    rcases e_cases x u with h | h <;> rcases e_cases y v with h' | h' <;> rw [h, h'] <;> omega
  · simpa using f2
  · intro u _ v _; simp only [E]; ring
  · intro u _
    simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
      sum_ei, i_mem hx, i_mem hy]; ring

/-- an edge between vertices with wanted excesses of opposite signs can be directed -/
lemma opposite {v0 x y : V} (hk : 0 < k) (H : Hyp k W m a b t v0) (S : Sl k W m a b t)
    (nz : ∀ x ∈ W, N k (t x) ≠ 0) (ih : IH V k (W.card + M W m)) (hx : x ∈ W) (hy : y ∈ W)
    (m1 : 1 ≤ m x y) (px : N k (t x - 1) = N k (t x) - 1) (py : N k (t y + 1) = N k (t y) - 1) :
    Con k W m a b t := by
  have xy : x ≠ y := by rintro rfl; rw [H.diag] at m1; omega
  have s1 : ∀ A : Finset V, ∑ u ∈ A, (t u + (e y u - e x u)) =
      ∑ u ∈ A, t u + (i A y - i A x) := by
    intro A; simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, sum_ei]
  have H' : Hyp k W (fun u v => m u v + - E x y u v) a b (fun u => t u + (e y u - e x u)) v0 := by
    refine ⟨?_, ?_, ?_, H.an, H.bn, ?_, ?_, ?_, ?_⟩
    · intro u v; rw [H.sym u v, E_sym x y]
    · intro u; simp only [H.diag, E_diag xy]; norm_num
    · intro u v
      have := E_le xy H.sym H.nn m1 u v
      omega
    · intro u hu
      obtain ⟨j, hj⟩ := H.par u hu
      refine ⟨j + e y u, ?_⟩
      rw [Finset.sum_add_distrib, Finset.sum_neg_distrib, degE hx hy, hj]; ring
    · rw [s1, i_mem hx, i_mem hy, sub_self, add_zero]; exact H.tot
    · rw [s1, i_mem hx, i_mem hy, sub_self, add_zero]; exact H.one
    · intro A hA ne nW
      left
      have hD := D_add W m (fun u v => - E x y u v) a (fun _ => 0) b (fun _ => 0) A
      simp only [add_zero, Finset.sum_const_zero, Finset.sum_neg_distrib, cutE hx hy] at hD
      rw [hD, s1]
      by_cases c : 2 ≤ A.card
      · have h1 := S A hA c nW
        have h2 := N_step hk (∑ u ∈ A, t u)
        by_cases h3 : x ∈ A <;> by_cases h4 : y ∈ A <;>
          simp only [i, h3, h4, ite_true, ite_false]
        · simp only [sub_self, add_zero]; omega
        · rw [show (0 : ℤ) - 1 = -1 from rfl, ← sub_eq_add_neg]; omega
        · rw [sub_zero]; omega
        · simp only [sub_self, add_zero]; omega
      · obtain ⟨w, rfl⟩ := Finset.card_eq_one.mp (by have := ne.card_pos; omega : A.card = 1)
        have h1 := H.strict nz hA ne nW
        rw [Finset.sum_singleton] at h1 ⊢
        by_cases h3 : w = x
        · subst h3
          rw [i_mem (Finset.mem_singleton_self w), i_not (x := y) (by simpa using xy.symm),
            zero_sub, ← sub_eq_add_neg, px]; omega
        · by_cases h4 : w = y
          · subst h4
            rw [i_mem (Finset.mem_singleton_self w), i_not (x := x) (by simpa using xy),
              sub_zero, py]; omega
          · rw [i_not (x := y) (by simpa using Ne.symm h4), i_not (x := x) (by simpa using Ne.symm h3),
              sub_self, add_zero]; omega
  obtain ⟨f, f0, f1, f2⟩ := ih W _ _ _ _ v0 H' (by rw [M_add, M_E hx hy]; omega)
  refine Con_lift (δ := fun u v => - E x y u v) (α := fun _ => 0) (β := fun _ => 0)
    (θ := fun u => e y u - e x u) (f := f) (h := fun u v => e x u * e y v) ?_ f1 ?_ ?_ ?_
  · intro u v
    have := f0 u v
    rcases e_cases x u with h | h <;> rcases e_cases y v with h' | h' <;> rw [h, h'] <;> omega
  · simpa using f2
  · intro u _ v _; simp only [E]; ring
  · intro u _
    simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
      sum_ei, i_mem hx, i_mem hy]; ring

/-- positive residues -/
def Pos (k : ℕ) (z : ℤ) : Prop := ∃ r j : ℤ, 0 < r ∧ r ≤ k ∧ z = r + 2 * k * j

lemma pos_or {z : ℤ} (hk : 0 < k) (h : N k z ≠ 0) : Pos k z ∨ Pos k (-z) := by
  obtain ⟨h0, h1, ⟨j, hj⟩ | ⟨j, hj⟩⟩ := N_spec hk z
  · exact Or.inl ⟨N k z, j, by omega, h1, hj⟩
  · exact Or.inr ⟨N k z, -j, by omega, h1, by linear_combination -hj⟩

lemma Pos.sub {z : ℤ} (h : Pos k z) : N k (z - 1) = N k z - 1 := by
  obtain ⟨r, j, h0, h1, rfl⟩ := h
  rw [N_congr (y := r - 1) (j := j) (by ring), N_congr (y := r) (j := j) rfl,
    N_small (by omega) (by omega), N_small (by omega) h1]

lemma Pos.add {z : ℤ} (h : Pos k (-z)) : N k (z + 1) = N k z - 1 := by
  have := h.sub
  rwa [N_neg, show -z - 1 = -(z + 1) by ring, N_neg] at this

/-- Part one of the proof. -/
lemma partI {v0 : V} (hk : 3 ≤ k) (H : Hyp k W m a b t v0) (ih : IH V k (W.card + M W m))
    (c2 : 2 ≤ W.card) : Con k W m a b t ∨ (Sl k W m a b t ∧ (k : ℤ) ≤ ∑ x ∈ W, (a x + b x) ∧
      (∀ x ∈ W, N k (t x) ≠ 0) ∧
      ((∀ x ∈ W, Pos k (t x) ∧ ¬ Pos k (- t x)) ∨ (∀ x ∈ W, Pos k (- t x) ∧ ¬ Pos k (t x)))) := by
  have k0 : 0 < k := by omega
  by_contra hcon
  rw [not_or] at hcon
  obtain ⟨nc, hcon⟩ := hcon
  have S : Sl k W m a b t := by
    intro A hA c nW
    by_contra h
    exact nc (contract k0 H ih hA c nW (not_le.mp h))
  have nz : ∀ x ∈ W, N k (t x) ≠ 0 := by
    by_contra h
    push Not at h
    obtain ⟨x, hx, n0⟩ := h
    by_cases h1 : v0 ∈ W ∧ N k (t v0) = 0
    · exact nc (zero_step k0 H S ih c2 h1.1 h1.2)
    · refine nc (zero_step (x := x) k0 { H with two := fun A hA ne nW => ?_ } S ih c2 hx n0)
      rcases H.two A hA ne nW with g | g
      · exact Or.inl g
      · exact absurd ⟨hA (by rw [g.1]; exact Finset.mem_singleton_self _), g.2⟩ h1
  have op : ∀ x ∈ W, ∀ y ∈ W, 1 ≤ m x y → Pos k (t x) → Pos k (- t y) → False :=
    fun x hx y hy m1 px py => nc (opposite k0 H S nz ih hx hy m1 px.sub py.add)
  have edge : ∀ x ∈ W, ∃ y ∈ W, 1 ≤ m x y := by
    intro x hx
    obtain ⟨x', hx', y, hy, h⟩ := conn hk H nz (A := {x}) (by simpa using hx) (by simp)
      (fun h => by rw [← h] at c2; simp at c2)
    rw [Finset.mem_singleton] at hx'
    subst hx'
    exact ⟨y, (Finset.mem_sdiff.mp hy).1, h⟩
  have excl : ∀ x ∈ W, Pos k (t x) → Pos k (- t x) → False := by
    intro x hx p q
    obtain ⟨y, hy, m1⟩ := edge x hx
    rcases pos_or k0 (nz y hy) with h | h
    · exact op y hy x hx (by rwa [H.sym]) h q
    · exact op x hx y hy m1 p h
  apply hcon
  refine ⟨S, ?_, nz, ?_⟩
  · by_contra h
    obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < W.card)
    obtain ⟨y, hy, m1⟩ := edge x hx
    exact nc (through hk H nz ih hx hy m1 (by omega))
  · classical
    by_cases h : ∃ x ∈ W, Pos k (t x)
    · left
      obtain ⟨x, hx, px⟩ := h
      have hP : W.filter (fun y => Pos k (t y)) = W := by
        by_contra hne
        obtain ⟨u, hu, v, hv, m1⟩ := conn hk H nz (Finset.filter_subset _ _)
          ⟨x, Finset.mem_filter.mpr ⟨hx, px⟩⟩ hne
        rw [Finset.mem_filter] at hu
        rw [Finset.mem_sdiff, Finset.mem_filter] at hv
        rcases pos_or k0 (nz v hv.1) with q | q
        · exact hv.2 ⟨hv.1, q⟩
        · exact op u hu.1 v hv.1 m1 hu.2 q
      intro y hy
      have p := (Finset.mem_filter.mp (hP.symm ▸ hy)).2
      exact ⟨p, excl y hy p⟩
    · right
      push Not at h
      intro y hy
      exact ⟨(pos_or k0 (nz y hy)).resolve_left (h y hy), h y hy⟩
end FileG

section FileJ
variable {V : Type*} [DecidableEq V] {k : ℕ} {W : Finset V} {m : V → V → ℤ} {a b t : V → ℤ}

lemma Pos.val {z : ℤ} (h : Pos k z) (h' : ¬ Pos k (-z)) :
    ∃ r j : ℤ, 0 < r ∧ r < k ∧ z = r + 2 * k * j ∧ N k z = r := by
  obtain ⟨r, j, h0, h1, rfl⟩ := h
  have h2 : r ≠ k := by
    rintro rfl
    exact h' ⟨k, -j - 1, by omega, le_rfl, by ring⟩
  exact ⟨r, j, h0, by omega, rfl, by rw [N_congr rfl, N_small (by omega) h1]⟩

lemma D_congr0 (A : Finset V) (α β : V → ℤ) :
    D W m (fun u => a u + α u) (fun u => b u + β u) A =
      D W m a b A + ∑ u ∈ A, (α u + β u) := by
  have := D_add W m (fun _ _ => 0) a α b β A
  simpa using this

/-- Part two of the proof: all wanted excesses are positive. -/
lemma partII {v0 : V} (hk : 3 ≤ k) (H : Hyp k W m a b t v0) (ih : IH V k (W.card + M W m))
    (ih2 : ∀ a' b' t' : V → ℤ, Hyp k W m a' b' t' v0 → ∑ x ∈ W, (a' x + b' x) <
      ∑ x ∈ W, (a x + b x) → Con k W m a' b' t')
    (c2 : 2 ≤ W.card) (S : Sl k W m a b t) (big : (k : ℤ) ≤ ∑ x ∈ W, (a x + b x))
    (nz : ∀ x ∈ W, N k (t x) ≠ 0) (pos : ∀ x ∈ W, Pos k (t x) ∧ ¬ Pos k (- t x)) :
    Con k W m a b t := by
  have k0 : 0 < k := by omega
  have single : ∀ A : Finset V, A.Nonempty → ¬ 2 ≤ A.card → ∃ w, A = {w} := fun A ne c =>
    Finset.card_eq_one.mp (by have := ne.card_pos; omega)
  by_cases h1 : ∃ x ∈ W, 1 ≤ a x
  · obtain ⟨x, hx, a1⟩ := h1
    have s1 : ∀ A : Finset V, ∑ u ∈ A, (t u + - e x u) = ∑ u ∈ A, t u - i A x := by
      intro A; simp only [Finset.sum_add_distrib, Finset.sum_neg_distrib, sum_ei]; ring
    have s2 : ∀ A : Finset V, ∑ u ∈ A, (a u + - e x u + b u) = ∑ u ∈ A, (a u + b u) - i A x := by
      intro A; simp only [Finset.sum_add_distrib, Finset.sum_neg_distrib, sum_ei]; ring
    have H' : Hyp k W m (fun u => a u + - e x u) b (fun u => t u + - e x u) v0 := by
      refine ⟨H.sym, H.diag, H.nn, ?_, H.bn, ?_, ?_, ?_, ?_⟩
      · intro u
        have := H.an u
        unfold e; split_ifs with h
        · subst h; omega
        · omega
      · intro u hu
        obtain ⟨j, hj⟩ := H.par u hu
        exact ⟨j, by rw [hj]; ring⟩
      · obtain ⟨j, hj⟩ := H.tot
        refine ⟨j, ?_⟩
        rw [s1, hj]
        simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_neg_distrib, sum_ei]
        ring
      · rw [s1, s2, i_mem hx]
        have h2 := (N_step k0 (∑ u ∈ W, t u - 1)).1
        rw [sub_add_cancel] at h2
        have := H.one
        omega
      · intro A hA ne nW
        left
        have hD := D_congr0 (W := W) (m := m) (a := a) (b := b) A (fun u => - e x u) (fun _ => 0)
        simp only [add_zero, Finset.sum_neg_distrib, sum_ei] at hD
        rw [hD, s1]
        have h3 := H.strict nz hA ne nW
        by_cases h4 : x ∈ A
        · rw [i_mem h4]
          by_cases c : 2 ≤ A.card
          · have := S A hA c nW
            have := (N_step k0 (∑ u ∈ A, t u)).2
            omega
          · obtain ⟨w, rfl⟩ := single A ne c
            rw [Finset.mem_singleton] at h4
            subst h4
            rw [Finset.sum_singleton] at h3 ⊢
            rw [(pos x hx).1.sub]; omega
        · rw [i_not h4, sub_zero]; omega
    obtain ⟨f, f0, f1, f2⟩ := ih2 _ _ _ H' (by rw [s2, i_mem hx]; omega)
    refine Con_lift (δ := fun _ _ => 0) (α := fun u => - e x u) (β := fun _ => 0)
      (θ := fun u => - e x u) (f := f) (h := fun _ _ => 0) ?_ ?_ ?_ ?_ ?_
    · intro u v; simpa using f0 u v
    · simpa using f1
    · simpa using f2
    · simp
    · intro u _; simp
  · push Not at h1
    have az : ∀ x ∈ W, a x = 0 := fun x hx => by have := h1 x hx; have := H.an x; omega
    obtain ⟨n, hn⟩ : ∃ n, n = ∑ x ∈ W, (a x + b x) := ⟨_, rfl⟩
    have nb : n = ∑ x ∈ W, b x := by
      rw [hn]; exact Finset.sum_congr rfl fun x hx => by rw [az x hx, zero_add]
    obtain ⟨j0, hj0⟩ := H.tot
    have ht : ∑ x ∈ W, t x = - n + 2 * k * j0 := by
      rw [hj0, nb, ← Finset.sum_neg_distrib]
      congr 1; exact Finset.sum_congr rfl fun x hx => by rw [az x hx, zero_sub]
    have one := H.one
    rw [← hn, N_congr ht, N_neg] at one
    rw [← hn] at big
    have n2 : n < 2 * k := by
      by_contra h
      have h2 := N_le_nn (r := n - 2 * k) k0 (by omega)
      rw [N_congr (x := n - 2 * k) (y := n) (j := -1) (by ring)] at h2
      omega
    obtain ⟨x, hx, b1⟩ : ∃ x ∈ W, 1 ≤ b x := by
      by_contra h
      push Not at h
      have : ∑ x ∈ W, b x ≤ 0 := Finset.sum_nonpos fun x hx => by have := h x hx; omega
      omega
    obtain ⟨r, j, r0, r1, hr, Nr⟩ := (pos x hx).1.val (pos x hx).2
    have s1 : ∀ A : Finset V, ∑ u ∈ A, (t u + k * e x u) = ∑ u ∈ A, t u + k * i A x := by
      intro A; simp only [Finset.sum_add_distrib, ← Finset.mul_sum, sum_ei]
    have s2 : ∀ A : Finset V, ∑ u ∈ A, (a u + (k - 1) * e x u + (b u + - e x u)) =
        ∑ u ∈ A, (a u + b u) + (k - 2) * i A x := by
      intro A; simp only [Finset.sum_add_distrib, Finset.sum_neg_distrib, ← Finset.mul_sum, sum_ei]
      ring
    have tx : t x + k * e x x = - (k - r) + 2 * k * (j + 1) := by rw [e_self, hr]; ring
    have H' : Hyp k W m (fun u => a u + (k - 1) * e x u) (fun u => b u + - e x u)
        (fun u => t u + k * e x u) v0 := by
      refine ⟨H.sym, H.diag, H.nn, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro u
        have := H.an u
        rcases e_cases x u with h | h <;> rw [h] <;> omega
      · intro u
        have := H.bn u
        unfold e; split_ifs with h
        · subst h; omega
        · omega
      · intro u hu
        obtain ⟨j, hj⟩ := H.par u hu
        exact ⟨j + e x u, by rw [hj]; ring⟩
      · refine ⟨j0, ?_⟩
        rw [s1, hj0]
        simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_neg_distrib,
          ← Finset.mul_sum, sum_ei]
        ring
      · rw [s1, s2, i_mem hx, ht, ← hn, N_congr (y := -(n - k)) (j := j0) (by ring), N_neg,
          N_small (by omega) (by omega)]
        linarith
      · intro A hA ne nW
        left
        have hD := D_congr0 (W := W) (m := m) (a := a) (b := b) A (fun u => (k - 1) * e x u)
          (fun u => - e x u)
        simp only [Finset.sum_add_distrib, Finset.sum_neg_distrib, ← Finset.mul_sum, sum_ei] at hD
        rw [hD, s1]
        have h3 := H.strict nz hA ne nW
        by_cases h4 : x ∈ A
        · rw [i_mem h4, mul_one, mul_one]
          by_cases c : 2 ≤ A.card
          · have h5 := S A hA c nW
            have h6 := (N_spec k0 (∑ u ∈ A, t u)).1
            have h7 := (N_spec k0 (∑ u ∈ A, t u + k)).2.1
            omega
          · obtain ⟨w, rfl⟩ := single A ne c
            rw [Finset.mem_singleton] at h4
            subst h4
            rw [Finset.sum_singleton, Nr] at h3
            rw [e_self, mul_one] at tx
            rw [Finset.sum_singleton, N_congr tx, N_neg, N_small (by omega) (by omega)]; omega
        · rw [i_not h4]; simp only [mul_zero, add_zero, neg_zero]; omega
    have hC : Con k W m (fun u => a u + (k - 1) * e x u) (fun u => b u + - e x u)
        (fun u => t u + k * e x u) := by
      rcases partI hk H' ih c2 with h | ⟨-, -, -, h | h⟩
      · exact h
      · exfalso
        refine (h x hx).2 ⟨k - r, - (j + 1), by omega, by omega, ?_⟩
        rw [tx]; ring
      · exfalso
        obtain ⟨y, hy, yx⟩ := Finset.exists_mem_ne (by omega : 1 < W.card) x
        have := (h y hy).2
        rw [e_ne yx, mul_zero, add_zero] at this
        exact this (pos y hy).1
    obtain ⟨f, f0, f1, f2⟩ := hC
    refine Con_lift (δ := fun _ _ => 0) (α := fun u => (k - 1) * e x u) (β := fun u => - e x u)
      (θ := fun u => k * e x u) (f := f) (h := fun _ _ => 0) ?_ ?_ ?_ ?_ ?_
    · intro u v; simpa using f0 u v
    · simpa using f1
    · exact f2
    · simp
    · intro u _; simp only [sub_self, Finset.sum_const_zero]; ring

omit [DecidableEq V] in
lemma M_nonneg (nn : ∀ x y, 0 ≤ m x y) : 0 ≤ M W m :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => nn _ _

/-- one vertex -/
lemma small {v0 : V} (H : Hyp k W m a b t v0) (c : ¬ 2 ≤ W.card) : Con k W m a b t := by
  rcases W.eq_empty_or_nonempty with rfl | ne
  · exact ⟨fun _ _ => 0, by simp, by simp, by simp⟩
  · obtain ⟨w, rfl⟩ := Finset.card_eq_one.mp (by have := ne.card_pos; omega : W.card = 1)
    refine ⟨fun _ _ => 0, by simp, ?_, ?_⟩
    · intro x hx y hy
      rw [Finset.mem_singleton] at hx hy
      rw [hx, hy, H.diag]; rfl
    · intro x hx
      rw [Finset.mem_singleton] at hx
      obtain ⟨j, hj⟩ := H.tot
      rw [Finset.sum_singleton, Finset.sum_singleton] at hj
      refine ⟨-j, ?_⟩
      rw [hx, hj]; simp; ring

/-- **Orientation theorem** (Lovász, Thomassen, Wu, Zhang 2013; the version and the proof
follow Hasanvand, arXiv:1702.07039). -/
theorem orient (hk : 3 ≤ k) : ∀ (n : ℕ) (W : Finset V) (m : V → V → ℤ) (a b t : V → ℤ) (v0 : V),
    Hyp k W m a b t v0 → W.card + M W m < n → Con k W m a b t := by
  intro n
  induction n with
  | zero =>
    intro W m a b t v0 H h
    have := M_nonneg (W := W) H.nn
    push_cast at h; omega
  | succ n ihn =>
    intro W m a b t v0 H h
    have ih : IH V k (W.card + M W m) := fun W' m' a' b' t' v' H' h' =>
      ihn W' m' a' b' t' v' H' (by push_cast at h; omega)
    by_cases c2 : 2 ≤ W.card
    swap
    · exact small H c2
    have key : ∀ (l : ℕ) (a b t : V → ℤ), Hyp k W m a b t v0 → ∑ x ∈ W, (a x + b x) < l →
        Con k W m a b t := by
      intro l
      induction l with
      | zero =>
        intro a b t H h
        have : 0 ≤ ∑ x ∈ W, (a x + b x) := Finset.sum_nonneg fun x _ => add_nonneg (H.an x) (H.bn x)
        push_cast at h; omega
      | succ l ihl =>
        intro a b t H h
        have ih2 : ∀ a' b' t' : V → ℤ, Hyp k W m a' b' t' v0 → ∑ x ∈ W, (a' x + b' x) <
            ∑ x ∈ W, (a x + b x) → Con k W m a' b' t' := fun a' b' t' H' h' =>
          ihl a' b' t' H' (by push_cast at h; omega)
        rcases partI hk H ih c2 with g | ⟨S, big, nz, g | g⟩
        · exact g
        · exact partII hk H ih ih2 c2 S big nz g
        · have sw : ∑ x ∈ W, (b x + a x) = ∑ x ∈ W, (a x + b x) :=
            Finset.sum_congr rfl fun _ _ => add_comm _ _
          refine Con.rev (partII hk H.rev ih (by rw [sw]; exact ih2) c2 S.rev (by rw [sw]; exact big)
            (fun x hx => by rw [N_neg]; exact nz x hx) fun x hx => ?_)
          rw [neg_neg]; exact g x hx
    have h0 : 0 ≤ ∑ x ∈ W, (a x + b x) := Finset.sum_nonneg fun x _ => add_nonneg (H.an x) (H.bn x)
    exact key ((∑ x ∈ W, (a x + b x)).toNat + 1) a b t H (by push_cast; omega)

/-- **Modulo orientations.** Let `m x y` be the number of edges between `x` and `y` in a finite
loopless multigraph in which every edge cut has at least `3k - 3` edges, `k ≥ 3`. If the numbers
`q x` satisfy: their sum is congruent to the number of edges modulo `k`, then the edges can be
directed so that every outdegree is congruent to `q x` modulo `k`. -/
theorem modulo_orientation [Fintype V] (hk : 3 ≤ k) (m : V → V → ℕ) (sym : ∀ x y, m x y = m y x)
    (diag : ∀ x, m x x = 0) (cut : ∀ A : Finset V, A.Nonempty → A ≠ Finset.univ →
      3 * k - 3 ≤ ∑ x ∈ A, ∑ y ∈ Aᶜ, m x y) (q : V → ℤ)
    (hq : ∃ j, 2 * ∑ x, q x = ∑ x, ∑ y, (m x y : ℤ) + 2 * k * j) :
    ∃ f : V → V → ℕ, (∀ x y, f x y + f y x = m x y) ∧
      ∀ x, ∃ j, (∑ y, f x y : ℤ) = q x + k * j := by
  have k0 : 0 < k := by omega
  rcases isEmpty_or_nonempty V with hV | ⟨⟨v0⟩⟩
  · exact ⟨fun _ _ => 0, fun x => isEmptyElim x, fun x => isEmptyElim x⟩
  let t : V → ℤ := fun x => 2 * q x - ∑ y, (m x y : ℤ)
  have H : Hyp k (Finset.univ : Finset V) (fun x y => (m x y : ℤ)) (fun _ => 0) (fun _ => 0) t v0 := by
    refine ⟨fun x y => by rw [sym], fun x => by simp [diag], fun x y => by positivity,
      fun _ => le_rfl, fun _ => le_rfl, ?_, ?_, ?_, ?_⟩
    · intro x _; exact ⟨q x - ∑ y, (m x y : ℤ), by simp only [t]; ring⟩
    · obtain ⟨j, hj⟩ := hq
      refine ⟨j, ?_⟩
      simp only [t, Finset.sum_sub_distrib, ← Finset.mul_sum, hj]; simp
    · have := (N_spec k0 (∑ x, t x)).1
      simp only [add_zero, Finset.sum_const_zero]; omega
    · intro A _ ne nU
      left
      have h1 := cut A ne nU
      have h2 : D Finset.univ (fun x y => (m x y : ℤ)) (fun _ => 0) (fun _ => 0) A =
          ((∑ x ∈ A, ∑ y ∈ Aᶜ, m x y : ℕ) : ℤ) := by
        unfold D; rw [Finset.compl_eq_univ_sdiff]; push_cast; simp
      have h3 := N_spec k0 (∑ x ∈ A, t x)
      obtain ⟨j, hj⟩ := N_par k0 (∑ x ∈ A, t x)
      obtain ⟨j', hj'⟩ : ∃ j', ∑ x ∈ A, t x =
          D Finset.univ (fun x y => (m x y : ℤ)) (fun _ => 0) (fun _ => 0) A + 2 * j' := by
        obtain ⟨c, hc⟩ := even_M (m := fun x y => (m x y : ℤ)) (fun x y => by rw [sym])
          (fun x => by simp [diag]) A
        refine ⟨∑ x ∈ A, q x - ∑ x ∈ A, ∑ y, (m x y : ℤ) + c, ?_⟩
        have : ∑ x ∈ A, ∑ y, (m x y : ℤ) = M A (fun x y => (m x y : ℤ)) +
            D Finset.univ (fun x y => (m x y : ℤ)) (fun _ => 0) (fun _ => 0) A := by
          unfold M D
          simp only [add_zero, Finset.sum_const_zero]
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun x _ => sum_split (Finset.subset_univ A) _
        simp only [t, Finset.sum_sub_distrib, ← Finset.mul_sum]
        rw [this, hc]; ring
      omega
  obtain ⟨f, f0, f1, f2⟩ := orient hk _ _ _ _ _ _ v0 H (by
    rw [Nat.cast_succ]; exact Int.lt_add_one_iff.mpr (Int.self_le_toNat _))
  refine ⟨fun x y => (f x y).toNat, fun x y => ?_, fun x => ?_⟩
  · have := f1 x (Finset.mem_univ _) y (Finset.mem_univ _)
    have := f0 x y; have := f0 y x
    dsimp only at *; omega
  · obtain ⟨j, hj⟩ := f2 x (Finset.mem_univ _)
    refine ⟨j, ?_⟩
    have h1 : ∀ y, ((f x y).toNat : ℤ) = f x y := fun y => Int.toNat_of_nonneg (f0 x y)
    simp only [h1]
    have h2 : ∑ y, (f x y - f y x) = 2 * ∑ y, f x y - ∑ y, (m x y : ℤ) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun y _ => ?_
      have := f1 x (Finset.mem_univ _) y (Finset.mem_univ _)
      dsimp only at this; linarith
    rw [h2] at hj
    simp only [t] at hj
    linarith
end FileJ

section FileP
section Pieces
variable {V : Type*} [DecidableEq V] {G : SimpleGraph V}

/-- `F` is the edge set of a connected subgraph of `G`. -/
def Conn (G : SimpleGraph V) (F : Finset (Sym2 V)) : Prop :=
  ∃ K : G.Subgraph, K.Connected ∧ K.edgeSet = (F : Set (Sym2 V))

lemma Conn.union {F F' : Finset (Sym2 V)} (h : Conn G F) (h' : Conn G F') {u : V}
    {e e' : Sym2 V} (he : e ∈ F) (hu : u ∈ e) (he' : e' ∈ F') (hu' : u ∈ e') :
    Conn G (F ∪ F') := by
  obtain ⟨K, hK, eK⟩ := h
  obtain ⟨K', hK', eK'⟩ := h'
  refine ⟨K ⊔ K', SimpleGraph.Subgraph.connected_sup hK.preconnected hK'.preconnected ⟨u, ?_, ?_⟩, ?_⟩
  · exact K.mem_verts_of_mem_edge (e := e) (by rw [eK]; exact_mod_cast he) hu
  · exact K'.mem_verts_of_mem_edge (e := e') (by rw [eK']; exact_mod_cast he') hu'
  · rw [SimpleGraph.Subgraph.edgeSet_sup, eK, eK']; push_cast; rfl

omit [DecidableEq V] in
lemma Conn.single {e : Sym2 V} (he : e ∈ G.edgeSet) : Conn G {e} := by
  induction e with
  | _ a b =>
    have he' : G.Adj a b := he
    exact ⟨G.subgraphOfAdj he', SimpleGraph.Subgraph.subgraphOfAdj_connected he', by
      rw [SimpleGraph.edgeSet_subgraphOfAdj]; simp⟩

/-- `M` can be partitioned into connected pieces with exactly `s` edges. -/
inductive Tiled (G : SimpleGraph V) (s : ℕ) : Finset (Sym2 V) → Prop
  | nil : Tiled G s ∅
  | cons {R M : Finset (Sym2 V)} : Conn G R → R.card = s → Disjoint R M → Tiled G s M →
      Tiled G s (R ∪ M)

lemma Tiled.union {s : ℕ} {M M' : Finset (Sym2 V)} (h : Tiled G s M) (h' : Tiled G s M')
    (d : Disjoint M M') : Tiled G s (M ∪ M') := by
  induction h with
  | nil => simpa using h'
  | @cons R M c r dd _ ih =>
    rw [Finset.disjoint_union_left] at d
    rw [Finset.union_assoc]
    exact Tiled.cons c r (Finset.disjoint_union_right.mpr ⟨dd, d.1⟩) (ih d.2)

lemma Tiled.card {s : ℕ} {M : Finset (Sym2 V)} (h : Tiled G s M) : s ∣ M.card := by
  induction h with
  | nil => simp
  | @cons R M c r dd _ ih => rw [Finset.card_union_of_disjoint dd, r]; exact Dvd.dvd.add dvd_rfl ih

/-- An `s`-partition of `G` in the sense of Jünger, Reinelt and Pulleyblank: connected subgraphs
`P 0, ..., P (k-1)` of `G` with pairwise disjoint edge sets that cover all edges of `G`, all with
exactly `s` edges except possibly the last one, which has between `1` and `s` edges. -/
def IsSPartition (G : SimpleGraph V) (s : ℕ) {k : ℕ} (P : Fin k → G.Subgraph) : Prop :=
  (∀ i, (P i).Connected) ∧
  (∀ i j, i ≠ j → Disjoint (P i).edgeSet (P j).edgeSet) ∧
  (⋃ i, (P i).edgeSet) = G.edgeSet ∧
  (∀ i, 1 ≤ (P i).edgeSet.ncard ∧ (P i).edgeSet.ncard ≤ s) ∧
  (∀ i : Fin k, (i : ℕ) + 1 < k → (P i).edgeSet.ncard = s)

/-- `G` has an `s`-partition. -/
def HasSPartition (G : SimpleGraph V) (s : ℕ) : Prop :=
  ∃ (k : ℕ) (P : Fin k → G.Subgraph), IsSPartition G s P

lemma exists_parts {s : ℕ} (hs : 1 ≤ s) {M : Finset (Sym2 V)} (h : Tiled G s M) {R : Finset (Sym2 V)} (hR : Conn G R)
    (c1 : 1 ≤ R.card) (c5 : R.card ≤ s) (d : Disjoint M R) :
    ∃ (k : ℕ) (P : Fin (k + 1) → G.Subgraph), (∀ i, (P i).Connected) ∧
      (∀ i j, i ≠ j → Disjoint (P i).edgeSet (P j).edgeSet) ∧
      (⋃ i, (P i).edgeSet) = ((M ∪ R : Finset (Sym2 V)) : Set (Sym2 V)) ∧
      (∀ i, 1 ≤ (P i).edgeSet.ncard ∧ (P i).edgeSet.ncard ≤ s) ∧
      (∀ i : Fin (k + 1), (i : ℕ) + 1 < k + 1 → (P i).edgeSet.ncard = s) := by
  induction h with
  | nil =>
    obtain ⟨K, hK, eK⟩ := hR
    refine ⟨0, fun _ => K, fun _ => hK, fun i j hij => absurd (Fin.ext (by omega)) hij, ?_, ?_,
      fun i hi => by omega⟩
    · rw [Set.iUnion_const, eK]; simp
    · intro _; rw [eK, Set.ncard_coe_finset]; exact ⟨c1, c5⟩
  | @cons R' M c r dd _ ih =>
    rw [Finset.disjoint_union_left] at d
    obtain ⟨k, P, h1, h2, h3, h4, h5⟩ := ih d.2
    obtain ⟨K, hK, eK⟩ := c
    have cK : K.edgeSet.ncard = s := by rw [eK, Set.ncard_coe_finset, r]
    have dK : ∀ i, Disjoint K.edgeSet (P i).edgeSet := by
      intro i
      have : (P i).edgeSet ⊆ ((M ∪ R : Finset (Sym2 V)) : Set (Sym2 V)) := by
        rw [← h3]; exact Set.subset_iUnion (fun i => (P i).edgeSet) i
      refine Set.disjoint_of_subset_right this ?_
      rw [eK, Finset.disjoint_coe, Finset.disjoint_union_right]
      exact ⟨dd, d.1⟩
    refine ⟨k + 1, Fin.cons K P, ?_, ?_, ?_, ?_, ?_⟩
    · intro i; refine Fin.cases ?_ (fun i => ?_) i
      · simpa using hK
      · simpa using h1 i
    · intro i j
      refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
      · intro h; exact absurd rfl h
      · intro _; simpa using dK j
      · intro _; simpa using (dK i).symm
      · intro h; simpa using h2 i j (fun e => h (by rw [e]))
    · rw [Set.iUnion_fin_add_one_eq_iUnion_succ]
      have e : (fun i => (Fin.cons (α := fun _ => G.Subgraph) K P i).edgeSet) ∘ Fin.succ =
          fun i => (P i).edgeSet := by funext i; simp
      rw [e, h3]
      simp only [Fin.cons_zero]
      rw [eK]; push_cast; rw [Set.union_assoc]
    · intro i; refine Fin.cases ?_ (fun i => ?_) i
      · simp [cK, hs]
      · simpa using h4 i
    · intro i; refine Fin.cases ?_ (fun i => ?_) i
      · intro _; simpa using cK
      · intro hi; simpa using h5 i (by simpa using hi)

end Pieces

section Graph
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The edges of `G` with both ends in `C`. -/
def ins (C : Finset V) : Finset (Sym2 V) := G.edgeFinset.filter fun e => ∀ v ∈ e, v ∈ C

/-- The edge boundary of `C`: the edges of `G` with exactly one end in `C`. -/
def bd (C : Finset V) : Finset (Sym2 V) :=
  G.edgeFinset.filter fun e => (∃ v ∈ e, v ∈ C) ∧ ∃ v ∈ e, v ∉ C

variable {G}

lemma mem_ins {C : Finset V} {a b : V} : s(a, b) ∈ ins G C ↔ G.Adj a b ∧ a ∈ C ∧ b ∈ C := by
  simp [ins]

lemma mem_bd {C : Finset V} {a b : V} :
    s(a, b) ∈ bd G C ↔ G.Adj a b ∧ ((a ∈ C ∧ b ∉ C) ∨ (a ∉ C ∧ b ∈ C)) := by
  simp only [bd, Finset.mem_filter, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet,
    Sym2.mem_iff, exists_eq_or_imp, exists_eq_left]
  tauto

end Graph

section Cubic
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

lemma handshake (h3 : G.IsRegularOfDegree 3) (C : Finset V) :
    3 * C.card = 2 * (ins G C).card + (bd G C).card := by
  have h1 : ∑ v ∈ C, (G.edgeFinset.filter fun e => v ∈ e).card =
      ∑ e ∈ G.edgeFinset, (C.filter fun v => v ∈ e).card :=
    Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (fun v e => v ∈ e)
  have h2 : ∀ v ∈ C, (G.edgeFinset.filter fun e => v ∈ e).card = 3 := by
    intro v _
    rw [← h3 v, ← SimpleGraph.card_incidenceFinset_eq_degree]
    congr 1; ext e; simp [SimpleGraph.mem_incidenceFinset, SimpleGraph.incidenceSet]
  rw [Finset.sum_congr rfl h2, Finset.sum_const, smul_eq_mul] at h1
  have h4 : ∀ e ∈ G.edgeFinset, (C.filter fun v => v ∈ e).card =
      2 * (if e ∈ ins G C then 1 else 0) + (if e ∈ bd G C then 1 else 0) := by
    intro e
    induction e with
    | _ a b =>
      intro he
      rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at he
      have e1 : (C.filter fun v => v ∈ s(a, b)) =
          (if a ∈ C then {a} else ∅) ∪ (if b ∈ C then {b} else ∅) := by
        ext x
        rw [Finset.mem_filter, Sym2.mem_iff, Finset.mem_union]
        by_cases ha : a ∈ C <;> by_cases hb : b ∈ C <;> simp only [ha, hb, ite_true, ite_false,
          Finset.mem_singleton, Finset.notMem_empty] <;> grind
      rw [e1]
      simp only [mem_ins, mem_bd]
      by_cases ha : a ∈ C <;> by_cases hb : b ∈ C <;> simp [ha, hb, he]
      exact Finset.card_pair he.ne
  rw [Finset.sum_congr rfl h4, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.card_filter,
    ← Finset.card_filter] at h1
  have f1 : (G.edgeFinset.filter fun e => e ∈ ins G C) = ins G C := by
    rw [Finset.filter_mem_eq_inter, Finset.inter_eq_right]; exact Finset.filter_subset _ _
  have f2 : (G.edgeFinset.filter fun e => e ∈ bd G C) = bd G C := by
    rw [Finset.filter_mem_eq_inter, Finset.inter_eq_right]; exact Finset.filter_subset _ _
  rw [f1, f2] at h1
  omega

lemma acyclic_ins {C : Finset V} (h : (G.induce (C : Set V)).IsAcyclic) (ne : C.Nonempty) :
    (ins G C).card + 1 ≤ C.card := by
  have : Nonempty (C : Set V) := ⟨⟨ne.choose, ne.choose_spec⟩⟩
  have h1 := h.ncard_edgeSet_add_one_le_card
  have h2 : (ins G C : Set (Sym2 V)) = Sym2.map (Subtype.val) '' (G.induce (C : Set V)).edgeSet := by
    ext e
    induction e with
    | _ a b =>
      rw [Finset.mem_coe, mem_ins]
      constructor
      · rintro ⟨h, ha, hb⟩
        exact ⟨s(⟨a, ha⟩, ⟨b, hb⟩), h, rfl⟩
      · rintro ⟨f, hf, he⟩
        induction f with
        | _ c d =>
          have hcd : G.Adj c.1 d.1 := hf
          rw [Sym2.map_mk, Sym2.eq_iff] at he
          rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact ⟨hcd, c.2, d.2⟩
          · exact ⟨hcd.symm, d.2, c.2⟩
  have h3 : (ins G C).card = (G.induce (C : Set V)).edgeSet.ncard := by
    rw [← Set.ncard_coe_finset, h2, Set.ncard_image_of_injective _
      (Sym2.map.injective Subtype.val_injective)]
  rw [h3]
  simpa using h1

lemma bd_compl (C : Finset V) : bd G Cᶜ = bd G C := by
  ext e
  induction e with
  | _ a b => simp only [mem_bd, Finset.mem_compl]; tauto

omit [Fintype V] [DecidableEq V] in
lemma hasSPartition_of_subsingleton [Subsingleton V] (G : SimpleGraph V) (s : ℕ) :
    HasSPartition G s := by
  refine ⟨0, Fin.elim0, fun i => i.elim0, fun i => i.elim0, ?_, fun i => i.elim0,
    fun i => i.elim0⟩
  ext e; induction e with
  | _ a b =>
    simp only [Set.iUnion_of_empty, Set.mem_empty_iff_false, SimpleGraph.mem_edgeSet, false_iff]
    exact fun h => h.ne (Subsingleton.elim a b)

end Cubic

section Chop
variable {V : Type*} [DecidableEq V] {G : SimpleGraph V}

/-- two edges with a common end -/
def Sh (e e' : Sym2 V) : Prop := ∃ u, u ∈ e ∧ u ∈ e'

lemma chain_conn : ∀ l : List (Sym2 V), l ≠ [] → (∀ e ∈ l, e ∈ G.edgeSet) → List.IsChain Sh l →
    Conn G l.toFinset
  | [], h, _, _ => absurd rfl h
  | [e], _, h, _ => by simpa using Conn.single (h e (by simp))
  | e :: e' :: l, _, h, c => by
    rw [List.isChain_cons_cons] at c
    obtain ⟨⟨u, h1, h2⟩, c⟩ := c
    have := (Conn.single (h e (by simp))).union
      (chain_conn (e' :: l) (by simp) (fun x hx => h x (List.mem_cons_of_mem _ hx)) c)
      (Finset.mem_singleton_self e) h1 (List.mem_toFinset.mpr (List.mem_cons_self)) h2
    rw [List.toFinset_cons, Finset.insert_eq]; exact this

/-- Cutting a chain of edges into blocks of `s` edges and one last block. -/
lemma chop {s : ℕ} (hs : 1 ≤ s) : ∀ (n : ℕ) (l : List (Sym2 V)), l.length ≤ n → l ≠ [] →
    (∀ e ∈ l, e ∈ G.edgeSet) → List.IsChain Sh l → l.Nodup →
    ∃ R M, l.toFinset = M ∪ R ∧ Disjoint M R ∧ Tiled G s M ∧ Conn G R ∧ 1 ≤ R.card ∧
      R.card ≤ s ∧ ∃ j, l.length = R.card + s * j := by
  intro n
  induction n with
  | zero => intro l h ne; exact absurd (List.length_eq_zero_iff.mp (by omega)) ne
  | succ n ih =>
    intro l h ne he hc nd
    have pos := List.length_pos_iff.mpr ne
    by_cases hl : l.length ≤ s
    · refine ⟨l.toFinset, ∅, by simp, by simp, Tiled.nil, chain_conn l ne he hc, ?_, ?_, 0, ?_⟩ <;>
        rw [List.toFinset_card_of_nodup nd] <;> omega
    · have e1 := List.take_append_drop s l
      have l1 : (l.take s).length = s := by rw [List.length_take]; omega
      have l2 : (l.drop s).length = l.length - s := List.length_drop
      have nd' := nd
      rw [← e1, List.nodup_append] at nd'
      obtain ⟨n1, n2, n3⟩ := nd'
      obtain ⟨R, M, h1, h2, h3, h4, h5, h6, j, h7⟩ := ih (l.drop s) (by omega)
        (List.length_pos_iff.mp (by omega)) (fun e h => he e (List.mem_of_mem_drop h))
        (hc.drop s) n2
      have dj : Disjoint (l.take s).toFinset (M ∪ R) := by
        rw [← h1, Finset.disjoint_left]
        intro e a b
        exact n3 e (List.mem_toFinset.mp a) e (List.mem_toFinset.mp b) rfl
      rw [Finset.disjoint_union_right] at dj
      refine ⟨R, (l.take s).toFinset ∪ M, ?_, ?_, Tiled.cons (chain_conn _
        (List.length_pos_iff.mp (by omega)) (fun e h => he e (List.mem_of_mem_take h))
        (hc.take s)) (by rw [List.toFinset_card_of_nodup n1, l1]) dj.1 h3, h4, h5, h6, j + 1, ?_⟩
      · conv_lhs => rw [← e1, List.toFinset_append, h1]
        rw [Finset.union_assoc]
      · rw [Finset.disjoint_union_left]; exact ⟨dj.2, h2⟩
      · rw [mul_add, mul_one]; omega

end Chop
end FileP

section FileQ
section Items
variable {V : Type*} [DecidableEq V] {F : SimpleGraph V}

/-- The edges of a walk, where the extra edge `s(v, μ v)` is inserted when a vertex `v ∈ O` is
reached. -/
def items (O : Finset V) (μ : V → V) : ∀ {u v : V}, F.Walk u v → List (Sym2 V)
  | _, _, .nil => []
  | u, _, .cons (v := v) _ p => s(u, v) :: ((if v ∈ O then [s(v, μ v)] else []) ++ items O μ p)

variable {O : Finset V} {μ : V → V}

omit [DecidableEq V] in
lemma supp_cons {u v : V} (p : F.Walk u v) : p.support = u :: p.support.tail := by
  cases p <;> simp

lemma mem_items {u v : V} (p : F.Walk u v) (e : Sym2 V) :
    e ∈ items O μ p ↔ e ∈ p.edges ∨ ∃ x ∈ p.support.tail, x ∈ O ∧ e = s(x, μ x) := by
  induction p with
  | nil => simp [items]
  | @cons u v w h p ih =>
    simp only [items, List.mem_cons, List.mem_append, ih, SimpleGraph.Walk.edges_cons,
      SimpleGraph.Walk.support_cons, List.tail_cons]
    rw [supp_cons p]
    simp only [List.mem_cons, exists_eq_or_imp]
    by_cases hv : v ∈ O
    · simp only [hv, ite_true, List.mem_singleton, true_and]
      rw [supp_cons p, List.tail_cons]; tauto
    · simp only [hv, ite_false, List.not_mem_nil, false_and, false_or]
      rw [supp_cons p, List.tail_cons]; tauto

lemma length_items {u v : V} (p : F.Walk u v) :
    (items O μ p).length = p.support.tail.length + (p.support.tail.filter (· ∈ O)).length := by
  induction p with
  | nil => simp [items]
  | @cons u v w h p ih =>
    simp only [items, SimpleGraph.Walk.support_cons, List.tail_cons, List.length_cons,
      List.length_append, ih]
    rw [supp_cons p, List.tail_cons, List.filter_cons, List.length_cons]
    by_cases hv : v ∈ O <;> simp [hv] <;> omega

lemma head_items {u v : V} (p : F.Walk u v) : ∀ e ∈ (items O μ p).head?, u ∈ e := by
  cases p with
  | nil => simp [items]
  | cons h p => simp [items]

lemma chain_items {u v : V} (p : F.Walk u v) : List.IsChain Sh (items O μ p) := by
  induction p with
  | nil => simp [items]
  | @cons u v w h p ih =>
    have hd := head_items (O := O) (μ := μ) p
    unfold items
    by_cases hv : v ∈ O
    · simp only [hv, ite_true, List.singleton_append]
      rw [List.isChain_cons_cons]
      refine ⟨⟨v, by simp, by simp⟩, ?_⟩
      rw [List.isChain_cons]
      exact ⟨fun e he => ⟨v, by simp, hd e he⟩, ih⟩
    · simp only [hv, ite_false, List.nil_append]
      rw [List.isChain_cons]
      exact ⟨fun e he => ⟨v, by simp, hd e he⟩, ih⟩

lemma nodup_items (hF : ∀ x, ¬ F.Adj x (μ x))
    (hO : ∀ x, x ∈ O ↔ μ x ∉ O) {u v : V} (p : F.Walk u v) (h1 : p.edges.Nodup)
    (h2 : p.support.tail.Nodup) : (items O μ p).Nodup := by
  have hE : ∀ {a b : V} (q : F.Walk a b) (x : V), s(x, μ x) ∉ q.edges := fun q x h =>
    hF x (q.adj_of_mem_edges h)
  induction p with
  | nil => simp [items]
  | @cons u v w h p ih =>
    rw [SimpleGraph.Walk.edges_cons, List.nodup_cons] at h1
    rw [SimpleGraph.Walk.support_cons, List.tail_cons] at h2
    have h3 := h2
    rw [supp_cons p, List.nodup_cons] at h3
    have key : ∀ x, s(u, v) ≠ s(x, μ x) := fun x hx => by
      have : F.Adj x (μ x) := by
        rw [← SimpleGraph.mem_edgeSet, ← hx]; exact h
      exact hF x this
    unfold items
    rw [List.nodup_cons, List.nodup_append]
    refine ⟨?_, ?_, ih h1.2 h3.2, ?_⟩
    · rw [List.mem_append, mem_items]
      rintro (g | g | ⟨x, -, -, g⟩)
      · by_cases hv : v ∈ O
        · simp only [hv, ite_true, List.mem_singleton] at g; exact key v g
        · simp [hv] at g
      · exact h1.1 g
      · exact key x g
    · split_ifs <;> simp
    · intro e he e' he' hee
      subst hee
      by_cases hv : v ∈ O
      · simp only [hv, ite_true, List.mem_singleton] at he
        subst he
        rw [mem_items] at he'
        rcases he' with g | ⟨x, hx, xO, g⟩
        · exact hE p v g
        · rw [Sym2.eq_iff] at g
          rcases g with ⟨g, -⟩ | ⟨g, g'⟩
          · exact h3.1 (g ▸ hx)
          · exact (hO v).mp hv (g' ▸ xO)
      · simp [hv] at he

/-- The cycle starts at its connector. If it owns the connector,
the connector is the final item in its list. -/
lemma last_items {u v : V} (p : F.Walk u v) (hn : ¬ p.Nil) (hv : v ∈ O) :
    (items O μ p).getLast? = some s(v, μ v) := by
  induction p with
  | nil => exact absurd .nil hn
  | @cons a b c h p ih =>
    by_cases h0 : p.Nil
    · cases h0
      simp [items, hv]
    · have endp := ih h0 hv
      have ne : items O μ p ≠ [] := by intro h; rw [h] at endp; contradiction
      simp only [items]
      by_cases hb : b ∈ O
      · rw [ite_eq_left hb, List.singleton_append, List.getLast?_cons_cons,
          List.getLast?_cons_of_ne_nil ne, endp]
      · rw [ite_eq_right hb, List.nil_append, List.getLast?_cons_of_ne_nil ne, endp]

end Items

section Factor
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

omit [Fintype V] [DecidableRel G.Adj] in
lemma tiled_biUnion {ι : Type*} [DecidableEq ι] {s : ℕ} (I : ι → Finset (Sym2 V)) (S : Finset ι)
    (h : ∀ c ∈ S, Tiled G s (I c)) (d : ∀ c ∈ S, ∀ c' ∈ S, c ≠ c' → Disjoint (I c) (I c')) :
    Tiled G s (S.biUnion I) := by
  induction S using Finset.induction_on with
  | empty => simpa using Tiled.nil
  | insert c S hc ih =>
    rw [Finset.biUnion_insert]
    refine (h c (by simp)).union (ih (fun x hx => h x (by simp [hx])) fun x hx y hy =>
      d x (by simp [hx]) y (by simp [hy])) ?_
    rw [Finset.disjoint_biUnion_right]
    exact fun x hx => d c (by simp) x (by simp [hx]) (by rintro rfl; exact hc hx)

/-- Each label consists of one cycle or two distinct cycles joined by a matching edge. -/
def CycleBlocks {B : Type*} (F : SimpleGraph V) (μ : V → V) (κ : V → B) : Prop :=
  ∀ b, (∃ x, ∀ z, κ z = b ↔ F.connectedComponentMk z = F.connectedComponentMk x) ∨
    ∃ x, F.connectedComponentMk x ≠ F.connectedComponentMk (μ x) ∧
      ∀ z, κ z = b ↔ F.connectedComponentMk z = F.connectedComponentMk x ∨
        F.connectedComponentMk z = F.connectedComponentMk (μ x)

omit [DecidableRel G.Adj] in
/-- A partition from a matching assignment balanced on blocks of one or two cycles. -/
lemma paired_partition {B : Type*} [DecidableEq B] [Fintype B] {s : ℕ} (hs : 1 ≤ s)
    (F : SimpleGraph V) [DecidableEq F.ConnectedComponent] (μ : V → V) (O : Finset V)
    (κ : V → B) (blocks : CycleBlocks F μ κ)
    (hG : ∀ x y, G.Adj x y ↔ F.Adj x y ∨ y = μ x) (hF : ∀ x, ¬ F.Adj x (μ x))
    (inv : ∀ x, μ (μ x) = x) (hO : ∀ x, x ∈ O ↔ μ x ∉ O)
    (cyc : ∀ x : V, ∃ p : F.Walk x x, p.IsCycle ∧
      p.toSubgraph.verts = (F.connectedComponentMk x).supp ∧
      ∀ z ∈ (F.connectedComponentMk x).supp, ∀ y, F.Adj z y → s(z, y) ∈ p.edges)
    (r : B) (hc : ∀ c : B, c ≠ r → ∃ j,
      (Finset.univ.filter fun v => κ v = c).card +
        (O.filter fun v => κ v = c).card = s * j) : HasSPartition G s := by
  choose p hp hv hadj using cyc
  let D : V → Finset (Sym2 V) := fun c => (items O μ (p c)).toFinset
  have supp : ∀ c x, x ∈ (p c).support ↔ F.connectedComponentMk x = F.connectedComponentMk c := by
    intro c x
    rw [← SimpleGraph.Walk.mem_verts_toSubgraph, hv, SimpleGraph.ConnectedComponent.mem_supp_iff]
  have tail : ∀ c x, x ∈ (p c).support.tail ↔ F.connectedComponentMk x = F.connectedComponentMk c := by
    intro c x
    rw [← supp]
    refine ⟨List.mem_of_mem_tail, fun h => ?_⟩
    rw [supp_cons, List.mem_cons] at h
    rcases h with rfl | h
    · exact SimpleGraph.Walk.end_mem_tail_support (hp x).not_nil
    · exact h
  have mem : ∀ c e, e ∈ D c ↔ e ∈ (p c).edges ∨
      ∃ x, F.connectedComponentMk x = F.connectedComponentMk c ∧ x ∈ O ∧ e = s(x, μ x) := by
    intro c e
    simp only [D, List.mem_toFinset, mem_items, tail]
  have nd : ∀ c, (items O μ (p c)).Nodup := fun c =>
    nodup_items hF hO _ (hp c).edges_nodup (hp c).support_nodup
  have GE : ∀ c, ∀ e ∈ D c, e ∈ G.edgeSet := by
    intro c e he
    rw [mem] at he
    rcases he with h | ⟨x, -, -, rfl⟩
    · induction e with
      | _ a b => exact (hG a b).mpr (Or.inl ((p c).adj_of_mem_edges h))
    · exact (hG _ _).mpr (Or.inr rfl)
  have dis : ∀ c c', F.connectedComponentMk c ≠ F.connectedComponentMk c' → Disjoint (D c) (D c') := by
    intro c c' hcc
    rw [Finset.disjoint_left]
    intro e h h'
    rw [mem] at h h'
    rcases h with h | ⟨x, hx, xO, rfl⟩ <;> rcases h' with h' | ⟨x', hx', xO', h'⟩
    · induction e with
      | _ a b =>
        have h1 := (supp c a).mp ((p c).fst_mem_support_of_mem_edges h)
        have h2 := (supp c' a).mp ((p c').fst_mem_support_of_mem_edges h')
        exact hcc (h1.symm.trans h2)
    · subst h'; exact hF _ ((p c).adj_of_mem_edges h)
    · exact hF _ ((p c').adj_of_mem_edges h')
    · rw [Sym2.eq_iff] at h'
      rcases h' with ⟨g, -⟩ | ⟨g, g'⟩
      · subst g; exact hcc (hx.symm.trans hx')
      · exact (hO x).mp xO (g' ▸ xO')
  have cover : ∀ e, e ∈ G.edgeSet → ∃ c, e ∈ D c := by
    intro e he
    induction e with
    | _ a b =>
      rcases (hG a b).mp he with h | h
      · exact ⟨a, (mem _ _).mpr (Or.inl (hadj a a
          (SimpleGraph.ConnectedComponent.connectedComponentMk_mem) b h))⟩
      · subst h
        by_cases ha : a ∈ O
        · exact ⟨a, (mem _ _).mpr (Or.inr ⟨a, rfl, ha, rfl⟩)⟩
        · have : μ a ∈ O := by by_contra h; exact ha ((hO a).mpr h)
          exact ⟨μ a, (mem _ _).mpr (Or.inr ⟨μ a, rfl, this, by rw [inv, Sym2.eq_swap]⟩)⟩
  have len : ∀ c, (items O μ (p c)).length =
      (Finset.univ.filter fun v => F.connectedComponentMk v = F.connectedComponentMk c).card +
        (O.filter fun v => F.connectedComponentMk v = F.connectedComponentMk c).card := by
    intro c
    have nt := (hp c).support_nodup
    rw [length_items, ← List.toFinset_card_of_nodup nt,
      ← List.toFinset_card_of_nodup (nt.filter _)]
    congr 2
    · ext x; simp [tail]
    · ext x; simp only [List.mem_toFinset, List.mem_filter, tail, Finset.mem_filter,
        decide_eq_true_eq]; tauto
  let K := F.connectedComponentMk
  have same : ∀ x y, K x = K y → D x = D y := by
    intro x y e
    have sameEdges : ∀ f, f ∈ (p x).edges ↔ f ∈ (p y).edges := by
      intro f
      induction f with
      | _ a b =>
        constructor
        · intro h
          apply hadj y a _ b ((p x).adj_of_mem_edges h)
          rw [SimpleGraph.ConnectedComponent.mem_supp_iff]
          exact ((supp x a).mp ((p x).fst_mem_support_of_mem_edges h)).trans e
        · intro h
          apply hadj x a _ b ((p y).adj_of_mem_edges h)
          rw [SimpleGraph.ConnectedComponent.mem_supp_iff]
          exact ((supp y a).mp ((p y).fst_mem_support_of_mem_edges h)).trans e.symm
    change F.connectedComponentMk x = F.connectedComponentMk y at e
    ext f; rw [mem, mem, sameEdges, e]
  have nn : ∀ x, items O μ (p x) ≠ [] := by
    intro x h
    have : x ∈ (p x).support.tail := (tail x x).mpr rfl
    have h3 := length_items (O := O) (μ := μ) (p x)
    rw [h] at h3
    have := List.length_pos_of_mem this
    rw [List.length_nil] at h3; omega
  have lab : ∀ x y, K x = K y → κ x = κ y := by
    intro x y e
    rcases blocks (κ y) with ⟨v, hv⟩ | ⟨v, -, hv⟩
    · exact (hv x).mpr (e.trans ((hv y).mp rfl))
    · exact (hv x).mpr (((hv y).mp rfl).imp (e.trans ·) (e.trans ·))
  have produce : ∀ b : B, ∃ l : List (Sym2 V), l ≠ [] ∧ List.IsChain Sh l ∧ l.Nodup ∧
      (∀ f, f ∈ l.toFinset ↔ ∃ x, κ x = b ∧ f ∈ D x) ∧
      l.length = (Finset.univ.filter fun x => κ x = b).card + (O.filter fun x => κ x = b).card := by
    intro b
    rcases blocks b with ⟨x, hx⟩ | pair
    · refine ⟨_, nn x, chain_items _, nd x, ?_, ?_⟩
      · intro f
        constructor
        · exact fun h => ⟨x, (hx x).mpr rfl, h⟩
        · rintro ⟨y, hy, fy⟩
          rwa [same _ _ ((hx y).mp hy)] at fy
      · simp only [len, hx]
    · obtain ⟨x, ne, hx, xo⟩ : ∃ x, K x ≠ K (μ x) ∧
          (∀ z, κ z = b ↔ K z = K x ∨ K z = K (μ x)) ∧ x ∈ O := by
        obtain ⟨x, ne, hx⟩ := pair
        by_cases xo : x ∈ O
        · exact ⟨x, ne, hx, xo⟩
        · refine ⟨μ x, by rw [inv]; exact ne.symm, fun z => ?_, by
            by_contra h; exact xo ((hO x).mpr h)⟩
          rw [inv, or_comm]; exact hx z
      refine ⟨items O μ (p x) ++ items O μ (p (μ x)), ?_, ?_, ?_, ?_, ?_⟩
      · simp [nn x]
      · rw [List.isChain_append]
        refine ⟨chain_items _, chain_items _, ?_⟩
        intro f hf g hg
        rw [last_items (p x) (hp x).not_nil xo] at hf
        have hf' : f = s(x, μ x) := by simpa [eq_comm] using hf
        exact ⟨μ x, by simp [hf'], head_items _ g hg⟩
      · rw [List.nodup_append]
        refine ⟨nd x, nd (μ x), ?_⟩
        rintro f hf g hg rfl
        exact Finset.disjoint_left.mp (dis _ _ ne) (List.mem_toFinset.mpr hf) (List.mem_toFinset.mpr hg)
      · intro f
        rw [List.toFinset_append, Finset.mem_union]
        constructor
        · rintro (h | h)
          · exact ⟨x, (hx x).mpr (.inl rfl), h⟩
          · exact ⟨μ x, (hx _).mpr (.inr rfl), h⟩
        · rintro ⟨y, hy, fy⟩
          rcases (hx y).mp hy with e | e
          · left; rwa [same _ _ e] at fy
          · right; rwa [same _ _ e] at fy
      · have sum : ∀ U : Finset V, (U.filter fun z => κ z = b).card =
            (U.filter fun z => K z = K x).card + (U.filter fun z => K z = K (μ x)).card := by
          intro U
          simp only [hx, Finset.filter_or]
          rw [Finset.card_union_of_disjoint]
          rw [Finset.disjoint_left]
          intro z h h'
          exact ne ((Finset.mem_filter.mp h).2.symm.trans (Finset.mem_filter.mp h').2)
        rw [List.length_append, len, len, sum, sum]
        unfold K
        omega
  choose L bne bchain bnd bm blen using produce
  let I : B → Finset (Sym2 V) := fun c => (L c).toFinset
  have bGE : ∀ c, ∀ f ∈ I c, f ∈ G.edgeSet := by
    intro c f hf
    obtain ⟨x, -, h⟩ := (bm c f).mp hf
    exact GE x f h
  have bcover : ∀ f, f ∈ G.edgeSet → ∃ c, f ∈ I c := by
    intro f hf
    obtain ⟨x, h⟩ := cover f hf
    exact ⟨κ x, (bm _ _).mpr ⟨x, rfl, h⟩⟩
  have bdis : ∀ c c', c ≠ c' → Disjoint (I c) (I c') := by
    intro c c' cc
    rw [Finset.disjoint_left]
    intro f hf hf'
    obtain ⟨x, rfl, h⟩ := (bm c f).mp hf
    obtain ⟨y, rfl, h'⟩ := (bm c' f).mp hf'
    exact Finset.disjoint_left.mp (dis x y (fun e => cc (lab _ _ e))) h h'
  have ch : ∀ c, ∃ R M, I c = M ∪ R ∧ Disjoint M R ∧ Tiled G s M ∧ Conn G R ∧ 1 ≤ R.card ∧
      R.card ≤ s ∧ ∃ j, (L c).length = R.card + s * j := by
    intro c
    exact chop hs _ _ le_rfl (bne c) (fun e he => bGE c e (List.mem_toFinset.mpr he)) (bchain c) (bnd c)
  have full : ∀ c, c ≠ r → Tiled G s (I c) := by
    intro c hcr
    obtain ⟨R, M, h1, h2, h3, h4, h5, h6, j, h7⟩ := ch c
    obtain ⟨j', h8⟩ := hc c hcr
    rw [blen, h8] at h7
    have : R.card = s := by
      have : s ∣ R.card := by
        rw [Nat.dvd_add_left (Dvd.intro j rfl) |>.symm, ← h7]; exact Dvd.intro j' rfl
      exact Nat.le_antisymm h6 (Nat.le_of_dvd h5 this)
    rw [h1, Finset.union_comm]
    exact Tiled.cons h4 this h2.symm h3
  obtain ⟨R, M, h1, h2, h3, h4, h5, h6, -⟩ := ch r
  have rest := tiled_biUnion I (Finset.univ.erase r) (fun c h => full c (Finset.ne_of_mem_erase h))
    (fun c _ c' _ h => bdis c c' h)
  have dr : Disjoint ((Finset.univ.erase r).biUnion I) (I r) := by
    rw [Finset.disjoint_biUnion_left]
    exact fun c h => bdis c r (Finset.ne_of_mem_erase h)
  rw [h1, Finset.disjoint_union_right] at dr
  have dM : Disjoint ((Finset.univ.erase r).biUnion I ∪ M) R := by
    rw [Finset.disjoint_union_left]; exact ⟨dr.2, h2⟩
  obtain ⟨n, P, g1, g2, g3, g4, g5⟩ := exists_parts hs (rest.union h3 dr.1) h4 h5 h6 dM
  refine ⟨n + 1, P, g1, g2, ?_, g4, g5⟩
  rw [g3, Finset.union_assoc, ← h1]
  ext e
  rw [Finset.mem_coe, Finset.mem_union, Finset.mem_biUnion]
  constructor
  · rintro (⟨c, -, h⟩ | h)
    · exact bGE c e h
    · exact bGE r e h
  · intro h
    obtain ⟨c, hc⟩ := bcover e h
    by_cases hcr : c = r
    · exact Or.inr (hcr ▸ hc)
    · exact Or.inl ⟨c, Finset.mem_erase.mpr ⟨hcr, Finset.mem_univ _⟩, hc⟩

end Factor
end FileQ
section FileR
section Matching
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

variable (G) in
/-- `G` is cyclically `K`-edge-connected: every edge cut that separates two cycles (both sides `C`
and `Cᶜ` induce a subgraph containing a cycle) has at least `K` edges. -/
def IsCyclicallyEdgeConnected (K : ℕ) : Prop :=
  ∀ C : Finset V, ¬ (G.induce (C : Set V)).IsAcyclic →
    ¬ (G.induce ((Cᶜ : Finset V) : Set V)).IsAcyclic → K ≤ (bd G C).card

lemma three_le_bd_odd {K : ℕ} (hK : 3 ≤ K) (h3 : G.IsRegularOfDegree 3)
    (h : IsCyclicallyEdgeConnected G K) {C : Finset V} (odd : Odd C.card) : 3 ≤ (bd G C).card := by
  have h1 := handshake h3 C
  by_cases a1 : (G.induce (C : Set V)).IsAcyclic
  · have := acyclic_ins a1 (Finset.card_pos.mp odd.pos); omega
  by_cases a2 : (G.induce ((Cᶜ : Finset V) : Set V)).IsAcyclic
  · rcases Cᶜ.eq_empty_or_nonempty with h0 | ne
    · exfalso
      have : bd G C = ∅ := by
        rw [Finset.compl_eq_empty_iff] at h0
        subst h0
        rw [Finset.eq_empty_iff_forall_notMem]
        intro e he
        simp [bd] at he
      rw [this, Finset.card_empty] at h1
      obtain ⟨j, hj⟩ := odd
      omega
    · have h2 := handshake h3 Cᶜ
      have := acyclic_ins a2 ne
      have := ne.card_pos
      rw [bd_compl] at h2; omega
  exact hK.trans (h C a1 a2)

/-- Petersen's theorem in the form needed here, from Tutte's theorem. -/
lemma exists_mate {K : ℕ} (hK : 3 ≤ K) (h3 : G.IsRegularOfDegree 3)
    (h : IsCyclicallyEdgeConnected G K) :
    ∃ μ : V → V, (∀ x, G.Adj x (μ x)) ∧ ∀ x, μ (μ x) = x := by
  classical
  obtain ⟨M, hM⟩ : ∃ M : G.Subgraph, M.IsPerfectMatching := by
    rw [SimpleGraph.tutte]
    intro u hu
    unfold SimpleGraph.IsTutteViolator at hu
    set H := ((⊤ : G.Subgraph).deleteVerts u).coe with hH
    let C : H.ConnectedComponent → Finset V := fun c =>
      Finset.univ.filter fun x => ∃ y ∈ c.supp, (y : V) = x
    have cC : ∀ c, (C c).card = c.supp.ncard := by
      intro c
      rw [← Set.ncard_image_of_injective c.supp Subtype.val_injective, ← Set.ncard_coe_finset]
      congr 1
      ext x; simp only [C, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq,
        Set.mem_image]
    have out : ∀ c, ∀ a ∈ C c, ∀ b, G.Adj a b → b ∉ C c → b ∈ u := by
      intro c a ha b hab hb
      by_contra hbu
      simp only [C, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
      obtain ⟨y, hy, rfl⟩ := ha
      apply hb
      have hb' : b ∈ ((⊤ : G.Subgraph).deleteVerts u).verts := by simp [hbu]
      refine ⟨⟨b, hb'⟩, ?_, rfl⟩
      rw [SimpleGraph.ConnectedComponent.mem_supp_iff] at hy ⊢
      rw [← hy, SimpleGraph.ConnectedComponent.eq]
      refine SimpleGraph.Adj.reachable ?_
      rw [hH, SimpleGraph.Subgraph.coe_adj, SimpleGraph.Subgraph.deleteVerts_adj]
      have hy2 := y.2
      simp only [SimpleGraph.Subgraph.deleteVerts_verts, SimpleGraph.Subgraph.verts_top,
        Set.mem_sdiff, Set.mem_univ, true_and] at hy2
      simp [hbu, hy2, hab.symm]
    have nu : ∀ c, ∀ a ∈ C c, a ∉ u := by
      intro c a ha
      simp only [C, Finset.mem_filter, Finset.mem_univ, true_and] at ha
      obtain ⟨y, -, rfl⟩ := ha
      have hy2 := y.2
      simp only [SimpleGraph.Subgraph.deleteVerts_verts, SimpleGraph.Subgraph.verts_top,
        Set.mem_sdiff, Set.mem_univ, true_and] at hy2
      exact hy2
    have uniq : ∀ c c' a, a ∈ C c → a ∈ C c' → c = c' := by
      intro c c' a ha ha'
      simp only [C, Finset.mem_filter, Finset.mem_univ, true_and] at ha ha'
      obtain ⟨y, hy, rfl⟩ := ha
      obtain ⟨y', hy', h'⟩ := ha'
      rw [Subtype.val_injective h'] at hy'
      rw [SimpleGraph.ConnectedComponent.mem_supp_iff] at hy hy'
      exact hy.symm.trans hy'
    have form : ∀ c, ∀ e ∈ bd G (C c), ∃ a b, e = s(a, b) ∧ a ∈ C c ∧ b ∈ u ∧ G.Adj a b := by
      intro c e he
      induction e with
      | _ a b =>
        rw [mem_bd] at he
        rcases he with ⟨h, ⟨ha, hb⟩ | ⟨ha, hb⟩⟩
        · exact ⟨a, b, rfl, ha, out c a ha b h hb, h⟩
        · exact ⟨b, a, Sym2.eq_swap, hb, out c b hb a h.symm ha, h.symm⟩
    have h1 : 3 * H.oddComponents.toFinset.card ≤
        ∑ c ∈ H.oddComponents.toFinset, (bd G (C c)).card := by
      rw [mul_comm, ← smul_eq_mul]
      refine Finset.card_nsmul_le_sum _ _ _ fun c hc => ?_
      rw [Set.mem_toFinset] at hc
      exact three_le_bd_odd hK h3 h (by rw [cC]; exact hc)
    have h2 : ∑ c ∈ H.oddComponents.toFinset, (bd G (C c)).card ≤
        (u.toFinset.biUnion fun v => G.incidenceFinset v).card := by
      rw [← Finset.card_biUnion]
      · refine Finset.card_le_card ?_
        intro e he
        rw [Finset.mem_biUnion] at he ⊢
        obtain ⟨c, -, he⟩ := he
        obtain ⟨a, b, rfl, -, hb, hab⟩ := form c e he
        exact ⟨b, by simpa using hb, by
          rw [SimpleGraph.mem_incidenceFinset, SimpleGraph.mk'_mem_incidenceSet_iff]
          exact ⟨hab, Or.inr rfl⟩⟩
      · intro c _ c' _ hcc
        change Disjoint (bd G (C c)) (bd G (C c'))
        rw [Finset.disjoint_left]
        intro e he he'
        obtain ⟨a, b, rfl, ha, hb, -⟩ := form c e he
        obtain ⟨a', b', h', ha', hb', -⟩ := form c' _ he'
        rw [Sym2.eq_iff] at h'
        rcases h' with ⟨g, -⟩ | ⟨g, -⟩
        · exact hcc (uniq c c' a ha (g ▸ ha'))
        · exact nu c a ha (g ▸ hb')
    have h4 : (u.toFinset.biUnion fun v => G.incidenceFinset v).card ≤ u.toFinset.card * 3 :=
      Finset.card_biUnion_le_card_mul _ _ _ fun v _ => by
        rw [SimpleGraph.card_incidenceFinset_eq_degree, h3 v]
    rw [Set.ncard_eq_toFinset_card', Set.ncard_eq_toFinset_card'] at hu
    omega
  rw [SimpleGraph.Subgraph.isPerfectMatching_iff] at hM
  choose μ hμ hu using hM
  exact ⟨μ, fun x => (hμ x).adj_sub, fun x => (hu (μ x) x (hμ x).symm).symm⟩

end Matching

section Final
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- the graph without the matching edges -/
def rest (G : SimpleGraph V) (μ : V → V) (inv : ∀ x, μ (μ x) = x) : SimpleGraph V where
  Adj x y := G.Adj x y ∧ y ≠ μ x
  symm := ⟨fun x y h => ⟨h.1.symm, fun e => h.2 (by rw [e, inv])⟩⟩
  loopless := ⟨fun x h => h.1.ne rfl⟩

/-- **Paired cycles theorem.** Fix a perfect matching of a finite simple cubic graph.
Group the cycles left after removing the matching into single cycles and pairs
joined by a matching edge. If each nonempty proper union of groups has at least
3s−3 leaving edges or two groups on opposite sides joined by at least s−1 edges, there is a connected edge partition of size s with at most
one smaller last piece. No lower bound applies to cuts splitting groups. -/
theorem cubic_paired_bundles {B : Type*} [DecidableEq B] [Fintype B] {s : ℕ}
    (hs : 3 ≤ s) (G : SimpleGraph V) [DecidableRel G.Adj]
    (h3 : G.IsRegularOfDegree 3) (μ : V → V) (hμ : ∀ x, G.Adj x (μ x))
    (inv : ∀ x, μ (μ x) = x) (κ : V → B) (blocks : CycleBlocks (rest G μ inv) μ κ)
    (large : ∀ A : Finset B, A.Nonempty → A ≠ Finset.univ →
      3 * s - 3 ≤ (bd G (Finset.univ.filter fun x => κ x ∈ A)).card ∨
      ∃ i ∈ A, ∃ j ∈ Aᶜ, s - 1 ≤
        (Finset.univ.filter fun v => κ v = i ∧ κ (μ v) = j).card) :
    HasSPartition G s := by
  classical
  rcases isEmpty_or_nonempty V with hV | ⟨⟨w⟩⟩
  · exact hasSPartition_of_subsingleton G s
  set F := rest G μ inv with hFdef
  have FA : ∀ x y, F.Adj x y ↔ G.Adj x y ∧ y ≠ μ x := fun _ _ => Iff.rfl
  have n2 : ∀ x, (F.neighborSet x).ncard = 2 := by
    intro x
    have : F.neighborSet x = (((G.neighborFinset x).erase (μ x) : Finset V) : Set V) := by
      ext y
      rw [SimpleGraph.mem_neighborSet, FA, Finset.mem_coe, Finset.mem_erase,
        SimpleGraph.mem_neighborFinset]
      tauto
    rw [this, Set.ncard_coe_finset, Finset.card_erase_of_mem (by simpa using hμ x),
      SimpleGraph.card_neighborFinset_eq_degree, h3 x]
  have FC : F.IsCycles := fun x _ => n2 x
  have κF : ∀ x y, F.Adj x y → κ x = κ y := by
    intro x y h
    have e : F.connectedComponentMk x = F.connectedComponentMk y :=
      SimpleGraph.ConnectedComponent.eq.mpr h.reachable
    rcases blocks (κ y) with ⟨v, hv⟩ | ⟨v, -, hv⟩
    · exact (hv x).mpr (e.trans ((hv y).mp rfl))
    · exact (hv x).mpr (((hv y).mp rfl).imp (e.trans ·) (e.trans ·))
  let S : B → B → Finset V := fun c c' =>
    Finset.univ.filter fun v => κ v = c ∧ κ (μ v) = c'
  have mS : ∀ c c' v, v ∈ S c c' ↔ κ v = c ∧ κ (μ v) = c' := by intro c c' v; simp [S]
  have Ssym : ∀ c c', (S c c').card = (S c' c).card := by
    intro c c'
    refine Finset.card_bij (fun v _ => μ v) ?_ ?_ ?_
    · intro v hv; rw [mS] at hv ⊢; rw [inv]; exact hv.symm
    · intro v _ v' _ e; rw [← inv v, ← inv v', e]
    · intro v hv; exact ⟨μ v, by rw [mS] at hv ⊢; rw [inv]; exact hv.symm, inv v⟩
  let m : B → B → ℕ := fun c c' =>
    if c = c' then 0 else (S c c').card
  have msym : ∀ c c', m c c' = m c' c := by
    intro c c'; simp only [m, eq_comm (a := c) (b := c'), Ssym c c']
  have mdiag : ∀ c, m c c = 0 := by intro c; simp [m]
  -- unions of cycles
  let X : Finset B → Finset V := fun A => Finset.univ.filter fun v => κ v ∈ A
  have mX : ∀ A v, v ∈ X A ↔ κ v ∈ A := by intro A v; simp [X]
  have bX : ∀ A, bd G (X A) ⊆ ((X A).filter fun v => κ (μ v) ∉ A).image fun v => s(v, μ v) := by
    intro A e he
    induction e with
    | _ a b =>
      rw [mem_bd, mX, mX] at he
      obtain ⟨hab, ho⟩ := he
      rw [Finset.mem_image]
      by_cases hb : b = μ a
      · subst hb
        rcases ho with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact ⟨a, by rw [Finset.mem_filter, mX]; exact ⟨h1, h2⟩, rfl⟩
        · exact ⟨μ a, by rw [Finset.mem_filter, mX, inv]; exact ⟨h2, h1⟩, by
            rw [inv, Sym2.eq_swap]⟩
      · have := κF a b ((FA a b).mpr ⟨hab, hb⟩)
        rw [this] at ho; tauto
  have cut : ∀ A : Finset B, A.Nonempty → A ≠ Finset.univ →
      3 * s - 3 ≤ ∑ c ∈ A, ∑ c' ∈ Aᶜ, m c c' ∨
      ∃ i ∈ A, ∃ j ∈ Aᶜ, s - 1 ≤ m i j := by
    intro A ne nU
    rcases large A ne nU with h1 | ⟨i, hi, j, hj, hij⟩
    swap
    · right
      have neij : i ≠ j := by rintro rfl; exact Finset.mem_compl.mp hj hi
      exact ⟨i, hi, j, hj, by unfold m; rw [ite_eq_right neij]; exact hij⟩
    left
    refine h1.trans ((Finset.card_le_card (bX A)).trans (Finset.card_image_le.trans (le_of_eq ?_)))
    rw [Finset.card_eq_sum_card_fiberwise (f := κ) (t := A) (fun v hv => by
      have hv := Finset.mem_coe.mp hv
      rw [Finset.mem_filter, mX] at hv; exact hv.1)]
    refine Finset.sum_congr rfl fun c hcA => ?_
    rw [Finset.card_eq_sum_card_fiberwise (f := fun v => κ (μ v)) (t := Aᶜ) (fun v hv => by
      have hv := Finset.mem_coe.mp hv
      rw [Finset.mem_filter, Finset.mem_filter] at hv
      exact Finset.mem_coe.mpr (Finset.mem_compl.mpr hv.1.2))]
    refine Finset.sum_congr rfl fun c' hc' => ?_
    have hne : c ≠ c' := by rintro rfl; exact Finset.mem_compl.mp hc' hcA
    simp only [m, hne, ite_false]
    congr 1; ext v
    simp only [Finset.mem_filter, mX, mS]
    constructor
    · rintro ⟨⟨-, h1⟩, h2⟩; exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨⟨⟨h1 ▸ hcA, h2 ▸ Finset.mem_compl.mp hc'⟩, h1⟩, h2⟩
  -- Temporarily add 3s edges to each bundle already covering all residues.
  let M' : B → B → ℕ := fun i j => if s - 1 ≤ m i j then m i j + 3 * s else m i j
  have sy' : ∀ i j, M' i j = M' j i := by
    intro i j
    unfold M'
    rw [msym i j]
  have dg' : ∀ i, M' i i = 0 := by
    intro i
    unfold M'
    rw [mdiag, ite_eq_right (show ¬ s - 1 ≤ 0 by omega)]
  have cut' : ∀ A : Finset B, A.Nonempty → A ≠ Finset.univ →
      3 * s - 3 ≤ ∑ c ∈ A, ∑ c' ∈ Aᶜ, M' c c' := by
    intro A ne nU
    rcases cut A ne nU with h | ⟨i, hi, j, hj, hij⟩
    · refine h.trans (Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_)
      unfold M'; split <;> omega
    · have h1 : M' i j ≤ ∑ y ∈ Aᶜ, M' i y :=
        Finset.single_le_sum (f := M' i) (fun _ _ => Nat.zero_le _) hj
      have h2 : (∑ y ∈ Aᶜ, M' i y) ≤ ∑ x ∈ A, ∑ y ∈ Aᶜ, M' x y :=
        Finset.single_le_sum (f := fun x => ∑ y ∈ Aᶜ, M' x y) (fun _ _ => Nat.zero_le _) hi
      refine le_trans ?_ (h1.trans h2)
      rw [show M' i j = m i j + 3 * s from ite_eq_left hij]
      omega
  -- the wanted numbers
  let ρ : V → ℕ := fun v => Fintype.equivFin V v
  have ρi : ∀ v v', ρ v = ρ v' → v = v' := fun v v' e =>
    (Fintype.equivFin V).injective (Fin.ext e)
  let σ : B → ℕ := fun c => Fintype.equivFin _ c
  have σi : ∀ c c', σ c = σ c' → c = c' := fun c c' e =>
    (Fintype.equivFin B).injective (Fin.ext e)
  let ch : B → ℕ := fun c => ((S c c).filter fun v => ρ v < ρ (μ v)).card
  let sz : B → ℕ := fun c => (Finset.univ.filter fun v => κ v = c).card
  let r := κ w
  obtain ⟨E0, hE0⟩ := even_M (m := fun c c' => (M' c c' : ℤ)) (fun c c' => by rw [sy'])
    (fun c => by simp [dg']) (Finset.univ : Finset B)
  let q : B → ℤ := fun c =>
    if c = r then E0 + ∑ c ∈ Finset.univ.erase r, ((sz c : ℤ) + ch c) else - ((sz c : ℤ) + ch c)
  obtain ⟨g, g1, g2⟩ := modulo_orientation hs M' sy' dg' cut' q (by
    refine ⟨0, ?_⟩
    unfold M at hE0
    rw [hE0, ← Finset.add_sum_erase _ _ (Finset.mem_univ r)]
    have : ∑ c ∈ Finset.univ.erase r, q c = - ∑ c ∈ Finset.univ.erase r, ((sz c : ℤ) + ch c) := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun c hc => ite_eq_right (Finset.ne_of_mem_erase hc)
    rw [this]; simp only [q, ite_true]; ring)
  -- Reduce one directed count modulo s in each enlarged bundle.
  let f : B → B → ℕ := fun i j =>
    if s - 1 ≤ m i j then
      if σ i < σ j then g i j % s else m i j - g j i % s
    else g i j
  have small : ∀ i j, g i j % s < s := fun i j => Nat.mod_lt _ (by omega)
  have f1 : ∀ i j, f i j + f j i = m i j := by
    intro i j
    have a := g1 i j
    unfold M' at a
    unfold f
    rw [msym j i]
    by_cases big : s - 1 ≤ m i j
    · have diff : σ i ≠ σ j := by
        intro e
        have e' := σi i j e
        subst j; rw [mdiag] at big; omega
      rw [ite_eq_left big, ite_eq_left big]
      have := small i j; have := small j i
      split_ifs <;> omega
    · simpa [big] using a
  have adjust : ∀ i j, ∃ k : ℤ, (f i j : ℤ) = (g i j : ℤ) + s * k := by
    intro i j
    by_cases big : s - 1 ≤ m i j
    · have a := g1 i j
      unfold M' at a
      rw [ite_eq_left big] at a
      unfold f
      rw [ite_eq_left big]
      split
      · refine ⟨-((g i j / s : ℕ) : ℤ), ?_⟩
        have e : ((g i j % s : ℕ) : ℤ) + (s : ℤ) * ((g i j / s : ℕ) : ℤ) = (g i j : ℤ) := by
          exact_mod_cast Nat.mod_add_div (g i j) s
        rw [mul_neg]
        omega
      · refine ⟨((g j i / s : ℕ) : ℤ) - 3, ?_⟩
        have e : ((g j i % s : ℕ) : ℤ) + (s : ℤ) * ((g j i / s : ℕ) : ℤ) = (g j i : ℤ) := by
          exact_mod_cast Nat.mod_add_div (g j i) s
        have := small j i
        rw [mul_sub]
        omega
    · exact ⟨0, by unfold f; rw [ite_eq_right big]; simp⟩
  have f2 : ∀ i, ∃ j : ℤ, (∑ y, f i y : ℤ) = q i + s * j := by
    intro i
    obtain ⟨j, hj⟩ := g2 i
    choose k hk using adjust i
    refine ⟨j + ∑ y, k y, ?_⟩
    rw [Finset.sum_congr rfl (fun y _ => hk y), Finset.sum_add_distrib, ← Finset.mul_sum, hj]
    ring
  -- choosing the owners
  have hT : ∀ c c', ∃ T ⊆ S c c', c ≠ c' → T.card = f c c' := by
    intro c c'
    by_cases hcc : c = c'
    · exact ⟨∅, by simp, fun h => absurd hcc h⟩
    · have : f c c' ≤ (S c c').card := by
        have := f1 c c'
        simp only [m, hcc, ite_false] at this; omega
      obtain ⟨T, h1, h2⟩ := Finset.exists_subset_card_eq this
      exact ⟨T, h1, fun _ => h2⟩
  choose T TS Tc using hT
  let O : Finset V := Finset.univ.filter fun v =>
    if κ v = κ (μ v) then ρ v < ρ (μ v) else
      if σ (κ v) < σ (κ (μ v)) then v ∈ T (κ v) (κ (μ v)) else μ v ∉ T (κ (μ v)) (κ v)
  have mO : ∀ v, v ∈ O ↔ if κ v = κ (μ v) then ρ v < ρ (μ v) else
      if σ (κ v) < σ (κ (μ v)) then v ∈ T (κ v) (κ (μ v)) else μ v ∉ T (κ (μ v)) (κ v) := by
    intro v; simp [O]
  have hO : ∀ v, v ∈ O ↔ μ v ∉ O := by
    intro v
    rw [mO, mO, inv]
    by_cases h1 : κ v = κ (μ v)
    · rw [ite_eq_left h1, ite_eq_left h1.symm]
      have : ρ v ≠ ρ (μ v) := fun e => (hμ v).ne (ρi _ _ e)
      omega
    · rw [ite_eq_right h1, ite_eq_right (Ne.symm h1)]
      have : σ (κ v) ≠ σ (κ (μ v)) := fun e => h1 (σi _ _ e)
      by_cases h2 : σ (κ v) < σ (κ (μ v))
      · rw [ite_eq_left h2, ite_eq_right (by omega), not_not]
      · rw [ite_eq_right h2, ite_eq_left (by omega)]
  have cO : ∀ c, (O.filter fun v => κ v = c).card = ch c + ∑ c', f c c' := by
    intro c
    rw [Finset.card_eq_sum_card_fiberwise (f := fun v => κ (μ v)) (t := Finset.univ)
      (fun _ _ => Finset.mem_coe.mpr (Finset.mem_univ _))]
    have : ∀ c' ∈ Finset.univ, ((O.filter fun v => κ v = c).filter fun v => κ (μ v) = c').card =
        (if c' = c then ch c else 0) + f c c' := by
      intro c' _
      by_cases hcc : c' = c
      · subst hcc
        have f0 : f c' c' = 0 := by have := f1 c' c'; rw [mdiag] at this; omega
        rw [ite_eq_left rfl, f0, add_zero]
        simp only [ch]
        congr 1; ext v
        simp only [Finset.mem_filter, mO, mS]
        constructor
        · rintro ⟨⟨h1, h2⟩, h4⟩
          rw [ite_eq_left (h2.trans h4.symm)] at h1; exact ⟨⟨h2, h4⟩, h1⟩
        · rintro ⟨⟨h2, h4⟩, h1⟩
          rw [ite_eq_left (h2.trans h4.symm)]; exact ⟨⟨h1, h2⟩, h4⟩
      · rw [ite_eq_right hcc, zero_add]
        have hcc' : c ≠ c' := Ne.symm hcc
        by_cases hlt : σ c < σ c'
        · rw [← Tc c c' hcc']
          congr 1; ext v
          simp only [Finset.mem_filter, mO]
          constructor
          · rintro ⟨⟨h1, rfl⟩, rfl⟩
            rwa [ite_eq_right hcc', ite_eq_left hlt] at h1
          · intro hv
            obtain ⟨rfl, rfl⟩ := (mS _ _ _).mp (TS _ _ hv)
            rw [ite_eq_right hcc', ite_eq_left hlt]; exact ⟨⟨hv, rfl⟩, rfl⟩
        · have h5 : f c c' = (S c' c \ T c' c).card := by
            have h6 := f1 c c'
            have h7 := Finset.card_sdiff_add_card_eq_card (TS c' c)
            rw [Tc c' c hcc] at h7
            simp only [m, hcc', ite_false] at h6
            rw [Ssym] at h6; omega
          rw [h5]
          refine Finset.card_bij (fun v _ => μ v) ?_ ?_ ?_
          · intro v hv
            simp only [Finset.mem_filter, mO] at hv
            obtain ⟨⟨h1, rfl⟩, rfl⟩ := hv
            rw [ite_eq_right hcc', ite_eq_right hlt] at h1
            rw [Finset.mem_sdiff, mS, inv]; exact ⟨⟨rfl, rfl⟩, h1⟩
          · intro v _ v' _ e; rw [← inv v, ← inv v', e]
          · intro v hv
            rw [Finset.mem_sdiff, mS] at hv
            obtain ⟨⟨rfl, rfl⟩, h1⟩ := hv
            refine ⟨μ v, ?_, inv v⟩
            simp only [Finset.mem_filter, mO, inv]
            rw [ite_eq_right hcc', ite_eq_right hlt]; exact ⟨⟨h1, by trivial⟩, by trivial⟩
    rw [Finset.sum_congr rfl this, Finset.sum_add_distrib, Finset.sum_ite_eq']
    simp
  refine paired_partition (by omega) F μ O κ blocks ?_ ?_ inv hO ?_ r ?_
  · intro x y
    rw [FA]
    constructor
    · intro hxy; by_cases e : y = μ x
      · exact Or.inr e
      · exact Or.inl ⟨hxy, e⟩
    · rintro (hxy | rfl)
      · exact hxy.1
      · exact hμ x
  · intro x hx; exact ((FA _ _).mp hx).2 rfl
  · intro c
    have hx : c ∈ (F.connectedComponentMk c).supp := SimpleGraph.ConnectedComponent.connectedComponentMk_mem
    have ne : (F.neighborSet c).Nonempty := Set.nonempty_of_ncard_ne_zero (by rw [n2]; omega)
    obtain ⟨p, hp, hv⟩ := FC.exists_cycle_toSubgraph_verts_eq_connectedComponentSupp
      (c := F.connectedComponentMk c) (v := c) hx ne
    refine ⟨p, hp, hv, fun y hy z hz => ?_⟩
    rw [← SimpleGraph.Walk.adj_toSubgraph_iff_mem_edges]
    exact (hp.adj_toSubgraph_iff_of_isCycles FC (by rw [hv]; exact hy) z).mpr hz
  · intro c hc
    obtain ⟨j, hj⟩ := f2 c
    have hq : q c = - ((sz c : ℤ) + ch c) := ite_eq_right hc
    have h1 : ((sz c + (ch c + ∑ c', f c c') : ℕ) : ℤ) = s * j := by
      push_cast; rw [hj, hq]; ring
    have h2 : (s : ℤ) ∣ ((sz c + (ch c + ∑ c', f c c') : ℕ) : ℤ) := ⟨j, h1⟩
    obtain ⟨j', hj'⟩ := Int.natCast_dvd_natCast.mp h2
    exact ⟨j', by rw [cO]; exact hj'⟩

end Final
end FileR
end J5Bundles
#print axioms J5Bundles.cubic_paired_bundles
