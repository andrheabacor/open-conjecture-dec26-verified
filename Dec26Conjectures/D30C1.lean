import Mathlib.RingTheory.Valuation.LocalSubring
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.Algebra.Polynomial.Lifts
import Mathlib.Algebra.CharP.Basic
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.NumberTheory.Bertrand
import Mathlib.RingTheory.Int.Basic

/-!
# Two all-degree families in MathOverflow 515697
The valuation-ring existence, monic division and reflected coefficient calculations
are adapted from PmM5.lean, using Migita's prime reduction. Here we keep track of
the reduced roots and use the beta recurrence at a repeated extremal root.
Separately, binomial coefficients give a support test at an arbitrary prime.
-/

open Polynomial Finset IsLocalRing
noncomputable section
namespace D30C1

/-- `B` has constant term `1` and `B * Q` is the weighted square of `B` with weights `w`:
the coefficient of `y ^ n` in `B * Q` is `∑_{i+j=n} w i j * B_i * B_j`. -/
def Sol {R : Type*} [CommRing R] (w : ℕ → ℕ → R) (B Q : R[X]) : Prop :=
  B.coeff 0 = 1 ∧ ∀ n, (B * Q).coeff n =
    ∑ x ∈ antidiagonal n, w x.1 x.2 * (B.coeff x.1 * B.coeff x.2)

lemma Sol.map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) {w : ℕ → ℕ → R}
    {B Q : R[X]} (h : Sol w B Q) : Sol (fun i j => f (w i j)) (B.map f) (Q.map f) := by
  refine ⟨by rw [coeff_map, h.1, map_one], fun n => ?_⟩
  rw [← Polynomial.map_mul, coeff_map, h.2 n, map_sum]
  simp only [coeff_map, map_mul]

lemma Sol.scale {R : Type*} [CommRing R] (μ : R) {w : ℕ → ℕ → R}
    {B Q : R[X]} (h : Sol w B Q) :
    Sol w (B.comp (C μ * X)) (Q.comp (C μ * X)) := by
  refine ⟨by simp [comp_C_mul_X_coeff, h.1], fun n => ?_⟩
  rw [← mul_comp, comp_C_mul_X_coeff, h.2 n, Finset.sum_mul]
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [comp_C_mul_X_coeff, comp_C_mul_X_coeff, ← mem_antidiagonal.mp hx, pow_add]
  ring

lemma Sol.residue_of_lift (V : ValuationSubring ℂ)
    (w : ℕ → ℕ → V) (B2 : V[X]) {Q1 : ℂ[X]}
    (h1 : Sol (fun i j => (w i j : ℂ)) (B2.map V.subtype) Q1) :
    ∃ Q', Sol (fun i j => residue V (w i j)) (B2.map (residue V)) Q' := by
  classical
  let B1 := B2.map V.subtype
  have hB2 : B2.map V.subtype = B1 := rfl
  have hB1c (n : ℕ) : B1.coeff n ∈ V := by
    rw [← hB2, coeff_map]
    exact (B2.coeff n).2
  have hQ1c : ∀ n, Q1.coeff n ∈ V := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      have he := h1.2 n
      rw [coeff_mul, ← Finset.add_sum_erase _ _ (show ((0, n) : ℕ × ℕ) ∈ antidiagonal n by simp),
        h1.1, one_mul] at he
      rw [eq_sub_of_add_eq he]
      apply V.toSubring.sub_mem
      · exact V.toSubring.sum_mem fun x _ =>
          V.mul_mem _ _ (w x.1 x.2).2 (V.mul_mem _ _ (hB1c _) (hB1c _))
      · refine V.toSubring.sum_mem fun x hx => V.mul_mem _ _ (hB1c _) (ih _ ?_)
        obtain ⟨hne, hx⟩ := Finset.mem_erase.mp hx
        have hs := mem_antidiagonal.mp hx
        by_contra hc
        exact hne (Prod.ext (by simp; omega) (by simp; omega))
  obtain ⟨Q2, hQ2⟩ := (mem_lifts Q1).mp ((lifts_iff_coeff_lifts (f := V.subtype) Q1).mpr
    fun n => ⟨⟨_, hQ1c n⟩, rfl⟩)
  have hinj : Function.Injective V.subtype := Subtype.val_injective
  have hc (n : ℕ) : V.subtype (B2.coeff n) = B1.coeff n := by rw [← hB2, coeff_map]
  have h2 : Sol w B2 Q2 := by
    refine ⟨hinj ?_, fun n => hinj ?_⟩
    · rw [hc, h1.1, map_one]
    · rw [← coeff_map, Polynomial.map_mul, hB2, hQ2, h1.2 n, map_sum]
      simp only [map_mul, hc]
      rfl
  exact ⟨_, h2.map (residue V)⟩

/-- Every prime is the residue characteristic of some valuation ring of a characteristic
zero field. -/
theorem exists_valuationSubring (F : Type*) [Field F] [CharZero F] {p : ℕ} (hp : p.Prime) :
    ∃ V : ValuationSubring F, CharP (ResidueField V) p := by
  let A : Subring F := (Int.castRingHom F).range
  let pA : A := ⟨(p : F), p, by simp⟩
  have hI : Ideal.span {pA} ≠ ⊤ := by
    intro h
    rw [Ideal.span_singleton_eq_top, isUnit_iff_exists_inv] at h
    obtain ⟨⟨_, n, rfl⟩, hn⟩ := h
    have hn' : ((p : F)) * (n : F) = 1 := congrArg Subtype.val hn
    have : (p : ℤ) * n = 1 := by exact_mod_cast hn'
    have := Int.isUnit_iff.mp (IsUnit.of_mul_eq_one _ this)
    have := hp.two_le
    omega
  obtain ⟨V, -, hV⟩ := Ideal.image_subset_nonunits_valuationSubring _ hI
  refine ⟨V, ?_⟩
  have h0 : ((p : ℕ) : ResidueField V) = 0 := by
    have h1 : ((p : V) : F) ∈ V.nonunits := by
      have := hV ⟨pA, Ideal.subset_span rfl, rfl⟩
      simpa [pA] using this
    rw [ValuationSubring.coe_mem_nonunits_iff] at h1
    rw [← map_natCast (residue V)]
    exact (residue_eq_zero_iff _).mpr h1
  refine ⟨fun x => ⟨fun hx => ?_, ?_⟩⟩
  · by_contra hnd
    have hcop : IsCoprime (p : ℤ) (x : ℤ) :=
      Nat.isCoprime_iff_coprime.mpr ((Nat.Prime.coprime_iff_not_dvd hp).mpr hnd)
    obtain ⟨a, b, hab⟩ := hcop
    have := congrArg (Int.cast : ℤ → ResidueField V) hab
    push_cast at this
    rw [h0, hx, mul_zero, mul_zero, add_zero] at this
    exact zero_ne_one this
  · rintro ⟨c, rfl⟩
    rw [Nat.cast_mul, h0, zero_mul]

/-- Descending convolution weight with the common denominator (2d+1)! cleared. -/
private def cw (d i j : ℕ) : ℕ :=
  (d+d+1).descFactorial (i+j) * (d-i).factorial * (d-j).factorial

/-- The convolution square `H_A(x) = ∫₀ˣ A(t) A(x-t) dt`, by the coefficient formula
`∑_{i,j} i! j! / (i+j+1)! * a_i * a_j * x^(i+j+1)` displayed in MathOverflow 515697. -/
def convolutionSquare (A : ℂ[X]) : ℂ[X] :=
  ∑ i ∈ range (A.natDegree + 1), ∑ j ∈ range (A.natDegree + 1),
    C ((i.factorial : ℂ) * (j.factorial : ℂ) / ((i + j + 1).factorial : ℂ) *
      A.coeff i * A.coeff j) * X ^ (i + j + 1)

/-- `β(i,j) = i! j! / (i+j+1)!`. -/
def beta (i j : ℕ) : ℂ :=
  (i.factorial : ℂ) * (j.factorial : ℂ) / ((i + j + 1).factorial : ℂ)

lemma beta_ne_zero (i j : ℕ) : beta i j ≠ 0 := by
  unfold beta
  have h (n : ℕ) : ((n.factorial : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  exact div_ne_zero (mul_ne_zero (h i) (h j)) (h _)

lemma sum_square_eq_antidiagonal {K : Type*} [Field K] (d n : ℕ) (f : ℕ → ℕ → K) :
    (∑ i ∈ range (d + 1), ∑ j ∈ range (d + 1), if i + j = n then f i j else 0) =
      ∑ x ∈ antidiagonal n, if x.1 ≤ d ∧ x.2 ≤ d then f x.1 x.2 else 0 := by
  rw [← Finset.sum_product', ← Finset.sum_filter, ← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext ⟨i, j⟩
  simp only [mem_filter, mem_product, mem_range, mem_antidiagonal]
  omega

lemma coeff_reflect_convolutionSquare (A : ℂ[X]) {d : ℕ} (hd : A.natDegree = d) (n : ℕ) :
    (reflect (2 * d + 1) (convolutionSquare A)).coeff n =
      ∑ x ∈ antidiagonal n, if x.1 ≤ d ∧ x.2 ≤ d then
        beta (d - x.1) (d - x.2) * (A.coeff (d - x.1) * A.coeff (d - x.2)) else 0 := by
  rw [← sum_square_eq_antidiagonal d n fun i j =>
    beta (d - i) (d - j) * (A.coeff (d - i) * A.coeff (d - j)), coeff_reflect,
    convolutionSquare, hd]
  simp only [finsetSum_coeff, coeff_C_mul_X_pow]
  rw [← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [mem_range] at hi hj
  have e1 : d + 1 - 1 - i = d - i := by omega
  have e2 : d + 1 - 1 - j = d - j := by omega
  have hc : (revAt (2 * d + 1) n = d - i + (d - j) + 1) ↔ i + j = n := by
    rcases le_or_gt n (2 * d + 1) with h | h
    · rw [revAt_le h]; omega
    · rw [revAt_eq_self_of_lt h]; omega
  rw [e1, e2]
  simp only [hc, beta, mul_assoc]

lemma natDegree_convolutionSquare_le (A : ℂ[X]) :
    (convolutionSquare A).natDegree ≤ 2 * A.natDegree + 1 :=
  natDegree_sum_le_of_forall_le _ _ fun i hi => natDegree_sum_le_of_forall_le _ _ fun j hj =>
    (natDegree_C_mul_X_pow_le _ _).trans (by rw [mem_range] at hi hj; omega)

/-- Normalised weights in descending order: `β(d-i,d-j)/β(d,d)`, zero outside the square. -/
def ratio (d i j : ℕ) : ℂ :=
  if i ≤ d ∧ j ≤ d then beta (d - i) (d - j) / beta d d else 0

lemma reflected_sol {d : ℕ} {A : ℂ[X]} (hA : A ≠ 0) (hd : A.natDegree = d)
    (h : A ∣ convolutionSquare A) :
    ∃ Q, Sol (ratio d) (C (A.coeff d)⁻¹ * reflect d A) Q := by
  obtain ⟨Q,hQ⟩ := h
  have ha : A.coeff d ≠ 0 := by rw [← hd]; exact leadingCoeff_ne_zero.mpr hA
  have hb := beta_ne_zero d d
  have hQd : Q.natDegree ≤ d + 1 := by
    by_cases hQ0 : Q = 0
    · simp [hQ0]
    have h1 := natDegree_convolutionSquare_le A
    rw [hQ, natDegree_mul hA hQ0] at h1
    omega
  refine ⟨C ((A.coeff d)⁻¹ / beta d d) * reflect (d + 1) Q, ?_, fun n => ?_⟩
  · rw [coeff_C_mul, coeff_reflect, revAt_le (Nat.zero_le d), Nat.sub_zero, inv_mul_cancel₀ ha]
  · have hm : (C (A.coeff d)⁻¹ * reflect d A) * (C ((A.coeff d)⁻¹ / beta d d) *
        reflect (d + 1) Q) = C ((A.coeff d)⁻¹ * ((A.coeff d)⁻¹ / beta d d)) *
        reflect (2 * d + 1) (convolutionSquare A) := by
      rw [hQ, show 2 * d + 1 = d + (d + 1) by omega, reflect_mul A Q hd.le hQd, C_mul]
      ring
    rw [hm, coeff_C_mul, coeff_reflect_convolutionSquare A hd, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    unfold ratio
    split_ifs with hx
    · rw [coeff_C_mul, coeff_C_mul, coeff_reflect, coeff_reflect, revAt_le hx.1, revAt_le hx.2]
      ring
    · simp

lemma beta_eq_cw {d i j : ℕ} (hi : i ≤ d) (hj : j ≤ d) :
    beta (d - i) (d - j) = (cw d i j : ℂ) / ((d + d + 1).factorial : ℂ) := by
  have h : (d - i + (d - j) + 1).factorial * (d + d + 1).descFactorial (i + j) =
      (d + d + 1).factorial := by
    rw [show d - i + (d - j) + 1 = d + d + 1 - (i + j) by omega]
    exact Nat.factorial_mul_descFactorial (by omega)
  have h1 : ((d - i + (d - j) + 1).factorial : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have h2 : ((d + d + 1).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  rw [beta, div_eq_div_iff h1 h2, ← h, cw]
  push_cast
  ring

section Mass

variable {K : Type*} [Field K]

/-- Pair the first n+1 coefficients with a sequence of weights. -/
private def mass (B : K[X]) (n : ℕ) (f : ℕ → K) : K :=
  ∑ i ∈ range (n + 1), B.coeff i * f i

private lemma mass_step {B : K[X]} {n : ℕ} (h : B.natDegree ≤ n) (f : ℕ → K) :
    mass ((1-X)*B) (n+1) f = mass B n (fun i => f i - f (i+1)) := by
  simp only [mass, sub_mul, one_mul, coeff_sub, mul_sub, Finset.sum_sub_distrib]
  congr 1
  · rw [sum_range_succ, coeff_eq_zero_of_natDegree_lt (show B.natDegree < n+1 by omega)]
    simp
  · rw [sum_range_succ']
    simp [coeff_X_mul]

private lemma mass_pow {w : ℕ → ℕ → K} {d : ℕ} (h : w 0 0 = 1)
    (hr : ∀ i j, i < d → j < d → w (i+1) (j+1) = w i (j+1) + w (i+1) j)
    (m : ℕ) (hm : m ≤ d) :
    mass ((1-X)^m) m (fun i => mass ((1-X)^m) m (w i)) = 1 := by
  induction m with
  | zero => simp [mass,h]
  | succ n ih =>
    have hdeg : ((1-X : K[X])^n).natDegree ≤ n := by
      rw [natDegree_pow]
      have h1 : (1-X : K[X]).natDegree ≤ 1 := (natDegree_sub_le _ _).trans (by simp)
      simpa using Nat.mul_le_mul_left n h1
    rw [pow_succ', mass_step hdeg, ← ih (by omega)]
    unfold mass
    refine sum_congr rfl fun i hi => ?_
    change ((1-X : K[X])^n).coeff i *
      (mass ((1-X)*(1-X)^n) (n+1) (w i) - mass ((1-X)*(1-X)^n) (n+1) (w (i+1))) = _
    rw [mass_step hdeg, mass_step hdeg, mass, mass, ← sum_sub_distrib]
    congr 1
    refine sum_congr rfl fun j hj => ?_
    rw [mem_range] at hi hj
    rw [hr i j (by omega) (by omega)]
    ring

private lemma not_one_sub_pow {w : ℕ → ℕ → K} {d m : ℕ} {Q : K[X]}
    (h : w 0 0 = 1)
    (hr : ∀ i j, i < d → j < d → w (i+1) (j+1) = w i (j+1) + w (i+1) j)
    (hm : m ≤ d) (hp : 0 < m) (hs : Sol w ((1-X)^m) Q) : False := by
  let B := (1-X : K[X])^m
  have hb : B.natDegree ≤ m := by
    have h1 : (1-X : K[X]).natDegree ≤ 1 := (natDegree_sub_le _ _).trans (by simp)
    simpa [B,natDegree_pow] using Nat.mul_le_mul_left m h1
  have he : B*Q = ∑ i ∈ range (m+1), ∑ j ∈ range (m+1),
      C (w i j * (B.coeff i * B.coeff j)) * X ^ (i+j) := by
    ext n
    rw [hs.2]
    simp only [finsetSum_coeff, coeff_C_mul_X_pow]
    simp_rw [show ∀ i j : ℕ, n = i+j ↔ i+j = n from fun _ _ => eq_comm]
    rw [sum_square_eq_antidiagonal m n (fun i j => w i j * (B.coeff i * B.coeff j))]
    refine sum_congr rfl fun x _ => ?_
    split_ifs with hx
    · rfl
    · change w _ _ * (B.coeff _ * B.coeff _) = 0
      rcases not_and_or.mp hx with h1|h2
      · rw [coeff_eq_zero_of_natDegree_lt (hb.trans_lt (lt_of_not_ge h1)), zero_mul, mul_zero]
      · rw [coeff_eq_zero_of_natDegree_lt (hb.trans_lt (lt_of_not_ge h2)), mul_zero, mul_zero]
  have he' := congrArg (eval (1 : K)) he
  simp only [eval_mul, eval_finsetSum, eval_C, eval_pow, eval_X, one_pow, mul_one] at he'
  have hz : B.eval 1 = 0 := by simp [B, zero_pow hp.ne']
  rw [hz, zero_mul] at he'
  apply zero_ne_one (α := K)
  rw [he', ← mass_pow h hr m hm]
  simp only [mass, Finset.mul_sum]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  change w i j * (B.coeff i * B.coeff j) = B.coeff i * (B.coeff j * w i j)
  ring

end Mass

lemma beta_step (a b : ℕ) : beta a b = beta (a+1) b + beta a (b+1) := by
  unfold beta
  rw [show a+1+b+1 = (a+b+1)+1 by omega, show a+(b+1)+1 = (a+b+1)+1 by omega,
    Nat.factorial_succ (a+b+1), Nat.factorial_succ a, Nat.factorial_succ b]
  push_cast
  have ht : (a : ℂ) + b + 1 + 1 ≠ 0 := by exact_mod_cast (by omega : a+b+1+1 ≠ 0)
  have hf : (((a+b+1).factorial : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  field_simp
  ring

lemma ratio_step {d i j : ℕ} (hi : i < d) (hj : j < d) :
    ratio d (i+1) (j+1) = ratio d i (j+1) + ratio d (i+1) j := by
  simp only [ratio, ite_eq_left (show i+1 ≤ d ∧ j+1 ≤ d by omega),
    ite_eq_left (show i ≤ d ∧ j+1 ≤ d by omega), ite_eq_left (show i+1 ≤ d ∧ j ≤ d by omega)]
  rw [beta_step (d-(i+1)) (d-(j+1)), show d-(i+1)+1=d-i by omega,
    show d-(j+1)+1=d-j by omega, add_div]

lemma integral_weights {d p : ℕ} (hp : p.Prime) (hd : d < p) (hle : p ≤ 2*d+1)
    (V : ValuationSubring ℂ) [CharP (ResidueField V) p] :
    ∃ w : ℕ → ℕ → V, (∀ i j, (w i j : ℂ) = ratio d i j) ∧
      (∀ i j, 2*d+1-p < i+j → residue V (w i j) = 0) := by
  have hun : IsUnit ((d.factorial : ℕ) : V) := by
    rw [← residue_ne_zero_iff_isUnit, map_natCast, Ne, CharP.cast_eq_zero_iff (ResidueField V) p,
      hp.dvd_factorial]
    omega
  obtain ⟨b,hb⟩ := (hun.mul hun).exists_right_inv
  let w : ℕ → ℕ → V := fun i j => if i ≤ d ∧ j ≤ d then (cw d i j : V) * b else 0
  refine ⟨w, fun i j => ?_, fun i j hij => ?_⟩
  · by_cases hij : i ≤ d ∧ j ≤ d
    · have hb' : (d.factorial : ℂ) * d.factorial * (b : ℂ) = 1 := by
        simpa using congrArg Subtype.val hb
      have h0 := beta_eq_cw (Nat.zero_le d) (Nat.zero_le d)
      rw [Nat.sub_zero, show cw d 0 0 = d.factorial*d.factorial by simp [cw], Nat.cast_mul] at h0
      simp only [w, ratio, ite_eq_left hij, beta_eq_cw hij.1 hij.2]
      rw [eq_div_iff (beta_ne_zero _ _), h0]
      push_cast
      rw [← mul_div_assoc]
      congr 1
      linear_combination (cw d i j : ℂ) * hb'
    · simp only [w,ratio,ite_eq_right hij]
      rfl
  · by_cases h : i ≤ d ∧ j ≤ d
    · have h1 := Nat.factorial_mul_descFactorial (show i+j ≤ d+d+1 by omega)
      have h2 := (hp.dvd_factorial.mpr (show p ≤ d+d+1 by omega))
      rw [← h1] at h2
      have h3 := (hp.dvd_mul.mp h2).resolve_left (by rw [hp.dvd_factorial]; omega)
      have h4 : p ∣ cw d i j := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h3 _) _
      simp only [w, ite_eq_left h, map_mul, map_natCast,
        (CharP.cast_eq_zero_iff (ResidueField V) p _).mpr h4, zero_mul]
    · simp [w,h]

lemma reduced_constraints {d p : ℕ} (hp : p.Prime) (hd : d < p) (hle : p ≤ 2*d+1)
    (V : ValuationSubring ℂ) [CharP (ResidueField V) p]
    (B : V[X]) {Q : ℂ[X]} (hs : Sol (ratio d) (B.map V.subtype) Q) :
    (B.map (residue V)).natDegree ≤ 2*d+1-p ∧
    ∀ m : ℕ, 0 < m → m ≤ d → B.map (residue V) ≠ (1-X)^m := by
  obtain ⟨w, hw, hw0⟩ := integral_weights hp hd hle V
  have h1 : Sol (fun i j => (w i j : ℂ)) (B.map V.subtype) Q := by simpa only [hw] using hs
  obtain ⟨T, ht⟩ := Sol.residue_of_lift V w B h1
  have hw1 : w 0 0 = 1 := by
    apply Subtype.ext
    rw [hw]
    simp [ratio, beta_ne_zero]
  have h00 : residue V (w 0 0) = 1 := by rw [hw1, map_one]
  constructor
  · have hh : (B.map (residue V) * T).coeff 0 = 1 := by
      rw [ht.2]
      simp only [Nat.antidiagonal_zero, sum_singleton, h00, ht.1, one_mul]
    have hn : B.map (residue V) * T ≠ 0 := fun he => by simp [he] at hh
    apply le_trans (natDegree_le_of_dvd (dvd_mul_right _ T) hn)
    rw [natDegree_le_iff_coeff_eq_zero]
    intro n hn'
    rw [ht.2 n]
    exact sum_eq_zero fun x hx =>
      mul_eq_zero_of_left (hw0 _ _ (by rw [mem_antidiagonal.mp hx]; exact hn')) _
  · intro m hm hmd he
    rw [he] at ht
    refine not_one_sub_pow (w := fun i j => residue V (w i j)) h00 ?_ hmd hm ht
    intro i j hi hj
    rw [← map_add]
    apply congrArg (residue V)
    apply Subtype.ext
    change (w (i+1) (j+1) : ℂ) = (w i (j+1) : ℂ) + (w (i+1) j : ℂ)
    rw [hw, hw, hw, ratio_step hi hj]

section Roots

variable {ι : Type*}

lemma reverse_split (s : Finset ι) (r : ι → ℂ) (u : ℂ) :
    ((∏ i ∈ s, (X-C (r i))).reverse).comp (C u * X) =
    ∏ i ∈ s, (1 - C (r i * u) * X) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Polynomial.reverse]
  | @insert i s hi ih =>
    have hh : (X-C (r i)).reverse = 1 - C (r i) * X := by
      rw [Polynomial.reverse, natDegree_X_sub_C, reflect_sub, reflect_one_X, reflect_C, pow_one]
    rw [prod_insert hi, prod_insert hi, reverse_mul_of_domain, hh, mul_comp, ih, sub_comp,
      one_comp, C_mul_comp, X_comp, C_mul, mul_assoc]

lemma scaled_solution {s : Finset ι} {r : ι → ℂ} {c : ℂ} (hc : c ≠ 0)
    (h : C c * (∏ i ∈ s, (X-C (r i))) ∣
      convolutionSquare (C c * (∏ i ∈ s, (X-C (r i))))) (u : ℂ) :
    ∃ Q, Sol (ratio s.card) (∏ i ∈ s, (1 - C (r i * u) * X)) Q := by
  let P := ∏ i ∈ s, (X-C (r i))
  have hP : P.Monic := monic_prod_X_sub_C r s
  have hdeg : (C c * P).natDegree = s.card := by
    rw [natDegree_C_mul hc]
    unfold P
    rw [natDegree_prod _ _ (fun i _ => (monic_X_sub_C _).ne_zero)]
    simp
  have hcf : (C c * P).coeff s.card = c := by
    rw [← hdeg, ← leadingCoeff, leadingCoeff_mul, leadingCoeff_C, hP.leadingCoeff, mul_one]
  obtain ⟨Q,hQ⟩ := reflected_sol (mul_ne_zero (C_ne_zero.mpr hc) hP.ne_zero) hdeg h
  rw [hcf, ← hdeg, ← Polynomial.reverse, reverse_mul_of_domain, reverse_C,
    ← mul_assoc, ← C_mul, inv_mul_cancel₀ hc, map_one, one_mul, hdeg] at hQ
  have hh := hQ.scale u
  unfold P at hh
  rw [reverse_split] at hh
  exact ⟨_, hh⟩

lemma degree_linear_prod {K : Type*} [Field K] (s : Finset ι) (b : ι → K)
    (h : ∀ i ∈ s, b i ≠ 0) : (∏ i ∈ s, (1 - C (b i) * X)).natDegree = s.card := by
  have hh (i : ι) (hi : i ∈ s) : (1 - C (b i) * X).natDegree = 1 := by
    have hd : (C (b i) * X).natDegree = 1 := by rw [natDegree_C_mul (h i hi), natDegree_X]
    rw [natDegree_sub_eq_right_of_natDegree_lt (by rw [natDegree_one, hd]; decide), hd]
  rw [natDegree_prod _ _ (fun i hi he => by simpa [he] using hh i hi)]
  exact (sum_congr rfl hh).trans (by simp)

/-- At any place of residue characteristic d+1 < p ≤ 2d+1, a putative solution
with all roots nonzero must have both a smaller root and two distinct largest
roots. Here "largest" refers to the multiplicative valuation, not complex modulus. -/
theorem extremal_roots {s : Finset ι} (hs : s.Nonempty) (r : ι → ℂ)
    (hr : ∀ i ∈ s, r i ≠ 0) {c : ℂ} (hc : c ≠ 0)
    (h : C c * (∏ i ∈ s, (X-C (r i))) ∣
      convolutionSquare (C c * (∏ i ∈ s, (X-C (r i)))))
    {p : ℕ} (hp : p.Prime) (hlo : s.card+1 < p) (hhi : p ≤ 2*s.card+1)
    (V : ValuationSubring ℂ) [CharP (ResidueField V) p] :
    ∃ k ∈ s, (∀ i ∈ s, V.valuation (r i) ≤ V.valuation (r k)) ∧
      (∃ j ∈ s, V.valuation (r j) < V.valuation (r k)) ∧
      ∃ i ∈ s, V.valuation (r i) = V.valuation (r k) ∧ r i ≠ r k := by
  classical
  obtain ⟨k,hk,hmax⟩ := s.exists_max_image (fun i => V.valuation (r i)) hs
  have hk0 : V.valuation (r k) ≠ 0 := by simpa using hr k hk
  have hmem (i : ι) (hi : i ∈ s) : r i * (r k)⁻¹ ∈ V := by
    rw [← V.valuation_le_one_iff, map_mul, map_inv₀]
    exact (mul_le_mul_left (hmax i hi) _).trans_eq (mul_inv_cancel₀ hk0)
  let b : ι → V := fun i => if hi : i ∈ s then ⟨_, hmem i hi⟩ else 0
  have hb (i : ι) (hi : i ∈ s) : (b i : ℂ) = r i * (r k)⁻¹ := by simp [b,hi]
  let B := ∏ i ∈ s, (1 - C (b i) * X)
  obtain ⟨Q,hQ⟩ := scaled_solution hc h (r k)⁻¹
  have hB : B.map V.subtype = ∏ i ∈ s, (1 - C (r i * (r k)⁻¹) * X) := by
    unfold B
    rw [Polynomial.map_prod]
    refine prod_congr rfl fun i hi => ?_
    simp only [Polynomial.map_sub, Polynomial.map_one, Polynomial.map_mul, map_C, map_X]
    rw [show V.subtype (b i) = _ from hb i hi]
  rw [← hB] at hQ
  obtain ⟨hdeg, hn⟩ := reduced_constraints hp (by omega) hhi V B hQ
  let z := fun i => residue V (b i)
  have hred : B.map (residue V) = ∏ i ∈ s, (1 - C (z i) * X) := by
    simp only [B,z, Polynomial.map_prod, Polynomial.map_sub, Polynomial.map_one,
      Polynomial.map_mul, map_C, map_X]
  have hzero (i : ι) (hi : i ∈ s) :
      z i = 0 ↔ V.valuation (r i) < V.valuation (r k) := by
    change residue V (b i) = 0 ↔ _
    rw [residue_eq_zero_iff, V.valuation_lt_one_iff, hb i hi, map_mul, map_inv₀,
      ← div_eq_mul_inv, div_lt_one₀ (pos_of_ne_zero hk0)]
  refine ⟨k,hk,hmax,?_,?_⟩
  · by_contra hno
    push Not at hno
    have hall (i : ι) (hi : i ∈ s) : z i ≠ 0 :=
      fun he => (hno i hi).not_gt ((hzero i hi).mp he)
    rw [hred, degree_linear_prod s z hall] at hdeg
    omega
  · by_contra hno
    push Not at hno
    let t := s.filter fun i => r i = r k
    have ht : t.Nonempty := ⟨k,mem_filter.mpr ⟨hk,rfl⟩⟩
    apply hn t.card (card_pos.mpr ht) (card_filter_le _ _)
    rw [hred]
    have hz (i : ι) (hi : i ∈ s) :
        (1 - C (z i) * X) = if r i = r k then 1-X else 1 := by
      split_ifs with he
      · have hb1 : b i = 1 := Subtype.ext (by rw [hb i hi, he, mul_inv_cancel₀ (hr k hk)]; rfl)
        simp [z,hb1]
      · have hl := lt_of_le_of_ne (hmax i hi) (fun eq => he (hno i hi eq))
        simp [(hzero i hi).mpr hl]
    rw [prod_congr rfl hz, prod_ite]
    simp [t]

/-- All degrees. A nonconstant polynomial whose roots are arbitrary members of
one scaled geometric progression cannot divide its convolution square. Repeated
exponents are allowed, with no restriction on their multiplicity. -/
theorem geometric_roots {s : Finset ι} (hs : s.Nonempty) (n : ι → ℕ)
    {a t c : ℂ} (ha : a ≠ 0) (ht : t ≠ 0) (hc : c ≠ 0) :
    ¬ (C c * (∏ i ∈ s, (X-C (a * t ^ n i))) ∣
      convolutionSquare (C c * (∏ i ∈ s, (X-C (a * t ^ n i))))) := by
  intro h
  obtain ⟨p,hp,hlo,hhi⟩ := Nat.exists_prime_lt_and_le_two_mul (s.card+1) (by omega)
  have hle : p ≤ 2*s.card+1 := by
    have := card_pos.mpr hs
    have := hp.eq_two_or_odd
    omega
  obtain ⟨V,hV⟩ := exists_valuationSubring ℂ hp
  obtain ⟨k,_,_,⟨j,_,hj⟩,i,_,he,hn⟩ := (show ∃ k ∈ s, (∀ i ∈ s, V.valuation (a*t^n i) ≤ V.valuation (a*t^n k)) ∧
      (∃ j ∈ s, V.valuation (a*t^n j) < V.valuation (a*t^n k)) ∧
      ∃ i ∈ s, V.valuation (a*t^n i) = V.valuation (a*t^n k) ∧ a*t^n i ≠ a*t^n k from
    extremal_roots hs _ (fun _ _ => mul_ne_zero ha (pow_ne_zero _ ht)) hc h hp hlo hle V)
  have ha0 : V.valuation a ≠ 0 := by simpa using ha
  have ht0 : V.valuation t ≠ 0 := by simpa using ht
  simp only [map_mul, map_pow] at hj he
  have ht1 : V.valuation t ≠ 1 := by
    intro he
    simp [he] at hj
  have hi : n i = n k := by
    have heq := mul_left_cancel₀ ha0 he
    rcases lt_or_gt_of_ne ht1 with hlt|hgt
    · exact (pow_right_strictAnti₀ (pos_of_ne_zero ht0) hlt).injective heq
    · exact (pow_right_strictMono₀ hgt).injective heq
  exact hn (by rw [hi])

end Roots

#print axioms extremal_roots
#print axioms geometric_roots

/-- For a valuation ring `V` of the complex numbers, a
nonconstant solution with weights in `V` can be rescaled and reduced to a nonconstant
solution over the residue field. -/
theorem Sol.reduce (V : ValuationSubring ℂ)
    (w : ℕ → ℕ → V) {B Q : ℂ[X]} (h : Sol (fun i j => (w i j : ℂ)) B Q)
    (hB : ∃ i, 0 < i ∧ B.coeff i ≠ 0) :
    ∃ B' Q' : (ResidueField V)[X], Sol (fun i j => residue V (w i j)) B' Q' ∧
      ∃ i, 0 < i ∧ B'.coeff i ≠ 0 := by
  classical
  have hroot : ∀ i : ℕ, ∃ z : ℂ, 0 < i → z ^ i = B.coeff i := fun i => by
    by_cases hi : 0 < i
    · obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (B.coeff i) hi
      exact ⟨z, fun _ => hz⟩
    · exact ⟨0, fun h => absurd h hi⟩
  choose z hz using hroot
  obtain ⟨i0, hi0, hBi0⟩ := hB
  let T := B.support.filter (0 < ·)
  have hT : T.Nonempty := ⟨i0, by simp [T, hi0, hBi0]⟩
  obtain ⟨m, hm, hmax⟩ := T.exists_max_image (fun i => V.valuation (z i)) hT
  have hm' : B.coeff m ≠ 0 ∧ 0 < m := by simpa [T] using hm
  have hzm : z m ≠ 0 := by
    intro h0
    apply hm'.1
    rw [← hz m hm'.2, h0, zero_pow hm'.2.ne']
  have h1 := h.scale (z m)⁻¹
  set B1 := B.comp (C (z m)⁻¹ * X) with hB1
  set Q1 := Q.comp (C (z m)⁻¹ * X) with hQ1
  have hB1c : ∀ i, B1.coeff i ∈ V := by
    intro i
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · rw [h1.1]; exact V.one_mem
    rw [hB1, comp_C_mul_X_coeff]
    by_cases hBi : B.coeff i = 0
    · rw [hBi, zero_mul]; exact V.zero_mem
    rw [← hz i hi, ← mul_pow]
    apply V.toSubring.pow_mem
    change z i * (z m)⁻¹ ∈ V
    rw [← V.valuation_le_one_iff, map_mul, map_inv₀]
    have hv : V.valuation (z m) ≠ 0 := by simpa using hzm
    have hle := hmax i (by simp [T, hi, hBi])
    calc V.valuation (z i) * (V.valuation (z m))⁻¹
        ≤ V.valuation (z m) * (V.valuation (z m))⁻¹ := mul_le_mul_left hle _
      _ = 1 := mul_inv_cancel₀ hv
  obtain ⟨B2, hB2⟩ := (mem_lifts B1).mp ((lifts_iff_coeff_lifts (f := V.subtype) B1).mpr
    fun n => ⟨⟨_, hB1c n⟩, rfl⟩)
  rw [← hB2] at h1
  obtain ⟨T,hT'⟩ := Sol.residue_of_lift V w B2 h1
  refine ⟨_, T, hT', m, hm'.2, ?_⟩
  have hinj : Function.Injective V.subtype := Subtype.val_injective
  have hc (n : ℕ) : V.subtype (B2.coeff n) = B1.coeff n := by rw [← hB2, coeff_map]
  have hone : B2.coeff m = 1 := by
    apply hinj
    rw [hc, hB1, comp_C_mul_X_coeff, ← hz m hm'.2, ← mul_pow, mul_inv_cancel₀ hzm, one_pow,
      map_one]
  rw [coeff_map, hone, map_one]
  exact one_ne_zero

/-! ## A support criterion from binomial coefficients -/

private lemma cw_choose {d i j : ℕ} (hi : i ≤ d) (hj : j ≤ d) :
    cw d i j * (d.choose i * d.choose j) =
      ((2*d+1).choose (i+j) * (i+j).choose i) * (d.factorial*d.factorial) := by
  unfold cw
  rw [Nat.descFactorial_eq_factorial_mul_choose, ← Nat.add_choose_mul_factorial_mul_factorial i j,
    ← Nat.choose_symm_add (a:=i) (b:=j), show d+d+1 = 2*d+1 by omega]
  calc
    _ = ((2*d+1).choose (i+j) * (i+j).choose i) *
        ((d.choose i * i.factorial * (d-i).factorial) *
         (d.choose j * j.factorial * (d-j).factorial)) := by ring
    _ = _ := by rw [Nat.choose_mul_factorial_mul_factorial hi, Nat.choose_mul_factorial_mul_factorial hj]

lemma ratio_choose {d i j : ℕ} (hi : i ≤ d) (hj : j ≤ d) :
    ratio d i j * ((d.choose i : ℂ) * d.choose j) =
      (((2*d+1).choose (i+j) : ℂ) * (i+j).choose i) := by
  have h0 := beta_eq_cw (Nat.zero_le d) (Nat.zero_le d)
  rw [Nat.sub_zero, show cw d 0 0 = d.factorial*d.factorial by simp [cw]] at h0
  have hf : ((d.factorial : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hn : (((d+d+1).factorial : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  rw [ratio, ite_eq_left ⟨hi,hj⟩, beta_eq_cw hi hj, h0]
  have hh := congrArg (Nat.cast : ℕ → ℂ) (cw_choose hi hj)
  push_cast only [Nat.cast_mul] at hh ⊢
  field_simp
  linear_combination hh

lemma ratio_symm (d i j : ℕ) : ratio d i j = ratio d j i := by
  unfold ratio beta
  by_cases h : i ≤ d ∧ j ≤ d
  · rw [ite_eq_left h, ite_eq_left h.symm, add_comm (d-i) (d-j), mul_comm]
  · rw [ite_eq_right h, ite_eq_right (fun h' => h h'.symm)]

lemma Sol.no_support {K : Type*} [Field K] {B Q : K[X]} {w : ℕ → ℕ → K}
    (h : Sol w B Q) (hw : w 0 0 = 1)
    (hs : ∀ i j, 0 < i+j → w i j + w j i = 0)
    (hd : ∀ i, 0 < i → w i i = 0) :
    ∀ i, 0 < i → B.coeff i = 0 := by
  have he : B * Q = 1 := by
    ext n
    rw [h.2]
    rcases Nat.eq_zero_or_pos n with rfl|hn
    · simp [hw,h.1]
    rw [coeff_one, ite_eq_right hn.ne']
    refine Finset.sum_involution (fun x _ => x.swap) ?_ ?_ ?_ ?_
    · rintro ⟨i,j⟩ hij
      change w i j * (B.coeff i * B.coeff j) + w j i * (B.coeff j * B.coeff i) = _
      have hsum : i+j=n := mem_antidiagonal.mp hij
      rw [mul_comm (B.coeff j), ← add_mul, hs i j (by omega), zero_mul]
    · rintro ⟨i,j⟩ hij hne heq
      have heq' : j=i := congrArg Prod.fst heq
      have hsum : i+j=n := mem_antidiagonal.mp hij
      subst j
      exact hne (mul_eq_zero_of_left (hd i (by omega)) _)
    · rintro ⟨i,j⟩ hij
      exact mem_antidiagonal.mpr ((add_comm j i).trans (mem_antidiagonal.mp hij))
    · exact fun _ _ => rfl
  have hu := IsUnit.of_mul_eq_one Q he
  exact fun i hi => coeff_eq_zero_of_natDegree_lt (by rw [natDegree_eq_zero_of_isUnit hu]; exact hi)

lemma Sol.support_test {d p : ℕ} (hp : p.Prime) {B Q : ℂ[X]} (hs : Sol (ratio d) B Q)
    (hcoef : ∀ i, B.coeff i ≠ 0 → i ≤ d ∧ ¬p ∣ d.choose i)
    (hkill : ∀ i, B.coeff i ≠ 0 → 0 < i → p = 2 ∨ p ∣ (2*d+1).choose i) :
    ∀ i, 0 < i → B.coeff i = 0 := by
  intro m hm
  by_contra hne
  obtain ⟨V,hV⟩ := exists_valuationSubring ℂ hp
  let f := fun i j => if B.coeff i ≠ 0 ∧ B.coeff j ≠ 0 then ratio d i j else 0
  have hu (i : ℕ) (hi : B.coeff i ≠ 0) :
      IsUnit ((d.choose i : ℕ) : V) := by
    rw [← residue_ne_zero_iff_isUnit, map_natCast, Ne, CharP.cast_eq_zero_iff (ResidueField V) p]
    exact (hcoef i hi).2
  have hmem (i j : ℕ) : f i j ∈ V := by
    unfold f
    split_ifs with h
    · obtain ⟨a,ha⟩ := ((hu i h.1).mul (hu j h.2)).exists_right_inv
      have ha' : ((d.choose i : ℂ) * d.choose j) * (a : ℂ) = 1 := by
        simpa using congrArg Subtype.val ha
      rw [← mul_one (ratio d i j), ← ha', ← mul_assoc, ratio_choose (hcoef i h.1).1 (hcoef j h.2).1]
      exact V.mul_mem _ _ (V.mul_mem _ _ (natCast_mem _ _) (natCast_mem _ _)) a.2
    · exact V.zero_mem
  let w : ℕ → ℕ → V := fun i j => ⟨f i j, hmem i j⟩
  have hsol : Sol (fun i j => (w i j : ℂ)) B Q := by
    refine ⟨hs.1, fun n => ?_⟩
    rw [hs.2]
    refine sum_congr rfl fun x _ => ?_
    by_cases hi : B.coeff x.1 = 0
    · simp [hi]
    by_cases hj : B.coeff x.2 = 0
    · simp [hj]
    simp [w,f,hi,hj]
  obtain ⟨D,T,hDT,k,hk,hkn⟩ := hsol.reduce V w ⟨m,hm,hne⟩
  have h00 : w 0 0 = 1 := by
    apply Subtype.ext
    change f 0 0 = (1 : ℂ)
    simp [f,hs.1,ratio,beta_ne_zero]
  have hsym (i j : ℕ) : w i j = w j i := by
    apply Subtype.ext
    change f i j = f j i
    by_cases h : B.coeff i ≠ 0 ∧ B.coeff j ≠ 0
    · simp only [f, ite_eq_left h, ite_eq_left h.symm]
      exact ratio_symm d i j
    · have h' : ¬(B.coeff j ≠ 0 ∧ B.coeff i ≠ 0) := fun ht => h ht.symm
      simp only [f, ite_eq_right h, ite_eq_right h']
  have hz (i j : ℕ) (hi : 0 < i) (hd : p ≠ 2 ∨ i = j) : residue V (w i j) = 0 := by
    by_cases h : B.coeff i ≠ 0 ∧ B.coeff j ≠ 0
    · have hrel : w i j * ((d.choose i : V) * (d.choose j : V)) =
          ((((2*d+1).choose (i+j) * (i+j).choose i : ℕ)) : V) := by
        apply Subtype.ext
        change f i j * (((d.choose i : V) : ℂ) * ((d.choose j : V) : ℂ)) = _
        simp only [f,ite_eq_left h]
        push_cast
        exact ratio_choose (hcoef i h.1).1 (hcoef j h.2).1
      have hdiv : p ∣ (2*d+1).choose (i+j) * (i+j).choose i := by
        rcases hkill i h.1 hi with rfl|hdiv
        · have he := hd.resolve_left (by simp)
          subst j
          apply dvd_mul_of_dvd_right
          rw [← two_mul]
          exact Nat.two_dvd_centralBinom_of_one_le hi
        · rw [Nat.choose_mul (Nat.le_add_right i j)]
          exact dvd_mul_of_dvd_left hdiv _
      have he := congrArg (residue V) hrel
      rw [map_mul, map_natCast, (CharP.cast_eq_zero_iff (ResidueField V) p _).mpr hdiv] at he
      exact (mul_eq_zero.mp he).resolve_right
        ((residue_ne_zero_iff_isUnit _).mpr ((hu i h.1).mul (hu j h.2)))
    · have hw : w i j = 0 := by
        apply Subtype.ext
        change f i j = (0 : ℂ)
        simp only [f, ite_eq_right h]
      rw [hw,map_zero]
  apply hkn
  refine hDT.no_support (by rw [h00,map_one]) ?_ (fun i hi => hz i i hi (.inr rfl)) k hk
  intro i j hij
  rw [hsym j i, ← two_mul]
  by_cases h2 : p = 2
  · subst p
    have htwo : (2 : ResidueField V) = 0 := by exact_mod_cast CharP.cast_eq_zero (ResidueField V) 2
    rw [htwo,zero_mul]
  · rcases Nat.eq_zero_or_pos i with rfl|hi
    · rw [hsym 0 j, hz j 0 (by omega) (.inl h2), mul_zero]
    · rw [hz i j hi (.inl h2), mul_zero]

/-- Let d be the degree. Every occupied exponent k has binomial(d,k)
prime to p. For odd p require also that binomial(2d+1,d-k) is divisible by p
for each occupied k below d. Under these conditions divisibility forces a monomial. -/
theorem binomial_support {p d : ℕ} (hp : p.Prime) (A : ℂ[X]) (ha : A ≠ 0)
    (hd : A.natDegree = d)
    (hu : ∀ k, A.coeff k ≠ 0 → ¬p ∣ d.choose k)
    (hz : ∀ k, A.coeff k ≠ 0 → k < d → p = 2 ∨ p ∣ (2*d+1).choose (d-k))
    (h : A ∣ convolutionSquare A) : ∃ c : ℂ, A = C c * X^d := by
  obtain ⟨Q,hq⟩ := reflected_sol ha hd h
  let B := C (A.coeff d)⁻¹ * reflect d A
  have hcoef (i : ℕ) (hi : B.coeff i ≠ 0) : i ≤ d ∧ A.coeff (d-i) ≠ 0 := by
    change (C (A.coeff d)⁻¹ * reflect d A).coeff i ≠ 0 at hi
    rw [coeff_C_mul, coeff_reflect] at hi
    have hh := right_ne_zero_of_mul hi
    by_cases hi' : i ≤ d
    · rw [revAt_le hi'] at hh
      exact ⟨hi',hh⟩
    · rw [revAt_eq_self_of_lt (by omega)] at hh
      exact absurd (coeff_eq_zero_of_natDegree_lt (by omega)) hh
  have hB : ∀ i, 0 < i → B.coeff i = 0 := by
    apply Sol.support_test hp hq
    · intro i hi
      obtain ⟨hle,hne⟩ := hcoef i hi
      refine ⟨hle,?_⟩
      rw [← Nat.choose_symm hle]
      exact hu _ hne
    · intro i hi hpos
      obtain ⟨hle,hne⟩ := hcoef i hi
      simpa only [Nat.sub_sub_self hle] using hz _ hne (by omega)
  have hlead : A.coeff d ≠ 0 := by rw [← hd]; exact leadingCoeff_ne_zero.mpr ha
  refine ⟨A.coeff d, ?_⟩
  ext k
  rw [coeff_C_mul_X_pow]
  split_ifs with he
  · rw [he]
  rcases lt_or_gt_of_ne he with hk | hk
  · have := hB (d-k) (by omega)
    unfold B at this
    rw [coeff_C_mul,coeff_reflect,revAt_le (by omega),Nat.sub_sub_self hk.le] at this
    exact (mul_eq_zero.mp this).resolve_left (inv_ne_zero hlead)
  · exact coeff_eq_zero_of_natDegree_lt (by omega)

/-- In any degree d, if each occupied exponent k has binomial(d,k) odd,
only a monomial can divide its continuous convolution square. -/
theorem odd_binomial_support (A : ℂ[X]) (ha : A ≠ 0)
    (hu : ∀ k, A.coeff k ≠ 0 → ¬2 ∣ A.natDegree.choose k)
    (h : A ∣ convolutionSquare A) : ∃ c : ℂ, A = C c * X^A.natDegree :=
  binomial_support Nat.prime_two A ha rfl hu (fun _ _ _ => .inl rfl) h

#print axioms binomial_support
#print axioms odd_binomial_support

end D30C1
