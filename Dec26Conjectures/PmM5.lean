import Mathlib.RingTheory.Valuation.LocalSubring
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.Algebra.Polynomial.Lifts
import Mathlib.Algebra.CharP.Basic
import Mathlib.Algebra.IsPrimePow
import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.RingTheory.Int.Basic
/-!
# MathOverflow 515697: every even gap, and long runs of settled degrees
(see the work folder report for prior art; Question 1 of the post stays open)
-/

open Polynomial Finset IsLocalRing
noncomputable section
namespace PmM5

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

/-- Good reduction: over an algebraically closed field with a valuation ring `V`, a
nonconstant solution with weights in `V` can be rescaled and reduced to a nonconstant
solution over the residue field. -/
theorem Sol.reduce {F : Type*} [Field F] [IsAlgClosed F] (V : ValuationSubring F)
    (w : ℕ → ℕ → V) {B Q : F[X]} (h : Sol (fun i j => (w i j : F)) B Q)
    (hB : ∃ i, 0 < i ∧ B.coeff i ≠ 0) :
    ∃ B' Q' : (ResidueField V)[X], Sol (fun i j => residue V (w i j)) B' Q' ∧
      ∃ i, 0 < i ∧ B'.coeff i ≠ 0 := by
  classical
  have hroot : ∀ i : ℕ, ∃ z : F, 0 < i → z ^ i = B.coeff i := fun i => by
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
  obtain ⟨B2, hB2⟩ := (mem_lifts B1).mp ((lifts_iff_coeff_lifts (f := V.subtype) B1).mpr
    fun n => ⟨⟨_, hB1c n⟩, rfl⟩)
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
  refine ⟨_, _, h2.map (residue V), m, hm'.2, ?_⟩
  have hone : B2.coeff m = 1 := by
    apply hinj
    rw [hc, hB1, comp_C_mul_X_coeff, ← hz m hm'.2, ← mul_pow, mul_inv_cancel₀ hzm, one_pow,
      map_one]
  rw [coeff_map, hone, map_one]
  exact one_ne_zero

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

private def cw (d i j : ℕ) : ℕ :=
  (d+d+1).descFactorial (i+j) * (d-i).factorial * (d-j).factorial



/-! ## Legendre bounds for all prime powers

If `2*d+1 = p^e+g`, every weight of our integer convolution is divisible
by the full `p`-part of its leading coefficient. Strictly below the
surviving triangle it is divisible by one further factor of `p`.
-/

section Carry

private theorem carry_bounds (a b : ℕ) {k : ℕ} (hk : 0 < k) :
    a/k + b/k ≤ (a+b+1)/k ∧ (a+b+1)/k ≤ a/k + b/k + 1 := by
  have ha := Nat.div_add_mod a k
  have hb := Nat.div_add_mod b k
  have ra := Nat.mod_lt a hk
  have rb := Nat.mod_lt b hk
  constructor
  · rw [Nat.le_div_iff_mul_le hk]
    have : (a/k + b/k) * k = k * (a/k) + k * (b/k) := by ring
    omega
  · rw [← Nat.lt_succ_iff, Nat.div_lt_iff_lt_mul hk]
    have : (a/k + b/k + 1).succ * k = k * (a/k) + k * (b/k) + 2 * k := by
      rw [Nat.succ_eq_add_one]; ring
    omega

private theorem legendre_bound {a b p r : ℕ} (hp : p.Prime) (hr : 0 < r)
    (hle : a+b+1 < p^r) :
    (a+b+1).factorial.factorization p ≤
      a.factorial.factorization p + b.factorial.factorization p + (r-1) := by
  have hu (n : ℕ) (hn : n < p^r) :
      n.factorial.factorization p = ∑ i ∈ Ico 1 r, n / p^i :=
    Nat.factorization_factorial hp (Nat.log_lt_of_lt_pow' hr.ne' hn)
  rw [hu _ hle,hu a (by omega),hu b (by omega)]
  calc
    _ ≤ ∑ i ∈ Ico 1 r, (a/p^i+b/p^i+1) :=
      sum_le_sum fun _ _ => (carry_bounds a b (pow_pos hp.pos _)).2
    _ = _ := by simp [Finset.sum_add_distrib,Nat.card_Ico]

private structure Window (d p g : ℕ) : Prop where
  prime : Nat.Prime p
  odd : Odd p
  short : g < p
  index : ∃ e : ℕ, 0 < e ∧ d+d+1 = p^e+g

variable {d p g : ℕ}

private theorem Window.gap_le (w : Window d p g) : g ≤ d := by
  obtain ⟨e,he,hn⟩ := w.index
  have h : p ≤ p^e := Nat.le_self_pow he.ne' p
  have := w.short
  omega

private theorem Window.leading_carries (w : Window d p g) {e : ℕ} (he : 0 < e)
    (hn : d+d+1 = p^e+g) :
    (d+d+1).factorial.factorization p = d.factorial.factorization p +
      d.factorial.factorization p + e := by
  have hN : d+d+1 < p^(e+1) := by
    rw [hn,pow_succ]
    have h := Nat.le_self_pow he.ne' p
    have ht := Nat.mul_le_mul_left (p^e) w.prime.two_le
    have := w.short
    omega
  have hstep (i : ℕ) (hi : i ∈ Ico 1 (e+1)) :
      (d+d+1)/p^i = d/p^i+d/p^i+1 := by
    obtain ⟨hi0,hie⟩ := mem_Ico.mp hi
    have hg := w.short.trans_le (Nat.le_self_pow (by omega : i ≠ 0) p)
    have hv : (d+d+1)/p^i = p^(e-i) := by
      have hmul : p^i * p^(e-i) = p^e := by rw [← pow_add, Nat.add_sub_of_le (by omega)]
      rw [hn, add_comm, ← hmul,Nat.add_mul_div_left _ _ (pow_pos w.prime.pos i),
        Nat.div_eq_of_lt hg,zero_add]
    have hb := carry_bounds d d (pow_pos w.prime.pos i)
    obtain ⟨t,ht⟩ := w.odd.pow (n:=e-i)
    omega
  have hu (n : ℕ) (hlt : n < p^(e+1)) : n.factorial.factorization p =
      ∑ i ∈ Ico 1 (e+1), n/p^i :=
    Nat.factorization_factorial w.prime (Nat.log_lt_of_lt_pow' (by omega) hlt)
  rw [hu _ hN,hu d (by omega), Finset.sum_congr rfl hstep]
  simp [Finset.sum_add_distrib,Nat.card_Ico]

private theorem cw_pos {i j : ℕ} (hi : i ≤ d) (hj : j ≤ d) :
    0 < cw d i j := by
  unfold cw
  exact Nat.mul_pos (Nat.mul_pos (Nat.descFactorial_pos.mpr (by omega)) (Nat.factorial_pos _))
    (Nat.factorial_pos _)

private theorem leading_cw (d : ℕ) : cw d 0 0 = d.factorial*d.factorial := by
  simp [cw]

private theorem Window.valuation (w : Window d p g) {i j : ℕ} (hi : i ≤ d) (hj : j ≤ d) :
    (cw d 0 0).factorization p + (if g < i+j then 1 else 0) ≤ (cw d i j).factorization p := by
  let a := d-i
  let b := d-j
  have hk : a+b+1 = d+d+1-(i+j) := by unfold a b; omega
  have hx : (a+b+1).factorial * cw d i j = (d+d+1).factorial *
      (a.factorial * b.factorial) := by
    rw [hk, cw, ← mul_assoc, ← mul_assoc, Nat.factorial_mul_descFactorial (by omega)]
    exact mul_assoc _ _ _
  have hx' := congrArg (fun n : ℕ => n.factorization p) hx
  rw [Nat.factorization_mul (Nat.factorial_ne_zero _) (cw_pos hi hj).ne',
      Nat.factorization_mul (Nat.factorial_ne_zero _) (Nat.mul_pos (Nat.factorial_pos _)
        (Nat.factorial_pos _)).ne',
      Nat.factorization_mul (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _)] at hx'
  simp only [Finsupp.add_apply] at hx'
  rw [leading_cw, Nat.factorization_mul (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _),
    Finsupp.add_apply]
  obtain ⟨e,he,hn⟩ := w.index
  have hl := w.leading_carries he hn
  split_ifs with h
  · have ht : a+b+1 < p^e := by omega
    have hh := legendre_bound w.prime he ht
    omega
  · have ht : a+b+1 < p^(e+1) := by
      rw [pow_succ]
      have h := Nat.le_self_pow he.ne' p
      have ht := Nat.mul_le_mul_left (p^e) w.prime.two_le
      have := w.short
      omega
    have hh := legendre_bound w.prime (Nat.succ_pos _) ht
    omega

private def leadPart (p d : ℕ) := p ^ (cw d 0 0).factorization p

private def unitWeight (p d i j : ℕ) := cw d i j / leadPart p d

private theorem Window.remove_part (w : Window d p g) {i j : ℕ} (hi : i ≤ d) (hj : j ≤ d) :
    leadPart p d * unitWeight p d i j = cw d i j := by
  apply Nat.mul_div_cancel'
  apply (w.prime.pow_dvd_iff_le_factorization (cw_pos hi hj).ne').mpr
  exact le_trans (Nat.le_add_right _ _) (w.valuation hi hj)

private theorem Window.unit_lead (w : Window d p g) : ¬p ∣ unitWeight p d 0 0 := by
  intro h
  let k := (cw d 0 0).factorization p
  have he : p^(k+1) ∣ cw d 0 0 := by
    rw [pow_succ, ← w.remove_part (Nat.zero_le d) (Nat.zero_le d)]
    exact Nat.mul_dvd_mul_left (p^k) h
  exact (Nat.not_succ_le_self k)
    ((w.prime.pow_dvd_iff_le_factorization (cw_pos (Nat.zero_le _) (Nat.zero_le _)).ne').mp he)

private theorem Window.vanish (w : Window d p g) {i j : ℕ} (hi : i ≤ d) (hj : j ≤ d)
    (h : g < i+j) : p ∣ unitWeight p d i j := by
  have ht := w.valuation hi hj
  rw [ite_eq_left h] at ht
  have hv := (w.prime.pow_dvd_iff_le_factorization (cw_pos hi hj).ne').mpr ht
  rw [pow_succ, ← w.remove_part hi hj] at hv
  exact Nat.dvd_of_mul_dvd_mul_left (pow_pos w.prime.pos _) hv

private theorem Window.weight_rel (w : Window d p g) {i j : ℕ} (hi : i ≤ d) (hj : j ≤ d) :
    unitWeight p d i j * d.descFactorial i * d.descFactorial j =
      unitWeight p d 0 0 * (d+d+1).descFactorial (i+j) := by
  apply Nat.eq_of_mul_eq_mul_left (show 0 < leadPart p d from pow_pos w.prime.pos _)
  rw [← mul_assoc, ← mul_assoc, w.remove_part hi hj, ← mul_assoc,
    w.remove_part (Nat.zero_le d) (Nat.zero_le d), leading_cw]
  unfold cw
  calc
    _ = (d+d+1).descFactorial (i+j) * ((d-i).factorial * d.descFactorial i) *
        ((d-j).factorial * d.descFactorial j) := by ring
    _ = _ := by rw [Nat.factorial_mul_descFactorial hi,Nat.factorial_mul_descFactorial hj]; ring

end Carry


/-! ## The gap system and its exceptional primes -/

/-- `oddProd g i = (g-1)(g-3)...(g-2i+1)`, an odd integer for even `g`. -/
def oddProd (g i : ℕ) : ℤ := ∏ m ∈ range i, ((g : ℤ) - 1 - 2 * m)

/-- The finite system left over in a field `k` after reduction modulo a prime when
`2d+1 = q^a + g`. -/
def GapSol (g : ℕ) (k : Type) [Field k] : Prop :=
  ∃ (w : ℕ → ℕ → k) (B Q : k[X]), Sol w B Q ∧ w 0 0 = 1 ∧
    (∀ i j, g < i + j → w i j = 0) ∧
    (∀ i j, i + j ≤ g → w i j * ((oddProd g i : ℤ) : k) * ((oddProd g j : ℤ) : k) =
      2 ^ (i + j) * ((g.descFactorial (i + j) : ℕ) : k)) ∧
    B.natDegree ≤ g ∧ Q.natDegree ≤ g ∧ ∃ i, 0 < i ∧ B.coeff i ≠ 0

lemma oddProd_odd {g : ℕ} (hg : Even g) (i : ℕ) : ¬ (2 : ℤ) ∣ oddProd g i := by
  intro h
  obtain ⟨m, -, hm⟩ := Prime.exists_mem_finset_dvd (Nat.prime_iff_prime_int.mp Nat.prime_two) h
  obtain ⟨r, rfl⟩ := hg
  push_cast at hm
  omega

lemma isUnit_intCast_of_not_dvd {F : Type*} [Field F] (V : ValuationSubring F) (p : ℕ)
    [CharP (ResidueField V) p] {n : ℤ} (hn : ¬ (p : ℤ) ∣ n) : IsUnit (n : V) := by
  rw [← residue_ne_zero_iff_isUnit, map_intCast]
  rwa [Ne, CharP.intCast_eq_zero_iff (ResidueField V) p]

/-- In characteristic zero the gap system has no solution: reduce it at a place above `2`,
where all weights except `w 0 0` vanish. -/
theorem not_gapSol_charZero {g : ℕ} (hg : Even g) (F : Type) [Field F] [CharZero F]
    [IsAlgClosed F] : ¬ GapSol g F := by
  rintro ⟨w, B, Q, hS, h00, hbig, hrel, -, -, hB⟩
  obtain ⟨V, hV⟩ := exists_valuationSubring F Nat.prime_two
  have hu (i : ℕ) : IsUnit ((oddProd g i : ℤ) : V) :=
    isUnit_intCast_of_not_dvd V 2 (by exact_mod_cast oddProd_odd hg i)
  have hw : ∀ i j, ∃ v : V, (v : F) = w i j ∧ (0 < i + j → residue V v = 0) := by
    intro i j
    by_cases hij : g < i + j
    · exact ⟨0, by rw [hbig i j hij]; rfl, fun _ => map_zero _⟩
    obtain ⟨a, ha⟩ := (hu i).exists_right_inv
    obtain ⟨b, hb⟩ := (hu j).exists_right_inv
    have ha' : ((oddProd g i : ℤ) : F) * (a : F) = 1 := by
      have := congrArg (Subtype.val) ha
      simpa using this
    have hb' : ((oddProd g j : ℤ) : F) * (b : F) = 1 := by
      have := congrArg (Subtype.val) hb
      simpa using this
    refine ⟨2 ^ (i + j) * ((g.descFactorial (i + j) : ℕ) : V) * a * b, ?_, fun hpos => ?_⟩
    · have e2 : (((2 : V) : V) : F) = 2 := rfl
      push_cast [e2]
      have := hrel i j (by omega)
      linear_combination (-(a : F) * b) * this + (w i j * ((oddProd g j : ℤ) : F) * b) * ha' +
        w i j * hb'
    · have h2 : (2 : ResidueField V) = 0 := by
        exact_mod_cast CharP.cast_eq_zero (ResidueField V) 2
      rw [map_mul, map_mul, map_mul, map_pow, map_ofNat, h2, zero_pow hpos.ne']
      ring
  choose v hv hv0 using hw
  have hS' : Sol (fun i j => (v i j : F)) B Q := by simpa only [hv] using hS
  obtain ⟨B', Q', hS2, i, hi, hBi⟩ := hS'.reduce V v hB
  have hv1 : v 0 0 = 1 := Subtype.ext (by rw [hv, h00]; rfl)
  have hprod : B' * Q' = 1 := by
    ext n
    rw [hS2.2 n, coeff_one]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [hS2.1, hv1]
    · rw [ite_eq_right hn.ne']
      refine Finset.sum_eq_zero fun x hx => ?_
      exact mul_eq_zero_of_left (hv0 _ _ (by rw [mem_antidiagonal.mp hx]; exact hn)) _
  apply hBi
  apply coeff_eq_zero_of_natDegree_lt
  rw [natDegree_eq_zero_of_isUnit (IsUnit.of_mul_eq_one _ hprod)]
  exact hi

/-- For each even gap only finitely many characteristics admit a solution. -/
theorem finite_exceptional {g : ℕ} (hg : Even g) :
    {q : ℕ | q.Prime ∧ ∃ (k : Type) (_ : Field k), CharP k q ∧ GapSol g k}.Finite := by
  by_contra hinf
  set S := {q : ℕ | q.Prime ∧ ∃ (k : Type) (_ : Field k), CharP k q ∧ GapSol g k} with hSdef
  have hS (s : S) : ∃ (k : Type) (_ : Field k), CharP k s.1 ∧ GapSol g k := s.2.2
  choose k fk hch w B Q hSol h00 hbig hrel hBd hQd i0 hi0 hBi using hS
  let R := (s : S) → k s
  let M : Submonoid R := (nonZeroDivisors ℤ).map (Int.castRingHom R)
  have hM : ∀ n : ℤ, n ≠ 0 → (n : R) ≠ 0 := by
    intro n hn h0
    apply hinf
    refine (Set.finite_Iic n.natAbs).subset fun q hq => ?_
    have h1 : ((n : R) ⟨q, hq⟩) = 0 := by rw [h0]; rfl
    rw [Pi.intCast_apply] at h1
    have := hch ⟨q, hq⟩
    rw [CharP.intCast_eq_zero_iff (k ⟨q, hq⟩) q] at h1
    exact Nat.le_of_dvd (Int.natAbs_pos.mpr hn) (Int.natCast_dvd.mp h1)
  obtain ⟨P, hP, -, hPM⟩ := Ideal.exists_le_prime_disjoint (⊥ : Ideal R) M (by
    rw [Set.disjoint_left]
    rintro x hx ⟨n, hn, rfl⟩
    exact hM n (nonZeroDivisors.ne_zero hn) hx)
  let Ω := AlgebraicClosure (FractionRing (R ⧸ P))
  let φ : R →+* Ω := (algebraMap (FractionRing (R ⧸ P)) Ω).comp
    ((algebraMap (R ⧸ P) (FractionRing (R ⧸ P))).comp (Ideal.Quotient.mk P))
  have hφ (r : R) (h : φ r = 0) : r ∈ P := by
    have h1 := (map_eq_zero (algebraMap (FractionRing (R ⧸ P)) Ω)).mp h
    have h2 := (map_eq_zero_iff _ (IsFractionRing.injective (R ⧸ P)
      (FractionRing (R ⧸ P)))).mp h1
    exact Ideal.Quotient.eq_zero_iff_mem.mp h2
  have : CharZero Ω := by
    refine charZero_of_inj_zero fun n hn => ?_
    by_contra hne
    have h1 : φ ((n : ℤ) : R) = 0 := by rw [map_intCast]; exact_mod_cast hn
    exact Set.disjoint_left.mp hPM (hφ _ h1)
      ⟨(n : ℤ), mem_nonZeroDivisors_of_ne_zero (by exact_mod_cast hne), rfl⟩
  let pack (p : (s : S) → (k s)[X]) : R[X] :=
    ∑ i ∈ range (g + 1), C (fun s => (p s).coeff i) * X ^ i
  have hpack (p : (s : S) → (k s)[X]) (hp : ∀ s, (p s).natDegree ≤ g) (n : ℕ) :
      (pack p).coeff n = fun s => (p s).coeff n := by
    simp only [pack, finsetSum_coeff, coeff_C_mul_X_pow]
    rw [Finset.sum_ite_eq (range (g + 1)) n]
    split_ifs with h
    · rfl
    · funext s
      rw [mem_range] at h
      exact (coeff_eq_zero_of_natDegree_lt (by have := hp s; omega)).symm
  have hpackd (p : (s : S) → (k s)[X]) : (pack p).natDegree ≤ g :=
    natDegree_sum_le_of_forall_le _ _ fun i hi =>
      (natDegree_C_mul_X_pow_le _ _).trans (by rw [mem_range] at hi; omega)
  have hR : Sol (fun i j => (fun s => w s i j : R)) (pack B) (pack Q) := by
    refine ⟨?_, fun n => ?_⟩
    · rw [hpack B hBd]
      funext s
      exact (hSol s).1
    · funext s
      have h := (hSol s).2 n
      rw [coeff_mul] at h ⊢
      simp only [hpack B hBd, hpack Q hQd, Finset.sum_apply, Pi.mul_apply]
      exact h
  let z : ℕ → R := fun i s => if i = i0 s then ((B s).coeff i)⁻¹ else 0
  have hz : ∑ i ∈ range (g + 1), z i * (if 0 < i then (pack B).coeff i else 0) = 1 := by
    funext s
    have hle : i0 s ≤ g := by
      by_contra hc
      exact hBi s (coeff_eq_zero_of_natDegree_lt (by have := hBd s; omega))
    rw [Finset.sum_apply, Finset.sum_eq_single (i0 s)]
    · rw [Pi.mul_apply, ite_eq_left (hi0 s), hpack B hBd]
      simp only [z, ite_true]
      exact inv_mul_cancel₀ (hBi s)
    · intro i _ hi
      rw [Pi.mul_apply]
      simp [z, hi]
    · intro h
      exact absurd (mem_range.mpr (by omega)) h
  refine not_gapSol_charZero hg Ω ⟨_, _, _, hR.map φ, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← map_one φ]
    congr 1
    funext s
    exact h00 s
  · intro i j hij
    rw [← map_zero φ]
    congr 1
    funext s
    exact hbig s i j hij
  · intro i j hij
    have : (fun s => w s i j : R) * ((oddProd g i : ℤ) : R) * ((oddProd g j : ℤ) : R) =
        2 ^ (i + j) * ((g.descFactorial (i + j) : ℕ) : R) := by
      funext s
      exact hrel s i j hij
    have := congrArg φ this
    simpa only [map_mul, map_pow, map_intCast, map_natCast, map_ofNat] using this
  · exact natDegree_map_le.trans (hpackd B)
  · exact natDegree_map_le.trans (hpackd Q)
  · by_contra hno
    push Not at hno
    have h := congrArg φ hz
    rw [map_sum, map_one] at h
    refine zero_ne_one (α := Ω) (Eq.trans ?_ h)
    refine (Finset.sum_eq_zero fun i _ => ?_).symm
    rw [map_mul]
    split_ifs with hi
    · rw [← coeff_map, hno i hi, mul_zero]
    · rw [map_zero, mul_zero]


/-! ## The convolution square over `ℂ` -/

/-- The convolution square `H_A(x) = ∫₀ˣ A(t) A(x-t) dt`, by the coefficient formula
`∑_{i,j} i! j! / (i+j+1)! * a_i * a_j * x^(i+j+1)` displayed in MathOverflow 515697. -/
def convolutionSquare (A : ℂ[X]) : ℂ[X] :=
  ∑ i ∈ range (A.natDegree + 1), ∑ j ∈ range (A.natDegree + 1),
    C ((i.factorial : ℂ) * (j.factorial : ℂ) / ((i + j + 1).factorial : ℂ) *
      A.coeff i * A.coeff j) * X ^ (i + j + 1)

/-- Degree `d` is *rigid* if the answer to Question 1 of MathOverflow 515697 is "yes" in
degree `d`: every complex polynomial of degree exactly `d` that divides its convolution
square is a monomial `c x^d`. -/
def Rigid (d : ℕ) : Prop :=
  ∀ A : ℂ[X], A ≠ 0 → A.natDegree = d → A ∣ convolutionSquare A → ∃ c : ℂ, A = C c * X ^ d

/-- `β(i,j) = i! j! / (i+j+1)!`. -/
def beta (i j : ℕ) : ℂ :=
  (i.factorial : ℂ) * (j.factorial : ℂ) / ((i + j + 1).factorial : ℂ)

lemma beta_ne_zero (i j : ℕ) : beta i j ≠ 0 := by
  unfold beta
  have h (n : ℕ) : ((n.factorial : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  exact div_ne_zero (mul_ne_zero (h i) (h j)) (h _)

lemma sum_square_eq_antidiagonal (d n : ℕ) (f : ℕ → ℕ → ℂ) :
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

/-- A failure of rigidity in degree `d` gives a nonconstant solution with weights `ratio d`. -/
theorem exists_sol_of_not_rigid {d : ℕ} (h : ¬ Rigid d) :
    ∃ B Q : ℂ[X], Sol (ratio d) B Q ∧ ∃ i, 0 < i ∧ B.coeff i ≠ 0 := by
  unfold Rigid at h
  push Not at h
  obtain ⟨A, hA, hd, ⟨Q, hQ⟩, hmono⟩ := h
  have ha : A.coeff d ≠ 0 := by rw [← hd]; exact leadingCoeff_ne_zero.mpr hA
  have hb := beta_ne_zero d d
  have hQd : Q.natDegree ≤ d + 1 := by
    by_cases hQ0 : Q = 0
    · simp [hQ0]
    have h1 := natDegree_convolutionSquare_le A
    rw [hQ, natDegree_mul hA hQ0] at h1
    omega
  refine ⟨C (A.coeff d)⁻¹ * reflect d A, C ((A.coeff d)⁻¹ / beta d d) * reflect (d + 1) Q,
    ⟨?_, fun n => ?_⟩, ?_⟩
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
  · by_contra hno
    push Not at hno
    apply hmono (A.coeff d)
    ext m
    rw [coeff_C_mul_X_pow]
    split_ifs with hm
    · rw [hm]
    rcases lt_or_gt_of_ne hm with hm | hm
    · have := hno (d - m) (by omega)
      rw [coeff_C_mul, coeff_reflect, revAt_le (by omega), Nat.sub_sub_self hm.le] at this
      exact (mul_eq_zero.mp this).resolve_left (inv_ne_zero ha)
    · exact coeff_eq_zero_of_natDegree_lt (by omega)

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

variable {d p g : ℕ}

/-- The normalised weights are ratios of natural numbers with denominator prime to `p`. -/
lemma Window.ratio_eq (W : Window d p g) {i j : ℕ} (hi : i ≤ d) (hj : j ≤ d) :
    ratio d i j * (unitWeight p d 0 0 : ℂ) = unitWeight p d i j := by
  have hL : (leadPart p d : ℂ) ≠ 0 := by
    exact_mod_cast (pow_pos W.prime.pos _).ne'
  have hu : (unitWeight p d 0 0 : ℂ) ≠ 0 := by
    have : unitWeight p d 0 0 ≠ 0 := fun h => W.unit_lead (by rw [h]; exact dvd_zero p)
    exact_mod_cast this
  have h2 : ((d + d + 1).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have h0 := beta_eq_cw (Nat.zero_le d) (Nat.zero_le d)
  rw [Nat.sub_zero] at h0
  rw [ratio, ite_eq_left ⟨hi, hj⟩, beta_eq_cw hi hj, h0, ← W.remove_part hi hj,
    ← W.remove_part (Nat.zero_le d) (Nat.zero_le d)]
  push_cast
  field_simp

lemma cast_descFactorial_half {k : Type*} [Field k] (hN : ((2 * d + 1 : ℕ) : k) = (g : k))
    {i : ℕ} (hi : i ≤ d) :
    ((oddProd g i : ℤ) : k) = 2 ^ i * ((d.descFactorial i : ℕ) : k) := by
  induction i with
  | zero => simp [oddProd]
  | succ i ih =>
    have ih := ih (by omega)
    unfold oddProd at ih ⊢
    rw [Finset.prod_range_succ, Int.cast_mul, ih, Nat.descFactorial_succ, Nat.cast_mul,
      Nat.cast_sub (by omega)]
    push_cast at hN ⊢
    rw [← hN]
    ring

lemma cast_descFactorial_full {k : Type*} [Field k] (hN : ((2 * d + 1 : ℕ) : k) = (g : k))
    {n : ℕ} (hn : n ≤ g) (hgN : g ≤ 2 * d + 1) :
    (((2 * d + 1).descFactorial n : ℕ) : k) = ((g.descFactorial n : ℕ) : k) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.descFactorial_succ, Nat.descFactorial_succ, Nat.cast_mul, Nat.cast_mul,
      ih (by omega), Nat.cast_sub (by omega), Nat.cast_sub (by omega), hN]

/-- Reduction modulo `p`: if `2d+1 = p^e + g` and degree `d` is not rigid, then the finite
gap system for `g` has a solution in a field of characteristic `p`. -/
theorem Window.gapSol (W : Window d p g) (h : ¬ Rigid d) :
    ∃ (k : Type) (_ : Field k), CharP k p ∧ GapSol g k := by
  obtain ⟨V, hV⟩ := exists_valuationSubring ℂ W.prime
  obtain ⟨B, Q, hS, hB⟩ := exists_sol_of_not_rigid h
  have hu : IsUnit ((unitWeight p d 0 0 : ℕ) : V) := by
    have := isUnit_intCast_of_not_dvd V p (n := (unitWeight p d 0 0 : ℕ))
      (by exact_mod_cast W.unit_lead)
    exact_mod_cast this
  obtain ⟨b, hb⟩ := hu.exists_right_inv
  let v : ℕ → ℕ → V := fun i j => if i ≤ d ∧ j ≤ d then ((unitWeight p d i j : ℕ) : V) * b else 0
  have hv : ∀ i j, (v i j : ℂ) = ratio d i j := by
    intro i j
    by_cases hij : i ≤ d ∧ j ≤ d
    · have h1 := W.ratio_eq hij.1 hij.2
      have hb' : ((unitWeight p d 0 0 : ℕ) : ℂ) * (b : ℂ) = 1 := by
        have := congrArg Subtype.val hb
        simpa using this
      simp only [v, ite_eq_left hij]
      push_cast
      rw [← h1, mul_assoc, hb', mul_one]
    · simp only [v, ratio, ite_eq_right hij]
      rfl
  have hS' : Sol (fun i j => (v i j : ℂ)) B Q := by simpa only [hv] using hS
  obtain ⟨B', Q', hS2, i0, hi0, hBi⟩ := hS'.reduce V v hB
  have hgd := W.gap_le
  have hbig : ∀ i j, g < i + j → residue V (v i j) = 0 := by
    intro i j hij
    by_cases hd : i ≤ d ∧ j ≤ d
    · simp only [v, ite_eq_left hd]
      rw [map_mul, map_natCast, (CharP.cast_eq_zero_iff (ResidueField V) p _).mpr
        (W.vanish hd.1 hd.2 hij), zero_mul]
    · simp only [v, ite_eq_right hd, map_zero]
  have hv1 : v 0 0 = 1 := by simp only [v, Nat.zero_le, and_self, ite_true]; exact hb
  have hB0 : B' ≠ 0 := fun h0 => hBi (by rw [h0, coeff_zero])
  have hc0 : (B' * Q').coeff 0 = 1 := by
    rw [hS2.2 0]
    simp [hS2.1, hv1]
  have hQ0 : Q' ≠ 0 := by
    rintro rfl
    simp at hc0
  have hdeg : (B' * Q').natDegree ≤ g := by
    rw [natDegree_le_iff_coeff_eq_zero]
    intro n hn
    rw [hS2.2 n]
    exact Finset.sum_eq_zero fun x hx =>
      mul_eq_zero_of_left (hbig _ _ (by rw [mem_antidiagonal.mp hx]; exact hn)) _
  rw [natDegree_mul hB0 hQ0] at hdeg
  have hN : ((2 * d + 1 : ℕ) : ResidueField V) = (g : ResidueField V) := by
    obtain ⟨e, he, hn⟩ := W.index
    rw [show 2 * d + 1 = p ^ e + g by omega, Nat.cast_add, Nat.cast_pow, CharP.cast_eq_zero,
      zero_pow he.ne', zero_add]
  refine ⟨ResidueField V, inferInstance, hV, _, B', Q', hS2, ?_, hbig, ?_, by omega, by omega,
    i0, hi0, hBi⟩
  · simp only [hv1, map_one]
  · intro i j hij
    have hi : i ≤ d := by omega
    have hj : j ≤ d := by omega
    have h1 := congrArg (Nat.cast : ℕ → ResidueField V) (W.weight_rel hi hj)
    rw [show d + d + 1 = 2 * d + 1 by omega] at h1
    push_cast only [Nat.cast_mul] at h1
    rw [cast_descFactorial_full hN hij (by omega)] at h1
    have h2 := congrArg (residue V) hb
    rw [map_mul, map_natCast, map_one] at h2
    simp only [v, ite_eq_left (And.intro hi hj)]
    rw [cast_descFactorial_half hN hi, cast_descFactorial_half hN hj, map_mul, map_natCast]
    linear_combination (2 ^ (i + j) * residue V b) * h1 +
      (2 ^ (i + j) * ((g.descFactorial (i + j) : ℕ) : ResidueField V)) * h2

/-! ## Main results -/

/-- **Every even gap.** For each even `g` there is a finite set `S` of primes such that, for
every prime `q ∉ S` and every exponent `a ≥ 1`, the degree `d` with `2d+1 = q^a + g` is
rigid. -/
theorem rigid_even_gap {g : ℕ} (hg : Even g) :
    ∃ S : Finset ℕ, ∀ q : ℕ, q.Prime → q ∉ S → ∀ a : ℕ, 0 < a → ∀ d : ℕ,
      2 * d + 1 = q ^ a + g → Rigid d := by
  refine ⟨(finite_exceptional hg).toFinset ∪ range (g + 1), fun q hq hqS a ha d hd => ?_⟩
  rw [Finset.mem_union, not_or, Set.Finite.mem_toFinset, mem_range] at hqS
  by_contra hr
  obtain ⟨r, hr'⟩ := hg
  have hodd : Odd q := by
    rcases hq.eq_two_or_odd' with rfl | h
    · obtain ⟨b, rfl⟩ : ∃ b, a = b + 1 := ⟨a - 1, by omega⟩
      rw [pow_succ] at hd
      omega
    · exact h
  have W : Window d q g := ⟨hq, hodd, by omega, a, ha, by omega⟩
  exact hqS.1 ⟨hq, W.gapSol hr⟩

/-- **Runs of consecutive degrees.** For every `L`, all but finitely many primes `q` have the
property that, for every `a ≥ 1`, the `L+1` consecutive degrees starting at `(q^a-1)/2` are
all rigid. -/
theorem rigid_run (L : ℕ) :
    ∃ S : Finset ℕ, ∀ q : ℕ, q.Prime → q ∉ S → ∀ a : ℕ, 0 < a → ∀ j ≤ L,
      Rigid ((q ^ a - 1) / 2 + j) := by
  classical
  choose S hS using fun j : ℕ => rigid_even_gap (g := 2 * j) ⟨j, by omega⟩
  refine ⟨(range (L + 1)).biUnion S ∪ {2}, fun q hq hqS a ha j hj => ?_⟩
  rw [Finset.mem_union, not_or, mem_biUnion, mem_singleton] at hqS
  refine hS j q hq (fun h => hqS.1 ⟨j, mem_range.mpr (by omega), h⟩) a ha _ ?_
  obtain ⟨t, ht⟩ := (hq.odd_of_ne_two hqS.2).pow (n := a)
  omega

/-- There are arbitrarily long runs of consecutive rigid degrees, arbitrarily far out. -/
theorem exists_long_rigid_run (L M : ℕ) : ∃ d ≥ M, ∀ j ≤ L, Rigid (d + j) := by
  obtain ⟨S, hS⟩ := rigid_run L
  obtain ⟨q, hq, hqp⟩ := Nat.exists_infinite_primes (S.sup id + 2 * M + 2)
  refine ⟨(q ^ 1 - 1) / 2, by rw [pow_one]; omega, hS q hqp (fun h => ?_) 1 one_pos⟩
  have : q ≤ S.sup id := Finset.le_sup (f := id) h
  omega

/-- **Every arithmetic progression contains infinitely many rigid degrees.** -/
theorem infinite_rigid_modEq (m r : ℕ) (hm : 0 < m) :
    {d : ℕ | d ≡ r [MOD m] ∧ Rigid d}.Infinite := by
  rw [Set.infinite_iff_exists_gt]
  intro M
  obtain ⟨d, hd, hr⟩ := exists_long_rigid_run m (M + 1)
  let j := (r + (m - 1) * d) % m
  refine ⟨d + j, ⟨?_, hr j (Nat.mod_lt _ hm).le⟩, by omega⟩
  have h1 : d + j ≡ d + (r + (m - 1) * d) [MOD m] := (Nat.mod_modEq _ _).add_left d
  have h2 : d + (r + (m - 1) * d) = r + m * d := by
    obtain ⟨t, rfl⟩ : ∃ t, m = t + 1 := ⟨m - 1, by omega⟩
    rw [Nat.add_sub_cancel]
    ring
  rw [h2] at h1
  exact h1.trans (by simp [Nat.ModEq])

/-- For every odd `M` there are infinitely many rigid degrees `d` with `M ∣ 2d+1`. -/
theorem infinite_rigid_dvd (M : ℕ) (hM : Odd M) :
    {d : ℕ | M ∣ 2 * d + 1 ∧ Rigid d}.Infinite := by
  obtain ⟨t, rfl⟩ := hM
  refine (infinite_rigid_modEq (2 * t + 1) t (by omega)).mono ?_
  rintro d ⟨hd1, hd2⟩
  refine ⟨?_, hd2⟩
  have h := (hd1.mul_left 2).add_right 1
  exact (Nat.modEq_zero_iff_dvd.mp (h.trans (by simp [Nat.ModEq])))

/-- Infinitely many rigid degrees lie outside the classical family where `2d+1` is a prime
power. -/
theorem infinite_rigid_not_primePow :
    {d : ℕ | ¬ IsPrimePow (2 * d + 1) ∧ Rigid d}.Infinite := by
  refine (infinite_rigid_dvd 15 (by decide)).mono ?_
  rintro d ⟨hd1, hd2⟩
  refine ⟨?_, hd2⟩
  rintro ⟨p, k, hp, hk, hpk⟩
  have hp' := hp.nat_prime
  have h3 : 3 ∣ p ^ k := by rw [hpk]; exact (by norm_num : 3 ∣ 15).trans hd1
  have h5 : 5 ∣ p ^ k := by rw [hpk]; exact (by norm_num : 5 ∣ 15).trans hd1
  have e3 := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp').mp (Nat.prime_three.dvd_of_dvd_pow h3)
  have e5 := (Nat.prime_dvd_prime_iff_eq Nat.prime_five hp').mp (Nat.prime_five.dvd_of_dvd_pow h5)
  omega

/-! ## A positive control for the definition

The easy direction stated in the post: a monomial does divide its convolution square. This
is a check that `convolutionSquare` is the right object, not a step in any proof above. -/

lemma convolutionSquare_monomial (c : ℂ) (d : ℕ) (hc : c ≠ 0) :
    convolutionSquare (C c * X ^ d) = C (beta d d * c * c) * X ^ (2 * d + 1) := by
  have hdeg : (C c * X ^ d : ℂ[X]).natDegree = d := by
    rw [natDegree_C_mul_X_pow d c hc]
  have hco : ∀ i, (C c * X ^ d : ℂ[X]).coeff i = if d = i then c else 0 := by
    intro i
    rw [coeff_C_mul_X_pow]
    split_ifs with h1 h2 h2
    · rfl
    · exact absurd h1.symm h2
    · exact absurd h2.symm h1
    · rfl
  rw [convolutionSquare, hdeg]
  rw [Finset.sum_eq_single d, Finset.sum_eq_single d]
  · simp [hco, beta, show d + d + 1 = 2 * d + 1 by ring]
  · intro j _ hj
    simp [hco j, Ne.symm hj]
  · intro h
    exact absurd (mem_range.mpr (Nat.lt_succ_self d)) h
  · intro i _ hi
    refine Finset.sum_eq_zero fun j _ => ?_
    simp [hco i, Ne.symm hi]
  · intro h
    exact absurd (mem_range.mpr (Nat.lt_succ_self d)) h

/-- **Positive control.** `c xᵈ ∣ H_{c xᵈ}`: the easy direction of the post holds for the
`convolutionSquare` defined here, so a rigidity statement about it is not vacuous. -/
theorem monomial_dvd_convolutionSquare (c : ℂ) (d : ℕ) (hc : c ≠ 0) :
    (C c * X ^ d : ℂ[X]) ∣ convolutionSquare (C c * X ^ d) := by
  refine ⟨C (beta d d * c) * X ^ (d + 1), ?_⟩
  rw [convolutionSquare_monomial c d hc,
    show (C c * X ^ d : ℂ[X]) * (C (beta d d * c) * X ^ (d + 1))
      = C (c * (beta d d * c)) * X ^ (d + (d + 1)) by
        rw [mul_mul_mul_comm, ← C_mul, ← pow_add],
    show d + (d + 1) = 2 * d + 1 by ring,
    show c * (beta d d * c) = beta d d * c * c by ring]

/-- **Known case, recovered.** If `2d+1` is a power of an odd prime then degree `d` is
rigid, with *no* exceptional primes. This is the theorem of §2 of the post (migita's
prime-power case); it is recovered here as the gap-`0` case of the machinery above, and
serves as a check that the reduction is faithful. -/
theorem rigid_of_oddPrimePow {q a d : ℕ} (hq : q.Prime) (hodd : Odd q) (ha : 0 < a)
    (h : 2 * d + 1 = q ^ a) : Rigid d := by
  by_contra hr
  have W : Window d q 0 := ⟨hq, hodd, hq.pos, a, ha, by omega⟩
  obtain ⟨k, _, -, -, B, -, -, -, -, -, hBd, -, i, hi, hBi⟩ := W.gapSol hr
  exact hBi (coeff_eq_zero_of_natDegree_lt (by omega))

end PmM5

#print axioms PmM5.rigid_even_gap
#print axioms PmM5.rigid_of_oddPrimePow
#print axioms PmM5.rigid_run
#print axioms PmM5.exists_long_rigid_run
#print axioms PmM5.infinite_rigid_modEq
#print axioms PmM5.infinite_rigid_dvd
#print axioms PmM5.infinite_rigid_not_primePow
#print axioms PmM5.monomial_dvd_convolutionSquare
