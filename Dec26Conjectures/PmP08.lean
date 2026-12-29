import Mathlib.Analysis.Complex.Isometry
import Mathlib.Analysis.Complex.Convex
import Mathlib.Topology.MetricSpace.Isometry
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Normed.Affine.MazurUlam
import Mathlib.Analysis.Convex.Contractible
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.Analysis.Convex.Measure
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Topology.Algebra.Module.Cardinality
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.CasesM
import Mathlib.Tactic.FinCases


set_option Elab.async false

namespace PmP08
open Set Complex
open scoped Pointwise

/-- `Q` is tiled by the family `T`: every `T i` is used exactly once, moved by some isometry of the plane
(rotations, translations and reflections allowed); the moved pieces cover `Q` exactly and their interiors
do not overlap. -/
def TiledBy {ι : Type*} (Q : Set ℂ) (T : ι → Set ℂ) : Prop :=
  ∃ g : ι → (ℂ ≃ᵢ ℂ), (⋃ i, g i '' T i) = Q ∧
    Pairwise fun i j => Disjoint (interior (g i '' T i)) (interior (g j '' T j))

/-- z ↦ u z + b -/
noncomputable def rotIso (u b : ℂ) (hu : u * (starRingEnd ℂ) u = 1) : ℂ ≃ᵢ ℂ where
  toFun z := u * z + b
  invFun w := (starRingEnd ℂ) u * (w - b)
  left_inv z := by linear_combination z * hu
  right_inv w := by linear_combination (w - b) * hu
  isometry_toFun := by
    refine Isometry.of_dist_eq fun x y => ?_
    have h : ‖u‖ = 1 := by
      have := congrArg (fun z : ℂ => z.re) hu
      simp only [Complex.mul_conj, Complex.ofReal_re, Complex.one_re, Complex.normSq_eq_norm_sq] at this
      nlinarith [norm_nonneg u]
    rw [dist_eq_norm, dist_eq_norm, show u * x + b - (u * y + b) = u * (x - y) by ring, norm_mul, h, one_mul]

theorem mem_rotIso {u b : ℂ} (hu) {S : Set ℂ} {z : ℂ} :
    z ∈ rotIso u b hu '' S ↔ (starRingEnd ℂ) u * (z - b) ∈ S := by
  exact Set.mem_image_equiv (f := (rotIso u b hu).toEquiv)

/-- z ↦ u conj z + b -/
noncomputable def refIso (u b : ℂ) (hu : u * (starRingEnd ℂ) u = 1) : ℂ ≃ᵢ ℂ :=
  (conjLIE.toIsometryEquiv).trans (rotIso u b hu)

theorem mem_refIso {u b : ℂ} (hu) {S : Set ℂ} {z : ℂ} :
    z ∈ refIso u b hu '' S ↔ u * (starRingEnd ℂ) (z - b) ∈ S := by
  have : (refIso u b hu).symm z = u * (starRingEnd ℂ) (z - b) := by
    change (starRingEnd ℂ) ((starRingEnd ℂ) u * (z - b)) = _
    simp
  rw [← this]; exact Set.mem_image_equiv (f := (refIso u b hu).toEquiv)

/-- interior-disjointness from an open dense part -/
theorem disj_int {A B U : Set ℂ} (hA : A ⊆ closure U) (h : Disjoint U B) :
    Disjoint (interior A) (interior B) := by
  rw [Set.disjoint_left]
  intro z hz hB
  obtain ⟨w, hw, hwU⟩ := mem_closure_iff.1 (hA (interior_subset hz)) _ isOpen_interior hB
  exact Set.disjoint_left.1 h hwU (interior_subset hw)

theorem TiledBy.image {ι : Type*} {Q : Set ℂ} {T : ι → Set ℂ} (h : TiledBy Q T) (e : ℂ ≃ᵢ ℂ) :
    TiledBy (e '' Q) T := by
  obtain ⟨g, h1, h2⟩ := h
  have key : ∀ i, (g i).trans e '' T i = e '' (g i '' T i) := fun i => by
    rw [← image_comp]; rfl
  refine ⟨fun i => (g i).trans e, ?_, fun i j hij => ?_⟩
  · simp only [key, ← image_iUnion, h1]
  · have hi : ∀ S : Set ℂ, interior (e '' S) = e '' interior S := fun S =>
      (e.toHomeomorph.image_interior S).symm
    simp only [key, hi]
    exact (disjoint_image_iff e.injective).2 (h2 hij)

/-- star-shaped closure criterion -/
theorem star_closure {S S' : Set ℂ} (c : ℂ)
    (h : ∀ z ∈ S, ∀ t : ℝ, 0 < t → t < 1 → z + t * (c - z) ∈ S') : S ⊆ closure S' := by
  intro z hz
  have hc : Filter.Tendsto (fun t : ℝ => z + t * (c - z)) (nhdsWithin 0 (Ioo 0 1)) (nhds z) := by
    have : Continuous fun t : ℝ => z + t * (c - z) := by fun_prop
    have h0 := this.tendsto 0
    simp only [ofReal_zero, zero_mul, add_zero] at h0
    exact h0.mono_left nhdsWithin_le_nhds
  have : (nhdsWithin (0:ℝ) (Ioo 0 1)).NeBot := by
    rw [nhdsWithin_Ioo_eq_nhdsGT (by norm_num)]; infer_instance
  exact mem_closure_of_tendsto hc (eventually_nhdsWithin_of_forall fun t ht => h z hz t ht.1 ht.2)

/-- A piece: a compact set that is the closure of its interior, with connected (nonempty) interior, so it is in
particular in one part and not held together by single points only. -/
structure IsPiece (S : Set ℂ) : Prop where
  compact : IsCompact S
  regular : closure (interior S) = S
  connected : IsConnected (interior S)

/-- `S` and `T` have the same shape: `T` is a scaled isometric copy of `S`. -/
def SameShape (S T : Set ℂ) : Prop :=
  ∃ (c : ℝ) (g : ℂ ≃ᵢ ℂ), 0 < c ∧ g '' (c • S) = T

/-- `T` is a *perfect self-tiling tile set* ("setiset") of order `n`: `n` pieces, no two of the same shape
(even after scaling), such that every piece, enlarged by the factor `√n`, is tiled by one congruent copy of
each of the `n` pieces. -/
structure IsPerfectSelfTiling (n : ℕ) (T : Fin n → Set ℂ) : Prop where
  piece : ∀ i, IsPiece (T i)
  tiles : ∀ i, TiledBy (√(n : ℝ) • T i) T
  distinct : ∀ i j, i ≠ j → ¬ SameShape (T i) (T j)

open MeasureTheory

theorem vol_iso (g : ℂ ≃ᵢ ℂ) (S : Set ℂ) : volume (g '' S) = volume S := by
  set f := g.toRealAffineIsometryEquiv with hf
  have h1 : g '' S = (fun z => z + g 0) '' (f.linearIsometryEquiv '' S) := by
    rw [image_image]
    refine image_congr fun z _ => ?_
    have := f.map_vadd 0 z
    simp only [vadd_eq_add, add_zero] at this
    simpa [hf] using this
  rw [h1, image_add_right, measure_preimage_add_right]
  have h2 : f.linearIsometryEquiv '' S = f.linearIsometryEquiv.symm ⁻¹' S := by
    ext z; exact Set.mem_image_equiv (f := f.linearIsometryEquiv.toLinearEquiv.toEquiv)
  rw [h2]
  exact f.linearIsometryEquiv.symm.measurePreserving.measure_preimage_emb
    f.linearIsometryEquiv.symm.toHomeomorph.measurableEmbedding S

theorem vol_smul (c : ℝ) (S : Set ℂ) : volume (c • S) = ENNReal.ofReal (c ^ 2) * volume S := by
  rw [Measure.addHaar_smul, Complex.finrank_real_complex, abs_of_nonneg (sq_nonneg c)]

theorem vol_frontier_iso (g : ℂ ≃ᵢ ℂ) {S : Set ℂ} (h : volume (frontier S) = 0) :
    volume (frontier (g '' S)) = 0 := by
  have : frontier (g '' S) = g '' frontier S := (g.toHomeomorph.image_frontier S).symm
  rw [this, vol_iso, h]

theorem vol_tiled {n : ℕ} {Q : Set ℂ} {T : Fin n → Set ℂ} (h : TiledBy Q T)
    (hc : ∀ i, IsCompact (T i)) (h0 : ∀ i, volume (frontier (T i)) = 0) :
    volume Q = ∑ i, volume (T i) := by
  obtain ⟨g, rfl, hd⟩ := h
  rw [measure_iUnion₀, tsum_fintype]
  · simp only [vol_iso]
  · intro i j hij
    have hs : g i '' T i ∩ g j '' T j ⊆ frontier (g i '' T i) ∪ frontier (g j '' T j) := by
      rintro z ⟨h1, h2⟩
      by_cases a : z ∈ interior (g i '' T i)
      · right
        exact ⟨subset_closure h2, fun b => disjoint_left.1 (hd hij) a b⟩
      · left
        exact ⟨subset_closure h1, a⟩
    exact measure_mono_null hs (measure_union_null (vol_frontier_iso _ (h0 i)) (vol_frontier_iso _ (h0 j)))
  · intro i
    exact ((hc i).image (g i).continuous).measurableSet.nullMeasurableSet

/-- In a self-tiling set all pieces have equal area, so equal shape means congruent. -/
theorem perfect_of {n : ℕ} {T : Fin n → Set ℂ} (hp : ∀ i, IsPiece (T i))
    (h0 : ∀ i, volume (frontier (T i)) = 0) (ht : ∀ i, TiledBy (√(n : ℝ) • T i) T)
    (hd : ∀ i j, i ≠ j → ∀ g : ℂ ≃ᵢ ℂ, g '' T i ≠ T j) : IsPerfectSelfTiling n T := by
  refine ⟨hp, ht, ?_⟩
  rintro i j hij ⟨c, g, hc, hg⟩
  have hn : (0 : ℝ) < n := by exact_mod_cast i.pos
  have e : ∀ k, ENNReal.ofReal n * volume (T k) = ∑ i, volume (T i) := fun k => by
    rw [← vol_tiled (ht k) (fun i => (hp i).compact) h0, vol_smul, Real.sq_sqrt hn.le]
  have hv : volume (T i) = volume (T j) :=
    (ENNReal.mul_right_inj (ENNReal.ofReal_pos.2 hn).ne' ENNReal.ofReal_ne_top).1 ((e i).trans (e j).symm)
  have hpos : volume (T i) ≠ 0 := by
    have := (isOpen_interior.measure_pos volume (hp i).connected.nonempty)
    exact (this.trans_le (measure_mono interior_subset)).ne'
  have hfin : volume (T i) ≠ ⊤ := (hp i).compact.measure_lt_top.ne
  have h1 : ENNReal.ofReal (c ^ 2) * volume (T i) = 1 * volume (T i) := by
    rw [← vol_smul, ← vol_iso g, hg, one_mul, hv]
  have h2 := (ENNReal.mul_left_inj hpos hfin).1 h1
  have h3 : c ^ 2 = 1 := by simpa using h2
  have h4 : c = 1 := by nlinarith
  subst h4
  exact hd i j hij g (by simpa using hg)

/-! ## Grid pieces -/

/-- Closed cell `(i,j)`: width `1`, height `1/√n`. -/
def cell (n : ℕ) (c : ℤ × ℤ) : Set ℂ :=
  {z | (c.1 : ℝ) ≤ z.re ∧ z.re ≤ c.1 + 1 ∧ (c.2 : ℝ) ≤ √(n:ℝ) * z.im ∧ √(n:ℝ) * z.im ≤ c.2 + 1}
/-- Open cell. -/
def ocell (n : ℕ) (c : ℤ × ℤ) : Set ℂ :=
  {z | (c.1 : ℝ) < z.re ∧ z.re < c.1 + 1 ∧ (c.2 : ℝ) < √(n:ℝ) * z.im ∧ √(n:ℝ) * z.im < c.2 + 1}
/-- The planar region made of the cells in `S`. -/
def region (n : ℕ) (S : Set (ℤ × ℤ)) : Set ℂ := ⋃ c ∈ S, cell n c

variable {n : ℕ}

theorem mem_region {S : Set (ℤ × ℤ)} {z : ℂ} : z ∈ region n S ↔ ∃ c ∈ S, z ∈ cell n c := by
  simp [region]

theorem rpos (hn : 0 < n) : 0 < √(n:ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hn)
theorem rsq : √(n:ℝ) * √(n:ℝ) = n := Real.mul_self_sqrt (by positivity)

theorem isOpen_ocell (c) : IsOpen (ocell n c) := by
  simp only [ocell, ofPred_and]
  repeat' first | apply IsOpen.inter | apply isOpen_lt
  all_goals fun_prop
theorem isClosed_cell (c) : IsClosed (cell n c) := by
  simp only [cell, ofPred_and]
  repeat' first | apply IsClosed.inter | apply isClosed_le
  all_goals fun_prop
theorem ocell_sub (c) : ocell n c ⊆ cell n c := fun _ ⟨a, b, c, d⟩ => ⟨a.le, b.le, c.le, d.le⟩

/-- centre of a cell -/
noncomputable def ctr (n : ℕ) (c : ℤ × ℤ) : ℂ := ⟨c.1 + 1/2, (c.2 + 1/2) / √(n:ℝ)⟩
theorem ctr_mem (hn : 0 < n) (c) : ctr n c ∈ ocell n c := by
  have := rpos hn
  have h : √(n:ℝ) * ((c.2 + 1/2) / √(n:ℝ)) = c.2 + 1/2 := by field_simp
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [ctr, h] <;> linarith

theorem cell_star {c} {w z : ℂ} (hw : w ∈ ocell n c) (hz : z ∈ cell n c) (t : ℝ) (h0 : 0 < t)
    (h1 : t < 1) : z + t * (w - z) ∈ ocell n c := by
  obtain ⟨a1, a2, a3, a4⟩ := hw
  obtain ⟨b1, b2, b3, b4⟩ := hz
  have h2 : 0 < 1 - t := by linarith
  have e : √(n:ℝ) * (z.im + t * (w.im - z.im)) = (1 - t) * (√(n:ℝ) * z.im) + t * (√(n:ℝ) * w.im) := by ring
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp only [add_re, add_im, re_ofReal_mul, im_ofReal_mul, sub_re, sub_im, e] <;> nlinarith

theorem cell_closure (hn : 0 < n) (c) : cell n c ⊆ closure (ocell n c) :=
  star_closure (ctr n c) fun _ hz t h0 h1 => cell_star (ctr_mem hn c) hz t h0 h1

theorem int_eq {a b : ℤ} {x : ℝ} (h1 : (a:ℝ) < x) (h2 : x < a + 1) (h3 : (b:ℝ) ≤ x) (h4 : x ≤ b + 1) :
    a = b := by
  have p : (a:ℝ) < b + 1 := by linarith
  have q : (b:ℝ) < a + 1 := by linarith
  have p' : a < b + 1 := by exact_mod_cast p
  have q' : b < a + 1 := by exact_mod_cast q
  omega

theorem ocell_cell {c d : ℤ × ℤ} {z : ℂ} (h : z ∈ ocell n c) (h' : z ∈ cell n d) : c = d :=
  Prod.ext (int_eq h.1 h.2.1 h'.1 h'.2.1) (int_eq h.2.2.1 h.2.2.2 h'.2.2.1 h'.2.2.2)

theorem ocell_region {c : ℤ × ℤ} {S : Set (ℤ × ℤ)} {z : ℂ} (h : z ∈ ocell n c) :
    z ∈ region n S ↔ c ∈ S := by
  rw [mem_region]
  constructor
  · rintro ⟨d, hd, hz⟩; rwa [ocell_cell h hz]
  · exact fun hc => ⟨c, hc, ocell_sub c h⟩

theorem region_inj (hn : 0 < n) {S S' : Set (ℤ × ℤ)} (h : region n S = region n S') : S = S' := by
  ext c
  rw [← ocell_region (ctr_mem hn c), h, ocell_region (ctr_mem hn c)]

theorem region_disj (hn : 0 < n) {S S' : Set (ℤ × ℤ)} (h : Disjoint S S') :
    Disjoint (interior (region n S)) (interior (region n S')) := by
  refine disj_int (U := ⋃ c ∈ S, ocell n c) ?_ ?_
  · intro z hz
    obtain ⟨c, hc, hz⟩ := mem_region.1 hz
    exact closure_mono (subset_biUnion_of_mem (u := fun c => ocell n c) hc) (cell_closure hn c hz)
  · rw [disjoint_left]
    intro z hz hz'
    simp only [mem_iUnion] at hz
    obtain ⟨c, hc, hz⟩ := hz
    exact disjoint_left.1 h hc ((ocell_region hz).1 hz')

theorem cell_compact (hn : 0 < n) (c) : IsCompact (cell n c) := by
  have := rpos hn
  refine Metric.isCompact_of_isClosed_isBounded (isClosed_cell c) ?_
  refine (Metric.isBounded_iff_subset_closedBall 0).2
    ⟨(|(c.1:ℝ)| + 1) + (|(c.2:ℝ)| + 1) / √(n:ℝ), fun z hz => ?_⟩
  rw [mem_closedBall_zero_iff]
  refine (Complex.norm_le_abs_re_add_abs_im z).trans (add_le_add ?_ ?_)
  · rw [abs_le]
    constructor <;> [have := neg_abs_le (c.1:ℝ); have := le_abs_self (c.1:ℝ)] <;> linarith [hz.1, hz.2.1]
  · rw [le_div_iff₀ this, mul_comm, show √(n:ℝ) * |z.im| = |√(n:ℝ) * z.im| by rw [abs_mul, abs_of_pos this], abs_le]
    constructor <;> [have := neg_abs_le (c.2:ℝ); have := le_abs_self (c.2:ℝ)] <;>
      linarith [hz.2.2.1, hz.2.2.2]

theorem region_compact (hn : 0 < n) {S : Set (ℤ × ℤ)} (hS : S.Finite) : IsCompact (region n S) :=
  hS.isCompact_biUnion fun c _ => cell_compact hn c

theorem convex_cell (c) : Convex ℝ (cell n c) := by
  have h1 : ∀ a b k : ℝ, Convex ℝ {z : ℂ | a * z.re + b * z.im ≤ k} := fun a b k => by
    refine convex_halfSpace_le ⟨fun x y => ?_, fun r x => ?_⟩ k
    · simp only [add_re, add_im]; ring
    · simp only [real_smul, re_ofReal_mul, im_ofReal_mul, smul_eq_mul]; ring
  have : cell n c = {z : ℂ | (-1) * z.re + 0 * z.im ≤ -c.1} ∩ ({z | 1 * z.re + 0 * z.im ≤ c.1 + 1} ∩
      ({z | 0 * z.re + (-√(n:ℝ)) * z.im ≤ -c.2} ∩ {z | 0 * z.re + √(n:ℝ) * z.im ≤ c.2 + 1})) := by
    ext z; simp only [cell, mem_inter_iff, mem_ofPred_eq]
    constructor <;> rintro ⟨h1, h2, h3, h4⟩ <;> refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith
  rw [this]
  exact (h1 _ _ _).inter ((h1 _ _ _).inter ((h1 _ _ _).inter (h1 _ _ _)))

theorem region_frontier (hn : 0 < n) {S : Set (ℤ × ℤ)} (hS : S.Finite) :
    volume (frontier (region n S)) = 0 := by
  have h : frontier (region n S) ⊆ ⋃ c ∈ S, frontier (cell n c) := by
    intro z hz
    have h1 := (region_compact hn hS).isClosed.frontier_subset hz
    obtain ⟨c, hc, hz'⟩ := mem_region.1 h1
    refine mem_iUnion₂.2 ⟨c, hc, subset_closure hz', fun hi => hz.2 ?_⟩
    exact interior_mono (subset_biUnion_of_mem (u := fun c => cell n c) hc) hi
  refine measure_mono_null h ((measure_biUnion_null_iff hS.countable).2 fun c _ => ?_)
  exact Convex.addHaar_frontier _ (convex_cell c)

/-! ### Moves of the grid -/

/-- A symmetry of the grid: optional flips in both directions, then a shift. -/
structure Move where
  sx : Bool
  sy : Bool
  a : ℤ
  b : ℤ

def Move.act (m : Move) (c : ℤ × ℤ) : ℤ × ℤ :=
  (if m.sx then m.a - c.1 else m.a + c.1, if m.sy then m.b - c.2 else m.b + c.2)

/-- offset of the isometry realising a move -/
noncomputable def Move.off (n : ℕ) (m : Move) : ℂ :=
  ⟨if m.sx then m.a + 1 else m.a, (if m.sy then m.b + 1 else m.b) / √(n:ℝ)⟩

theorem u1 : (1:ℂ) * (starRingEnd ℂ) 1 = 1 := by simp
theorem u2 : (-1:ℂ) * (starRingEnd ℂ) (-1) = 1 := by simp

noncomputable def Move.iso (n : ℕ) (m : Move) : ℂ ≃ᵢ ℂ :=
  match m.sx, m.sy with
  | false, false => rotIso 1 (m.off n) u1
  | true, true => rotIso (-1) (m.off n) u2
  | true, false => refIso (-1) (m.off n) u2
  | false, true => refIso 1 (m.off n) u1

theorem Move.mem_iso (hn : 0 < n) (m : Move) (c : ℤ × ℤ) (z : ℂ) :
    z ∈ m.iso n '' cell n c ↔ z ∈ cell n (m.act c) := by
  have h := rpos hn
  have e : ∀ x y : ℝ, √(n:ℝ) * (x - y / √(n:ℝ)) = √(n:ℝ) * x - y := fun x y => by field_simp
  have e' : ∀ x y : ℝ, √(n:ℝ) * (-(x - y / √(n:ℝ))) = -(√(n:ℝ) * x - y) := fun x y => by field_simp
  obtain ⟨sx, sy, a, b⟩ := m
  cases sx <;> cases sy <;>
  simp only [Move.iso, mem_rotIso, mem_refIso, cell, mem_ofPred_eq, Move.act, Move.off, map_one, map_neg,
    one_mul, neg_mul, sub_re, sub_im, neg_re, neg_im, conj_re, conj_im, ite_true, ite_false, e, e', Bool.false_eq_true,
    Int.cast_sub, Int.cast_add, Int.cast_one, neg_neg] <;>
  constructor <;> rintro ⟨h1, h2, h3, h4⟩ <;> refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

theorem Move.region (hn : 0 < n) (m : Move) (S : Set (ℤ × ℤ)) :
    m.iso n '' region n S = PmP08.region n (m.act '' S) := by
  ext z
  simp only [PmP08.region, image_iUnion, mem_iUnion, m.mem_iso hn, mem_image, exists_prop]
  constructor
  · rintro ⟨c, hc, hz⟩; exact ⟨_, ⟨c, hc, rfl⟩, hz⟩
  · rintro ⟨_, ⟨c, hc, rfl⟩, hz⟩; exact ⟨c, hc, hz⟩

/-! ### From cells to the plane -/

/-- Cells of the `√n`-times larger copy of `S`, after swapping the two axes. -/
def dil (n : ℕ) (S : Set (ℤ × ℤ)) : Set (ℤ × ℤ) :=
  {c | ∃ i, (i, c.1) ∈ S ∧ (n:ℤ) * i ≤ c.2 ∧ c.2 < n * i + n}

theorem uI : (I:ℂ) * (starRingEnd ℂ) I = 1 := by simp

theorem dil_region (hn : 0 < n) (S : Set (ℤ × ℤ)) :
    √(n:ℝ) • region n S = refIso I 0 uI '' region n (dil n S) := by
  have h := rpos hn
  have hq := rsq (n := n)
  have hnr : (0:ℝ) < n := by exact_mod_cast hn
  ext z
  rw [mem_smul_set_iff_inv_smul_mem₀ h.ne', mem_refIso, mem_region, mem_region]
  have a1 : ((√(n:ℝ))⁻¹ • z).re = z.re / √(n:ℝ) := by
    rw [real_smul, re_ofReal_mul]; ring
  have a2 : √(n:ℝ) * ((√(n:ℝ))⁻¹ • z).im = z.im := by
    rw [real_smul, im_ofReal_mul]; field_simp
  have a3 : (I * (starRingEnd ℂ) (z - 0)).re = z.im := by simp
  have a4 : (I * (starRingEnd ℂ) (z - 0)).im = z.re := by simp
  have key : ∀ k : ℝ, k ≤ z.re / √(n:ℝ) ↔ n * k ≤ √(n:ℝ) * z.re := fun k => by
    rw [le_div_iff₀ h, show (n:ℝ) * k = √(n:ℝ) * (k * √(n:ℝ)) by linear_combination (-k) * hq]
    exact ⟨fun hh => mul_le_mul_of_nonneg_left hh h.le, fun hh => le_of_mul_le_mul_left hh h⟩
  have key' : ∀ k : ℝ, z.re / √(n:ℝ) ≤ k ↔ √(n:ℝ) * z.re ≤ n * k := fun k => by
    rw [div_le_iff₀ h, show (n:ℝ) * k = √(n:ℝ) * (k * √(n:ℝ)) by linear_combination (-k) * hq]
    exact ⟨fun hh => mul_le_mul_of_nonneg_left hh h.le, fun hh => le_of_mul_le_mul_left hh h⟩
  simp only [cell, mem_ofPred_eq, a1, a2, a3, a4, key, key']
  constructor
  · rintro ⟨⟨i, j⟩, hc, h1, h2, h3, h4⟩
    simp only at h1 h2 h3 h4
    -- choose the sub-cell
    by_cases hb : √(n:ℝ) * z.re = n * (i + 1)
    · refine ⟨(j, n * i + n - 1), ⟨i, hc, by omega, by omega⟩, h3, h4, ?_, ?_⟩ <;> push_cast <;> linarith
    · have h5 : √(n:ℝ) * z.re < n * (i + 1) := lt_of_le_of_ne h2 hb
      refine ⟨(j, ⌊√(n:ℝ) * z.re⌋), ⟨i, hc, ?_, ?_⟩, h3, h4, Int.floor_le _, (Int.lt_floor_add_one _).le⟩
      · exact Int.le_floor.2 (by push_cast; exact h1)
      · exact Int.floor_lt.2 (by push_cast; linarith)
  · rintro ⟨⟨j, l⟩, ⟨i, hc, h1, h2⟩, h3, h4, h5, h6⟩
    simp only at h1 h2 h3 h4 h5 h6 hc
    have h1' : (n:ℝ) * i ≤ l := by exact_mod_cast h1
    have h2' : (l:ℝ) + 1 ≤ n * i + n := by exact_mod_cast h2
    exact ⟨(i, j), hc, by linarith, by linarith, h3, h4⟩

/-- Exact tiling of a set of cells by moved copies of the `S i`, each used once. -/
def GTiled {ι : Type*} (Q : Set (ℤ × ℤ)) (S : ι → Set (ℤ × ℤ)) : Prop :=
  ∃ m : ι → Move, (⋃ i, (m i).act '' S i) = Q ∧
    Pairwise fun i j => Disjoint ((m i).act '' S i) ((m j).act '' S j)

theorem GTiled.toTiled {ι : Type*} (hn : 0 < n) {Q : Set (ℤ × ℤ)} {S : ι → Set (ℤ × ℤ)}
    (h : GTiled (dil n Q) S) : TiledBy (√(n:ℝ) • region n Q) fun i => region n (S i) := by
  rw [dil_region hn]
  apply TiledBy.image
  obtain ⟨m, h1, h2⟩ := h
  refine ⟨fun i => (m i).iso n, ?_, fun i j hij => ?_⟩
  · simp only [Move.region hn]
    rw [← h1]
    ext z; simp only [region, mem_iUnion, exists_prop]
    constructor
    · rintro ⟨i, c, hc, hz⟩; exact ⟨c, ⟨i, hc⟩, hz⟩
    · rintro ⟨c, ⟨i, hc⟩, hz⟩; exact ⟨i, c, hc, hz⟩
  · simp only [Move.region hn]
    exact region_disj hn (h2 hij)

/-- cells sharing an edge -/
def Adj (c d : ℤ × ℤ) : Prop :=
  (c.1 = d.1 ∧ (d.2 = c.2 + 1 ∨ c.2 = d.2 + 1)) ∨ (c.2 = d.2 ∧ (d.1 = c.1 + 1 ∨ c.1 = d.1 + 1))

/-- edge-connected set of cells -/
def EdgeConn (S : Set (ℤ × ℤ)) : Prop :=
  ∀ c ∈ S, ∀ d ∈ S, Relation.ReflTransGen (fun x y => x ∈ S ∧ y ∈ S ∧ Adj x y) c d

/-- open two-cell rectangle -/
def dom (n : ℕ) (c d : ℤ × ℤ) : Set ℂ :=
  {z | (min c.1 d.1 : ℝ) < z.re ∧ z.re < max c.1 d.1 + 1 ∧ (min c.2 d.2 : ℝ) < √(n:ℝ) * z.im ∧
    √(n:ℝ) * z.im < max c.2 d.2 + 1}

theorem dom_sub {c d : ℤ × ℤ} (h : Adj c d) : dom n c d ⊆ cell n c ∪ cell n d := by
  obtain ⟨c1, c2⟩ := c
  obtain ⟨d1, d2⟩ := d
  rintro z ⟨h1, h2, h3, h4⟩
  rcases h with ⟨h, h' | h'⟩ | ⟨h, h' | h'⟩ <;> simp only at h h' h1 h2 h3 h4 <;> subst h <;> subst h' <;>
    push_cast at h1 h2 h3 h4 <;> simp only [min_self, max_self] at h1 h2 h3 h4
  · rw [min_eq_left (by linarith)] at h3; rw [max_eq_right (by linarith)] at h4
    rcases le_total (√(n:ℝ) * z.im) (c2 + 1) with h | h
    · left; exact ⟨h1.le, h2.le, h3.le, h⟩
    · right; exact ⟨h1.le, h2.le, by push_cast; exact h, by push_cast; exact h4.le⟩
  · rw [min_eq_right (by linarith)] at h3; rw [max_eq_left (by linarith)] at h4
    rcases le_total (√(n:ℝ) * z.im) (d2 + 1) with h | h
    · right; exact ⟨h1.le, h2.le, h3.le, h⟩
    · left; exact ⟨h1.le, h2.le, by push_cast; exact h, by push_cast; exact h4.le⟩
  · rw [min_eq_left (by linarith)] at h1; rw [max_eq_right (by linarith)] at h2
    rcases le_total z.re (c1 + 1) with h | h
    · left; exact ⟨h1.le, h, h3.le, h4.le⟩
    · right; exact ⟨by push_cast; exact h, by push_cast; exact h2.le, h3.le, h4.le⟩
  · rw [min_eq_right (by linarith)] at h1; rw [max_eq_left (by linarith)] at h2
    rcases le_total z.re (d1 + 1) with h | h
    · right; exact ⟨h1.le, h, h3.le, h4.le⟩
    · left; exact ⟨by push_cast; exact h, by push_cast; exact h2.le, h3.le, h4.le⟩

theorem ocell_dom_left (c d : ℤ × ℤ) : ocell n c ⊆ dom n c d := by
  rintro z ⟨h1, h2, h3, h4⟩
  exact ⟨(min_le_left _ _).trans_lt h1, h2.trans_le (by gcongr; exact le_max_left _ _),
    (min_le_left _ _).trans_lt h3, h4.trans_le (by gcongr; exact le_max_left _ _)⟩
theorem ocell_dom_right (c d : ℤ × ℤ) : ocell n d ⊆ dom n c d := by
  rintro z ⟨h1, h2, h3, h4⟩
  exact ⟨(min_le_right _ _).trans_lt h1, h2.trans_le (by gcongr; exact le_max_right _ _),
    (min_le_right _ _).trans_lt h3, h4.trans_le (by gcongr; exact le_max_right _ _)⟩

theorem isOpen_dom (c d) : IsOpen (dom n c d) := by
  simp only [dom, ofPred_and]
  repeat' first | apply IsOpen.inter | apply isOpen_lt
  all_goals fun_prop

theorem dom_preconn (c d) : IsPreconnected (dom n c d) := by
  apply Convex.isPreconnected
  rintro z ⟨a1, a2, a3, a4⟩ w ⟨b1, b2, b3, b4⟩ s t hs ht hst
  have e : √(n:ℝ) * (s * z.im + t * w.im) = s * (√(n:ℝ) * z.im) + t * (√(n:ℝ) * w.im) := by ring
  have hs' : s = 1 - t := by linarith
  subst hs'
  rcases ht.eq_or_lt with rfl | ht
  · simpa using ⟨a1, a2, a3, a4⟩
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp only [add_re, add_im, real_smul, re_ofReal_mul, im_ofReal_mul, e] <;> nlinarith

theorem region_connected (hn : 0 < n) {S : Set (ℤ × ℤ)} (hne : S.Nonempty) (hc : EdgeConn S) :
    IsConnected (interior (region n S)) := by
  obtain ⟨c0, h0⟩ := hne
  have hoc : ∀ c ∈ S, ocell n c ⊆ interior (region n S) := fun c hc =>
    interior_maximal (fun z hz => (ocell_region hz).2 hc) (isOpen_ocell c)
  refine ⟨⟨ctr n c0, hoc c0 h0 (ctr_mem hn c0)⟩, ?_⟩
  let ι := {p : (ℤ × ℤ) × (ℤ × ℤ) // p.1 ∈ S ∧ p.2 ∈ S ∧ (p.1 = p.2 ∨ Adj p.1 p.2)}
  let s : ι → Set ℂ := fun p => dom n p.1.1 p.1.2
  have hs : ∀ p : ι, s p ⊆ interior (region n S) := by
    rintro ⟨⟨c, d⟩, h1, h2, h3⟩
    refine interior_maximal ?_ (isOpen_dom c d)
    rcases h3 with h3 | h3
    · obtain rfl : c = d := h3
      intro z hz
      refine mem_region.2 ⟨c, h1, ?_⟩
      obtain ⟨z1, z2, z3, z4⟩ := hz
      simp only [min_self, max_self] at z1 z2 z3 z4
      exact ⟨z1.le, z2.le, z3.le, z4.le⟩
    · intro z hz
      rcases dom_sub h3 hz with h | h
      · exact mem_region.2 ⟨c, h1, h⟩
      · exact mem_region.2 ⟨d, h2, h⟩
  let R : ι → ι → Prop := fun i j => (s i ∩ s j).Nonempty
  have step : ∀ p q : ι, (p.1.1 = q.1.1 ∨ p.1.1 = q.1.2 ∨ p.1.2 = q.1.1 ∨ p.1.2 = q.1.2) → R p q := by
    rintro ⟨⟨c, d⟩, h1⟩ ⟨⟨c', d'⟩, h1'⟩ h
    change c = c' ∨ c = d' ∨ d = c' ∨ d = d' at h
    rcases h with rfl | rfl | rfl | rfl
    · exact ⟨ctr n c, ocell_dom_left _ _ (ctr_mem hn _), ocell_dom_left _ _ (ctr_mem hn _)⟩
    · exact ⟨ctr n c, ocell_dom_left _ _ (ctr_mem hn _), ocell_dom_right _ _ (ctr_mem hn _)⟩
    · exact ⟨ctr n d, ocell_dom_right _ _ (ctr_mem hn _), ocell_dom_left _ _ (ctr_mem hn _)⟩
    · exact ⟨ctr n d, ocell_dom_right _ _ (ctr_mem hn _), ocell_dom_right _ _ (ctr_mem hn _)⟩
  have chain : ∀ c (hc' : c ∈ S) d (hd : d ∈ S),
      Relation.ReflTransGen R ⟨(c, c), hc', hc', Or.inl rfl⟩ ⟨(d, d), hd, hd, Or.inl rfl⟩ := by
    intro c hc' d hd
    have := hc c hc' d hd
    induction this with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ h2 ih =>
      obtain ⟨hx, hy, ha⟩ := h2
      refine (ih hx).trans ?_
      refine Relation.ReflTransGen.tail (b := ⟨(_, _), hx, hy, Or.inr ha⟩)
        (Relation.ReflTransGen.single (step _ _ (Or.inl rfl))) (step _ _ (Or.inr (Or.inr (Or.inl rfl))))
  have hW : IsPreconnected (⋃ p, s p) := by
    refine IsPreconnected.iUnion_of_reflTransGen (fun p => dom_preconn _ _) ?_
    rintro ⟨⟨c, d⟩, h1, h2, h3⟩ ⟨⟨c', d'⟩, h1', h2', h3'⟩
    exact Relation.ReflTransGen.tail (Relation.ReflTransGen.head
      (step ⟨(c, d), h1, h2, h3⟩ ⟨(c, c), h1, h1, Or.inl rfl⟩ (Or.inl rfl)) (chain c h1 c' h1'))
      (step ⟨(c', c'), h1', h1', Or.inl rfl⟩ ⟨(c', d'), h1', h2', h3'⟩ (Or.inl rfl))
  refine hW.subset_closure (iUnion_subset hs) ?_
  intro z hz
  obtain ⟨c, hcS, hz'⟩ := mem_region.1 (interior_subset hz)
  refine closure_mono ?_ (cell_closure hn c hz')
  exact (ocell_dom_left c c).trans (subset_iUnion s ⟨(c, c), hcS, hcS, Or.inl rfl⟩)

theorem region_piece (hn : 0 < n) {S : Set (ℤ × ℤ)} (hf : S.Finite) (hne : S.Nonempty)
    (hc : EdgeConn S) : IsPiece (region n S) := by
  refine ⟨region_compact hn hf, ?_, region_connected hn hne hc⟩
  refine subset_antisymm (closure_minimal interior_subset (region_compact hn hf).isClosed) ?_
  intro z hz
  obtain ⟨c, hcS, hz'⟩ := mem_region.1 hz
  refine closure_mono ?_ (cell_closure hn c hz')
  exact interior_maximal (fun z hz => (ocell_region hz).2 hcS) (isOpen_ocell c)

/-! ### Rigidity: congruent grid regions are related by a grid move -/

/-- `u` is an inner normal direction of a straight boundary piece of `K`. -/
def IsEdge (K : Set ℂ) (u : ℂ) : Prop :=
  ∃ p : ℂ, ∃ ε > 0, ∀ z : ℂ, ‖z‖ < ε → (p + z ∈ K ↔ 0 ≤ ((starRingEnd ℂ) u * z).re)

theorem edge_exists (hn : 0 < n) {S : Set (ℤ × ℤ)} (hf : S.Finite) (hne : S.Nonempty) :
    IsEdge (region n S) (-I) := by
  have h := rpos hn
  obtain ⟨c, hc, hmax⟩ := hf.exists_maximalFor (fun c : ℤ × ℤ => c.2) S hne
  have hmax' : ∀ d ∈ S, d.2 ≤ c.2 := fun d hd => by
    by_contra hh; push Not at hh; exact absurd (hmax hd hh.le) (by simpa using hh)
  have e : ∀ x : ℝ, √(n:ℝ) * ((c.2 + 1) / √(n:ℝ) + x) = c.2 + 1 + √(n:ℝ) * x := fun x => by field_simp
  refine ⟨⟨c.1 + 1/2, (c.2 + 1) / √(n:ℝ)⟩, min (1/2) (1 / √(n:ℝ)), by positivity, fun z hz => ?_⟩
  have hr := (Complex.abs_re_le_norm z).trans_lt (hz.trans_le (min_le_left _ _))
  have hi := (Complex.abs_im_le_norm z).trans_lt (hz.trans_le (min_le_right _ _))
  rw [abs_lt] at hr hi
  have hi1 : -1 < √(n:ℝ) * z.im := by
    have := mul_lt_mul_of_pos_left hi.1 h
    rwa [mul_neg, mul_one_div_cancel h.ne'] at this
  have hs : ((starRingEnd ℂ) (-I) * z).re = -z.im := by simp
  rw [hs, mem_region]
  constructor
  · rintro ⟨d, hd, -, -, -, h4⟩
    simp only [add_im, e] at h4
    have : (d.2:ℝ) ≤ c.2 := by exact_mod_cast hmax' d hd
    have h5 : √(n:ℝ) * z.im ≤ 0 := by linarith
    have := nonpos_of_mul_nonpos_right h5 h
    linarith
  · intro hz0
    have h5 : √(n:ℝ) * z.im ≤ 0 := mul_nonpos_of_nonneg_of_nonpos h.le (by linarith)
    refine ⟨c, hc, ?_, ?_, ?_, ?_⟩ <;> simp only [add_re, add_im, e] <;> linarith [hr.1, hr.2]

theorem edge_axis {S : Set (ℤ × ℤ)} {u : ℂ} (hn : 0 < n) (h : IsEdge (region n S) u) : u.re = 0 ∨ u.im = 0 := by
  by_contra hu
  push Not at hu
  obtain ⟨hre, him⟩ := hu
  obtain ⟨p, ε, hε, H⟩ := h
  have hu0 : 0 < ‖u‖ := norm_pos_iff.2 fun h0 => hre (by simp [h0])
  have hsn := (rpos hn).ne'
  have hbad : (Set.range (fun k : ℤ => (p.re - k) / u.im) ∪
      Set.range (fun k : ℤ => (k / √(n:ℝ) - p.im) / u.re)).Countable :=
    (Set.countable_range _).union (Set.countable_range _)
  obtain ⟨t, ht, ht0, ht1⟩ := (hbad.dense_compl ℝ).exists_between (show (0:ℝ) < ε / (2 * ‖u‖) by positivity)
  simp only [mem_compl_iff, mem_union, mem_range, not_or, not_exists] at ht
  obtain ⟨b1, b2⟩ := ht
  set q := p + t * (I * u) with hq
  have qre : q.re = p.re - t * u.im := by simp [hq]; ring
  have qim : q.im = p.im + t * u.re := by simp [hq]
  have n1 : ∀ k : ℤ, q.re ≠ k := fun k hk => b1 k (by rw [div_eq_iff him]; linarith)
  have n2 : ∀ k : ℤ, √(n:ℝ) * q.im ≠ k := fun k hk => b2 k (by
    rw [div_eq_iff hre, ← hk, mul_div_cancel_left₀ _ hsn]; linarith)
  have hsmall : ‖(t:ℂ) * (I * u)‖ < ε / 2 := by
    rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_of_nonneg ht0.le]
    calc t * ‖u‖ < ε / (2 * ‖u‖) * ‖u‖ := by gcongr
      _ = ε / 2 := by field_simp
  have uu : (starRingEnd ℂ) u * u = ((‖u‖ ^ 2 : ℝ) : ℂ) := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hqK : q ∈ region n S := by
    refine (H _ (hsmall.trans (by linarith))).2 ?_
    rw [show (starRingEnd ℂ) u * (t * (I * u)) = t * I * ((starRingEnd ℂ) u * u) by ring, uu,
      show (t:ℂ) * I * ((‖u‖ ^ 2 : ℝ) : ℂ) = ((t * ‖u‖ ^ 2 : ℝ) : ℂ) * I by push_cast; ring, re_ofReal_mul]
    simp
  obtain ⟨c, hc, c1, c2, c3, c4⟩ := mem_region.1 hqK
  have hqo : q ∈ ocell n c := by
    refine ⟨lt_of_le_of_ne c1 (n1 _).symm, lt_of_le_of_ne c2 ?_, lt_of_le_of_ne c3 (n2 _).symm, lt_of_le_of_ne c4 ?_⟩
    · have := n1 (c.1 + 1); push_cast at this; exact this
    · have := n2 (c.2 + 1); push_cast at this; exact this
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 (isOpen_ocell c) q hqo
  obtain ⟨s, hs0, hs1⟩ := exists_between (show (0:ℝ) < min δ (ε/2) / ‖u‖ by positivity)
  have hsu : ‖(s:ℂ) * u‖ < min δ (ε/2) := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hs0.le]
    exact (lt_div_iff₀ hu0).1 hs1
  have m1 : q - s * u ∈ region n S := by
    refine mem_region.2 ⟨c, hc, ocell_sub c (hball ?_)⟩
    rw [mem_ball_iff_norm]
    simpa using hsu.trans_le (min_le_left _ _)
  have m2 := (H (t * (I * u) - s * u) ((norm_sub_le _ _).trans_lt (by
    have := hsu.trans_le (min_le_right _ _); linarith))).1 (by rw [← add_sub_assoc]; exact m1)
  rw [show (starRingEnd ℂ) u * (t * (I * u) - s * u) = (t * I - s) * ((starRingEnd ℂ) u * u) by ring, uu] at m2
  simp only [mul_re, sub_re, sub_im, ofReal_re, ofReal_im, I_re, I_im, mul_zero, sub_zero, mul_im] at m2
  nlinarith [mul_pos hs0 (pow_pos hu0 2)]

theorem norm_of_unit {a : ℂ} (hu : a * (starRingEnd ℂ) a = 1) : ‖a‖ = 1 := by
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq] at hu
  have : ‖a‖ ^ 2 = 1 := by exact_mod_cast hu
  nlinarith [norm_nonneg a]

theorem edge_rot {K : Set ℂ} {u a b : ℂ} (hu) (h : IsEdge K u) : IsEdge (rotIso a b hu '' K) (a * u) := by
  obtain ⟨p, ε, hε, H⟩ := h
  refine ⟨a * p + b, ε, hε, fun z hz => ?_⟩
  rw [mem_rotIso, show (starRingEnd ℂ) a * (a * p + b + z - b) = p + (starRingEnd ℂ) a * z by
    linear_combination p * hu, H _ (by rw [norm_mul, Complex.norm_conj, norm_of_unit hu, one_mul]; exact hz),
    map_mul]
  ring_nf

theorem edge_ref {K : Set ℂ} {u a b : ℂ} (hu) (h : IsEdge K u) :
    IsEdge (refIso a b hu '' K) (a * (starRingEnd ℂ) u) := by
  obtain ⟨p, ε, hε, H⟩ := h
  have hu' : (starRingEnd ℂ) a * a = 1 := by rw [mul_comm]; exact hu
  refine ⟨a * (starRingEnd ℂ) p + b, ε, hε, fun z hz => ?_⟩
  rw [mem_refIso, show a * (starRingEnd ℂ) (a * (starRingEnd ℂ) p + b + z - b) = p + a * (starRingEnd ℂ) z by
    simp only [map_sub, map_add, map_mul, Complex.conj_conj]; linear_combination p * hu,
    H _ (by rw [norm_mul, Complex.norm_conj, norm_of_unit hu, one_mul]; exact hz)]
  have : (starRingEnd ℂ) u * (a * (starRingEnd ℂ) z) =
      (starRingEnd ℂ) ((starRingEnd ℂ) (a * (starRingEnd ℂ) u) * z) := by
    simp only [map_mul, Complex.conj_conj]; ring
  rw [this, Complex.conj_re]

theorem iso_class (g : ℂ ≃ᵢ ℂ) : ∃ (a b : ℂ) (hu : a * (starRingEnd ℂ) a = 1),
    g = rotIso a b hu ∨ g = refIso a b hu := by
  set f := g.toRealAffineIsometryEquiv with hf
  have h1 : ∀ z, g z = f.linearIsometryEquiv z + g 0 := fun z => by
    have := f.map_vadd 0 z
    simp only [vadd_eq_add, add_zero] at this
    simpa [hf] using this
  obtain ⟨a, ha⟩ := linear_isometry_complex f.linearIsometryEquiv
  have hu : (a:ℂ) * (starRingEnd ℂ) (a:ℂ) = 1 := by
    rw [Complex.mul_conj, Circle.normSq_coe]; simp
  refine ⟨a, g 0, hu, ?_⟩
  rcases ha with ha | ha
  · left; ext1 z; rw [h1, ha]; rfl
  · right; ext1 z; rw [h1, ha]; rfl

theorem shift_grid (hn : 0 < n) {S S' : Set (ℤ × ℤ)} (hf : S.Finite) (hne : S.Nonempty)
    (hf' : S'.Finite) (hne' : S'.Nonempty) {β : ℂ}
    (h : rotIso 1 β u1 '' region n S = region n S') :
    ∃ a b : ℤ, β = ⟨a, b / √(n:ℝ)⟩ := by
  have hp := rpos hn
  have H : ∀ z, z ∈ region n S' ↔ z - β ∈ region n S := fun z => by
    rw [← h, mem_rotIso]; simp
  have cr : ∀ (x : ℝ), √(n:ℝ) * (x / √(n:ℝ)) = x := fun x => by field_simp
  have corner : ∀ c : ℤ × ℤ, (⟨c.1, c.2 / √(n:ℝ)⟩ : ℂ) ∈ cell n c := fun c => by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [cr] <;> linarith
  have mn : ∀ (T : Set (ℤ × ℤ)) (f : ℤ × ℤ → ℤ), T.Finite → T.Nonempty → ∃ c ∈ T, ∀ d ∈ T, f c ≤ f d := by
    intro T f h1 h2
    obtain ⟨c, hc, hm⟩ := h1.exists_minimalFor f T h2
    exact ⟨c, hc, fun d hd => by
      by_contra hh; push Not at hh; exact absurd (hm hd hh.le) (by simpa using hh)⟩
  obtain ⟨c, hc, hcm⟩ := mn S (fun c => c.1) hf hne
  obtain ⟨d, hd, hdm⟩ := mn S' (fun c => c.1) hf' hne'
  obtain ⟨c', hc', hcm'⟩ := mn S (fun c => c.2) hf hne
  obtain ⟨d', hd', hdm'⟩ := mn S' (fun c => c.2) hf' hne'
  have r1 : β.re = ((d.1 - c.1 : ℤ) : ℝ) := by
    push_cast
    apply le_antisymm
    · obtain ⟨e, he, h1, -⟩ := mem_region.1 ((H _).1 (mem_region.2 ⟨d, hd, corner d⟩))
      have : (c.1:ℝ) ≤ e.1 := by exact_mod_cast hcm e he
      simp only [sub_re] at h1; linarith
    · obtain ⟨e, he, h1, -⟩ := mem_region.1 ((H (⟨c.1, c.2 / √(n:ℝ)⟩ + β)).2
        (by rw [add_sub_cancel_right]; exact mem_region.2 ⟨c, hc, corner c⟩))
      have : (d.1:ℝ) ≤ e.1 := by exact_mod_cast hdm e he
      simp only [add_re] at h1; linarith
  have r2 : √(n:ℝ) * β.im = ((d'.2 - c'.2 : ℤ) : ℝ) := by
    push_cast
    apply le_antisymm
    · obtain ⟨e, he, -, -, h1, -⟩ := mem_region.1 ((H _).1 (mem_region.2 ⟨d', hd', corner d'⟩))
      have : (c'.2:ℝ) ≤ e.2 := by exact_mod_cast hcm' e he
      simp only [sub_im, mul_sub, cr] at h1; linarith
    · obtain ⟨e, he, -, -, h1, -⟩ := mem_region.1 ((H (⟨c'.1, c'.2 / √(n:ℝ)⟩ + β)).2
        (by rw [add_sub_cancel_right]; exact mem_region.2 ⟨c', hc', corner c'⟩))
      have : (d'.2:ℝ) ≤ e.2 := by exact_mod_cast hdm' e he
      simp only [add_im, mul_add, cr] at h1; linarith
  refine ⟨d.1 - c.1, d'.2 - c'.2, Complex.ext r1 ?_⟩
  simp only; rw [← r2]; field_simp

theorem Move.finite (m : Move) {S : Set (ℤ × ℤ)} (h : S.Finite) : (m.act '' S).Finite := h.image _

theorem rigid (hn : 0 < n) {S S' : Set (ℤ × ℤ)} (hf : S.Finite) (hne : S.Nonempty)
    (hf' : S'.Finite) (hne' : S'.Nonempty) (g : ℂ ≃ᵢ ℂ) (h : g '' region n S = region n S') :
    (∃ m : Move, S' = m.act '' S) ∨
    ((∀ c ∈ S, ∀ c' ∈ S, ∃ d ∈ S', ∃ d' ∈ S', ((c'.2 + 1 - c.2 : ℤ) : ℝ) ≤ √(n:ℝ) * ((d'.1 + 1 - d.1 : ℤ) : ℝ)) ∧
     (∀ c ∈ S, ∀ c' ∈ S, ∃ d ∈ S', ∃ d' ∈ S', √(n:ℝ) * ((c'.1 + 1 - c.1 : ℤ) : ℝ) ≤ ((d'.2 + 1 - d.2 : ℤ) : ℝ))) := by
  have hp := rpos hn
  have hedge := edge_exists hn hf hne
  obtain ⟨a, b, hu, hg⟩ := iso_class g
  have hab : a.re = 0 ∨ a.im = 0 := by
    rcases hg with rfl | rfl
    · have := edge_rot (b := b) hu hedge
      rw [h] at this
      simpa [or_comm] using edge_axis hn this
    · have := edge_ref (b := b) hu hedge
      rw [h] at this
      simpa [or_comm] using edge_axis hn this
  have hnorm : a.re * a.re + a.im * a.im = 1 := by
    have := congrArg Complex.re hu; simpa using this
  rcases hab with h0 | h0
  · right
    have hi : |a.im| = 1 := by
      rw [h0] at hnorm
      have : |a.im| ^ 2 = 1 := by rw [sq_abs]; linarith
      nlinarith [abs_nonneg a.im]
    have key : ∀ z w, |(g z - g w).re| = |(z - w).im| := by
      intro z w
      rcases hg with rfl | rfl
      · have : (rotIso a b hu z - rotIso a b hu w).re = -a.im * (z - w).im := by
          change (a * z + b - (a * w + b)).re = _
          simp [h0]; ring
        rw [this, abs_mul, abs_neg, hi, one_mul]
      · have : (refIso a b hu z - refIso a b hu w).re = a.im * (z - w).im := by
          change (a * (starRingEnd ℂ) z + b - (a * (starRingEnd ℂ) w + b)).re = _
          simp [h0]; ring
        rw [this, abs_mul, hi, one_mul]
    have key' : ∀ z w, |(g z - g w).im| = |(z - w).re| := by
      intro z w
      rcases hg with rfl | rfl
      · have : (rotIso a b hu z - rotIso a b hu w).im = a.im * (z - w).re := by
          change (a * z + b - (a * w + b)).im = _
          simp [h0]; ring
        rw [this, abs_mul, hi, one_mul]
      · have : (refIso a b hu z - refIso a b hu w).im = a.im * (z - w).re := by
          change (a * (starRingEnd ℂ) z + b - (a * (starRingEnd ℂ) w + b)).im = _
          simp [h0]; ring
        rw [this, abs_mul, hi, one_mul]
    have cr : ∀ (x : ℝ), √(n:ℝ) * (x / √(n:ℝ)) = x := fun x => by field_simp
    have m1 : ∀ c ∈ S, (⟨c.1, c.2 / √(n:ℝ)⟩ : ℂ) ∈ region n S := fun c hc => mem_region.2 ⟨c, hc, by
      refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [cr] <;> linarith⟩
    have m2 : ∀ c ∈ S, (⟨c.1 + 1, (c.2 + 1) / √(n:ℝ)⟩ : ℂ) ∈ region n S := fun c hc => mem_region.2 ⟨c, hc, by
      refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [cr] <;> linarith⟩
    refine ⟨fun c hc c' hc' => ?_, fun c hc c' hc' => ?_⟩
    · have k := key ⟨c'.1 + 1, (c'.2 + 1) / √(n:ℝ)⟩ ⟨c.1, c.2 / √(n:ℝ)⟩
      obtain ⟨d, hd, d1, d2, -⟩ := mem_region.1 (h ▸ mem_image_of_mem g (m1 c hc))
      obtain ⟨d', hd', d1', d2', -⟩ := mem_region.1 (h ▸ mem_image_of_mem g (m2 c' hc'))
      have k2 : ((c'.2 + 1 - c.2 : ℤ) : ℝ) = √(n:ℝ) * (((c'.2:ℝ) + 1) / √(n:ℝ) - c.2 / √(n:ℝ)) := by
        rw [mul_sub, cr, cr]; push_cast; ring
      have k3 := le_abs_self (((c'.2:ℝ) + 1) / √(n:ℝ) - c.2 / √(n:ℝ))
      simp only [sub_im, sub_re] at k
      rcases abs_cases ((g ⟨c'.1 + 1, (c'.2 + 1) / √(n:ℝ)⟩).re - (g ⟨c.1, c.2 / √(n:ℝ)⟩).re) with ⟨e, -⟩ | ⟨e, -⟩
      · refine ⟨d, hd, d', hd', ?_⟩
        rw [k2]; gcongr; push_cast; linarith
      · refine ⟨d', hd', d, hd, ?_⟩
        rw [k2]; gcongr; push_cast; linarith
    · have k := key' ⟨c'.1 + 1, (c'.2 + 1) / √(n:ℝ)⟩ ⟨c.1, c.2 / √(n:ℝ)⟩
      obtain ⟨d, hd, -, -, d1, d2⟩ := mem_region.1 (h ▸ mem_image_of_mem g (m1 c hc))
      obtain ⟨d', hd', -, -, d1', d2'⟩ := mem_region.1 (h ▸ mem_image_of_mem g (m2 c' hc'))
      have k3 := mul_le_mul_of_nonneg_left (le_abs_self ((c'.1:ℝ) + 1 - c.1)) hp.le
      simp only [sub_im, sub_re] at k
      rw [← k] at k3
      rcases abs_cases ((g ⟨c'.1 + 1, (c'.2 + 1) / √(n:ℝ)⟩).im - (g ⟨c.1, c.2 / √(n:ℝ)⟩).im) with ⟨e, -⟩ | ⟨e, -⟩
      · refine ⟨d, hd, d', hd', ?_⟩
        rw [e] at k3; push_cast; linarith
      · refine ⟨d', hd', d, hd, ?_⟩
        rw [e] at k3; push_cast; linarith
  · left
    have hr : a = 1 ∨ a = -1 := by
      rw [h0] at hnorm
      have : (a.re - 1) * (a.re + 1) = 0 := by linarith
      rcases mul_eq_zero.1 this with h1 | h1
      · left; apply Complex.ext <;> simp [h0]; linarith
      · right; apply Complex.ext <;> simp [h0]; linarith
    -- flip part
    have flip : ∃ m : Move, g '' region n S = rotIso 1 b u1 '' region n (m.act '' S) := by
      rcases hr with rfl | rfl <;> rcases hg with rfl | rfl
      · refine ⟨⟨false, false, 0, 0⟩, ?_⟩
        have e : (Move.iso n ⟨false, false, 0, 0⟩) = rotIso 1 0 u1 := by
          simp [Move.iso, Move.off, show (⟨0, 0⟩ : ℂ) = 0 from rfl]
        rw [← Move.region hn, e]; ext z
        simp only [mem_rotIso, sub_zero, map_one, one_mul]
      · refine ⟨⟨false, true, 0, -1⟩, ?_⟩
        have e : (Move.iso n ⟨false, true, 0, -1⟩) = refIso 1 0 u1 := by
          simp [Move.iso, Move.off, show (⟨0, 0⟩ : ℂ) = 0 from rfl]
        rw [← Move.region hn, e]; ext z
        simp only [mem_rotIso, mem_refIso, sub_zero, map_one, one_mul]
      · refine ⟨⟨true, true, -1, -1⟩, ?_⟩
        have e : (Move.iso n ⟨true, true, -1, -1⟩) = rotIso (-1) 0 u2 := by
          simp [Move.iso, Move.off, show (⟨0, 0⟩ : ℂ) = 0 from rfl]
        rw [← Move.region hn, e]; ext z
        simp only [mem_rotIso, sub_zero, map_one, one_mul]
      · refine ⟨⟨true, false, -1, 0⟩, ?_⟩
        have e : (Move.iso n ⟨true, false, -1, 0⟩) = refIso (-1) 0 u2 := by
          simp [Move.iso, Move.off, show (⟨0, 0⟩ : ℂ) = 0 from rfl]
        rw [← Move.region hn, e]; ext z
        simp only [mem_rotIso, mem_refIso, sub_zero, map_one, one_mul]
    obtain ⟨m, hm⟩ := flip
    rw [h] at hm
    obtain ⟨x, y, hxy⟩ := shift_grid hn (m.finite hf) (hne.image _) hf' hne' hm.symm
    have e2 : rotIso 1 b u1 = (⟨false, false, x, y⟩ : Move).iso n := by
      rw [hxy]; simp [Move.iso, Move.off]
    rw [e2, Move.region hn] at hm
    refine ⟨⟨m.sx, m.sy, x + m.a, y + m.b⟩, ?_⟩
    rw [region_inj hn hm, image_image]
    refine image_congr fun c _ => ?_
    simp only [Move.act]
    ext <;> simp only [Bool.false_eq_true, ite_false] <;> split_ifs <;> ring


/-- exact width `w` and height `h` (in cells) of a set of cells -/
structure Ext (S : Set (ℤ × ℤ)) (w h : ℤ) : Prop where
  w1 : ∀ c ∈ S, ∀ c' ∈ S, c'.1 + 1 - c.1 ≤ w
  w2 : ∃ c ∈ S, ∃ c' ∈ S, c'.1 + 1 - c.1 = w
  h1 : ∀ c ∈ S, ∀ c' ∈ S, c'.2 + 1 - c.2 ≤ h
  h2 : ∃ c ∈ S, ∃ c' ∈ S, c'.2 + 1 - c.2 = h

/-- Congruent grid regions are related by a grid move, or by a quarter turn, which needs `h' = √n * w`
and `h = √n * w'`. -/
theorem rigid' (hn : 0 < n) {S S' : Set (ℤ × ℤ)} (hf : S.Finite) (hf' : S'.Finite) {w h w' h' : ℤ}
    (E : Ext S w h) (E' : Ext S' w' h') (g : ℂ ≃ᵢ ℂ) (hg : g '' region n S = region n S') :
    (∃ m : Move, S' = m.act '' S) ∨ (∃ m : Move, S = m.act '' S') ∨
      (h' ^ 2 = n * w ^ 2 ∧ h ^ 2 = n * w' ^ 2) := by
  have hne : S.Nonempty := let ⟨c, hc, _⟩ := E.w2; ⟨c, hc⟩
  have hne' : S'.Nonempty := let ⟨c, hc, _⟩ := E'.w2; ⟨c, hc⟩
  have hg' : g.symm '' region n S' = region n S := by rw [← hg, image_image]; simp
  rcases rigid hn hf hne hf' hne' g hg with hm | ⟨r1, r2⟩
  · exact Or.inl hm
  rcases rigid hn hf' hne' hf hne g.symm hg' with hm | ⟨r1', r2'⟩
  · exact Or.inr (Or.inl hm)
  right; right
  have hp := rpos hn
  have hq := rsq (n := n)
  have L1 : ∀ {T T' : Set (ℤ × ℤ)} {w h w' h' : ℤ}, Ext T w h → Ext T' w' h' →
      (∀ c ∈ T, ∀ c' ∈ T, ∃ d ∈ T', ∃ d' ∈ T', ((c'.2 + 1 - c.2 : ℤ) : ℝ) ≤ √(n:ℝ) * ((d'.1 + 1 - d.1 : ℤ) : ℝ)) →
      (h:ℝ) ≤ √(n:ℝ) * w' := by
    intro T T' w h w' h' E E' r
    obtain ⟨c, hc, c', hc', e⟩ := E.h2
    obtain ⟨d, hd, d', hd', e'⟩ := r c hc c' hc'
    rw [e] at e'
    refine e'.trans (mul_le_mul_of_nonneg_left ?_ hp.le)
    exact_mod_cast E'.w1 d hd d' hd'
  have L2 : ∀ {T T' : Set (ℤ × ℤ)} {w h w' h' : ℤ}, Ext T w h → Ext T' w' h' →
      (∀ c ∈ T, ∀ c' ∈ T, ∃ d ∈ T', ∃ d' ∈ T', √(n:ℝ) * ((c'.1 + 1 - c.1 : ℤ) : ℝ) ≤ ((d'.2 + 1 - d.2 : ℤ) : ℝ)) →
      √(n:ℝ) * w ≤ (h':ℝ) := by
    intro T T' w h w' h' E E' r
    obtain ⟨c, hc, c', hc', e⟩ := E.w2
    obtain ⟨d, hd, d', hd', e'⟩ := r c hc c' hc'
    rw [e] at e'
    refine e'.trans ?_
    exact_mod_cast E'.h1 d hd d' hd'
  have a1 := le_antisymm (L1 E' E r1') (L2 E E' r2)
  have a2 := le_antisymm (L1 E E' r1) (L2 E' E r2')
  constructor
  · have : (h':ℝ) ^ 2 = n * w ^ 2 := by rw [a1, mul_pow, sq √(n:ℝ), hq]
    exact_mod_cast this
  · have : (h:ℝ) ^ 2 = n * w' ^ 2 := by rw [a2, mul_pow, sq √(n:ℝ), hq]
    exact_mod_cast this
/-! ## Self-tiling sets of every large order -/

theorem Move.mem_image (m : Move) (S : Set (ℤ × ℤ)) (i j : ℤ) : (i, j) ∈ m.act '' S ↔
    ((if m.sx then m.a - i else i - m.a), (if m.sy then m.b - j else j - m.b)) ∈ S := by
  constructor
  · rintro ⟨⟨p, q⟩, h, he⟩
    simp only [Move.act, Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    convert h using 2 <;> split_ifs <;> ring
  · intro h
    refine ⟨_, h, ?_⟩
    simp only [Move.act]
    ext <;> simp only <;> split_ifs <;> ring

def Move.shift (m : Move) (p q : ℤ) : Move := ⟨m.sx, m.sy, m.a + p, m.b + q⟩

theorem Move.mem_shift (m : Move) (p q : ℤ) (S : Set (ℤ × ℤ)) (i j : ℤ) :
    (i, j) ∈ (m.shift p q).act '' S ↔ (i - p, j - q) ∈ m.act '' S := by
  rw [Move.mem_image, Move.mem_image]
  obtain ⟨sx, sy, a, b⟩ := m
  cases sx <;> cases sy <;> simp only [Move.shift, Bool.false_eq_true, ite_false, ite_true] <;>
    constructor <;> intro h <;> convert h using 2 <;> ring

/-- Two-level principle. The pieces are sorted into groups; group `g` tiles a rectangle with `m g` columns
and `n` rows; every piece is cut into vertical bars, one bar of length `m g` for each group `g`. -/
theorem two_level (hn : 0 < n) {ι γ : Type*} (S : ι → Set (ℤ × ℤ)) (grp : ι → γ) (m : γ → ℤ) (μ : ι → Move)
    (h1 : ∀ g X Y, (∃ i, grp i = g ∧ (X, Y) ∈ (μ i).act '' S i) ↔ 0 ≤ X ∧ X < m g ∧ 0 ≤ Y ∧ Y < n)
    (h1' : ∀ i i' X Y, grp i = grp i' → (X, Y) ∈ (μ i).act '' S i → (X, Y) ∈ (μ i').act '' S i' → i = i')
    (Q : Set (ℤ × ℤ)) (col base : γ → ℤ)
    (h2 : ∀ i j, (i, j) ∈ Q ↔ ∃ g, i = col g ∧ base g ≤ j ∧ j < base g + m g)
    (h2' : ∀ g g' j, col g = col g' → base g ≤ j → j < base g + m g → base g' ≤ j → j < base g' + m g' →
      g = g') : GTiled (dil n Q) S := by
  have hn' : (0:ℤ) < n := by exact_mod_cast hn
  refine ⟨fun i => (μ i).shift (base (grp i)) (n * col (grp i)), ?_, fun i i' hii => ?_⟩
  · ext ⟨X, Y⟩
    simp only [mem_iUnion, Move.mem_shift]
    constructor
    · rintro ⟨i, hi⟩
      obtain ⟨a1, a2, a3, a4⟩ := (h1 (grp i) _ _).1 ⟨i, rfl, hi⟩
      exact ⟨col (grp i), (h2 _ _).2 ⟨grp i, rfl, by linarith, by linarith⟩, by linarith, by linarith⟩
    · rintro ⟨c, hc, a1, a2⟩
      obtain ⟨g, rfl, b1, b2⟩ := (h2 _ _).1 hc
      simp only at a1 a2 b1 b2
      obtain ⟨i, rfl, hi⟩ := (h1 g (X - base g) (Y - n * col g)).2
        ⟨by linarith, by linarith, by linarith, by linarith⟩
      exact ⟨i, hi⟩
  · change Disjoint _ _
    rw [disjoint_left]
    rintro ⟨X, Y⟩ h h'
    rw [Move.mem_shift] at h h'
    obtain ⟨a1, a2, a3, a4⟩ := (h1 (grp i) _ _).1 ⟨i, rfl, h⟩
    obtain ⟨b1, b2, b3, b4⟩ := (h1 (grp i') _ _).1 ⟨i', rfl, h'⟩
    have hc : col (grp i) = col (grp i') := by
      apply le_antisymm
      · by_contra hh; push Not at hh
        have : (n:ℤ) * (col (grp i') + 1) ≤ n * col (grp i) := mul_le_mul_of_nonneg_left (by omega) hn'.le
        linarith
      · by_contra hh; push Not at hh
        have : (n:ℤ) * (col (grp i) + 1) ≤ n * col (grp i') := mul_le_mul_of_nonneg_left (by omega) hn'.le
        linarith
    have hg := h2' (grp i) (grp i') X hc (by linarith) (by linarith) (by linarith) (by linarith)
    rw [← hg] at h'
    exact hii (h1' i i' _ _ hg h h')

/-- Two columns: `n - t` cells, and next to it `t` cells starting at height `u`. -/
def JS (n t u : ℤ) : Set (ℤ × ℤ) :=
  {c | (c.1 = 0 ∧ 0 ≤ c.2 ∧ c.2 < n - t) ∨ (c.1 = 1 ∧ u ≤ c.2 ∧ c.2 < u + t)}
/-- Three columns with a common end: `t`, `n - t - u` and `u` cells. -/
def TS (n t u : ℤ) : Set (ℤ × ℤ) :=
  {c | (c.1 = 0 ∧ 0 ≤ c.2 ∧ c.2 < t) ∨ (c.1 = 1 ∧ 0 ≤ c.2 ∧ c.2 < n - t - u) ∨ (c.1 = 2 ∧ 0 ≤ c.2 ∧ c.2 < u)}

theorem mem_JS (n t u i j : ℤ) : (i, j) ∈ JS n t u ↔
  (i = 0 ∧ 0 ≤ j ∧ j < n - t) ∨ (i = 1 ∧ u ≤ j ∧ j < u + t) := Iff.rfl
theorem mem_TS (n t u i j : ℤ) : (i, j) ∈ TS n t u ↔
  (i = 0 ∧ 0 ≤ j ∧ j < t) ∨ (i = 1 ∧ 0 ≤ j ∧ j < n - t - u) ∨ (i = 2 ∧ 0 ≤ j ∧ j < u) := Iff.rfl

theorem box_finite (n t u : ℤ) (S : Set (ℤ × ℤ)) (h : ∀ i j, (i, j) ∈ S → 0 ≤ i ∧ i ≤ 2 ∧ -(|n| + |t| + |u|) ≤ j ∧
    j ≤ |n| + |t| + |u|) : S.Finite :=
  ((Set.finite_Icc (0:ℤ) 2).prod (Set.finite_Icc (-(|n| + |t| + |u|)) (|n| + |t| + |u|))).subset
    fun ⟨i, j⟩ hc => ⟨⟨(h i j hc).1, (h i j hc).2.1⟩, (h i j hc).2.2⟩

theorem JS_finite (n t u : ℤ) : (JS n t u).Finite := by
  refine box_finite n t u _ fun i j h => ?_
  rw [mem_JS] at h
  have := le_abs_self n; have := neg_abs_le n; have := le_abs_self t; have := neg_abs_le t
  have := le_abs_self u; have := neg_abs_le u
  omega
theorem TS_finite (n t u : ℤ) : (TS n t u).Finite := by
  refine box_finite n t u _ fun i j h => ?_
  rw [mem_TS] at h
  have := le_abs_self n; have := neg_abs_le n; have := le_abs_self t; have := neg_abs_le t
  have := le_abs_self u; have := neg_abs_le u
  omega

theorem col_chain {S : Set (ℤ × ℤ)} {i lo hi : ℤ} (h : ∀ j, lo ≤ j → j < hi → (i, j) ∈ S) {j k : ℤ}
    (hj : lo ≤ j) (hj' : j < hi) (hk : lo ≤ k) (hk' : k < hi) :
    Relation.ReflTransGen (fun x y => x ∈ S ∧ y ∈ S ∧ Adj x y) (i, j) (i, k) := by
  have up : ∀ (d : ℕ) (j : ℤ), lo ≤ j → j + d < hi →
      Relation.ReflTransGen (fun x y => x ∈ S ∧ y ∈ S ∧ Adj x y) (i, j) (i, j + d) ∧
      Relation.ReflTransGen (fun x y => x ∈ S ∧ y ∈ S ∧ Adj x y) (i, j + d) (i, j) := by
    intro d
    induction d with
    | zero => intro j _ _; simp only [Nat.cast_zero, add_zero]; exact ⟨.refl, .refl⟩
    | succ d ih =>
      intro j h1 h2
      push_cast at h2 ⊢
      obtain ⟨a, b⟩ := ih j h1 (by omega)
      have m1 := h (j + d) (by omega) (by omega)
      have m2 := h (j + (d + 1)) (by omega) (by omega)
      exact ⟨a.tail ⟨m1, m2, Or.inl ⟨rfl, Or.inl (by simp only; ring)⟩⟩,
        Relation.ReflTransGen.head ⟨m2, m1, Or.inl ⟨rfl, Or.inr (by simp only; ring)⟩⟩ b⟩
  rcases le_total j k with hh | hh
  · have := (up (k - j).toNat j hj (by omega)).1
    rwa [Int.toNat_of_nonneg (by omega), add_sub_cancel] at this
  · have := (up (j - k).toNat k hk (by omega)).2
    rwa [Int.toNat_of_nonneg (by omega), add_sub_cancel] at this

theorem conn_hub {S : Set (ℤ × ℤ)} (h : ℤ × ℤ)
    (h1 : ∀ c ∈ S, Relation.ReflTransGen (fun x y => x ∈ S ∧ y ∈ S ∧ Adj x y) c h ∧
      Relation.ReflTransGen (fun x y => x ∈ S ∧ y ∈ S ∧ Adj x y) h c) : EdgeConn S :=
  fun c hc d hd => (h1 c hc).1.trans (h1 d hd).2

theorem JS_conn {n t u : ℤ} (ht : 0 < t) (hu : 0 ≤ u) (h : u < n - t) : EdgeConn (JS n t u) := by
  have c0 : ∀ j, 0 ≤ j → j < n - t → ((0:ℤ), j) ∈ JS n t u := fun j a b => (mem_JS ..).2 (Or.inl ⟨rfl, a, b⟩)
  have c1 : ∀ j, u ≤ j → j < u + t → ((1:ℤ), j) ∈ JS n t u := fun j a b => (mem_JS ..).2 (Or.inr ⟨rfl, a, b⟩)
  have m0 := c0 u hu h
  have m1 := c1 u le_rfl (by omega)
  refine conn_hub (0, u) ?_
  rintro ⟨i, j⟩ hc
  rcases (mem_JS ..).1 hc with ⟨rfl, a, b⟩ | ⟨rfl, a, b⟩
  · exact ⟨col_chain c0 a b hu h, col_chain c0 hu h a b⟩
  · exact ⟨(col_chain c1 a b le_rfl (by omega)).tail ⟨m1, m0, Or.inr ⟨rfl, Or.inr rfl⟩⟩,
      Relation.ReflTransGen.head ⟨m0, m1, Or.inr ⟨rfl, Or.inl rfl⟩⟩ (col_chain c1 le_rfl (by omega) a b)⟩

theorem TS_conn {n t u : ℤ} (ht : 0 < t) (hu : 0 < u) (h : t + u < n) : EdgeConn (TS n t u) := by
  have c0 : ∀ j, 0 ≤ j → j < t → ((0:ℤ), j) ∈ TS n t u := fun j a b => (mem_TS ..).2 (Or.inl ⟨rfl, a, b⟩)
  have c1 : ∀ j, 0 ≤ j → j < n - t - u → ((1:ℤ), j) ∈ TS n t u := fun j a b =>
    (mem_TS ..).2 (Or.inr (Or.inl ⟨rfl, a, b⟩))
  have c2 : ∀ j, 0 ≤ j → j < u → ((2:ℤ), j) ∈ TS n t u := fun j a b =>
    (mem_TS ..).2 (Or.inr (Or.inr ⟨rfl, a, b⟩))
  have m0 := c0 0 le_rfl ht
  have m1 := c1 0 le_rfl (by omega)
  have m2 := c2 0 le_rfl hu
  refine conn_hub (1, 0) ?_
  rintro ⟨i, j⟩ hc
  rcases (mem_TS ..).1 hc with ⟨rfl, a, b⟩ | ⟨rfl, a, b⟩ | ⟨rfl, a, b⟩
  · exact ⟨(col_chain c0 a b le_rfl ht).tail ⟨m0, m1, Or.inr ⟨rfl, Or.inl rfl⟩⟩,
      Relation.ReflTransGen.head ⟨m1, m0, Or.inr ⟨rfl, Or.inr rfl⟩⟩ (col_chain c0 le_rfl ht a b)⟩
  · exact ⟨col_chain c1 a b le_rfl (by omega), col_chain c1 le_rfl (by omega) a b⟩
  · exact ⟨(col_chain c2 a b le_rfl hu).tail ⟨m2, m1, Or.inr ⟨rfl, Or.inr rfl⟩⟩,
      Relation.ReflTransGen.head ⟨m1, m2, Or.inr ⟨rfl, Or.inl rfl⟩⟩ (col_chain c2 le_rfl hu a b)⟩

/-! ### Different parameters give different shapes -/

theorem JT_ne {n t u t' u' : ℤ} (ht : 0 < t') (hu : 0 < u') (h : t' + u' < n) (m : Move) :
    TS n t' u' ≠ m.act '' JS n t u := by
  intro he
  have H : ∀ i j, (i, j) ∈ TS n t' u' ↔ (i, j) ∈ m.act '' JS n t u := fun i j => by rw [he]
  simp only [Move.mem_image, mem_TS, mem_JS] at H
  have h0 := H 0 0
  have h1 := H 1 0
  have h2 := H 2 0
  split_ifs at h0 h1 h2 <;> grind

theorem TJ_ne {n t u t' u' : ℤ} (ht : 0 < t') (hu : 0 < u') (h : t' + u' < n) (m : Move) :
    JS n t u ≠ m.act '' TS n t' u' := by
  intro he
  have H : ∀ c ∈ TS n t' u', m.act c ∈ JS n t u := fun c hc => by rw [he]; exact mem_image_of_mem _ hc
  have h0 := H (0, 0) ((mem_TS ..).2 (by omega))
  have h1 := H (1, 0) ((mem_TS ..).2 (by omega))
  have h2 := H (2, 0) ((mem_TS ..).2 (by omega))
  simp only [Move.act, mem_JS] at h0 h1 h2
  split_ifs at h0 h1 h2 <;> omega

theorem JJ_eq {n t u t' u' : ℤ} (ht2 : 2 * t < n) (ht' : 0 < t') (ht2' : 2 * t' < n)
    (m : Move) (he : JS n t' u' = m.act '' JS n t u) : t = t' ∧ (u = u' ∨ u + u' = n - 2 * t) := by
  have H : ∀ i j, (i, j) ∈ JS n t' u' ↔ (i, j) ∈ m.act '' JS n t u := fun i j => by rw [he]
  simp only [Move.mem_image, mem_JS] at H
  obtain ⟨sx, sy, a, b⟩ := m
  have ha : (sx = false ∧ a = 0) ∨ (sx = true ∧ a = 1) := by
    have h0 := (H 0 0).1 (by grind)
    have h1 := (H 1 u').1 (by grind)
    cases sx <;> simp only [Bool.false_eq_true, ite_false, ite_true] at h0 h1
    · left; refine ⟨rfl, ?_⟩; split_ifs at h0 h1 <;> grind
    · right; refine ⟨rfl, ?_⟩; split_ifs at h0 h1 <;> grind
  have a1 := (H 0 0).1 (by grind)
  have a2 := mt (H 0 (-1)).2 (by grind)
  have a3 := (H 0 (n - t' - 1)).1 (by grind)
  have a4 := mt (H 0 (n - t')).2 (by grind)
  have b1 := (H 1 u').1 (by grind)
  have b2 := mt (H 1 (u' - 1)).2 (by grind)
  have b3 := (H 1 (u' + t' - 1)).1 (by grind)
  have b4 := mt (H 1 (u' + t')).2 (by grind)
  rcases ha with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> cases sy <;>
    norm_num at a1 a2 a3 a4 b1 b2 b3 b4 <;> grind

theorem TT_eq {n t u t' u' : ℤ} (ht' : 0 < t') (hu' : 0 < u')
    (m : Move) (he : TS n t' u' = m.act '' TS n t u) :
    (t = t' ∧ u = u') ∨ (t = u' ∧ u = t') := by
  have H : ∀ i j, (i, j) ∈ TS n t' u' ↔ (i, j) ∈ m.act '' TS n t u := fun i j => by rw [he]
  simp only [Move.mem_image, mem_TS] at H
  obtain ⟨sx, sy, a, b⟩ := m
  have ha : (sx = false ∧ a = 0) ∨ (sx = true ∧ a = 2) := by
    have h0 := (H 0 0).1 (by grind)
    have h1 := (H 2 0).1 (by grind)
    cases sx <;> simp only [Bool.false_eq_true, ite_false, ite_true] at h0 h1
    · left; refine ⟨rfl, ?_⟩; split_ifs at h0 h1 <;> grind
    · right; refine ⟨rfl, ?_⟩; split_ifs at h0 h1 <;> grind
  have a1 := (H 0 0).1 (by grind)
  have a2 := mt (H 0 (-1)).2 (by grind)
  have a3 := (H 0 (t' - 1)).1 (by grind)
  have a4 := mt (H 0 t').2 (by grind)
  have b1 := (H 2 0).1 (by grind)
  have b2 := mt (H 2 (-1)).2 (by grind)
  have b3 := (H 2 (u' - 1)).1 (by grind)
  have b4 := mt (H 2 u').2 (by grind)
  rcases ha with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> cases sy <;>
    norm_num at a1 a2 a3 a4 b1 b2 b3 b4 <;> grind

/-! ### Explicit certificates: pieces as lists of cells, tilings as lists of moves -/

section Explicit

instance : DecidableRel Adj := fun c d => by unfold Adj; infer_instance

/-- Checks that no number is repeated, with a bit mask. -/
def noRep : List ℕ → ℕ → Bool
  | [], _ => true
  | c :: l, m => !(m.testBit c) && noRep l (m ||| (1 <<< c))

theorem noRep_nodup : ∀ (l : List ℕ) (m : ℕ), noRep l m = true → l.Nodup ∧ ∀ c ∈ l, m.testBit c = false
  | [], _, _ => ⟨List.nodup_nil, by simp⟩
  | c :: l, m, h => by
    simp only [noRep, Bool.and_eq_true, Bool.not_eq_true'] at h
    obtain ⟨h1, h2⟩ := noRep_nodup l _ h.2
    refine ⟨List.nodup_cons.2 ⟨fun hc => ?_, h1⟩, fun d hd => ?_⟩
    · have := h2 c hc
      simp [Nat.testBit_or, Nat.testBit_shiftLeft] at this
    · rcases List.mem_cons.1 hd with rfl | hd
      · exact h.1
      · have := h2 d hd
        simp only [Nat.testBit_or, Bool.or_eq_false_iff] at this
        exact this.1

theorem Adj.symm {c d : ℤ × ℤ} (h : Adj c d) : Adj d c := by
  rcases h with ⟨h, h' | h'⟩ | ⟨h, h' | h'⟩
  · exact Or.inl ⟨h.symm, Or.inr h'⟩
  · exact Or.inl ⟨h.symm, Or.inl h'⟩
  · exact Or.inr ⟨h.symm, Or.inr h'⟩
  · exact Or.inr ⟨h.symm, Or.inl h'⟩


/-- cells of the enlarged piece, as a list -/
def dilL (n : ℕ) (l : List (ℤ × ℤ)) : List (ℤ × ℤ) :=
  l.flatMap fun c => (List.range n).map fun t : ℕ => (c.2, (n:ℤ) * c.1 + t)

theorem mem_dilL (l : List (ℤ × ℤ)) (c : ℤ × ℤ) : c ∈ dilL n l ↔ c ∈ dil n {c | c ∈ l} := by
  obtain ⟨x, y⟩ := c
  simp only [dilL, List.mem_flatMap, List.mem_map, List.mem_range, Prod.mk.injEq, dil, mem_ofPred_eq]
  constructor
  · rintro ⟨⟨i, j⟩, h, t, ht, rfl, rfl⟩
    exact ⟨i, h, by simp only; omega, by simp only; omega⟩
  · rintro ⟨i, h, h1, h2⟩
    exact ⟨(i, x), h, (y - n * i).toNat, by omega, rfl, by simp only; omega⟩

theorem length_dilL (n : ℕ) (l : List (ℤ × ℤ)) : (dilL n l).length = n * l.length := by
  induction l with
  | nil => simp [dilL]
  | cons c l ih =>
    simp only [dilL, List.flatMap_cons, List.length_append, List.length_map, List.length_range, List.length_cons] at ih ⊢
    rw [ih]; ring

/-- a number attached to a cell -/
def num (c : ℤ × ℤ) : ℕ := c.1.toNat * 256 + c.2.toNat

/-- the cells `l` as bits of a number -/
def maskL : List (ℤ × ℤ) → ℕ
  | [] => 0
  | c :: l => (1 <<< num c) ||| maskL l

theorem maskL_spec (l : List (ℤ × ℤ)) (k : ℕ) : (maskL l).testBit k = true ↔ ∃ c ∈ l, num c = k := by
  induction l with
  | nil => simp [maskL]
  | cons c l ih =>
    simp only [maskL, Nat.testBit_or, Bool.or_eq_true, ih, List.mem_cons, exists_eq_or_imp, Nat.one_shiftLeft,
      Nat.testBit_two_pow, decide_eq_true_eq]

/-- both coordinates are `≥ 0`, the second one is `< 256` -/
def okC : ℤ × ℤ → Bool
  | (.ofNat _, .ofNat y) => Nat.blt y 256
  | _ => false

/-- quick test for membership in `dilL`; `K` holds the cells of the piece as bits -/
def inDil (n K : ℕ) : ℤ × ℤ → Bool
  | (.ofNat x, .ofNat y) => Nat.blt x 256 && K.testBit (y / n * 256 + x)
  | _ => false

theorem inDil_spec (hn : 0 < n) {l : List (ℤ × ℤ)} (hl : ∀ c ∈ l, okC c = true) {c : ℤ × ℤ}
    (h : inDil n (maskL l) c = true) : c ∈ dilL n l := by
  match c, h with
  | (.ofNat x, .ofNat y), h =>
    simp only [inDil, Bool.and_eq_true, Nat.blt_eq, maskL_spec] at h
    obtain ⟨hx, d, hd, h1⟩ := h
    have hok := hl d hd
    match d, hok with
    | (.ofNat i, .ofNat j), hok =>
      simp only [okC, Nat.blt_eq] at hok
      simp only [num, Int.ofNat_eq_natCast, Int.toNat_natCast] at h1
      have h2 : i = y / n ∧ j = x := by omega
      obtain ⟨rfl, rfl⟩ := h2
      refine (mem_dilL l _).2 ⟨((y / n : ℕ) : ℤ), hd, ?_, ?_⟩
      · have := Nat.mul_div_le y n
        simp only [Int.ofNat_eq_natCast]; exact_mod_cast this
      · have := Nat.lt_mul_div_succ y hn
        simp only [Int.ofNat_eq_natCast]
        have h3 : n * (y / n + 1) = n * (y / n) + n := by ring
        rw [h3] at this; exact_mod_cast this

/-- the cells of all moved pieces, one after the other -/
def putL (n : ℕ) (P : ℕ → List (ℤ × ℤ)) (M : ℕ → Move) : List (ℤ × ℤ) :=
  (List.range n).flatMap fun i => (P i).map (M i).act

/-- every cell is glued to an earlier one -/
def growB : List (ℤ × ℤ) → List (ℤ × ℤ) → Bool
  | _, [] => true
  | d, c :: l => d.any (fun e => decide (Adj e c)) && growB (c :: d) l

theorem growB_conn {S : Set (ℤ × ℤ)} (h : ℤ × ℤ) : ∀ (l d : List (ℤ × ℤ)), growB d l = true →
    (∀ c ∈ l, c ∈ S) → (∀ c ∈ d, c ∈ S ∧ Relation.ReflTransGen (fun x y => x ∈ S ∧ y ∈ S ∧ Adj x y) c h ∧
      Relation.ReflTransGen (fun x y => x ∈ S ∧ y ∈ S ∧ Adj x y) h c) →
    ∀ c ∈ l, Relation.ReflTransGen (fun x y => x ∈ S ∧ y ∈ S ∧ Adj x y) c h ∧
      Relation.ReflTransGen (fun x y => x ∈ S ∧ y ∈ S ∧ Adj x y) h c
  | [], _, _, _, _ => by simp
  | c :: l, d, hg, hl, hd => by
    simp only [growB, Bool.and_eq_true, List.any_eq_true, decide_eq_true_eq] at hg
    obtain ⟨⟨e, he, ha⟩, hg⟩ := hg
    obtain ⟨e1, e2, e3⟩ := hd e he
    have hc : c ∈ S := hl c (by simp)
    have key : Relation.ReflTransGen (fun x y => x ∈ S ∧ y ∈ S ∧ Adj x y) c h ∧
        Relation.ReflTransGen (fun x y => x ∈ S ∧ y ∈ S ∧ Adj x y) h c :=
      ⟨Relation.ReflTransGen.head ⟨hc, e1, ha.symm⟩ e2, e3.tail ⟨e1, hc, ha⟩⟩
    intro x hx
    rcases List.mem_cons.1 hx with rfl | hx
    · exact key
    · refine growB_conn h l (c :: d) hg (fun y hy => hl y (List.mem_cons_of_mem _ hy)) ?_ x hx
      intro y hy
      rcases List.mem_cons.1 hy with rfl | hy
      · exact ⟨hc, key⟩
      · exact hd y hy

/-- No grid move carries the cells `l` onto the cells `l'`; the bits of `K` mark (at least) the cells of `l'`. -/
def apartB (l l' : List (ℤ × ℤ)) (K : ℕ) : Bool :=
  match l with
  | [] => false
  | c :: _ => l'.all fun d => [false, true].all fun sx => [false, true].all fun sy =>
      l.any fun e => !(K.testBit (num
        ((⟨sx, sy, if sx then d.1 + c.1 else d.1 - c.1, if sy then d.2 + c.2 else d.2 - c.2⟩ : Move).act e)))

theorem apartB_spec {l l' : List (ℤ × ℤ)} {K : ℕ} (hK : ∀ c ∈ l', K.testBit (num c) = true)
    (h : apartB l l' K = true) (m : Move) : ({c | c ∈ l'} : Set (ℤ × ℤ)) ≠ m.act '' {c | c ∈ l} := by
  intro he
  have hm : ∀ e ∈ l, m.act e ∈ l' := fun e hh => by
    have : m.act e ∈ ({c | c ∈ l'} : Set (ℤ × ℤ)) := by rw [he]; exact mem_image_of_mem _ hh
    exact this
  cases l with
  | nil => simp [apartB] at h
  | cons c l =>
    simp only [apartB, List.all_eq_true] at h
    have h1 := h _ (hm c (by simp)) m.sx (by cases m.sx <;> simp) m.sy (by cases m.sy <;> simp)
    have e : (⟨m.sx, m.sy, if m.sx then (m.act c).1 + c.1 else (m.act c).1 - c.1,
        if m.sy then (m.act c).2 + c.2 else (m.act c).2 - c.2⟩ : Move) = m := by
      obtain ⟨sx, sy, a, b⟩ := m
      cases sx <;> cases sy <;> simp [Move.act]
    rw [e, List.any_eq_true] at h1
    obtain ⟨x, hx, h2⟩ := h1
    rw [hK _ (hm x hx)] at h2
    simp at h2

/-- the cells `l` have the exact extents `x0..x1` and `y0..y1` -/
def boxB (l : List (ℤ × ℤ)) (b : ℤ × ℤ × ℤ × ℤ) : Bool :=
  l.all (fun c => decide (b.1 ≤ c.1) && decide (c.1 ≤ b.2.1) && decide (b.2.2.1 ≤ c.2) && decide (c.2 < b.2.2.2)) &&
  l.any (fun c => decide (c.1 = b.1)) && l.any (fun c => decide (c.1 = b.2.1)) &&
  l.any (fun c => decide (c.2 = b.2.2.1)) && l.any fun c => decide (c.2 = b.2.2.2 - 1)

theorem boxB_spec {l : List (ℤ × ℤ)} {b : ℤ × ℤ × ℤ × ℤ} (h : boxB l b = true) :
    Ext {c | c ∈ l} (b.2.1 + 1 - b.1) (b.2.2.2 - b.2.2.1) := by
  simp only [boxB, Bool.and_eq_true, List.all_eq_true, List.any_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨h0, c1, m1, e1⟩, c2, m2, e2⟩, c3, m3, e3⟩, c4, m4, e4⟩ := h
  refine ⟨fun c hc d hd => ?_, ⟨c1, m1, c2, m2, by omega⟩, fun c hc d hd => ?_, ⟨c3, m3, c4, m4, by omega⟩⟩
  · have := h0 c hc; have := h0 d hd; omega
  · have := h0 c hc; have := h0 d hd; omega

/-- different width or different height -/
def sizeB (b b' : ℤ × ℤ × ℤ × ℤ) : Bool :=
  !(decide (b.2.1 + 1 - b.1 = b'.2.1 + 1 - b'.1) && decide (b.2.2.2 - b.2.2.1 = b'.2.2.2 - b'.2.2.1))

theorem Ext.move {S : Set (ℤ × ℤ)} {w h w' h' : ℤ} (e : Ext S w h) (m : Move) (e' : Ext (m.act '' S) w' h') :
    w = w' ∧ h = h' := by
  obtain ⟨c1, m1, c2, m2, e2⟩ := e.w2
  obtain ⟨c3, m3, c4, m4, e4⟩ := e.h2
  obtain ⟨_, ⟨d1, n1, rfl⟩, _, ⟨d2, n2, rfl⟩, f2⟩ := e'.w2
  obtain ⟨_, ⟨d3, n3, rfl⟩, _, ⟨d4, n4, rfl⟩, f4⟩ := e'.h2
  have a1 := e.w1 d1 n1 d2 n2
  have a2 := e.w1 d2 n2 d1 n1
  have a3 := e.h1 d3 n3 d4 n4
  have a4 := e.h1 d4 n4 d3 n3
  have b1 := e'.w1 _ (mem_image_of_mem m.act m1) _ (mem_image_of_mem m.act m2)
  have b2 := e'.w1 _ (mem_image_of_mem m.act m2) _ (mem_image_of_mem m.act m1)
  have b3 := e'.h1 _ (mem_image_of_mem m.act m3) _ (mem_image_of_mem m.act m4)
  have b4 := e'.h1 _ (mem_image_of_mem m.act m4) _ (mem_image_of_mem m.act m3)
  simp only [Move.act] at b1 b2 b3 b4 f2 f4
  constructor
  · cases hs : m.sx <;> simp only [hs, Bool.false_eq_true, ite_false, ite_true] at b1 b2 f2 <;> omega
  · cases hs : m.sy <;> simp only [hs, Bool.false_eq_true, ite_false, ite_true] at b3 b4 f4 <;> omega

/-- two pieces that could be exchanged by a quarter turn -/
def turnB (n : ℕ) (b b' : ℤ × ℤ × ℤ × ℤ) : Bool :=
  decide ((b'.2.2.2 - b'.2.2.1) ^ 2 = n * (b.2.1 + 1 - b.1) ^ 2) && decide ((b.2.2.2 - b.2.2.1) ^ 2 = n * (b'.2.1 + 1 - b'.1) ^ 2)

/-- The finite check: `P i` are the pieces, `M q i` moves piece `i` to its place in the enlarged piece `q`,
the number `K q` marks the cells of `P q` by its bits, `E q` holds the extents of `P q`. -/
def exCheck (n : ℕ) (P : ℕ → List (ℤ × ℤ)) (M : ℕ → ℕ → Move) (K : ℕ → ℕ)
    (E : ℕ → ℤ × ℤ × ℤ × ℤ) : Bool :=
  (List.range n).all (fun q => boxB (P q) (E q)) &&
  (List.range n).all (fun q => Nat.beq (maskL (P q)) (K q) && (P q).all okC) &&
  (List.range n).all (fun q =>
    match P q with
    | [] => false
    | c :: l => growB [c] l) &&
  (List.range n).all (fun q => noRep ((putL n P (M q)).map num) 0 && (putL n P (M q)).all (inDil n (K q)) &&
    Nat.beq (putL n P (M q)).length (n * (P q).length)) &&
  (List.range n).all fun q => (List.range n).all fun q' => Nat.beq q q' ||
    (sizeB (E q) (E q') || apartB (P q) (P q') (K q')) && !(turnB n (E q) (E q'))

theorem exCheck_perfect (hn : 0 < n) {P : ℕ → List (ℤ × ℤ)} {M : ℕ → ℕ → Move}
    {K : ℕ → ℕ} {E : ℕ → ℤ × ℤ × ℤ × ℤ} (h : exCheck n P M K E = true) : ∃ T : Fin n → Set ℂ, IsPerfectSelfTiling n T := by
  simp only [exCheck, Bool.and_eq_true, List.all_eq_true, List.mem_range, Bool.or_eq_true, Nat.beq_eq] at h
  obtain ⟨⟨⟨⟨hE, hK'⟩, h1⟩, h2⟩, h3⟩ := h
  have hK : ∀ q < n, ∀ c ∈ P q, (K q).testBit (num c) = true := fun q hq c hc => by
    rw [← (hK' q hq).1, maskL_spec]; exact ⟨c, hc, rfl⟩
  let S : Fin n → Set (ℤ × ℤ) := fun q => {c | c ∈ P q}
  have hfin : ∀ q, (S q).Finite := fun q => (P q).finite_toSet
  have hne : ∀ q, (S q).Nonempty ∧ EdgeConn (S q) := by
    intro q
    have := h1 q q.2
    split at this
    · simp at this
    · next c l e =>
      have hS : ∀ x, x ∈ S q ↔ x = c ∨ x ∈ l := fun x => by
        change x ∈ P q ↔ _
        rw [e, List.mem_cons]
      have hc : c ∈ S q := (hS c).2 (Or.inl rfl)
      refine ⟨⟨c, hc⟩, conn_hub c fun x hx => ?_⟩
      rcases (hS x).1 hx with rfl | hx
      · exact ⟨.refl, .refl⟩
      · refine growB_conn c l [c] this (fun y hy => (hS y).2 (Or.inr hy)) ?_ x hx
        intro y hy
        obtain rfl : y = c := by simpa using hy
        exact ⟨hc, .refl, .refl⟩
  have hT : ∀ q : Fin n, GTiled (dil n (S q)) S := by
    intro q
    obtain ⟨⟨a1, a2⟩, a3⟩ := h2 q q.2
    replace a1 := (noRep_nodup _ _ a1).1.of_map
    have a5 : (putL n P (M q)).Perm (dilL n (P q)) :=
      (List.subperm_of_subset a1 fun c hc => inDil_spec hn (hK' q q.2).2 (by rw [(hK' q q.2).1]; exact a2 c hc)).perm_of_length_le (by rw [length_dilL, a3])
    refine ⟨fun i => M q i, ?_, fun i j hij => ?_⟩
    · ext c
      rw [← mem_dilL]
      have : c ∈ putL n P (M q) ↔ c ∈ dilL n (P q) := a5.mem_iff
      rw [← this]
      simp only [putL, List.mem_flatMap, List.mem_range, List.mem_map, mem_iUnion, mem_image, S, mem_ofPred_eq]
      constructor
      · rintro ⟨i, d, hd, e⟩; exact ⟨i, i.2, d, hd, e⟩
      · rintro ⟨i, hi, d, hd, e⟩; exact ⟨⟨i, hi⟩, d, hd, e⟩
    · have a4 := (List.nodup_flatMap.1 a1).2
      change Disjoint _ _
      rw [disjoint_left]
      rintro _ ⟨c, hc, rfl⟩ ⟨d, hd, e⟩
      have key : ∀ i j : ℕ, i < j → j < n → ∀ x ∈ P i, ∀ y ∈ P j, (M q i).act x ≠ (M q j).act y := by
        intro i j h4 h5 x hx y hy he
        have h6 := List.pairwise_iff_getElem.1 a4 i j (by simp; omega) (by simpa using h5) h4
        simp only [List.getElem_range] at h6
        exact h6 (List.mem_map_of_mem hx) (by rw [he]; exact List.mem_map_of_mem hy)
      rcases Nat.lt_or_gt_of_ne (fun h => hij (Fin.ext h)) with h4 | h4
      · exact key i j h4 j.2 c hc d hd e.symm
      · exact key j i h4 i.2 d hd c hc e
  refine ⟨fun q => region n (S q), perfect_of ?_ ?_ (fun q => (hT q).toTiled hn) ?_⟩
  · exact fun q => region_piece hn (hfin q) (hne q).1 (hne q).2
  · exact fun q => region_frontier hn (hfin q)
  · intro i j hij g hg
    have ne : ∀ i j : Fin n, i ≠ j → _ := fun i j hij => (h3 i i.2 j j.2).resolve_left fun h => hij (Fin.ext h)
    have ap : ∀ i j : Fin n, i ≠ j → ∀ m : Move, S j ≠ m.act '' S i := fun i j hij m hm => by
      rcases (ne i j hij).1 with h | h
      · have := (boxB_spec (hE i i.2)).move m (w' := (E j).2.1 + 1 - (E j).1) (h' := (E j).2.2.2 - (E j).2.2.1)
          (by change Ext (m.act '' S i) _ _; rw [← hm]; exact boxB_spec (hE j j.2))
        simp [sizeB, this.1, this.2] at h
      · exact apartB_spec (hK j j.2) h m hm
    rcases rigid' hn (hfin i) (hfin j) (boxB_spec (hE i i.2)) (boxB_spec (hE j j.2)) g hg with ⟨m, hm⟩ | ⟨m, hm⟩ | ⟨h4, h5⟩
    · exact ap i j hij m hm
    · exact ap j i hij.symm m hm
    · have h6 := (ne i j hij).2
      simp only [turnB, h4, h5] at h6
      simp at h6

end Explicit

/-- unpack `m` cells from a number: 6 bits for each coordinate -/
def cellsD (m N : ℕ) : List (ℤ × ℤ) :=
  (List.range m).map fun k => (((N >>> (12 * k)) % 64 : ℕ), ((N >>> (12 * k + 6)) % 64 : ℕ))
/-- unpack move number `i`: two flip bits, 8 bits for `a`, 10 bits for `b + 256` -/
def moveD (N i : ℕ) : Move :=
  let w := N >>> (20 * i)
  ⟨Nat.beq (w % 2) 1, Nat.beq (w / 2 % 2) 1, ((w / 4 % 256 : ℕ) : ℤ), ((w / 1024 % 1024 : ℕ) : ℤ) - 256⟩
/-- unpack the extents of a piece -/
def extD (N : ℕ) : ℤ × ℤ × ℤ × ℤ :=
  ((N % 64 : ℕ), (N / 64 % 64 : ℕ), (N / 4096 % 64 : ℕ), (N / 262144 : ℕ))
/-- the check for packed data: every piece has `m` cells -/
def packCheck (n m : ℕ) (P M K E : List ℕ) : Bool :=
  exCheck n (fun q => cellsD m (P.getD q 0)) (fun q => moveD (M.getD q 0)) (fun q => K.getD q 0) fun q => extD (E.getD q 0)

theorem packCheck_perfect {n m : ℕ} (hn : 0 < n) {P M K E : List ℕ} (h : packCheck n m P M K E = true) :
    ∃ T : Fin n → Set ℂ, IsPerfectSelfTiling n T := exCheck_perfect hn h

/-- order 4: 4 pieces, each made of 16 cells of size `1 × 1/√4`; the lists hold the pieces, the moves, the
cells as bits, and the extents -/
theorem check4 : packCheck 4 16 [0x94a90a84c8ca80c84b88a7cc80b84a78c7cb80a78b7ca78a,
    0x84d80d84c7cd80c84b78d7cc80b84a78c7cb80a78b7ca78a,
    0x90b88c8cb88b80c84b78d7cc80b84a78c7cb80a78b7ca78a,
    0xa0a9ca90c98a90b94a8cb90a88b8ca88a80b84a80a7ca78a]
    [0x540af544524286042850,
    0x540af544524585042850,
    0x43c50438ad4285043860,
    0x42cb94285c4286c428a9]
    [0x3c000000000000000000000000000000000000000000000000000000000000003c00000000000000000000000000000000000000000000000000000000000003fc00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
    0x3c000000000000000000000000000000000000000000000000000000000000003c000000000000000000000000000000000000000000000000000000000000003c000000000000000000000000000000000000000000000000000000000000003c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
    0x4000000000000000000000000000000000000000000000000000000000000005c00000000000000000000000000000000000000000000000000000000000001fc000000000000000000000000000000000000000000000000000000000000003c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
    0x10000000000000000000000000000000000000000000000000000000000000001d00000000000000000000000000000000000000000000000000000000000001ffc00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000]
    [0x99e30a,
    0x89e34a,
    0x95e34a,
    0xa5e30a] = true := by
  decide +kernel
theorem order4 : ∃ T : Fin 4 → Set ℂ, IsPerfectSelfTiling 4 T := packCheck_perfect (by omega) check4

/-- order 5: 5 pieces, each made of 25 cells of size `1 × 1/√5`; the lists hold the pieces, the moves, the
cells as bits, and the extents -/
theorem check5 : packCheck 5 25 [0x9ca98a88d94a84d88c90a80d84c88b8ca7cd80c84b88a78d7cc80b84a78c7cb80a78b7ca78a,
    0x88e84e88d80e84d88c7ce80d84c88b78e7cd80c84b88a78d7cc80b84a78c7cb80a78b7ca78a,
    0xacaa8aa0ba4aa0a9ca98a94a90a84c88b8ca80c84b88a78d7cc80b84a78c7cb80a78b7ca78a,
    0x9cd98d94d98c90d94c8cd90c88d8cc88c8cb84c88b80c84b88a7cc80b84a7cb80a78b7ca78a,
    0xacea8ea4ea0e9ce98e98d94d98c90d94c98b8cd90c94b8cc90b88c8cb88b84b84a80a7ca78a]
    [0x57452478ad58cb34506445050,
    0x57452478ad58cb34a05045050,
    0x468b156456450504506445078,
    0x46850564af450b148c6457866,
    0x47c60578bf464c14a074450ad]
    [0x7c000000000000000000000000000000000000000000000000000000000000007c000000000000000000000000000000000000000000000000000000000000007c0000000000000000000000000000000000000000000000000000000000000ffc00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
    0x7c000000000000000000000000000000000000000000000000000000000000007c000000000000000000000000000000000000000000000000000000000000007c000000000000000000000000000000000000000000000000000000000000007c000000000000000000000000000000000000000000000000000000000000007c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
    0x4000000000000000000000000000000000000000000000000000000000000003c000000000000000000000000000000000000000000000000000000000000107c000000000000000000000000000000000000000000000000000000000000fffc00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
    0xfc000000000000000000000000000000000000000000000000000000000000007f800000000000000000000000000000000000000000000000000000000000000fc000000000000000000000000000000000000000000000000000000000000007c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
    0xfc00000000000000000000000000000000000000000000000000000000000000078000000000000000000000000000000000000000000000000000000000000007c000000000000000000000000000000000000000000000000000000000000007e0000000000000000000000000000000000000000000000000000000000000003c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000]
    [0xa1e34a,
    0x8de38a,
    0xb1e34a,
    0xa1e34a,
    0xb1e38a] = true := by
  decide +kernel
theorem order5 : ∃ T : Fin 5 → Set ℂ, IsPerfectSelfTiling 5 T := packCheck_perfect (by omega) check5

/-- order 6: 6 pieces, each made of 12 cells of size `1 × 1/√6`; the lists hold the pieces, the moves, the
cells as bits, and the extents -/
theorem check6 : packCheck 6 12 [0x94c90c94b90b94a90a8ca88a84a80a7ca78a,
    0x94b90b94a8cb90a88b8ca88a84a80a7ca78a,
    0x8cb84c88b8ca80c84b88a80b84a80a7ca78a,
    0x8cb88b8ca84b88a80b84a7cb80a78b7ca78a,
    0x84d80d7cd78d7cc84a78c7cb80a78b7ca78a,
    0x84c7cd80c84b78d7cc80b78c7cb78b7ca78a]
    [0x57c52478504a8684786048868584bf,
    0x57c5a4785847850594625846a488bd,
    0x57c5a4785847850490b54a0ad59c5a,
    0x5945a4905847860478ad488a558452,
    0x5c4524c0504a850478ad488a558452,
    0x5ac524a8504c050594af584a748850]
    [0x300000000000000000000000000000000000000000000000000000000000000030000000000000000000000000000000000000000000000000000000000000003fc00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
    0x3c000000000000000000000000000000000000000000000000000000000000003fc00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
    0x3000000000000000000000000000000000000000000000000000000000000000f000000000000000000000000000000000000000000000000000000000000000fc00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
    0xfc00000000000000000000000000000000000000000000000000000000000000fc00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
    0x3c000000000000000000000000000000000000000000000000000000000000000c000000000000000000000000000000000000000000000000000000000000000c000000000000000000000000000000000000000000000000000000000000003c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
    0xc000000000000000000000000000000000000000000000000000000000000003c000000000000000000000000000000000000000000000000000000000000003c000000000000000000000000000000000000000000000000000000000000000c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000]
    [0x99e30a,
    0x99e2ca,
    0x91e30a,
    0x91e2ca,
    0x89e34a,
    0x89e34a] = true := by
  decide +kernel
theorem order6 : ∃ T : Fin 6 → Set ℂ, IsPerfectSelfTiling 6 T := packCheck_perfect (by omega) check6

/-- order 7: 7 pieces, each made of 21 cells of size `1 × 1/√7`; the lists hold the pieces, the moves, the
cells as bits, and the extents -/
theorem check7 : packCheck 7 21 [0x90c8cc90b88c8cb90a84c88b8ca80c84b88a7cc80b84a78c7cb80a78b7ca78a,
    0x90b8cb90a80d84c88b8ca7cd80c84b88a78d7cc80b84a78c7cb80a78b7ca78a,
    0x9cb98b94b8cc90b88c8cb90a84c88b8ca80c84b88a80b84a7cb80a78b7ca78a,
    0xacaa8aa0ba4a9cba0a98b9ca94b98a90b94a90a8ca88a84a7cb80a78b7ca78a,
    0x90e8ce88e84e80e7ce78e7cd80c84b88a78d7cc80b84a78c7cb80a78b7ca78a,
    0xacba8bacaa8aa4aa0a9ca98a94a90a88b8ca84b88a80b84a7cb80a78b7ca78a,
    0x9ce98e94e98d90e94d8ce90d94c8cd90c8cc90b8cb90a8ca88a84a80a7ca78a]
    [0x4c4545e0525e05a4a0b94a05c5c45a4a050,
    0x5bcb74a0b94a0b15e0525e0af4bcb14f450,
    0x5bc564a0504a0585e05a5e0b74bcb94bc6c,
    0x5bc564a0504a0584a0c94a06c5c46a4a07c,
    0x4fc54618526185a5c4525c4af4a0b14d850,
    0x5bcd34a0d54a0cd4a0504a0ad5c4b34a060,
    0x5bcb74a0b94a0b14f4644f4c1618c74d864]
    [0x1fc00000000000000000000000000000000000000000000000000000000000001fc00000000000000000000000000000000000000000000000000000000000001fc00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
    0x1c000000000000000000000000000000000000000000000000000000000000003c00000000000000000000000000000000000000000000000000000000000001fc00000000000000000000000000000000000000000000000000000000000001fc00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
    0xf00000000000000000000000000000000000000000000000000000000000000ffc00000000000000000000000000000000000000000000000000000000000001fc00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
    0x1f0c000000000000000000000000000000000000000000000000000000000000fffc00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
    0x1fc000000000000000000000000000000000000000000000000000000000000000c000000000000000000000000000000000000000000000000000000000000001c000000000000000000000000000000000000000000000000000000000000003c000000000000000000000000000000000000000000000000000000000000007c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
    0xc07c000000000000000000000000000000000000000000000000000000000000fffc00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
    0xf8000000000000000000000000000000000000000000000000000000000000007800000000000000000000000000000000000000000000000000000000000000380000000000000000000000000000000000000000000000000000000000000018000000000000000000000000000000000000000000000000000000000000001fc00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000]
    [0x95e30a,
    0x95e34a,
    0xa1e30a,
    0xb1e2ca,
    0x95e38a,
    0xb1e2ca,
    0xa1e38a] = true := by
  decide +kernel
theorem order7 : ∃ T : Fin 7 → Set ℂ, IsPerfectSelfTiling 7 T := packCheck_perfect (by omega) check7

/-- order 8: 8 pieces, each made of 12 cells of size `1 × 1/√8`; the lists hold the pieces, the moves, the
cells as bits, and the extents -/
theorem check8 : packCheck 8 12 [0x78c8cb7cc84c88b8ca80c84b88a80b84a80a,
    0x78c7cc80c84c8cc94a88c8cb90a88b8ca88a,
    0x94a90a8ca88a7cc84a78c7cb80a78b7ca78a,
    0x94a8cb90a88b8ca84b88a80b84a80a7ca78a,
    0x8cb88b8ca84b88a80b84a7cb80a78b7ca78a,
    0x94a90a8ca84b88a80b84a7cb80a78b7ca78a,
    0x94b90b94a90a8ca88a84a7cb80a78b7ca78a,
    0x9ca98a94a90a8ca88a84a7cb80a78b7ca78a]
    [0x5dcb74c8b14e8ad4f0604c858614af4f850614ab,
    0x4c860508b54c8bd4f0604d06450850614af51058,
    0x4d8504c8bd5fca7510504c8644c8b14d0545cc52,
    0x5dc624c8bd5f4af4f0604c8644c8ad5e4524c8a9,
    0x4e0b54e8b15f4524c8604e8584c8505e4af4c854,
    0x5f4524c8b15f4af4d0684e0544c8644c8a95cc56,
    0x5dcbf4c8b95f4524f0684c8604c8505e4af4c854,
    0x4c8504c8c54c8ad4f0504d0544c8605d4bf4d068]
    [0x3c00000000000000000000000000000000000000000000000000000000000000f000000000000000000000000000000000000000000000000000000000000000f000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
    0xfc00000000000000000000000000000000000000000000000000000000000000c000000000000000000000000000000000000000000000000000000000000003c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
    0xc000000000000000000000000000000000000000000000000000000000000000c00000000000000000000000000000000000000000000000000000000000003fc00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
    0xf000000000000000000000000000000000000000000000000000000000000003fc00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
    0xfc00000000000000000000000000000000000000000000000000000000000000fc00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
    0x3c00000000000000000000000000000000000000000000000000000000000003fc00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
    0x30c00000000000000000000000000000000000000000000000000000000000003fc00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
    0xc0000000000000000000000000000000000000000000000000000000000000ffc00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000]
    [0x91e30a,
    0x99e30a,
    0x99e30a,
    0x99e2ca,
    0x91e2ca,
    0x99e2ca,
    0x99e2ca,
    0xa1e2ca] = true := by
  decide +kernel
theorem order8 : ∃ T : Fin 8 → Set ℂ, IsPerfectSelfTiling 8 T := packCheck_perfect (by omega) check8

/-- order 9: 9 pieces, each made of 9 cells of size `1 × 1/√9`; the lists hold the pieces, the moves, the
cells as bits, and the extents -/
theorem check9 : packCheck 9 9 [0x98a94a90a8ca88a84a80a7ca78a,
    0x88b84b80b78c7cb80a78b7ca78a,
    0x94a90a8ca88a84a80a78b7ca78a,
    0x88b8ca84b88a80b84a80a7ca78a,
    0x88a80b84a78c7cb80a78b7ca78a,
    0x80c88a7cc84a78c80a78b7ca78a,
    0x84b88a80b84a7cb80a78b7ca78a,
    0x94b90b8cb88b84b84a80a7ca78a,
    0x8cb84c88b84b80b7cb80a7ca78a]
    [0x4f0bd4f0c1600b7600c34f0604fc54600af4f0544f050,
    0x514ad514b1624a7624b3514504fc50600ab4f05053850,
    0x4f0b94f0bd600b3600bf4f05c4fc50600ab4f05051450,
    0x4f0b14f0b5600ab600b74f05452058624b3514584f050,
    0x4f0ad4f0b1600a7600b34f05052050624ab5145053850,
    0x4f0ad4f0b1600a7600b34f05054450648ab5385051450,
    0x4f0ad4f0b1600a7600b34f05052054624af5145451450,
    0x514b9514bd624b3624bf5145c4fc54600af4f0544f050,
    0x514b1514b5624ab624b7514544fc50600ab4f0505385c]
    [0x7fc00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
    0x4000000000000000000000000000000000000000000000000000000000000007c000000000000000000000000000000000000000000000000000000000000001c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
    0x400000000000000000000000000000000000000000000000000000000000003fc00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
    0x7000000000000000000000000000000000000000000000000000000000000000fc00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
    0x4000000000000000000000000000000000000000000000000000000000000001c000000000000000000000000000000000000000000000000000000000000007c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
    0x1c0000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000007c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
    0x3c000000000000000000000000000000000000000000000000000000000000007c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
    0x3e0000000000000000000000000000000000000000000000000000000000000003c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
    0x2000000000000000000000000000000000000000000000000000000000000000f8000000000000000000000000000000000000000000000000000000000000001c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000]
    [0x9de28a,
    0x8de30a,
    0x99e2ca,
    0x91e2ca,
    0x8de30a,
    0x8de30a,
    0x8de2ca,
    0x99e2ca,
    0x91e30a] = true := by
  decide +kernel
theorem order9 : ∃ T : Fin 9 → Set ℂ, IsPerfectSelfTiling 9 T := packCheck_perfect (by omega) check9

/-! ### Orders 10 to 49: pieces cut into bars, one bar for each group of pieces -/

/-- the bars `a ∈ l` occupy the bits `[pos a, pos a + len a)`; check that they are disjoint and fill `T` -/
def cov {α : Type} (pos len : α → ℕ) : List α → ℕ → ℕ → Bool
  | [], acc, T => Nat.beq acc T
  | a :: l, acc, T =>
    Nat.beq (acc &&& ((2 ^ len a - 1) <<< pos a)) 0 && cov pos len l (acc ||| ((2 ^ len a - 1) <<< pos a)) T

theorem bit_bar (l s p : ℕ) : ((2 ^ l - 1) <<< s).testBit p = true ↔ s ≤ p ∧ p < s + l := by
  rw [Nat.testBit_shiftLeft, Nat.testBit_two_pow_sub_one]
  simp only [ge_iff_le, Bool.and_eq_true, decide_eq_true_eq]
  omega

theorem cov_spec {α : Type} (pos len : α → ℕ) : ∀ (l : List α) (acc T : ℕ), cov pos len l acc T = true →
    (∀ p, T.testBit p = true ↔ acc.testBit p = true ∨ ∃ a ∈ l, pos a ≤ p ∧ p < pos a + len a) ∧
    (∀ a ∈ l, ∀ p, pos a ≤ p → p < pos a + len a → acc.testBit p = false) ∧
    l.Pairwise fun a a' => ∀ p, ¬ (pos a ≤ p ∧ p < pos a + len a ∧ pos a' ≤ p ∧ p < pos a' + len a')
  | [], acc, T, h => by
    have := Nat.eq_of_beq_eq_true h
    subst this
    exact ⟨by simp, by simp, List.Pairwise.nil⟩
  | a :: l, acc, T, h => by
    simp only [cov, Bool.and_eq_true] at h
    have h0 := Nat.eq_of_beq_eq_true h.1
    obtain ⟨i1, i2, i3⟩ := cov_spec pos len l _ _ h.2
    have hb : ∀ p, pos a ≤ p → p < pos a + len a → acc.testBit p = false := fun p h1 h2 => by
      have h3 := congrArg (fun x => x.testBit p) h0
      simp only [Nat.testBit_and, Nat.zero_testBit] at h3
      rwa [(bit_bar _ _ _).2 ⟨h1, h2⟩, Bool.and_true] at h3
    refine ⟨fun p => ?_, ?_, ?_⟩
    · rw [i1, Nat.testBit_or, Bool.or_eq_true, bit_bar]
      simp only [List.mem_cons, exists_eq_or_imp, or_assoc]
    · intro d hd p h1 h2
      rcases List.mem_cons.1 hd with rfl | hd
      · exact hb p h1 h2
      · have := i2 d hd p h1 h2
        rw [Nat.testBit_or, Bool.or_eq_false_iff] at this
        exact this.1
    · refine List.pairwise_cons.2 ⟨fun d hd p hp => ?_, i3⟩
      have := i2 d hd p hp.2.2.1 hp.2.2.2
      rw [Nat.testBit_or, Bool.or_eq_false_iff] at this
      rw [(bit_bar _ _ _).2 ⟨hp.1, hp.2.1⟩] at this
      exact absurd this.2 (by simp)

/-- minimum and maximum of `f 0, ..., f k` -/
def mnF (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => f 0
  | k + 1 => min (mnF f k) (f (k + 1))
def mxF (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => f 0
  | k + 1 => max (mxF f k) (f (k + 1))

theorem mnF_spec (f : ℕ → ℕ) : ∀ k, (∀ g ≤ k, mnF f k ≤ f g) ∧ ∃ g ≤ k, f g = mnF f k
  | 0 => ⟨fun g hg => by obtain rfl : g = 0 := by omega
                         exact le_rfl, 0, le_rfl, rfl⟩
  | k + 1 => by
    obtain ⟨h1, g, hg, h2⟩ := mnF_spec f k
    refine ⟨fun g hg => ?_, ?_⟩
    · rcases Nat.lt_or_ge k g with h | h
      · obtain rfl : g = k + 1 := by omega
        exact min_le_right _ _
      · exact (min_le_left _ _).trans (h1 g h)
    · rcases le_total (mnF f k) (f (k + 1)) with h | h
      · exact ⟨g, by omega, by rw [mnF, min_eq_left h, h2]⟩
      · exact ⟨k + 1, le_rfl, by rw [mnF, min_eq_right h]⟩
theorem mxF_spec (f : ℕ → ℕ) : ∀ k, (∀ g ≤ k, f g ≤ mxF f k) ∧ ∃ g ≤ k, f g = mxF f k
  | 0 => ⟨fun g hg => by obtain rfl : g = 0 := by omega
                         exact le_rfl, 0, le_rfl, rfl⟩
  | k + 1 => by
    obtain ⟨h1, g, hg, h2⟩ := mxF_spec f k
    refine ⟨fun g hg => ?_, ?_⟩
    · rcases Nat.lt_or_ge k g with h | h
      · obtain rfl : g = k + 1 := by omega
        exact le_max_right _ _
      · exact (h1 g h).trans (le_max_left _ _)
    · rcases le_total (mxF f k) (f (k + 1)) with h | h
      · exact ⟨k + 1, le_rfl, by rw [mxF, max_eq_right h]⟩
      · exact ⟨g, by omega, by rw [mxF, max_eq_left h, h2]⟩

/-- union of bit sets -/
def orF (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => orF f k ||| f k

theorem orF_spec (f : ℕ → ℕ) (p : ℕ) : ∀ k, (orF f k).testBit p = true ↔ ∃ g < k, (f g).testBit p = true
  | 0 => by simp [orF]
  | k + 1 => by
    rw [orF, Nat.testBit_or, Bool.or_eq_true, orF_spec f p k]
    constructor
    · rintro (⟨g, hg, h⟩ | h)
      · exact ⟨g, by omega, h⟩
      · exact ⟨k, by omega, h⟩
    · rintro ⟨g, hg, h⟩
      rcases Nat.lt_or_ge g k with h' | h'
      · exact Or.inl ⟨g, h', h⟩
      · obtain rfl : g = k := by omega
        exact Or.inr h

section Small
variable (n k : ℕ) (m : ℕ → ℕ) (bx by' : ℕ → ℕ)

/-- a piece made of `k` bars; bar `g` is in column `bx g`, starts at `by' g` and has length `m g` -/
def barSet : Set (ℤ × ℤ) := {c | ∃ g < k, c.1 = bx g ∧ (by' g : ℤ) ≤ c.2 ∧ c.2 < by' g + m g}

def yEnd (g : ℕ) : ℕ := by' g + m g

/-- bit mask of the piece after optional flips, pushed into the corner -/
def flipMask (fx fy : Bool) : ℕ :=
  orF (fun g => (2 ^ m g - 1) <<< (n * (if fx then mxF bx (k-1) - bx g else bx g - mnF bx (k-1)) +
    (if fy then mxF (yEnd m by') (k-1) - yEnd m by' g else by' g - mnF by' (k-1)))) k

/-- number that agrees for pieces related by a grid move -/
def pcode : ℕ := min (min (flipMask n k m bx by' false false) (flipMask n k m bx by' false true))
  (min (flipMask n k m bx by' true false) (flipMask n k m bx by' true true))

variable {n k m bx by'}

theorem barSet_finite : (barSet k m bx by').Finite := by
  have : barSet k m bx by' ⊆ ⋃ g ∈ Set.Iio k, (({(bx g : ℤ)} : Set ℤ) ×ˢ Set.Icc (by' g : ℤ) (by' g + m g)) := by
    rintro ⟨i, j⟩ ⟨g, hg, h1, h2, h3⟩
    exact mem_iUnion₂.2 ⟨g, hg, h1, h2, h3.le⟩
  exact (Set.Finite.biUnion (Set.finite_Iio k) fun g _ => (Set.finite_singleton _).prod (Set.finite_Icc _ _)).subset this

/-- bounding box with exact extents -/
structure Box (S : Set (ℤ × ℤ)) (x0 x1 y0 y1 : ℤ) : Prop where
  bd : ∀ i j, (i, j) ∈ S → x0 ≤ i ∧ i ≤ x1 ∧ y0 ≤ j ∧ j < y1
  a1 : ∃ j, (x0, j) ∈ S
  a2 : ∃ j, (x1, j) ∈ S
  a3 : ∃ i, (i, y0) ∈ S
  a4 : ∃ i, (i, y1 - 1) ∈ S

theorem barSet_box (hk : 0 < k) (hm : ∀ g < k, 0 < m g) : Box (barSet k m bx by') (mnF bx (k-1)) (mxF bx (k-1))
    (mnF by' (k-1)) (mxF (yEnd m by') (k-1)) := by
  obtain ⟨p1, g1, h1, e1⟩ := mnF_spec bx (k-1)
  obtain ⟨p2, g2, h2, e2⟩ := mxF_spec bx (k-1)
  obtain ⟨p3, g3, h3, e3⟩ := mnF_spec by' (k-1)
  obtain ⟨p4, g4, h4, e4⟩ := mxF_spec (yEnd m by') (k-1)
  refine ⟨?_, ⟨by' g1, g1, by grind, ?_, ?_, ?_⟩, ⟨by' g2, g2, by grind, ?_, ?_, ?_⟩,
    ⟨bx g3, g3, by grind, rfl, ?_, ?_⟩, ⟨bx g4, g4, by grind, rfl, ?_, ?_⟩⟩
  · rintro i j ⟨g, hg, h1, h2, h3⟩
    have q1 := p1 g (by grind); have q2 := p2 g (by grind); have q3 := p3 g (by grind); have q4 := p4 g (by grind)
    simp only [yEnd] at q4 h1 h2 h3 ⊢
    grind
  all_goals
    have := hm g1 (by grind); have := hm g2 (by grind); have := hm g3 (by grind); have := hm g4 (by grind)
    simp only [yEnd] at e4 ⊢
    grind

theorem Box.move {S : Set (ℤ × ℤ)} {x0 x1 y0 y1 x0' x1' y0' y1' : ℤ} (B : Box S x0 x1 y0 y1) (μ : Move)
    (B' : Box (μ.act '' S) x0' x1' y0' y1') :
    (if μ.sx then x0' = μ.a - x1 ∧ x1' = μ.a - x0 else x0' = μ.a + x0 ∧ x1' = μ.a + x1) ∧
    (if μ.sy then y0' = μ.b - y1 + 1 ∧ y1' = μ.b - y0 + 1 else y0' = μ.b + y0 ∧ y1' = μ.b + y1) := by
  obtain ⟨sx, sy, a, b⟩ := μ
  have f : ∀ i j, (i, j) ∈ S → Move.act ⟨sx, sy, a, b⟩ (i, j) ∈ Move.act ⟨sx, sy, a, b⟩ '' S := fun i j h =>
    mem_image_of_mem _ h
  obtain ⟨j1, h1⟩ := B.a1; obtain ⟨j2, h2⟩ := B.a2; obtain ⟨j3, h3⟩ := B.a3; obtain ⟨j4, h4⟩ := B.a4
  have h1 := B'.bd _ _ (f _ _ h1); have h2 := B'.bd _ _ (f _ _ h2)
  have h3 := B'.bd _ _ (f _ _ h3); have h4 := B'.bd _ _ (f _ _ h4)
  obtain ⟨j1, k1⟩ := B'.a1; obtain ⟨j2, k2⟩ := B'.a2; obtain ⟨j3, k3⟩ := B'.a3; obtain ⟨j4, k4⟩ := B'.a4
  rw [Move.mem_image] at k1 k2 k3 k4
  have k1 := B.bd _ _ k1; have k2 := B.bd _ _ k2; have k3 := B.bd _ _ k3; have k4 := B.bd _ _ k4
  cases sx <;> cases sy <;> simp only [Bool.false_eq_true, ite_false, ite_true] at h1 h2 h3 h4 k1 k2 k3 k4 ⊢ <;> grind

theorem flipMask_bit (hk : 0 < k) (hy : ∀ g < k, by' g + m g ≤ n) (hn : 0 < n) (fx fy : Bool) (p : ℕ) :
    (flipMask n k m bx by' fx fy).testBit p = true ↔
      ((if fx then (mxF bx (k-1) : ℤ) - (p / n : ℕ) else (p / n : ℕ) + mnF bx (k-1)),
       (if fy then (mxF (yEnd m by') (k-1) : ℤ) - 1 - (p % n : ℕ) else (p % n : ℕ) + mnF by' (k-1))) ∈
        barSet k m bx by' := by
  have p1 := (mnF_spec bx (k-1)).1
  have p2 := (mxF_spec bx (k-1)).1
  have p3 := (mnF_spec by' (k-1)).1
  obtain ⟨p4, g4, hg4, e4⟩ := mxF_spec (yEnd m by') (k-1)
  have e5 := hy g4 (by grind)
  have key : ∀ X Y l : ℕ, Y + l ≤ n → ((n * X + Y ≤ p ∧ p < n * X + Y + l) ↔
      (p / n = X ∧ Y ≤ p % n ∧ p % n < Y + l)) := by
    intro X Y l hl
    have h1 := Nat.div_add_mod p n
    have h2 := Nat.mod_lt p hn
    constructor
    · rintro ⟨a1, a2⟩
      have : p / n = X := by
        apply Nat.div_eq_of_lt_le
        · rw [mul_comm]; grind
        · rw [Nat.succ_mul, mul_comm]; grind
      rw [this] at h1
      exact ⟨this, by grind, by grind⟩
    · rintro ⟨rfl, a1, a2⟩
      constructor <;> grind
  rw [flipMask, orF_spec]
  constructor
  · rintro ⟨g, hg, h⟩
    have q1 := p1 g (by grind); have q2 := p2 g (by grind); have q3 := p3 g (by grind); have q4 := p4 g (by grind)
    have q5 := hy g hg
    rw [bit_bar, key] at h
    · refine ⟨g, hg, ?_⟩
      simp only [yEnd] at q4 e4 h ⊢
      cases fx <;> cases fy <;> simp only [Bool.false_eq_true, ite_false, ite_true] at h ⊢ <;> grind
    · simp only [yEnd] at q4 e4 ⊢
      cases fy <;> simp only [Bool.false_eq_true, ite_false, ite_true] <;> grind
  · rintro ⟨g, hg, h⟩
    have q1 := p1 g (by grind); have q2 := p2 g (by grind); have q3 := p3 g (by grind); have q4 := p4 g (by grind)
    have q5 := hy g hg
    refine ⟨g, hg, ?_⟩
    rw [bit_bar, key]
    · simp only [yEnd] at q4 e4 h ⊢
      cases fx <;> cases fy <;> simp only [Bool.false_eq_true, ite_false, ite_true] at h ⊢ <;> grind
    · simp only [yEnd] at q4 e4 ⊢
      cases fy <;> simp only [Bool.false_eq_true, ite_false, ite_true] <;> grind

theorem pcode_move {bx2 by2 : ℕ → ℕ} (hk : 0 < k) (hn : 0 < n) (hm : ∀ g < k, 0 < m g)
    (hy : ∀ g < k, by' g + m g ≤ n) (hy2 : ∀ g < k, by2 g + m g ≤ n) (μ : Move)
    (h : barSet k m bx2 by2 = μ.act '' barSet k m bx by') : pcode n k m bx by' = pcode n k m bx2 by2 := by
  have B := barSet_box (bx := bx) (by' := by') hk hm
  have B2 := barSet_box (bx := bx2) (by' := by2) hk hm
  rw [h] at B2
  have hb := B.move μ B2
  have H : ∀ fx fy, flipMask n k m bx2 by2 fx fy = flipMask n k m bx by' (xor fx μ.sx) (xor fy μ.sy) := by
    intro fx fy
    apply Nat.eq_of_testBit_eq
    intro p
    rw [Bool.eq_iff_iff, flipMask_bit hk hy2 hn, flipMask_bit hk hy hn, h, Move.mem_image]
    obtain ⟨sx, sy, a, b⟩ := μ
    apply iff_of_eq
    congr 1
    cases sx <;> cases sy <;> cases fx <;> cases fy <;>
      simp only [Bool.false_eq_true, ite_false, ite_true, Bool.xor_false, Bool.xor_true, Bool.not_true, Bool.not_false,
        Prod.mk.injEq] at hb ⊢ <;> grind
  unfold pcode
  rw [H, H, H, H]
  cases μ.sx <;> cases μ.sy <;> simp only [Bool.xor_false, Bool.xor_true, Bool.not_true, Bool.not_false] <;> grind

end Small

section Small2
variable {n k : ℕ} {m : ℕ → ℕ}

/-- two bars of a piece share part of an edge -/
def touch (m x y : ℕ → ℕ) (g g' : ℕ) : Bool :=
  (Nat.beq (x g) (x g') && (Nat.beq (y g + m g) (y g') || Nat.beq (y g' + m g') (y g))) ||
  ((Nat.beq (x g') (x g + 1) || Nat.beq (x g) (x g' + 1)) && Nat.blt (y g) (y g' + m g') &&
    Nat.blt (y g') (y g + m g))

theorem touch_spec {m x y : ℕ → ℕ} {g g' : ℕ} (hg : 0 < m g) (hg' : 0 < m g') (h : touch m x y g g' = true) :
    ∃ j j' : ℤ, ((y g : ℤ) ≤ j ∧ j < y g + m g) ∧ ((y g' : ℤ) ≤ j' ∧ j' < y g' + m g') ∧
      Adj ((x g : ℤ), j) ((x g' : ℤ), j') := by
  have e : ∀ a b : ℕ, Nat.beq a b = true ↔ a = b := fun a b => by simp
  simp only [touch, Bool.or_eq_true, Bool.and_eq_true, e, Nat.blt_eq] at h
  rcases h with ⟨h1, h2 | h2⟩ | ⟨⟨h1 | h1, h2⟩, h3⟩
  · exact ⟨y g + m g - 1, y g', by omega, by omega, Or.inl ⟨by simp only; omega, Or.inl (by simp only; omega)⟩⟩
  · exact ⟨y g, y g - 1, by omega, by omega, Or.inl ⟨by simp only; omega, Or.inr (by simp only; omega)⟩⟩
  · exact ⟨max (y g) (y g'), max (y g) (y g'), by omega, by omega,
      Or.inr ⟨rfl, Or.inl (by simp only; omega)⟩⟩
  · exact ⟨max (y g) (y g'), max (y g) (y g'), by omega, by omega,
      Or.inr ⟨rfl, Or.inr (by simp only; omega)⟩⟩

theorem barSet_conn {x y : ℕ → ℕ} (hm : ∀ g < k, 0 < m g) (od : ℕ → ℕ)
    (h1 : ∀ g < k, ∃ r < k, od r = g) (h3 : ∀ r < k, od r < k)
    (h2 : ∀ r < k, r = 0 ∨ ∃ r' < r, touch m x y (od r) (od r') = true) : EdgeConn (barSet k m x y) := by
  have mem : ∀ g < k, ∀ j : ℤ, (y g : ℤ) ≤ j → j < y g + m g → ((x g : ℤ), j) ∈ barSet k m x y :=
    fun g hg j a b => ⟨g, hg, rfl, a, b⟩
  have claim : ∀ r < k, ∀ j : ℤ, (y (od r) : ℤ) ≤ j → j < y (od r) + m (od r) →
      Relation.ReflTransGen (fun c d => c ∈ barSet k m x y ∧ d ∈ barSet k m x y ∧ Adj c d)
        ((x (od r) : ℤ), j) ((x (od 0) : ℤ), (y (od 0) : ℤ)) := by
    intro r
    induction r using Nat.strong_induction_on with
    | _ r ih =>
      intro hr j a b
      have c1 := mem (od r) (h3 r hr)
      rcases h2 r hr with rfl | ⟨r', hr', ht⟩
      · exact col_chain c1 a b le_rfl (by have := hm _ (h3 0 hr); omega)
      · have hk' : r' < k := by omega
        obtain ⟨i, i', q1, q2, q3⟩ := touch_spec (hm _ (h3 r hr)) (hm _ (h3 r' hk')) ht
        exact ((col_chain c1 a b q1.1 q1.2).tail
          ⟨c1 i q1.1 q1.2, mem _ (h3 r' hk') i' q2.1 q2.2, q3⟩).trans (ih r' hr' hk' i' q2.1 q2.2)
  have sy : ∀ c d, Relation.ReflTransGen (fun c d => c ∈ barSet k m x y ∧ d ∈ barSet k m x y ∧ Adj c d) c d →
      Relation.ReflTransGen (fun c d => c ∈ barSet k m x y ∧ d ∈ barSet k m x y ∧ Adj c d) d c := by
    intro c d h
    induction h with
    | refl => exact .refl
    | tail _ h2 ih => exact Relation.ReflTransGen.head ⟨h2.2.1, h2.1, h2.2.2.symm⟩ ih
  refine conn_hub ((x (od 0) : ℤ), (y (od 0) : ℤ)) ?_
  rintro ⟨i, j⟩ ⟨g, hg, e, a, b⟩
  simp only at e a b
  obtain ⟨r, hr, rfl⟩ := h1 g hg
  subst e
  have := claim r hr j a b
  exact ⟨this, sy _ _ this⟩

/-- all bars of all pieces of group `g0`, as pairs (piece, bar) -/
def grpBars (n k : ℕ) (G : ℕ → ℕ) (g0 : ℕ) : List (ℕ × ℕ) :=
  ((List.range n).filter fun q => Nat.beq (G q) g0).flatMap fun q => (List.range k).map fun g => (q, g)

theorem mem_grpBars {G : ℕ → ℕ} {g0 q g : ℕ} : (q, g) ∈ grpBars n k G g0 ↔ q < n ∧ G q = g0 ∧ g < k := by
  simp [grpBars, and_assoc]

/-- The finite check. `m g`: size of group `g`; `G q`: group of piece `q`; bar `g` of piece `q` sits in column
`X q g` at height `Y q g` of the rectangle of its group; `od q` lists the bars in a connected order;
`p` is a modulus that separates the shape codes. -/
def smallCheck (n k p : ℕ) (m G : ℕ → ℕ) (X Y od : ℕ → ℕ → ℕ) : Bool :=
  Nat.ble 1 n && Nat.ble 1 k && (List.range k).all (fun g => Nat.ble 1 (m g) && Nat.ble (m g) 15) &&
  (List.range n).all (fun q => Nat.blt (G q) k &&
    (List.range k).all fun g => Nat.blt (X q g) (m (G q)) && Nat.ble (Y q g + m g) n) &&
  (List.range k).all (fun g0 => cov (fun a : ℕ × ℕ => n * X a.1 a.2 + Y a.1 a.2) (fun a => m a.2)
    (grpBars n k G g0) 0 (2 ^ (n * m g0) - 1)) &&
  (List.range n).all (fun q => (List.range k).all fun g => (List.range k).any fun r => Nat.beq (od q r) g) &&
  (List.range n).all (fun q => (List.range k).all fun r => Nat.blt (od q r) k) &&
  (List.range n).all (fun q => (List.range k).all fun r => Nat.beq r 0 ||
    (List.range r).any fun r' => touch m (X q) (Y q) (od q r) (od q r')) &&
  noRep ((List.range n).map fun q => pcode n k m (X q) (Y q) % p) 0 &&
  (List.range n).all fun q => (List.range 16).all fun w =>
    !(Nat.beq ((mxF (yEnd m (Y q)) (k-1) - mnF (Y q) (k-1)) ^ 2) (n * w ^ 2))

theorem Box.ext {S : Set (ℤ × ℤ)} {x0 x1 y0 y1 : ℤ} (B : Box S x0 x1 y0 y1) : Ext S (x1 + 1 - x0) (y1 - y0) := by
  obtain ⟨j1, h1⟩ := B.a1; obtain ⟨j2, h2⟩ := B.a2; obtain ⟨j3, h3⟩ := B.a3; obtain ⟨j4, h4⟩ := B.a4
  refine ⟨?_, ⟨_, h1, _, h2, rfl⟩, ?_, ⟨_, h3, _, h4, by simp only; omega⟩⟩
  · rintro ⟨i, j⟩ h ⟨i', j'⟩ h'
    have := B.bd _ _ h; have := B.bd _ _ h'; simp only; omega
  · rintro ⟨i, j⟩ h ⟨i', j'⟩ h'
    have := B.bd _ _ h; have := B.bd _ _ h'; simp only; omega

theorem smallCheck_perfect {p : ℕ} {G : ℕ → ℕ} {X Y od : ℕ → ℕ → ℕ} (h : smallCheck n k p m G X Y od = true) :
    ∃ T : Fin n → Set ℂ, IsPerfectSelfTiling n T := by
  have e : ∀ a b : ℕ, Nat.beq a b = true ↔ a = b := fun a b => by simp
  simp only [smallCheck, Bool.and_eq_true, List.all_eq_true, List.any_eq_true, List.mem_range, Nat.ble_eq, Nat.blt_eq,
    Bool.or_eq_true, e, Bool.not_eq_true'] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hn, hk⟩, hm⟩, hb⟩, hc⟩, ho1⟩, ho2⟩, ho3⟩, hr⟩, hsq⟩ := h
  have hm0 : ∀ g < k, 0 < m g := fun g hg => (hm g hg).1
  have hinj := List.inj_on_of_nodup_map (noRep_nodup _ _ hr).1
  have hY : ∀ q < n, ∀ g < k, Y q g + m g ≤ n := fun q hq g hg => ((hb q hq).2 g hg).2
  have hX : ∀ q < n, ∀ g < k, X q g < m (G q) := fun q hq g hg => ((hb q hq).2 g hg).1
  have hG : ∀ q < n, G q < k := fun q hq => (hb q hq).1
  let S : Fin n → Set (ℤ × ℤ) := fun q => barSet k m (X q) (Y q)
  have idm : ∀ (T : Set (ℤ × ℤ)) (i j : ℤ), (i, j) ∈ Move.act ⟨false, false, 0, 0⟩ '' T ↔ (i, j) ∈ T := fun T i j => by
    rw [Move.mem_image]; simp
  -- overlapping bars in one group coincide
  have dis : ∀ q < n, ∀ q' < n, G q = G q' → ∀ g < k, ∀ g' < k, X q g = X q' g' → ∀ j : ℤ,
      (Y q g : ℤ) ≤ j → j < Y q g + m g → (Y q' g' : ℤ) ≤ j → j < Y q' g' + m g' → q = q' ∧ g = g' := by
    intro q hq q' hq' hGG g hg g' hg' hx j a1 a2 a3 a4
    have := (cov_spec _ _ _ _ _ (hc (G q) (hG q hq))).2.2
    by_contra hne
    have sy : Std.Symm (fun a a' : ℕ × ℕ => ∀ p, ¬ (n * X a.1 a.2 + Y a.1 a.2 ≤ p ∧
        p < n * X a.1 a.2 + Y a.1 a.2 + m a.2 ∧ n * X a'.1 a'.2 + Y a'.1 a'.2 ≤ p ∧
        p < n * X a'.1 a'.2 + Y a'.1 a'.2 + m a'.2)) :=
      ⟨fun a b hab p hp => hab p ⟨hp.2.2.1, hp.2.2.2, hp.1, hp.2.1⟩⟩
    have h2 := this.forall (mem_grpBars.2 ⟨hq, rfl, hg⟩) (mem_grpBars.2 ⟨hq', hGG.symm, hg'⟩) (by
        intro he; simp only [Prod.mk.injEq] at he; exact hne he)
    apply h2 (n * X q g + j.toNat)
    simp only
    rw [← hx]
    omega
  have hT : ∀ q : Fin n, GTiled (dil n (S q)) S := by
    intro q
    refine two_level hn S (fun q => (⟨G q, hG q q.2⟩ : Fin k)) (fun g => m g) (fun _ => ⟨false, false, 0, 0⟩)
      ?_ ?_ _ (fun g => X q g) (fun g => Y q g) ?_ ?_
    · rintro ⟨g0, hg0⟩ x y
      constructor
      · rintro ⟨q', hq', h⟩
        rw [idm] at h
        obtain ⟨g, hg, h1, h2, h3⟩ := h
        have e1 : G q' = g0 := by simpa using hq'
        have := hY q' q'.2 g hg
        simp only at h1 h2 h3 ⊢
        have := hX q' q'.2 g hg
        rw [e1] at this
        omega
      · rintro ⟨a1, a2, a3, a4⟩
        simp only at a2
        have hc' := (cov_spec _ _ _ _ _ (hc g0 hg0)).1 (n * x.toNat + y.toNat)
        rw [Nat.testBit_two_pow_sub_one] at hc'
        have hlt : n * x.toNat + y.toNat < n * m g0 := by
          have h1 : n * (x.toNat + 1) ≤ n * m g0 := Nat.mul_le_mul_left _ (by omega)
          have h2 : n * (x.toNat + 1) = n * x.toNat + n := by ring
          omega
        obtain h | ⟨⟨q', g⟩, hmem, h1, h2⟩ := hc'.1 (by simpa using hlt)
        · simp at h
        obtain ⟨hq', hG', hg⟩ := mem_grpBars.1 hmem
        simp only at h1 h2
        have h4 := hY q' hq' g hg
        have hx : X q' g = x.toNat := by
          rcases lt_trichotomy (X q' g) x.toNat with h5 | h5 | h5
          · have h6 : n * (X q' g + 1) ≤ n * x.toNat := Nat.mul_le_mul_left _ (by omega)
            have h7 : n * (X q' g + 1) = n * X q' g + n := by ring
            omega
          · exact h5
          · have h6 : n * (x.toNat + 1) ≤ n * X q' g := Nat.mul_le_mul_left _ (by omega)
            have h7 : n * (x.toNat + 1) = n * x.toNat + n := by ring
            omega
        rw [hx] at h1 h2
        refine ⟨⟨q', hq'⟩, by simpa using hG', ?_⟩
        rw [idm]
        exact ⟨g, hg, by simp only; omega, by simp only; omega, by simp only; omega⟩
    · intro i i' x y hgg h1 h2
      rw [idm] at h1 h2
      obtain ⟨g, hg, a1, a2, a3⟩ := h1
      obtain ⟨g', hg', b1, b2, b3⟩ := h2
      have hGG : G i = G i' := by simpa using hgg
      simp only at a1 a2 a3 b1 b2 b3
      exact Fin.ext (dis i i.2 i' i'.2 hGG g hg g' hg' (by omega) y a2 a3 b2 b3).1
    · intro i j
      constructor
      · rintro ⟨g, hg, h1, h2, h3⟩; exact ⟨⟨g, hg⟩, h1, h2, h3⟩
      · rintro ⟨⟨g, hg⟩, h1, h2, h3⟩; exact ⟨g, hg, h1, h2, h3⟩
    · rintro ⟨g, hg⟩ ⟨g', hg'⟩ j h0 h1 h2 h3 h4
      simp only at h0 h1 h2 h3 h4
      exact Fin.ext (dis q q.2 q q.2 rfl g hg g' hg' (by exact_mod_cast h0) j h1 h2 h3 h4).2
  have hbox : ∀ q : Fin n, Box (S q) (mnF (X q) (k-1)) (mxF (X q) (k-1)) (mnF (Y q) (k-1)) (mxF (yEnd m (Y q)) (k-1)) :=
    fun q => barSet_box hk hm0
  have hne : ∀ q : Fin n, (S q).Nonempty := fun q => let ⟨j, hj⟩ := (hbox q).a1; ⟨_, hj⟩
  refine ⟨fun q => region n (S q), perfect_of ?_ ?_ (fun q => (hT q).toTiled hn) ?_⟩
  · refine fun q => region_piece hn barSet_finite (hne q) (barSet_conn hm0 (od q) (ho1 q q.2) (ho2 q q.2) ?_)
    intro r hr
    rcases ho3 q q.2 r hr with h | ⟨r', h1, h2⟩
    · exact Or.inl h
    · exact Or.inr ⟨r', h1, h2⟩
  · exact fun q => region_frontier hn barSet_finite
  · intro i j hij g hg
    have fin : pcode n k m (X i) (Y i) = pcode n k m (X j) (Y j) → False := fun hh =>
      hij (Fin.ext (hinj (List.mem_range.2 i.2) (List.mem_range.2 j.2) (by simp only [hh])))
    rcases rigid' hn barSet_finite barSet_finite (hbox i).ext (hbox j).ext g hg with ⟨μ, hμ⟩ | ⟨μ, hμ⟩ | ⟨-, h2⟩
    · exact fin (pcode_move hk hn hm0 (hY i i.2) (hY j j.2) μ hμ)
    · exact fin (pcode_move hk hn hm0 (hY j j.2) (hY i i.2) μ hμ).symm
    · obtain ⟨p1, g1, hg1, e1⟩ := mnF_spec (X j) (k-1)
      obtain ⟨p2, g2, hg2, e2⟩ := mxF_spec (X j) (k-1)
      obtain ⟨p3, g3, hg3, e3⟩ := mnF_spec (Y i) (k-1)
      obtain ⟨p4, g4, hg4, e4⟩ := mxF_spec (yEnd m (Y i)) (k-1)
      have w1 := hX j j.2 g2 (by omega)
      have w2 := (hm (G j) (hG j j.2)).2
      have w3 := p1 g2 hg2
      have w4 := p3 g3 hg3
      have w5 := p4 g3 hg3
      simp only [yEnd] at w5
      have h3 := hsq i i.2 (mxF (X j) (k-1) + 1 - mnF (X j) (k-1)) (by omega)
      have h4 : (mxF (yEnd m (Y i)) (k-1) - mnF (Y i) (k-1)) ^ 2 =
          n * (mxF (X j) (k-1) + 1 - mnF (X j) (k-1)) ^ 2 := by
        zify [show mnF (Y i) (k-1) ≤ mxF (yEnd m (Y i)) (k-1) by simp only [yEnd] at *; omega,
          show mnF (X j) (k-1) ≤ mxF (X j) (k-1) + 1 by omega]
        exact h2
      rw [h4] at h3
      simp at h3

end Small2

/-- Certificate packed into numbers: sizes (4 bits each), groups (3 bits), bar positions (4 + 6 bits), orders (3 bits). -/
def cert (n k p M G D O : ℕ) : Bool :=
  smallCheck n k p (fun g => (M >>> (4 * g)) % 16) (fun q => (G >>> (3 * q)) % 8)
    (fun q g => (D >>> (10 * (k * q + g))) % 16) (fun q g => (D >>> (10 * (k * q + g) + 4)) % 64)
    (fun q r => (O >>> (3 * (k * q + r))) % 8)

theorem cert_perfect {n k p M G D O : ℕ} (h : cert n k p M G D O = true) :
    ∃ T : Fin n → Set ℂ, IsPerfectSelfTiling n T := smallCheck_perfect h


/-- perfect self-tiling sets exist in all orders `a ≤ n < b` -/
def Good (a b : ℕ) : Prop := ∀ n, a ≤ n → n < b → ∃ T : Fin n → Set ℂ, IsPerfectSelfTiling n T

theorem Good.trans {a b c : ℕ} (h : Good a b) (h' : Good b c) : Good a c := fun n h1 h2 =>
  (Nat.lt_or_ge n b).elim (h n h1) fun h3 => h' n h3 h2

theorem Good.one {a : ℕ} (h : ∃ T : Fin a → Set ℂ, IsPerfectSelfTiling a T) : Good a (a + 1) := fun n h1 h2 => by
  obtain rfl : n = a := by omega
  exact h

theorem good_cert {n k p M G D O : ℕ} (h : cert n k p M G D O = true) : Good n (n + 1) := .one (cert_perfect h)


/-! ### The infinite family -/

/-- A label `(false, x, y)` stands for the two-column piece `JS n (4x) (4y)`,
`(true, x, y)` for the three-column piece `TS n (4x) (4y)`. -/
abbrev Label := Bool × ℕ × ℕ

def shp (n : ℕ) (l : Label) : Set (ℤ × ℤ) :=
  if l.1 then TS n (4 * l.2.1) (4 * l.2.2) else JS n (4 * l.2.1) (4 * l.2.2)

/-- the four pieces of a group of four -/
def lab4 (x y z : ℕ) : Fin 4 → Label := ![(false, x, y), (true, x, y), (true, y, z), (false, z, y)]
/-- the three pieces of a group of three -/
def lab3 (t s : ℕ) : Fin 3 → Label := ![(false, t, 0), (true, t, s), (false, s, t)]

def mv4 (n : ℕ) : Fin 4 → Move :=
  ![⟨false, false, 0, 0⟩, ⟨false, true, 0, n - 1⟩, ⟨false, false, 1, 0⟩, ⟨true, true, 3, n - 1⟩]
def mv3 (n : ℕ) : Fin 3 → Move :=
  ![⟨false, false, 0, 0⟩, ⟨false, true, 0, n - 1⟩, ⟨true, false, 2, 0⟩]

/-- admissible labels -/
def Valid (n b : ℕ) (l : Label) : Prop :=
  1 ≤ l.2.1 ∧ if l.1 then 1 ≤ l.2.2 ∧ 4 * (l.2.1 + l.2.2) < n ∧ l.2.1 + l.2.2 ≤ b
    else 8 * l.2.1 < n ∧ 4 * (l.2.1 + l.2.2) < n ∧ l.2.1 ≤ b

/-- labels giving congruent pieces -/
def Same (n : ℕ) (l l' : Label) : Prop :=
  l.1 = l'.1 ∧ ((l.2.1 = l'.2.1 ∧ l.2.2 = l'.2.2) ∨ (l.1 = true ∧ l.2.1 = l'.2.2 ∧ l.2.2 = l'.2.1) ∨
    (l.1 = false ∧ l.2.1 = l'.2.1 ∧ 4 * (l.2.2 + l'.2.2) + 8 * l.2.1 = n))

theorem rect4 {n b x y z : ℕ} (hv : ∀ r, Valid n b (lab4 x y z r)) (X Y : ℤ) :
    (∃ r, (X, Y) ∈ (mv4 n r).act '' shp n (lab4 x y z r)) ↔ 0 ≤ X ∧ X < 4 ∧ 0 ≤ Y ∧ Y < n := by
  have v0 := hv 0; have v1 := hv 1; have v2 := hv 2; have v3 := hv 3
  simp only [Fin.exists_fin_succ, Move.mem_image]
  simp [Valid, lab4, mv4, shp, mem_JS, mem_TS] at v0 v1 v2 v3 ⊢
  constructor
  · intro h
    casesm* _ ∨ _, _ ∧ _ <;> grind
  · rintro ⟨h1, h2, h3, h4⟩
    obtain rfl | rfl | rfl | rfl : X = 0 ∨ X = 1 ∨ X = 2 ∨ X = 3 := by grind
    all_goals norm_num
    all_goals grind

theorem rect4' {n b x y z : ℕ} (hv : ∀ r, Valid n b (lab4 x y z r)) (X Y : ℤ) (r r' : Fin 4)
    (h : (X, Y) ∈ (mv4 n r).act '' shp n (lab4 x y z r))
    (h' : (X, Y) ∈ (mv4 n r').act '' shp n (lab4 x y z r')) : r = r' := by
  have v0 := hv 0; have v1 := hv 1; have v2 := hv 2; have v3 := hv 3
  rw [Move.mem_image] at h h'
  simp [Valid, lab4] at v0 v1 v2 v3
  fin_cases r <;> fin_cases r' <;> first | rfl | (
    exfalso
    simp [lab4, mv4, shp, mem_JS, mem_TS] at h h'
    grind)

theorem rect3 {n b t s : ℕ} (hv : ∀ r, Valid n b (lab3 t s r)) (X Y : ℤ) :
    (∃ r, (X, Y) ∈ (mv3 n r).act '' shp n (lab3 t s r)) ↔ 0 ≤ X ∧ X < 3 ∧ 0 ≤ Y ∧ Y < n := by
  have v0 := hv 0; have v1 := hv 1; have v2 := hv 2
  simp only [Fin.exists_fin_succ, Move.mem_image]
  simp [Valid, lab3, mv3, shp, mem_JS, mem_TS] at v0 v1 v2 ⊢
  grind

theorem rect3' {n b t s : ℕ} (hv : ∀ r, Valid n b (lab3 t s r)) (X Y : ℤ) (r r' : Fin 3)
    (h : (X, Y) ∈ (mv3 n r).act '' shp n (lab3 t s r))
    (h' : (X, Y) ∈ (mv3 n r').act '' shp n (lab3 t s r')) : r = r' := by
  have v0 := hv 0; have v1 := hv 1; have v2 := hv 2
  rw [Move.mem_image] at h h'
  simp [Valid, lab3] at v0 v1 v2
  fin_cases r <;> fin_cases r' <;> first | rfl | (
    exfalso
    simp [lab3, mv3, shp, mem_JS, mem_TS] at h h'
    omega)

/-- length of the bar belonging to a group -/
def bar {a b : ℕ} : Fin b ⊕ Fin a → ℤ := Sum.elim (fun _ => 4) (fun _ => 3)
/-- start of the bar on the line `[0, n)` -/
def start {a b : ℕ} : Fin b ⊕ Fin a → ℤ := Sum.elim (fun g => 4 * (g : ℤ)) (fun g => 4 * (b : ℤ) + 3 * (g : ℤ))

theorem line_ex {n a b : ℕ} (hn : n = 4 * b + 3 * a) (p : ℤ) (h0 : 0 ≤ p) (h1 : p < n) :
    ∃ g : Fin b ⊕ Fin a, start g ≤ p ∧ p < start g + bar g := by
  by_cases h : p < 4 * b
  · refine ⟨Sum.inl ⟨(p / 4).toNat, by omega⟩, ?_, ?_⟩ <;> simp only [start, bar, Sum.elim_inl] <;> omega
  · refine ⟨Sum.inr ⟨((p - 4 * b) / 3).toNat, by omega⟩, ?_, ?_⟩ <;>
      simp only [start, bar, Sum.elim_inr] <;> omega

theorem line_uniq {a b : ℕ} (g g' : Fin b ⊕ Fin a) (p : ℤ) (h1 : start g ≤ p) (h2 : p < start g + bar g)
    (h3 : start g' ≤ p) (h4 : p < start g' + bar g') : g = g' := by
  rcases g with ⟨g, hg⟩ | ⟨g, hg⟩ <;> rcases g' with ⟨g', hg'⟩ | ⟨g', hg'⟩ <;>
    simp only [start, bar, Sum.elim_inl, Sum.elim_inr] at h1 h2 h3 h4
  · congr 2; omega
  · omega
  · omega
  · congr 2; omega

theorem line_div {n a b : ℕ} (hn : n = 4 * b + 3 * a) (g : Fin b ⊕ Fin a) : 0 ≤ start g ∧ start g + bar g ≤ n ∧
    0 < bar g ∧ ∀ k : ℕ, k ≤ b → start g < 4 * k → start g + bar g ≤ 4 * k := by
  rcases g with ⟨g, hg⟩ | ⟨g, hg⟩ <;> simp only [start, bar, Sum.elim_inl, Sum.elim_inr]
  · refine ⟨by omega, by omega, by omega, fun k _ h => by omega⟩
  · refine ⟨by omega, by omega, by omega, fun k _ h => by omega⟩

/-- every admissible piece is cut into the bars -/
theorem bars {n a b : ℕ} (hn : n = 4 * b + 3 * a) {l : Label} (hv : Valid n b l) :
    ∃ col base : Fin b ⊕ Fin a → ℤ,
      (∀ i j, (i, j) ∈ shp n l ↔ ∃ g, i = col g ∧ base g ≤ j ∧ j < base g + bar g) ∧
      (∀ g g' j, col g = col g' → base g ≤ j → j < base g + bar g → base g' ≤ j → j < base g' + bar g' →
        g = g') := by
  obtain ⟨k, x, y⟩ := l
  cases k
  · simp only [Valid, Bool.false_eq_true, ite_false] at hv
    obtain ⟨v1, v2, v3, v4⟩ := hv
    refine ⟨fun g => if start g < 4 * x then 1 else 0,
      fun g => if start g < 4 * x then 4 * y + start g else start g - 4 * x, fun i j => ?_, fun g g' j h1 h2 h3 h4 h5 => ?_⟩
    · simp only [shp, Bool.false_eq_true, ite_false, mem_JS]
      constructor
      · rintro (⟨rfl, h1, h2⟩ | ⟨rfl, h1, h2⟩)
        · obtain ⟨g, g1, g2⟩ := line_ex hn (j + 4 * x) (by grind) (by grind)
          have := (line_div hn g).2.2.2 x v4
          refine ⟨g, ?_⟩
          split_ifs <;> grind
        · obtain ⟨g, g1, g2⟩ := line_ex hn (j - 4 * y) (by grind) (by grind)
          refine ⟨g, ?_⟩
          split_ifs <;> grind
      · rintro ⟨g, h1, h2, h3⟩
        obtain ⟨d1, d2, d3, d4⟩ := line_div hn g
        have := d4 x v4
        split_ifs at h1 h2 h3 <;> grind
    · obtain ⟨d1, d2, d3, d4⟩ := line_div hn g
      obtain ⟨d1', d2', d3', d4'⟩ := line_div hn g'
      dsimp only at h1 h2 h3 h4 h5
      split_ifs at h1 h2 h3 h4 h5 <;> first
        | grind
        | exact line_uniq g g' (j - 4 * y) (by grind) (by grind) (by grind) (by grind)
        | exact line_uniq g g' (j + 4 * x) (by grind) (by grind) (by grind) (by grind)
  · simp only [Valid, ite_true] at hv
    obtain ⟨v1, v2, v3, v4⟩ := hv
    refine ⟨fun g => if start g < 4 * x then 0 else if start g < 4 * (x + y : ℕ) then 2 else 1,
      fun g => if start g < 4 * x then start g else if start g < 4 * (x + y : ℕ) then start g - 4 * x
        else start g - 4 * (x + y : ℕ), fun i j => ?_, fun g g' j h1 h2 h3 h4 h5 => ?_⟩
    · simp only [shp, ite_true, mem_TS]
      constructor
      · rintro (⟨rfl, h1, h2⟩ | ⟨rfl, h1, h2⟩ | ⟨rfl, h1, h2⟩)
        · obtain ⟨g, g1, g2⟩ := line_ex hn j (by grind) (by grind)
          refine ⟨g, ?_⟩
          split_ifs <;> grind
        · obtain ⟨g, g1, g2⟩ := line_ex hn (j + 4 * (x + y : ℕ)) (by grind) (by grind)
          have e1 := (line_div hn g).2.2.2 x (by grind)
          have e2 := (line_div hn g).2.2.2 (x + y) v4
          refine ⟨g, ?_⟩
          split_ifs <;> grind
        · obtain ⟨g, g1, g2⟩ := line_ex hn (j + 4 * x) (by grind) (by grind)
          have e1 := (line_div hn g).2.2.2 x (by grind)
          refine ⟨g, ?_⟩
          split_ifs <;> grind
      · rintro ⟨g, h1, h2, h3⟩
        obtain ⟨d1, d2, d3, d4⟩ := line_div hn g
        have e1 := d4 x (by grind)
        have e2 := d4 (x + y) v4
        split_ifs at h1 h2 h3 <;> grind
    · obtain ⟨d1, d2, d3, d4⟩ := line_div hn g
      obtain ⟨d1', d2', d3', d4'⟩ := line_div hn g'
      dsimp only at h1 h2 h3 h4 h5
      split_ifs at h1 h2 h3 h4 h5 <;> first
        | grind
        | exact line_uniq g g' j (by grind) (by grind) (by grind) (by grind)
        | exact line_uniq g g' (j + 4 * x) (by grind) (by grind) (by grind) (by grind)
        | exact line_uniq g g' (j + 4 * (x + y : ℕ)) (by grind) (by grind) (by grind) (by grind)

/-- index set of the pieces: `b` groups of four and `a` groups of three -/
abbrev Idx (a b : ℕ) := (Fin b × Fin 4) ⊕ (Fin a × Fin 3)

def labs {a b : ℕ} (x y z t s : ℕ → ℕ) : Idx a b → Label :=
  Sum.elim (fun p => lab4 (x p.1) (y p.1) (z p.1) p.2) (fun p => lab3 (t p.1) (s p.1) p.2)

theorem shp_finite (n : ℕ) (l : Label) : (shp n l).Finite := by
  unfold shp; split_ifs
  · exact TS_finite _ _ _
  · exact JS_finite _ _ _

theorem shp_nonempty {n b : ℕ} {l : Label} (hv : Valid n b l) : (shp n l).Nonempty := by
  obtain ⟨k, x, y⟩ := l
  cases k <;> simp only [Valid, Bool.false_eq_true, ite_false, ite_true] at hv <;>
    simp only [shp, Bool.false_eq_true, ite_false, ite_true]
  · exact ⟨(0, 0), (mem_JS ..).2 (by omega)⟩
  · exact ⟨(1, 0), (mem_TS ..).2 (by omega)⟩

theorem shp_conn {n b : ℕ} {l : Label} (hv : Valid n b l) : EdgeConn (shp n l) := by
  obtain ⟨k, x, y⟩ := l
  cases k <;> simp only [Valid, Bool.false_eq_true, ite_false, ite_true] at hv <;>
    simp only [shp, Bool.false_eq_true, ite_false, ite_true]
  · exact JS_conn (by omega) (by omega) (by omega)
  · exact TS_conn (by omega) (by omega) (by omega)

/-- height of a piece -/
def tall (n : ℕ) (l : Label) : ℤ :=
  if l.1 then max (max (4 * l.2.1) (4 * l.2.2)) (n - 4 * l.2.1 - 4 * l.2.2)
  else max (n - 4 * l.2.1) (4 * l.2.2 + 4 * l.2.1)

theorem shp_ext {n b : ℕ} {l : Label} (hv : Valid n b l) :
    Ext (shp n l) (if l.1 then 3 else 2) (tall n l) := by
  obtain ⟨k, x, y⟩ := l
  cases k <;> simp only [Valid, Bool.false_eq_true, ite_false, ite_true] at hv <;>
    simp only [shp, tall, Bool.false_eq_true, ite_false, ite_true]
  · refine ⟨?_, ⟨(0, 0), ?_, (1, 4 * y), ?_, by norm_num⟩, ?_, ?_⟩
    · rintro ⟨i, j⟩ h ⟨i', j'⟩ h'; rw [mem_JS] at h h'; simp only; grind
    · rw [mem_JS]; grind
    · rw [mem_JS]; grind
    · rintro ⟨i, j⟩ h ⟨i', j'⟩ h'; rw [mem_JS] at h h'; simp only; grind
    · refine ⟨(0, 0), by rw [mem_JS]; grind, ?_⟩
      rcases le_total ((n:ℤ) - 4 * x) (4 * y + 4 * x) with h | h
      · exact ⟨(1, 4 * y + 4 * x - 1), by rw [mem_JS]; grind, by simp only; grind⟩
      · exact ⟨(0, n - 4 * x - 1), by rw [mem_JS]; grind, by simp only; grind⟩
  · refine ⟨?_, ⟨(0, 0), ?_, (2, 0), ?_, by norm_num⟩, ?_, ?_⟩
    · rintro ⟨i, j⟩ h ⟨i', j'⟩ h'; rw [mem_TS] at h h'; simp only; grind
    · rw [mem_TS]; grind
    · rw [mem_TS]; grind
    · rintro ⟨i, j⟩ h ⟨i', j'⟩ h'; rw [mem_TS] at h h'; simp only; grind
    · refine ⟨(0, 0), by rw [mem_TS]; grind, ?_⟩
      by_cases h1 : max (max (4 * (x:ℤ)) (4 * y)) (n - 4 * x - 4 * y) = 4 * x
      · exact ⟨(0, 4 * x - 1), by rw [mem_TS]; grind, by simp only; grind⟩
      by_cases h2 : max (max (4 * (x:ℤ)) (4 * y)) (n - 4 * x - 4 * y) = 4 * y
      · exact ⟨(2, 4 * y - 1), by rw [mem_TS]; grind, by simp only; grind⟩
      · exact ⟨(1, n - 4 * x - 4 * y - 1), by rw [mem_TS]; grind, by simp only; grind⟩

theorem shp_noncongr {n b : ℕ} (hn : 37 ≤ n) {l l' : Label} (hv : Valid n b l) (hv' : Valid n b l')
    (hR : l.1 = true → tall n l ^ 2 ≠ 9 * n)
    (g : ℂ ≃ᵢ ℂ) (h : g '' region n (shp n l) = region n (shp n l')) : Same n l l' := by
  have sym : ∀ {l l' : Label}, Same n l l' → Same n l' l := by
    rintro ⟨k, x, y⟩ ⟨k', x', y'⟩ ⟨h1, h2⟩
    simp only at h1; subst h1
    simp only at h2
    refine ⟨rfl, ?_⟩
    simp only
    rcases h2 with ⟨a, b⟩ | ⟨c, a, b⟩ | ⟨c, a, b⟩
    · exact Or.inl ⟨a.symm, b.symm⟩
    · exact Or.inr (Or.inl ⟨c, b.symm, a.symm⟩)
    · exact Or.inr (Or.inr ⟨c, a.symm, by grind⟩)
  have main : ∀ {l l' : Label}, Valid n b l → Valid n b l' → (∃ m : Move, shp n l' = m.act '' shp n l) →
      Same n l l' := by
    rintro ⟨k, x, y⟩ ⟨k', x', y'⟩ hv hv' ⟨m, hm⟩
    cases k <;> cases k' <;> simp only [Valid, Bool.false_eq_true, ite_false, ite_true] at hv hv' <;>
      simp only [shp, Bool.false_eq_true, ite_false, ite_true] at hm <;> simp only [Same]
    · have := JJ_eq (by grind) (by grind) (by grind) m hm
      simp only [true_and, Bool.false_eq_true, false_and, false_or]; grind
    · exact absurd hm (JT_ne (by grind) (by grind) (by grind) m)
    · exact absurd hm (TJ_ne (by grind) (by grind) (by grind) m)
    · have := TT_eq (by grind) (by grind) m hm
      simp only [true_and, Bool.true_eq_false, false_and, or_false]; grind
  rcases rigid' (by grind) (shp_finite n l) (shp_finite n l') (shp_ext hv) (shp_ext hv') g h with hm | hm | ⟨e1, e2⟩
  · exact main hv hv' hm
  · exact sym (main hv' hv hm)
  · exfalso
    have big : ∀ {l : Label}, Valid n b l → l.1 = false → (n:ℤ) * 9 < tall n l ^ 2 := by
      rintro ⟨k, x, y⟩ hv hk
      simp only at hk; subst hk
      simp only [Valid, Bool.false_eq_true, ite_false] at hv
      have h1 : (n:ℤ) + 1 ≤ 2 * tall n (false, x, y) := by
        simp only [tall, Bool.false_eq_true, ite_false]; grind
      have h2 : (37:ℤ) ≤ n := by exact_mod_cast hn
      nlinarith
    cases hk : l.1 <;> cases hk' : l'.1 <;> rw [hk] at e1 <;> rw [hk'] at e2 <;>
      simp only [Bool.false_eq_true, ite_false, ite_true] at e1 e2
    · have := big hv hk; linarith
    · have := big hv hk; linarith
    · have := big hv' hk'; linarith
    · exact hR hk (by rw [e2]; ring)

theorem perfect_of_params {n a b : ℕ} (hn : n = 4 * b + 3 * a) (h37 : 37 ≤ n) (x y z t s : ℕ → ℕ)
    (V : ∀ i : Idx a b, Valid n b (labs x y z t s i))
    (R : ∀ i : Idx a b, (labs x y z t s i).1 = true → tall n (labs x y z t s i) ^ 2 ≠ 9 * n)
    (I : ∀ i j : Idx a b, Same n (labs x y z t s i) (labs x y z t s j) → i = j) :
    ∃ T : Fin n → Set ℂ, IsPerfectSelfTiling n T := by
  have hn0 : 0 < n := by omega
  have e : Fin n ≃ Idx a b := Fintype.equivOfCardEq (by simp [hn]; ring)
  have G : ∀ j : Idx a b, GTiled (dil n (shp n (labs x y z t s j))) fun i : Idx a b => shp n (labs x y z t s i) := by
    intro j
    obtain ⟨col, base, h2, h2'⟩ := bars hn (V j)
    refine two_level hn0 _ (Sum.map Prod.fst Prod.fst) bar
      (Sum.elim (fun p => mv4 n p.2) (fun p => mv3 n p.2)) ?_ ?_ _ col base h2 h2'
    · rintro (g | g) X Y
      · rw [show (bar (Sum.inl g : Fin b ⊕ Fin a)) = 4 from rfl, ← rect4 (b := b) (x := x g) (y := y g) (z := z g) (fun r => V (Sum.inl (g, r))) X Y]
        constructor
        · rintro ⟨⟨g', r⟩ | ⟨g', r⟩, h1, h3⟩
          · obtain rfl : g' = g := by simpa using h1
            exact ⟨r, h3⟩
          · simp at h1
        · rintro ⟨r, h⟩; exact ⟨Sum.inl (g, r), rfl, h⟩
      · rw [show (bar (Sum.inr g : Fin b ⊕ Fin a)) = 3 from rfl, ← rect3 (b := b) (t := t g) (s := s g) (fun r => V (Sum.inr (g, r))) X Y]
        constructor
        · rintro ⟨⟨g', r⟩ | ⟨g', r⟩, h1, h3⟩
          · simp at h1
          · obtain rfl : g' = g := by simpa using h1
            exact ⟨r, h3⟩
        · rintro ⟨r, h⟩; exact ⟨Sum.inr (g, r), rfl, h⟩
    · rintro (⟨g, r⟩ | ⟨g, r⟩) (⟨g', r'⟩ | ⟨g', r'⟩) X Y h h1 h2
      · obtain rfl : g = g' := by simpa using h
        rw [rect4' (b := b) (x := x g) (y := y g) (z := z g) (fun r => V (Sum.inl (g, r))) X Y r r' h1 h2]
      · simp at h
      · simp at h
      · obtain rfl : g = g' := by simpa using h
        rw [rect3' (b := b) (t := t g) (s := s g) (fun r => V (Sum.inr (g, r))) X Y r r' h1 h2]
  refine ⟨fun k => region n (shp n (labs x y z t s (e k))), perfect_of ?_ ?_ ?_ ?_⟩
  · exact fun k => region_piece hn0 (shp_finite _ _) (shp_nonempty (V _)) (shp_conn (V _))
  · exact fun k => region_frontier hn0 (shp_finite _ _)
  · intro k
    obtain ⟨g, h1, h2⟩ := (G (e k)).toTiled hn0
    refine ⟨fun i => g (e i), ?_, fun i j hij => h2 (e.injective.ne hij)⟩
    rw [← h1]
    exact e.surjective.iUnion_comp fun i => g i '' region n (shp n (labs x y z t s i))
  · intro i j hij g hg
    exact hij (e.injective (I _ _ (shp_noncongr h37 (V _) (V _) (R _) g hg)))

/-! ### Middle orders: parameters from a table, checked by the kernel -/

/-- the label of piece number `q`, with parameters read off the digits of `N` and `M` -/
def tabLabel (b N M q : ℕ) : Label :=
  if q < 4 * b then
    let w := N >>> (21 * (q / 4))
    let x := w % 128
    let y := (w >>> 7) % 128
    let z := (w >>> 14) % 128
    match q % 4 with
    | 0 => (false, x, y)
    | 1 => (true, x, y)
    | 2 => (true, y, z)
    | _ => (false, z, y)
  else
    let w := M >>> (14 * ((q - 4 * b) / 3))
    let t := w % 128
    let s := (w >>> 7) % 128
    match (q - 4 * b) % 3 with
    | 0 => (false, t, 0)
    | 1 => (true, t, s)
    | _ => (false, s, t)

/-- a number that agrees for labels of congruent pieces -/
def code (n : ℕ) (l : Label) : ℕ :=
  if l.1 then 2 * (128 * min l.2.1 l.2.2 + max l.2.1 l.2.2)
  else 2 * (128 * l.2.1 + (if n % 4 = 0 ∧ 8 * l.2.1 + 4 * l.2.2 ≤ n then
    min l.2.2 ((n - 8 * l.2.1 - 4 * l.2.2) / 4) else l.2.2)) + 1

theorem code_same {n : ℕ} {l l' : Label} (h : Same n l l') : code n l = code n l' := by
  obtain ⟨k, x, y⟩ := l
  obtain ⟨k', x', y'⟩ := l'
  obtain ⟨h1, h2⟩ := h
  simp only at h1 h2; subst h1
  cases k <;> simp only [code, Bool.false_eq_true, ite_false, ite_true]
  · rcases h2 with ⟨rfl, rfl⟩ | ⟨h3, -, -⟩ | ⟨-, rfl, h3⟩
    · rfl
    · exact absurd h3 (by simp)
    · split_ifs <;> grind
  · rcases h2 with ⟨rfl, rfl⟩ | ⟨-, rfl, rfl⟩ | ⟨h3, -, -⟩
    · rfl
    · rw [min_comm, max_comm]
    · exact absurd h3 (by simp)

/-- boolean form of admissibility, together with the exclusion of quarter turns -/
def okB (n b : ℕ) (l : Label) : Bool :=
  Nat.ble 1 l.2.1 && if l.1 then
    Nat.ble 1 l.2.2 && Nat.ble (4 * (l.2.1 + l.2.2) + 1) n && Nat.ble (l.2.1 + l.2.2) b &&
      !(Nat.beq ((max (max (4 * l.2.1) (4 * l.2.2)) (n - 4 * (l.2.1 + l.2.2))) ^ 2) (9 * n))
    else Nat.ble (8 * l.2.1 + 1) n && Nat.ble (4 * (l.2.1 + l.2.2) + 1) n && Nat.ble l.2.1 b

theorem okB_valid {n b : ℕ} {l : Label} (h : okB n b l = true) :
    Valid n b l ∧ (l.1 = true → tall n l ^ 2 ≠ 9 * n) := by
  obtain ⟨k, x, y⟩ := l
  cases k <;> simp only [okB, Bool.false_eq_true, ite_false, ite_true, Bool.and_eq_true, Nat.ble_eq] at h <;>
    simp only [Valid, tall, Bool.false_eq_true, ite_false, ite_true]
  · exact ⟨⟨h.1, by omega, by omega, h.2.2⟩, by simp⟩
  · obtain ⟨h0, ⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
    refine ⟨⟨h0, h1, by omega, h3⟩, fun _ he => ?_⟩
    have h4 : ¬ (max (max (4 * x) (4 * y)) (n - 4 * (x + y))) ^ 2 = 9 * n := by
      intro h5; rw [h5] at h4; simp at h4
    apply h4
    have : (((max (max (4 * x) (4 * y)) (n - 4 * (x + y)) : ℕ) : ℤ)) =
        max (max (4 * (x:ℤ)) (4 * y)) (n - 4 * x - 4 * y) := by omega
    rw [← this] at he
    exact_mod_cast he

def tabCheck (n N M : ℕ) : Bool :=
  let a := (4 - n % 4) % 4
  let b := (n - 3 * a) / 4
  Nat.ble 37 n && Nat.beq (4 * b + 3 * a) n && (List.range n).all (fun q => okB n b (tabLabel b N M q)) &&
    noRep ((List.range n).map fun q => code n (tabLabel b N M q)) 0

theorem tabCheck_perfect {n N M : ℕ} (h : tabCheck n N M = true) :
    ∃ T : Fin n → Set ℂ, IsPerfectSelfTiling n T := by
  simp only [tabCheck, Bool.and_eq_true, Nat.ble_eq, List.all_eq_true, List.mem_range] at h
  obtain ⟨⟨⟨h37, hn⟩, hv⟩, hr⟩ := h
  replace hn := Nat.eq_of_beq_eq_true hn
  generalize (4 - n % 4) % 4 = a at hn hv hr
  generalize (n - 3 * a) / 4 = b at hn hv hr
  have hinj := List.inj_on_of_nodup_map (noRep_nodup _ _ hr).1
  let pos : Idx a b → ℕ := Sum.elim (fun p => 4 * p.1 + p.2) (fun p => 4 * b + 3 * p.1 + p.2)
  have hpos : ∀ i, pos i < n := by
    rintro (⟨⟨g, hg⟩, ⟨r, hr⟩⟩ | ⟨⟨g, hg⟩, ⟨r, hr⟩⟩) <;> simp only [pos, Sum.elim_inl, Sum.elim_inr] <;> omega
  have hposi : ∀ i j, pos i = pos j → i = j := by
    rintro (⟨⟨g, hg⟩, ⟨r, hr⟩⟩ | ⟨⟨g, hg⟩, ⟨r, hr⟩⟩) (⟨⟨g', hg'⟩, ⟨r', hr'⟩⟩ | ⟨⟨g', hg'⟩, ⟨r', hr'⟩⟩) h <;>
      simp only [pos, Sum.elim_inl, Sum.elim_inr] at h
    · obtain ⟨rfl, rfl⟩ : g = g' ∧ r = r' := by omega
      rfl
    · omega
    · omega
    · obtain ⟨rfl, rfl⟩ : g = g' ∧ r = r' := by omega
      rfl
  have hl : ∀ i : Idx a b, labs (fun g => (N >>> (21 * g)) % 128) (fun g => (N >>> (21 * g)) >>> 7 % 128)
      (fun g => (N >>> (21 * g)) >>> 14 % 128) (fun g => (M >>> (14 * g)) % 128)
      (fun g => (M >>> (14 * g)) >>> 7 % 128) i = tabLabel b N M (pos i) := by
    rintro (⟨⟨g, hg⟩, r⟩ | ⟨⟨g, hg⟩, r⟩)
    · have e1 : 4 * g + (r:ℕ) < 4 * b := by omega
      have e2 : (4 * g + (r:ℕ)) / 4 = g := by omega
      have e3 : (4 * g + (r:ℕ)) % 4 = r := by omega
      simp only [pos, labs, Sum.elim_inl, tabLabel, ite_eq_left e1, e2, e3]
      fin_cases r <;> rfl
    · have e1 : ¬ (4 * b + 3 * g + (r:ℕ) < 4 * b) := by omega
      have e2 : (4 * b + 3 * g + (r:ℕ) - 4 * b) / 3 = g := by omega
      have e3 : (4 * b + 3 * g + (r:ℕ) - 4 * b) % 3 = r := by omega
      simp only [pos, labs, Sum.elim_inr, tabLabel, ite_eq_right e1, e2, e3]
      fin_cases r <;> rfl
  refine perfect_of_params hn.symm h37 (fun g => (N >>> (21 * g)) % 128) (fun g => (N >>> (21 * g)) >>> 7 % 128)
    (fun g => (N >>> (21 * g)) >>> 14 % 128) (fun g => (M >>> (14 * g)) % 128)
    (fun g => (M >>> (14 * g)) >>> 7 % 128) (fun i => ?_) (fun i => ?_) (fun i j hs => ?_)
  · rw [hl]; exact (okB_valid (hv _ (hpos i))).1
  · rw [hl]; exact (okB_valid (hv _ (hpos i))).2
  · rw [hl, hl] at hs
    exact hposi i j (hinj (List.mem_range.2 (hpos i)) (List.mem_range.2 (hpos j)) (code_same hs))

/-! ### The remaining orders 10 to 128: tables, checked by the kernel -/

theorem good_tab {n N M : ℕ} (h : tabCheck n N M = true) : Good n (n + 1) := .one (tabCheck_perfect h)

/-- table check for consecutive orders -/
def tabRun : ℕ → List (ℕ × ℕ) → Bool
  | _, [] => true
  | lo, (N, M) :: l => tabCheck lo N M && tabRun (lo + 1) l

theorem good_run : ∀ (lo : ℕ) (l : List (ℕ × ℕ)), tabRun lo l = true → Good lo (lo + l.length)
  | lo, [], _ => fun n h1 h2 => by simp only [List.length_nil] at h2; omega
  | lo, (N, M) :: l, h => by
    simp only [tabRun, Bool.and_eq_true] at h
    have := (good_tab h.1).trans (good_run (lo + 1) l h.2)
    rwa [show lo + 1 + l.length = lo + ((N, M) :: l).length by simp only [List.length_cons]; omega] at this


theorem block10 : Good 10 22 := by
  have small10 : cert 10 4 29 0x1333 0x1a489200
      0x240600c0000081210861244721c04000031004102441210872240311846000830004002483218861244311c0400000200410
      0x6886884c84434434c8688688688443 = true := by
    decide +kernel
  have small11 : cert 11 3 37 0x146 0x89240000
      0xa00004028c7210c0100c0218870144000441011414154631cc540100500ca104852280601040200400
      0x2050242409082242281090288 = true := by
    decide +kernel
  have small12 : cert 12 3 38 0x543 0x492449200
      0x1d03410c3200c041cc8224401144020008014073208430080300471200520c03100001008421c8802443014400
      0x44029100a21044a011280290250 = true := by
    decide +kernel
  have small13 : cert 13 4 29 0x4333 0x36da489200
      0x18c330c841240a3288a118871180300040300800244a21c8a00c0421847000831004000c87200831244a2184a00c07000400184620c831248a1280700c00200400
      0x688443688458458443688458458458458688458 = true := by
    decide +kernel
  have small14 : cert 14 4 27 0x5333 0x1b6da489200
      0x190b42ccb218c340cc520080400c01244822c0800c0610c4000c80220451240822c8b1004600c000248622c4812403214460004020c000184b220852240b1180300083100400
      0x6884c84584c84584c84434c86884584c84434c8688 = true := by
    decide +kernel
  have small15 : cert 15 4 86 0x5433 0xdb6d2489200
      0xd08301084288b430cc100c6214c51280811c040004000c80200c530c802280b230cc11888124c7000430144001c8b1308c018480108310c0020040028880304c00c0811c8510043200800
      0x2c24586504c821a4c82832d02d02d021a458642283458 = true := by
    decide +kernel
  have small16 : cert 16 5 95 0x43333 0x9246da489200
      0x308d3284d13409028c73248710cc620c8411800100c020c000248323486228460344d01c4a00c40200430000c01c8a2348d10c8412847124001008600c000248020c86228460348d1340a00c47100430000c0348d128490184a21c842180020c4010c000
      0x7110d112344350868c0d111c4434448d10d421a3034447110d181a304688 = true := by
    decide +kernel
  have small17 : cert 17 5 83 0x53333 0x49246da489200
      0x34210b4390e3308b3248e12c4631883220451004040cc0300830380b020000248e2384e02c0302c48114480004620c802000c1388b2244e00c882184b0200300083100400184020c892188c2384b1380b00c03120001000910083218892308e1380b0200301843100400
      0x468871111a21a2234608d10d111a3034607110d181a22468868c0d1123443460 = true := by
    decide +kernel
  have small18 : cert 18 5 61 0x63333 0x249246da489200
      0x24cc519495250c23d4c43d0f3014340100300833190321886130492244f030001240600c000248f13c86224430304f0300900c43200801000312480218832308f1304f0300302449000400184f230892304303c4f030090004620c802000311883200801248f23c4f0300303049124000
      0x1a2234448d10e221a84350868c0d111a8434448d10d181a22344468c0d1823443460 = true := by
    decide +kernel
  have small19 : cert 19 6 109 0x433333 0x16db246da489200
      0x18c33188030c8023c90334cc2344a10c101400d028070184a3248310040030902404d1400d0240310c862248a118402180010c0003c4912890234900240c134061180300087210831004003c47228902349000084218491304d024031180010c0003c4a2408d2305002403110872244d000861180010c0003c472408d2288c12403118500244d000842180010c000
      0x2c6888ea2234458ea2256888d116c6888d1a235488ea223468b1a22c6888d1a2344595a2234688d1165688 = true := by
    decide +kernel
  have small20 : cert 20 6 94 0x533333 0xb6db246da489200
      0x3cc54210b4450e4305123891124461248c324c620c831010630cc03008013c0c0240600c0003c482448e22c8c118110380912c0300085218431004003c4b2448e23051018052208e0244b0008610c4010c0003c91138510380b00c4c2248b1204800c0620c802004003c512388c1440e0180b2244b00c4300088218452004003c91144091380b0304c224862184800c0320083100400
      0x8d11635488ea225688b1a2234688d1a23a888d1a2344595a22c6888d52234688ea2234688d522c688b1a223468 = true := by
    decide +kernel
  have small21 : cert 21 4 101 0x6555 0x36db692489248000
      0x154a4014043d1052d4b314c5400c02285034090128852144013c0a014000150b428cb21480400c533cd0440901140b1400b014402004002910440cb314c54288b10040400c023c901400b0140521840000ca4150043d1032ccb23c502400b014063188a10085100400
      0x4c84584c84436886884c84434c84434c84c84c84436884584436884c8443688 = true := by
    decide +kernel
  exact
    Good.trans
      (Good.trans
      (Good.trans (good_cert small10)
      (Good.trans (good_cert small11) (good_cert small12)))
      (Good.trans (good_cert small13)
      (Good.trans (good_cert small14) (good_cert small15))))
      (Good.trans
      (Good.trans (good_cert small16)
      (Good.trans (good_cert small17) (good_cert small18)))
      (Good.trans (good_cert small19)
      (Good.trans (good_cert small20) (good_cert small21))))

theorem block22 : Good 22 34 := by
  have small22 : cert 22 4 103 0x6655 0x1b6db492489248000
      0x1940515004411034551229052314632c9012cd10144b02c46000c00008012d4a3194b4014041905341103454c21880200c01404b044910144002c460010032d064411032cd121880218c5128501309102c05000400410a42cc6300c0215004188013086140d01449102c0502c400
      0x6882d02c22d02d06422c26502d02d02c22c221a6502d02d065068821a2c26502d0 = true := by
    decide +kernel
  have small23 : cert 23 4 106 0x6665 0xdb6da492449248000
      0x154b530cc41900400c05455144492318c02004622c8b1445203006000061454b515405450b314cc4190040080344cc244522188b1301200046000061454b5191241540414c0531113449212ccb218462304c0181200080100003150b44512300c620080418cc344921184c1440c200460000c0
      0x6810d16816116880d16886116816116810d10d16116886816110d16880d16880d10d1 = true := by
    decide +kernel
  have small24 : cert 24 5 118 0x66444 0x92491b6db492249000
      0x494c3410e2404c529083288c11944410c62104050080400c0148d2251141500e00008128060394c451465294050100310c6219083288c120524489435054038ce03890128002000410046038c4228c63105224854338540204e0388a22800300002004604892150d0338442204c3388a218c0300841004e0001402806018c8130ce238403108a2008414892150d03500e0000a000460
      0x89911a2234444585191110d181c6888d11132222c444388b0a16118c44434630888e34428438887116118c4443 = true := by
    decide +kernel
  have small25 : cert 25 5 131 0x55447 0x49246db692449200000
      0xa415082108933d10240cc21c40410c03008015114354950484c0000e144050250c354ce4490441cc04108032094244d513489130150440e11040000801141432c893408d300c5114c7200942301504412100400384a1141032cd53408920080100c5210c9150951540e130000440511404641956554961d45401843014c52911520c425114254d50484f43c913384e030c512c8a11c0040040300800
      0x461189911a22340a30340c7130620ca10b5087022d421c08b4606a320231c6114607034540ca8c88983132222c4458 = true := by
    decide +kernel
  have small26 : cert 26 5 115 0x66554 0x249246db6d2491249000
      0x15454414b52d14450d553d10328c030140418c02144f1188b12c94154950448f024001000502d14341555590a528d1419103010031540518cb25046254912144f03c5502c402240010005028c432500415144391124050300862308b100d433c1515416200440184a0000a300c54010a4008623086118d4450d5154162390f04490140c01100b1280002cc5300c022c8f25055354913148413c4a1004600015030110
      0x1181a85850868c0e20cc6818887110d181a84381171a05031c6111133022d18c408b0a331846045a31811a2818d42c2063 = true := by
    decide +kernel
  have small27 : cert 27 5 173 0x66654 0x1249236db692491249000
      0x115194a4314b30140414c03191043ccb21891254d52545645d4f1540f0184b100801140002c0650140400c6445553549645d504290f331512544b23c4622c5503c050184b014c02004002ccf4250531112531465014030115454cf359512549513c4612c4b200801188b3540f0140002c1543d0f240cc315063184a22d003008010106254d52545205c0c018000404c13c8a310c4200d035495158d11248b130160480011800018402
      0x10b42068c6110634446a068c61110b46340c68464211a2232a34098d08d02216a308c6421194606a340911a8c226342161031a = true := by
    decide +kernel
  have small28 : cert 28 5 179 0x76555 0x9249236db692489248000
      0x1996535976498f5590a5450c428d631547444c040180500c023c9625c570480b0304a2484601440014c5200504315751d52540d625d1734480514c0400c02404542d0b3309503c1712c4a01485100450000b40106440cb354d625d1245c4a214c03008013c16044921280b1144521400015114010c42cca214c034485254d625d103484f058171280502c45100801000a459114150b3288530100314953589035c5212c45144802004f0580a014000
      0x8886e22132235088d108b81181a21c46311321a2228588d10d42118c468845c0a321a3022e046309c22264346045c0a32142c3888 = true := by
    decide +kernel
  have small29 : cert 29 5 157 0x77555 0x492491b6db692489248000
      0x1162980615855594f5618a5310a315005010035916345113608722845338851445104c98160002140c000400458a661856019653d4a5450c4150a3014550116458d13609321c80214c0314511440e260580284503000100164449834cd82290a21511438c7300c040080128511605804c0c014052144001cc0329054010f45913360d82288a138c521451244581601303005000801001644491460d331cc0315004008a4288e3148512851160981600c01413000400
      0x46885191132142c231846071161464468844471a2118c230388b1110d181a8c889908c61111c68850b1132142c4443463113222642858 = true := by
    decide +kernel
  have small30 : cert 30 5 149 0x76665 0x249248db6da492449248000
      0x451864992535465318662d07300c0601404191716158460d92405234c8d22c40230c7200461480c018000640b515525490055c5856118264c03190040080140533489804c0c034cc228470000c41cc62145752d515611342c47430cc21940401403008015c583609804c0c0351234892100063188511c11431465014045cd256158448cb12d0c3309215c582489804c0c018c62144700005400c02004c44d0642ccd20080414c7200d7344d82605943012248530640003046100470
      0x1a2235086818d111a30350111a21c45a0635086a10d181a2238880d18e221a84344468891a21a3034446a10d181a22388868181c458463444 = true := by
    decide +kernel
  have small31 : cert 31 5 163 0x77665 0x1249246db6da492449248000
      0x135611964d9a5318560140401865310d5190c344cd2508c14d003008721847360d814859068870000e00054049935318d54d05619405010066118365942694c444c72184c300c02190011ccd260521641a21c000304e0500d5450752d145611836552334c0500c041cc64608c2188c14c92160191480d000400008701c58460d9548d45355141d4b434c0500c0400864309821cd914c921600c1480710040018870341834c9944d1a24c4c148cd2684642ccd41c871008010100318d202c19000060
      0x888e308a8581132226604c846350b1034508cc6114233026423188995191022e04ca8c842168466264409950321465085a30340c6a321031a8c1 = true := by
    decide +kernel
  have small32 : cert 32 5 218 0x77765 0x9249236db6d2492449248000
      0x4d8c6495a61d806014641d4d565524651a36c87300c02010d438cd2509a154d31304e0541b0144700007200536494c61d4d501805190041d99565124699531cce3509a3350d24c4c1685b200c0214472004e01c000541b04d8c6495a635406014641d47665524651a3350e31cc0301153508d24c5a16c851304e0541b0008700007200595495334d0e42d40400c55014741cce2548e3008721c531385946459068db2480011800034004510d41d0e364d92645336d0732c9221494134540340716c003004001c002
      0x2234216a344031a11a22328c0d468111a2634042d031a85a00c68c68085a11a2216846540ca3035182a10d460a8585086a068c65006350b4088d40ca = true := by
    decide +kernel
  have small33 : cert 33 5 235 0x87666 0x49249236db6d2492249240000
      0x135399b76d95631d4719c863553450db56d0d40180501c0400cc31907518c62309a26cd426c4d1185516c15034060008010019649866319b5194e50180519194689556cd5330924310f31887300c0400801481a0509b154461384c01800018c654d4d521062510e438ce2655a26d1b36c4d150d4254471010010140300800501b038080655a44d5443906350db3210e3010c51940500c620054238802345a2545b16c000500e01c480010654d4d501463510e4210031894338ce200995689b46cd5134540509b16c000004e01c480
      0x221c7110888d464270888b0e22142c22e04cc0a10da3028c84438e221162344488b0d181421a6448d109911a3023038d10d111162346068c11161181a2c4 = true := by
    decide +kernel
  exact
    Good.trans
      (Good.trans
      (Good.trans (good_cert small22)
      (Good.trans (good_cert small23) (good_cert small24)))
      (Good.trans (good_cert small25)
      (Good.trans (good_cert small26) (good_cert small27))))
      (Good.trans
      (Good.trans (good_cert small28)
      (Good.trans (good_cert small29) (good_cert small30)))
      (Good.trans (good_cert small31)
      (Good.trans (good_cert small32) (good_cert small33))))

theorem block34 : Good 34 46 := by
  have small34 : cert 34 5 173 0x77668 0x249248db6db492489249000000
      0x394755990621955551c6714d454d42711c334c050080400c06190631c881005b254141701a1348e0384800015539546399a61d405218040195454dc5710d41906300c7234cd2008e1204016c94270dc068550381412000055553715c36906538d4420cd5350640140400d526c472708d254060545c034002004f100071554d47148335465190050100354db170dc2690e354944544d2008011c8f11c550181c0000d06dd4739d664d47701c05010066d5b47194368cf62186518c64315443907230c0230403185314c9b1349c0688d0000011c140
      0x1111a3184606222e344408b8990118d08ca22381331321460a8c85017026626420634606a06540cc4c81116a065181a81951911845460c6818d02846540c888b = true := by
    decide +kernel
  have small35 : cert 35 5 209 0x88766 0x1249248db6db692492249240000
      0x67558e701d57354d619806015b76d5c475964390e358d5574c0418c65210036c5b070902588824c141384d00080118081001b719ce755c07559b5711d6590d60106601805354631948400ce438d635550200882504e1205b16c1c274d624c001180d000006558863d9556d5b458dd6550e318c843d4f4014042140300952544e274dd26c130205d13c462004c0180005100539485211b56cdc4555530100320ce43cdb2544823c9526c0d1501d138002180011c400194e571565391b3511c454cf30100320c0521151344823c8716c9b050152744021800138000
      0x620e34442d022268c60a11c45885a10a60c68444388b06262264142385a11160c6110a35190428d111c4c889906260889a30331a10a6118c28c822266260c0d4298 = true := by
    decide +kernel
  have small36 : cert 36 5 253 0x57888 0x9248db6db492492249249000000
      0x7cdd4550d43cc8420c0400c827c9025cd72705f0144c150570004003c0021c175415c6518853d8061d805011f474cf47157460c8440c8300d8174952404815c1d1700f01c102000820080121d5601cd755d0635486018057d1d7515c6715f360d743d1032140420c7400c82548d2008517c1d1345c254401601002000021d5735c0701986215c7418867d1d6715745cd75210f53d0f30080301473011f3405c1709425c5507008134000348521400141d5721dc755906758f55d55401005218070180314cd41d4547d5d470d4340801144c320802609d2505c170000140c1500c0
      0x8d108c61a84350844468c6234422238d10e221a84444350871a21a22468888b0d18110e34606a10a10da8446884438a10d464344450b11a2110e221c8d108b12344221c = true := by
    decide +kernel
  have small37 : cert 37 6 233 0x776665 0x5b6db649248db6da492449248000
      0x198054d4d6018e5655944d9f665a051d4d448d323494460de17cdf264a0419051010c31c803305807c1314819114c023006000001198054d8d6018e5655947d9964d6051d4d430d234c94419053010d21c803785807cdf27c20460cc164931481910085130060000014d18331585495a4010531940500803795927d1f364602188513507430c01781217c532601303000048cd2304704d053654d41d1a4314044d4650140360d927d5f47ce02780c07c591601304845148d32304701880030cd200801615347d4c5495a401053194051d003649e07d1f37c602484c04c9916013060c5148cd23047018800350c3008016112349193348d4190b30105300803645e07d1f37ca015c100649324c4b0188c11840100060
      0x1854c688b288d10ea303a8c0d586c61161531a06ca2346b1110d532b0a1ae045a22c6ac06b42168d81ab0868d118a8c75181a3446a911aa606a911aa4468d81a14c68d12b4606a91056a1b1a05a22c68d82c681 = true := by
    decide +kernel
  have small38 : cert 38 5 278 0x7777a 0x249248db6db492491249240000000
      0x5551629805019f6619f4611c5394e354d82390751d00400c021cd12289111c5f2605f17c1c360110004001c18539915390757d9f57d1f35587601805010031d11328ca200983609f27c55444981444011c5f060110000707d5f661916394a6014751d00661554391133880428c720080360df37c9f171182605f0600e11c510004001c1563987601805455857d5f4718a54518460c740111300c721cdf3609f27c4e2445817c1801c4024400100070460e91e409021f9621f87dd592a0a71d80601d1761d567d5c639985455f4550a539074010057cd837c982704031cca21c4e3448e154550700e00047000002
      0x2340c61181a31a2234408d18d031a04468c6888d102346340c6818d110346344461111a30346340c68881a3034634088d111a31a0634408d18c231a0634446118d11034634088d1 = true := by
    decide +kernel
  have small39 : cert 39 5 278 0x88977 0x1249248db6db692492489249200000
      0x1877d4f781e0601c7621487455867d0f6615847cd032111460c050107301803208f140a02649804017180600008711c001000e759de781a05018052187701d162148465905011031cd84450820090260c037d1f35d602804f16017164a001c5001c00100187221086609741d761d9063d40801407018857d9f47960881d655d004410947cd7220d8344c0300402408927c9f1584f18018000080205104180501896011f57d1e281a03619745498564d053d10324c722147400c02004e1585e138a003c0005c0712017661476019064148540c8424df67d1e2816033d1745499338961385e11c8710140400c02004f00017080080
      0xa10cc6128588506634085190a38ca11a20851981a2234508d46418838ca0626232844432227190a22198133131084e14c18c285851a2234418d05086508e32842c28ca0a1623441503 = true := by
    decide +kernel
  have small40 : cert 40 5 278 0x67999 0x92491b6db692492489249248000000
      0x654f41d50524e2284d647d5f42500501003009b3489232489188521649917c190241000040065a157d90649404018951d8056d5233d18434802188931900364e147cdf264621485627c160000f024401181066e1874a0f701c062600819e2885df67d5f4654f47cd6458c932556641464010021d80500d923cd027c99188491405f058100240720040001db84a09802228619f77d9f52558559cf63d4063dc6719805891837cd04650032500418c02248f23cd623c590845f2605f0005201849000098621f83e0081de1635d677dd2685586615f40100725806014953d0f559193009231909300e233c9627c9f1405807c1613c000004621c460
      0x88b0887234444c84e111161a84344488b08b11c4428c84c88d111111c68871108b11181b4607110a161a2244c84c88d182221b46050b09911a84266088871321a2246886888e22118c221c = true := by
    decide +kernel
  have small41 : cert 41 5 190 0x68999 0x49248db6db692492489249248000000
      0x5490653d4948d215615a480c0200d130108368e115ca0260491840f1600f0240f218801001160192725c076de175da0681515014862140448d835d5a4451122500324c828d21080e0280521604915c980480022400100087261776a1188e0f681e065d80601ce7020662100569515216353ce045d17324c043900300a306c20380a01685215c9202411224891004008e12881da85dd17198980200769097399764940625095014046d61581a0480d1300d1420c92689225ce0280510241718017000461008e1001a802088460f78d587822078180725867018054592525494011a484d766960400d243cc6300a308498360a01685b03c911480920048124000
      0x46884cc08872264468868c0a10d46444c84438d182221a3188d108872221a21c4c89110d46422234e111a2226444436889116146434604e10888d18c38884c88a321c44284368c08b1118c44c8 = true := by
    decide +kernel
  have small42 : cert 42 6 169 0x887766 0x2db6db6492491b6db692492249240000
      0x89da74de35919e64188601c7535c77395a4595d36194401864014e33908354db238871548e1892218ca30756436854070070504e000c0200400010822180601c0535c77418e54dc75618e469da4595d3799d589e248d63291a431915338ce25108300c021c401010826ca218c1c050552685401c000384e0899648d5c5911e44d874198d535883515536d8f474dd200c021940401805701408ce3290640544d1745025c8e02080038c011c4806da258d9b5911e44d56451a3374dd21d082198e31d48354d51358f43557200c020140401871701408c9d190640344004080138080715b48d155915541940439403014846ce2150e33909e2188613907338c02389626c5d0386403806050560004006d1b38d23391642714e255543550e31940439403014021886139073210e158a21505b178a40380607416000400
      0x7610991623588ab310b0b08d0e2a5c08d11a21d899aa0a438a9702a6068d11a22c6a981aaca11d2a075420b0ac688b0b56074a11d888762219a8465510b560650b1d28435a81d2226a911942c36309aa6035c42b28474c419544aca81aa60 = true := by
    decide +kernel
  have mid43 : tabRun 43 [
      (0x108020c282061808202042060410202061c084020c1830414203, 133)] = true := by
    decide +kernel
  have small44 : cert 44 5 283 0x77aaa 0x9249236db6d2492492249249240000000
      0x799b5299466100400c062940595a528962488c74514e438ca2945e160db2881426c141285101cc0000870004766d4e689986515b32954444c0600c0529004792548962388802005121cc726c9b088581880a01c5103840002479624e91e25779e29622280211801ca71da56951476da256d545459b445006290a50140444ca360c0328a52942236ca21509e038581500710040228000965e9524a9025e801d482a008962576de26895b695116615b40140445c7701875298e54518344ca31d00328a52946236ca20508a1445b1601100000200470965496e5b84600801ca9024789625745db78987651477398a501804450051d25594d866d62400c02449131cdb46c9b388a2194111605b0440a12807200400
      0x4630888e221c68846311a22221c4435191110d464222388868c6226422238d10a10e22c44584630a10e26423188d11110e344285844471a2118c23188d10a10e264222350b08c62221a84344471a2222c28c8 = true := by
    decide +kernel
  have small45 : cert 45 5 353 0x88b99 0x49249236db6da492492489249248000000
      0x1d7699a5219160180549c9701c84011944548595e5589a4490c8300d93411032492168402245a29462244a407014024001001160189701c8651e57899c771545211946590401003014b500a55946229124320c9264d03245a2701a144a404854024001001aa4a9096e538224090209a02a5895e2a925c82e00721dc74dcb601406719364d4b4215b54d25671193916449492268a4340c8300c04008019465068492445d024520240009614865cb872087715a641d1601c96020060165694e2491e45254944540400d1474e2224d944880148c92009a2945907064020000205314014851c082e0b796257699c871d262540701896959c58924565114251150140494dd348c9300d22004812480268a51889c190080001904c500
      0x181a4446888e26414232a30626232828438ca0620ca8c42134630620e32846502234888cc09911331070868c09a8c821471a2210d42135190604d464181a50871908a11a8588584a10e16828588d11084d4641423 = true := by
    decide +kernel
  exact
    Good.trans
      (Good.trans
      (Good.trans (good_cert small34)
      (Good.trans (good_cert small35) (good_cert small36)))
      (Good.trans (good_cert small37)
      (Good.trans (good_cert small38) (good_cert small39))))
      (Good.trans
      (Good.trans (good_cert small40)
      (Good.trans (good_cert small41) (good_cert small42)))
      (Good.trans (good_run 43 _ mid43)
      (Good.trans (good_cert small44) (good_cert small45))))

theorem block46 : Good 46 58 := by
  have mid46 : tabRun 46 [
      (0x183021030304200850204285040c10208100830e081060210283, 6357249)] = true := by
    decide +kernel
  have mid47 : tabRun 47 [
      (0x30e0820102141020a18102120420702103010620104040c2030214281, 517)] = true := by
    decide +kernel
  have mid48 : tabRun 48 [
      (0xa1818310082850810301061c1040e04204060c182080418404082820214081, 0)] = true := by
    decide +kernel
  have small49 : cert 49 5 407 0x88bbb 0x49249236db6da492492489249249200000000
      0x2174d5672dd06a5e946da6699406218070140478d636d5344c8b52d0b300c02a4a907926398610785e24c5602c8b1004b00029785cb759de6a5a957953521566014b601c06a4e92411b49921284d632ccb20108400c0200611a456258660780004c0b1201ea5a8ba02809a66989a9e84e219021692e48801c8621d0621537851b76d9b5a529399e6699535788b42cd32018050100320a13a456458e62845e02c561980022c13000400229e942a6a6e9e85a6699a138028082e488025674d9e76d9352d8052dc0701a9779666996644d2936d1e3988b4008850100358d31208b34c9e2782616c6602c4004c0012029a5a9ea9a5b9225372e9092e00901c0a020875a2987a267999e6795b79966459934018b64d4042d4052108378de26d2639880320533008b258a906c661780010013040480
      0x44435086a32118c46884606a16234444c88d11110d111c6888d108c62221c6885191110e22c444344471162344230350871162221a31888871321181c4c888b1110d421c44350871a21181a8438990a321421c4c84447110e2642303 = true := by
    decide +kernel
  have mid50 : tabRun 50 [
      (0x40e0c30404084810c14205061030302083810c0810602081050208401, 8405508)] = true := by
    decide +kernel
  have mid51 : tabRun 51 [
      (0xc10205041030204180810424085020820804101810a1c1840a0c3060618285, 386)] = true := by
    decide +kernel
  have mid52 : tabRun 52 [
      (0x85010a1c182100418904181840a041860c14204041040304080820c042070210283, 0)] = true := by
    decide +kernel
  have mid53 : tabRun 53 [
      (0x30e04188041820404140840e083050818083042408606143020410182, 35435594242)] = true := by
    decide +kernel
  have mid54 : tabRun 54 [
      (0x428086060c102021038206101050804285040c40104180830a04181020c381, 10584450)] = true := by
    decide +kernel
  have mid55 : tabRun 55 [
      (0x142830c0828304043040a1408108201830e0818902085010810184020c2880214301, 390)] = true := by
    decide +kernel
  have mid56 : tabRun 56 [
      (0x188040c48108241031408307040c20208200850c0c207021410108040850e0c3040814183, 0)] = true := by
    decide +kernel
  have mid57 : tabRun 57 [
      (0x428083040830104182020c14102100430604143810a14084100c3840214181, 34636612228)] = true := by
    decide +kernel
  exact
    Good.trans
      (Good.trans
      (Good.trans (good_run 46 _ mid46)
      (Good.trans (good_run 47 _ mid47) (good_run 48 _ mid48)))
      (Good.trans (good_cert small49)
      (Good.trans (good_run 50 _ mid50) (good_run 51 _ mid51))))
      (Good.trans
      (Good.trans (good_run 52 _ mid52)
      (Good.trans (good_run 53 _ mid53) (good_run 54 _ mid54)))
      (Good.trans (good_run 55 _ mid55)
      (Good.trans (good_run 56 _ mid56) (good_run 57 _ mid57))))

theorem block58 : Good 58 70 := by
  have mid58 : tabRun 58 [
      (0x183040a0c1821204102021c1030a041820c0418804142820c1420606102010210202, 14779015)] = true := by
    decide +kernel
  have mid59 : tabRun 59 [
      (0x20704142820c0c185021028602144040e040870604102020c4820c1820310043870c14203, 259)] = true := by
    decide +kernel
  have mid60 : tabRun 60 [
      (0x60c04289080c481062c085020830404105010804086100c3070608401061410604082870814303, 0)] = true := by
    decide +kernel
  have mid61 : tabRun 61 [
      (0x18385061c106060810902140810620106081010b02104830e100840a082020218302, 207515304579)] = true := by
    decide +kernel
  have mid62 : tabRun 62 [
      (0x18b040c4010824086081420a061430204280860c0c289041c3830e140820e04283060c202, 4276737)] = true := by
    decide +kernel
  have mid63 : tabRun 63 [
      (0x5140c20a04140830e20207060c28408183020c202840e0420206180840e182041208289020c601, 261)] = true := by
    decide +kernel
  have mid64 : tabRun 64 [
      (0x82c1851208309061808106181041204381041c4020828106100c28a06141810a04207041418c0214383, 0)] = true := by
    decide +kernel
  have mid65 : tabRun 65 [
      (0x1850410482062810806043870418102100808706084010e1c2040c0c1860c042880814281, 173419905538)] = true := by
    decide +kernel
  have mid66 : tabRun 66 [
      (0x512103860a18182043008604043880a184830e1c20414044040220184082c18212041870420087, 4260358)] = true := by
    decide +kernel
  have mid67 : tabRun 67 [
      (0x6281050c0838802203060624108101038606140810e14204120428208085810c0420506082880618204, 135)] = true := by
    decide +kernel
  have mid68 : tabRun 68 [
      (0x202850c08188021c4030210602101c30808183870420303080c18208043840a182820a2c106120418a041c281, 0)] = true := by
    decide +kernel
  have mid69 : tabRun 69 [
      (0x2180428a0218483062c1070e08281061840508201830c04187021c2820a0c184080420a0410101, 208054273026)] = true := by
    decide +kernel
  exact
    Good.trans
      (Good.trans
      (Good.trans (good_run 58 _ mid58)
      (Good.trans (good_run 59 _ mid59) (good_run 60 _ mid60)))
      (Good.trans (good_run 61 _ mid61)
      (Good.trans (good_run 62 _ mid62) (good_run 63 _ mid63))))
      (Good.trans
      (Good.trans (good_run 64 _ mid64)
      (Good.trans (good_run 65 _ mid65) (good_run 66 _ mid66)))
      (Good.trans (good_run 67 _ mid67)
      (Good.trans (good_run 68 _ mid68) (good_run 69 _ mid69))))

theorem block70 : Good 70 82 := by
  have mid70 : tabRun 70 [
      (0x100c205120430306106030e2430608143820c20102082818410043870a102020e18287021420b020c082, 16875909)] = true := by
    decide +kernel
  have mid71 : tabRun 71 [
      (0x181811010186120830a0a085810e1810506083890a0c481102018608084050c105010e1c1080e043850820085, 132)] = true := by
    decide +kernel
  have mid72 : tabRun 72 [
      (0x308041c50310202870c1828b060c681081c1850a08284040c6020c2c08802083010a144840a28206080c388080c182, 0)] = true := by
    decide +kernel
  have mid73 : tabRun 73 [
      (0x63408416044830818502121830514043020424081121c4090818202021c2040e14189041c3030220085, 138791715203)] = true := by
    decide +kernel
  have mid74 : tabRun 74 [
      (0x1c3061020087121810c022048110141831a0420d04242050c08288040438208146040a14087080428a0818583, 6308489)] = true := by
    decide +kernel
  have mid75 : tabRun 75 [
      (0x4810e1430408381040e0c183040c4820c042090a10281020c6810630087041828308185830e2c10214043880410581, 1030)] = true := by
    decide +kernel
  have mid76 : tabRun 76 [
      (0x6141418302104021218285180410a0220387120c30308084810a142831004105161010f02244840e10208141c3890418084, 0)] = true := by
    decide +kernel
  have mid77 : tabRun 77 [
      (0xc6021218386080c3080414383120c305120420c020c4011020207140c281021c1060e2410616044880e20282, 139865424641)] = true := by
    decide +kernel
  have mid78 : tabRun 78 [
      (0x30108182051224106060418d02144810c30288080c487102018510083070e0438b061c5030e080861408207061c285, 8421637)] = true := by
    decide +kernel
  have mid79 : tabRun 79 [
      (0x4060838b0818501043c088101c40a081c6060e102832008204021868110083090c2018c020c3820a0c1890e183010414102, 514)] = true := by
    decide +kernel
  have mid80 : tabRun 80 [
      (0x81c108161818f04107010a242060c0c4020a1c4830a2c209141448610186830c28205180c286022408108101880e144030214682, 0)] = true := by
    decide +kernel
  have mid81 : tabRun 81 [
      (0x5051228206043c08a042428c042438510141080218103021c101141c209080840a0c1428308140880c08483080c501, 104706752647)] = true := by
    decide +kernel
  exact
    Good.trans
      (Good.trans
      (Good.trans (good_run 70 _ mid70)
      (Good.trans (good_run 71 _ mid71) (good_run 72 _ mid72)))
      (Good.trans (good_run 73 _ mid73)
      (Good.trans (good_run 74 _ mid74) (good_run 75 _ mid75))))
      (Good.trans
      (Good.trans (good_run 76 _ mid76)
      (Good.trans (good_run 77 _ mid77) (good_run 78 _ mid78)))
      (Good.trans (good_run 79 _ mid79)
      (Good.trans (good_run 80 _ mid80) (good_run 81 _ mid81))))

theorem block82 : Good 82 94 := by
  have mid82 : tabRun 82 [
      (0x70a0c18c020c101120c089081010d02243020834184160428e08143030c10085181038a0610381140848a0a044880424086, 4276746)] = true := by
    decide +kernel
  have mid83 : tabRun 83 [
      (0x62c0890e10502082818708401841a0820306147831208407021840c08245080a0418704144050e107010e181890c184060410403, 1281)] = true := by
    decide +kernel
  have mid84 : tabRun 84 [
      (0x2058510201041a0838b022030112100860a1430e041c0851208084100c3820a18603060408916103070a245070618108181c5030a20506, 0)] = true := by
    decide +kernel
  have mid85 : tabRun 85 [
      (0x7161030104284070e1c207020418504107030c1818518084891010502140c209080810e02205830c14089061c5011020102, 173694649605)] = true := by
    decide +kernel
  have mid86 : tabRun 86 [
      (0x121c30a0c1440a0a20084063c086181040c0418482101c08816183830c1c50408341061c0c4880c145820e1018a04185030224185, 8536580)] = true := by
    decide +kernel
  have mid87 : tabRun 87 [
      (0x1c1040c0c1851e043860c1c4030c100880a1440d0424204083c183240438a0a201021028204200c5061218703123040602044890614083, 389)] = true := by
    decide +kernel
  have mid88 : tabRun 88 [
      (0x508061c5011034284220429006105820c3c089160418904144840e08184140c20e04200830a3c1080e1c40c0e141010c34207081430a0420102, 0)] = true := by
    decide +kernel
  have mid89 : tabRun 89 [
      (0x14042851c0c184041c181081c0860c043890c2c4050820106100428b041c5060e142081804282060c3020a3020906142010224204, 380385804806)] = true := by
    decide +kernel
  have mid90 : tabRun 90 [
      (0x2c4871608386120828f041850206301080c0c28d061c705162010b0a085810c205030844106181040c0a244010c2c20a0e1c305022c185, 16909572)] = true := by
    decide +kernel
  have mid91 : tabRun 91 [
      (0x50910201040a3410302043100a14302162c20a04144030e206860c1018a181c48110181820e3420b0a2850a10142830e2808b12083890a0c581, 904)] = true := by
    decide +kernel
  have mid92 : tabRun 92 [
      (0x81c1028a08186820c202822004408082c2891210308040c50a1028584140c08618084820220683162440a0e2030f0a18305160440816185010c1c205, 0)] = true := by
    decide +kernel
  have mid93 : tabRun 93 [
      (0x18303142c4032004283061c084043008a022430e061c3020e2c1050e0c40d0e242070810105040c5031014203120c08904044080414684, 378764625157)] = true := by
    decide +kernel
  exact
    Good.trans
      (Good.trans
      (Good.trans (good_run 82 _ mid82)
      (Good.trans (good_run 83 _ mid83) (good_run 84 _ mid84)))
      (Good.trans (good_run 85 _ mid85)
      (Good.trans (good_run 86 _ mid86) (good_run 87 _ mid87))))
      (Good.trans
      (Good.trans (good_run 88 _ mid88)
      (Good.trans (good_run 89 _ mid89) (good_run 90 _ mid90)))
      (Good.trans (good_run 91 _ mid91)
      (Good.trans (good_run 92 _ mid92) (good_run 93 _ mid93))))

theorem block94 : Good 94 106 := by
  have mid94 : tabRun 94 [
      (0x2820620085103428b021c184022808204480890c2020c062c4030a44089041838b0c2c2880e2020b042038a0a147010a0c1831a044090e0c081, 8422149)] = true := by
    decide +kernel
  have mid95 : tabRun 95 [
      (0x81c1448d0a10883142c289181858810280870c2c206201450c060c802121030b121450d021c28512381840a0c306060c2020e24105020c115021c682, 1285)] = true := by
    decide +kernel
  have mid96 : tabRun 96 [
      (0x14104091c14481042c188123040b0a0838d06285891420289060c3840c0ca020c3c2891a0430702244010610102180438a0c105820e14087160450c0c18083, 0)] = true := by
    decide +kernel
  have mid97 : tabRun 97 [
      (0x3820424484064c08a102430b0a1868208181871c08601041c783100820410046040e20687102c086120418304109010c3828c0e2850c0420605, 276499055623)] = true := by
    decide +kernel
  have mid98 : tabRun 98 [
      (0x81a0848d02102010a08102180418f0218485082c10a0a10103023058a162c4861a1428e042850612301860614502102c38616184090e082900620203, 10503180)] = true := by
    decide +kernel
  have mid99 : tabRun 99 [
      (0x163408222044010808b0110403080a1c31106149840c142881c0c113021c4840850184140820f02183810e28288180c5090420404162050228045840e30506, 1155)] = true := by
    decide +kernel
  have mid100 : tabRun 100 [
      (0x24705162c0861a1450e062c18a1428308121c38e0214484103c18716106011228602163450914204010424782120c1880e1c38106146040e143070610582082c303, 0)] = true := by
    decide +kernel
  have mid101 : tabRun 101 [
      (0x7201828d0424588143048b0e102880224684180840b06204840410582121428a0e0431104102820a3018420084830c0c78112043070c10383080c082, 277306573831)] = true := by
    decide +kernel
  have mid102 : tabRun 102 [
      (0x180830b162038608148020c44184280840404204030e3c209061820106146820e40305100858c120ca8212081890e144860c1c40114040851e085020414504, 14844428)] = true := by
    decide +kernel
  have mid103 : tabRun 103 [
      (0x2868106300850a0430d0a245020e1c20b162430f0a204060404087140c3860618301141020820045850e1c7040a181030a08284060c7820a242032204402061c682, 513)] = true := by
    decide +kernel
  have mid104 : tabRun 104 [
      (0x3910c2c687080408c02244100c3030a1620503040420302204870e1820c14085810a182850a3810c0e2c507061c78116104881c1058e0c3020806400881a1818a0218583, 0)] = true := by
    decide +kernel
  have mid105 : tabRun 105 [
      (0x103838902046040e2c209142008916045070e2c3831410405260448f0228184162830c0e0440d0e2c101063408c042058d041c40516304891c146051414102, 312754651268)] = true := by
    decide +kernel
  exact
    Good.trans
      (Good.trans
      (Good.trans (good_run 94 _ mid94)
      (Good.trans (good_run 95 _ mid95) (good_run 96 _ mid96)))
      (Good.trans (good_run 97 _ mid97)
      (Good.trans (good_run 98 _ mid98) (good_run 99 _ mid99))))
      (Good.trans
      (Good.trans (good_run 100 _ mid100)
      (Good.trans (good_run 101 _ mid101) (good_run 102 _ mid102)))
      (Good.trans (good_run 103 _ mid103)
      (Good.trans (good_run 104 _ mid104) (good_run 105 _ mid105))))

theorem block106 : Good 106 118 := by
  have mid106 : tabRun 106 [
      (0x18781182438b160468202208010e40188181438e0a28084084810b041030506143821210205281060b0620886122c386100438302346031a2418d1618607022c505, 18973706)] = true := by
    decide +kernel
  have mid107 : tabRun 107 [
      (0x38e0830483122428b1c0c5830e24886181408c180820b041088114143890e084840e303010e4008a102429308201020a5410624101140228084065c08d1a184080218481, 516)] = true := by
    decide +kernel
  have mid108 : tabRun 108 [
      (0x72608603120cb8216340891c2068d1208a810e30307200438f0c2c2031240309081460e142c3060e2c2842c0460514206021018104020c311021c504181020a10146870e20581, 0)] = true := by
    decide +kernel
  have mid109 : tabRun 109 [
      (0x2c6090c4810d082838c0818404183040904046810a34107161818b10205020c287040a300831c084070e2c20714342880604213060ca81161c08908146020a20086, 380375204995)] = true := by
    decide +kernel
  have mid110 : tabRun 110 [
      (0x4050a240830a4820c162c68c0a2c7050c3420310044120e2c5081604109081c6040c304060e2c30722102950634585064c0852208383082c2050a281090c0848e0c30305, 8421766)] = true := by
    decide +kernel
  have mid111 : tabRun 111 [
      (0xa0e0840f0628282045008c181468a18301880e4430d1630213042c0810e14085281050a1034104182030d1c04590063030b062408b1e1c286082808710342890e0c4130a3420a, 130)] = true := by
    decide +kernel
  have mid112 : tabRun 112 [
      (0x121820c14082920620303124040d1c1c68d021c804180818b1e14508122c8021a1c1841a0c60c08245050e4c3042a04501100cb021834508041c28104282071624207281030b0620385, 0)] = true := by
    decide +kernel
  have mid113 : tabRun 113 [
      (0x2130234187163c2081e1c68718280851c2030a162430c0410102104828708046850e08901160438a201428a06344080a08189081450c0a3848c1c2c58410043140218582, 139074750084)] = true := by
    decide +kernel
  have mid114 : tabRun 114 [
      (0xc0e045050a38382182c18b04103140a24205103c30b1a0818602287080a5818c182820402342821a0c087080c48c0814782084410d1a2058a0c187021a284071e0c7051834308, 19038988)] = true := by
    decide +kernel
  have mid115 : tabRun 115 [
      (0x104408d0c245120e2c3860e242052c0c3120430301122440b060419702304071814589060c50b023408110101060c1460e1030089105018c122821006187041a3428506105020e20285, 1671)] = true := by
    decide +kernel
  have mid116 : tabRun 116 [
      (0x2828804080861a046100c2c889103008b1010203022c803122008d1c2c297022c20212081822204688063818d1c18209160c70e0e249011a2810c160818602203020e4010a1818287023460c, 0)] = true := by
    decide +kernel
  have mid117 : tabRun 117 [
      (0xe0a0c6010a244070a5818c1a1428902245081828308201c6810c30605083810b0a1070a0e2c107084c10a040c20b0214102104808904104010e28081182040c082040f0224385, 106594271878)] = true := by
    decide +kernel
  exact
    Good.trans
      (Good.trans
      (Good.trans (good_run 106 _ mid106)
      (Good.trans (good_run 107 _ mid107) (good_run 108 _ mid108)))
      (Good.trans (good_run 109 _ mid109)
      (Good.trans (good_run 110 _ mid110) (good_run 111 _ mid111))))
      (Good.trans
      (Good.trans (good_run 112 _ mid112)
      (Good.trans (good_run 113 _ mid113) (good_run 114 _ mid114)))
      (Good.trans (good_run 115 _ mid115)
      (Good.trans (good_run 116 _ mid116) (good_run 117 _ mid117))))

theorem block118 : Good 118 129 := by
  have mid118 : tabRun 118 [
      (0xa3c18618107081218781100c10a180460e08209841a2038e1c2870708246051a2c489240470508303851640408100860212286811a0c204040850504144830a44107260458a1224386, 6374283)] = true := by
    decide +kernel
  have mid119 : tabRun 119 [
      (0x1ca040a5008c082c682022098516184062e0828a061c78614382082a1c40f06141021a102860c08688041c702162440d1a1839108144041440302220460a0c205011c1808c120448e1014483, 267)] = true := by
    decide +kernel
  have mid120 : tabRun 120 [
      (0x5120a203060e1828d040c2190418503182820d02047040c28702180c38c1e2070c1820887141c28626104811030409123c3061610690021ca831c20504120c705142c50212480832208198023808a, 0)] = true := by
    decide +kernel
  have mid121 : tabRun 121 [
      (0x1c244830c044850e30305120c20808043120430607082c08e022850f043840b103420d1c3050a041c085104c20e062c70e0a10a010a4820922145911428488100828b0e28406081c986, 172612420997)] = true := by
    decide +kernel
  have mid122 : tabRun 122 [
      (0x10a821034084200860804242021a380870c0c4150634207102c20c14105120418b031e2c1082204686141c5850a0420e142450a0620087124428c1a14505122c907180850b12043100214182, 6341774)] = true := by
    decide +kernel
  have mid123 : tabRun 123 [
      (0x48d0430587124c207241848e022c9030a4c184040c78b1c1c8041a0c409061068e0620b071e20086300450c0c3838d0a6410d203068112284051e1c1870a0420a023828a1a342872e1478e1434601, 1159)] = true := by
    decide +kernel
  have mid124 : tabRun 124 [
      (0xe1424612023c601164450802045820c286841c0438728144940818b820c602062604783061ca821c1420e101870d103848d183418b201070f0e3c4831a0448c200478a0e204051628106121038e0630485, 0)] = true := by
    decide +kernel
  have mid125 : tabRun 125 [
      (0x287871a2418324082160418a830e1430520082980224507100430618042140438602122430c1a1070414347030e4030d0e0470b1410c83182830c060c3060818185161c10f1a1840d0230785, 70898466953)] = true := by
    decide +kernel
  have mid126 : tabRun 126 [
      (0x212023c109062408a0a146070618b85180840e0c1078b06382821c2438e1c3028b042c683141828a2224504063068a1a4030b221c403023060b12340880c0438404289861c0838f1a201020214a03, 23234311)] = true := by
    decide +kernel
  have mid127 : tabRun 127 [
      (0x6300c703060c6811a30589281c40a06248870e5420f1e2c3060218881164850d0a1c50410345871a3410e0a1470a1a18904100410f0a202050430206122c18e0e245900c0860112540852e0c383082c502, 1545)] = true := by
    decide +kernel
  have mid128 : tabRun 128 [
      (0x120c28d220410402184031c2060d140c28608387090e4020e1a0c40a04244071e0828522087840608a0118300852e08113023c7811810589181419b042c786164430b040c785121c6030e3410a0e083970224204, 0)] = true := by
    decide +kernel
  exact
    Good.trans
      (Good.trans
      (Good.trans (good_run 118 _ mid118) (good_run 119 _ mid119))
      (Good.trans (good_run 120 _ mid120)
      (Good.trans (good_run 121 _ mid121) (good_run 122 _ mid122))))
      (Good.trans
      (Good.trans (good_run 123 _ mid123)
      (Good.trans (good_run 124 _ mid124) (good_run 125 _ mid125)))
      (Good.trans (good_run 126 _ mid126)
      (Good.trans (good_run 127 _ mid127) (good_run 128 _ mid128))))

/-- Perfect self-tiling tile sets exist in every order `n ≥ 129`. -/
theorem exists_perfect_large (n : ℕ) (h : 129 ≤ n) : ∃ T : Fin n → Set ℂ, IsPerfectSelfTiling n T := by
  obtain ⟨a, b, hn, ha⟩ : ∃ a b, n = 4 * b + 3 * a ∧ a ≤ 3 :=
    ⟨(4 - n % 4) % 4, (n - 3 * ((4 - n % 4) % 4)) / 4, by grind, by grind⟩
  have V : ∀ i : Idx a b, Valid n b (labs (fun g => 1 + 2 * (g % 4)) (fun g => b / 2 + 1 + g / 4)
      (fun g => 2 + 2 * (g % 4)) (fun g => 9 + g) (fun _ => 12) i) := by
    rintro (⟨⟨g, hg⟩, r⟩ | ⟨⟨g, hg⟩, r⟩) <;> fin_cases r <;> simp [labs, lab4, lab3, Valid] <;> grind
  refine perfect_of_params hn (by grind) _ _ _ _ _ V ?_ ?_
  · intro i hi
    have hv := V i
    generalize labs (fun g => 1 + 2 * (g % 4)) (fun g => b / 2 + 1 + g / 4)
      (fun g => 2 + 2 * (g % 4)) (fun g => 9 + g) (fun _ => 12) i = l at hi hv
    obtain ⟨k, x, y⟩ := l
    simp only at hi; subst hi
    have h1 : (n:ℤ) ≤ 3 * tall n (true, x, y) := by simp only [tall, ite_true]; grind
    have h2 : (129:ℤ) ≤ n := by exact_mod_cast h
    nlinarith
  · clear V
    have h1 : n < 8 * (b / 2 + 1) + 8 := by grind
    have h2 : 13 < b / 2 + 1 := by grind
    have h3 : 100 < n := by grind
    have h4 : a = 0 ∨ n % 4 ≠ 0 := by grind
    clear hn h
    generalize b / 2 + 1 = c at h1 h2
    rintro (⟨⟨g, hg⟩, r⟩ | ⟨⟨g, hg⟩, r⟩) (⟨⟨g', hg'⟩, r'⟩ | ⟨⟨g', hg'⟩, r'⟩) <;> fin_cases r <;> fin_cases r' <;>
      first
      | exact fun h => Bool.noConfusion (show false = true from h.1)
      | exact fun h => Bool.noConfusion (show true = false from h.1)
      | (rintro ⟨-, h⟩
         simp only [labs, lab4, lab3, Sum.elim_inl, Sum.elim_inr, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
           Matrix.cons_val, Bool.false_eq_true, Bool.true_eq_false, false_and, true_and, or_false, false_or] at h
         first
         | (exfalso; grind)
         | (obtain rfl : g = g' := by grind
            rfl))

/-! ### Orders 1 and 2: triangles (order 2: Sallows 2012) -/

theorem piece_of_convex {S : Set ℂ} (hc : IsCompact S) (hv : Convex ℝ S) (hi : (interior S).Nonempty) : IsPiece S :=
  ⟨hc, (hv.closure_interior_eq_closure_of_nonempty_interior hi).trans hc.isClosed.closure_eq,
    hi, hv.interior.isPreconnected⟩

theorem convex_re_im (a b c : ℝ) : Convex ℝ {z : ℂ | a * z.re + b * z.im ≤ c} := by
  refine convex_halfSpace_le ⟨fun x y => ?_, fun r x => ?_⟩ c
  · simp only [add_re, add_im]; ring
  · simp only [real_smul, re_ofReal_mul, im_ofReal_mul, smul_eq_mul]; ring

/-- a triangle given by three inequalities `a x + b y ≤ c` -/
def tri (p q r : ℝ × ℝ × ℝ) : Set ℂ :=
  {z | p.1 * z.re + p.2.1 * z.im ≤ p.2.2} ∩ ({z | q.1 * z.re + q.2.1 * z.im ≤ q.2.2} ∩ {z | r.1 * z.re + r.2.1 * z.im ≤ r.2.2})

theorem tri_convex (p q r) : Convex ℝ (tri p q r) :=
  (convex_re_im _ _ _).inter ((convex_re_im _ _ _).inter (convex_re_im _ _ _))

theorem tri_closed (p q r) : IsClosed (tri p q r) := by
  refine IsClosed.inter ?_ (IsClosed.inter ?_ ?_) <;> exact isClosed_le (by fun_prop) (by fun_prop)

theorem tri_interior {p q r} {z : ℂ} (h1 : p.1 * z.re + p.2.1 * z.im < p.2.2) (h2 : q.1 * z.re + q.2.1 * z.im < q.2.2)
    (h3 : r.1 * z.re + r.2.1 * z.im < r.2.2) : (interior (tri p q r)).Nonempty := by
  refine ⟨z, mem_interior.2 ⟨{z | p.1 * z.re + p.2.1 * z.im < p.2.2} ∩ ({z | q.1 * z.re + q.2.1 * z.im < q.2.2} ∩
    {z | r.1 * z.re + r.2.1 * z.im < r.2.2}), ?_, ?_, h1, h2, h3⟩⟩
  · rintro w ⟨a, b, c⟩
    rw [mem_ofPred_eq] at a b c
    exact ⟨a.le, b.le, c.le⟩
  · refine IsOpen.inter ?_ (IsOpen.inter ?_ ?_) <;> exact isOpen_lt (by fun_prop) (by fun_prop)

theorem box_compact {S : Set ℂ} (hS : IsClosed S) (h : ∀ z ∈ S, |z.re| ≤ 2 ∧ |z.im| ≤ 2) : IsCompact S := by
  refine Metric.isCompact_of_isClosed_isBounded hS ((Metric.isBounded_iff_subset_closedBall 0).2 ⟨4, fun z hz => ?_⟩)
  rw [mem_closedBall_zero_iff]
  linarith [Complex.norm_le_abs_re_add_abs_im z, (h z hz).1, (h z hz).2]

/-- right triangle with legs `1` and `√2` -/
noncomputable def dA : Set ℂ := tri (-1, 0, 0) (0, -1, 0) (√2, 1, √2)
/-- triangle with corners `(√2, 0)`, `(0, 1)`, `(0, 2)` -/
noncomputable def dB : Set ℂ := tri (-1, 0, 0) (-1, -√2, -√2) (√2, 1, 2)
/-- the two triangles -/
noncomputable def duo : Fin 2 → Set ℂ := ![dA, dB]

theorem s2 : √(2:ℝ) * √2 = 2 := Real.mul_self_sqrt (by norm_num)
theorem s2a : (1.4:ℝ) < √2 := Real.lt_sqrt_of_sq_lt (by norm_num)
theorem s2b : √(2:ℝ) < 1.5 := (Real.sqrt_lt' (by norm_num)).2 (by norm_num)

theorem mem_dA (z : ℂ) : z ∈ dA ↔ 0 ≤ z.re ∧ 0 ≤ z.im ∧ √2 * z.re + z.im ≤ √2 := by
  simp [dA, tri]
theorem mem_dB (z : ℂ) : z ∈ dB ↔ 0 ≤ z.re ∧ √2 ≤ z.re + √2 * z.im ∧ √2 * z.re + z.im ≤ 2 := by
  simp only [dB, tri, mem_inter_iff, mem_ofPred_eq]
  constructor <;> rintro ⟨h1, h2, h3⟩ <;> refine ⟨?_, ?_, ?_⟩ <;> linarith

theorem dA_box {z : ℂ} (h : z ∈ dA) : 0 ≤ z.re ∧ z.re ≤ 1 ∧ 0 ≤ z.im ∧ z.im ≤ √2 := by
  obtain ⟨h1, h2, h3⟩ := (mem_dA z).1 h
  have := s2a
  exact ⟨h1, by nlinarith, h2, by nlinarith⟩
theorem dB_box {z : ℂ} (h : z ∈ dB) : 0 ≤ z.re ∧ z.re ≤ √2 ∧ 0 ≤ z.im ∧ z.im ≤ 2 := by
  obtain ⟨h1, h2, h3⟩ := (mem_dB z).1 h
  have := s2a; have := s2
  have h4 : 2 ≤ √2 * z.re + 2 * z.im := by nlinarith
  exact ⟨h1, by nlinarith, by nlinarith, by nlinarith⟩

theorem piece_dA : IsPiece dA := by
  have := s2a; have := s2b; have := s2
  refine piece_of_convex (box_compact (tri_closed _ _ _) fun z hz => ?_) (tri_convex _ _ _)
    (tri_interior (z := ⟨1/4, 1/4⟩) ?_ ?_ ?_)
  · obtain ⟨h1, h2, h3, h4⟩ := dA_box hz
    exact ⟨abs_le.2 ⟨by linarith, by linarith⟩, abs_le.2 ⟨by linarith, by linarith⟩⟩
  all_goals norm_num
  linarith
theorem piece_dB : IsPiece dB := by
  have := s2a; have := s2b; have := s2
  refine piece_of_convex (box_compact (tri_closed _ _ _) fun z hz => ?_) (tri_convex _ _ _)
    (tri_interior (z := ⟨1/4, 1⟩) ?_ ?_ ?_)
  · obtain ⟨h1, h2, h3, h4⟩ := dB_box hz
    exact ⟨abs_le.2 ⟨by linarith, by linarith⟩, abs_le.2 ⟨by linarith, by linarith⟩⟩
  all_goals norm_num
  linarith

theorem tiled2 {Q : Set ℂ} {a b : ℂ ≃ᵢ ℂ} (hU : ∀ z, (z ∈ a '' dA ∨ z ∈ b '' dB) ↔ z ∈ Q) (p q c : ℝ) (h0 : 0 < p ^ 2 + q ^ 2)
    (h1 : ∀ z ∈ a '' dA, c ≤ p * z.re + q * z.im) (h2 : ∀ z ∈ b '' dB, p * z.re + q * z.im ≤ c) : TiledBy Q duo := by
  have d : Disjoint (interior (a '' dA)) (interior (b '' dB)) := by
    rw [disjoint_left]
    intro z hz hz'
    have hc : Filter.Tendsto (fun t : ℝ => z + t * (⟨p, q⟩ : ℂ)) (nhdsWithin 0 (Ioi 0)) (nhds z) := by
      have : Continuous fun t : ℝ => z + t * (⟨p, q⟩ : ℂ) := by fun_prop
      have h0 := this.tendsto 0
      simp only [ofReal_zero, zero_mul, add_zero] at h0
      exact h0.mono_left nhdsWithin_le_nhds
    obtain ⟨t, ht, ht0⟩ := ((hc.eventually (isOpen_interior.mem_nhds hz')).and self_mem_nhdsWithin).exists
    have k1 := h1 z (interior_subset hz)
    have k2 := h2 _ (interior_subset ht)
    simp only [add_re, add_im, re_ofReal_mul, im_ofReal_mul] at k2
    have : 0 < t * (p ^ 2 + q ^ 2) := mul_pos ht0 h0
    nlinarith
  refine ⟨![a, b], ?_, ?_⟩
  · ext z
    rw [← hU z, mem_iUnion, Fin.exists_fin_two]
    rfl
  · intro i j hij
    match i, j, hij with
    | 0, 0, h => exact absurd rfl h
    | 1, 1, h => exact absurd rfl h
    | 0, 1, _ => exact d
    | 1, 0, _ => exact d.symm

theorem uI' : (-I : ℂ) * (starRingEnd ℂ) (-I) = 1 := by simp

theorem mem_big2 (S : Set ℂ) (z : ℂ) : z ∈ √((2 : ℕ) : ℝ) • S ↔ (⟨√2 / 2 * z.re, √2 / 2 * z.im⟩ : ℂ) ∈ S := by
  rw [mem_smul_set_iff_inv_smul_mem₀ (by simp)]
  have : ((√((2:ℕ):ℝ))⁻¹ : ℝ) = √2 / 2 := by
    have := s2; have := s2a
    push_cast; field_simp; linarith
  rw [this, real_smul]
  have e : ((√2 / 2 : ℝ) : ℂ) * z = ⟨√2 / 2 * z.re, √2 / 2 * z.im⟩ := by
    apply Complex.ext <;> simp only [re_ofReal_mul, im_ofReal_mul]
  rw [e]

theorem tiles_duo (i : Fin 2) : TiledBy (√((2 : ℕ) : ℝ) • duo i) duo := by
  have h := s2; have h1 := s2a
  have e : ∀ x : ℝ, √2 * (√2 / 2 * x) = x := fun x => by linear_combination x / 2 * h
  have p : ∀ x : ℝ, 0 ≤ √2 / 2 * x ↔ 0 ≤ x := fun x => by
    rw [mul_nonneg_iff_of_pos_left (by linarith)]
  match i with
  | 0 =>
    refine tiled2 (a := refIso I 0 uI) (b := rotIso 1 0 u1) (fun z => ?_) (-1) (-√2) (-√2) (by positivity) (fun z => ?_) fun z => ?_
    · rw [show duo 0 = dA from rfl, mem_big2, mem_refIso, mem_rotIso, mem_dA, mem_dB, mem_dA]
      simp only [e, p]
      simp
      constructor
      · rintro (⟨a1, a2, a3⟩ | ⟨a1, a2, a3⟩)
        · exact ⟨a2, a1, by nlinarith⟩
        · exact ⟨a1, by nlinarith, by nlinarith⟩
      · rintro ⟨a1, a2, a3⟩
        rcases le_total (√2 * z.im + z.re) √2 with a4 | a4
        · exact Or.inl ⟨a2, a1, a4⟩
        · exact Or.inr ⟨a1, by linarith, by nlinarith⟩
    · rw [mem_refIso, mem_dA]; simp
    · rw [mem_rotIso, mem_dB]; simp; intro _ _ _; linarith
  | 1 =>
    refine tiled2 (a := rotIso 1 ⟨0, √2⟩ u1) (b := refIso (-I) ⟨2, √2⟩ uI') (fun z => ?_) 0 1 √2 (by positivity) (fun z => ?_) fun z => ?_
    · rw [show duo 1 = dB from rfl, mem_big2, mem_refIso, mem_rotIso, mem_dA, mem_dB, mem_dB]
      simp only [e, p]
      simp
      constructor
      · rintro (⟨a1, a2, a3⟩ | ⟨a1, a2, a3⟩)
        · exact ⟨a1, by nlinarith, by nlinarith⟩
        · exact ⟨by nlinarith, by nlinarith, by nlinarith⟩
      · rintro ⟨a1, a2, a3⟩
        rcases le_total √2 z.im with a4 | a4
        · exact Or.inl ⟨a1, a4, by nlinarith⟩
        · exact Or.inr ⟨by linarith, by nlinarith, by nlinarith⟩
    · rw [mem_rotIso, mem_dA]; simp; intro _ _ _; linarith
    · rw [mem_refIso, mem_dB]; simp; intro _ _ _; linarith

theorem duo_noncongr (g : ℂ ≃ᵢ ℂ) : g '' dB ≠ dA := by
  intro h
  have h2 := s2; have h3 := s2a
  have h4 : (⟨0, 2⟩ : ℂ) ∈ dB := (mem_dB _).2 ⟨le_rfl, by simp only; linarith, by simp⟩
  have h5 : (⟨√2, 0⟩ : ℂ) ∈ dB := (mem_dB _).2 ⟨by simp, by simp, by simp only; linarith⟩
  have k1 := dA_box (h ▸ mem_image_of_mem g h4)
  have k2 := dA_box (h ▸ mem_image_of_mem g h5)
  have k3 := g.dist_eq ⟨0, 2⟩ ⟨√2, 0⟩
  rw [Complex.dist_eq_re_im, Complex.dist_eq_re_im] at k3
  have k4 := (Real.sqrt_inj (by positivity) (by positivity)).1 k3
  simp only at k4
  have k5 : ((g ⟨0, 2⟩).re - (g ⟨√2, 0⟩).re) ^ 2 ≤ 1 := by rw [sq_le_one_iff_abs_le_one, abs_le]; constructor <;> linarith
  have k6 : ((g ⟨0, 2⟩).im - (g ⟨√2, 0⟩).im) ^ 2 ≤ √2 ^ 2 := by apply sq_le_sq' <;> linarith
  nlinarith

/-- order 1 (trivial): one piece is tiled by itself -/
theorem order1 : ∃ T : Fin 1 → Set ℂ, IsPerfectSelfTiling 1 T := by
  refine ⟨fun _ => dA, fun _ => piece_dA, fun _ => ⟨fun _ => IsometryEquiv.refl ℂ, ?_,
    fun i j h => absurd (Subsingleton.elim i j) h⟩, fun i j h => absurd (Subsingleton.elim i j) h⟩
  change (⋃ _ : Fin 1, id '' dA) = _
  rw [iUnion_const, image_id, Nat.cast_one, Real.sqrt_one, one_smul]

/-- order 2 (known: Sallows 2012) -/
theorem order2 : ∃ T : Fin 2 → Set ℂ, IsPerfectSelfTiling 2 T := by
  refine ⟨duo, perfect_of ?_ ?_ tiles_duo ?_⟩
  · intro i
    match i with
    | 0 => exact piece_dA
    | 1 => exact piece_dB
  · intro i
    match i with
    | 0 => exact Convex.addHaar_frontier _ (tri_convex _ _ _)
    | 1 => exact Convex.addHaar_frontier _ (tri_convex _ _ _)
  · intro i j hij g hg
    match i, j, hij, hg with
    | 0, 0, h, _ => exact absurd rfl h
    | 1, 1, h, _ => exact absurd rfl h
    | 1, 0, _, hg => exact duo_noncongr g hg
    | 0, 1, _, hg => 
      refine duo_noncongr g.symm ?_
      rw [show dB = g '' dA from hg.symm, image_image]; simp

/-! ### Order 3: the three pieces posted in Math.SE 5159194 -/

noncomputable def X (z : ℂ) : ℝ := z.re - z.im / √3
noncomputable def Y (z : ℂ) : ℝ := 2 * z.im / √3
/-- the point `x + y·e^{iπ/3}` -/
noncomputable def P (x y : ℝ) : ℂ := ⟨x + y / 2, y * √3 / 2⟩

theorem s3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
theorem s3p : 0 < √3 := Real.sqrt_pos.2 (by norm_num)

@[simp] theorem X_P (x y) : X (P x y) = x := by
  have := s3p; simp only [X, P]; field_simp; ring
@[simp] theorem Y_P (x y) : Y (P x y) = y := by
  have := s3p; simp only [Y, P]; field_simp
theorem P_XY (z) : P (X z) (Y z) = z := by
  have := s3p; have h := s3
  apply Complex.ext <;> simp only [X, Y, P] <;> field_simp
  ring
theorem X_sub (z w) : X (z - w) = X z - X w := by simp [X]; ring
theorem Y_sub (z w) : Y (z - w) = Y z - Y w := by simp [Y]; ring

theorem P_mul (a b x y : ℝ) : P a b * P x y = P (a * x - b * y) (a * y + b * x + b * y) := by
  have h := s3
  apply Complex.ext <;> simp only [P, Complex.mul_re, Complex.mul_im] <;> ring_nf
  rw [h]; ring
theorem P_conj (x y : ℝ) : (starRingEnd ℂ) (P x y) = P (x + y) (-y) := by
  apply Complex.ext <;> simp [P] <;> ring
theorem P_one : P 1 0 = 1 := by apply Complex.ext <;> simp [P]

theorem X_mul (a b z) : X (P a b * z) = a * X z - b * Y z := by
  conv_lhs => rw [← P_XY z, P_mul]
  simp
theorem Y_mul (a b z) : Y (P a b * z) = a * Y z + b * X z + b * Y z := by
  conv_lhs => rw [← P_XY z, P_mul]
  simp
theorem X_conj (z) : X ((starRingEnd ℂ) z) = X z + Y z := by
  conv_lhs => rw [← P_XY z, P_conj]
  simp
theorem Y_conj (z) : Y ((starRingEnd ℂ) z) = -Y z := by
  conv_lhs => rw [← P_XY z, P_conj]
  simp
theorem continuous_X : Continuous X := by unfold X; fun_prop
theorem continuous_Y : Continuous Y := by unfold Y; fun_prop

def A : Set ℂ := {z | 0 ≤ X z ∧ 2 * X z + Y z ≤ 4 ∧ (X z ≤ Y z ∨ 2 ≤ X z + Y z)}
def B : Set ℂ := {z | 0 ≤ X z ∧ X z ≤ Y z ∧ X z + 2 * Y z ≤ 6}
def C : Set ℂ := {z | 0 ≤ X z ∧ X z ≤ Y z ∧ X z + Y z ≤ 4 ∧ Y z ≤ X z + 2}
def A' : Set ℂ := {z | 0 < X z ∧ 2 * X z + Y z < 4 ∧ (X z < Y z ∨ 2 < X z + Y z)}
def B' : Set ℂ := {z | 0 < X z ∧ X z < Y z ∧ X z + 2 * Y z < 6}
def C' : Set ℂ := {z | 0 < X z ∧ X z < Y z ∧ X z + Y z < 4 ∧ Y z < X z + 2}

def trio : Fin 3 → Set ℂ := ![A, B, C]


theorem piece_of_star {S S' : Set ℂ} (c : ℂ) (hS : IsCompact S) (hS' : IsOpen S') (hc : c ∈ S')
    (hsub : S' ⊆ S) (h : ∀ z ∈ S, ∀ t : ℝ, 0 < t → t < 1 → z + t * (c - z) ∈ S') :
    IsPiece S := by
  have hcl := star_closure c h
  have hi : S' ⊆ interior S := interior_maximal hsub hS'
  have hstar : StarConvex ℝ c S' := by
    rw [starConvex_iff_segment_subset]
    intro z hz w hw
    rw [segment_symm, segment_eq_image'] at hw
    obtain ⟨t, ⟨h0, h1⟩, rfl⟩ := hw
    simp only [Complex.real_smul]
    rcases h0.eq_or_lt with rfl | h0
    · simpa using hz
    rcases h1.eq_or_lt with rfl | h1
    · simpa using hc
    exact h z (hsub hz) t h0 h1
  refine ⟨hS, subset_antisymm ?_ ?_, ⟨c, hi hc⟩, ?_⟩
  · exact closure_minimal interior_subset hS.isClosed
  · exact hcl.trans (closure_mono hi)
  · exact (hstar.isPathConnected hc).isConnected.isPreconnected.subset_closure hi
      (interior_subset.trans hcl)

theorem X_line (z c : ℂ) (t : ℝ) : X (z + t * (c - z)) = (1 - t) * X z + t * X c := by
  simp only [X, add_re, add_im, re_ofReal_mul, im_ofReal_mul, sub_re, sub_im]; ring
theorem Y_line (z c : ℂ) (t : ℝ) : Y (z + t * (c - z)) = (1 - t) * Y z + t * Y c := by
  simp only [Y, add_im, im_ofReal_mul, sub_im]; ring

theorem bounded_compact {S : Set ℂ} (hS : IsClosed S)
    (h : ∀ z ∈ S, 0 ≤ X z ∧ X z ≤ 4 ∧ -4 ≤ Y z ∧ Y z ≤ 4) : IsCompact S := by
  have hP : Continuous fun p : ℝ × ℝ => P p.1 p.2 := by
    have : (fun p : ℝ × ℝ => P p.1 p.2) = fun p => (p.1 : ℂ) + p.2 * P 0 1 := by
      funext p; apply Complex.ext <;> simp [P]
      · ring
      · ring
    rw [this]; fun_prop
  refine (((isCompact_Icc (a := (0:ℝ)) (b := 4)).prod
    (isCompact_Icc (a := (-4:ℝ)) (b := 4))).image hP).of_isClosed_subset hS ?_
  intro z hz
  obtain ⟨a, b, c, d⟩ := h z hz
  exact ⟨(X z, Y z), ⟨⟨a, b⟩, c, d⟩, P_XY z⟩

theorem closed_A : IsClosed A := by
  have := continuous_X; have := continuous_Y
  simp only [A, ofPred_and, ofPred_or]
  repeat' first | apply IsClosed.inter | apply IsClosed.union | apply isClosed_le
  all_goals fun_prop
theorem closed_B : IsClosed B := by
  have := continuous_X; have := continuous_Y
  simp only [B, ofPred_and]
  repeat' first | apply IsClosed.inter | apply isClosed_le
  all_goals fun_prop
theorem closed_C : IsClosed C := by
  have := continuous_X; have := continuous_Y
  simp only [C, ofPred_and]
  repeat' first | apply IsClosed.inter | apply isClosed_le
  all_goals fun_prop
theorem open_A' : IsOpen A' := by
  have := continuous_X; have := continuous_Y
  simp only [A', ofPred_and, ofPred_or]
  repeat' first | apply IsOpen.inter | apply IsOpen.union | apply isOpen_lt
  all_goals fun_prop
theorem open_B' : IsOpen B' := by
  have := continuous_X; have := continuous_Y
  simp only [B', ofPred_and]
  repeat' first | apply IsOpen.inter | apply isOpen_lt
  all_goals fun_prop
theorem open_C' : IsOpen C' := by
  have := continuous_X; have := continuous_Y
  simp only [C', ofPred_and]
  repeat' first | apply IsOpen.inter | apply isOpen_lt
  all_goals fun_prop
theorem starA : ∀ z ∈ A, ∀ t : ℝ, 0 < t → t < 1 → z + t * (P (1/2) 2 - z) ∈ A' := by
  rintro z ⟨h1, h2, h3⟩ t h0 ht
  have h4 : 0 < 1 - t := by linarith
  simp only [A', mem_ofPred_eq, X_line, Y_line, X_P, Y_P]
  refine ⟨by nlinarith, by nlinarith, ?_⟩
  rcases h3 with h3 | h3
  · left; nlinarith
  · right; nlinarith
theorem starB : ∀ z ∈ B, ∀ t : ℝ, 0 < t → t < 1 → z + t * (P (1/2) 2 - z) ∈ B' := by
  rintro z ⟨h1, h2, h3⟩ t h0 ht
  have h4 : 0 < 1 - t := by linarith
  simp only [B', mem_ofPred_eq, X_line, Y_line, X_P, Y_P]
  refine ⟨by nlinarith, by nlinarith, by nlinarith⟩
theorem starC : ∀ z ∈ C, ∀ t : ℝ, 0 < t → t < 1 → z + t * (P (1/2) 2 - z) ∈ C' := by
  rintro z ⟨h1, h2, h3, h5⟩ t h0 ht
  have h4 : 0 < 1 - t := by linarith
  simp only [C', mem_ofPred_eq, X_line, Y_line, X_P, Y_P]
  refine ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩

theorem piece_A : IsPiece A := by
  refine piece_of_star (P (1/2) 2) (bounded_compact closed_A ?_) open_A' ?_ ?_ starA
  · rintro z ⟨h1, h2, h3 | h3⟩ <;> refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith
  · simp only [A', mem_ofPred_eq, X_P, Y_P]; norm_num
  · rintro z ⟨h1, h2, h3⟩; exact ⟨h1.le, h2.le, h3.imp le_of_lt le_of_lt⟩
theorem piece_B : IsPiece B := by
  refine piece_of_star (P (1/2) 2) (bounded_compact closed_B ?_) open_B' ?_ ?_ starB
  · rintro z ⟨h1, h2, h3⟩; refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith
  · simp only [B', mem_ofPred_eq, X_P, Y_P]; norm_num
  · rintro z ⟨h1, h2, h3⟩; exact ⟨h1.le, h2.le, h3.le⟩
theorem piece_C : IsPiece C := by
  refine piece_of_star (P (1/2) 2) (bounded_compact closed_C ?_) open_C' ?_ ?_ starC
  · rintro z ⟨h1, h2, h3, h4⟩; refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith
  · simp only [C', mem_ofPred_eq, X_P, Y_P]; norm_num
  · rintro z ⟨h1, h2, h3, h4⟩; exact ⟨h1.le, h2.le, h3.le, h4.le⟩

theorem uP {a b : ℝ} (h : a * a + a * b + b * b = 1) : P a b * (starRingEnd ℂ) (P a b) = 1 := by
  rw [P_conj, P_mul, ← P_one]; congr 1 <;> linarith

/-- the big copy, `√3` times larger and turned by 30 degrees -/
def big (S : Set ℂ) : Set ℂ := {w | P (2/3) (-1/3) * w ∈ S}

theorem tiled3 {Q : Set ℂ} {a b c : ℂ ≃ᵢ ℂ}
    (hU : ∀ z, (z ∈ a '' A ∨ z ∈ b '' B ∨ z ∈ c '' C) ↔ z ∈ Q)
    (h01 : ∀ z ∈ a '' A', z ∉ b '' B) (h02 : ∀ z ∈ a '' A', z ∉ c '' C)
    (h12 : ∀ z ∈ b '' B', z ∉ c '' C) : TiledBy Q trio := by
  have key : ∀ (e : ℂ ≃ᵢ ℂ) {S S' : Set ℂ}, (∀ z ∈ S, ∀ t : ℝ, 0 < t → t < 1 →
      z + t * (P (1/2) 2 - z) ∈ S') → e '' S ⊆ closure (e '' S') := fun e S S' h =>
    (image_mono (star_closure _ h)).trans (image_closure_subset_closure_image e.continuous)
  have d01 := disj_int (key a starA) (disjoint_left.2 h01)
  have d02 := disj_int (key a starA) (disjoint_left.2 h02)
  have d12 := disj_int (key b starB) (disjoint_left.2 h12)
  refine ⟨![a, b, c], ?_, ?_⟩
  · ext z
    rw [← hU z, mem_iUnion]
    simp [Fin.exists_fin_succ, trio]
  · intro i j hij
    match i, j, hij with
    | 0, 0, h => exact absurd rfl h
    | 1, 1, h => exact absurd rfl h
    | 2, 2, h => exact absurd rfl h
    | 0, 1, _ => exact d01
    | 0, 2, _ => exact d02
    | 1, 2, _ => exact d12
    | 1, 0, _ => exact d01.symm
    | 2, 0, _ => exact d02.symm
    | 2, 1, _ => exact d12.symm

/-- unfold everything into linear inequalities in the coordinates of a point -/
local macro "tile_unfold" : tactic => `(tactic|
  simp only [mem_refIso, mem_rotIso, big, A, B, C, A', B', mem_ofPred_eq, X_mul, Y_mul, X_conj, Y_conj, X_sub,
    Y_sub, X_P, Y_P, P_conj])

/-- disjointness of two pieces: contradictory linear inequalities -/
local macro "tile_disj" : tactic => `(tactic| (
  intro z
  tile_unfold
  intro h hn
  casesm* _ ∨ _, _ ∧ _ <;> grind))


theorem tiled_big_A : TiledBy (big A) trio := by
  refine tiled3 (a := refIso (P (-1) 0) (P 0 4) (uP (by norm_num)))
    (b := refIso (P (-1) 1) (P 0 0) (uP (by norm_num)))
    (c := refIso (P (-1) 0) (P 2 2) (uP (by norm_num))) ?_ (by tile_disj) (by tile_disj) (by tile_disj)
  intro z
  tile_unfold
  generalize X z = x
  generalize Y z = y
  constructor
  · rintro (⟨h1, h2, h3 | h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3, h4⟩) <;>
      first | exact ⟨by grind, by grind, Or.inl (by grind)⟩ | exact ⟨by grind, by grind, Or.inr (by grind)⟩
  · rintro ⟨q1, q2, q3⟩
    have hc : (x ≤ 0 ∧ x + 2 * y ≤ 6) ∨ 6 ≤ x + 2 * y := by
      rcases q3 with q3 | q3
      · rcases le_total (x + 2 * y) 6 with s1 | s1
        · exact Or.inl ⟨by grind, s1⟩
        · exact Or.inr s1
      · exact Or.inr (by grind)
    rcases hc with ⟨s0, s1⟩ | s1
    · exact Or.inr (Or.inl ⟨by grind, by grind, by grind⟩)
    · rcases le_total (x + 2 * y) 8 with s2 | s2
      · rcases le_total x (-2) with s3 | s3
        · exact Or.inl ⟨by grind, by grind, Or.inr (by grind)⟩
        · exact Or.inr (Or.inr ⟨by grind, by grind, by grind, by grind⟩)
      · exact Or.inl ⟨by grind, by grind, Or.inl (by grind)⟩

theorem tiled_big_B : TiledBy (big B) trio := by
  refine tiled3 (a := refIso (P (-1) 1) (P 0 2) (uP (by norm_num)))
    (b := refIso (P 0 (-1)) (P 0 6) (uP (by norm_num)))
    (c := refIso (P (-1) 1) (P 0 0) (uP (by norm_num))) ?_ (by tile_disj) (by tile_disj) (by tile_disj)
  intro z
  tile_unfold
  generalize X z = x
  generalize Y z = y
  constructor
  · rintro (⟨h1, h2, h3 | h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3, h4⟩) <;>
      first | exact ⟨by grind, by grind, by grind⟩
  · rintro ⟨q1, q2, q3⟩
    rcases le_total (y - x) 6 with s1 | s1
    · rcases le_total (2 * x + y) 2 with s2 | s2
      · rcases le_total y 4 with s3 | s3
        · exact Or.inr (Or.inr ⟨by grind, by grind, by grind, by grind⟩)
        · exact Or.inl ⟨by grind, by grind, Or.inr (by grind)⟩
      · exact Or.inl ⟨by grind, by grind, Or.inl (by grind)⟩
    · exact Or.inr (Or.inl ⟨by grind, by grind, by grind⟩)

theorem tiled_big_C : TiledBy (big C) trio := by
  refine tiled3 (a := rotIso (P (-1) 0) (P 0 4) (uP (by norm_num)))
    (b := rotIso (P 1 0) (P (-2) 4) (uP (by norm_num)))
    (c := rotIso (P (-1) 0) (P 0 6) (uP (by norm_num))) ?_ (by tile_disj) (by tile_disj) (by tile_disj)
  intro z
  tile_unfold
  generalize X z = x
  generalize Y z = y
  constructor
  · rintro (⟨h1, h2, h3 | h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3, h4⟩) <;>
      first | exact ⟨by grind, by grind, by grind, by grind⟩
  · rintro ⟨q1, q2, q3, q4⟩
    rcases le_total (y - x) 6 with s1 | s1
    · rcases le_total (y - x) 4 with s2 | s2
      · exact Or.inl ⟨by grind, by grind, Or.inl (by grind)⟩
      · rcases le_total (x + y) 2 with s3 | s3
        · exact Or.inl ⟨by grind, by grind, Or.inr (by grind)⟩
        · exact Or.inr (Or.inr ⟨by grind, by grind, by grind, by grind⟩)
    · exact Or.inr (Or.inl ⟨by grind, by grind, by grind⟩)

theorem root3_big (S : Set ℂ) : ∃ e : ℂ ≃ᵢ ℂ, √((3 : ℕ) : ℝ) • S = e '' big S := by
  have hu : (starRingEnd ℂ) (P (1/√3) (1/√3)) * (starRingEnd ℂ) ((starRingEnd ℂ) (P (1/√3) (1/√3))) = 1 := by
    have := s3; have := s3p
    rw [Complex.conj_conj, mul_comm]; apply uP; field_simp; linarith
  refine ⟨rotIso _ 0 hu, ?_⟩
  ext z
  rw [mem_rotIso, Complex.conj_conj, mem_smul_set_iff_inv_smul_mem₀ (by simp), big, sub_zero]
  change _ ↔ P (2/3) (-1/3) * (P (1/√3) (1/√3) * z) ∈ S
  rw [← mul_assoc, P_mul]
  have : P (2 / 3 * (1 / √3) - -1 / 3 * (1 / √3)) (2 / 3 * (1 / √3) + -1 / 3 * (1 / √3) + -1 / 3 * (1 / √3)) =
      ((√3)⁻¹ : ℝ) := by
    have := s3; have := s3p
    apply Complex.ext
    · simp [P]; field_simp; norm_num
    · simp [P]; ring
  rw [this, Complex.real_smul]
  norm_num

theorem tiles_trio (i : Fin 3) : TiledBy (√((3 : ℕ) : ℝ) • trio i) trio := by
  obtain ⟨e, he⟩ := root3_big (trio i)
  rw [he]
  apply TiledBy.image
  match i with
  | 0 => exact tiled_big_A
  | 1 => exact tiled_big_B
  | 2 => exact tiled_big_C

theorem dist_sq (z w : ℂ) : dist z w ^ 2 =
    (X z - X w) ^ 2 + (X z - X w) * (Y z - Y w) + (Y z - Y w) ^ 2 := by
  have h := s3; have := s3p
  rw [dist_eq_norm, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp only [X, Y, sub_re, sub_im]
  field_simp
  nlinarith

theorem convex_lin (a b c : ℝ) : Convex ℝ {z : ℂ | a * X z + b * Y z ≤ c} := by
  refine convex_halfSpace_le ⟨fun x y => ?_, fun r x => ?_⟩ c
  · simp only [X, Y, add_re, add_im]; ring
  · simp only [X, Y, real_smul, re_ofReal_mul, im_ofReal_mul, smul_eq_mul]; ring

theorem convex_B : Convex ℝ B := by
  have : B = {z : ℂ | (-1) * X z + 0 * Y z ≤ 0} ∩ ({z | 1 * X z + (-1) * Y z ≤ 0} ∩ {z | 1 * X z + 2 * Y z ≤ 6}) := by
    ext z; simp only [B, mem_inter_iff, mem_ofPred_eq]
    constructor <;> rintro ⟨h1, h2, h3⟩ <;> refine ⟨?_, ?_, ?_⟩ <;> linarith
  rw [this]
  exact (convex_lin _ _ _).inter ((convex_lin _ _ _).inter (convex_lin _ _ _))
theorem convex_C : Convex ℝ C := by
  have : C = {z : ℂ | (-1) * X z + 0 * Y z ≤ 0} ∩ ({z | 1 * X z + (-1) * Y z ≤ 0} ∩
      ({z | 1 * X z + 1 * Y z ≤ 4} ∩ {z | (-1) * X z + 1 * Y z ≤ 2})) := by
    ext z; simp only [C, mem_inter_iff, mem_ofPred_eq]
    constructor <;> rintro ⟨h1, h2, h3, h4⟩ <;> refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith
  rw [this]
  exact (convex_lin _ _ _).inter ((convex_lin _ _ _).inter ((convex_lin _ _ _).inter (convex_lin _ _ _)))

theorem frontier_A : volume (frontier A) = 0 := by
  have : A = ({z : ℂ | (-1) * X z + 0 * Y z ≤ 0} ∩ ({z | 2 * X z + 1 * Y z ≤ 4} ∩ {z | 1 * X z + (-1) * Y z ≤ 0})) ∪
     ({z : ℂ | (-1) * X z + 0 * Y z ≤ 0} ∩ ({z | 2 * X z + 1 * Y z ≤ 4} ∩ {z | (-1) * X z + (-1) * Y z ≤ -2})) := by
    ext z; simp only [A, mem_inter_iff, mem_union, mem_ofPred_eq]
    constructor
    · rintro ⟨h1, h2, h3 | h3⟩
      · left; refine ⟨?_, ?_, ?_⟩ <;> linarith
      · right; refine ⟨?_, ?_, ?_⟩ <;> linarith
    · rintro (⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩)
      · exact ⟨by linarith, by linarith, Or.inl (by linarith)⟩
      · exact ⟨by linarith, by linarith, Or.inr (by linarith)⟩
  rw [this]
  refine measure_mono_null ((frontier_union_subset _ _).trans
    (union_subset_union inter_subset_left inter_subset_right)) (measure_union_null ?_ ?_) <;>
  exact Convex.addHaar_frontier _ ((convex_lin _ _ _).inter ((convex_lin _ _ _).inter (convex_lin _ _ _)))

theorem convex_iso (g : ℂ ≃ᵢ ℂ) {S : Set ℂ} (h : Convex ℝ S) : Convex ℝ (g '' S) := by
  have := h.affine_image (f := g.toRealAffineIsometryEquiv.toAffineEquiv.toAffineMap)
  simpa using this

theorem not_convex_A : ¬ Convex ℝ A := by
  intro h
  have h1 : P 0 0 ∈ A := by simp only [A, mem_ofPred_eq, X_P, Y_P]; norm_num
  have h2 : P 2 0 ∈ A := by simp only [A, mem_ofPred_eq, X_P, Y_P]; norm_num
  have h3 := h h1 h2 (a := 1/2) (b := 1/2) (by norm_num) (by norm_num) (by norm_num)
  have h4 : (1/2 : ℝ) • P 0 0 + (1/2 : ℝ) • P 2 0 = P 1 0 := by
    apply Complex.ext <;> simp [P]
  rw [h4] at h3
  simp only [A, mem_ofPred_eq, X_P, Y_P] at h3
  norm_num at h3

theorem dist_B {z w : ℂ} (hz : z ∈ B) (hw : w ∈ B) : dist z w ^ 2 ≤ 12 := by
  rw [dist_sq]
  obtain ⟨a1, a2, a3⟩ := hz
  obtain ⟨b1, b2, b3⟩ := hw
  have h1 : ((X z - X w) + 2 * (Y z - Y w)) ^ 2 ≤ 6 ^ 2 := by apply sq_le_sq' <;> linarith
  have h2 : (X z - X w) ^ 2 ≤ 2 ^ 2 := by apply sq_le_sq' <;> linarith
  nlinarith

theorem not_congr_CB (g : ℂ ≃ᵢ ℂ) : g '' C ≠ B := by
  intro h
  have h1 : P 0 0 ∈ C := by simp only [C, mem_ofPred_eq, X_P, Y_P]; norm_num
  have h2 : P 1 3 ∈ C := by simp only [C, mem_ofPred_eq, X_P, Y_P]; norm_num
  have h3 := dist_B (h ▸ mem_image_of_mem g h1) (h ▸ mem_image_of_mem g h2)
  rw [g.dist_eq, dist_sq] at h3
  simp only [X_P, Y_P] at h3
  norm_num at h3

theorem congr_symm {S T : Set ℂ} (h : ∀ g : ℂ ≃ᵢ ℂ, g '' S ≠ T) (g : ℂ ≃ᵢ ℂ) : g '' T ≠ S := by
  rintro rfl
  refine h g.symm ?_
  rw [image_image]; simp

/-- The three pieces posted in Math.SE 5159194 form a perfect self-tiling tile set of order 3. -/
theorem trio_perfect : IsPerfectSelfTiling 3 trio := by
  have AB : ∀ g : ℂ ≃ᵢ ℂ, g '' B ≠ A := fun g h => not_convex_A (h ▸ convex_iso g convex_B)
  have AC : ∀ g : ℂ ≃ᵢ ℂ, g '' C ≠ A := fun g h => not_convex_A (h ▸ convex_iso g convex_C)
  refine perfect_of ?_ ?_ tiles_trio ?_
  · intro i
    match i with
    | 0 => exact piece_A
    | 1 => exact piece_B
    | 2 => exact piece_C
  · intro i
    match i with
    | 0 => exact frontier_A
    | 1 => exact Convex.addHaar_frontier _ convex_B
    | 2 => exact Convex.addHaar_frontier _ convex_C
  · intro i j hij
    match i, j, hij with
    | 0, 0, h => exact absurd rfl h
    | 1, 1, h => exact absurd rfl h
    | 2, 2, h => exact absurd rfl h
    | 0, 1, _ => exact congr_symm AB
    | 0, 2, _ => exact congr_symm AC
    | 1, 2, _ => exact congr_symm not_congr_CB
    | 1, 0, _ => exact AB
    | 2, 0, _ => exact AC
    | 2, 1, _ => exact not_congr_CB


theorem good_mid : Good 10 129 :=
  Good.trans
    (Good.trans
    (Good.trans block10 block22)
    (Good.trans block34
    (Good.trans block46 block58)))
    (Good.trans
    (Good.trans block70 block82)
    (Good.trans block94
    (Good.trans block106 block118)))

theorem good_small : Good 1 129 :=
  Good.trans (.one order1) (Good.trans (.one order2) (Good.trans (.one ⟨trio, trio_perfect⟩)
    (Good.trans (.one order4) (Good.trans (.one order5) (Good.trans (.one order6) (Good.trans (.one order7)
    (Good.trans (.one order8) (Good.trans (.one order9) good_mid))))))))

/-- **Perfect self-tiling tile sets exist in every order `n ≥ 1`.** -/
theorem exists_perfect (n : ℕ) (hn : 1 ≤ n) : ∃ T : Fin n → Set ℂ, IsPerfectSelfTiling n T :=
  (Nat.lt_or_ge n 129).elim (good_small n hn) (exists_perfect_large n)

#print axioms exists_perfect
end PmP08
