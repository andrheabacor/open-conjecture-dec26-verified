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

namespace PmN08Fix
open Set Complex
open scoped Pointwise

/-- `Q` is tiled by one congruent copy of each `T i` (reflections allowed): the copies cover `Q` exactly and
their interiors are pairwise disjoint. -/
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

/-- First coordinate of `z` in the basis `1`, `e^{iπ/3}`. -/
noncomputable def X (z : ℂ) : ℝ := z.re - z.im / √3
/-- Second coordinate of `z` in the basis `1`, `e^{iπ/3}`. -/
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

/-- The arrowhead of Math.SE 5159194: polygon with vertices `P 0 0`, `P 0 4`, `P 2 0`, `P 1 1`. -/
def A : Set ℂ := {z | 0 ≤ X z ∧ 2 * X z + Y z ≤ 4 ∧ (X z ≤ Y z ∨ 2 ≤ X z + Y z)}
/-- The triangle of Math.SE 5159194: vertices `P 0 0`, `P 0 3`, `P 2 2`. -/
def B : Set ℂ := {z | 0 ≤ X z ∧ X z ≤ Y z ∧ X z + 2 * Y z ≤ 6}
/-- The quadrilateral of Math.SE 5159194: vertices `P 0 0`, `P 0 2`, `P 1 3`, `P 2 2`. -/
def C : Set ℂ := {z | 0 ≤ X z ∧ X z ≤ Y z ∧ X z + Y z ≤ 4 ∧ Y z ≤ X z + 2}
/-- Interior description of `A`. -/
def A' : Set ℂ := {z | 0 < X z ∧ 2 * X z + Y z < 4 ∧ (X z < Y z ∨ 2 < X z + Y z)}
/-- Interior description of `B`. -/
def B' : Set ℂ := {z | 0 < X z ∧ X z < Y z ∧ X z + 2 * Y z < 6}
/-- Interior description of `C`. -/
def C' : Set ℂ := {z | 0 < X z ∧ X z < Y z ∧ X z + Y z < 4 ∧ Y z < X z + 2}

/-- The three pieces posted in Math.SE 5159194. -/
def trio : Fin 3 → Set ℂ := ![A, B, C]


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

/-- An admissible planar piece: compact, equal to the closure of its interior, with nonempty connected interior.
So pieces that fall apart or hang together only at a point are excluded. -/
structure IsPiece (S : Set ℂ) : Prop where
  compact : IsCompact S
  regular : closure (interior S) = S
  connected : IsConnected (interior S)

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
  casesm* _ ∨ _, _ ∧ _ <;> linarith))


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
      first | exact ⟨by linarith, by linarith, Or.inl (by linarith)⟩ | exact ⟨by linarith, by linarith, Or.inr (by linarith)⟩
  · rintro ⟨q1, q2, q3⟩
    have hc : (x ≤ 0 ∧ x + 2 * y ≤ 6) ∨ 6 ≤ x + 2 * y := by
      rcases q3 with q3 | q3
      · rcases le_total (x + 2 * y) 6 with s1 | s1
        · exact Or.inl ⟨by linarith, s1⟩
        · exact Or.inr s1
      · exact Or.inr (by linarith)
    rcases hc with ⟨s0, s1⟩ | s1
    · exact Or.inr (Or.inl ⟨by linarith, by linarith, by linarith⟩)
    · rcases le_total (x + 2 * y) 8 with s2 | s2
      · rcases le_total x (-2) with s3 | s3
        · exact Or.inl ⟨by linarith, by linarith, Or.inr (by linarith)⟩
        · exact Or.inr (Or.inr ⟨by linarith, by linarith, by linarith, by linarith⟩)
      · exact Or.inl ⟨by linarith, by linarith, Or.inl (by linarith)⟩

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
      first | exact ⟨by linarith, by linarith, by linarith⟩
  · rintro ⟨q1, q2, q3⟩
    rcases le_total (y - x) 6 with s1 | s1
    · rcases le_total (2 * x + y) 2 with s2 | s2
      · rcases le_total y 4 with s3 | s3
        · exact Or.inr (Or.inr ⟨by linarith, by linarith, by linarith, by linarith⟩)
        · exact Or.inl ⟨by linarith, by linarith, Or.inr (by linarith)⟩
      · exact Or.inl ⟨by linarith, by linarith, Or.inl (by linarith)⟩
    · exact Or.inr (Or.inl ⟨by linarith, by linarith, by linarith⟩)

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
      first | exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  · rintro ⟨q1, q2, q3, q4⟩
    rcases le_total (y - x) 6 with s1 | s1
    · rcases le_total (y - x) 4 with s2 | s2
      · exact Or.inl ⟨by linarith, by linarith, Or.inl (by linarith)⟩
      · rcases le_total (x + y) 2 with s3 | s3
        · exact Or.inl ⟨by linarith, by linarith, Or.inr (by linarith)⟩
        · exact Or.inr (Or.inr ⟨by linarith, by linarith, by linarith, by linarith⟩)
    · exact Or.inr (Or.inl ⟨by linarith, by linarith, by linarith⟩)

/-- `S` and `T` have the same shape: `T` is a scaled isometric copy of `S`. -/
def SameShape (S T : Set ℂ) : Prop :=
  ∃ (c : ℝ) (g : ℂ ≃ᵢ ℂ), 0 < c ∧ g '' (c • S) = T

/-- Perfect self-tiling tile set (perfect setiset) of order `n`, after Sallows (2012, 2014): `n` connected pieces, no
two of the same shape, such that the `√n` times enlarged copy of every piece is tiled by one copy of each piece. -/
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

/-- How a move acts on the index of a cell. -/
def Move.act (m : Move) (c : ℤ × ℤ) : ℤ × ℤ :=
  (if m.sx then m.a - c.1 else m.a + c.1, if m.sy then m.b - c.2 else m.b + c.2)

/-- offset of the isometry realising a move -/
noncomputable def Move.off (n : ℕ) (m : Move) : ℂ :=
  ⟨if m.sx then m.a + 1 else m.a, (if m.sy then m.b + 1 else m.b) / √(n:ℝ)⟩

theorem u1 : (1:ℂ) * (starRingEnd ℂ) 1 = 1 := by simp
theorem u2 : (-1:ℂ) * (starRingEnd ℂ) (-1) = 1 := by simp

/-- The isometry of the plane realising a move of the grid. -/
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
    m.iso n '' region n S = PmN08Fix.region n (m.act '' S) := by
  ext z
  simp only [PmN08Fix.region, image_iUnion, mem_iUnion, m.mem_iso hn, mem_image, exists_prop]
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
    (∀ c ∈ S, ∀ c' ∈ S, ∃ d ∈ S', ∃ d' ∈ S', ((c'.2 + 1 - c.2 : ℤ) : ℝ) ≤ √(n:ℝ) * ((d'.1 - d.1 + 1 : ℤ) : ℝ)) := by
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
    intro c hc c' hc'
    have cr : ∀ (x : ℝ), √(n:ℝ) * (x / √(n:ℝ)) = x := fun x => by field_simp
    have m1 : (⟨c.1, c.2 / √(n:ℝ)⟩ : ℂ) ∈ region n S := mem_region.2 ⟨c, hc, by
      refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [cr] <;> linarith⟩
    have m2 : (⟨c'.1, (c'.2 + 1) / √(n:ℝ)⟩ : ℂ) ∈ region n S := mem_region.2 ⟨c', hc', by
      refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [cr] <;> linarith⟩
    have k := key ⟨c'.1, (c'.2 + 1) / √(n:ℝ)⟩ ⟨c.1, c.2 / √(n:ℝ)⟩
    obtain ⟨d, hd, d1, d2, -⟩ := mem_region.1 (h ▸ mem_image_of_mem g m1)
    obtain ⟨d', hd', d1', d2', -⟩ := mem_region.1 (h ▸ mem_image_of_mem g m2)
    have k2 : ((c'.2 + 1 - c.2 : ℤ) : ℝ) = √(n:ℝ) * (((c'.2:ℝ) + 1) / √(n:ℝ) - c.2 / √(n:ℝ)) := by
      rw [mul_sub, cr, cr]; push_cast; ring
    have k3 := le_abs_self (((c'.2:ℝ) + 1) / √(n:ℝ) - c.2 / √(n:ℝ))
    simp only [sub_im, sub_re] at k
    rcases abs_cases ((g ⟨c'.1, (c'.2 + 1) / √(n:ℝ)⟩).re - (g ⟨c.1, c.2 / √(n:ℝ)⟩).re) with ⟨e, -⟩ | ⟨e, -⟩
    · refine ⟨d, hd, d', hd', ?_⟩
      rw [k2]; gcongr; push_cast; linarith
    · refine ⟨d', hd', d, hd, ?_⟩
      rw [k2]; gcongr; push_cast; linarith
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

/-- A move followed by a shift by `(p, q)`. -/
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
  split_ifs at h0 h1 h2 <;> omega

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
    have h0 := (H 0 0).1 (by omega)
    have h1 := (H 1 u').1 (by omega)
    cases sx <;> simp only [Bool.false_eq_true, ite_false, ite_true] at h0 h1
    · left; refine ⟨rfl, ?_⟩; split_ifs at h0 h1 <;> omega
    · right; refine ⟨rfl, ?_⟩; split_ifs at h0 h1 <;> omega
  have a1 := (H 0 0).1 (by omega)
  have a2 := mt (H 0 (-1)).2 (by omega)
  have a3 := (H 0 (n - t' - 1)).1 (by omega)
  have a4 := mt (H 0 (n - t')).2 (by omega)
  have b1 := (H 1 u').1 (by omega)
  have b2 := mt (H 1 (u' - 1)).2 (by omega)
  have b3 := (H 1 (u' + t' - 1)).1 (by omega)
  have b4 := mt (H 1 (u' + t')).2 (by omega)
  rcases ha with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> cases sy <;>
    norm_num at a1 a2 a3 a4 b1 b2 b3 b4 <;> omega

theorem TT_eq {n t u t' u' : ℤ} (ht' : 0 < t') (hu' : 0 < u')
    (h' : t' + u' < n) (m : Move) (he : TS n t' u' = m.act '' TS n t u) :
    (t = t' ∧ u = u') ∨ (t = u' ∧ u = t') := by
  have H : ∀ i j, (i, j) ∈ TS n t' u' ↔ (i, j) ∈ m.act '' TS n t u := fun i j => by rw [he]
  simp only [Move.mem_image, mem_TS] at H
  obtain ⟨sx, sy, a, b⟩ := m
  have ha : (sx = false ∧ a = 0) ∨ (sx = true ∧ a = 2) := by
    have h0 := (H 0 0).1 (by omega)
    have h1 := (H 2 0).1 (by omega)
    cases sx <;> simp only [Bool.false_eq_true, ite_false, ite_true] at h0 h1
    · left; refine ⟨rfl, ?_⟩; split_ifs at h0 h1 <;> omega
    · right; refine ⟨rfl, ?_⟩; split_ifs at h0 h1 <;> omega
  have a1 := (H 0 0).1 (by omega)
  have a2 := mt (H 0 (-1)).2 (by omega)
  have a3 := (H 0 (t' - 1)).1 (by omega)
  have a4 := mt (H 0 t').2 (by omega)
  have b1 := (H 2 0).1 (by omega)
  have b2 := mt (H 2 (-1)).2 (by omega)
  have b3 := (H 2 (u' - 1)).1 (by omega)
  have b4 := mt (H 2 u').2 (by omega)
  rcases ha with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> cases sy <;>
    norm_num at a1 a2 a3 a4 b1 b2 b3 b4 <;> omega

/-- A label `(false, x, y)` stands for the two-column piece `JS n (4x) (4y)`,
`(true, x, y)` for the three-column piece `TS n (4x) (4y)`. -/
abbrev Label := Bool × ℕ × ℕ

/-- The piece, as a set of cells, that belongs to a label. -/
def shp (n : ℕ) (l : Label) : Set (ℤ × ℤ) :=
  if l.1 then TS n (4 * l.2.1) (4 * l.2.2) else JS n (4 * l.2.1) (4 * l.2.2)

/-- the four pieces of a group of four -/
def lab4 (x y z : ℕ) : Fin 4 → Label := ![(false, x, y), (true, x, y), (true, y, z), (false, z, y)]
/-- the three pieces of a group of three -/
def lab3 (t s : ℕ) : Fin 3 → Label := ![(false, t, 0), (true, t, s), (false, s, t)]

/-- How the four pieces of a group are placed to fill a `4` by `n` rectangle. -/
def mv4 (n : ℕ) : Fin 4 → Move :=
  ![⟨false, false, 0, 0⟩, ⟨false, true, 0, n - 1⟩, ⟨false, false, 1, 0⟩, ⟨true, true, 3, n - 1⟩]
/-- How the three pieces of a group are placed to fill a `3` by `n` rectangle. -/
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
  omega

theorem rect4' {n b x y z : ℕ} (hv : ∀ r, Valid n b (lab4 x y z r)) (X Y : ℤ) (r r' : Fin 4)
    (h : (X, Y) ∈ (mv4 n r).act '' shp n (lab4 x y z r))
    (h' : (X, Y) ∈ (mv4 n r').act '' shp n (lab4 x y z r')) : r = r' := by
  have v0 := hv 0; have v1 := hv 1; have v2 := hv 2; have v3 := hv 3
  rw [Move.mem_image] at h h'
  simp [Valid, lab4] at v0 v1 v2 v3
  fin_cases r <;> fin_cases r' <;> first | rfl | (
    exfalso
    simp [lab4, mv4, shp, mem_JS, mem_TS] at h h'
    omega)

theorem rect3 {n b t s : ℕ} (hv : ∀ r, Valid n b (lab3 t s r)) (X Y : ℤ) :
    (∃ r, (X, Y) ∈ (mv3 n r).act '' shp n (lab3 t s r)) ↔ 0 ≤ X ∧ X < 3 ∧ 0 ≤ Y ∧ Y < n := by
  have v0 := hv 0; have v1 := hv 1; have v2 := hv 2
  simp only [Fin.exists_fin_succ, Move.mem_image]
  simp [Valid, lab3, mv3, shp, mem_JS, mem_TS] at v0 v1 v2 ⊢
  omega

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
        · obtain ⟨g, g1, g2⟩ := line_ex hn (j + 4 * x) (by omega) (by omega)
          have := (line_div hn g).2.2.2 x v4
          refine ⟨g, ?_⟩
          split_ifs <;> omega
        · obtain ⟨g, g1, g2⟩ := line_ex hn (j - 4 * y) (by omega) (by omega)
          refine ⟨g, ?_⟩
          split_ifs <;> omega
      · rintro ⟨g, h1, h2, h3⟩
        obtain ⟨d1, d2, d3, d4⟩ := line_div hn g
        have := d4 x v4
        split_ifs at h1 h2 h3 <;> omega
    · obtain ⟨d1, d2, d3, d4⟩ := line_div hn g
      obtain ⟨d1', d2', d3', d4'⟩ := line_div hn g'
      dsimp only at h1 h2 h3 h4 h5
      split_ifs at h1 h2 h3 h4 h5 <;> first
        | omega
        | exact line_uniq g g' (j - 4 * y) (by omega) (by omega) (by omega) (by omega)
        | exact line_uniq g g' (j + 4 * x) (by omega) (by omega) (by omega) (by omega)
  · simp only [Valid, ite_true] at hv
    obtain ⟨v1, v2, v3, v4⟩ := hv
    refine ⟨fun g => if start g < 4 * x then 0 else if start g < 4 * (x + y : ℕ) then 2 else 1,
      fun g => if start g < 4 * x then start g else if start g < 4 * (x + y : ℕ) then start g - 4 * x
        else start g - 4 * (x + y : ℕ), fun i j => ?_, fun g g' j h1 h2 h3 h4 h5 => ?_⟩
    · simp only [shp, ite_true, mem_TS]
      constructor
      · rintro (⟨rfl, h1, h2⟩ | ⟨rfl, h1, h2⟩ | ⟨rfl, h1, h2⟩)
        · obtain ⟨g, g1, g2⟩ := line_ex hn j (by omega) (by omega)
          refine ⟨g, ?_⟩
          split_ifs <;> omega
        · obtain ⟨g, g1, g2⟩ := line_ex hn (j + 4 * (x + y : ℕ)) (by omega) (by omega)
          have e1 := (line_div hn g).2.2.2 x (by omega)
          have e2 := (line_div hn g).2.2.2 (x + y) v4
          refine ⟨g, ?_⟩
          split_ifs <;> omega
        · obtain ⟨g, g1, g2⟩ := line_ex hn (j + 4 * x) (by omega) (by omega)
          have e1 := (line_div hn g).2.2.2 x (by omega)
          refine ⟨g, ?_⟩
          split_ifs <;> omega
      · rintro ⟨g, h1, h2, h3⟩
        obtain ⟨d1, d2, d3, d4⟩ := line_div hn g
        have e1 := d4 x (by omega)
        have e2 := d4 (x + y) v4
        split_ifs at h1 h2 h3 <;> omega
    · obtain ⟨d1, d2, d3, d4⟩ := line_div hn g
      obtain ⟨d1', d2', d3', d4'⟩ := line_div hn g'
      dsimp only at h1 h2 h3 h4 h5
      split_ifs at h1 h2 h3 h4 h5 <;> first
        | omega
        | exact line_uniq g g' j (by omega) (by omega) (by omega) (by omega)
        | exact line_uniq g g' (j + 4 * x) (by omega) (by omega) (by omega) (by omega)
        | exact line_uniq g g' (j + 4 * (x + y : ℕ)) (by omega) (by omega) (by omega) (by omega)

/-- index set of the pieces: `b` groups of four and `a` groups of three -/
abbrev Idx (a b : ℕ) := (Fin b × Fin 4) ⊕ (Fin a × Fin 3)

/-- The labels of all pieces, group by group. -/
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

/-- some column has at least a third of all cells -/
theorem shp_tall {n b : ℕ} {l : Label} (hv : Valid n b l) :
    ∃ i L : ℤ, (i, 0) ∈ shp n l ∧ (i, L - 1) ∈ shp n l ∧ (n:ℤ) ≤ 3 * L := by
  obtain ⟨k, x, y⟩ := l
  cases k <;> simp only [Valid, Bool.false_eq_true, ite_false, ite_true] at hv <;>
    simp only [shp, Bool.false_eq_true, ite_false, ite_true, mem_JS, mem_TS]
  · exact ⟨0, n - 4 * x, by omega, by omega, by omega⟩
  · by_cases h1 : (n:ℤ) ≤ 3 * (4 * x)
    · exact ⟨0, 4 * x, by omega, by omega, h1⟩
    by_cases h2 : (n:ℤ) ≤ 3 * (4 * y)
    · exact ⟨2, 4 * y, by omega, by omega, h2⟩
    · exact ⟨1, n - 4 * x - 4 * y, by omega, by omega, by omega⟩

theorem shp_width {n : ℕ} {l : Label} {i j : ℤ} (h : (i, j) ∈ shp n l) : 0 ≤ i ∧ i ≤ 2 := by
  obtain ⟨k, x, y⟩ := l
  cases k <;> simp only [shp, Bool.false_eq_true, ite_false, ite_true, mem_JS, mem_TS] at h <;> omega

theorem shp_noncongr {n b : ℕ} (hn : 82 ≤ n) {l l' : Label} (hv : Valid n b l) (hv' : Valid n b l')
    (g : ℂ ≃ᵢ ℂ) (h : g '' region n (shp n l) = region n (shp n l')) : Same n l l' := by
  rcases rigid (by omega) (shp_finite n l) (shp_nonempty hv) (shp_finite n l') (shp_nonempty hv') g h with ⟨m, hm⟩ | hr
  · obtain ⟨k, x, y⟩ := l
    obtain ⟨k', x', y'⟩ := l'
    cases k <;> cases k' <;> simp only [Valid, Bool.false_eq_true, ite_false, ite_true] at hv hv' <;>
      simp only [shp, Bool.false_eq_true, ite_false, ite_true] at hm <;> simp only [Same]
    · have := JJ_eq (by omega) (by omega) (by omega) m hm
      simp only [true_and, Bool.false_eq_true, false_and, false_or]; omega
    · exact absurd hm (JT_ne (by omega) (by omega) (by omega) m)
    · exact absurd hm (TJ_ne (by omega) (by omega) (by omega) m)
    · have := TT_eq (by omega) (by omega) (by omega) m hm
      simp only [true_and, Bool.true_eq_false, false_and, or_false]; omega
  · exfalso
    obtain ⟨i, L, h1, h2, h3⟩ := shp_tall hv
    obtain ⟨⟨d1, d2⟩, hd, ⟨e1, e2⟩, he, hh⟩ := hr _ h1 _ h2
    have w1 := shp_width hd
    have w2 := shp_width he
    have hq := rsq (n := n)
    have hp := rpos (n := n) (by omega)
    have a1 : ((e1 - d1 + 1 : ℤ) : ℝ) ≤ 3 := by exact_mod_cast (by omega : e1 - d1 + 1 ≤ 3)
    have a2 : (n:ℝ) ≤ 3 * ((L - 1 + 1 - 0 : ℤ) : ℝ) := by
      have : (n:ℤ) ≤ 3 * (L - 1 + 1 - 0) := by omega
      exact_mod_cast this
    have a3 : √(n:ℝ) * ((e1 - d1 + 1 : ℤ) : ℝ) ≤ √(n:ℝ) * 3 := mul_le_mul_of_nonneg_left a1 hp.le
    have a4 : √(n:ℝ) * √(n:ℝ) ≤ √(n:ℝ) * 9 := by rw [hq]; simp only at hh; linarith
    have a5 : √(n:ℝ) ≤ 9 := le_of_mul_le_mul_left a4 hp
    have a6 : (82:ℝ) ≤ n := by exact_mod_cast hn
    nlinarith

theorem perfect_of_params {n a b : ℕ} (hn : n = 4 * b + 3 * a) (h82 : 82 ≤ n) (x y z t s : ℕ → ℕ)
    (V : ∀ i : Idx a b, Valid n b (labs x y z t s i))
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
    exact hij (e.injective (I _ _ (shp_noncongr h82 (V _) (V _) g hg)))

/-- For every `n ≥ 345` there is a perfect self-tiling tile set of order `n`. Nothing is claimed here for smaller `n`. -/
theorem exists_perfect_large (n : ℕ) (h : 345 ≤ n) : ∃ T : Fin n → Set ℂ, IsPerfectSelfTiling n T := by
  obtain ⟨a, b, hn, ha⟩ : ∃ a b, n = 4 * b + 3 * a ∧ a ≤ 3 :=
    ⟨(4 - n % 4) % 4, (n - 3 * ((4 - n % 4) % 4)) / 4, by omega, by omega⟩
  refine perfect_of_params hn (by omega) (fun g => 12 + 2 * (g / 8)) (fun g => 1 + g % 8)
    (fun g => 13 + 2 * (g / 8)) (fun g => 9 + g) (fun _ => 12) ?_ ?_
  · rintro (⟨⟨g, hg⟩, r⟩ | ⟨⟨g, hg⟩, r⟩) <;> fin_cases r <;> simp [labs, lab4, lab3, Valid] <;> omega
  · rintro (⟨⟨g, hg⟩, r⟩ | ⟨⟨g, hg⟩, r⟩) (⟨⟨g', hg'⟩, r'⟩ | ⟨⟨g', hg'⟩, r'⟩) <;> fin_cases r <;> fin_cases r' <;>
      simp [labs, lab4, lab3, Same] <;> omega


#print axioms trio_perfect
#print axioms exists_perfect_large
end PmN08Fix
