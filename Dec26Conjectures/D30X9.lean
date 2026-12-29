import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
Remoteness with three long segments. Jandhyala, Remark 3.5, following
Allie--Du Preez--Hefty--Mafunda, arXiv:2611.27685, Conjecture 4.4.
We work in the weighted segment-cut model. Remove a longest
segment of length L, first supposing it is internal. On each side mark a largest segment (prefer a
pendant one in a tie), and select a leaf beyond that marked segment.
N is total length. Costs omit the common sum of triangular numbers.
For each segment, charge its length times the mass strictly beyond it
as seen from the leaf. This is the sum of length times distance to the
nearer endpoint over all segments, by changing the order of summation.
The graph-to-cut translation and leaf maximum principle are explained
in the report. The formal result works directly with these cut tables.
-/
namespace D30X9

/-- Contribution of a pendant segment of length a at its own leaf. -/
def f (N a : ℤ) := a * (N-a)

/-- One oriented segment. The far component has total length down.
The flag records whether the chosen leaf is on that side. -/
structure Cut where
  len : ℤ
  down : ℤ
  hit : Bool

/-- Contribution to the leaf on the opposite side of the connector. -/
def Cut.outer (c : Cut) := c.len * c.down

/-- Contribution at the selected leaf on this side of the connector. -/
def Cut.inner (c : Cut) (N : ℤ) :=
  if c.hit then c.len * (N-c.len-c.down) else c.outer

/-- One side, with largest segment a listed separately, second largest b,
and k further segments of the minimum length h. -/
structure Side where
  a : ℤ
  b : ℤ
  k : ℕ
  down : ℤ
  rest : List Cut

/-- Total length of one side. -/
def Side.mass (s : Side) (h : ℤ) := s.a + s.b + s.k * h

/-- Side's total contribution at the leaf across the connector. -/
def Side.away (s : Side) := s.a * s.down + (s.rest.map Cut.outer).sum

/-- Side's total contribution at the chosen leaf beyond its largest segment. -/
def Side.here (s : Side) (N : ℤ) :=
  s.a * (N-s.a-s.down) + (s.rest.map (fun c => c.inner N)).sum

/-- Necessary cut conditions, allowing even inconsistent cuts. When the largest
segment is pendant, choose that leaf. Otherwise the selected path also
includes a terminal cut. If all lengths are h, mark a pendant segment. -/
structure Valid (N L h : ℤ) (s : Side) : Prop where
  hb : h ≤ s.b
  ba : s.b ≤ s.a
  al : s.a ≤ L
  nonneg : 0 ≤ s.down
  labels : s.rest.map Cut.len = s.b :: List.replicate s.k h
  bounds : ∀ c ∈ s.rest, h ≤ c.len ∧ c.len ≤ L ∧ 0 ≤ c.down ∧ c.len + c.down ≤ N
  path : (s.down = 0 ∧ ∀ c ∈ s.rest, c.hit = false) ∨
    (h < s.a ∧ ∃ c ∈ s.rest, c.hit = true ∧ c.down = 0)

private theorem total_ge (g : Cut → ℤ) (cs : List Cut) (c : Cut)
    (hc : c ∈ cs) (hn : ∀ d ∈ cs, 0 ≤ g d) : g c ≤ (cs.map g).sum := by
  induction cs with
  | nil => simp at hc
  | cons a rest ih =>
    have ht : ∀ d ∈ rest, 0 ≤ g d := fun d hd => hn d (by simp [hd])
    rw [List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp hc with rfl | hr
    · have : 0 ≤ (rest.map g).sum := by
        clear ih hn hc
        induction rest with
        | nil => simp
        | cons b bs hb =>
          rw [List.map_cons, List.sum_cons]
          exact add_nonneg (ht b (by simp)) (hb (fun d hd => ht d (by simp [hd])))
      omega
    · have := ih hr ht
      have := hn a (by simp)
      omega

private theorem gain {N L h : ℤ} {s : Side} (v : Valid N L h s)
    (hp : 0 < h) (hn : L + h ≤ N) :
    s.here N = f N s.a + s.away ∨
    (h < s.a ∧ f N s.a + f N h ≤ s.here N + s.away) := by
  rcases v.path with ⟨hz, hm⟩ | ⟨ha,c,hc,hit,hd⟩
  · left
    have he : s.rest.map (fun d => d.inner N) = s.rest.map Cut.outer := by
      apply List.map_congr_left
      intro d hmem
      simp [Cut.inner, hm d hmem]
    simp [Side.here, Side.away, hz, he, f]
  right
  refine ⟨ha, ?_⟩
  have ho := total_ge Cut.outer s.rest c hc (by
    intro d hmem
    obtain ⟨h1,_,h2,_⟩ := v.bounds d hmem
    exact mul_nonneg (by omega) h2)
  have hi := total_ge (fun d => d.inner N) s.rest c hc (by
    intro d hmem
    obtain ⟨h1,_,h2,h3⟩ := v.bounds d hmem
    unfold Cut.inner Cut.outer
    split <;> exact mul_nonneg (by omega) (by omega))
  have hm : f N h ≤ c.inner N := by
    obtain ⟨h1,h2,_,_⟩ := v.bounds c hc
    simp only [Cut.inner, hit, ite_true, hd, sub_zero, f]
    linarith only [mul_nonneg (show 0 ≤ c.len - h by omega)
      (show 0 ≤ N - c.len - h by omega)]
  have hz : c.outer = 0 := by simp [Cut.outer,hd]
  unfold Side.here Side.away f at *
  linarith only [ho,hi,hm,hz]

/-- Transfer j shortest segments from t to s after turning each side into
a bouquet. The other side must keep at least two arms. -/
def Shift (L h N C : ℤ) (s t : Side) : Prop :=
  t.b = h ∧ ∃ j : ℤ, 0 ≤ j ∧ j ≤ t.k ∧
    f N s.a + L * (t.mass h - j*h) < C ∧
    f N t.a + L * (s.mass h + j*h) < C

private theorem away_nonneg {N L h : ℤ} {s : Side} (v : Valid N L h s)
    (hp : 0 < h) : 0 ≤ s.away := by
  have hrest : ∀ d ∈ s.rest, 0 ≤ d.outer := by
    intro d hd
    obtain ⟨h1,_,h2,_⟩ := v.bounds d hd
    exact mul_nonneg (by omega) h2
  have hs : 0 ≤ (s.rest.map Cut.outer).sum := by
    cases he : s.rest with
    | nil => simp
    | cons c cs =>
      rw [he] at hrest
      exact (hrest c (by simp)).trans (total_ge Cut.outer _ c (by simp) hrest)
  have := v.hb.trans v.ba
  exact add_nonneg (mul_nonneg (by omega) v.nonneg) hs

private theorem steps (A B w C : ℤ) (hs : A+B+w < 2*C)
    (hb : B < C) (k : ℕ) (he : A - k*w < C) :
    ∃ j : ℤ, 0 ≤ j ∧ j ≤ k ∧ A-j*w < C ∧ B+j*w < C := by
  induction k with
  | zero =>
    simp at he
    exact ⟨0,by simp,by simp,by simpa,by simpa⟩
  | succ k ih =>
    by_cases hx : A - k*w < C
    · obtain ⟨j,j0,jk,hj,hm⟩ := ih hx
      exact ⟨j,j0,by omega,hj,hm⟩
    · refine ⟨↑(k+1 : ℕ),by omega,le_rfl,he,?_⟩
      rw [Nat.cast_succ, add_mul, one_mul]
      omega

private theorem improve {N L h C : ℤ} {s t : Side}
    (v : Valid N L h s) (u : Valid N L h t)
    (hp : 0 < h) (hl : h ≤ L) (hn : N = L + s.mass h + t.mass h)
    (ht : t.b = h)
    (hx : C ≤ f N s.a + L*t.mass h)
    (hs : f N s.a + L*t.mass h + (f N t.a + L*s.mass h) + f N h ≤ 2*C) :
    f N L < C ∨ Shift L h N C s t := by
  have ht1 : h ≤ t.a := u.hb.trans u.ba
  have hs1 : h ≤ s.a := v.hb.trans v.ba
  have sa : s.a + h ≤ s.mass h := by
    unfold Side.mass
    have := mul_nonneg (Int.natCast_nonneg s.k) hp.le
    have := v.hb
    omega
  have ta : t.a + h ≤ t.mass h := by
    unfold Side.mass
    have := mul_nonneg (Int.natCast_nonneg t.k) hp.le
    omega
  have hh : L*h < f N h := by
    unfold f
    linarith only [mul_pos hp (show 0 < N - h - L by omega)]
  let A := f N s.a + L*t.mass h
  let B := f N t.a + L*s.mass h
  have hstep : A + B + L*h < 2*C := by unfold A B; omega
  have hw := mul_pos (show 0 < L by omega) hp
  have hb : B < C := by change C ≤ A at hx; omega
  by_cases he : A - (t.k : ℤ)*(L*h) < C
  · obtain ⟨j,h0,hk,hj,hj'⟩ := steps A B (L*h) C hstep hb t.k he
    right
    refine ⟨ht,j,h0,hk,?_,?_⟩
    · unfold A at hj
      linarith only [hj]
    · unfold B at hj'
      linarith only [hj']
  · left
    have hb' : B + t.k*(L*h) + L*h < C := by omega
    have hgap : 0 < t.a * (N - L - t.a) := mul_pos (by omega) (by omega)
    have hform : N = L + s.mass h + (t.a + h + t.k*h) := by
      rw [hn]
      simp [Side.mass, ht]
    unfold B f at hb'
    unfold f
    linarith only [hb', hgap, congrArg (fun x : ℤ => L*x) hform]

/-- Either take a star, flatten the two sides in place, or move a batch of
shortest arms between the two flattened sides. The alternatives include only competitors with
maximum leaf cost strictly less than C. -/
def Better (L h N C : ℤ) (s t : Side) : Prop :=
  f N L < C ∨
  (f N s.a + L*t.mass h < C ∧ f N t.a + L*s.mass h < C) ∨
  Shift L h N C s t ∨ Shift L h N C t s

/-- A longest segment L, internal, and at most two other segments longer
than h. If a further internal segment exists, a star or double star beats
even the larger of the two selected leaf costs. -/
theorem three_long (N L h : ℤ) (s t : Side)
    (v : Valid N L h s) (u : Valid N L h t)
    (hp : 0 < h) (hl : h < L) (hn : N = L + s.mass h + t.mass h)
    (few : (h < s.a → t.b = h) ∧ (h < t.a → s.b = h))
    (internal : 0 < s.away + t.away) :
    Better L h N
      (max (s.here N + L*t.mass h + t.away) (t.here N + L*s.mass h + s.away)) s t := by
  let C := max (s.here N + L*t.mass h + t.away) (t.here N + L*s.mass h + s.away)
  have cx : s.here N + L*t.mass h + t.away ≤ C := le_max_left _ _
  have cy : t.here N + L*s.mass h + s.away ≤ C := le_max_right _ _
  have hsize : L + h ≤ N := by
    unfold Side.mass at hn
    have := mul_nonneg (Int.natCast_nonneg s.k) hp.le
    have := mul_nonneg (Int.natCast_nonneg t.k) hp.le
    have := v.hb
    have := v.ba
    have := u.hb
    have := u.ba
    omega
  have gs := gain v hp hsize
  have gt := gain u hp hsize
  have hz : 0 ≤ f N h := mul_nonneg hp.le (by omega)
  change Better L h N C s t
  by_cases hx : C ≤ f N s.a + L*t.mass h
  · rcases gs with he | ⟨ha,he⟩
    · omega
    have ht : f N t.a ≤ t.here N + t.away := by
      rcases gt with ht | ⟨_,ht⟩
      · -- A pendant maximum contributes its own cost plus all off-path terms.
        have : 0 ≤ t.away := away_nonneg u hp
        omega
      · omega
    rcases improve v u hp hl.le hn (few.1 ha) hx (by omega) with h1 | h2
    · exact Or.inl h1
    · exact Or.inr (Or.inr (Or.inl h2))
  by_cases hy : C ≤ f N t.a + L*s.mass h
  · rcases gt with he | ⟨ha,he⟩
    · omega
    have hs : f N s.a ≤ s.here N + s.away := by
      rcases gs with hs | ⟨_,hs⟩
      · have : 0 ≤ s.away := away_nonneg v hp
        omega
      · omega
    rcases improve u v hp hl.le (by omega) (few.2 ha) hy (by omega) with h1 | h2
    · exact Or.inl h1
    · exact Or.inr (Or.inr (Or.inr h2))
  exact Or.inr (Or.inl ⟨by omega, by omega⟩)

/-- Split the same segments into two bouquets joined by L. The two largest
arms of each side stay on that side. Only the k additional copies of h
are pooled and divided again. This is the maximum excess of the leaves. -/
def doubleStar (N L h : ℤ) (s t : Side) (i j : ℕ) : ℤ :=
  max (f N s.a + L * (t.a + t.b + j*h)) (f N t.a + L * (s.a + s.b + i*h))

/-- In the internal case, the construction returns an actual redistribution
of the short arms with the same total count, or a strictly better star. -/
theorem strict_replacement (N L h : ℤ) (s t : Side)
    (v : Valid N L h s) (u : Valid N L h t)
    (hp : 0 < h) (hl : h < L) (hn : N = L + s.mass h + t.mass h)
    (few : (h < s.a → t.b = h) ∧ (h < t.a → s.b = h))
    (internal : 0 < s.away + t.away) :
    let C := max (s.here N + L*t.mass h + t.away) (t.here N + L*s.mass h + s.away)
    f N L < C ∨ ∃ i j : ℕ, i + j = s.k + t.k ∧ doubleStar N L h s t i j < C := by
  intro C
  rcases three_long N L h s t v u hp hl hn few internal with
    hs | ⟨hx,hy⟩ | ⟨_,r,h0,hk,hx,hy⟩ | ⟨_,r,h0,hk,hy,hx⟩
  · exact Or.inl hs
  · exact Or.inr ⟨s.k,t.k,rfl,max_lt hx hy⟩
  · right
    refine ⟨s.k+r.toNat,t.k-r.toNat,by omega,max_lt ?_ ?_⟩
    · have he : t.a + t.b + ((t.k-r.toNat : ℕ) : ℤ)*h = t.mass h - r*h := by
        rw [show ((t.k-r.toNat : ℕ) : ℤ) = t.k - r by omega]
        unfold Side.mass
        ring
      rw [he]
      exact hx
    · have he : s.a + s.b + ((s.k+r.toNat : ℕ) : ℤ)*h = s.mass h + r*h := by
        rw [show ((s.k+r.toNat : ℕ) : ℤ) = s.k + r by omega]
        unfold Side.mass
        ring
      rw [he]
      exact hy
  · right
    refine ⟨s.k-r.toNat,t.k+r.toNat,by omega,max_lt ?_ ?_⟩
    · have he : t.a + t.b + ((t.k+r.toNat : ℕ) : ℤ)*h = t.mass h + r*h := by
        rw [show ((t.k+r.toNat : ℕ) : ℤ) = t.k + r by omega]
        unfold Side.mass
        ring
      rw [he]
      exact hx
    · have he : s.a + s.b + ((s.k-r.toNat : ℕ) : ℤ)*h = s.mass h - r*h := by
        rw [show ((s.k-r.toNat : ℕ) : ℤ) = s.k - r by omega]
        unfold Side.mass
        ring
      rw [he]
      exact hy

/-- For a pendant longest segment, the leaf at its tip already costs
strictly more than a star if any internal segment remains. All other
cuts are oriented away from the tip. -/
theorem pendant_longest (N L : ℤ) (cs : List Cut)
    (bounds : ∀ c ∈ cs, 0 < c.len ∧ 0 ≤ c.down)
    (internal : ∃ c ∈ cs, 0 < c.down) :
    f N L < f N L + (cs.map Cut.outer).sum := by
  obtain ⟨c,hc,hd⟩ := internal
  have hp : 0 < c.outer := mul_pos (bounds c hc).1 hd
  have hm := total_ge Cut.outer cs c hc (by
    intro d hmem
    exact mul_nonneg (bounds d hmem).1.le (bounds d hmem).2)
  omega

#print axioms three_long
#print axioms strict_replacement
#print axioms pendant_longest
end D30X9
