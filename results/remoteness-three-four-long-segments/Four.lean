import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
Remoteness with four long segments. Jandhyala, Remark 3.5, following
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
namespace D30X9Four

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
an optional third long segment (extra = 0 if absent),
and k further segments of the minimum length h. -/
structure Side where
  a : ℤ
  b : ℤ
  extra : ℤ
  k : ℕ
  down : ℤ
  rest : List Cut

/-- Total length of one side. -/
def Side.mass (s : Side) (h : ℤ) := s.a + s.b + s.extra + s.k * h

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
  ex : 0 ≤ s.extra
  opt : s.extra = 0 ∨ (h < s.extra ∧ s.extra ≤ s.b)
  far : s.down ≤ s.mass h - s.a
  labels : s.rest.map Cut.len = s.b :: ((if s.extra = 0 then [] else [s.extra]) ++ List.replicate s.k h)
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
    (h < s.a ∧ f N s.a + f N h ≤ s.here N + s.away ∧
      s.a * (N - s.a - s.down) + f N h ≤ s.here N) := by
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
  constructor
  · linarith only [ho,hi,hm,hz]
  · linarith only [hi,hm]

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
  have := v.ex
  have zero : t.extra = 0 := by have := u.opt; omega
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
      simp [Side.mass, ht, zero]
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

/-- Move the marked segment from s to t, together with some shortest arms.
Only r arms of length h remain on the first side. -/
def Group (L h N C : ℤ) (s t : Side) : Prop :=
  s.b = h ∧ ∃ r : ℤ, 2 ≤ r ∧ r ≤ (s.k : ℤ)+1 ∧
    f N h + L*(N-L-r*h) < C ∧
    f N (max s.a t.a) + L*(r*h) < C

private theorem grouped {N L h C : ℤ} {s t : Side}
    (v : Valid N L h s) (u : Valid N L h t)
    (hp : 0 < h) (hl : h < L) (hn : N = L + s.mass h + t.mass h)
    (hh : s.b = h)
    (hx : s.here N + L*t.mass h + t.away ≤ C)
    (hc : s.a * (N - s.a - s.down) + f N h ≤ s.here N)
    (hs : f N s.a + L*t.mass h + (f N t.a + L*s.mass h) + f N h ≤ 2*C) :
    f N L < C ∨ Group L h N C s t := by
  have ha := v.hb.trans v.ba
  have hb := u.hb.trans u.ba
  have zero : s.extra = 0 := by have := v.opt; omega
  have hm : s.mass h = s.a + h + s.k*h := by simp [Side.mass, hh, zero]
  have ht : 0 < t.mass h := by
    have := u.ex
    have := u.hb
    have := mul_nonneg (Int.natCast_nonneg t.k) hp.le
    unfold Side.mass
    omega
  have hsm : 0 < s.mass h := by
    have := mul_nonneg (Int.natCast_nonneg s.k) hp.le
    omega
  let A := f N h + L*(N-L-h)
  let B := f N (max s.a t.a) + L*h
  have hw := mul_pos (show 0 < L by omega) hp
  have hgap : f N L < A := by
    unfold A f
    have := mul_nonneg (Int.natCast_nonneg s.k) hp.le
    linarith only [mul_pos hp (show 0 < N-L-h by omega)]
  by_cases small : A < C
  · exact Or.inl (hgap.trans small)
  have hx' : L*h < f N s.a := by
    have := v.al
    have := u.hb
    have := u.ex
    have := mul_nonneg (Int.natCast_nonneg t.k) hp.le
    have := mul_nonneg (Int.natCast_nonneg s.k) hp.le
    unfold Side.mass at hn
    unfold f
    linarith only [mul_pos (show 0 < s.a by omega) (show 0 < N-s.a-L by omega),
      mul_nonneg (show 0 ≤ L by omega) (show 0 ≤ s.a-h by omega)]
  have hy' : L*h < f N t.a := by
    have := u.hb
    have := u.ex
    have := mul_nonneg (Int.natCast_nonneg t.k) hp.le
    unfold Side.mass at hn
    unfold f
    linarith only [mul_pos (show 0 < t.a by omega) (show 0 < N-t.a-L by omega),
      mul_nonneg (show 0 ≤ L by omega) (show 0 ≤ t.a-h by omega)]
  have hstep : A + B + L*h < 2*C := by
    have he := congrArg (fun x : ℤ => L*x) hn
    unfold A B
    rcases le_total s.a t.a with h1 | h1
    · rw [max_eq_right h1]
      linarith only [hs,hx',he]
    · rw [max_eq_left h1]
      linarith only [hs,hy',he]
  have he : A - (s.k : ℤ)*(L*h) < C := by
    have hm' : N-L-h-s.k*h = s.a + t.mass h := by omega
    have hpos := mul_pos (show 0 < s.a by omega) ht
    have := v.far
    have hbound := mul_nonneg (show 0 ≤ s.a by omega)
      (show 0 ≤ N - s.a - s.down - L - t.mass h by omega)
    unfold A
    linarith only [hx,hc,hpos,hbound,away_nonneg u hp,congrArg (fun x : ℤ => L*x) hm']
  obtain ⟨j,h0,hk,hj,hj'⟩ := steps A B (L*h) C hstep (by omega) s.k he
  have : j ≠ 0 := by
    intro hj0
    rw [hj0,zero_mul,sub_zero] at hj
    exact small hj
  right
  refine ⟨hh,j+1,by omega,by omega,?_,?_⟩
  · unfold A at hj
    linarith only [hj]
  · unfold B at hj'
    linarith only [hj']

/-- At most four long segments, including the longest connector L.
Either a star or one of the displayed redistributions of both sides
strictly improves the larger selected leaf cost. -/
theorem four_long (N L h : ℤ) (s t : Side)
    (v : Valid N L h s) (u : Valid N L h t)
    (hp : 0 < h) (hl : h < L) (hn : N = L + s.mass h + t.mass h)
    (few : s.b = h ∨ t.b = h)
    (internal : 0 < s.away + t.away) :
    let C := max (s.here N + L*t.mass h + t.away) (t.here N + L*s.mass h + s.away)
    Better L h N C s t ∨ Group L h N C s t ∨ Group L h N C t s := by
  intro C
  have cx : s.here N + L*t.mass h + t.away ≤ C := le_max_left _ _
  have cy : t.here N + L*s.mass h + s.away ≤ C := le_max_right _ _
  have hsize : L + h ≤ N := by
    unfold Side.mass at hn
    have := mul_nonneg (Int.natCast_nonneg s.k) hp.le
    have := mul_nonneg (Int.natCast_nonneg t.k) hp.le
    have := v.ex
    have := u.ex
    have := v.hb
    have := v.ba
    have := u.hb
    have := u.ba
    omega
  have gs := gain v hp hsize
  have gt := gain u hp hsize
  have hz : 0 ≤ f N h := mul_nonneg hp.le (by omega)
  by_cases hx : C ≤ f N s.a + L*t.mass h
  · rcases gs with he | ⟨_,he,hc⟩
    · omega
    have ht : f N t.a ≤ t.here N + t.away := by
      have := away_nonneg u hp
      rcases gt with ht | ⟨_,ht,_⟩ <;> omega
    rcases few with hs | hu
    · rcases grouped v u hp hl hn hs cx hc (by omega) with h1 | h2
      · exact .inl (.inl h1)
      · exact .inr (.inl h2)
    · rcases improve v u hp hl.le hn hu hx (by omega) with h1 | h2
      · exact .inl (.inl h1)
      · exact .inl (.inr (.inr (.inl h2)))
  by_cases hy : C ≤ f N t.a + L*s.mass h
  · rcases gt with he | ⟨_,he,hc⟩
    · omega
    have hs : f N s.a ≤ s.here N + s.away := by
      have := away_nonneg v hp
      rcases gs with hs | ⟨_,hs,_⟩ <;> omega
    rcases few with hu | ht
    · rcases improve u v hp hl.le (by omega) hu hy (by omega) with h1 | h2
      · exact .inl (.inl h1)
      · exact .inl (.inr (.inr (.inr h2)))
    · rcases grouped u v hp hl (by omega) ht cy hc (by omega) with h1 | h2
      · exact .inl (.inl h1)
      · exact .inr (.inr h2)
  exact .inl (.inr (.inl ⟨by omega, by omega⟩))

#print axioms four_long
end D30X9Four
