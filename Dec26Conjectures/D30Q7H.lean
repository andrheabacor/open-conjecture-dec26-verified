import Dec26Conjectures.D30Q7

set_option Elab.async false

namespace CubeSevenLocal
open CubeSeven

/- First classify all ways that two three-edge arms can meet in a non-simple walk.
   The zero-based geometry tests are reproduced from D30Q7 because its lemmas
   for this purpose are private. The colouring argument below is independent
   of its counting proof. -/

private abbrev walk (v : V) (j i a k l b : D) :=
  [step (step (step v j) i) a, step (step v j) i, step v j, v, step v k,
   step (step v k) l, step (step (step v k) l) b]

private abbrev Hit (j i a k l b : D) :=
  (i = k ∧ a = j) ∨ (l = j ∧ b = k) ∨ (i = k ∧ l = j) ∨
  (i = k ∧ a = l ∧ b = j) ∨ (l = j ∧ b = i ∧ a = k) ∨
  (i = l ∧ ((a = j ∧ b = k) ∨ (a = k ∧ b = j)))

private abbrev Test (j k : D) :=
  j ≠ k → ∀ i : D, j ≠ i → ∀ a : D, i ≠ a →
  ∀ l : D, k ≠ l → ∀ b : D, l ≠ b → Hit j i a k l b ∨ (walk 0 j i a k l b).Nodup

private theorem test00 : Test 0 0 := by decide +kernel
private theorem test01 : Test 0 1 := by decide +kernel
private theorem test02 : Test 0 2 := by decide +kernel
private theorem test03 : Test 0 3 := by decide +kernel
private theorem test04 : Test 0 4 := by decide +kernel
private theorem test05 : Test 0 5 := by decide +kernel
private theorem test06 : Test 0 6 := by decide +kernel
private theorem test10 : Test 1 0 := by decide +kernel
private theorem test11 : Test 1 1 := by decide +kernel
private theorem test12 : Test 1 2 := by decide +kernel
private theorem test13 : Test 1 3 := by decide +kernel
private theorem test14 : Test 1 4 := by decide +kernel
private theorem test15 : Test 1 5 := by decide +kernel
private theorem test16 : Test 1 6 := by decide +kernel
private theorem test20 : Test 2 0 := by decide +kernel
private theorem test21 : Test 2 1 := by decide +kernel
private theorem test22 : Test 2 2 := by decide +kernel
private theorem test23 : Test 2 3 := by decide +kernel
private theorem test24 : Test 2 4 := by decide +kernel
private theorem test25 : Test 2 5 := by decide +kernel
private theorem test26 : Test 2 6 := by decide +kernel
private theorem test30 : Test 3 0 := by decide +kernel
private theorem test31 : Test 3 1 := by decide +kernel
private theorem test32 : Test 3 2 := by decide +kernel
private theorem test33 : Test 3 3 := by decide +kernel
private theorem test34 : Test 3 4 := by decide +kernel
private theorem test35 : Test 3 5 := by decide +kernel
private theorem test36 : Test 3 6 := by decide +kernel
private theorem test40 : Test 4 0 := by decide +kernel
private theorem test41 : Test 4 1 := by decide +kernel
private theorem test42 : Test 4 2 := by decide +kernel
private theorem test43 : Test 4 3 := by decide +kernel
private theorem test44 : Test 4 4 := by decide +kernel
private theorem test45 : Test 4 5 := by decide +kernel
private theorem test46 : Test 4 6 := by decide +kernel
private theorem test50 : Test 5 0 := by decide +kernel
private theorem test51 : Test 5 1 := by decide +kernel
private theorem test52 : Test 5 2 := by decide +kernel
private theorem test53 : Test 5 3 := by decide +kernel
private theorem test54 : Test 5 4 := by decide +kernel
private theorem test55 : Test 5 5 := by decide +kernel
private theorem test56 : Test 5 6 := by decide +kernel
private theorem test60 : Test 6 0 := by decide +kernel
private theorem test61 : Test 6 1 := by decide +kernel
private theorem test62 : Test 6 2 := by decide +kernel
private theorem test63 : Test 6 3 := by decide +kernel
private theorem test64 : Test 6 4 := by decide +kernel
private theorem test65 : Test 6 5 := by decide +kernel
private theorem test66 : Test 6 6 := by decide +kernel

private theorem geometry : ∀ j k : D, Test j k := by
  have casesD : ∀ i : D, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 := by decide
  intro j k
  rcases casesD j with hj|hj|hj|hj|hj|hj|hj <;>
    rcases casesD k with hk|hk|hk|hk|hk|hk|hk <;> rw [hj,hk]
  · exact test00
  · exact test01
  · exact test02
  · exact test03
  · exact test04
  · exact test05
  · exact test06
  · exact test10
  · exact test11
  · exact test12
  · exact test13
  · exact test14
  · exact test15
  · exact test16
  · exact test20
  · exact test21
  · exact test22
  · exact test23
  · exact test24
  · exact test25
  · exact test26
  · exact test30
  · exact test31
  · exact test32
  · exact test33
  · exact test34
  · exact test35
  · exact test36
  · exact test40
  · exact test41
  · exact test42
  · exact test43
  · exact test44
  · exact test45
  · exact test46
  · exact test50
  · exact test51
  · exact test52
  · exact test53
  · exact test54
  · exact test55
  · exact test56
  · exact test60
  · exact test61
  · exact test62
  · exact test63
  · exact test64
  · exact test65
  · exact test66



private abbrev Map7 := ℕ → V → D
private abbrev rev (m : Map7) : Map7 := fun n => m (8 - n)

/-- A direction for each colour and vertex, constant along its own edge. -/
private structure Frame (m : Map7) : Prop where
  diff : ∀ {s t : ℕ} {v}, 1 ≤ s → s ≤ 7 → 1 ≤ t → t ≤ 7 → s ≠ t → m s v ≠ m t v
  fix : ∀ {s : ℕ} {v}, 1 ≤ s → s ≤ 7 → m s (step v (m s v)) = m s v
  hit : ∀ {v j i a k l b t z}, t = 5 ∨ t = 6 → z = 6 ∨ z = 7 → t < z →
    m 3 v = j → m 2 (step v j) = i → m 1 (step (step v j) i) = a →
    m 4 v = k → m t (step v k) = l → m z (step (step v k) l) = b →
    Hit j i a k l b
  tail : ∀ {v j i a k l b t z}, t = 5 ∨ t = 6 → z = 6 ∨ z = 7 → t < z →
    m 5 v = j → m 6 (step v j) = i → m 7 (step (step v j) i) = a →
    m 4 v = k → m (8-t) (step v k) = l → m (8-z) (step (step v k) l) = b →
    Hit j i a k l b

private theorem frameOf (c : V → D → ℕ) (hc : SevenColours c) (no : ¬ Six c) :
    ∃ m, Frame m := by
  have ex : ∀ s : ℕ, ∀ v : V, ∃ i, 1 ≤ s → s ≤ 7 → c v i = s := by
    intro s v
    by_cases h : 1 ≤ s ∧ s ≤ 7
    · let g : D → D := fun i => ⟨c v i - 1, by have := hc.2 v i; omega⟩
      have inj : Function.Injective g := by
        intro i j e
        apply hc.1.2 v
        have := congrArg Fin.val e
        change c v i - 1 = c v j - 1 at this
        have := hc.2 v i
        have := hc.2 v j
        omega
      obtain ⟨i,hi⟩ := Finite.surjective_of_injective inj ⟨s-1, by omega⟩
      have e : c v i - 1 = s - 1 := congrArg Fin.val hi
      have := hc.2 v i
      exact ⟨i, by omega⟩
    exact ⟨0, by omega⟩
  choose m hm using ex
  have fix : ∀ {s : ℕ} {v}, 1 ≤ s → s ≤ 7 → m s (step v (m s v)) = m s v := by
    intro s v hs hs'
    apply hc.1.2
    exact (hm s _ hs hs').trans ((hc.1.1 v _).trans (hm s v hs hs')).symm
  have diff : ∀ {s t : ℕ} {v}, 1 ≤ s → s ≤ 7 → 1 ≤ t → t ≤ 7 → s ≠ t → m s v ≠ m t v := by
    intro s t v hs us ht ut ne e
    exact ne ((hm _ _ hs us).symm.trans ((congrArg (c v) e).trans (hm _ _ ht ut)))
  have hit : ∀ {u : V} {s t p d e q : D}, c u s < c u d →
      c (step u s) t < c u s → c (step (step u s) t) p < c (step u s) t →
      c u d < c (step u d) e → c (step u d) e < c (step (step u d) e) q →
      Hit s t p d e q := by
    intro u s t p d e q hsd ts pt de eq
    have ne : ∀ {v i j}, c v i < c (step v i) j ∨ c (step v i) j < c v i → i ≠ j := by
      rintro v i _ h rfl
      rw [hc.1.1] at h
      omega
    rcases geometry s d (by rintro rfl; omega) t (ne (.inr ts)) p (ne (.inr pt))
      e (ne (.inl de)) q (ne (.inl eq)) with z|z
    · exact z
    have tr : Function.Injective (fun x : V => u ^^^ x) :=
      fun _ _ he => (BitVec.xor_right_inj u).mp he
    have nd : (walk u s t p d e q).Nodup := by
      simpa [walk, step, BitVec.xor_assoc] using List.Nodup.map tr z
    apply False.elim
    apply no
    refine ⟨step (step (step u s) t) p,p,t,s,d,e,q,?_⟩
    simp only [step_twice, hc.1.1]
    exact ⟨nd,pt,ts,hsd,de,eq⟩
  refine ⟨m,diff,fix,?_,?_⟩
  · rintro v _ _ _ _ _ _ t z ht hz h rfl rfl rfl rfl rfl rfl
    apply hit (u := v) <;> rw [hm _ _ (by omega) (by omega), hm _ _ (by omega) (by omega)] <;> omega
  · rintro v _ _ _ _ _ _ t z ht hz h rfl rfl rfl rfl rfl rfl
    have hh := hit (u := v) (s := m 4 v) (d := m 5 v)
      (t := m (8-t) (step v (m 4 v))) (e := m 6 (step v (m 5 v)))
      (p := m (8-z) (step (step v (m 4 v)) (m (8-t) (step v (m 4 v)))))
      (q := m 7 (step (step v (m 5 v)) (m 6 (step v (m 5 v)))))
      (by rw [hm _ _ (by omega) (by omega),hm _ _ (by omega) (by omega)]; omega)
      (by rw [hm _ _ (by omega) (by omega),hm _ _ (by omega) (by omega)]; omega)
      (by rw [hm _ _ (by omega) (by omega),hm _ _ (by omega) (by omega)]; omega)
      (by rw [hm _ _ (by omega) (by omega),hm _ _ (by omega) (by omega)]; omega)
      (by rw [hm _ _ (by omega) (by omega),hm _ _ (by omega) (by omega)]; omega)
    unfold Hit at *
    grind

variable {m : Map7} {v : V} {j k i a p : D}

private theorem Frame.dual (h : Frame m) : Frame (rev m) := by
  constructor
  · intro s t v hs us ht ut hn
    exact h.diff (by omega) (by omega) (by omega) (by omega) (by omega)
  · intro s v hs us
    exact h.fix (by omega) (by omega)
  · exact h.tail
  · intro v j i a k l b t z ht hz htz
    unfold rev
    rw [show 8-(8-t) = t by omega, show 8-(8-z) = z by omega]
    exact h.hit ht hz htz

private theorem Frame.stay (h : Frame m) {s : ℕ} (hs : 1 ≤ s) (us : s ≤ 7)
    (e : m s v = j) : m s (step v j) = j := by
  subst j
  exact h.fix hs us

private theorem Frame.shape (h : Frame m) (hj : m 3 v = j) (hk : m 4 v = k)
    (hi : m 2 (step v j) = i) (ha : m 1 (step (step v j) i) = a) :
    (i = k ∧ (a = j ∨ m 5 (step v k) = j)) ∨
    (a = k ∧ m 5 (step v k) = j ∧ m 6 (step v k) = i ∧
     m 7 (step (step v k) i) = j ∧
     (m 6 (step (step v k) j) = i ∨ m 7 (step (step v k) j) = i)) := by
  have x := h.hit (t := 5) (z := 6) (.inl rfl) (.inl rfl) (by decide) hj hi ha hk rfl rfl
  have y := h.hit (t := 5) (z := 7) (.inl rfl) (.inr rfl) (by decide) hj hi ha hk rfl rfl
  have z := h.hit (t := 6) (z := 7) (.inr rfl) (.inr rfl) (by decide) hj hi ha hk rfl rfl
  have nj : j ≠ k := fun e => h.diff (s := 3) (t := 4) (by decide) (by decide) (by decide) (by decide) (by decide) (hj.trans (e.trans hk.symm))
  have nl : m 5 (step v k) ≠ k := by
    have s := h.stay (by decide) (by decide) hk
    exact fun e => h.diff (s := 5) (t := 4) (by decide) (by decide) (by decide) (by decide) (by decide) (e.trans s.symm)
  have np : m 5 (step v k) ≠ m 6 (step v k) :=
    h.diff (by decide) (by decide) (by decide) (by decide) (by decide)
  have nb : m 6 (step (step v k) (m 5 (step v k))) ≠ m 7 (step (step v k) (m 5 (step v k))) :=
    h.diff (by decide) (by decide) (by decide) (by decide) (by decide)
  have ni : i ≠ j := by
    have s := h.stay (by decide) (by decide) hj
    have e : m 2 (step v j) ≠ m 3 (step v j) :=
      h.diff (by decide) (by decide) (by decide) (by decide) (by decide)
    grind
  unfold Hit at *
  grind

/- An exceptional arm with i ≠ k forces i at slot 6 or 7 of the far square
   corner. Reading the reversed arm there gives directions j,i,j, forcing
   slot 4 to be one of j and i. Both slots are already occupied. -/
private theorem Frame.first (h : Frame m) (hj : m 3 v = j) (hk : m 4 v = k) :
    m 2 (step v j) = k := by
  rcases h.shape hj hk rfl rfl with cl|⟨_,e,t,g,alt⟩
  · exact cl.1
  have ef := h.stay (by decide) (by decide) e
  have q := h.dual.shape (v := step (step v k) j) (j := j) (k := m 4 (step (step v k) j))
    (i := m 2 (step v j)) (a := j) ef rfl (by simpa only [step_twice] using t)
    (by simpa only [step_twice] using g)
  have n : m 5 (step (step v k) j) ≠ m 4 (step (step v k) j) :=
    h.diff (by decide) (by decide) (by decide) (by decide) (by decide)
  have n6 : m 6 (step (step v k) j) ≠ m 4 (step (step v k) j) :=
    h.diff (by decide) (by decide) (by decide) (by decide) (by decide)
  have n7 : m 7 (step (step v k) j) ≠ m 4 (step (step v k) j) :=
    h.diff (by decide) (by decide) (by decide) (by decide) (by decide)
  grind

/- The remaining exceptional case would use one edge for both 2 and 6. -/
private theorem Frame.close (h : Frame m) (hj : m 3 v = j) (hk : m 4 v = k) :
    m 1 (step v k) = j := by
  have u := h.first hj hk
  have t := h.shape hj hk u rfl
  have w := h.stay (by decide) (by decide) hk
  have n : m 6 (step v k) ≠ m 4 (step v k) :=
    h.diff (by decide) (by decide) (by decide) (by decide) (by decide)
  have e : m 5 (step v k) ≠ j := by
    intro he
    have z : m 6 (step (step v k) j) = k := h.dual.first (v := step v k) he w
    have y := h.stay (by decide) (by decide) u
    rw [square v k j] at z
    have nn : m 2 (step (step v j) k) ≠ m 6 (step (step v j) k) :=
      h.diff (by decide) (by decide) (by decide) (by decide) (by decide)
    exact nn (y.trans z.symm)
  have l : m 1 (step (step v j) k) = j := by grind
  have b := h.stay (by decide) (by decide) l
  rwa [square v j k, step_twice] at b


private abbrev C := Fin 7

/-- Directions expressed in the coordinate system of the centre, indexed by colour minus one. -/
private structure Row where
  a : C
  b : C
  c : C
  d : C
  e : C
  f : C
  g : C
deriving DecidableEq

private def Row.get (p : Row) (s : C) : C :=
  match s.val with
  | 0 => p.a
  | 1 => p.b
  | 2 => p.c
  | 3 => p.d
  | 4 => p.e
  | 5 => p.f
  | _ => p.g

private def Row.find (p : Row) (s : C) : C :=
  if p.a = s then 0 else if p.b = s then 1 else if p.c = s then 2 else if p.d = s then 3 else if p.e = s then 4 else if p.f = s then 5 else 6

/-- Entries (x,y) mean that crossing this colour sends the old x direction to slot y. -/
private def rules (s : C) : List (C × C) :=
  match s.val with
  | 0 => [(0,0),(1,3),(3,1)]
  | 1 => [(1,1),(0,2),(2,0)]
  | 2 => [(2,2),(1,3),(3,1)]
  | 3 => [(3,3),(0,2),(2,0),(4,6),(6,4)]
  | 4 => [(4,4),(3,5),(5,3)]
  | 5 => [(5,5),(4,6),(6,4)]
  | _ => [(6,6),(3,5),(5,3)]

/-- The two descriptions of the last vertex of a square must give the same colour
on a common direction, and conversely the same direction for a common colour. -/
private def fit (i j : C) (p q : Row) : Bool :=
  (rules (p.find j)).all fun u =>
    (rules (q.find i)).all fun w =>
      (p.get u.1 == q.get w.1) == (u.2 == w.2)

/- Each list enumerates permutations for one neighbour. Its three fixed entries
   come from the crossing rule. The four other entries are permuted arbitrarily.
   The mem lemmas below check coverage, independently of how the lists were made. -/
private def L0 : List Row :=
  [⟨0,3,2,1,4,5,6⟩,
   ⟨0,3,2,1,4,6,5⟩,
   ⟨0,3,2,1,5,4,6⟩,
   ⟨0,3,2,1,5,6,4⟩,
   ⟨0,3,2,1,6,4,5⟩,
   ⟨0,3,2,1,6,5,4⟩,
   ⟨0,3,4,1,2,5,6⟩,
   ⟨0,3,4,1,2,6,5⟩,
   ⟨0,3,4,1,5,2,6⟩,
   ⟨0,3,4,1,5,6,2⟩,
   ⟨0,3,4,1,6,2,5⟩,
   ⟨0,3,4,1,6,5,2⟩,
   ⟨0,3,5,1,2,4,6⟩,
   ⟨0,3,5,1,2,6,4⟩,
   ⟨0,3,5,1,4,2,6⟩,
   ⟨0,3,5,1,4,6,2⟩,
   ⟨0,3,5,1,6,2,4⟩,
   ⟨0,3,5,1,6,4,2⟩,
   ⟨0,3,6,1,2,4,5⟩,
   ⟨0,3,6,1,2,5,4⟩,
   ⟨0,3,6,1,4,2,5⟩,
   ⟨0,3,6,1,4,5,2⟩,
   ⟨0,3,6,1,5,2,4⟩,
   ⟨0,3,6,1,5,4,2⟩]

private def L4 : List Row :=
  [⟨0,1,2,5,4,3,6⟩,
   ⟨0,1,6,5,4,3,2⟩,
   ⟨0,2,1,5,4,3,6⟩,
   ⟨0,2,6,5,4,3,1⟩,
   ⟨0,6,1,5,4,3,2⟩,
   ⟨0,6,2,5,4,3,1⟩,
   ⟨1,0,2,5,4,3,6⟩,
   ⟨1,0,6,5,4,3,2⟩,
   ⟨1,2,0,5,4,3,6⟩,
   ⟨1,2,6,5,4,3,0⟩,
   ⟨1,6,0,5,4,3,2⟩,
   ⟨1,6,2,5,4,3,0⟩,
   ⟨2,0,1,5,4,3,6⟩,
   ⟨2,0,6,5,4,3,1⟩,
   ⟨2,1,0,5,4,3,6⟩,
   ⟨2,1,6,5,4,3,0⟩,
   ⟨2,6,0,5,4,3,1⟩,
   ⟨2,6,1,5,4,3,0⟩,
   ⟨6,0,1,5,4,3,2⟩,
   ⟨6,0,2,5,4,3,1⟩,
   ⟨6,1,0,5,4,3,2⟩,
   ⟨6,1,2,5,4,3,0⟩,
   ⟨6,2,0,5,4,3,1⟩,
   ⟨6,2,1,5,4,3,0⟩]

private def L1 : List Row :=
  [⟨2,1,0,3,4,5,6⟩,
   ⟨2,1,0,3,4,6,5⟩,
   ⟨2,1,0,3,5,4,6⟩,
   ⟨2,1,0,3,5,6,4⟩,
   ⟨2,1,0,3,6,4,5⟩,
   ⟨2,1,0,3,6,5,4⟩,
   ⟨2,1,0,4,3,5,6⟩,
   ⟨2,1,0,4,3,6,5⟩,
   ⟨2,1,0,4,5,3,6⟩,
   ⟨2,1,0,4,5,6,3⟩,
   ⟨2,1,0,4,6,3,5⟩,
   ⟨2,1,0,4,6,5,3⟩,
   ⟨2,1,0,5,3,4,6⟩,
   ⟨2,1,0,5,3,6,4⟩,
   ⟨2,1,0,5,4,3,6⟩,
   ⟨2,1,0,5,4,6,3⟩,
   ⟨2,1,0,5,6,3,4⟩,
   ⟨2,1,0,5,6,4,3⟩,
   ⟨2,1,0,6,3,4,5⟩,
   ⟨2,1,0,6,3,5,4⟩,
   ⟨2,1,0,6,4,3,5⟩,
   ⟨2,1,0,6,4,5,3⟩,
   ⟨2,1,0,6,5,3,4⟩,
   ⟨2,1,0,6,5,4,3⟩]

private def L6 : List Row :=
  [⟨0,1,2,5,4,3,6⟩,
   ⟨0,1,4,5,2,3,6⟩,
   ⟨0,2,1,5,4,3,6⟩,
   ⟨0,2,4,5,1,3,6⟩,
   ⟨0,4,1,5,2,3,6⟩,
   ⟨0,4,2,5,1,3,6⟩,
   ⟨1,0,2,5,4,3,6⟩,
   ⟨1,0,4,5,2,3,6⟩,
   ⟨1,2,0,5,4,3,6⟩,
   ⟨1,2,4,5,0,3,6⟩,
   ⟨1,4,0,5,2,3,6⟩,
   ⟨1,4,2,5,0,3,6⟩,
   ⟨2,0,1,5,4,3,6⟩,
   ⟨2,0,4,5,1,3,6⟩,
   ⟨2,1,0,5,4,3,6⟩,
   ⟨2,1,4,5,0,3,6⟩,
   ⟨2,4,0,5,1,3,6⟩,
   ⟨2,4,1,5,0,3,6⟩,
   ⟨4,0,1,5,2,3,6⟩,
   ⟨4,0,2,5,1,3,6⟩,
   ⟨4,1,0,5,2,3,6⟩,
   ⟨4,1,2,5,0,3,6⟩,
   ⟨4,2,0,5,1,3,6⟩,
   ⟨4,2,1,5,0,3,6⟩]

private def L2 : List Row :=
  [⟨0,3,2,1,4,5,6⟩,
   ⟨0,3,2,1,4,6,5⟩,
   ⟨0,3,2,1,5,4,6⟩,
   ⟨0,3,2,1,5,6,4⟩,
   ⟨0,3,2,1,6,4,5⟩,
   ⟨0,3,2,1,6,5,4⟩,
   ⟨4,3,2,1,0,5,6⟩,
   ⟨4,3,2,1,0,6,5⟩,
   ⟨4,3,2,1,5,0,6⟩,
   ⟨4,3,2,1,5,6,0⟩,
   ⟨4,3,2,1,6,0,5⟩,
   ⟨4,3,2,1,6,5,0⟩,
   ⟨5,3,2,1,0,4,6⟩,
   ⟨5,3,2,1,0,6,4⟩,
   ⟨5,3,2,1,4,0,6⟩,
   ⟨5,3,2,1,4,6,0⟩,
   ⟨5,3,2,1,6,0,4⟩,
   ⟨5,3,2,1,6,4,0⟩,
   ⟨6,3,2,1,0,4,5⟩,
   ⟨6,3,2,1,0,5,4⟩,
   ⟨6,3,2,1,4,0,5⟩,
   ⟨6,3,2,1,4,5,0⟩,
   ⟨6,3,2,1,5,0,4⟩,
   ⟨6,3,2,1,5,4,0⟩]

/-- There is no compatible choice of permutations at neighbours 1, 5, 2, 7 and 3
(colours numbered from one). Check each new row against the earlier ones. -/
private def check : Bool :=
  L0.all fun p0 =>
    L4.all fun p4 =>
    if fit 0 4 p0 p4 then
      L1.all fun p1 =>
      if fit 0 1 p0 p1 && fit 4 1 p4 p1 then
        L6.all fun p6 =>
        if fit 0 6 p0 p6 && fit 4 6 p4 p6 && fit 1 6 p1 p6 then
          L2.all fun p2 =>
          if fit 0 2 p0 p2 && fit 4 2 p4 p2 && fit 1 2 p1 p2 && fit 6 2 p6 p2 then
            false
          else true
        else true
      else true
    else true

private theorem checked : check = true := by decide +kernel


private theorem Frame.back (h : Frame m) (hj : m 1 v = j) (hk : m 4 v = k) :
    m 3 (step v k) = j := by
  have e := h.close (v := step v k) rfl (h.stay (by decide) (by decide) hk)
  rwa [step_twice, hj, eq_comm] at e

private theorem Frame.one (h : Frame m) (hj : m 1 v = j) (hk : m 4 v = k) :
    m 2 (step v j) = k := by
  have e := h.first (h.back hj hk) (h.stay (by decide) (by decide) hk)
  rw [square v k j] at e
  have z := h.stay (by decide) (by decide) e
  rwa [step_twice] at z

private theorem Frame.two (h : Frame m) (v : V) :
    m 1 (step v (m 2 v)) = m 3 v := by
  have e := h.stay (s := 3) (v := v) (by decide) (by decide) rfl
  have a := h.first e rfl
  rw [step_twice] at a
  have f := h.close e a.symm
  rw [square] at f
  have g := h.stay (by decide) (by decide) f
  rwa [step_twice] at g

private theorem Frame.other (h : Frame m) (v : V) :
    m 3 (step v (m 2 v)) = m 1 v := by
  have a := h.two (step v (m 2 v))
  rw [h.fix (by decide) (by decide), step_twice] at a
  exact a.symm

private theorem Frame.out1 (h : Frame m) (v : V) :
    m 4 (step v (m 1 v)) = m 2 v := by
  have a := h.one (h.fix (s := 1) (v := v) (by decide) (by decide)) rfl
  rw [step_twice] at a
  exact a.symm

private theorem Frame.out3 (h : Frame m) (v : V) :
    m 4 (step v (m 3 v)) = m 2 v := by
  have a := h.first (h.fix (s := 3) (v := v) (by decide) (by decide)) rfl
  rw [step_twice] at a
  exact a.symm

private abbrev dir (m : Map7) (v : V) (i : C) := m (i.val+1) v

private theorem Frame.inj (h : Frame m) (v : V) : Function.Injective (dir m v) := by
  intro i j e
  apply Fin.ext
  by_contra n
  exact h.diff (s := i.val+1) (t := j.val+1) (by omega) (by omega)
    (by omega) (by omega) (by omega) e

private theorem casesC : ∀ i : C, i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 := by decide

private theorem Frame.transfer (h : Frame m) (v : V) (s : C) {u : C × C} (hu : u ∈ rules s) :
    dir m (step v (dir m v s)) u.2 = dir m v u.1 := by
  rcases casesC s with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · change u ∈ [(0,0),(1,3),(3,1)] at hu
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl|rfl|rfl
    · exact h.fix (s := 1) (v := v) (by decide) (by decide)
    · exact h.out1 v
    · exact h.one (v := v) rfl rfl
  · change u ∈ [(1,1),(0,2),(2,0)] at hu
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl|rfl|rfl
    · exact h.fix (s := 2) (v := v) (by decide) (by decide)
    · exact h.other v
    · exact h.two v
  · change u ∈ [(2,2),(1,3),(3,1)] at hu
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl|rfl|rfl
    · exact h.fix (s := 3) (v := v) (by decide) (by decide)
    · exact h.out3 v
    · exact h.first (v := v) rfl rfl
  · change u ∈ [(3,3),(0,2),(2,0),(4,6),(6,4)] at hu
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl|rfl|rfl|rfl|rfl
    · exact h.fix (s := 4) (v := v) (by decide) (by decide)
    · exact h.back (v := v) rfl rfl
    · exact h.close (v := v) rfl rfl
    · exact h.dual.close (v := v) rfl rfl
    · exact h.dual.back (v := v) rfl rfl
  · change u ∈ [(4,4),(3,5),(5,3)] at hu
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl|rfl|rfl
    · exact h.fix (s := 5) (v := v) (by decide) (by decide)
    · exact h.dual.first (v := v) rfl rfl
    · exact h.dual.out3 v
  · change u ∈ [(5,5),(4,6),(6,4)] at hu
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl|rfl|rfl
    · exact h.fix (s := 6) (v := v) (by decide) (by decide)
    · exact h.dual.two v
    · exact h.dual.other v
  · change u ∈ [(6,6),(3,5),(5,3)] at hu
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl|rfl|rfl
    · exact h.fix (s := 7) (v := v) (by decide) (by decide)
    · exact h.dual.one (v := v) rfl rfl
    · exact h.dual.out1 v


private def tab (f : C → C) : Row := ⟨f 0,f 1,f 2,f 3,f 4,f 5,f 6⟩

private theorem get_tab (f : C → C) (x : C) : (tab f).get x = f x := by
  rcases casesC x with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl

private theorem find_tab {f : C → C} (h : Function.Injective f) (x : C) :
    f ((tab f).find x) = x := by
  obtain ⟨y,rfl⟩ := Finite.surjective_of_injective h x
  rcases casesC y with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp [Row.find,tab,h.eq_iff]

private theorem uniq {f : C → C} (h : Function.Injective f) :
    [f 0, f 1, f 2, f 3, f 4, f 5, f 6].Nodup :=
  List.Nodup.map h (show ([0,1,2,3,4,5,6] : List C).Nodup by decide)

private theorem mem0 {f : C → C} (h : Function.Injective f)
    (h0 : f 0 = 0) (h1 : f 1 = 3) (h3 : f 3 = 1) : tab f ∈ L0 := by
  have enum : ∀ x2 x4 x5 x6 : C, [0,3,x2,1,x4,x5,x6].Nodup → (⟨0,3,x2,1,x4,x5,x6⟩ : Row) ∈ L0 := by
    decide +kernel
  have u := uniq h
  unfold tab
  rw [h0,h1,h3] at u ⊢
  exact enum _ _ _ _ u

private theorem mem4 {f : C → C} (h : Function.Injective f)
    (h4 : f 4 = 4) (h3 : f 3 = 5) (h5 : f 5 = 3) : tab f ∈ L4 := by
  have enum : ∀ x0 x1 x2 x6 : C, [x0,x1,x2,5,4,3,x6].Nodup → (⟨x0,x1,x2,5,4,3,x6⟩ : Row) ∈ L4 := by
    decide +kernel
  have u := uniq h
  unfold tab
  rw [h4,h3,h5] at u ⊢
  exact enum _ _ _ _ u

private theorem mem1 {f : C → C} (h : Function.Injective f)
    (h1 : f 1 = 1) (h0 : f 0 = 2) (h2 : f 2 = 0) : tab f ∈ L1 := by
  have enum : ∀ x3 x4 x5 x6 : C, [2,1,0,x3,x4,x5,x6].Nodup → (⟨2,1,0,x3,x4,x5,x6⟩ : Row) ∈ L1 := by
    decide +kernel
  have u := uniq h
  unfold tab
  rw [h1,h0,h2] at u ⊢
  exact enum _ _ _ _ u

private theorem mem6 {f : C → C} (h : Function.Injective f)
    (h6 : f 6 = 6) (h3 : f 3 = 5) (h5 : f 5 = 3) : tab f ∈ L6 := by
  have enum : ∀ x0 x1 x2 x4 : C, [x0,x1,x2,5,x4,3,6].Nodup → (⟨x0,x1,x2,5,x4,3,6⟩ : Row) ∈ L6 := by
    decide +kernel
  have u := uniq h
  unfold tab
  rw [h6,h3,h5] at u ⊢
  exact enum _ _ _ _ u

private theorem mem2 {f : C → C} (h : Function.Injective f)
    (h2 : f 2 = 2) (h1 : f 1 = 3) (h3 : f 3 = 1) : tab f ∈ L2 := by
  have enum : ∀ x0 x4 x5 x6 : C, [x0,3,2,1,x4,x5,x6].Nodup → (⟨x0,3,2,1,x4,x5,x6⟩ : Row) ∈ L2 := by
    decide +kernel
  have u := uniq h
  unfold tab
  rw [h2,h1,h3] at u ⊢
  exact enum _ _ _ _ u


private theorem Frame.absurd (h : Frame m) : False := by
  let d := dir m 0
  let n := fun i => step 0 (d i)
  have inj : Function.Injective d := h.inj 0
  have ex : ∀ i x, ∃ y, d y = dir m (n i) x := fun _ _ => Finite.surjective_of_injective inj _
  choose p hp using ex
  have ip (i) : Function.Injective (p i) := by
    intro x y e
    apply h.inj (n i)
    rw [←hp, ←hp, e]
  have tr (i : C) {x y : C} (e : (x,y) ∈ rules i) : p i y = x := by
    apply inj
    rw [hp]
    exact h.transfer 0 i e
  have cross (i j : C) (u) (hu : u ∈ rules ((tab (p i)).find j)) :
      dir m (step (n i) (d j)) u.2 = d ((tab (p i)).get u.1) := by
    have e := h.transfer (n i) _ hu
    rw [←hp, find_tab (ip i)] at e
    rw [get_tab, hp]
    exact e
  have ok (i j : C) : fit i j (tab (p i)) (tab (p j)) = true := by
    apply List.all_eq_true.mpr
    intro u hu
    apply List.all_eq_true.mpr
    intro w hw
    have x := cross i j u hu
    have y := cross j i w hw
    change dir m (step (step 0 (d j)) (d i)) w.2 = _ at y
    rw [square] at y
    rw [beq_iff_eq, Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]
    constructor
    · intro eq
      apply h.inj (step (n i) (d j))
      rw [x,eq]
      exact y.symm
    · intro eq
      apply inj
      rw [←x,eq]
      exact y
  have t0 := List.all_eq_true.mp checked (tab (p 0))
    (mem0 (ip 0) (tr 0 (x := 0) (y := 0) (by decide)) (tr 0 (x := 3) (y := 1) (by decide)) (tr 0 (x := 1) (y := 3) (by decide)))
  have t4 := List.all_eq_true.mp t0 (tab (p 4))
    (mem4 (ip 4) (tr 4 (x := 4) (y := 4) (by decide)) (tr 4 (x := 5) (y := 3) (by decide)) (tr 4 (x := 3) (y := 5) (by decide)))
  simp only [ok 0 4, ite_true] at t4
  have t1 := List.all_eq_true.mp t4 (tab (p 1))
    (mem1 (ip 1) (tr 1 (x := 1) (y := 1) (by decide)) (tr 1 (x := 2) (y := 0) (by decide)) (tr 1 (x := 0) (y := 2) (by decide)))
  simp only [ok 0 1, ok 4 1, Bool.and_self, ite_true] at t1
  have t6 := List.all_eq_true.mp t1 (tab (p 6))
    (mem6 (ip 6) (tr 6 (x := 6) (y := 6) (by decide)) (tr 6 (x := 5) (y := 3) (by decide)) (tr 6 (x := 3) (y := 5) (by decide)))
  simp only [ok 0 6, ok 4 6, ok 1 6, Bool.and_self, ite_true] at t6
  have t2 := List.all_eq_true.mp t6 (tab (p 2))
    (mem2 (ip 2) (tr 2 (x := 2) (y := 2) (by decide)) (tr 2 (x := 3) (y := 1) (by decide)) (tr 2 (x := 1) (y := 3) (by decide)))
  simp only [ok 0 2, ok 4 2, ok 1 2, ok 6 2, Bool.and_self, ite_true] at t2
  exact Bool.false_ne_true t2

/-- Every proper seven-colouring of the seven-cube contains an increasing six-edge simple path. -/
theorem coloured : ∀ c, SevenColours c → Six c := by
  intro c hc
  by_contra no
  obtain ⟨m,h⟩ := frameOf c hc no
  exact h.absurd

/-- Every total edge order of the seven-cube contains an increasing six-edge simple path. -/
theorem lower : ∀ f, Total f → Six f := reduction coloured

#print axioms CubeSevenLocal.coloured
#print axioms CubeSevenLocal.lower

/-- A seven-edge increasing path with eight distinct vertices. -/
def Seven (r : V → D → ℕ) : Prop :=
  ∃ (v : V) (i j k l m n o : D),
    let a := step v i
    let b := step a j
    let c := step b k
    let d := step c l
    let e := step d m
    let f := step e n
    [v,a,b,c,d,e,f,step f o].Nodup ∧
    r v i < r a j ∧ r a j < r b k ∧ r b k < r c l ∧ r c l < r d m ∧
    r d m < r e n ∧ r e n < r f o

/-- Kulamarva's Theorem 15 ordering in the first four dimensions (zero-based),
followed by three classes for the remaining three directions. -/
def tier (v : V) (i : D) : ℕ :=
  let x := v.getLsbD 0 != v.getLsbD 2
  let y := v.getLsbD 1 != v.getLsbD 3
  match i.val with
  | 0 => if y then 1 else 4
  | 1 => if x then 2 else 6
  | 2 => if y then 5 else 0
  | 3 => if x then 7 else 3
  | 4 => 8
  | 5 => 9
  | _ => 10

/-- Refine a tier by direction and smaller endpoint to distinguish all edges. -/
def witness (v : V) (i : D) : ℕ :=
  896 * tier v i + 128 * i.val + min v.toNat (step v i).toNat

private theorem tierSymm (v : V) (i : D) : tier (step v i) i = tier v i := by
  have h : ∀ a : Fin 128, ∀ j : D,
      tier (step (BitVec.ofFin a) j) j = tier (BitVec.ofFin a) j := by decide +kernel
  exact h v.toFin i

private theorem tierDistinct (v : V) (i j : D) (h : tier v i = tier v j) : i = j := by
  have hd : ∀ a : Fin 128, ∀ s t : D,
      tier (BitVec.ofFin a) s = tier (BitVec.ofFin a) t → s = t := by decide +kernel
  exact hd v.toFin i j h

private theorem tierBound (v : V) (i : D) : tier v i ≤ 10 := by
  have h : ∀ a : Fin 128, ∀ j : D, tier (BitVec.ofFin a) j ≤ 10 := by decide +kernel
  exact h v.toFin i

private theorem minBound (v : V) (i : D) : min v.toNat (step v i).toNat < 128 :=
  Nat.lt_of_le_of_lt (Nat.min_le_left _ _) v.isLt

private theorem sameDir {v w : V} {i j : D} (h : witness v i = witness w j) : i = j := by
  have hi := minBound v i
  have hj := minBound w j
  have h1 : i.val < 7 := i.isLt
  have h2 : j.val < 7 := j.isLt
  unfold witness at h
  apply Fin.ext
  omega

/-- The explicit numeric labels distinguish all undirected edges. -/
theorem witness_total : Total witness := by
  refine ⟨⟨?_,fun _ _ _ h => sameDir h⟩,?_⟩
  · intro v i
    simp only [witness,tierSymm,step_twice,Nat.min_comm]
  · intro v i w j eq
    obtain rfl := sameDir eq
    have hv := minBound v i
    have hw := minBound w i
    unfold witness at eq
    have m : min v.toNat (step v i).toNat = min w.toNat (step w i).toNat := by omega
    refine ⟨rfl,?_⟩
    rcases Nat.le_total v.toNat (step v i).toNat with hl | hl <;>
      rcases Nat.le_total w.toNat (step w i).toNat with hr | hr
    · rw [Nat.min_eq_left hl,Nat.min_eq_left hr] at m
      exact Or.inl (BitVec.eq_of_toNat_eq m)
    · rw [Nat.min_eq_left hl,Nat.min_eq_right hr] at m
      have e : v = step w i := BitVec.eq_of_toNat_eq m
      exact Or.inr (by rw [e,step_twice])
    · rw [Nat.min_eq_right hl,Nat.min_eq_left hr] at m
      exact Or.inr (BitVec.eq_of_toNat_eq m)
    · rw [Nat.min_eq_right hl,Nat.min_eq_right hr] at m
      have e : step v i = step w i := BitVec.eq_of_toNat_eq m
      exact Or.inl (by simpa only [step_twice] using congrArg (fun t => step t i) e)

private theorem rise {v : V} {i j : D} (h : witness v i < witness (step v i) j) :
    tier v i < tier (step v i) j := by
  have ne : tier v i ≠ tier (step v i) j := by
    intro e
    have eq := tierDistinct (step v i) i j ((tierSymm v i).trans e)
    subst j
    rw [witness_total.1.1] at h
    exact Nat.lt_irrefl _ h
  have b1 := minBound v i
  have b2 := minBound (step v i) j
  have b3 : j.val < 7 := j.isLt
  unfold witness at h
  omega

/-- A strictly increasing run of four edges in the first eight tiers must close. -/
private theorem close (v : V) (i j k l : D)
    (h1 : tier v i < tier (step v i) j)
    (h2 : tier (step v i) j < tier (step (step v i) j) k)
    (h3 : tier (step (step v i) j) k < tier (step (step (step v i) j) k) l)
    (h4 : tier (step (step (step v i) j) k) l < 8) :
    step (step (step (step v i) j) k) l = v := by
  have h : ∀ x : Fin 128, ∀ p : D, tier (BitVec.ofFin x) p < 5 →
      ∀ q : D, tier (BitVec.ofFin x) p < tier (step (BitVec.ofFin x) p) q →
      tier (step (BitVec.ofFin x) p) q < 6 →
      ∀ s : D, tier (step (BitVec.ofFin x) p) q < tier (step (step (BitVec.ofFin x) p) q) s →
      tier (step (step (BitVec.ofFin x) p) q) s < 7 →
      ∀ t : D, tier (step (step (BitVec.ofFin x) p) q) s <
        tier (step (step (step (BitVec.ofFin x) p) q) s) t →
      tier (step (step (step (BitVec.ofFin x) p) q) s) t < 8 →
      step (step (step (step (BitVec.ofFin x) p) q) s) t = BitVec.ofFin x := by
    decide +kernel
  have b1 : tier v i < 5 := by omega
  have b2 : tier (step v i) j < 6 := by omega
  have b3 : tier (step (step v i) j) k < 7 := by omega
  exact h v.toFin i b1 j h1 b2 k h2 b3 l h3 h4

/-- This order forbids any increasing simple path with seven edges. -/
theorem upper : ¬Seven witness := by
  rintro ⟨v,i,j,k,l,m,n,o,nd,h1,h2,h3,h4,h5,h6⟩
  have t4 := rise h4
  have t5 := rise h5
  have t6 := rise h6
  have t7 := tierBound (step (step (step (step (step (step v i) j) k) l) m) n) o
  have b : tier (step (step (step v i) j) k) l < 8 := by omega
  have eq := close v i j k l (rise h1) (rise h2) (rise h3) b
  exact (List.nodup_cons.mp nd).1 (by simp [eq])

#print axioms CubeSevenLocal.witness_total
#print axioms CubeSevenLocal.upper

/-- The seven-cube has altitude six. Every total edge order forces six and one forbids seven. -/
theorem altitude_seven :
    (∀ f, Total f → Six f) ∧ (∃ f, Total f ∧ ¬ Seven f) :=
  ⟨lower, witness, witness_total, upper⟩

#print axioms CubeSevenLocal.altitude_seven

end CubeSevenLocal