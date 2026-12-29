import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Card

set_option Elab.async false

namespace CubeSeven
abbrev V := BitVec 7
abbrev D := Fin 7
abbrev E := V × D

/-- Flip coordinate i of the seven-cube. -/
def step (v : V) (i : D) : V := v ^^^ ((1 : V) <<< i.val)

theorem step_twice (v : V) (i : D) : step (step v i) i = v := by
  simp [step, BitVec.xor_assoc]

theorem square (v : V) (i j : D) : step (step v i) j = step (step v j) i := by
  simp only [step, BitVec.xor_assoc]
  rw [BitVec.xor_comm ((1 : V) <<< i.val)]

/-- Equal at the ends of every edge, distinct among all edges meeting at one vertex. -/
def Proper (r : V → D → ℕ) : Prop :=
  (∀ v i, r (step v i) i = r v i) ∧ ∀ v, Function.Injective (r v)

/-- Edge labels distinguish different undirected edges. -/
def Total (r : V → D → ℕ) : Prop :=
  Proper r ∧ ∀ v i w j, r v i = r w j → i = j ∧ (v = w ∨ step v i = w)

/-- A six-edge increasing path, with all seven vertices distinct. -/
def Six (r : V → D → ℕ) : Prop :=
  ∃ (v : V) (i j k l m n : D),
    let a := step v i
    let b := step a j
    let c := step b k
    let d := step c l
    let e := step d m
    [v,a,b,c,d,e,step e n].Nodup ∧
    r v i < r a j ∧ r a j < r b k ∧ r b k < r c l ∧ r c l < r d m ∧ r d m < r e n

private opaque cubeFintype : Fintype V :=
  Fintype.ofEquiv (Fin (2^7)) ⟨BitVec.ofFin, BitVec.toFin, fun _ => rfl, fun _ => rfl⟩

local instance : Fintype V := cubeFintype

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


abbrev Rel := V → D → D → Prop
private abbrev opp (r : Rel) : Rel := fun v i j => r v j i

/-- The first step j, followed backwards by i and a, goes strictly downhill. -/
def Arm (r : Rel) (v : V) (j i a : D) : Prop :=
  r (step v j) i j ∧ r (step (step v j) i) a i

private structure Good (r : Rel) : Prop where
  irr : ∀ v i, ¬ r v i i
  tri : ∀ v i j, i ≠ j → r v i j ∨ r v j i
  trans : ∀ v {i j k}, r v i j → r v j k → r v i k
  hit : ∀ {v j i a k l b}, r v j k → Arm r v j i a → Arm (opp r) v k l b → Hit j i a k l b
  clash : ∀ {v j k a b}, r v j k → Arm r v j k a → Arm (opp r) v k j b →
    a ≠ j ∧ b ≠ k ∧ a ≠ b

variable {r : Rel} {v : V} {j i a k l b : D}

private theorem Good.ne (g : Good r) (h : r v i j) : i ≠ j := by
  rintro rfl
  exact g.irr _ _ h

private theorem Good.dual (g : Good r) : Good (opp r) := by
  refine ⟨g.irr,fun u s t h => g.tri u t s (Ne.symm h),fun u _ _ _ h h' =>
    g.trans u h' h,?_,?_⟩
  · intro u s t p d e q h left right
    have z := g.hit h right left
    unfold Hit at *
    grind
  · intro u s d p q h left right
    obtain ⟨b1,b2,b3⟩ := g.clash h right left
    exact ⟨b2,b1,b3.symm⟩

/-- Local comparisons induced by an edge labelling. -/
def before (f : V → D → ℕ) : Rel := fun x s t => f x s < f x t

private theorem good_of (geo : ∀ j k, Test j k) {f : V → D → ℕ}
    (h : Proper f) (no : ¬ Six f) : Good (before f) := by
  have ne : ∀ {u s t}, before f u s t → s ≠ t := by
    rintro u s _ hl rfl
    exact Nat.lt_irrefl _ hl
  refine ⟨fun _ _ => Nat.lt_irrefl _,fun u s t hn =>
    Nat.lt_or_gt_of_ne (fun eq => hn (h.2 u eq)), fun _ _ _ _ => Nat.lt_trans,?_,?_⟩
  · intro u s t p d e q hsd left right
    rcases geo s d (ne hsd) t (ne left.1).symm p (ne left.2).symm e (ne right.1) q
      (ne right.2) with z|z
    · exact z
    have tr : Function.Injective (fun x : V => u ^^^ x) :=
      fun _ _ he => (BitVec.xor_right_inj u).mp he
    have nd : (walk u s t p d e q).Nodup := by
      simpa [walk, step, BitVec.xor_assoc] using List.Nodup.map tr z
    apply False.elim
    apply no
    refine ⟨step (step (step u s) t) p,p,t,s,d,e,q,?_⟩
    simp only [step_twice, h.1]
    simp only [Arm, before, h.1] at left
    exact ⟨nd,left.2,left.1,hsd,by simpa only [before, opp, h.1] using right.1,
      by simpa only [before, opp, h.1] using right.2⟩
  · intro u s d p q hsd left right
    simp only [Arm, opp, before, h.1] at left right hsd
    rw [square u d s] at right
    refine ⟨?_,?_,?_⟩
    · intro eq
      subst p
      rw [square u s d, h.1] at left
      omega
    · rintro rfl
      rw [h.1] at right
      omega
    · rintro rfl
      omega

/-- A rich port has two different choices for the second edge. -/
def Rich (r : Rel) (v : V) (j : D) : Prop :=
  ∃ i a l b, Arm r v j i a ∧ Arm r v j l b ∧ i ≠ l

/-- A branching port offers two different last steps after the same second edge. -/
def Branch (r : Rel) (v : V) (j : D) : Prop :=
  ∃ i a b, Arm r v j i a ∧ Arm r v j i b ∧ a ≠ b

private theorem Rich.avoid (z : Rich r v j) (k : D) :
    ∃ i a, Arm r v j i a ∧ i ≠ k := by
  obtain ⟨i,a,l,b,h,h',hn⟩ := z
  by_cases e : i = k
  · exact ⟨l,b,h',e ▸ hn.symm⟩
  exact ⟨i,a,h,e⟩

private theorem Good.force (g : Good r) (h : r v j k) (p : Arm r v j i a)
    (q : Arm (opp r) v k l b) (n : l ≠ j) :
    (i = k ∧ a = j) ∨ (i = k ∧ a = l ∧ b = j) ∨
      (i = l ∧ ((a = j ∧ b = k) ∨ (a = k ∧ b = j))) := by
  have t := g.hit h p q
  unfold Hit at t
  grind

private theorem Good.rich (g : Good r) (h : r v j k) (p : Rich r v j)
    (q : Rich (opp r) v k) : False := by
  obtain ⟨i,a,pi,ni⟩ := p.avoid k
  obtain ⟨l,b,ql,nl⟩ := q.avoid j
  have eq : i = l := by have z := g.force h pi ql nl; grind
  subst l
  obtain ⟨s,t,ps,ns⟩ := p.avoid i
  obtain ⟨u,w,qu,nu⟩ := q.avoid i
  have hh := g.force h ps ql nl
  have gg := g.dual.force h qu pi ni
  have es : s = k := by grind
  have eu : u = j := by grind
  subst s u
  have cl := g.clash h ps qu
  grind

private theorem Good.branch (g : Good r) (h : r v j k) (p : Branch r v j)
    (q : Rich (opp r) v k) : False := by
  obtain ⟨i,a,c,pa,pc,nac⟩ := p
  obtain ⟨l,b,ql,nl⟩ := q.avoid j
  have x := g.force h pa ql nl
  have y := g.force h pc ql nl
  have nj := g.ne h
  have ni := g.ne pa.1
  have nk := g.dual.ne ql.1
  have eq : i = k := by grind
  subst i
  obtain ⟨s,t,qs,ns⟩ := q.avoid l
  by_cases e : s = j
  · subst s
    have u := g.clash h pa qs
    have w := g.clash h pc qs
    grind
  have x' := g.force h pa qs e
  have y' := g.force h pc qs e
  grind

/-- Some three-step strictly descending continuation starts with direction j. -/
def Live (r : Rel) (v : V) (j : D) : Prop := ∃ i a, Arm r v j i a

private theorem Good.shape (g : Good r) (h : r v j k) (p : Arm r v j i a)
    (q : Rich (opp r) v k) (s : Branch (opp r) v k) :
    (i = k ∧ a = j) ∨
    ((i = k ∨ a = k) ∧ ∃ l b, Arm (opp r) v k l b ∧ l ≠ j ∧
      ((i = k ∧ a = l) ∨ (a = k ∧ i = l))) := by
  obtain ⟨t,u,w,tu,tw,nuw⟩ := s
  obtain ⟨l,b,ql,nl⟩ := q.avoid j
  have z := g.force h p ql nl
  have nj := g.ne h
  by_cases e : t = j
  · subst t
    have x := g.hit h p tu
    have y := g.hit h p tw
    unfold Hit at x y
    by_cases close : i = k ∧ a = j
    · exact Or.inl close
    right
    refine ⟨by grind,l,b,ql,nl,?_⟩
    grind
  have x := g.force h p tu e
  have y := g.force h p tw e
  have nt := g.dual.ne tu.1
  left
  grind

private theorem Good.limit (g : Good r) (p : Live r v j) (h : r v j k)
    (q : Rich (opp r) v k) (s : Branch (opp r) v k) {d : D} (h' : r v j d)
    (q' : Rich (opp r) v d) (s' : Branch (opp r) v d) : k = d := by
  by_contra n
  obtain ⟨i,a,pi⟩ := p
  have nj := g.ne h
  have nj' := g.ne h'
  have ni := g.ne pi.1
  rcases g.shape h pi q s with cl|⟨_,l,b,ql,nl,el⟩
  · have z := g.shape h' pi q' s'
    grind
  rcases g.shape h' pi q' s' with cl|⟨_,t,c,qt,nt,et⟩
  · grind
  have ld : l = d := by grind
  have tk : t = k := by grind
  subst l t
  have high : ∀ z, ¬r (step (step v k) d) d z ∨ z = b := by
    intro z
    by_cases e : z = b
    · exact Or.inr e
    left
    intro hz
    have w := g.force h pi ⟨ql.1,hz⟩ nl
    have y := g.force h pi ql nl
    grind
  have high' : ∀ z, ¬r (step (step v d) k) k z ∨ z = c := by
    intro z
    by_cases e : z = c
    · exact Or.inr e
    left
    intro hz
    have w := g.force h' pi ⟨qt.1,hz⟩ nt
    have y := g.force h' pi qt nt
    grind
  have hb := ql.2
  have hc := qt.2
  change r (step (step v k) d) d b at hb
  change r (step (step v d) k) k c at hc
  rw [square v d k] at high' hc
  rcases g.tri (step (step v k) d) k d n with x|x
  · have eq := (high' d).resolve_left (not_not.mpr x)
    have ee := (high' b).resolve_left (not_not.mpr (g.trans _ x hb))
    exact g.ne hb (eq.trans ee.symm)
  have eq := (high k).resolve_left (not_not.mpr x)
  have ee := (high c).resolve_left (not_not.mpr (g.trans _ x hc))
  exact g.ne hc (eq.trans ee.symm)

private abbrev N := Fintype.card V

private def flipE (e : E) : E := (step e.1 e.2,e.2)
private theorem invol : Function.Involutive flipE := by
  rintro ⟨x,d⟩
  simp [flipE,step_twice]

private def flip (S : Finset E) := S.image flipE

private theorem fm {S : Finset E} : (v,i) ∈ flip S ↔ (step v i,i) ∈ S := by
  unfold flip
  rw [Finset.mem_image]
  constructor
  · rintro ⟨e,he,eq⟩
    change flipE (v,i) ∈ S
    rw [← eq, invol e]
    exact he
  · intro he
    exact ⟨flipE (v,i),he,invol _⟩

private theorem fc (S : Finset E) : (flip S).card = S.card :=
  Finset.card_image_of_injective _ invol.injective

/-- Keep all directions which have a strictly earlier member of S at the same vertex. -/
noncomputable def cut (r : Rel) (S : Finset E) : Finset E := by
  classical
  exact Finset.univ.filter fun e => ∃ i, (e.1,i) ∈ S ∧ r e.1 i e.2

private noncomputable def trim (r : Rel) (S : Finset E) := S ∩ cut r S

variable {S T : Finset E}

private theorem cm : (v,i) ∈ cut r S ↔ ∃ j, (v,j) ∈ S ∧ r v j i := by
  classical
  simp only [cut, Finset.mem_filter,Finset.mem_univ,true_and]

private theorem tm : (v,i) ∈ trim r S ↔ (v,i) ∈ S ∧ ∃ j, (v,j) ∈ S ∧ r v j i := by
  rw [trim,Finset.mem_inter,cm]

private theorem size : (Finset.univ : Finset E).card = 7 * N := by
  rw [Finset.card_univ,Fintype.card_prod,Fintype.card_fin,Nat.mul_comm]

private theorem few (h : ∀ v i j, (v,i) ∈ S → (v,j) ∈ S → i = j) :
    S.card ≤ N := by
  rw [show N = (Finset.univ : Finset V).card by rw [Finset.card_univ]]
  apply Finset.card_le_card_of_injOn Prod.fst (fun _ _ => Finset.mem_univ _)
  rintro ⟨u,i⟩ hu ⟨w,j⟩ hw eq
  change u = w at eq
  subst w
  rw [h u i j hu hw]

private theorem cost (g : Good r) (S : Finset E) :
    S.card ≤ (trim r S).card + N := by
  have small : (S \ trim r S).card ≤ N := by
    apply few
    intro u s t hs ht
    obtain ⟨us,ns⟩ := Finset.mem_sdiff.mp hs
    obtain ⟨ut,nt⟩ := Finset.mem_sdiff.mp ht
    by_contra ne
    rcases g.tri u s t ne with h|h
    · exact nt (tm.mpr ⟨ut,s,us,h⟩)
    exact ns (tm.mpr ⟨us,t,ut,h⟩)
  have hh := Finset.le_card_sdiff (trim r S) S
  omega

private theorem sub (r : Rel) (S : Finset E) : trim r S ⊆ cut r S :=
  Finset.inter_subset_right

private theorem lecut (g : Good r) (S : Finset E) : S.card ≤ (cut r S).card + N :=
  Nat.le_trans (cost g S) (Nat.add_le_add_right (Finset.card_le_card (sub r S)) _)

private theorem sat (g : Good r) (e : S.card = (cut r S).card + N) :
    cut r S ⊆ S := by
  have eq := Finset.eq_of_subset_of_card_le (sub r S) (by have h := cost g S; omega)
  rw [← eq]
  exact Finset.inter_subset_left

/-- Direction i has at least n other directions before it in the local order. -/
noncomputable def level (r : Rel) : ℕ → Finset E
  | 0 => Finset.univ
  | n+1 => cut r (level r n)

private noncomputable abbrev pool (r : Rel) := flip (level r 1)
private noncomputable abbrev A (r : Rel) := flip (cut r (pool r))
private noncomputable abbrev B (r : Rel) := flip (cut r (flip (level r 2)))
private noncomputable abbrev R (r : Rel) := flip (cut r (trim r (pool r)))

private theorem one : (v,i) ∈ level r 1 ↔ ∃ j, r v j i := by
  simp only [level,cm,Finset.mem_univ,true_and]

private theorem am : (v,j) ∈ A r ↔ Live r v j := by
  simp only [A, fm,cm,pool,one,Live,Arm]
  grind

private theorem bm (g : Good r) : (v,j) ∈ B r ↔ Branch r v j := by
  change (v,j) ∈ flip (cut r (flip (cut r (level r 1)))) ↔ _
  simp only [fm,cm,one,Branch,Arm]
  constructor
  · rintro ⟨i,⟨a,⟨b,hb⟩,ha⟩,hi⟩
    exact ⟨i,a,b,⟨hi,ha⟩,⟨hi,g.trans _ hb ha⟩,(g.ne hb).symm⟩
  rintro ⟨i,a,b,⟨hi,ha⟩,⟨_,hb⟩,n⟩
  rcases g.tri (step (step v j) i) a b n with h|h
  · exact ⟨i,⟨b,⟨a,h⟩,hb⟩,hi⟩
  exact ⟨i,⟨a,⟨b,h⟩,ha⟩,hi⟩

private theorem rm (g : Good r) : (v,j) ∈ R r ↔ Rich r v j := by
  simp only [R,fm,cm,tm,pool,one,Rich,Arm]
  constructor
  · rintro ⟨i,⟨⟨a,ha⟩,l,⟨b,hb⟩,hl⟩,hi⟩
    exact ⟨i,a,l,b,⟨hi,ha⟩,⟨g.trans _ hl hi,hb⟩,(g.ne hl).symm⟩
  rintro ⟨i,a,l,b,⟨hi,ha⟩,⟨hl,hb⟩,n⟩
  rcases g.tri (step v j) i l n with h|h
  · exact ⟨l,⟨⟨b,hb⟩,i,⟨a,ha⟩,h⟩,hl⟩
  exact ⟨i,⟨⟨a,ha⟩,l,⟨b,hb⟩,h⟩,hi⟩

private theorem covers (h : ∀ v i j, (v,i) ∈ S → (v,j) ∈ S → i = j)
    (n : N ≤ S.card) (u : V) : ∃ i, (u,i) ∈ S := by
  have inj : Set.InjOn Prod.fst (↑S : Set E) := by
    rintro ⟨v,i⟩ hv ⟨w,j⟩ hw eq
    change v = w at eq
    subst w
    rw [h v i j hv hw]
  have eq : S.image Prod.fst = Finset.univ := by
    apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
    rw [Finset.card_image_of_injOn inj,Finset.card_univ]
    exact n
  obtain ⟨⟨v,i⟩,hi,e⟩ := Finset.mem_image.mp (show u ∈ S.image Prod.fst by rw [eq]; simp)
  change v = u at e
  subst v
  exact ⟨i,hi⟩

private theorem headAt (g : Good r) (e : S.card = (cut r S).card + N) (u : V) :
    ∃ i, (u,i) ∈ S ∧ (u,i) ∉ cut r S := by
  have n : N ≤ (S \ cut r S).card := by
    have := Finset.le_card_sdiff (cut r S) S
    omega
  suffices ∃ i, (u,i) ∈ S \ cut r S by simpa only [Finset.mem_sdiff] using this
  apply covers _ n
  intro w i j hi hj
  obtain ⟨a,b⟩ := Finset.mem_sdiff.mp hi
  obtain ⟨c,d⟩ := Finset.mem_sdiff.mp hj
  by_contra ne
  rcases g.tri w i j ne with h|h
  · exact d (cm.mpr ⟨i,a,h⟩)
  exact b (cm.mpr ⟨j,c,h⟩)

private theorem sep (g : Good r)
    (h : ∀ {v i j}, r v i j → (v,i) ∈ S → (v,j) ∈ T → False) :
    S.card + T.card ≤ 8 * N := by
  have t : (S ∩ T).card ≤ N := by
    apply few
    intro u s d hs hd
    obtain ⟨hs1,hs2⟩ := Finset.mem_inter.mp hs
    obtain ⟨hd1,hd2⟩ := Finset.mem_inter.mp hd
    by_contra ne
    rcases g.tri u s d ne with z|z
    · exact h z hs1 hd2
    exact h z hd1 hs2
  have hh := Finset.card_union_add_card_inter S T
  have hu := Finset.card_le_card (Finset.subset_univ (S ∪ T))
  have := size
  omega

private theorem budget (g : Good r) : 4 * N ≤ (R r).card ∧ 4 * N ≤ (B r).card := by
  have t := lecut g (level r 0)
  change (Finset.univ : Finset E).card ≤ (level r 1).card + N at t
  rw [size] at t
  have u := lecut g (level r 1)
  change (level r 1).card ≤ (level r 2).card + N at u
  have x := lecut g (flip (level r 2))
  have y := cost g (pool r)
  have z := lecut g (trim r (pool r))
  rw [fc] at x
  rw [show (pool r).card = (level r 1).card from fc _] at y
  unfold R B
  rw [fc,fc]
  omega

private theorem cap (g : Good r) : (R r ∪ B r).card ≤ 4 * N := by
  have h := budget g.dual
  have n : (R r ∪ B r).card + (R (opp r)).card ≤ 8 * N := by
    apply sep g
    intro u s t z l p
    have q := (rm g.dual).mp p
    rcases Finset.mem_union.mp l with x|x
    · exact g.rich z ((rm g).mp x) q
    exact g.branch z ((bm g).mp x) q
  omega

private theorem rc (g : Good r) : (R r).card = 4 * N := by
  have h := budget g
  have t := cap g
  have z := Finset.card_le_card (Finset.subset_union_left (s₁ := R r) (s₂ := B r))
  omega

private theorem same (g : Good r) : B r = R r := by
  have h := budget g
  have t := cap g
  exact (Finset.eq_of_subset_of_card_le Finset.subset_union_right
    (show (R r ∪ B r).card ≤ (B r).card by omega)).trans
    (Finset.eq_of_subset_of_card_le Finset.subset_union_left (show
      (R r ∪ B r).card ≤ (R r).card by omega)).symm

private theorem RA (g : Good r) : R r ⊆ A r := by
  rintro ⟨v,i⟩ h
  obtain ⟨t,b,_,_,l,_,_⟩ := (rm g).mp h
  exact am.mpr ⟨t,b,l⟩

private theorem after (g : Good r) : ∀ {v i j}, r v i j → (v,i) ∈ A r → (v,j) ∉ R r → False := by
  have allR : R r ∪ R (opp r) = Finset.univ := by
    have m : (R r ∩ R (opp r)).card ≤ N := by
      apply few
      intro v i j hi hj
      obtain ⟨a,b⟩ := Finset.mem_inter.mp hi
      obtain ⟨c,d⟩ := Finset.mem_inter.mp hj
      by_contra ne
      rcases g.tri v i j ne with e|e
      · exact g.rich e ((rm g).mp a) ((rm g.dual).mp d)
      exact g.rich e ((rm g).mp c) ((rm g.dual).mp b)
    apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
    have eq := Finset.card_union_add_card_inter (R r) (R (opp r))
    rw [rc g,rc g.dual] at eq
    rw [size]
    omega
  have pivot : ∀ v, ∃ k, (v,k) ∈ R r ∩ R (opp r) := by
    apply covers
    · intro v i j hi hj
      obtain ⟨a,b⟩ := Finset.mem_inter.mp hi
      obtain ⟨c,d⟩ := Finset.mem_inter.mp hj
      by_contra ne
      rcases g.tri v i j ne with e|e
      · exact g.rich e ((rm g).mp a) ((rm g.dual).mp d)
      exact g.rich e ((rm g).mp c) ((rm g.dual).mp b)
    have eq := Finset.card_union_add_card_inter (R r) (R (opp r))
    rw [allR,size,rc g,rc g.dual] at eq
    omega
  suffices ∀ {v i j}, r v i j → (v,i) ∈ A r → (v,j) ∉ R r → False by exact @this
  ·
    intro v i j lt live nj
    have get : ∀ d, (v,d) ∉ R r → (v,d) ∈ R (opp r) := by
      intro d nd
      have hd : (v,d) ∈ R r ∪ R (opp r) := by rw [allR];simp
      exact (Finset.mem_union.mp hd).resolve_left nd
    obtain ⟨d,hd⟩ := pivot v
    obtain ⟨rd,od⟩ := Finset.mem_inter.mp hd
    have ne : j ≠ d := by intro e; apply nj; rw [e];exact rd
    have oj := get j nj
    have w : ∀ t, (v,t) ∈ R (opp r) → Branch (opp r) v t := by
      intro t ht
      apply (bm g.dual).mp
      rwa [same g.dual]
    rcases g.tri v j d ne with h|h
    · exact ne (g.limit (am.mp live) lt ((rm g.dual).mp oj) (w _ oj)
        (g.trans _ lt h) ((rm g.dual).mp od) (w _ od))
    exact g.rich h ((rm g).mp rd) ((rm g.dual).mp oj)

private theorem balance (g : Good r) :
    (pool r).card = 6 * N ∧ (trim r (pool r)).card = 5 * N ∧
    (level r 2).card = 5 * N ∧ (cut r (pool r)).card = 5 * N := by
  have t := lecut g (level r 0)
  change (Finset.univ : Finset E).card ≤ (level r 1).card + N at t
  rw [size] at t
  have u := lecut g (level r 1)
  change (level r 1).card ≤ (level r 2).card + N at u
  have x := lecut g (flip (level r 2))
  have y := cost g (pool r)
  have z := lecut g (trim r (pool r))
  rw [fc] at x
  have f : (pool r).card = (level r 1).card := fc _
  have cr := rc g
  have bb : (B r).card = 4 * N := by rw [same g,rc g]
  unfold R at cr
  unfold B at bb
  rw [fc] at cr bb
  have hh := lecut g (pool r)
  have small : (A r \ R r).card ≤ N := by
    apply few
    intro v i j hi hj
    obtain ⟨a,b⟩ := Finset.mem_sdiff.mp hi
    obtain ⟨c,d⟩ := Finset.mem_sdiff.mp hj
    by_contra ne
    rcases g.tri v i j ne with e|e
    · exact after g e a d
    exact after g e c b
  have nn := Finset.le_card_sdiff (R r) (A r)
  rw [rc g] at nn
  unfold A at nn
  unfold A at small
  rw [fc] at nn
  omega

private theorem up (g : Good r) (h : r v i j) (p : (v,i) ∈ cut r S) :
    (v,j) ∈ cut r S := by
  obtain ⟨k,hk,ki⟩ := cm.mp p
  exact cm.mpr ⟨k,hk,g.trans _ ki h⟩

private theorem second (g : Good r) : A r = level r 2 := by
  obtain ⟨a,b,c,d⟩ := balance g
  have cr := rc g
  unfold R at cr
  rw [fc] at cr
  have ht := headAt g (S := trim r (pool r)) (by omega)
  symm
  apply Finset.eq_of_subset_of_card_le
  · rintro ⟨v,i⟩ hi
    apply fm.mpr
    obtain ⟨j,hj,nj⟩ := ht (step v i)
    have hx := (Finset.mem_inter.mp hj).2
    by_cases e : i = j
    · subst j; exact hx
    rcases g.tri (step v i) i j e with l|l
    · exfalso
      apply nj
      have w : (step (step v i) j,j) ∈ B r := by
        apply fm.mpr
        rw [step_twice]
        exact cm.mpr ⟨i,fm.mpr (by rwa [step_twice]),l⟩
      rw [same g] at w
      simpa only [step_twice] using fm.mp w
    exact up g l hx
  unfold A
  rw [fc,d,c]

private theorem third (g : Good r) : R r = level r 3 := by
  symm
  apply Finset.eq_of_subset_of_card_le
  · rintro ⟨v,i⟩ hi
    obtain ⟨j,hj,l⟩ := cm.mp (show (v,i) ∈ cut r (level r 2) from hi)
    rw [← second g] at hj
    exact Classical.byContradiction (after g l hj)
  have b := (balance g).2.2.1
  have z := lecut g (level r 2)
  change (level r 2).card ≤ (level r 3).card + N at z
  rw [rc g]
  omega

/-- One-based local rank of the edge in direction i. -/
noncomputable def rank (r : Rel) (v : V) (i : D) : ℕ := by
  classical
  exact (Finset.univ.filter fun j => r v j i).card + 1

private theorem increase (g : Good r) (h : r v i j) : rank r v i < rank r v j := by
  classical
  apply Nat.add_lt_add_right
  apply Finset.card_lt_card
  constructor
  · intro k hk
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,g.trans _ (Finset.mem_filter.mp hk).2 h⟩
  intro he
  exact g.irr v i (Finset.mem_filter.mp (he (Finset.mem_filter.mpr ⟨Finset.mem_univ i,h⟩))).2

private theorem compareR (g : Good r) : r v i j ↔ rank r v i < rank r v j := by
  refine ⟨increase g,fun h => ?_⟩
  by_cases e : i = j
  · subst i; exact (Nat.lt_irrefl _ h).elim
  exact (g.tri v i j e).resolve_right (fun z => Nat.lt_asymm h (increase g z))

private theorem injR (g : Good r) (h : rank r v i = rank r v j) : i = j := by
  by_contra ne
  rcases g.tri v i j ne with z|z <;> have := increase g z <;> omega

private theorem bounds (g : Good r) (v : V) (i : D) : 1 ≤ rank r v i ∧ rank r v i ≤ 7 := by
  classical
  have hh : (Finset.univ.filter fun j => r v j i) ⊂ (Finset.univ : Finset D) := by
    refine ⟨Finset.subset_univ _,fun e => g.irr v i ?_⟩
    exact (Finset.mem_filter.mp (e (Finset.mem_univ _))).2
  have t := Finset.card_lt_card hh
  rw [Finset.card_univ,Fintype.card_fin] at t
  unfold rank
  omega

private theorem existsR (g : Good r) (v : V) (n : ℕ) (hn : 1 ≤ n) (hm : n ≤ 7) :
    ∃ i, rank r v i = n := by
  let f : D → D := fun i => ⟨rank r v i - 1,by have := bounds g v i; omega⟩
  have hf : Function.Injective f := by
    intro i j e
    have h : rank r v i - 1 = rank r v j - 1 := congrArg Fin.val e
    apply injR g (v := v)
    have := bounds g v i
    have := bounds g v j
    omega
  obtain ⟨i,hi⟩ := Finite.surjective_of_injective hf (⟨n-1,by omega⟩ : D)
  have eq : rank r v i - 1 = n-1 := congrArg Fin.val hi
  exact ⟨i,by have := bounds g v i;omega⟩

private theorem lm (g : Good r) (n : ℕ) :
    (v,i) ∈ level r n ↔ n < rank r v i := by
  induction n generalizing i with
  | zero =>
    have := bounds g v i
    simp only [level,Finset.mem_univ,true_iff]
    omega
  | succ n ih =>
    rw [level,cm]
    constructor
    · rintro ⟨j,hj,lt⟩
      have := (ih (i:=j)).mp hj
      have := increase g lt
      omega
    intro h
    obtain ⟨j,eq⟩ := existsR g v (n+1) (by omega) (by have := bounds g v i;omega)
    exact ⟨j,ih.mpr (by omega),(compareR g).mpr (by omega)⟩

private theorem reverseRank (g : Good r) (v : V) (i : D) :
    rank r v i + rank (opp r) v i = 8 := by
  classical
  let S := Finset.univ.filter fun j => r v j i
  let T := Finset.univ.filter fun j => r v i j
  have e : S ∪ T = Finset.univ.erase i := by
    ext j
    simp only [S,T,Finset.mem_union,Finset.mem_filter,Finset.mem_univ,true_and,
      Finset.mem_erase,and_true]
    exact ⟨fun h => h.elim (fun a => g.ne a) (fun a => (g.ne a).symm),g.tri _ _ _⟩
  have d : S ∩ T = ∅ := by
    apply Finset.eq_empty_of_forall_notMem
    intro j h
    obtain ⟨a,b⟩ := Finset.mem_inter.mp h
    exact g.irr v i (g.trans v (Finset.mem_filter.mp b).2 (Finset.mem_filter.mp a).2)
  have hh := Finset.card_union_add_card_inter S T
  rw [e,d,Finset.card_erase_of_mem (Finset.mem_univ _),Finset.card_univ,
      Fintype.card_fin,Finset.card_empty] at hh
  change S.card + 1 + (T.card + 1) = 8
  omega

/-- Local rank at the other end of this edge. -/
noncomputable def far (r : Rel) (v : V) (i : D) := rank r (step v i) i

private theorem farBack (r : Rel) (v : V) (i : D) : far r (step v i) i = rank r v i := by
  rw [far,step_twice]

private theorem farRev (g : Good r) (v : V) (i : D) :
    far r v i + far (opp r) v i = 8 := reverseRank g _ _

private theorem poolM (g : Good r) : (v,i) ∈ pool r ↔ 1 < far r v i :=
  fm.trans (lm g 1)

private theorem twoM (g : Good r) : (v,i) ∈ cut r (pool r) ↔ 2 < far r v i := by
  have h : (step v i,i) ∈ A r ↔ 2 < far r v i := by rw [second g,lm g];rfl
  simpa only [A,fm,step_twice] using h

private theorem threeM (g : Good r) : (v,i) ∈ cut r (flip (level r 2)) ↔ 3 < far r v i := by
  have h : (step v i,i) ∈ B r ↔ 3 < far r v i := by rw [same g,third g,lm g];rfl
  simpa only [B,fm,step_twice] using h

private theorem indexExists (g : Good r) (v : V) :
    ∃ d, 1 ≤ d ∧ d ≤ 3 ∧ ∀ i, (1 < far r v i ↔ d ≤ rank r v i) ∧
      (2 < far r v i ↔ d < rank r v i) ∧ (3 < far r v i ↔ d+1 < rank r v i) := by
  obtain ⟨pa,_,_,pc⟩ := balance g
  obtain ⟨k,hk,nk⟩ := headAt g (S := pool r) (by omega) v
  have bx := bounds g v k
  have le : ∀ i, 1 < far r v i ↔ rank r v k ≤ rank r v i := by
    intro i
    rw [← poolM g]
    constructor
    · intro hi
      exact Nat.le_of_not_gt fun h => nk (cm.mpr ⟨i,hi,(compareR g).mpr h⟩)
    intro h
    rcases Nat.eq_or_lt_of_le h with e|e
    · rwa [← injR g e]
    exact sat g (S := pool r) (by omega) (cm.mpr ⟨k,hk,(compareR g).mpr e⟩)
  have lt : ∀ i, 2 < far r v i ↔ rank r v k < rank r v i := by
    intro i
    rw [← twoM g,cm]
    constructor
    · rintro ⟨j,hj,l⟩
      exact Nat.lt_of_le_of_lt ((le j).mp ((poolM g).mp hj)) (increase g l)
    exact fun h => ⟨k,hk,(compareR g).mpr h⟩
  obtain ⟨s,hs⟩ := existsR g v 3 (by decide) (by decide)
  have z : 2 < far r (step v s) s := by rw [farBack,hs]; decide
  obtain ⟨t,_,hh⟩ := cm.mp ((twoM g).mpr z)
  have hhi := increase g hh
  have ht := bounds g (step v s) t
  have small : rank r v k ≤ 3 := Nat.le_trans ((le s).mp (by unfold far;omega)) hs.le
  refine ⟨rank r v k,bx.1,small,fun i => ⟨le i,lt i,?_⟩⟩
  rw [← threeM g,cm]
  constructor
  · rintro ⟨j,hj,h⟩
    have ej := (lt j).mp ((lm g 2).mp (fm.mp hj))
    have := increase g h
    omega
  intro h
  obtain ⟨j,eq⟩ := existsR g v (rank r v k + 1) (by omega) (by omega)
  exact ⟨j,fm.mpr ((lm g 2).mpr ((lt j).mpr (by omega))),(compareR g).mpr (by omega)⟩

/-- The first local position with opposite rank greater than one. -/
noncomputable def idx (r : Rel) (v : V) : ℕ := by
  classical
  exact if g : Good r then Classical.choose (indexExists g v) else 0

private theorem indexSpec (g : Good r) (v : V) :
    1 ≤ idx r v ∧ idx r v ≤ 3 ∧ ∀ i, (1 < far r v i ↔ idx r v ≤ rank r v i) ∧
    (2 < far r v i ↔ idx r v < rank r v i) ∧ (3 < far r v i ↔ idx r v + 1 < rank r v i) := by
  rw [idx,dite_eq_left g]
  exact Classical.choose_spec (indexExists g v)

private theorem spec (g : Good r) (v : V) (i : D) :
    1 ≤ idx r v ∧ idx r v ≤ 3 ∧ 1 ≤ far r v i ∧ far r v i ≤ 7 ∧
    (1 < far r v i ↔ idx r v ≤ rank r v i) ∧
    (2 < far r v i ↔ idx r v < rank r v i) ∧ (3 < far r v i ↔ idx r v + 1 < rank r v i) :=
  ⟨(indexSpec g v).1,(indexSpec g v).2.1,(bounds g _ i).1,(bounds g _ i).2,
    (indexSpec g v).2.2 i⟩

private theorem other (g : Good r) (v : V) (i : D) :
    1 ≤ idx r (step v i) ∧ idx r (step v i) ≤ 3 ∧
    (1 < rank r v i ↔ idx r (step v i) ≤ far r v i) ∧
    (2 < rank r v i ↔ idx r (step v i) < far r v i) ∧
    (3 < rank r v i ↔ idx r (step v i) + 1 < far r v i) := by
  obtain ⟨a,b,c,d,e,f,h⟩ := spec g (step v i) i
  rw [farBack] at e f h
  exact ⟨a,b,e,f,h⟩

private theorem liveM (g : Good r) : Live r v j ↔ 2 < rank r v j := by
  rw [← am,second g,lm g]

private theorem richM (g : Good r) : Rich r v j ↔ 3 < rank r v j := by
  rw [← rm g,third g,lm g]

private theorem branchM (g : Good r) : Branch r v j ↔ 3 < rank r v j := by
  rw [← bm g,same g,third g,lm g]

private theorem uniqueLow (g : Good r) (z : rank r v j = 3) (p : Arm r v j i a) :
    rank r (step (step v j) i) a = 1 := by
  have h := bounds g (step (step v j) i) a
  by_contra ne
  obtain ⟨b,hb⟩ := existsR g (step (step v j) i) 1 (by decide) (by decide)
  have lt := increase g p.2
  have nb : a ≠ b := by intro e; subst a; omega
  have br : Branch r v j :=
    ⟨i,a,b,p,⟨p.1,(compareR g).mpr (by omega)⟩,nb⟩
  have := (branchM g).mp br
  omega

private theorem highArm (g : Good r) (h : rank r (step v k) k < rank r (step v k) l)
    (e : far (opp r) (step v k) l > 1) : ∃ b, Arm (opp r) v k l b := by
  obtain ⟨b,hb⟩ := one.mp ((lm g.dual 1).mpr e)
  exact ⟨b,(compareR g).mpr h,hb⟩

private theorem notClose (g : Good r) (z : rank r v j = 3) (p : Arm r v j i a)
    (h : idx r (step v k) = 1) : ¬(i = k ∧ a = j) := by
  rintro ⟨e,f⟩
  subst k a
  have x := uniqueLow g z p
  have y := (spec g (step v i) j).2.2.2.2.1.mpr (by have := bounds g (step v i) j;omega)
  unfold far at y
  rw [square v i j] at y
  omega

private theorem onlyTwo (g : Good r) (z : rank r v j = 3) (hk : rank r v k = 4)
    (p : Arm r v j i a) (h : idx r (step v k) = 1) (ql : Arm (opp r) v k l b) :
    l = j ∨ l = (if i = k then a else i) := by
  by_cases e : l = j
  · exact Or.inl e
  have t := g.force ((compareR g).mpr (by omega : rank r v j < rank r v k)) p ql e
  have n := notClose g z p h
  have u := g.dual.ne ql.1
  split <;> grind

private theorem acrossThree (g : Good r) (z : rank r v k = 3) (h : idx r v = 1) :
    far r v k = 4 := by
  have t := spec g v k
  have u := spec g.dual v k
  have a := reverseRank g v k
  have b := farRev g v k
  omega

private theorem ends (g : Good r) (h : idx r v = 1) : idx (opp r) v = 3 := by
  obtain ⟨k,zk⟩ := existsR g v 3 (by decide) (by decide)
  have hk : rank r (step v k) k = 4 := acrossThree g zk h
  obtain ⟨j,zj⟩ := existsR g (step v k) 3 (by decide) (by decide)
  obtain ⟨i,a,p⟩ := (liveM g).mpr (show 2 < rank r (step v k) j by omega)
  by_contra ne
  have aux : ∀ n, 4 ≤ n → n ≤ 6 → n = rank r v j ∨ n = rank r v (if i = k then a else i) := by
    intro n ln un
    obtain ⟨l,zl⟩ := existsR g v n (by omega) (by omega)
    have x := spec g.dual v l
    have y := reverseRank g v l
    have e : 1 < far (opp r) v l := by omega
    obtain ⟨b,q⟩ := highArm g (v := step v k) (k := k) (l := l)
      (by rw [step_twice];omega) (by rwa [step_twice])
    rcases onlyTwo g zj hk p (by rwa [step_twice]) q with s|s
    · exact Or.inl (by rw [← s,zl])
    exact Or.inr (by rw [← s,zl])
  have x := aux 4 (by decide) (by decide)
  have y := aux 5 (by decide) (by decide)
  have z := aux 6 (by decide) (by decide)
  omega

private noncomputable def missing (r : Rel) : Finset V := by
  classical
  exact Finset.univ.filter fun v => idx r v = 1

private noncomputable def extra (r : Rel) : Finset V := by
  classical
  exact Finset.univ.filter fun v => idx r v = 3

private theorem mm : v ∈ missing r ↔ idx r v = 1 := by
  classical
  simp [missing]

private theorem em : v ∈ extra r ↔ idx r v = 3 := by
  classical
  simp [extra]

private theorem transfer (g : Good r) : (extra r).card ≤ (missing r).card := by
  let f := fun (u : V) => Classical.choose (existsR g u 2 (by decide) (by decide))
  have hf : ∀ u, rank r u (f u) = 2 := fun u =>
    Classical.choose_spec (existsR g u 2 (by decide) (by decide))
  let t := fun (u : V) => step u (f u)
  have et : ∀ u, u ∈ extra r → rank r (t u) (f u) = 1 := by
    intro u hu
    change far r u (f u) = 1
    have h := em.mp hu
    have z := spec g u (f u)
    have y := hf u
    omega
  apply Finset.card_le_card_of_injOn t
  · intro u hu
    have z := other g u (f u)
    have w : far r u (f u) = 1 := et u hu
    have y := hf u
    apply mm.mpr
    change idx r (step u (f u)) = 1
    omega
  intro u hu w hw e
  have h := et u hu
  rw [e] at h
  have eq := injR g (h.trans (et w hw).symm)
  unfold t at e
  rw [eq] at e
  simpa only [step_twice] using congrArg (fun v => step v (f w)) e

private theorem exactly (g : Good r) (h : idx (opp r) v = 3) : idx r v = 1 := by
  have sub1 : missing r ⊆ extra (opp r) := fun _ h => em.mpr (ends g (mm.mp h))
  have sub2 : missing (opp r) ⊆ extra r := fun _ h => em.mpr (ends g.dual (mm.mp h))
  have e := Finset.eq_of_subset_of_card_le sub1 ((transfer g.dual).trans
    ((Finset.card_le_card sub2).trans (transfer g)))
  apply mm.mp
  rw [e]
  exact em.mpr h

private theorem lowEnd (g : Good r) (z : rank r v j = 3) (m : idx r v = 3)
    (p : r (step v j) i j) : idx r (step (step v j) i) = 3 := by
  have f : far r v j = 2 := by have := spec g v j; omega
  have iu : idx r (step v j) = 1 := by have := other g v j; omega
  have e : rank r (step v j) i = 1 := by
    have y := increase g p
    have t := bounds g (step v j) i
    unfold far at f
    omega
  have ff : far r (step v j) i = 2 := by have := spec g (step v j) i;omega
  have := other g (step v j) i
  omega

private theorem highChoice (g : Good r) (h : r v j k) (p : Arm r v j i a)
    (n : ¬(i = k ∧ a = j)) (s : Branch (opp r) v k) :
    ∃ b c, Arm (opp r) v k j b ∧ Arm (opp r) v k j c ∧ b ≠ c := by
  obtain ⟨l,b,c,u,w,ne⟩ := s
  by_cases e : l = j
  · subst l; exact ⟨b,c,u,w,ne⟩
  have x := g.force h p u e
  have y := g.force h p w e
  have z := g.ne h
  have t := g.dual.ne u.1
  grind

private theorem meet (g : Good r) (h : r v j k) (p : Arm r v j i a)
    (n : ¬(i = k ∧ a = j)) (q : Rich (opp r) v k) (s : Branch (opp r) v k)
    (lq : Arm (opp r) v k l b) (nl : l ≠ j) :
    step (step (step v j) i) a = step (step (step v k) l) b := by
  have x := g.force h p lq nl
  have y := (g.shape h p q s).resolve_left n
  have z := g.ne h
  have u := g.dual.ne lq.1
  have e : (i = k ∧ a = l ∧ b = j) ∨ (i = l ∧ a = k ∧ b = j) := by grind
  rcases e with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  · rw [square v b i, square (step v i) b a]
  · rw [square v b i, square (step v i) b a, square v i a]

private theorem impossible (g : Good r) (h : idx r (step v k) = 1)
    (ek : rank r (step v k) k = 3) : False := by
  have hk : rank r v k = 4 := by
    have := acrossThree g ek h
    rwa [farBack] at this
  have iv : idx r v = 3 := by
    have f : far r v k = 3 := ek
    have := spec g v k
    omega
  obtain ⟨j,zj⟩ := existsR g v 3 (by decide) (by decide)
  obtain ⟨i,a,p⟩ := (liveM g).mpr (show 2 < rank r v j by omega)
  have hv := lowEnd g zj iv p.1
  have ha := uniqueLow g zj p
  have fx : far r (step (step v j) i) a = 1 := by
    have := spec g (step (step v j) i) a
    omega
  have ix : idx r (step (step (step v j) i) a) ≠ 1 := by
    have := other g (step (step v j) i) a
    omega
  have hi := ends g h
  obtain ⟨l,el⟩ := existsR g.dual (step v k) 3 (by decide) (by decide)
  have fl : far (opp r) (step v k) l = 2 := by
    have := spec g.dual (step v k) l
    omega
  obtain ⟨b,ql⟩ := highArm g (v := v) (k := k) (l := l)
    (by have := reverseRank g (step v k) l; omega) (by omega)
  have iy := lowEnd g.dual el hi ql.2
  have lo : r v j k := (compareR g).mpr (by omega)
  have upk : 3 < rank (opp r) v k := by have := reverseRank g v k;omega
  have br := (branchM g.dual).mpr upk
  have no := notClose g zj p h
  have ne : l ≠ j := by
    intro e
    subst j
    obtain ⟨c,d,pc,pd,ncd⟩ := highChoice g lo p no br
    have tc := increase g.dual pc.2
    have td := increase g.dual pd.2
    have bc := bounds g.dual (step (step v k) l) c
    have bd := bounds g.dual (step (step v k) l) d
    unfold far at fl
    exact ncd (injR g.dual (v := step (step v k) l) (by omega))
  rw [meet g lo p no ((richM g.dual).mpr upk) br ql ne] at ix
  exact ix (exactly g iy)

private theorem central (g : Good r) (v : V) : idx r v = 2 := by
  have aux : ∀ {s}, Good s → idx s v ≠ 1 := by
    intro s gs h
    obtain ⟨k,hk⟩ := existsR gs v 3 (by decide) (by decide)
    exact impossible gs (v := step v k) (k := k) (by rwa [step_twice]) (by rwa [step_twice])
  have n := aux g
  have t : idx r v ≠ 3 := fun h => aux g.dual (exactly g.dual h)
  have u := indexSpec g v
  omega

private theorem agree (g : Good r) (v : V) (i : D) : far r v i = rank r v i := by
  have z := spec g v i
  have y := spec g.dual v i
  have x := central g v
  have w := central g.dual v
  have u := reverseRank g v i
  have t := farRev g v i
  have := bounds g v i
  have := bounds g.dual v i
  omega

/-- A proper seven-edge-colouring with colours ordered from one through seven. -/
def SevenColours (c : V → D → ℕ) : Prop :=
  Proper c ∧ ∀ v i, 1 ≤ c v i ∧ c v i ≤ 7

/-- If there is no increasing six-edge simple path, the ranks at the two ends
of each edge agree. They give a proper seven-edge-colouring. -/
theorem rigidity (f : V → D → ℕ) (h : Proper f) (no : ¬ Six f) :
    SevenColours (rank (before f)) ∧
    ∀ v i j, f v i < f v j ↔ rank (before f) v i < rank (before f) v j := by
  have g := good_of geometry h no
  exact ⟨⟨⟨agree g,fun _ _ _ e => injR g e⟩,bounds g⟩,fun _ _ _ => compareR g⟩

/-- The universal lower bound for total edge orders follows from the
corresponding assertion restricted to proper seven-edge-colourings. -/
theorem reduction (col : ∀ c, SevenColours c → Six c) :
    ∀ f, Total f → Six f := by
  intro f h
  by_contra no
  obtain ⟨hc,cmp⟩ := rigidity f h.1 no
  have rise : ∀ {u i j}, rank (before f) u i < rank (before f) (step u i) j →
      f u i < f (step u i) j := by
    intro u i j e
    rw [← hc.1.1 u i] at e
    rw [← h.1.1 u i]
    exact (cmp _ _ _).mpr e
  obtain ⟨u,i,j,k,l,m,n,nd,a,b,c,d,e⟩ := col _ hc
  exact no ⟨u,i,j,k,l,m,n,nd,rise a,rise b,rise c,rise d,rise e⟩

#print axioms CubeSeven.rigidity
#print axioms CubeSeven.reduction
end CubeSeven
