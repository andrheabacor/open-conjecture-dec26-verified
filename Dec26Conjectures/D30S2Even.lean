import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

namespace D30S2Even
open Finset
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)

/-- A nonempty set closed under an adjacent successor with no immediate reversal. -/
def Tour (U S : Finset V) (f : V → V) : Prop :=
  S.Nonempty ∧ S ⊆ U ∧ ∀ x ∈ S, f x ∈ S ∧ G.Adj x (f x) ∧ f (f x) ≠ x

private theorem tourExists (U : Finset V) (hu : U.Nonempty)
    (deg : ∀ x ∈ U, ∃ y ∈ U, ∃ z ∈ U, y ≠ z ∧ G.Adj x y ∧ G.Adj x z) :
    ∃ S f, Tour G U S f := by
  let P (S : Finset V) := ∃ x ∈ U, x ∉ S ∧ S ⊆ U ∧ ∃ f : V → V,
    Set.InjOn f S ∧ ∀ a ∈ S, f a ∈ insert x S ∧ G.Adj a (f a) ∧ (f a ∈ S → f (f a) ≠ a)
  obtain ⟨a,ha⟩ := hu
  have base : P ∅ := ⟨a,ha,by simp,empty_subset _,id,Set.injOn_id _,by simp⟩
  classical
  obtain ⟨S,hS,hmax⟩ := exists_max_image (univ.filter P) card
    ⟨∅,mem_filter.mpr ⟨mem_univ _,base⟩⟩
  obtain ⟨x,hx,hout,hsub,f,hi,hf⟩ := (mem_filter.mp hS).2
  have inj : ∀ i ∈ S, ∀ j ∈ S, f i = f j → i = j :=
    fun _ h _ h' he => hi h h' he
  obtain ⟨y,hy,hxy,hback⟩ : ∃ y ∈ U, G.Adj x y ∧ (y ∈ S → f y ≠ x) := by
    obtain ⟨b,hb,c,hc,hbc,hab,hac⟩ := deg x hx
    by_cases t : b ∈ S → f b ≠ x
    · exact ⟨b,hb,hab,t⟩
    · exact ⟨c,hc,hac,by grind⟩
  let g := fun i => if i = x then y else f i
  have hne := hxy.ne
  have hsub' : insert x S ⊆ U := insert_subset hx hsub
  by_cases hyS : y ∈ S
  · refine ⟨insert x S,g,insert_nonempty ..,hsub',?_⟩
    intro i h
    simp only [g]
    grind
  · have p : P (insert x S) := by
      refine ⟨y,hy,by grind,hsub',g,?_,?_⟩
      · intro i h j h' eq
        change i ∈ insert x S at h
        change j ∈ insert x S at h'
        simp only [g] at eq
        grind
      · intro i h
        simp only [g]
        grind
    have := hmax _ (mem_filter.mpr ⟨mem_univ _,p⟩)
    rw [card_insert_of_notMem hout] at this
    omega


private theorem shortest (U : Finset V) (hu : U.Nonempty)
    (deg : ∀ x ∈ U, ∃ y ∈ U, ∃ z ∈ U, y ≠ z ∧ G.Adj x y ∧ G.Adj x z) :
    ∃ S f, Tour G U S f ∧
    (∀ x ∈ S, ∀ y ∈ S, G.Adj x y → f x = y ∨ f y = x) ∧
    (∀ x ∈ S, ∀ y ∈ S, x ≠ y → ∀ w ∈ U, G.Adj x w → G.Adj w y →
      f x = y ∨ f y = x ∨ f (f x) = y ∨ f (f y) = x) := by
  classical
  obtain ⟨T,g,ht⟩ := tourExists G U hu deg
  obtain ⟨S,hs,hmin⟩ := exists_min_image (univ.filter fun S => ∃ f, Tour G U S f) card
    ⟨T,mem_filter.mpr ⟨mem_univ _,g,ht⟩⟩
  obtain ⟨f,hf⟩ := (mem_filter.mp hs).2
  have mn : ∀ R f, Tour G U R f → S.card ≤ R.card :=
    fun R g h => hmin R (mem_filter.mpr ⟨mem_univ _,g,h⟩)
  obtain ⟨hne,sub,step⟩ := hf
  have hi : Tour G U (S.image f) f := by
    refine ⟨hne.image _,?_,?_⟩
    · intro x h
      obtain ⟨a,ha,rfl⟩ := mem_image.mp h
      exact sub (step a ha).1
    · intro x h
      obtain ⟨a,ha,rfl⟩ := mem_image.mp h
      exact ⟨mem_image_of_mem _ (step a ha).1,(step _ (step a ha).1).2⟩
  have inj := card_image_iff.mp (le_antisymm card_image_le (mn _ _ hi))
  have fi : ∀ x ∈ S, ∀ y ∈ S, f x = f y → x = y := fun _ h _ k e => inj h k e
  have fn : ∀ x ∈ S, x ≠ f x := fun x h => (step x h).2.1.ne
  have chord : ∀ x ∈ S, ∀ y ∈ S, G.Adj x y → f x = y ∨ f y = x := by
    intro x hx y hy hxy
    by_contra! bad
    have ne := hxy.ne
    have t : Tour G U (S.erase (f x)) (fun i => if i = x then y else f i) := by
      refine ⟨⟨x,by grind⟩,Subset.trans (erase_subset ..) sub,?_⟩
      intro i h
      grind
    exact (not_le.mpr (card_lt_card (erase_ssubset (step x hx).1))) (mn _ _ t)
  refine ⟨S,f,⟨hne,sub,step⟩,chord,?_⟩
  intro x hx y hy hxy w hw hxw hwy
  by_contra! bad
  have out : w ∉ S := by
    intro hw'
    have hcw := chord x hx w hw' hxw
    have := chord w hw' y hy hwy
    grind
  let R := (S.erase (f x)).erase (f (f x))
  have h1 := (step x hx).1
  have h2 := (step _ h1).1
  have h3 := fn _ h1
  have t : Tour G U (insert w R) (fun i => if i = w then y else if i = x then w else f i) := by
    refine ⟨insert_nonempty ..,insert_subset hw (Subset.trans (erase_subset ..)
      (Subset.trans (erase_subset ..) sub)),?_⟩
    intro i h
    unfold R at *
    grind
  have := mn _ _ t
  have lt := card_lt_card (erase_ssubset (show f (f x) ∈ S.erase (f x) by grind))
  unfold R at this
  have le := card_insert_le w ((S.erase (f x)).erase (f (f x)))
  have := card_lt_card (erase_ssubset h1)
  omega

variable {C : Type*}

/-- A proper vertex colouring with no nonempty two-coloured subgraph of
minimum degree two, equivalently no two-coloured cycle, on the set A. -/
def Acyclic (A : Finset V) (c : V → C) : Prop :=
  (∀ x ∈ A, ∀ y ∈ A, G.Adj x y → c x ≠ c y) ∧
  ∀ D : Finset V, D ⊆ A → D.Nonempty → ∀ a b : C, (∀ x ∈ D, c x = a ∨ c x = b) →
    (∀ x ∈ D, ∃ y ∈ D, ∃ z ∈ D, y ≠ z ∧ G.Adj x y ∧ G.Adj x z) → False

/-- Outside A no two already coloured neighbours have the same colour. -/
def Good (A : Finset V) (c : V → C) : Prop :=
  Acyclic G A c ∧ ∀ w ∉ A, ∀ x ∈ A, ∀ y ∈ A, G.Adj w x → G.Adj w y → c x = c y → x = y

/-- The old colours visible from a vertex. -/
def Sees (A : Finset V) (c : V → C) (w : V) (a : C) :=
  ∃ x ∈ A, G.Adj w x ∧ c x = a

omit [Fintype V] in
private theorem addBlock (A S : Finset V) (c d : V → C) (good : Good G A c)
    (out : ∀ x ∈ S, x ∉ A)
    (proper : ∀ x ∈ S, ¬ Sees G A c x (d x))
    (edge : ∀ x ∈ S, ∀ y ∈ S, G.Adj x y → d x ≠ d y)
    (dist : ∀ w ∉ A, ∀ x ∈ S, ∀ y ∈ S, G.Adj w x → G.Adj w y → d x = d y → x = y)
    (ext : ∀ w ∉ A, w ∉ S → ∀ x ∈ S, G.Adj w x → ¬ Sees G A c w (d x))
    (orient : ∀ x ∈ S, ∀ y ∈ S, G.Adj x y → Sees G A c x (d y) → ¬ Sees G A c y (d x)) :
    Good G (A ∪ S) (fun x => if x ∈ S then d x else c x) := by
  obtain ⟨⟨old,forest⟩,rain⟩ := good
  let e := fun i => if i ∈ S then d i else c i
  have ea : ∀ x ∈ A, e x = c x := by unfold e; grind
  have es : ∀ x ∈ S, e x = d x := by unfold e; grind
  have symm : ∀ {x y}, G.Adj x y → G.Adj y x := fun h => h.symm
  unfold Sees at proper ext
  have pr : ∀ x ∈ A ∪ S, ∀ y ∈ A ∪ S, G.Adj x y → e x ≠ e y := by
    intro x hx y hy hxy
    grind
  refine ⟨⟨pr,?_⟩,?_⟩
  · intro D sub ne a b col deg
    change ∀ i ∈ D, e i = a ∨ e i = b at col
    have ds : ∀ i ∈ D, i ∈ A ∨ i ∈ S := fun _ h => mem_union.mp (sub h)
    have same : ∀ x ∈ D, ∀ y ∈ D, ∀ z ∈ D, G.Adj x y → G.Adj x z → e y = e z := by
      intro x hx y hy z hz hxy hxz
      have := pr x (sub hx) y (sub hy) hxy
      have := pr x (sub hx) z (sub hz) hxz
      grind
    have pair : ∀ x ∈ D, x ∈ S → ∃ y ∈ D, y ∈ S ∧ G.Adj x y ∧ Sees G A c x (d y) := by
      intro x hx hxs
      obtain ⟨y,hy,z,hz,yz,xy,xz⟩ := deg x hx
      have eq := same x hx y hy z hz xy xz
      have xo := out x hxs
      unfold Sees
      grind
    have da : D ⊆ A := by
      intro x hx
      rcases ds x hx with ha|hs
      · exact ha
      obtain ⟨y,hy,ys,xy,vis⟩ := pair x hx hs
      obtain ⟨z,hz,zs,yz,vis'⟩ := pair y hy ys
      have eq := same y hy x hx z hz xy.symm yz
      rw [es x hs,es z zs] at eq
      exact False.elim (orient x hs y ys xy vis (eq.symm ▸ vis'))
    exact forest D da ne a b (fun x hx => by rw [← ea x (da hx)]; exact col x hx) deg
  · intro w hw x hx y hy h1 h2
    change e x = e y → x = y
    grind


variable [DecidableRel G.Adj]

/-- An uncoloured vertex and all its uncoloured neighbours. -/
def block (A : Finset V) (x : V) := insert x (G.neighborFinset x \ A)

/-- Old neighbours of a vertex. -/
def oldN (A : Finset V) (x : V) := G.neighborFinset x ∩ A

private theorem splitCard (A : Finset V) (x : V) :
    (block G A x).card + (oldN G A x).card = G.degree x + 1 := by
  unfold block oldN
  rw [card_insert_of_notMem (by simp)]
  have := card_sdiff_add_card_inter (G.neighborFinset x) A
  rw [G.card_neighborFinset_eq_degree] at this
  omega

variable [DecidableEq C]

private theorem saturated {A : Finset V} {c : V → C} {m b : ℕ}
    (hd : ∀ x, G.degree x < 2*m+1)
    (hmax : ∀ i ∉ A, (oldN G A i).card ≤ b)
    (L : V → Finset C) (size : ∀ x, (L x).card = m*(m+1))
    (stop : ∀ x ∉ A, ∀ a ∈ L x, ∃ y ∈ block G A x, Sees G A c y a)
    (x : V) (hx : x ∉ A) (hb : (oldN G A x).card = b) :
    m ≤ b ∧ m ≤ (block G A x).card ∧
    (∀ y ∈ block G A x, (oldN G A y).card = b) ∧
    (∀ y ∈ block G A x, ∀ a, Sees G A c y a → a ∈ L x) ∧
    (∀ y ∈ block G A x, ∀ z ∈ block G A x, ∀ a, Sees G A c y a → Sees G A c z a → y = z) := by
  let B := block G A x
  let R := B.sigma (fun i => oldN G A i)
  let p : (_ : V) × V → C := fun i => c i.2
  have sub : L x ⊆ R.image p := by
    intro a ha
    obtain ⟨y,hy,z,hz,hyz,eq⟩ := stop x hx a ha
    exact mem_image.mpr ⟨⟨y,z⟩,mem_sigma.mpr ⟨hy,mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr hyz,hz⟩⟩,eq⟩
  have maxy : ∀ y ∈ B, (oldN G A y).card ≤ b := by
    intro y hy
    apply hmax
    simp [B,block] at hy
    grind
  have rle : R.card ≤ B.card*b := by
    unfold R
    rw [card_sigma]
    simpa using sum_le_card_nsmul B (fun y => (oldN G A y).card) b maxy
  have cm : m*(m+1) ≤ (R.image p).card := (size x) ▸ card_le_card sub
  have cr : (R.image p).card ≤ R.card := card_image_le
  have lim : B.card + b ≤ 2*m+1 := by
    unfold B
    have := splitCard G A x
    have := hd x
    omega
  have low : ∀ a d : ℕ, a + d ≤ 2*m+1 → m*(m+1) ≤ a*d → m ≤ a := by
    intro a d hl hp
    by_contra! h
    nlinarith [Nat.mul_le_mul_right a hl,Nat.mul_le_mul h h]
  have bb := low b B.card (by omega) (by rw [Nat.mul_comm b]; omega)
  have bm := low B.card b lim (by omega)
  have ub : B.card*b ≤ m*(m+1) := by
    rcases eq_or_lt_of_le bb with h|h
    · nlinarith
    · nlinarith
  have bij : R.image p = L x := (eq_of_subset_of_card_le sub (by rw [size]; omega)).symm
  have inj : Set.InjOn p R := card_image_iff.mp (by omega)
  have hit : ∀ y ∈ B, ∀ z ∈ A, G.Adj y z → (⟨y,z⟩ : (_ : V) × V) ∈ R :=
    fun _ hy _ hz h => mem_sigma.mpr ⟨hy,mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr h,hz⟩⟩
  refine ⟨bb,bm,?_,?_,?_⟩
  · intro y hy
    by_contra ne
    have lt := sum_lt_sum (g := fun _ => b) maxy ⟨y,hy,lt_of_le_of_ne (maxy y hy) ne⟩
    rw [← card_sigma, sum_const, smul_eq_mul] at lt
    change R.card < B.card*b at lt
    nlinarith
  · rintro y hy a ⟨z,hz,h,rfl⟩
    rw [← bij]
    exact mem_image_of_mem p (hit y hy z hz h)
  · rintro y hy z hz a ⟨u,hu,h1,rfl⟩ ⟨v,hv,h2,he⟩
    exact congrArg Sigma.fst (inj (hit y hy u hu h1) (hit z hz v hv h2) he.symm)

private theorem grow {A : Finset V} {c : V → C} {m b : ℕ} (hm : 3 ≤ m)
    (hd : ∀ x, G.degree x < 2*m+1)
    (hmax : ∀ i ∉ A, (oldN G A i).card ≤ b)
    (existsMax : ∃ x ∉ A, (oldN G A x).card = b)
    (L : V → Finset C) (size : ∀ x, (L x).card = m*(m+1))
    (stop : ∀ x ∉ A, ∀ a ∈ L x, ∃ y ∈ block G A x, Sees G A c y a)
    (good : Good G A c) :
    ∃ S : Finset V, S.Nonempty ∧ (∀ x ∈ S, x ∉ A) ∧ ∃ d : V → C,
      (∀ x ∈ S, d x ∈ L x) ∧ Good G (A ∪ S) (fun x => if x ∈ S then d x else c x) := by
  let U := univ.filter fun i => i ∉ A ∧ (oldN G A i).card = b
  have um : ∀ i, i ∈ U ↔ i ∉ A ∧ (oldN G A i).card = b := by simp [U]
  obtain ⟨v,hv,hb⟩ := existsMax
  have sat := fun i (h : i ∈ U) => saturated G hd hmax L size stop i
    ((um i).mp h).1 ((um i).mp h).2
  have out : ∀ x ∈ U, x ∉ A := fun x h => ((um x).mp h).1
  have close : ∀ x ∈ U, ∀ y ∈ block G A x, y ∈ U := by
    intro x hx y hy
    refine (um y).mpr ⟨?_,(sat x hx).2.2.1 y hy⟩
    simp [block] at hy
    grind
  have bl : ∀ x y, G.Adj x y → y ∉ A → y ∈ block G A x := by
    intro x y h k
    simp [block,h,k]
  have deg : ∀ x ∈ U, ∃ y ∈ U, ∃ z ∈ U, y ≠ z ∧ G.Adj x y ∧ G.Adj x z := by
    intro x hx
    have big := (sat x hx).2.1
    unfold block at big
    rw [card_insert_of_notMem (by simp)] at big
    obtain ⟨y,hy,z,hz,ne⟩ := one_lt_card.mp
      (show 1 < (G.neighborFinset x \ A).card by omega)
    exact ⟨y,close x hx y (mem_insert_of_mem hy),z,close x hx z (mem_insert_of_mem hz),
      ne,(G.mem_neighborFinset _ _).mp (mem_sdiff.mp hy).1,
      (G.mem_neighborFinset _ _).mp (mem_sdiff.mp hz).1⟩
  obtain ⟨S,f,⟨hne,sub,step⟩,chord,shortcut⟩ :=
    shortest G U ⟨v,(um v).mpr ⟨hv,hb⟩⟩ deg
  have so : ∀ x ∈ S, x ∉ A := fun x h => out x (sub h)
  have fb : ∀ x ∈ S, f x ∈ block G A x :=
    fun x h => bl _ _ (step x h).2.1 (so _ (step x h).1)
  have ex : ∀ x, ∃ a, x ∈ S → Sees G A c (f x) a := by
    intro x
    by_cases h : x ∈ S
    · have hcard := (sat _ (sub h)).2.2.1 _ (fb x h)
      have be := (sat _ (sub h)).1
      obtain ⟨y,hy⟩ := card_pos.mp (show 0 < (oldN G A (f x)).card by omega)
      exact ⟨c y,fun _ => ⟨y,(mem_inter.mp hy).2,
        (G.mem_neighborFinset _ _).mp (mem_inter.mp hy).1,rfl⟩⟩
    · exact ⟨c x,by simp [h]⟩
  choose d vis using ex
  have unique : ∀ x ∈ S, ∀ w ∈ block G A x, Sees G A c w (d x) → w = f x :=
    fun x h w hw seen => (sat _ (sub h)).2.2.2.2 w hw _ (fb x h) _ seen (vis x h)
  have pr : ∀ x ∈ S, ¬ Sees G A c x (d x) :=
    fun x h seen => (step x h).2.1.ne (unique x h x (mem_insert_self ..) seen)
  have near : ∀ x ∈ S, ∀ w ∉ A, G.Adj w x → Sees G A c w (d x) → w = f x :=
    fun x h w hw e => unique x h w (bl _ _ e.symm hw)
  have next : ∀ x ∈ S, d x ≠ d (f x) := by
    intro x h eq
    exact pr _ (step x h).1 (eq ▸ vis x h)
  have two : ∀ x ∈ S, d x ≠ d (f (f x)) := by
    intro x h eq
    have h1 := (step x h).1
    have h2 := (step _ h1).1
    have k := near _ h2 _ (so _ h1) (step _ h1).2.1 (eq ▸ vis x h)
    exact (step _ h1).2.2 k.symm
  refine ⟨S,hne,so,d,fun x h => (sat _ (sub h)).2.2.2.1 _ (fb x h) _ (vis x h),
    addBlock G A S c d good so pr ?_ ?_ ?_ ?_⟩
  · intro x hx y hy h
    rcases chord x hx y hy h with e|e
    · exact e ▸ next x hx
    · exact e ▸ (next y hy).symm
  · intro w hw x hx y hy h1 h2 eq
    by_contra ne
    have wu := close _ (sub hx) w (bl _ _ h1.symm hw)
    have alt := shortcut x hx y hy ne w wu h1.symm h2
    have := next x hx
    have := next y hy
    have := two x hx
    have := two y hy
    grind
  · intro w hw hws x hx e seen
    exact hws ((near x hx w hw e seen).symm ▸ (step x hx).1)
  · intro x hx y hy e s t
    have h1 := near y hy x (so x hx) e s
    have h2 := near x hx y (so y hy) e.symm t
    exact (step x hx).2.2 (by rw [← h2,← h1])

/-- For maximum degree at most 2m, lists of m(m+1) colours at every
vertex suffice for an acyclic vertex colouring, for every m at least three. -/
theorem acyclic_list_even {m : ℕ} (hm : 3 ≤ m) (hd : ∀ x, G.degree x < 2*m+1)
    [Nonempty C] (L : V → Finset C) (size : ∀ x, (L x).card = m*(m+1)) :
    ∃ c : V → C, (∀ x, c x ∈ L x) ∧ Acyclic G univ c := by
  classical
  let P (A : Finset V) := ∃ c : V → C, (∀ x ∈ A, c x ∈ L x) ∧ Good G A c
  have base : P ∅ := by
    refine ⟨fun _ => Classical.arbitrary C,by simp,⟨by simp,?_⟩,by simp⟩
    intro D h ne
    exact (ne.ne_empty (subset_empty.mp h)).elim
  obtain ⟨A,ha,hmax⟩ := exists_max_image (univ.filter P) card
    ⟨∅,mem_filter.mpr ⟨mem_univ _,base⟩⟩
  obtain ⟨c,lc,good⟩ := (mem_filter.mp ha).2
  have stuck : ∀ S : Finset V, S.Nonempty → (∀ x ∈ S, x ∉ A) → ∀ d : V → C,
      (∀ x ∈ S, d x ∈ L x) → ¬ Good G (A ∪ S) (fun x => if x ∈ S then d x else c x) := by
    intro S ne out d mem h
    have p : P (A ∪ S) := ⟨_,by intro i hi; split <;> grind,h⟩
    obtain ⟨x,hx⟩ := ne
    have lt := card_lt_card ((ssubset_iff_of_subset (show A ⊆ A ∪ S from subset_union_left)).mpr
      ⟨x,mem_union_right _ hx,out x hx⟩)
    exact lt.not_ge (hmax _ (mem_filter.mpr ⟨mem_univ _,p⟩))
  by_cases all : A = univ
  · subst A
    exact ⟨c,fun x => lc x (mem_univ _),good.1⟩
  have stop : ∀ x ∉ A, ∀ a ∈ L x, ∃ y ∈ block G A x, Sees G A c y a := by
    intro x hx a h
    by_contra! missing
    apply stuck {x} (singleton_nonempty x) (by simpa using hx) (fun _ => a) (by simpa using h)
    apply addBlock G _ _ _ _ good (by simpa using hx)
    · simpa using missing x (mem_insert_self ..)
    · simp
    · simp
    · intro w hw _ i hi adj
      obtain rfl := mem_singleton.mp hi
      exact missing w (mem_insert_of_mem (mem_sdiff.mpr ⟨(G.mem_neighborFinset _ _).mpr adj.symm,hw⟩))
    · simp
  have ne : (univ \ A).Nonempty := by
    by_contra! he
    exact all (eq_univ_of_forall (fun x => by
      by_contra hn
      have : x ∈ univ \ A := mem_sdiff.mpr ⟨mem_univ _,hn⟩
      simp [he] at this))
  obtain ⟨x,hx,mx⟩ := exists_max_image (univ \ A) (fun i => (oldN G A i).card) ne
  obtain ⟨S,hs,out,d,mem,hg⟩ := grow G hm hd
    (fun i hi => mx i (mem_sdiff.mpr ⟨mem_univ _,hi⟩))
    ⟨x,(mem_sdiff.mp hx).2,rfl⟩ L size stop good
  exact (stuck S hs out d mem hg).elim

/-- In particular every finite simple graph of maximum degree at most eight
has a proper vertex colouring with twenty colours and no two-coloured cycle. -/
theorem acyclic_twenty (hd : ∀ x, G.degree x ≤ 8) :
    ∃ c : V → Fin 20, Acyclic G univ c := by
  obtain ⟨c,_,h⟩ := acyclic_list_even G (m := 4) (by decide)
    (fun x => by have := hd x; omega) (fun _ => (univ : Finset (Fin 20))) (by simp)
  exact ⟨c,h⟩

#print axioms acyclic_list_even
#print axioms acyclic_twenty
end D30S2Even
