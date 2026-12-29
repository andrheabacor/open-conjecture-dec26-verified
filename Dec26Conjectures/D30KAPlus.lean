import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Prod

/-!
# The exact value of f(n,3,5) for all n ≥ 31
Yin–Wu, Problem 1, Discrete Applied Mathematics 387 (2026), 129–136.
See theorem yin_wu_three_five. This file is self-contained.

When 2δ ≥ n+3, two neighbourhood counts force a five-vertex wheel
through a prescribed edge. A cut count allows every 3-connected set
of size at least five to grow by single vertices.

When 2δ is n+1 or n+2, the absence of wheels forces a partition
into two sets inducing graphs of maximum degree one. In the residue
classes in half_orders, one part would need a perfect matching on
an odd number of vertices. If growth stalls around n/2, take five
vertices with few neighbours outside and a suitable subset of the
other side containing all those neighbours. Both pieces are dense,
and a crossing edge survives every two deletions.

For lower bounds take complete bipartite graphs with internal perfect
matchings on both sides and delete up to three vertices. The obstruction
is the familiar one from the extremal problem for five-vertex wheels.
-/
namespace D30KAPlus
open Finset
variable {V : Type*} [DecidableEq V]

/-- At least four vertices, connected after deleting any at most two vertices.
A nonempty set closed under the surviving edges must contain all survivors. -/
def Robust (G : SimpleGraph V) (S : Finset V) : Prop :=
  4 ≤ S.card ∧ ∀ D : Finset V, D.card ≤ 2 → ∀ A ⊆ S \ D, A.Nonempty →
    (∀ a ∈ A, ∀ b ∈ S \ D, G.Adj a b → b ∈ A) → A = S \ D

variable {G : SimpleGraph V}

lemma survive {T D : Finset V} (ht : 3 ≤ T.card) (hd : D.card ≤ 2) :
    ∃ x ∈ T, x ∉ D := by
  by_contra! h
  have := card_le_card (show T ⊆ D from fun _ hx => h _ hx)
  omega

lemma add_one {S : Finset V} (hs : Robust G S) {x : V} (hx : x ∉ S)
    {T : Finset V} (ht : T ⊆ S) (ha : ∀ y ∈ T, G.Adj x y) (hc : 3 ≤ T.card) :
    Robust G (insert x S) := by
  refine ⟨hs.1.trans (card_le_card (subset_insert _ _)), ?_⟩
  intro D hd A hA hn hcl
  obtain ⟨y, hy, hyd⟩ := survive hc hd
  have hsub : S \ D ⊆ insert x S \ D :=
    fun z hz => mem_sdiff.mpr ⟨mem_insert_of_mem (mem_sdiff.mp hz).1, (mem_sdiff.mp hz).2⟩
  have hy' := mem_sdiff.mpr ⟨ht hy,hyd⟩
  have hh : (A ∩ (S \ D)).Nonempty := by
    obtain ⟨z,hz⟩ := hn
    obtain ⟨hzs,hzd⟩ := mem_sdiff.mp (hA hz)
    rcases mem_insert.mp hzs with rfl | hz'
    · exact ⟨y,mem_inter.mpr ⟨hcl _ hz y (hsub hy') (ha _ hy),hy'⟩⟩
    · exact ⟨z,mem_inter.mpr ⟨hz,mem_sdiff.mpr ⟨hz',hzd⟩⟩⟩
  have hi := hs.2 D hd _ inter_subset_right hh (fun a h b hb hab =>
    mem_inter.mpr ⟨hcl _ (mem_inter.mp h).1 _ (hsub hb) hab,hb⟩)
  have hu : S \ D ⊆ A := inter_eq_right.mp hi
  refine subset_antisymm hA fun z hz => ?_
  obtain ⟨hzs,hzd⟩ := mem_sdiff.mp hz
  rcases mem_insert.mp hzs with rfl | hz'
  · exact hcl y (hu hy') _ hz (ha _ hy).symm
  · exact hu (mem_sdiff.mpr ⟨hz',hzd⟩)

variable [Fintype V] [DecidableRel G.Adj]

/-- Neighbours of a vertex in the entire graph. -/
def nb (G : SimpleGraph V) [DecidableRel G.Adj] (a : V) := univ.filter (G.Adj a)

omit [DecidableEq V] in
@[simp] lemma mnb {a b : V} : b ∈ nb G a ↔ G.Adj a b := by simp [nb]

lemma vol (A B : Finset V) :
    A.card + B.card ≤ Fintype.card V + (A ∩ B).card := by
  have := card_union_add_card_inter A B
  have := card_le_univ (A ∪ B)
  omega

lemma count (A B : Finset V) (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∑ x ∈ A, (B ∩ nb G x).card = ∑ y ∈ B, (A ∩ nb G y).card := by
  simp only [nb, inter_filter, inter_univ, card_filter]
  rw [sum_comm]
  exact sum_congr rfl fun y _ => sum_congr rfl fun x _ => if_congr (G.adj_comm _ _) rfl rfl

lemma extend {d : ℕ} (hn : Fintype.card V + 3 ≤ 2*d)
    (hdeg : ∀ x, d ≤ (nb G x).card) {S : Finset V} (hs : 5 ≤ S.card)
    (hl : S.card < Fintype.card V) :
    ∃ x ∉ S, 3 ≤ (S ∩ nb G x).card := by
  by_contra! h
  let T := univ \ S
  have ct : T.card + S.card = Fintype.card V := by
    simp [T,card_sdiff_of_subset, Nat.sub_add_cancel (card_le_univ S)]
  have upper : ∀ x ∈ T, (S ∩ nb G x).card ≤ 2 :=
    fun x hx => Nat.le_of_lt_succ (h x (mem_sdiff.mp hx).2)
  have cv (x : V) : (S ∩ nb G x).card + (T ∩ nb G x).card = (nb G x).card := by
    rw [← card_union_of_disjoint (disjoint_left.mpr (by
      intro z hz hz'
      exact (mem_sdiff.mp (mem_inter.mp hz').1).2 (mem_inter.mp hz).1)), ← union_inter_distrib_right]
    simp [T]
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < T.card by omega)
  have htx := upper x hx
  have hxx := cv x
  have hdx := hdeg x
  have hle : (T ∩ nb G x).card < T.card :=
    card_lt_card ⟨inter_subset_left, fun h' => (mnb.mp (mem_inter.mp (h' hx)).2).ne rfl⟩
  have hsd : S.card + 2 ≤ d := by omega
  have lo : S.card * (d+1-S.card) ≤ ∑ z ∈ S, (T ∩ nb G z).card := by
    rw [← smul_eq_mul]
    refine card_nsmul_le_sum _ _ _ fun z hz => ?_
    have hz' : (S ∩ nb G z).card < S.card :=
      card_lt_card ⟨inter_subset_left,fun h' => (mnb.mp (mem_inter.mp (h' hz)).2).ne rfl⟩
    have := cv z
    have := hdeg z
    omega
  rw [count] at lo
  have hi := lo.trans (sum_le_sum upper)
  simp only [sum_const, smul_eq_mul] at hi
  have hw := Nat.mul_le_mul_left (S.card-5) hsd
  have hq : d+1-S.card + S.card = d+1 := by omega
  have hr : S.card - 5 + 5 = S.card := by omega
  nlinarith [congrArg (fun w => w * S.card) hq, congrArg (fun w => w * d) hr,
    congrArg (fun w => w * (S.card+2)) hr]

omit [Fintype V] [DecidableRel G.Adj] in
lemma wheel {a b x y z : V} (ab : G.Adj a b) (ax : G.Adj a x) (ay : G.Adj a y)
    (az : G.Adj a z) (by' : G.Adj b y) (bz : G.Adj b z) (xy : G.Adj x y)
    (xz : G.Adj x z) (bx : b ≠ x) (yz : y ≠ z) :
    ∃ S : Finset V, Robust G S ∧ S.card = 5 ∧ a ∈ S ∧ b ∈ S := by
  let P : Finset V := {b,x}
  let Q : Finset V := {y,z}
  let S := insert a (P ∪ Q)
  have cp : P.card = 2 := by simp [P,bx]
  have cq : Q.card = 2 := by simp [Q,yz]
  have cross : ∀ p ∈ P, ∀ q ∈ Q, G.Adj p q := by
    simp only [P,Q,mem_insert,mem_singleton]
    rintro _ (rfl|rfl) _ (rfl|rfl) <;> assumption
  have ha : ∀ v ∈ P ∪ Q, G.Adj a v := by
    simp only [P,Q,mem_union,mem_insert,mem_singleton]
    rintro _ ((rfl|rfl)|(rfl|rfl)) <;> assumption
  have hna : a ∉ P ∪ Q := fun h => (ha _ h).ne rfl
  have dis : Disjoint P Q := disjoint_left.mpr fun p hp hq => (cross p hp p hq).ne rfl
  have cs : S.card = 5 := by
    rw [show S = insert a (P ∪ Q) from rfl, card_insert_of_notMem hna,
      card_union_of_disjoint dis,cp,cq]
  refine ⟨S,⟨by omega,?_⟩,cs,mem_insert_self _ _,mem_insert_of_mem (mem_union_left _ (by simp [P]))⟩
  intro D hd A hA hn hcl
  obtain ⟨u,hu⟩ := hn
  refine subset_antisymm hA fun v hv => ?_
  have hu' := (mem_sdiff.mp (hA hu)).1
  have hv' := (mem_sdiff.mp hv).1
  by_cases he : u = v
  · exact he ▸ hu
  by_cases had : G.Adj u v
  · exact hcl u hu v hv had
  have mid : ∀ R : Finset V, R ⊆ S → 3 ≤ R.card →
      (∀ w ∈ R, G.Adj u w ∧ G.Adj v w) → v ∈ A := by
    intro R hR h3 hj
    obtain ⟨w,hw,hwD⟩ := survive h3 hd
    exact hcl w (hcl _ hu w (mem_sdiff.mpr ⟨hR hw,hwD⟩) (hj _ hw).1) _ hv (hj _ hw).2.symm
  rcases mem_insert.mp hu' with rfl | hu0
  · exact (had (ha _ ((mem_insert.mp hv').resolve_left (Ne.symm he)))).elim
  rcases mem_insert.mp hv' with rfl | hv0
  · exact (had (ha _ hu0).symm).elim
  have hau := ha _ hu0
  have hav := ha _ hv0
  rcases mem_union.mp hu0 with hp|hq <;> rcases mem_union.mp hv0 with hp'|hq'
  · apply mid (insert a Q) (insert_subset_insert a subset_union_right)
    · rw [card_insert_of_notMem (fun h => hna (mem_union_right _ h)), cq]
    intro w hw
    rcases mem_insert.mp hw with rfl | hw
    · exact ⟨hau.symm,hav.symm⟩
    exact ⟨cross _ hp _ hw,cross _ hp' _ hw⟩
  · exact (had (cross _ hp _ hq')).elim
  · exact (had (cross _ hp' _ hq).symm).elim
  · apply mid (insert a P) (insert_subset_insert a subset_union_left)
    · rw [card_insert_of_notMem (fun h => hna (mem_union_left _ h)), cp]
    intro w hw
    rcases mem_insert.mp hw with rfl | hw
    · exact ⟨hau.symm,hav.symm⟩
    exact ⟨(cross _ hw _ hq).symm,(cross _ hw _ hq').symm⟩

lemma scarce {a b x : V} (bad : ¬ ∃ S : Finset V, Robust G S ∧ S.card = 5 ∧ a ∈ S ∧ b ∈ S)
    (ab : G.Adj a b) (ax : G.Adj a x) (bx : b ≠ x) :
    ((nb G a ∩ nb G b) ∩ nb G x).card ≤ 1 := by
  by_contra! h
  obtain ⟨y,hy,z,hz,yz⟩ := one_lt_card.mp h
  simp only [mem_inter,mnb] at hy hz
  exact bad (wheel ab ax hy.1.1 hz.1.1 hy.1.2 hz.1.2 hy.2 hz.2 bx yz)

lemma seed {d : ℕ} (hn : Fintype.card V + 3 ≤ 2*d)
    (hdeg : ∀ x, d ≤ (nb G x).card) {a b : V} (ab : G.Adj a b) :
    ∃ S : Finset V, Robust G S ∧ S.card = 5 ∧ a ∈ S ∧ b ∈ S := by
  by_contra bad
  have da := hdeg a
  have hb := mnb.mpr ab
  have bad' : ¬ ∃ S : Finset V, Robust G S ∧ S.card = 5 ∧ b ∈ S ∧ a ∈ S :=
    fun ⟨S,hs,hc,hb',ha⟩ => bad ⟨S,hs,hc,ha,hb'⟩
  let C := nb G a ∩ nb G b
  let U := nb G a ∪ nb G b
  have db := hdeg b
  have hsum : U.card + C.card = (nb G a).card + (nb G b).card :=
    card_union_add_card_inter _ _
  have hu := card_le_univ U
  have hc : 3 ≤ C.card := by omega
  let L := (nb G a).erase b
  have cl : L.card + 1 = (nb G a).card := card_erase_add_one hb
  have h1 : (C.card * ((nb G a).card + d - Fintype.card V - 1)) ≤ L.card := by
    calc
      _ ≤ ∑ y ∈ C, (L ∩ nb G y).card := by
        rw [← smul_eq_mul]
        refine card_nsmul_le_sum _ _ _ fun y _ => ?_
        have := vol L (nb G y)
        have := hdeg y
        omega
      _ = ∑ x ∈ L, (C ∩ nb G x).card := count _ _ _
      _ ≤ ∑ _x ∈ L, 1 := by
        refine sum_le_sum fun x hx => ?_
        exact scarce bad ab (mnb.mp (mem_erase.mp hx).2) (mem_erase.mp hx).1.symm
      _ = _ := by simp
  have ct : 2*C.card < d := by
    have h2 := Nat.mul_le_mul_left C.card
      (show (nb G a).card + 2 - d ≤ (nb G a).card + d - Fintype.card V - 1 by omega)
    have hx : (nb G a).card + 2 - d + d = (nb G a).card + 2 := by omega
    have h4 := Nat.mul_le_mul_right ((nb G a).card - d) (show 1 ≤ C.card by omega)
    rw [one_mul] at h4
    have h5 : (nb G a).card + 2 - d = (nb G a).card - d + 2 := by omega
    rw [h5, Nat.mul_add] at h2
    omega
  obtain ⟨R,hR,cr⟩ := exists_subset_card_eq hc
  let B : Finset V := {a,b}
  let W := U \ B
  have cw : W.card + 2 = U.card := by
    have hB : B ⊆ U := by
      intro v hv
      rcases mem_insert.mp hv with rfl | hv
      · exact mem_union_right _ (mnb.mpr ab.symm)
      rw [mem_singleton] at hv
      exact mem_union_left _ (mnb.mpr (hv.symm ▸ ab))
    have cb : B.card = 2 := by simp [B,ab.ne]
    simpa [W,cb] using card_sdiff_add_card_eq_card hB
  have h3 : R.card * (W.card + d - Fintype.card V) ≤ W.card := by
    calc
      _ ≤ ∑ y ∈ R, (W ∩ nb G y).card := by
        rw [← smul_eq_mul]
        refine card_nsmul_le_sum _ _ _ fun y _ => ?_
        have := vol W (nb G y)
        have := hdeg y
        omega
      _ = ∑ x ∈ W, (R ∩ nb G x).card := count _ _ _
      _ ≤ ∑ _x ∈ W, 1 := by
        refine sum_le_sum fun x hx => ?_
        obtain ⟨hxu,hxb⟩ := mem_sdiff.mp hx
        simp only [B,mem_insert,mem_singleton,not_or] at hxb
        refine (card_le_card (show R ∩ nb G x ⊆ C ∩ nb G x from fun z hz => mem_inter.mpr ⟨hR (mem_inter.mp hz).1, (mem_inter.mp hz).2⟩)).trans ?_
        rcases mem_union.mp hxu with h|h
        · exact scarce bad ab (mnb.mp h) (Ne.symm hxb.2)
        · unfold C
          rw [inter_comm (nb G a)]
          exact scarce bad' ab.symm (mnb.mp h) (Ne.symm hxb.1)
      _ = _ := by simp
  rw [cr] at h3
  omega

/-- A nested chain from S to the full vertex set, with every intermediate
order realised by a 3-connected induced subgraph. The index is the order. -/
def Chain (G : SimpleGraph V) (S : Finset V) : Prop :=
  ∃ f : ℕ → Finset V, f S.card = S ∧ f (Fintype.card V) = univ ∧
    (∀ i, S.card ≤ i → i ≤ Fintype.card V → Robust G (f i) ∧ (f i).card = i) ∧
    ∀ i, S.card ≤ i → i < Fintype.card V → f i ⊆ f (i+1)

/-- Every 3-connected set of at least five vertices can be extended
one vertex at a time, preserving 3-connectivity until the entire graph is covered. -/
theorem grow {d : ℕ} (hn : Fintype.card V + 3 ≤ 2*d)
    (hdeg : ∀ x, d ≤ (nb G x).card) (S : Finset V) (hs : Robust G S)
    (hc : 5 ≤ S.card) : Chain G S := by
  by_cases he : S.card = Fintype.card V
  · have hu : S = univ := eq_of_subset_of_card_le (subset_univ _) (by rw [card_univ,he])
    refine ⟨fun _ => S,rfl,hu,fun i hi hi' => ⟨hs,show S.card = i by omega⟩,fun _ _ _ => Subset.rfl⟩
  have hl := lt_of_le_of_ne (card_le_univ S) he
  obtain ⟨x,hx,h3⟩ := extend hn hdeg hc hl
  have ht := add_one hs hx inter_subset_left (fun _ hy => (mnb.mp (mem_inter.mp hy).2)) h3
  have ct := card_insert_of_notMem hx
  obtain ⟨f,h0,hend,hall,hstep⟩ := grow hn hdeg (insert x S) ht (by omega)
  refine ⟨fun i => if i = S.card then S else f i, by simp, ?_, ?_, ?_⟩
  · simpa only [ite_eq_right (Ne.symm he)] using hend
  · intro i h1 h2
    dsimp only
    split
    · exact ⟨hs,by omega⟩
    · exact hall i (by omega) h2
  · intro i h1 h2
    dsimp only
    rw [ite_eq_right (show i+1 ≠ S.card by omega)]
    split
    · rw [show i+1 = (insert x S).card by omega,h0]
      exact subset_insert _ _
    · exact hstep i (by omega) h2
termination_by Fintype.card V - S.card
decreasing_by omega

/-- Every specified edge is contained in a 3-connected set of size five
from which a single nested chain realises all orders from five to n. -/
theorem edge_chain {d : ℕ} (hn : Fintype.card V + 3 ≤ 2*d)
    (hdeg : ∀ x, d ≤ (nb G x).card) {a b : V} (ab : G.Adj a b) :
    ∃ S : Finset V, Robust G S ∧ S.card = 5 ∧ a ∈ S ∧ b ∈ S ∧ Chain G S := by
  obtain ⟨S,hs,cs,ha,hb⟩ := seed hn hdeg ab
  exact ⟨S,hs,cs,ha,hb,grow hn hdeg S hs (by omega)⟩

/-- Uniform upper bound for Yin and Wu's f(n,3,5). -/
theorem all_orders {d : ℕ} (hn : Fintype.card V + 3 ≤ 2*d)
    (hdeg : ∀ x, d ≤ (nb G x).card) (l : ℕ) (hl : 5 ≤ l) (hnl : l ≤ Fintype.card V) :
    ∃ S : Finset V, Robust G S ∧ S.card = l := by
  obtain ⟨a⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card V by omega)
  have := hdeg a
  obtain ⟨b,hb⟩ := card_pos.mp (show 0 < (nb G a).card by omega)
  obtain ⟨S,_,cs,_,_,f,_,_,hf,_⟩ := edge_chain hn hdeg (mnb.mp hb)
  exact ⟨f l,hf l (by omega) hnl⟩


/-- The number of non-neighbours of x in a specified vertex set, counting x
itself if present. -/
def misses (G : SimpleGraph V) [DecidableRel G.Adj] (A : Finset V) (x : V) :=
  (A \ nb G x).card

lemma gaps (A : Finset V) (x : V) :
    misses G A x + (A ∩ nb G x).card = A.card := by
  unfold misses
  rw [← card_union_of_disjoint (disjoint_left.mpr (by
    intro z hz hz'
    exact (mem_sdiff.mp hz).2 (mem_inter.mp hz').2))]
  congr 1
  ext z
  simp only [mem_union,mem_sdiff,mem_inter]
  tauto

lemma gaps_le (A : Finset V) (x : V) :
    (nb G x).card ≤ Fintype.card V - misses G A x := by
  have := vol A (nb G x)
  have := gaps (G := G) A x
  omega

lemma bound_common_neighbours (bad : ¬ ∃ S : Finset V, Robust G S ∧ S.card = 5)
    (A : Finset V) {x y z : V} (xy : G.Adj x y) (xz : G.Adj x z) (yz : y ≠ z) :
    (A ∩ nb G x).card ≤ misses G A y + misses G A z + 1 := by
  have sub : A ∩ nb G x ⊆ ((A \ nb G y) ∪ (A \ nb G z)) ∪
      ((nb G x ∩ nb G y) ∩ nb G z) := by
    intro u hu
    simp only [mem_inter,mem_union,mem_sdiff] at hu ⊢
    tauto
  have h := (card_le_card sub).trans (card_union_le _ _)
  have := card_union_le (A \ nb G y) (A \ nb G z)
  have := scarce (fun ⟨S,h1,h2,_,_⟩ => bad ⟨S,h1,h2⟩) xy xz yz
  unfold misses
  omega

lemma bigpair {d : ℕ} (hd : 14 ≤ d) (hn : Fintype.card V + 1 ≤ 2*d)
    (hdeg : ∀ x, d ≤ (nb G x).card) (hne : 0 < Fintype.card V)
    (bad : ¬ ∃ S : Finset V, Robust G S ∧ S.card = 5) :
    ∃ C : Finset V, d ≤ C.card + 2 ∧
      ∀ x ∈ C, (C ∩ nb G x).card ≤ 1 := by
  have pair : ∃ a b, G.Adj a b ∧ 5 ≤ (nb G a ∩ nb G b).card := by
    by_contra! no
    obtain ⟨a⟩ := Fintype.card_pos_iff.mp hne
    have da := hdeg a
    obtain ⟨b,hb⟩ := card_pos.mp (show 0 < (nb G a).card by omega)
    have db := hdeg b
    have := vol (nb G a) (nb G b)
    obtain ⟨c,hc⟩ := card_pos.mp (show 0 < (nb G a ∩ nb G b).card by omega)
    have dc := hdeg c
    have hab := no a b (mnb.mp hb)
    have hac := no a c (mnb.mp (mem_inter.mp hc).1)
    have hbc := no b c (mnb.mp (mem_inter.mp hc).2)
    have h := vol (nb G a ∪ nb G b) (nb G c)
    rw [union_inter_distrib_right] at h
    have := card_union_le (nb G a ∩ nb G c) (nb G b ∩ nb G c)
    have := card_union_add_card_inter (nb G a) (nb G b)
    omega
  obtain ⟨a,b,ab,hc⟩ := pair
  let C := nb G a ∩ nb G b
  let U := nb G a ∪ nb G b
  let B : Finset V := {a,b}
  let W := U \ B
  have cw : W.card + 2 = U.card := by
    have hB : B ⊆ U := by
      intro v hv
      rcases mem_insert.mp hv with rfl | hv
      · exact mem_union_right _ (mnb.mpr ab.symm)
      rw [mem_singleton] at hv
      exact mem_union_left _ (mnb.mpr (hv.symm ▸ ab))
    have cb : B.card = 2 := by simp [B,ab.ne]
    simpa [W,cb] using card_sdiff_add_card_eq_card hB
  have hs (x : V) (hxu : x ∈ U) (hxa : x ≠ a) (hxb : x ≠ b) :
      (C ∩ nb G x).card ≤ 1 := by
    rcases mem_union.mp hxu with h|h
    · exact scarce (fun ⟨S,h1,h2,_,_⟩ => bad ⟨S,h1,h2⟩) ab (mnb.mp h) hxb.symm
    · unfold C
      rw [inter_comm (nb G a)]
      exact scarce (fun ⟨S,h1,h2,_,_⟩ => bad ⟨S,h1,h2⟩) ab.symm (mnb.mp h) hxa.symm
  refine ⟨C,?_, fun x hx => hs x (mem_union_left _ (mem_inter.mp hx).1)
    (mnb.mp (mem_inter.mp hx).1).ne.symm (mnb.mp (mem_inter.mp hx).2).ne.symm⟩
  have h3 : C.card * (W.card + d - Fintype.card V) ≤ W.card := by
    calc
      _ ≤ ∑ y ∈ C, (W ∩ nb G y).card := by
        rw [← smul_eq_mul]
        refine card_nsmul_le_sum _ _ _ fun y _ => ?_
        have := vol W (nb G y)
        have := hdeg y
        omega
      _ = ∑ x ∈ W, (C ∩ nb G x).card := count _ _ _
      _ ≤ ∑ _x ∈ W, 1 := by
        refine sum_le_sum fun x hx => ?_
        obtain ⟨hxu,hxb⟩ := mem_sdiff.mp hx
        simp only [B,mem_insert,mem_singleton,not_or] at hxb
        exact hs x hxu hxb.1 hxb.2
      _ = _ := by simp
  have hsum : U.card + C.card = (nb G a).card + (nb G b).card :=
    card_union_add_card_inter _ _
  have da := hdeg a
  have db := hdeg b
  change 5 ≤ C.card at hc
  by_contra! h
  let k := W.card + d - Fintype.card V
  have hk : 2 ≤ k := by unfold k; omega
  have hkd : d ≤ k + C.card + 1 := by unfold k; omega
  have hkw : W.card + 1 ≤ k + d := by unfold k; omega
  change C.card * k ≤ W.card at h3
  nlinarith

lemma matching_even (G : SimpleGraph V) [DecidableRel G.Adj] (A : Finset V)
    (h : ∀ x ∈ A, (A ∩ nb G x).card = 1) : ∃ j : ℕ, A.card = 2*j := by
  by_cases he : A = ∅
  · exact ⟨0,by simp [he]⟩
  obtain ⟨x,hx⟩ := ne_empty_iff_nonempty.mp he
  obtain ⟨y,hy⟩ := card_eq_one.mp (h x hx)
  have hy' : y ∈ A ∩ nb G x := by rw [hy]; simp
  have hya := (mem_inter.mp hy').1
  have hxy := mnb.mp (mem_inter.mp hy').2
  have hxx : A ∩ nb G y = {x} := by
    obtain ⟨w,hw⟩ := card_eq_one.mp (h y hya)
    have hw' : x ∈ A ∩ nb G y := mem_inter.mpr ⟨hx,mnb.mpr hxy.symm⟩
    rw [hw,mem_singleton] at hw'
    rw [hw,hw']
  let B := (A.erase x).erase y
  have cb : B.card + 2 = A.card := by
    have := card_erase_add_one hx
    have := card_erase_add_one (mem_erase.mpr ⟨hxy.ne.symm,hya⟩ : y ∈ A.erase x)
    unfold B
    omega
  have hh (z : V) (hz : z ∈ B) : (B ∩ nb G z).card = 1 := by
    obtain ⟨hzy,hzx,hzA⟩ : z ≠ y ∧ z ≠ x ∧ z ∈ A := by simpa only [B,mem_erase] using hz
    have eq : B ∩ nb G z = A ∩ nb G z := by
      ext u
      simp only [B,mem_inter,mem_erase,mnb]
      refine ⟨fun h => ⟨h.1.2.2,h.2⟩,fun ⟨hu,hzu⟩ => ⟨⟨?_,?_,hu⟩,hzu⟩⟩
      · rintro rfl
        apply hzx
        exact mem_singleton.mp (hxx ▸ (mem_inter.mpr ⟨hzA,mnb.mpr hzu.symm⟩ : z ∈ A ∩ nb G u))
      · rintro rfl
        apply hzy
        exact mem_singleton.mp (hy ▸ (mem_inter.mpr ⟨hzA,mnb.mpr hzu.symm⟩ : z ∈ A ∩ nb G u))
    rw [eq,h z hzA]
  obtain ⟨j,hj⟩ := matching_even G B hh
  exact ⟨j+1,by omega⟩
termination_by A.card
decreasing_by unfold B at cb; omega

lemma partition_count (S : Finset V) (x : V) :
    (S ∩ nb G x).card + ((univ \ S) ∩ nb G x).card = (nb G x).card := by
  rw [← card_union_of_disjoint (disjoint_left.mpr (by
    intro z hz hz'
    exact (mem_sdiff.mp (mem_inter.mp hz').1).2 (mem_inter.mp hz).1)), ← union_inter_distrib_right]
  simp

lemma part_bound {d : ℕ} (hdeg : ∀ x, d ≤ (nb G x).card) (S : Finset V)
    (hs : ∀ x ∈ S, (S ∩ nb G x).card ≤ 1) (hn : d ≤ Fintype.card V) :
    S.card + d ≤ Fintype.card V + 1 ∧
    (S.card + d = Fintype.card V + 1 → ∃ j, S.card = 2*j) := by
  constructor
  · by_cases e : S = ∅
    · rw [e,card_empty]; omega
    obtain ⟨x,hx⟩ := ne_empty_iff_nonempty.mp e
    have := hs x hx
    have := vol S (nb G x)
    have := hdeg x
    omega
  · intro e
    apply matching_even G
    intro x hx
    have := hs x hx
    have := vol S (nb G x)
    have := hdeg x
    omega

lemma half_seed {d : ℕ} (hd : 17 ≤ d) (hn : Fintype.card V + 1 ≤ 2*d)
    (hn' : 2*d ≤ Fintype.card V + 2)
    (par : ∀ j : ℕ, Fintype.card V + 1 ≠ d + 2*j)
    (hdeg : ∀ x, d ≤ (nb G x).card) :
    ∃ S : Finset V, Robust G S ∧ S.card = 5 := by
  by_contra bad
  obtain ⟨C,hc,hC⟩ := bigpair (by omega : 14 ≤ d) hn hdeg (by omega) bad
  let B := univ \ C
  let L := univ.filter fun x => (C ∩ nb G x).card ≤ 1
  let H := univ \ L
  have cL (x : V) : x ∈ L ↔ (C ∩ nb G x).card ≤ 1 := by simp [L]
  have hnc : d ≤ Fintype.card V := by omega
  have hcu := (part_bound hdeg C hC hnc).1
  have cb : B.card + C.card = Fintype.card V := by
    simpa [B] using card_sdiff_add_card_eq_card (subset_univ C)
  have small (x : V) (hx : x ∈ L) : misses G B x ≤ 2 := by
    have := (cL x).mp hx
    have hp := partition_count (G := G) C x
    have := gaps (G := G) B x
    have := hdeg x
    change (C ∩ nb G x).card + (B ∩ nb G x).card = _ at hp
    omega
  have large (x : V) (hx : x ∈ H) : (B ∩ nb G x).card ≤ 5 := by
    have hh := (mem_sdiff.mp hx).2
    rw [cL,not_le] at hh
    obtain ⟨y,hy,z,hz,yz⟩ := one_lt_card.mp hh
    obtain ⟨hyc,hyx⟩ := mem_inter.mp hy
    obtain ⟨hzc,hzx⟩ := mem_inter.mp hz
    have := bound_common_neighbours bad B (mnb.mp hyx) (mnb.mp hzx) yz
    have := small y ((cL y).mpr (hC _ hyc))
    have := small z ((cL z).mpr (hC _ hzc))
    omega
  have lg (x : V) (hx : x ∈ H) : misses G C x ≤ 5 := by
    have := large x hx
    have hp := partition_count (G := G) C x
    change (C ∩ nb G x).card + (B ∩ nb G x).card = _ at hp
    have := gaps (G := G) C x
    have := hdeg x
    omega
  have ll (x : V) (hx : x ∈ L) : (L ∩ nb G x).card ≤ 1 := by
    by_contra! h
    obtain ⟨y,hy,z,hz,yz⟩ := one_lt_card.mp h
    obtain ⟨hyl,hyx⟩ := mem_inter.mp hy
    obtain ⟨hzl,hzx⟩ := mem_inter.mp hz
    have := bound_common_neighbours bad B (mnb.mp hyx) (mnb.mp hzx) yz
    have := small x hx
    have := small y hyl
    have := small z hzl
    have := gaps (G := G) B x
    omega
  have hh (x : V) (hx : x ∈ H) : (H ∩ nb G x).card ≤ 1 := by
    by_contra! h
    obtain ⟨y,hy,z,hz,yz⟩ := one_lt_card.mp h
    obtain ⟨hyl,hyx⟩ := mem_inter.mp hy
    obtain ⟨hzl,hzx⟩ := mem_inter.mp hz
    have := bound_common_neighbours bad C (mnb.mp hyx) (mnb.mp hzx) yz
    have := lg y hyl
    have := lg z hzl
    have := large x hx
    have hp := partition_count (G := G) C x
    change (C ∩ nb G x).card + (B ∩ nb G x).card = _ at hp
    have := hdeg x
    omega
  have ch : H.card + L.card = Fintype.card V := by
    simpa [H] using card_sdiff_add_card_eq_card (subset_univ L)
  have strict (A : Finset V) (h : ∀ x ∈ A, (A ∩ nb G x).card ≤ 1) :
      A.card + d ≤ Fintype.card V := by
    obtain ⟨h1,h2⟩ := part_bound hdeg A h hnc
    by_contra! h3
    obtain ⟨j,hj⟩ := h2 (by omega)
    exact par j (by omega)
  have := strict H hh
  have := strict L ll
  omega


lemma dense {A : Finset V} (hc : 5 ≤ A.card)
    (h : ∀ x ∈ A, misses G A x ≤ 2) : Robust G A := by
  refine ⟨by omega,?_⟩
  intro D hd B hb hn hcl
  obtain ⟨x,hx⟩ := hn
  have hxA := (mem_sdiff.mp (hb hx)).1
  refine subset_antisymm hb fun y hy => ?_
  have hyA := (mem_sdiff.mp hy).1
  by_cases he : x = y
  · exact he ▸ hx
  by_cases ha : G.Adj x y
  · exact hcl _ hx _ hy ha
  have sub (u v : V) (hu : u ∈ A) (hv : v ∈ A) (hne : u ≠ v)
      (no : ¬ G.Adj u v) : A \ nb G u = {u,v} := by
    have hsub : ({u,v} : Finset V) ⊆ A \ nb G u := by
      intro w hw
      rcases mem_insert.mp hw with rfl | hw
      · exact mem_sdiff.mpr ⟨hu,fun h' => (mnb.mp h').ne rfl⟩
      rw [mem_singleton] at hw
      subst w
      exact mem_sdiff.mpr ⟨hv,fun h' => no (mnb.mp h')⟩
    exact (eq_of_subset_of_card_le hsub (by simpa [hne] using
      (show (A \ nb G u).card ≤ 2 from h _ hu))).symm
  have hs : (D ∪ {x,y}).card < A.card := by
    have := card_union_le D {x,y}
    have hxy : ({x,y} : Finset V).card = 2 := by simp [he]
    omega
  obtain ⟨z,hz,hz'⟩ := exists_mem_notMem_of_card_lt_card hs
  rw [mem_union,not_or] at hz'
  have hxz : G.Adj x z := by
    by_contra h'
    exact hz'.2 ((sub x y hxA hyA he ha) ▸ (mem_sdiff.mpr ⟨hz,mt mnb.mp h'⟩ : z ∈ A \ nb G x))
  have hyz : G.Adj y z := by
    by_contra h'
    have eq := sub y x hyA hxA (Ne.symm he) (fun h'' => ha h''.symm)
    rw [pair_comm] at eq
    exact hz'.2 (eq ▸ (mem_sdiff.mpr ⟨hz,mt mnb.mp h'⟩ : z ∈ A \ nb G y))
  exact hcl _ (hcl _ hx _ (mem_sdiff.mpr ⟨hz,hz'.1⟩) hxz) _ hy hyz.symm

omit [Fintype V] [DecidableRel G.Adj] in
lemma glue {A B : Finset V} (ha : Robust G A) (hb : Robust G B)
    (hc : ∀ D : Finset V, D.card ≤ 2 →
      ∃ x ∈ A \ D, ∃ y ∈ B \ D, G.Adj x y) : Robust G (A ∪ B) := by
  refine ⟨ha.1.trans (card_le_card subset_union_left),?_⟩
  intro D hd L hl hn hcl
  have key (T : Finset V) (ht : Robust G T) (hs : T ⊆ A ∪ B)
      {u : V} (hu : u ∈ L) (hut : u ∈ T \ D) : T \ D ⊆ L := by
    apply inter_eq_right.mp
    exact ht.2 D hd (L ∩ (T \ D)) inter_subset_right ⟨u,mem_inter.mpr ⟨hu,hut⟩⟩
      (fun x hx y hy he => mem_inter.mpr ⟨hcl _ (mem_inter.mp hx).1 _
        (mem_sdiff.mpr ⟨hs (mem_sdiff.mp hy).1,(mem_sdiff.mp hy).2⟩) he,hy⟩)
  obtain ⟨x,hx,y,hy,he⟩ := hc D hd
  obtain ⟨z,hz⟩ := hn
  have hz' := hl hz
  rw [union_sdiff_distrib] at hz'
  refine subset_antisymm hl ?_
  rw [union_sdiff_distrib]
  rcases mem_union.mp hz' with hza|hzb
  · have hA := key A ha subset_union_left hz hza
    have hyL := hcl _ (hA hx) y (by rw [union_sdiff_distrib]; exact mem_union_right _ hy) he
    exact union_subset hA (key B hb subset_union_right hyL hy)
  · have hB := key B hb subset_union_right hz hzb
    have hxL := hcl _ (hB hy) x (by rw [union_sdiff_distrib]; exact mem_union_left _ hx) he.symm
    exact union_subset (key A ha subset_union_left hxL hx) hB

lemma bridge {A B : Finset V} (h : Disjoint A B) (ha : A.card = 5)
    (hb : ∀ x ∈ A, (B ∩ nb G x).Nonempty)
    (hc : ∀ y ∈ B, (A ∩ nb G y).card ≤ 2) (D : Finset V) (hd : D.card ≤ 2) :
    ∃ x ∈ A \ D, ∃ y ∈ B \ D, G.Adj x y := by
  let E := D ∩ B
  let F := D \ B
  have hef : F.card + E.card = D.card := by
    rw [show F = D \ B from rfl, show E = D ∩ B from rfl]
    rw [← card_union_of_disjoint (disjoint_left.mpr (by
      intro z hz hz'
      exact (mem_sdiff.mp hz).2 (mem_inter.mp hz').2))]
    congr 1
    ext x
    simp only [mem_union,mem_sdiff,mem_inter]
    tauto
  let R := E.biUnion (fun y => A ∩ nb G y)
  have hr : R.card ≤ E.card*2 :=
    card_biUnion_le_card_mul _ _ _ fun y hy => hc y (mem_inter.mp hy).2
  obtain ⟨x,hx,hx'⟩ := exists_mem_notMem_of_card_lt_card
    (show (R ∪ F).card < A.card by have := card_union_le R F; omega)
  rw [mem_union,not_or] at hx'
  obtain ⟨y,hy⟩ := hb x hx
  obtain ⟨hyB,he⟩ := mem_inter.mp hy
  have hxy := mnb.mp he
  have hxD : x ∉ D := fun hD =>
    hx'.2 (mem_sdiff.mpr ⟨hD,fun hB => disjoint_left.mp h hx hB⟩)
  have hyD : y ∉ D := fun hD => hx'.1
    (mem_biUnion.mpr ⟨y,mem_inter.mpr ⟨hD,hyB⟩,mem_inter.mpr ⟨hx,mnb.mpr hxy.symm⟩⟩)
  exact ⟨x,mem_sdiff.mpr ⟨hx,hxD⟩,y,mem_sdiff.mpr ⟨hyB,hyD⟩,hxy⟩


lemma step_half {d : ℕ} (hd : 17 ≤ d) (hn : Fintype.card V + 1 ≤ 2*d)
    (hn' : 2*d ≤ Fintype.card V + 2) (hdeg : ∀ x, d ≤ (nb G x).card)
    (S : Finset V) (hs : Robust G S) (cs : 5 ≤ S.card) (hl : S.card < Fintype.card V) :
    ∃ Z : Finset V, Robust G Z ∧ Z.card = S.card + 1 := by
  by_cases h : ∃ x ∉ S, 3 ≤ (S ∩ nb G x).card
  · obtain ⟨x,hx,h3⟩ := h
    exact ⟨_,add_one hs hx inter_subset_left (fun _ hy => mnb.mp (mem_inter.mp hy).2) h3,
      card_insert_of_notMem hx⟩
  push Not at h
  let T := univ \ S
  have ct : T.card + S.card = Fintype.card V := by
    simpa [T] using card_sdiff_add_card_eq_card (subset_univ S)
  have pc (x : V) : (S ∩ nb G x).card + (T ∩ nb G x).card = (nb G x).card :=
    partition_count _ _
  have ht (x : V) (hx : x ∈ T) : (S ∩ nb G x).card ≤ 2 :=
    Nat.le_of_lt_succ (h x (mem_sdiff.mp hx).2)
  have strict (U : Finset V) (x : V) (hx : x ∈ U) : (U ∩ nb G x).card < U.card :=
    card_lt_card ⟨inter_subset_left,fun h' => (mnb.mp (mem_inter.mp (h' hx)).2).ne rfl⟩
  have st : S.card ≤ d := by
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < T.card by omega)
    have := ht x hx
    have := strict T x hx
    have := hdeg x
    have := pc x
    omega
  have total : ∑ x ∈ S, (T ∩ nb G x).card ≤ T.card*2 := by
    rw [count]
    simpa using sum_le_sum ht
  have low (x : V) (hx : x ∈ S) : d+1-S.card ≤ (T ∩ nb G x).card := by
    have := strict S x hx
    have := pc x
    have := hdeg x
    omega
  have ss : d ≤ S.card+1 := by
    have lo : S.card * (d+1-S.card) ≤ T.card*2 := by
      rw [← smul_eq_mul]
      exact (card_nsmul_le_sum _ _ _ low).trans total
    by_contra! h'
    have hw := Nat.mul_le_mul_left (S.card-5) (show S.card+2 ≤ d by omega)
    have hq : d+1-S.card + S.card = d+1 := by omega
    have hr : S.card - 5 + 5 = S.card := by omega
    nlinarith [congrArg (fun w => w * S.card) hq, congrArg (fun w => w * d) hr,
      congrArg (fun w => w * (S.card+2)) hr]
  let L := S.filter fun x => (T ∩ nb G x).card ≤ 2
  have cl : 5 ≤ L.card := by
    have lo : (S \ L).card * 3 ≤ T.card*2 := by
      refine le_trans ?_ total
      refine le_trans ?_ (sum_le_sum_of_subset (show S \ L ⊆ S from sdiff_subset))
      rw [← smul_eq_mul]
      refine card_nsmul_le_sum _ _ _ fun x hx => ?_
      obtain ⟨hx,hx'⟩ := mem_sdiff.mp hx
      have : ¬ (T ∩ nb G x).card ≤ 2 := fun h' => hx' (mem_filter.mpr ⟨hx,h'⟩)
      omega
    have := card_sdiff_add_card_eq_card (show L ⊆ S from filter_subset _ _)
    omega
  obtain ⟨A,hA,ca⟩ := exists_subset_card_eq cl
  have has : A ⊆ S := hA.trans (filter_subset _ _)
  have hat (x : V) (hx : x ∈ A) : (T ∩ nb G x).card ≤ 2 := (mem_filter.mp (hA hx)).2
  let R := A.biUnion fun x => T ∩ nb G x
  have hr : R.card ≤ A.card*2 := card_biUnion_le_card_mul _ _ _ hat
  have hrt : R ⊆ T := by
    intro y hy
    obtain ⟨_,_,h'⟩ := mem_biUnion.mp hy
    exact (mem_inter.mp h').1
  obtain ⟨B,hrb,hbt,cb⟩ := exists_subsuperset_card_eq hrt
    (show R.card ≤ S.card-4 by omega) (by omega)
  have dis : Disjoint A B :=
    disjoint_left.mpr fun x hx hx' => (mem_sdiff.mp (hbt hx')).2 (has hx)
  have den (U W : Finset V) (huw : U ⊆ W) (hw : W.card ≤ d)
      (hgood : ∀ x ∈ U, d ≤ (W ∩ nb G x).card + 2) : ∀ x ∈ U, misses G U x ≤ 2 := by
    intro x hx
    have h' : misses G U x ≤ misses G W x :=
      card_le_card (fun z hz => mem_sdiff.mpr
        ⟨huw (mem_sdiff.mp hz).1,(mem_sdiff.mp hz).2⟩)
    have := gaps (G := G) W x
    have := hgood x hx
    omega
  have ra : Robust G A := by
    apply dense (by omega) (den A S has st ?_)
    intro x hx
    have := hat x hx
    have := pc x
    have := hdeg x
    omega
  have rb : Robust G B := by
    apply dense (by omega) (den B T hbt (by omega) ?_)
    intro x hx
    have := ht x (hbt hx)
    have := pc x
    have := hdeg x
    omega
  refine ⟨A ∪ B,glue ra rb (bridge dis ca ?_ ?_),by rw [card_union_of_disjoint dis]; omega⟩
  · intro x hx
    have := low x (has hx)
    obtain ⟨y,hy⟩ := card_pos.mp (show 0 < (T ∩ nb G x).card by omega)
    exact ⟨y,mem_inter.mpr ⟨hrb (mem_biUnion.mpr ⟨x,hx,hy⟩),(mem_inter.mp hy).2⟩⟩
  · intro y hy
    refine le_trans ?_ (ht y (hbt hy))
    exact card_le_card fun z hz => mem_inter.mpr ⟨has (mem_inter.mp hz).1,(mem_inter.mp hz).2⟩

/-- The smaller degree threshold suffices when n+1−d is odd,
where 2d is n+1 or n+2 and d is at least 17. -/
theorem half_orders {d : ℕ} (hd : 17 ≤ d) (hn : Fintype.card V + 1 ≤ 2*d)
    (hn' : 2*d ≤ Fintype.card V + 2)
    (par : ∀ j : ℕ, Fintype.card V + 1 ≠ d + 2*j)
    (hdeg : ∀ x, d ≤ (nb G x).card) (l : ℕ) (hl : 5 ≤ l) (hnl : l ≤ Fintype.card V) :
    ∃ S : Finset V, Robust G S ∧ S.card = l := by
  induction l, hl using Nat.le_induction with
  | base => exact half_seed hd hn hn' par hdeg
  | succ l hl ih =>
    obtain ⟨S,hs,cs⟩ := ih (by omega)
    rw [← cs]
    exact step_half hd hn hn' hdeg S hs (by omega) (by omega)


/-- Two parts of size 2m, joined completely, each equipped with a perfect matching. -/
def twins (m : ℕ) : SimpleGraph (Bool × Fin m × Bool) where
  Adj x y := x.1 ≠ y.1 ∨ (x.2.1 = y.2.1 ∧ x.2.2 ≠ y.2.2)
  symm := ⟨fun _ _ h => h.elim (fun h => .inl (Ne.symm h))
    (fun h => .inr ⟨h.1.symm, Ne.symm h.2⟩)⟩
  loopless := ⟨fun _ h => h.elim (fun h => h rfl) (fun h => h.2 rfl)⟩

instance (m : ℕ) : DecidableRel (twins m).Adj := fun x y =>
  inferInstanceAs (Decidable (x.1 ≠ y.1 ∨ (x.2.1 = y.2.1 ∧ x.2.2 ≠ y.2.2)))

/-- All vertices on the indicated side. -/
def side (m : ℕ) (b : Bool) := (univ : Finset (Fin m × Bool)).image (fun p => (b,p))

lemma side_card (m : ℕ) (b : Bool) : (side m b).card = 2*m := by
  unfold side
  rw [card_image_of_injective _ (by intro p q he; exact congrArg Prod.snd he)]
  simp [Fintype.card_prod, Nat.mul_comm]

lemma side_mem {m : ℕ} {b : Bool} {x : Bool × Fin m × Bool} (h : x ∈ side m b) : x.1 = b := by
  obtain ⟨p, _, rfl⟩ := mem_image.mp h
  rfl

lemma twins_degree (m : ℕ) (x : Bool × Fin m × Bool) :
    2*m+1 ≤ (univ.filter ((twins m).Adj x)).card := by
  let y := (x.1, x.2.1, !x.2.2)
  have hne (a : Bool) : a ≠ (!a) := by cases a <;> decide
  have hy : y ∉ side m (!x.1) := fun h => hne _ (side_mem h)
  have sub : insert y (side m (!x.1)) ⊆ univ.filter ((twins m).Adj x) := by
    intro z hz
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    rcases mem_insert.mp hz with rfl | h
    · exact Or.inr ⟨rfl, hne _⟩
    · exact Or.inl (fun e => hne _ (e.trans (side_mem h)))
  simpa [card_insert_of_notMem hy, side_card] using card_le_card sub

lemma twins_robust {m : ℕ} (R : Finset (Bool × Fin m × Bool))
    (hr : R.card + 3 ≤ 2*m) : Robust (twins m) (univ \ R) := by
  constructor
  · rw [card_sdiff_of_subset (subset_univ R),card_univ]
    simp [Fintype.card_prod]
    omega
  intro D hD A hA ha hcl
  obtain ⟨x,hx⟩ := ha
  refine subset_antisymm hA (fun y hy => ?_)
  by_cases h : x.1 = y.1
  · obtain ⟨z,hz,hzD⟩ := exists_mem_notMem_of_card_lt_card
      (show (R ∪ D).card < (side m (!x.1)).card by
        rw [side_card]
        have := card_union_le R D
        omega)
    have nz : x.1 ≠ z.1 := by rw [side_mem hz]; cases x.1 <;> decide
    rw [mem_union,not_or] at hzD
    have hzA := hcl x hx z (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_univ _,hzD.1⟩, hzD.2⟩)
      (Or.inl nz)
    exact hcl z hzA y hy (Or.inl (fun e => nz (h.trans e.symm)))
  · exact hcl x hx y hy (Or.inl h)

lemma twins_no_five {m : ℕ} (S : Finset (Bool × Fin m × Bool)) (hs : S.card = 5) :
    ¬ Robust (twins m) S := by
  intro hr
  obtain ⟨b,hb⟩ : ∃ b : Bool, (S.filter fun x => x.1 ≠ b).card ≤ 2 := by
    by_cases h : (S.filter fun x => x.1 ≠ true).card ≤ 2
    · exact ⟨true,h⟩
    refine ⟨false, ?_⟩
    have k := card_filter_add_card_filter_not (s := S) (fun x => x.1 = true)
    have he : (S.filter fun x => x.1 ≠ false) = S.filter fun x => x.1 = true := by
      apply filter_congr
      intro x _
      cases x.1 <;> decide
    rw [he]
    change (S.filter fun x => x.1 = true).card + (S.filter fun x => x.1 ≠ true).card = S.card at k
    omega
  let D := S.filter fun x => x.1 ≠ b
  let B := S \ D
  have hB : 3 ≤ B.card := by
    change D.card ≤ 2 at hb
    unfold B
    rw [card_sdiff_of_subset (show D ⊆ S from filter_subset _ _)]
    omega
  have same : ∀ x ∈ B, x.1 = b := by
    intro x hx
    obtain ⟨h1,h2⟩ := mem_sdiff.mp hx
    exact Classical.byContradiction fun h => h2 (mem_filter.mpr ⟨h1,h⟩)
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < B.card by omega)
  let A := B.filter fun z => z.2.1 = x.2.1
  have ha : A = B := by
    refine hr.2 D hb A (filter_subset _ _) ⟨x,mem_filter.mpr ⟨hx,rfl⟩⟩ ?_
    intro u hu v hv huv
    obtain ⟨huB,heu⟩ := mem_filter.mp hu
    refine mem_filter.mpr ⟨hv, ?_⟩
    rcases huv with hn | he
    · exact (hn ((same u huB).trans (same v hv).symm)).elim
    · exact he.1.symm.trans heu
  have sub : B ⊆ ({(b,x.2.1,false),(b,x.2.1,true)} : Finset (Bool × Fin m × Bool)) := by
    intro y hy
    have hyA : y ∈ A := ha.symm ▸ hy
    have hy1 := same y hy
    have hy2 := (mem_filter.mp hyA).2
    rcases y with ⟨c,i,t⟩
    change c = b at hy1
    change i = x.2.1 at hy2
    subst c
    subst i
    cases t <;> simp
  have hc := card_le_card sub
  simp at hc
  omega


section Transfer
variable {W : Type*} [DecidableEq W] {H : SimpleGraph W}

omit [Fintype V] [DecidableRel G.Adj] in
lemma robust_image (f : W → V) (hi : Function.Injective f)
    (he : ∀ x y, H.Adj x y ↔ G.Adj (f x) (f y)) (S : Finset W) :
    Robust H S ↔ Robust G (S.image f) := by
  have cm (X : Finset W) : (X.image f).card = X.card := card_image_of_injective _ hi
  have im (z : W) (X : Finset W) : f z ∈ X.image f ↔ z ∈ X := by
    refine ⟨fun h => ?_, mem_image_of_mem f⟩
    obtain ⟨w,hw,h⟩ := mem_image.mp h
    exact hi h ▸ hw
  constructor
  · intro h
    refine ⟨by rw [cm]; exact h.1, ?_⟩
    intro D hd A ha hn hcl
    let R := S.filter fun x => f x ∈ D
    have cr : R.card ≤ 2 := by
      rw [← cm R]
      refine (card_le_card (show R.image f ⊆ D from ?_)).trans hd
      intro y hy
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
      exact (mem_filter.mp hx).2
    have surv (x : W) : x ∈ S \ R ↔ f x ∈ S.image f \ D := by
      simp only [R,mem_sdiff,mem_filter,im]
      tauto
    let B := S.filter fun x => f x ∈ A
    have hB : B ⊆ S \ R := fun x hx => (surv x).mpr (ha (mem_filter.mp hx).2)
    have hne : B.Nonempty := by
      obtain ⟨y,hy⟩ := hn
      obtain ⟨x,hx,rfl⟩ := mem_image.mp (mem_sdiff.mp (ha hy)).1
      exact ⟨x,mem_filter.mpr ⟨hx,hy⟩⟩
    have eq := h.2 _ cr B hB hne (fun x hx y hy hxy =>
      mem_filter.mpr ⟨(mem_sdiff.mp hy).1,hcl _ (mem_filter.mp hx).2 _ ((surv y).mp hy)
        ((he _ _).mp hxy)⟩)
    refine subset_antisymm ha fun y hy => ?_
    obtain ⟨x,_,rfl⟩ := mem_image.mp (mem_sdiff.mp hy).1
    exact (mem_filter.mp (show x ∈ B by rw [eq,surv]; exact hy)).2
  · intro h
    refine ⟨by rw [← cm S]; exact h.1, ?_⟩
    intro D hd A ha hn hcl
    have surv (x : W) : x ∈ S \ D ↔ f x ∈ S.image f \ D.image f := by
      simp only [mem_sdiff,im]
    have hA : A.image f ⊆ S.image f \ D.image f := by
      intro y hy
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
      exact (surv _).mp (ha hx)
    have eq : A.image f = S.image f \ D.image f := by
      refine h.2 _ (by rw [cm]; exact hd) _ hA (hn.image _) ?_
      intro x hx y hy hxy
      obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
      obtain ⟨v,_,rfl⟩ := mem_image.mp (mem_sdiff.mp hy).1
      exact (im _ _).mpr (hcl _ hu _ ((surv _).mpr hy) ((he _ _).mpr hxy))
    exact subset_antisymm ha (fun x hx => (im _ _).mp (eq.symm ▸ (surv x).mp hx))

end Transfer

/-- The property whose least sufficient degree is the Yin–Wu function f(n,3,5).
The quantifier over graphs includes all finite simple 3-connected graphs of order n. -/
def Forces (n d : ℕ) : Prop :=
  ∀ (W : Type) [Fintype W] [DecidableEq W] (H : SimpleGraph W) [DecidableRel H.Adj],
    Fintype.card W = n → Robust H univ → (∀ x, d ≤ (nb H x).card) →
      ∀ l, 5 ≤ l → l ≤ n → ∃ S : Finset W, Robust H S ∧ S.card = l

lemma lower {m : ℕ} (R : Finset (Bool × Fin m × Bool)) (hr : R.card + 3 ≤ 2*m)
    (d : ℕ) (hd : d + R.card ≤ 2*m+1) : ¬ Forces (4*m-R.card) d := by
  let X := (univ : Finset (Bool × Fin m × Bool)) \ R
  let f : ↥X → Bool × Fin m × Bool := Subtype.val
  let H := (twins m).comap f
  have hi : Function.Injective f := Subtype.val_injective
  have he (x y : ↥X) : H.Adj x y ↔ (twins m).Adj (f x) (f y) := Iff.rfl
  let _ : DecidableRel H.Adj := fun x y => inferInstanceAs (Decidable ((twins m).Adj (f x) (f y)))
  have ce : (univ.image f) = X := by
    ext y
    simp only [mem_image,mem_univ,true_and]
    exact ⟨fun ⟨x,hx⟩ => hx ▸ x.property,fun hy => ⟨⟨y,hy⟩,rfl⟩⟩
  have cx : Fintype.card ↥X = 4*m-R.card := by
    rw [Fintype.card_coe,show X = univ \ R from rfl,card_sdiff_of_subset (subset_univ R)]
    simp [Fintype.card_prod]
    omega
  have hH : Robust H univ := by
    rw [robust_image f hi he,ce]
    exact twins_robust R hr
  have hdeg (x : ↥X) : d ≤ (nb H x).card := by
    have sub : univ.filter ((twins m).Adj (f x)) ⊆ (nb H x).image f ∪ R := by
      intro y hy
      by_cases h : y ∈ R
      · exact mem_union_right _ h
      let z : ↥X := ⟨y,mem_sdiff.mpr ⟨mem_univ _,h⟩⟩
      exact mem_union_left _ (mem_image.mpr ⟨z,mnb.mpr ((he x z).mpr (mem_filter.mp hy).2),rfl⟩)
    have hh := (twins_degree m (f x)).trans ((card_le_card sub).trans (card_union_le _ _))
    rw [card_image_of_injective _ hi] at hh
    omega
  intro h
  obtain ⟨S,hS,cs⟩ := h ↥X H cx hH hdeg 5 (by decide) (by omega)
  exact twins_no_five (S.image f) (by rw [card_image_of_injective _ hi,cs])
    ((robust_image f hi he S).mp hS)

/-- Exact thresholds for every n = 4m or n = 4m - 1, m ≥ 2. -/
theorem yin_wu {m : ℕ} (hm : 2 ≤ m) (d : ℕ) :
    (Forces (4*m) d ↔ 2*m+2 ≤ d) ∧ (Forces (4*m-1) d ↔ 2*m+1 ≤ d) := by
  constructor
  · constructor
    · intro hf
      by_contra! h
      exact lower (m:=m) ∅ (by simp; omega) d (by simp; omega) (by simpa using hf)
    · intro hd W _ _ H _ hw _ hdeg l hl hl'
      exact all_orders (by omega) hdeg l hl (by omega)
  · constructor
    · intro hf
      by_contra! h
      let w : Bool × Fin m × Bool := (true,⟨0,by omega⟩,true)
      exact lower {w} (by simp; omega) d (by simp; omega) (by simpa using hf)
    · intro hd W _ _ H _ hw _ hdeg l hl hl'
      exact all_orders (by omega) hdeg l hl (by omega)


/-- The two remaining classes, for m ≥ 9. -/
theorem yin_wu_rest {m : ℕ} (hm : 9 ≤ m) (d : ℕ) :
    (Forces (4*m-2) d ↔ 2*m ≤ d) ∧ (Forces (4*m-3) d ↔ 2*m-1 ≤ d) := by
  have low (r : ℕ) (hr : r ≤ 3) (hf : Forces (4*m-r) d) : 2*m+2 ≤ d+r := by
    by_contra! h
    have hc : r ≤ (univ : Finset (Bool × Fin m × Bool)).card := by
      simp [Fintype.card_prod]
      omega
    obtain ⟨R,_,cr⟩ := exists_subset_card_eq hc
    exact lower R (by omega) d (by omega) (by rwa [cr])
  constructor
  · constructor
    · intro hf
      have := low 2 (by decide) hf
      omega
    · intro hd W _ _ H _ hw _ hdeg l hl hl'
      have h : ∀ x, 2*m ≤ (nb H x).card := fun x => hd.trans (hdeg x)
      exact half_orders (by omega) (by omega) (by omega) (by intro j; omega) h l hl (by omega)
  · constructor
    · intro hf
      have := low 3 (by decide) hf
      omega
    · intro hd W _ _ H _ hw _ hdeg l hl hl'
      have h : ∀ x, 2*m-1 ≤ (nb H x).card := fun x => hd.trans (hdeg x)
      exact half_orders (by omega) (by omega) (by omega) (by intro j; omega) h l hl (by omega)

/-- For n ≥ 31, the exact minimum degree for all orders from five in 3-connected
graphs is floor(n/2)+2 when n ≡ 0,3 mod 4 and floor(n/2)+1 otherwise. -/
theorem yin_wu_three_five (n d : ℕ) (hn : 31 ≤ n) :
    Forces n d ↔ n/2 + (if n%4 = 0 ∨ n%4 = 3 then 2 else 1) ≤ d := by
  let m := (n+3)/4
  have hm : 8 ≤ m := by unfold m; omega
  have cases : n = 4*m ∨ n = 4*m-1 ∨ (9 ≤ m ∧ n = 4*m-2) ∨ (9 ≤ m ∧ n = 4*m-3) := by
    unfold m
    omega
  rcases cases with e|e|⟨h,e⟩|⟨h,e⟩
  · rw [e,(yin_wu (by omega : 2 ≤ m) d).1]
    split <;> omega
  · rw [e,(yin_wu (by omega : 2 ≤ m) d).2]
    split <;> omega
  · rw [e,(yin_wu_rest h d).1]
    split <;> omega
  · rw [e,(yin_wu_rest h d).2]
    split <;> omega

#print axioms half_orders
#print axioms yin_wu_rest
#print axioms yin_wu_three_five
#print axioms edge_chain
#print axioms grow
#print axioms all_orders
#print axioms yin_wu
end D30KAPlus

