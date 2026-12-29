import Mathlib.Data.List.Permutation

/-!
Kulamarva, arXiv:2612.43876v1, Section 6, item 4 (interleaving question).
An order of the edges is a list, lowest label first. A pair stores an
undirected edge once. Both directions of traversal are allowed.
-/
namespace D30X6

variable {V : Type} [DecidableEq V]

/-- Starting from a backwards list of visited vertices (empty for a free start),
choose k more edges in increasing order. Skip an edge or traverse it in either
direction, joining at the current vertex and requiring a new endpoint. -/
def pathFrom : List (V × V) → List V → ℕ → Prop
  | _, _, 0 => True
  | [], _, _ + 1 => False
  | (u,v) :: es, vs, k + 1 =>
    pathFrom es vs (k+1) ∨
    ((vs = [] ∨ vs.head? = some u) ∧ u ≠ v ∧ v ∉ vs ∧
      pathFrom es (v :: (if vs.isEmpty then [u] else vs)) k) ∨
    ((vs = [] ∨ vs.head? = some v) ∧ v ≠ u ∧ u ∉ vs ∧
      pathFrom es (u :: (if vs.isEmpty then [v] else vs)) k)

/-- Boolean search over increasing subsequences, with both orientations. -/
def scan : List (V × V) → List V → ℕ → Bool
  | _, _, 0 => true
  | [], _, _ + 1 => false
  | (u,v) :: es, vs, k + 1 =>
    scan es vs (k+1) ||
    (((vs == []) || (vs.head? == some u)) && (u != v) && !(vs.contains v) &&
      scan es (v :: (if vs.isEmpty then [u] else vs)) k) ||
    (((vs == []) || (vs.head? == some v)) && (v != u) && !(vs.contains u) &&
      scan es (u :: (if vs.isEmpty then [v] else vs)) k)

theorem scan_spec (es : List (V × V)) (vs : List V) (k : ℕ) :
    scan es vs k = true ↔ pathFrom es vs k := by
  induction es generalizing vs k with
  | nil => cases k <;> simp [scan, pathFrom]
  | cons e es ih =>
    obtain ⟨u,v⟩ := e
    cases k <;> simp [scan, pathFrom, ih, or_assoc, and_assoc]

/-- The chosen order has longest increasing simple path of exactly k edges.
Any longer path has a prefix of length k+1. -/
def longest (es : List (V × V)) (k : ℕ) : Prop :=
  pathFrom es [] k ∧ ¬pathFrom es [] (k+1)

/-- The minimum over all permutations of the graph's edges is k,
and the displayed order attains this minimum. -/
def optimal (es : List (V × V)) (k : ℕ) : Prop :=
  longest es k ∧ ∀ xs, xs.Perm es → pathFrom xs [] k

private theorem byScan {es : List (V × V)} {k : ℕ}
    (yes : scan es [] k = true) (no : scan es [] (k+1) = false) :
    longest es k := by
  rw [longest, ← scan_spec, ← scan_spec, yes, no]
  simp

private theorem byAll {es : List (V × V)} {k : ℕ}
    (best : longest es k)
    (h : es.permutations'.all (fun xs => scan xs [] k) = true) : optimal es k := by
  refine ⟨best, fun xs hp => (scan_spec xs [] k).mp ?_⟩
  exact List.all_eq_true.mp h xs (List.mem_permutations'.mpr hp)

/-- The three edges of C₃ in our selected order. -/
def triangle : List (ℕ × ℕ) := [(0,1),(1,2),(2,0)]

/-- The five edges of C₅ in our selected order. -/
def pentagon : List (ℕ × ℕ) := [(0,1),(2,3),(1,2),(4,0),(3,4)]

/-- Triangle edges in the Cartesian product, copy by copy as in Definition 17. -/
def rows : List ((ℕ × ℕ) × (ℕ × ℕ)) :=
  [4,3,2,1,0].flatMap fun y => triangle.map fun (u,v) => ((u,y),(v,y))

/-- Pentagon edges in the Cartesian product, edge by edge as in Definition 17. -/
def cols : List ((ℕ × ℕ) × (ℕ × ℕ)) :=
  pentagon.flatMap fun (u,v) => [2,1,0].map fun x => ((x,u),(x,v))

/-- The shuffle takes consecutive runs of 9,2,3,4,3,9 edges, starting with columns. -/
def shuffled : List ((ℕ × ℕ) × (ℕ × ℕ)) :=
  cols.take 9 ++ rows.take 2 ++ (cols.drop 9).take 3 ++
  (rows.drop 2).take 4 ++ cols.drop 12 ++ rows.drop 6

/-- Identify a triangle edge by the change in first coordinate. -/
def horizontal (e : (ℕ × ℕ) × (ℕ × ℕ)) : Bool := e.1.1 != e.2.1

/-- The order is a permutation of the product edges and preserves the entire
relative order of each of the two lists in Definition 17. -/
def interleaving (l : List ((ℕ × ℕ) × (ℕ × ℕ))) : Prop :=
  l.Perm (rows ++ cols) ∧ l.filter horizontal = rows ∧ l.filter (fun e => !horizontal e) = cols

theorem triangle_optimal : optimal triangle 2 :=
  byAll (byScan (by decide +kernel) (by decide +kernel)) (by decide +kernel)

theorem pentagon_optimal : optimal pentagon 3 :=
  byAll (byScan (by decide +kernel) (by decide +kernel)) (by decide +kernel)

theorem shuffle_ok : interleaving shuffled := by
  have h : shuffled.filter horizontal = rows := by decide +kernel
  have v : shuffled.filter (fun e => !horizontal e) = cols := by decide +kernel
  refine ⟨?_,h,v⟩
  rw [← h, ← v]
  exact (List.filter_append_perm horizontal shuffled).symm

theorem original_length : longest (rows ++ cols) 5 :=
  byScan (by decide +kernel) (by decide +kernel)

theorem improved_length : longest shuffled 4 :=
  byScan (by decide +kernel) (by decide +kernel)

/-- Yes to Section 6, item 4's interleaving question. Both factors use
optimal orders. Their concatenation reaches the sum, but a shuffle of the
same two product lists has longest increasing simple path one edge shorter. -/
theorem interleaving_improves :
    optimal triangle 2 ∧ optimal pentagon 3 ∧ longest (rows ++ cols) (2+3) ∧
    interleaving shuffled ∧ longest shuffled 4 ∧ 4 < 2+3 :=
  ⟨triangle_optimal, pentagon_optimal, original_length, shuffle_ok, improved_length, by decide⟩

#print axioms D30X6.interleaving_improves
end D30X6

namespace D30X6

/-- Inserting extra edges into the ordered list cannot destroy a path. -/
theorem path_mono {V : Type} [DecidableEq V] {L M : List (V × V)}
    (sub : L.Sublist M) (vs : List V) (k : ℕ) :
    pathFrom L vs k → pathFrom M vs k := by
  induction sub generalizing vs k with
  | slnil => exact id
  | cons e h ih =>
    obtain ⟨a,b⟩ := e
    cases k with
    | zero => simp [pathFrom]
    | succ n => exact fun p => Or.inl (ih vs (n+1) p)
  | cons_cons e h ih =>
    obtain ⟨a,b⟩ := e
    cases k with
    | zero => simp [pathFrom]
    | succ n =>
      simp only [pathFrom]
      rintro (p | ⟨s,t,u,p⟩ | ⟨s,t,u,p⟩)
      · exact Or.inl (ih _ _ p)
      · exact Or.inr (Or.inl ⟨s,t,u,ih _ _ p⟩)
      · exact Or.inr (Or.inr ⟨s,t,u,ih _ _ p⟩)

private theorem pick {α : Type} [DecidableEq α] {x : α} {l t : List α}
    {i : ℕ} (hx : x ∈ l) (hi : i ≤ l.idxOf x)
    (ht : t.Sublist (l.drop (l.idxOf x + 1))) :
    (x :: t).Sublist (l.drop i) := by
  have hl := List.idxOf_lt_length_of_mem hx
  have hs : (l.drop (l.idxOf x)).Sublist (l.drop i) := by
    have h := List.drop_sublist (l.idxOf x - i) (l.drop i)
    rwa [List.drop_drop, Nat.add_sub_of_le hi] at h
  apply List.Sublist.trans _ hs
  rw [List.drop_eq_getElem_cons hl, List.getElem_idxOf hl]
  exact ht.cons_cons x

/-- The first fifteen indices name the triangles, the next fifteen the
pentagons. Edge storage direction matches the two lists of the main file. -/
def edgeAt (i : ℕ) : (ℕ × ℕ) × (ℕ × ℕ) :=
  let x := i % 15 / 5
  let y := i % 5
  if i < 15 then ((x,y),((x+1)%3,y)) else ((x,y),(x,(y+1)%5))

/-- No two of the 30 edges have the same label. -/
def Distinct (r : ℕ → ℕ) : Prop :=
  ∀ i j : ℕ, i < 30 → j < 30 → i ≠ j → r i ≠ r j

/-- No increasing quadruple of indexed edges can be traversed as a simple path. -/
def Blocked (r : ℕ → ℕ) : Prop :=
  ∀ i j k l : ℕ, i < 30 → j < 30 → k < 30 → l < 30 →
    scan [edgeAt i, edgeAt j, edgeAt k, edgeAt l] [] 4 = true →
    r i < r j → r j < r k → r k < r l → False

private theorem force {r : ℕ → ℕ} (t : Distinct r) (i j : ℕ)
    (hi : i < 30) (hj : j < 30) (h : i ≠ j) (f : r j < r i → False) : r i < r j :=
  (Nat.lt_or_gt_of_ne (t i j hi hj h)).resolve_right f

private theorem cycleBad {x y z : ℕ} (h : x < y) (g : y < z) (k : z < x) : False :=
  Nat.lt_asymm (Nat.lt_trans h g) k

theorem edge_mem (i : ℕ) (hi : i < 30) : edgeAt i ∈ rows ++ cols := by
  have h : (List.range 30).all (fun j => (rows ++ cols).contains (edgeAt j)) = true := by
    decide +kernel
  simpa using (List.all_eq_true.mp h i (List.mem_range.mpr hi))

theorem edge_inj (i j : ℕ) (hi : i < 30) (hj : j < 30) (ne : i ≠ j) :
    edgeAt i ≠ edgeAt j := by
  have h : (List.range 30).all (fun a => (List.range 30).all
      (fun b => (a == b) || (edgeAt a != edgeAt b))) = true := by decide +kernel
  have s := List.all_eq_true.mp (List.all_eq_true.mp h i (List.mem_range.mpr hi))
    j (List.mem_range.mpr hj)
  simpa [ne] using s

private theorem rank_facts (L : List ((ℕ × ℕ) × (ℕ × ℕ)))
    (h : L.Perm (rows ++ cols)) (avoid : ¬pathFrom L [] 4) :
    Distinct (fun i => L.idxOf (edgeAt i)) ∧ Blocked (fun i => L.idxOf (edgeAt i)) := by
  have mem (i : ℕ) (hi : i < 30) : edgeAt i ∈ L := h.mem_iff.mpr (edge_mem i hi)
  constructor
  · intro i j hi hj ne he
    exact edge_inj i j hi hj ne ((List.idxOf_inj (mem i hi)).mp he)
  · intro i j k l hi hj hk hl sc ij jk kl
    apply avoid
    have sub : [edgeAt i,edgeAt j,edgeAt k,edgeAt l].Sublist (L.drop 0) :=
      pick (mem i hi) (Nat.zero_le _)
        (pick (mem j hj) ij (pick (mem k hk) jk (pick (mem l hl) kl (List.nil_sublist _))))
    rw [List.drop_zero] at sub
    exact path_mono sub [] 4 ((scan_spec _ _ _).mp sc)


private theorem forceCmp {r : ℕ → ℕ} (t : Distinct r) (i j : ℕ)
    (h : decide (i < 30 ∧ j < 30 ∧ i ≠ j) = true) (f : r j < r i → False) : r i < r j :=
  let g := of_decide_eq_true h
  force t i j g.1 g.2.1 g.2.2 f

private theorem blockCmp {r : ℕ → ℕ} (p : Blocked r) (i j k l : ℕ)
    (h : decide (i < 30 ∧ j < 30 ∧ k < 30 ∧ l < 30) = true)
    (s : scan [edgeAt i, edgeAt j, edgeAt k, edgeAt l] [] 4 = true) :
    r i < r j → r j < r k → r k < r l → False :=
  let g := of_decide_eq_true h
  p i j k l g.1 g.2.1 g.2.2.1 g.2.2.2 s

set_option Elab.async false

/- Each clause below rules out one combination of strict comparisons.
The arguments are earlier lemmas, transitivity or direct four-edge path checks. -/
private theorem c0 (r : ℕ → ℕ) (t : Distinct r) (p : Blocked r) (v82 : r 28 < r 13) (u49 : r 3 < r 8) (u77 : r 7 < r 27) (v56 : r 23 < r 9) (u76 : r 12 < r 27) (v85 : r 14 < r 9) (v88 : r 29 < r 14) (v90 : r 29 < r 28) : False := by
  let v22 := forceCmp t 18 13 rfl (fun back => blockCmp p 29 28 13 18 rfl rfl v90 v82 back)
  let v26 := forceCmp t 18 14 rfl (fun back => blockCmp p 29 14 18 13 rfl rfl v88 back v22)
  let v24 := forceCmp t 18 17 rfl (fun back => blockCmp p 17 18 14 9 rfl rfl back v26 v85)
  let u16 := forceCmp t 12 17 rfl (fun back => blockCmp p 18 17 12 27 rfl rfl v24 back u76)
  let v20 := forceCmp t 17 13 rfl (fun back => blockCmp p 29 28 13 17 rfl rfl v90 v82 back)
  let v73 := forceCmp t 12 7 rfl (fun back => blockCmp p 7 12 17 13 rfl rfl back u16 v20)
  let v87 := forceCmp t 28 9 rfl (fun back => blockCmp p 23 9 28 13 rfl rfl v56 back v82)
  let v83 := forceCmp t 28 8 rfl (fun back => blockCmp p 3 8 28 9 rfl rfl u49 back v87)
  let v50 := forceCmp t 22 8 rfl (fun back => blockCmp p 29 28 8 22 rfl rfl v90 v83 back)
  let v46 := forceCmp t 22 7 rfl (fun back => blockCmp p 12 7 22 8 rfl rfl v73 back v50)
  let v51 := forceCmp t 22 3 rfl (fun back => blockCmp p 3 22 7 27 rfl rfl back v46 u77)
  let u19 := forceCmp t 3 13 rfl (fun back => blockCmp p 29 28 13 3 rfl rfl v90 v82 back)
  let v80 := forceCmp t 27 13 rfl (fun back => blockCmp p 22 3 13 27 rfl rfl v51 u19 back)
  exact blockCmp p 22 7 27 13 rfl rfl v46 u77 v80

private theorem c1 (r : ℕ → ℕ) (t : Distinct r) (p : Blocked r) (v83 : r 28 < r 8) (u76 : r 12 < r 27) (u77 : r 7 < r 27) (v88 : r 29 < r 14) (v85 : r 14 < r 9) (v87 : r 28 < r 9) (v86 : r 28 < r 14) (v90 : r 29 < r 28) : False := by
  let u49 := forceCmp t 3 8 rfl (fun back => blockCmp p 29 28 8 3 rfl rfl v90 v83 back)
  let v52 := forceCmp t 23 8 rfl (fun back => blockCmp p 29 28 8 23 rfl rfl v90 v83 back)
  let v56 := forceCmp t 23 9 rfl (fun back => blockCmp p 14 9 23 8 rfl rfl v85 back v52)
  let u82 := forceCmp t 13 28 rfl (fun back => c0 r t p back u49 u77 v56 u76 v85 v88 v90)
  let v19 := forceCmp t 13 3 rfl (fun back => blockCmp p 3 13 28 9 rfl rfl back u82 v87)
  let v53 := forceCmp t 23 3 rfl (fun back => blockCmp p 13 3 23 9 rfl rfl v19 back v56)
  let u22 := forceCmp t 13 18 rfl (fun back => blockCmp p 18 13 28 9 rfl rfl back u82 v87)
  let u26 := forceCmp t 14 18 rfl (fun back => blockCmp p 13 18 14 9 rfl rfl u22 back v85)
  let u23 := forceCmp t 3 18 rfl (fun back => blockCmp p 28 14 18 3 rfl rfl v86 u26 back)
  let u60 := forceCmp t 23 24 rfl (fun back => blockCmp p 24 23 3 18 rfl rfl back v53 u23)
  let v28 := forceCmp t 19 14 rfl (fun back => blockCmp p 13 28 14 19 rfl rfl u82 v86 back)
  let v5 := forceCmp t 19 0 rfl (fun back => blockCmp p 0 19 14 9 rfl rfl back v28 v85)
  let v58 := forceCmp t 24 9 rfl (fun back => blockCmp p 13 28 9 24 rfl rfl u82 v87 back)
  let v35 := forceCmp t 24 0 rfl (fun back => blockCmp p 19 0 24 9 rfl rfl v5 back v58)
  let v54 := forceCmp t 23 22 rfl (fun back => blockCmp p 22 23 24 0 rfl rfl back u60 v35)
  let u46 := forceCmp t 7 22 rfl (fun back => blockCmp p 23 22 7 27 rfl rfl v54 back u77)
  let v50 := forceCmp t 22 8 rfl (fun back => blockCmp p 29 28 8 22 rfl rfl v90 v83 back)
  let u73 := forceCmp t 7 12 rfl (fun back => blockCmp p 12 7 22 8 rfl rfl back u46 v50)
  let u51 := forceCmp t 3 22 rfl (fun back => blockCmp p 7 22 3 18 rfl rfl u46 back u23)
  let u47 := forceCmp t 2 22 rfl (fun back => blockCmp p 13 3 22 2 rfl rfl v19 u51 back)
  let v81 := forceCmp t 27 8 rfl (fun back => blockCmp p 2 22 8 27 rfl rfl u47 v50 back)
  let u16 := forceCmp t 12 17 rfl (fun back => blockCmp p 17 12 27 8 rfl rfl back u76 v81)
  let u24 := forceCmp t 17 18 rfl (fun back => blockCmp p 28 14 18 17 rfl rfl v86 u26 back)
  exact blockCmp p 7 12 17 18 rfl rfl u73 u16 u24

private theorem c2 (r : ℕ → ℕ) (t : Distinct r) (p : Blocked r) (u83 : r 8 < r 28) (v85 : r 14 < r 9) (v87 : r 28 < r 9) (v90 : r 29 < r 28) (v86 : r 28 < r 14) : False := by
  let u52 := forceCmp t 8 23 rfl (fun back => blockCmp p 23 8 28 14 rfl rfl back u83 v86)
  let u25 := forceCmp t 4 14 rfl (fun back => blockCmp p 8 28 14 4 rfl rfl u83 v86 back)
  let u57 := forceCmp t 4 23 rfl (fun back => blockCmp p 8 23 4 14 rfl rfl u52 back u25)
  let v49 := forceCmp t 8 3 rfl (fun back => blockCmp p 3 8 28 9 rfl rfl back u83 v87)
  let v26 := forceCmp t 18 14 rfl (fun back => blockCmp p 8 28 14 18 rfl rfl u83 v86 back)
  let v23 := forceCmp t 18 3 rfl (fun back => blockCmp p 8 3 18 14 rfl rfl v49 back v26)
  let v28 := forceCmp t 19 14 rfl (fun back => blockCmp p 8 28 14 19 rfl rfl u83 v86 back)
  let v56 := forceCmp t 23 9 rfl (fun back => blockCmp p 19 14 9 23 rfl rfl v28 v85 back)
  let v53 := forceCmp t 23 3 rfl (fun back => blockCmp p 18 3 23 9 rfl rfl v23 back v56)
  let v22 := forceCmp t 18 13 rfl (fun back => blockCmp p 13 18 14 9 rfl rfl back v26 v85)
  let v82 := forceCmp t 28 13 rfl (fun back => blockCmp p 18 13 28 9 rfl rfl v22 back v87)
  let u19 := forceCmp t 3 13 rfl (fun back => blockCmp p 29 28 13 3 rfl rfl v90 v82 back)
  exact blockCmp p 4 23 3 13 rfl rfl u57 v53 u19

private theorem c3 (r : ℕ → ℕ) (t : Distinct r) (p : Blocked r) (u76 : r 12 < r 27) (v85 : r 14 < r 9) (v88 : r 29 < r 14) (v90 : r 29 < r 28) (v87 : r 28 < r 9) (v86 : r 28 < r 14) : False := by
  let v84 := forceCmp t 28 27 rfl (fun back => blockCmp p 12 27 28 9 rfl rfl u76 back v87)
  let u77 := forceCmp t 7 27 rfl (fun back => blockCmp p 29 28 27 7 rfl rfl v90 v84 back)
  let u83 := forceCmp t 8 28 rfl (fun back => c1 r t p back u76 u77 v88 v85 v87 v86 v90)
  exact c2 r t p u83 v85 v87 v90 v86

private theorem c4 (r : ℕ → ℕ) (t : Distinct r) (p : Blocked r) (v85 : r 14 < r 9) (v86 : r 28 < r 14) (v87 : r 28 < r 9) (v90 : r 29 < r 28) (v88 : r 29 < r 14) : False := by
  let v76 := forceCmp t 27 12 rfl (fun back => c3 r t p back v85 v88 v90 v87 v86)
  let u84 := forceCmp t 27 28 rfl (fun back => blockCmp p 29 28 27 12 rfl rfl v90 back v76)
  let v26 := forceCmp t 18 14 rfl (fun back => blockCmp p 27 28 14 18 rfl rfl u84 v86 back)
  let v23 := forceCmp t 18 3 rfl (fun back => blockCmp p 3 18 14 9 rfl rfl back v26 v85)
  let v83 := forceCmp t 28 8 rfl (fun back => c2 r t p back v85 v87 v90 v86)
  let u49 := forceCmp t 3 8 rfl (fun back => blockCmp p 29 28 8 3 rfl rfl v90 v83 back)
  let u30 := forceCmp t 18 19 rfl (fun back => blockCmp p 19 18 3 8 rfl rfl back v23 u49)
  let v28 := forceCmp t 19 14 rfl (fun back => blockCmp p 27 28 14 19 rfl rfl u84 v86 back)
  let v6 := forceCmp t 19 15 rfl (fun back => blockCmp p 15 19 14 9 rfl rfl back v28 v85)
  let u8 := forceCmp t 11 15 rfl (fun back => blockCmp p 18 19 15 11 rfl rfl u30 v6 back)
  let v56 := forceCmp t 23 9 rfl (fun back => blockCmp p 27 28 9 23 rfl rfl u84 v87 back)
  let v53 := forceCmp t 23 3 rfl (fun back => blockCmp p 18 3 23 9 rfl rfl v23 back v56)
  let v22 := forceCmp t 18 13 rfl (fun back => blockCmp p 13 18 14 9 rfl rfl back v26 v85)
  let v82 := forceCmp t 28 13 rfl (fun back => blockCmp p 18 13 28 9 rfl rfl v22 back v87)
  let u19 := forceCmp t 3 13 rfl (fun back => blockCmp p 29 28 13 3 rfl rfl v90 v82 back)
  let u60 := forceCmp t 23 24 rfl (fun back => blockCmp p 24 23 3 13 rfl rfl back v53 u19)
  let v5 := forceCmp t 19 0 rfl (fun back => blockCmp p 0 19 14 9 rfl rfl back v28 v85)
  let v35 := forceCmp t 24 0 rfl (fun back => blockCmp p 18 19 0 24 rfl rfl u30 v5 back)
  let v3 := forceCmp t 15 0 rfl (fun back => blockCmp p 23 24 0 15 rfl rfl u60 v35 back)
  let u68 := forceCmp t 11 25 rfl (fun back => blockCmp p 25 11 15 0 rfl rfl back u8 v3)
  let v4 := forceCmp t 19 10 rfl (fun back => blockCmp p 10 19 14 9 rfl rfl back v28 v85)
  let v62 := forceCmp t 25 10 rfl (fun back => blockCmp p 18 19 10 25 rfl rfl u30 v4 back)
  let v1 := forceCmp t 10 0 rfl (fun back => blockCmp p 23 24 0 10 rfl rfl u60 v35 back)
  exact blockCmp p 11 25 10 0 rfl rfl u68 v62 v1

private theorem c5 (r : ℕ → ℕ) (t : Distinct r) (p : Blocked r) (v58 : r 24 < r 9) (u30 : r 18 < r 19) (u60 : r 23 < r 24) (u85 : r 9 < r 14) : False := by
  let v36 := forceCmp t 24 20 rfl (fun back => blockCmp p 20 24 9 14 rfl rfl back v58 u85)
  let u38 := forceCmp t 6 20 rfl (fun back => blockCmp p 23 24 20 6 rfl rfl u60 v36 back)
  let v35 := forceCmp t 24 0 rfl (fun back => blockCmp p 0 24 9 14 rfl rfl back v58 u85)
  let v5 := forceCmp t 19 0 rfl (fun back => blockCmp p 23 24 0 19 rfl rfl u60 v35 back)
  let v33 := forceCmp t 20 0 rfl (fun back => blockCmp p 18 19 0 20 rfl rfl u30 v5 back)
  let u69 := forceCmp t 6 25 rfl (fun back => blockCmp p 25 6 20 0 rfl rfl back u38 v33)
  let v34 := forceCmp t 24 5 rfl (fun back => blockCmp p 5 24 9 14 rfl rfl back v58 u85)
  let v63 := forceCmp t 25 5 rfl (fun back => blockCmp p 23 24 5 25 rfl rfl u60 v34 back)
  let v31 := forceCmp t 5 0 rfl (fun back => blockCmp p 18 19 0 5 rfl rfl u30 v5 back)
  exact blockCmp p 6 25 5 0 rfl rfl u69 v63 v31

private theorem c6 (r : ℕ → ℕ) (t : Distinct r) (p : Blocked r) (v83 : r 28 < r 8) (v20 : r 17 < r 13) (v90 : r 29 < r 28) (v87 : r 28 < r 9) (u85 : r 9 < r 14) (v26 : r 18 < r 14) (u19 : r 3 < r 13) (v89 : r 29 < r 9) : False := by
  let v52 := forceCmp t 23 8 rfl (fun back => blockCmp p 29 28 8 23 rfl rfl v90 v83 back)
  let v56 := forceCmp t 23 9 rfl (fun back => blockCmp p 29 9 23 8 rfl rfl v89 back v52)
  let v53 := forceCmp t 23 3 rfl (fun back => blockCmp p 3 23 9 14 rfl rfl back v56 u85)
  let v23 := forceCmp t 18 3 rfl (fun back => blockCmp p 23 3 18 14 rfl rfl v53 back v26)
  let u49 := forceCmp t 3 8 rfl (fun back => blockCmp p 29 28 8 3 rfl rfl v90 v83 back)
  let u30 := forceCmp t 18 19 rfl (fun back => blockCmp p 19 18 3 8 rfl rfl back v23 u49)
  let u60 := forceCmp t 23 24 rfl (fun back => blockCmp p 24 23 3 13 rfl rfl back v53 u19)
  let u58 := forceCmp t 9 24 rfl (fun back => c5 r t p back u30 u60 u85)
  let v84 := forceCmp t 28 27 rfl (fun back => blockCmp p 27 28 9 24 rfl rfl back v87 u58)
  let u76 := forceCmp t 12 27 rfl (fun back => blockCmp p 29 28 27 12 rfl rfl v90 v84 back)
  let v81 := forceCmp t 27 8 rfl (fun back => blockCmp p 18 3 8 27 rfl rfl v23 u49 back)
  let u16 := forceCmp t 12 17 rfl (fun back => blockCmp p 17 12 27 8 rfl rfl back u76 v81)
  let u77 := forceCmp t 7 27 rfl (fun back => blockCmp p 29 28 27 7 rfl rfl v90 v84 back)
  let v80 := forceCmp t 27 13 rfl (fun back => blockCmp p 23 3 13 27 rfl rfl v53 u19 back)
  let u46 := forceCmp t 7 22 rfl (fun back => blockCmp p 22 7 27 13 rfl rfl back u77 v80)
  let v50 := forceCmp t 22 8 rfl (fun back => blockCmp p 29 28 8 22 rfl rfl v90 v83 back)
  let v79 := forceCmp t 13 8 rfl (fun back => blockCmp p 7 22 8 13 rfl rfl u46 v50 back)
  exact blockCmp p 12 17 13 8 rfl rfl u16 v20 v79

private theorem c7 (r : ℕ → ℕ) (t : Distinct r) (p : Blocked r) (v82 : r 28 < r 13) (v86 : r 28 < r 14) (v87 : r 28 < r 9) (v89 : r 29 < r 9) (v90 : r 29 < r 28) (v88 : r 29 < r 14) : False := by
  let v20 := forceCmp t 17 13 rfl (fun back => blockCmp p 29 28 13 17 rfl rfl v90 v82 back)
  let u85 := forceCmp t 9 14 rfl (fun back => c4 r t p back v86 v87 v90 v88)
  let v22 := forceCmp t 18 13 rfl (fun back => blockCmp p 29 28 13 18 rfl rfl v90 v82 back)
  let v26 := forceCmp t 18 14 rfl (fun back => blockCmp p 9 14 18 13 rfl rfl u85 back v22)
  let u19 := forceCmp t 3 13 rfl (fun back => blockCmp p 29 28 13 3 rfl rfl v90 v82 back)
  let u83 := forceCmp t 8 28 rfl (fun back => c6 r t p back v20 v90 v87 u85 v26 u19 v89)
  let u50 := forceCmp t 8 22 rfl (fun back => blockCmp p 22 8 28 9 rfl rfl back u83 v87)
  let v49 := forceCmp t 8 3 rfl (fun back => blockCmp p 3 8 28 9 rfl rfl back u83 v87)
  let v23 := forceCmp t 18 3 rfl (fun back => blockCmp p 8 3 18 14 rfl rfl v49 back v26)
  let u52 := forceCmp t 8 23 rfl (fun back => blockCmp p 23 8 28 14 rfl rfl back u83 v86)
  let u56 := forceCmp t 9 23 rfl (fun back => blockCmp p 8 23 9 14 rfl rfl u52 back u85)
  let u53 := forceCmp t 3 23 rfl (fun back => blockCmp p 28 9 23 3 rfl rfl v87 u56 back)
  let u30 := forceCmp t 18 19 rfl (fun back => blockCmp p 19 18 3 23 rfl rfl back v23 u53)
  let v58 := forceCmp t 24 9 rfl (fun back => blockCmp p 8 28 9 24 rfl rfl u83 v87 back)
  let v35 := forceCmp t 24 0 rfl (fun back => blockCmp p 0 24 9 14 rfl rfl back v58 u85)
  let v28 := forceCmp t 19 14 rfl (fun back => blockCmp p 8 28 14 19 rfl rfl u83 v86 back)
  let v5 := forceCmp t 19 0 rfl (fun back => blockCmp p 24 0 19 14 rfl rfl v35 back v28)
  let v24 := forceCmp t 18 17 rfl (fun back => blockCmp p 17 18 19 0 rfl rfl back u30 v5)
  let v84 := forceCmp t 28 27 rfl (fun back => blockCmp p 27 28 9 23 rfl rfl back v87 u56)
  let u76 := forceCmp t 12 27 rfl (fun back => blockCmp p 29 28 27 12 rfl rfl v90 v84 back)
  let u16 := forceCmp t 12 17 rfl (fun back => blockCmp p 18 17 12 27 rfl rfl v24 back u76)
  let u21 := forceCmp t 3 17 rfl (fun back => blockCmp p 12 17 3 23 rfl rfl u16 back u53)
  let u17 := forceCmp t 2 17 rfl (fun back => blockCmp p 8 3 17 2 rfl rfl v49 u21 back)
  let u47 := forceCmp t 2 22 rfl (fun back => blockCmp p 8 22 2 17 rfl rfl u50 back u17)
  let u51 := forceCmp t 3 22 rfl (fun back => blockCmp p 2 22 3 13 rfl rfl u47 back u19)
  let v73 := forceCmp t 12 7 rfl (fun back => blockCmp p 7 12 17 13 rfl rfl back u16 v20)
  let u54 := forceCmp t 22 23 rfl (fun back => blockCmp p 28 9 23 22 rfl rfl v87 u56 back)
  let v46 := forceCmp t 22 7 rfl (fun back => blockCmp p 12 7 22 23 rfl rfl v73 back u54)
  let u77 := forceCmp t 7 27 rfl (fun back => blockCmp p 29 28 27 7 rfl rfl v90 v84 back)
  exact blockCmp p 3 22 7 27 rfl rfl u51 v46 u77

private theorem c8 (r : ℕ → ℕ) (t : Distinct r) (p : Blocked r) (v86 : r 28 < r 14) (v87 : r 28 < r 9) (v90 : r 29 < r 28) (v89 : r 29 < r 9) (v88 : r 29 < r 14) : False := by
  let u82 := forceCmp t 13 28 rfl (fun back => c7 r t p back v86 v87 v89 v90 v88)
  let u22 := forceCmp t 13 18 rfl (fun back => blockCmp p 18 13 28 9 rfl rfl back u82 v87)
  let v58 := forceCmp t 24 9 rfl (fun back => blockCmp p 13 28 9 24 rfl rfl u82 v87 back)
  let u85 := forceCmp t 9 14 rfl (fun back => c4 r t p back v86 v87 v90 v88)
  let v35 := forceCmp t 24 0 rfl (fun back => blockCmp p 0 24 9 14 rfl rfl back v58 u85)
  let v28 := forceCmp t 19 14 rfl (fun back => blockCmp p 13 28 14 19 rfl rfl u82 v86 back)
  let v5 := forceCmp t 19 0 rfl (fun back => blockCmp p 24 0 19 14 rfl rfl v35 back v28)
  let v30 := forceCmp t 19 18 rfl (fun back => blockCmp p 13 18 19 0 rfl rfl u22 back v5)
  let v19 := forceCmp t 13 3 rfl (fun back => blockCmp p 3 13 28 9 rfl rfl back u82 v87)
  let v56 := forceCmp t 23 9 rfl (fun back => blockCmp p 13 28 9 23 rfl rfl u82 v87 back)
  let v53 := forceCmp t 23 3 rfl (fun back => blockCmp p 13 3 23 9 rfl rfl v19 back v56)
  let v26 := forceCmp t 18 14 rfl (fun back => blockCmp p 24 9 14 18 rfl rfl v58 u85 back)
  let v23 := forceCmp t 18 3 rfl (fun back => blockCmp p 23 3 18 14 rfl rfl v53 back v26)
  let v52 := forceCmp t 23 8 rfl (fun back => blockCmp p 8 23 9 14 rfl rfl back v56 u85)
  let v83 := forceCmp t 28 8 rfl (fun back => blockCmp p 23 8 28 14 rfl rfl v52 back v86)
  let u49 := forceCmp t 3 8 rfl (fun back => blockCmp p 29 28 8 3 rfl rfl v90 v83 back)
  exact blockCmp p 19 18 3 8 rfl rfl v30 v23 u49

private theorem c9 (r : ℕ → ℕ) (t : Distinct r) (p : Blocked r) (v83 : r 28 < r 8) (v87 : r 28 < r 9) (v90 : r 29 < r 28) (v88 : r 29 < r 14) (v89 : r 29 < r 9) : False := by
  let u86 := forceCmp t 14 28 rfl (fun back => c8 r t p back v87 v90 v89 v88)
  let u26 := forceCmp t 14 18 rfl (fun back => blockCmp p 18 14 28 8 rfl rfl back u86 v83)
  let u22 := forceCmp t 13 18 rfl (fun back => blockCmp p 29 14 18 13 rfl rfl v88 u26 back)
  let u82 := forceCmp t 13 28 rfl (fun back => blockCmp p 29 28 13 18 rfl rfl v90 back u22)
  let v19 := forceCmp t 13 3 rfl (fun back => blockCmp p 3 13 28 9 rfl rfl back u82 v87)
  let v25 := forceCmp t 14 4 rfl (fun back => blockCmp p 4 14 28 8 rfl rfl back u86 v83)
  let v57 := forceCmp t 23 4 rfl (fun back => blockCmp p 29 14 4 23 rfl rfl v88 v25 back)
  let v53 := forceCmp t 23 3 rfl (fun back => blockCmp p 13 3 23 4 rfl rfl v19 back v57)
  let u23 := forceCmp t 3 18 rfl (fun back => blockCmp p 29 14 18 3 rfl rfl v88 u26 back)
  let u60 := forceCmp t 23 24 rfl (fun back => blockCmp p 24 23 3 18 rfl rfl back v53 u23)
  let v59 := forceCmp t 24 4 rfl (fun back => blockCmp p 29 14 4 24 rfl rfl v88 v25 back)
  let u55 := forceCmp t 4 9 rfl (fun back => blockCmp p 13 28 9 4 rfl rfl u82 v87 back)
  let u27 := forceCmp t 4 18 rfl (fun back => blockCmp p 3 18 4 9 rfl rfl u23 back u55)
  let v35 := forceCmp t 24 0 rfl (fun back => blockCmp p 0 24 4 18 rfl rfl back v59 u27)
  let u28 := forceCmp t 14 19 rfl (fun back => blockCmp p 19 14 28 8 rfl rfl back u86 v83)
  let u5 := forceCmp t 0 19 rfl (fun back => blockCmp p 29 14 19 0 rfl rfl v88 u28 back)
  exact blockCmp p 23 24 0 19 rfl rfl u60 v35 u5

private theorem c10 (r : ℕ → ℕ) (t : Distinct r) (p : Blocked r) (v52 : r 23 < r 8) (v4 : r 19 < r 10) (u86 : r 14 < r 28) (v87 : r 28 < r 9) (v88 : r 29 < r 14) (u81 : r 8 < r 27) (u83 : r 8 < r 28) : False := by
  let u78 := forceCmp t 26 27 rfl (fun back => blockCmp p 23 8 27 26 rfl rfl v52 u81 back)
  let v84 := forceCmp t 28 27 rfl (fun back => blockCmp p 26 27 28 9 rfl rfl u78 back v87)
  let u28 := forceCmp t 14 19 rfl (fun back => blockCmp p 19 14 28 27 rfl rfl back u86 v84)
  let v57 := forceCmp t 23 4 rfl (fun back => blockCmp p 4 23 8 27 rfl rfl back v52 u81)
  let v29 := forceCmp t 19 4 rfl (fun back => blockCmp p 23 4 19 10 rfl rfl v57 back v4)
  let u55 := forceCmp t 4 9 rfl (fun back => blockCmp p 8 28 9 4 rfl rfl u83 v87 back)
  let v5 := forceCmp t 19 0 rfl (fun back => blockCmp p 0 19 4 9 rfl rfl back v29 u55)
  exact blockCmp p 29 14 19 0 rfl rfl v88 u28 v5

private theorem c11 (r : ℕ → ℕ) (t : Distinct r) (p : Blocked r) (u23 : r 3 < r 18) (u86 : r 14 < r 28) (v87 : r 28 < r 9) (v88 : r 29 < r 14) (u83 : r 8 < r 28) (v90 : r 29 < r 28) : False := by
  let v85 := forceCmp t 14 9 rfl (fun back => cycleBad back u86 v87)
  let u26 := forceCmp t 14 18 rfl (fun back => blockCmp p 3 18 14 9 rfl rfl u23 back v85)
  let v64 := forceCmp t 29 10 rfl (fun back => blockCmp p 10 29 14 18 rfl rfl back v88 u26)
  let v49 := forceCmp t 8 3 rfl (fun back => blockCmp p 3 8 28 9 rfl rfl back u83 v87)
  let v30 := forceCmp t 19 18 rfl (fun back => blockCmp p 8 3 18 19 rfl rfl v49 u23 back)
  let v4 := forceCmp t 19 10 rfl (fun back => blockCmp p 29 10 19 18 rfl rfl v64 back v30)
  let u81 := forceCmp t 8 27 rfl (fun back => blockCmp p 27 8 3 18 rfl rfl back v49 u23)
  let u52 := forceCmp t 8 23 rfl (fun back => c10 r t p back v4 u86 v87 v88 u81 u83)
  let u27 := forceCmp t 4 18 rfl (fun back => blockCmp p 8 3 18 4 rfl rfl v49 u23 back)
  let u57 := forceCmp t 4 23 rfl (fun back => blockCmp p 8 23 4 18 rfl rfl u52 back u27)
  let u22 := forceCmp t 13 18 rfl (fun back => blockCmp p 29 14 18 13 rfl rfl v88 u26 back)
  let u82 := forceCmp t 13 28 rfl (fun back => blockCmp p 29 28 13 18 rfl rfl v90 back u22)
  let v19 := forceCmp t 13 3 rfl (fun back => blockCmp p 3 13 28 9 rfl rfl back u82 v87)
  let v56 := forceCmp t 23 9 rfl (fun back => blockCmp p 13 28 9 23 rfl rfl u82 v87 back)
  let v53 := forceCmp t 23 3 rfl (fun back => blockCmp p 13 3 23 9 rfl rfl v19 back v56)
  let u25 := forceCmp t 4 14 rfl (fun back => blockCmp p 14 4 23 3 rfl rfl back u57 v53)
  let u79 := forceCmp t 8 13 rfl (fun back => blockCmp p 13 8 23 9 rfl rfl back u52 v56)
  let u20 := forceCmp t 13 17 rfl (fun back => blockCmp p 17 13 28 9 rfl rfl back u82 v87)
  let u16 := forceCmp t 12 17 rfl (fun back => blockCmp p 8 13 17 12 rfl rfl u79 u20 back)
  let u76 := forceCmp t 12 27 rfl (fun back => blockCmp p 8 27 12 17 rfl rfl u81 back u16)
  let v84 := forceCmp t 28 27 rfl (fun back => blockCmp p 12 27 28 9 rfl rfl u76 back v87)
  exact blockCmp p 4 14 28 27 rfl rfl u25 u86 v84

private theorem c12 (r : ℕ → ℕ) (t : Distinct r) (p : Blocked r) (v87 : r 28 < r 9) (v88 : r 29 < r 14) (v90 : r 29 < r 28) (v89 : r 29 < r 9) : False := by
  let u86 := forceCmp t 14 28 rfl (fun back => c8 r t p back v87 v90 v89 v88)
  let u83 := forceCmp t 8 28 rfl (fun back => c9 r t p back v87 v90 v88 v89)
  let v23 := forceCmp t 18 3 rfl (fun back => c11 r t p back u86 v87 v88 u83 v90)
  let v26 := forceCmp t 18 14 rfl (fun back => blockCmp p 29 14 18 3 rfl rfl v88 back v23)
  let u84 := forceCmp t 27 28 rfl (fun back => blockCmp p 18 14 28 27 rfl rfl v26 u86 back)
  let v76 := forceCmp t 27 12 rfl (fun back => blockCmp p 12 27 28 9 rfl rfl back u84 v87)
  let v85 := forceCmp t 14 9 rfl (fun back => cycleBad back u86 v87)
  let v24 := forceCmp t 18 17 rfl (fun back => blockCmp p 17 18 14 9 rfl rfl back v26 v85)
  let v22 := forceCmp t 18 13 rfl (fun back => blockCmp p 13 18 14 9 rfl rfl back v26 v85)
  let v82 := forceCmp t 28 13 rfl (fun back => blockCmp p 18 13 28 9 rfl rfl v22 back v87)
  let v25 := forceCmp t 14 4 rfl (fun back => blockCmp p 4 14 28 13 rfl rfl back u86 v82)
  let v66 := forceCmp t 29 25 rfl (fun back => blockCmp p 25 29 14 4 rfl rfl back v88 v25)
  let v78 := forceCmp t 27 26 rfl (fun back => blockCmp p 26 27 28 9 rfl rfl back u84 v87)
  let v56 := forceCmp t 23 9 rfl (fun back => blockCmp p 18 14 9 23 rfl rfl v26 v85 back)
  let v53 := forceCmp t 23 3 rfl (fun back => blockCmp p 18 3 23 9 rfl rfl v23 back v56)
  let u19 := forceCmp t 3 13 rfl (fun back => blockCmp p 29 28 13 3 rfl rfl v90 v82 back)
  let u60 := forceCmp t 23 24 rfl (fun back => blockCmp p 24 23 3 13 rfl rfl back v53 u19)
  let v65 := forceCmp t 29 5 rfl (fun back => blockCmp p 5 29 28 13 rfl rfl back v90 v82)
  let v59 := forceCmp t 24 4 rfl (fun back => blockCmp p 29 14 4 24 rfl rfl v88 v25 back)
  let v34 := forceCmp t 24 5 rfl (fun back => blockCmp p 29 5 24 4 rfl rfl v65 back v59)
  let v63 := forceCmp t 25 5 rfl (fun back => blockCmp p 23 24 5 25 rfl rfl u60 v34 back)
  let u72 := forceCmp t 25 26 rfl (fun back => blockCmp p 27 26 25 5 rfl rfl v78 back v63)
  let u74 := forceCmp t 12 26 rfl (fun back => blockCmp p 29 25 26 12 rfl rfl v66 u72 back)
  let u16 := forceCmp t 12 17 rfl (fun back => blockCmp p 18 17 12 26 rfl rfl v24 back u74)
  let v81 := forceCmp t 27 8 rfl (fun back => blockCmp p 8 27 12 17 rfl rfl back v76 u16)
  let v49 := forceCmp t 8 3 rfl (fun back => blockCmp p 3 8 28 9 rfl rfl back u83 v87)
  let v54 := forceCmp t 23 22 rfl (fun back => blockCmp p 22 23 24 5 rfl rfl back u60 v34)
  let u75 := forceCmp t 7 26 rfl (fun back => blockCmp p 29 25 26 7 rfl rfl v66 u72 back)
  let u46 := forceCmp t 7 22 rfl (fun back => blockCmp p 23 22 7 26 rfl rfl v54 back u75)
  let u51 := forceCmp t 3 22 rfl (fun back => blockCmp p 7 22 3 13 rfl rfl u46 back u19)
  let u21 := forceCmp t 3 17 rfl (fun back => blockCmp p 12 17 3 22 rfl rfl u16 back u51)
  exact blockCmp p 27 8 3 17 rfl rfl v81 v49 u21

private theorem c13 (r : ℕ → ℕ) (t : Distinct r) (p : Blocked r) (v85 : r 14 < r 9) (v53 : r 23 < r 3) (v24 : r 18 < r 17) (u84 : r 27 < r 28) (u83 : r 8 < r 28) (v89 : r 29 < r 9) (u87 : r 9 < r 28) (v26 : r 18 < r 14) : False := by
  let v58 := forceCmp t 24 9 rfl (fun back => blockCmp p 18 14 9 24 rfl rfl v26 v85 back)
  let v34 := forceCmp t 24 5 rfl (fun back => blockCmp p 5 24 9 28 rfl rfl back v58 u87)
  let v22 := forceCmp t 18 13 rfl (fun back => blockCmp p 13 18 14 9 rfl rfl back v26 v85)
  let u82 := forceCmp t 13 28 rfl (fun back => blockCmp p 24 9 28 13 rfl rfl v58 u87 back)
  let u30 := forceCmp t 18 19 rfl (fun back => blockCmp p 19 18 13 28 rfl rfl back v22 u82)
  let v27 := forceCmp t 18 4 rfl (fun back => blockCmp p 4 18 13 28 rfl rfl back v22 u82)
  let v55 := forceCmp t 9 4 rfl (fun back => blockCmp p 18 4 9 28 rfl rfl v27 back u87)
  let v64 := forceCmp t 29 10 rfl (fun back => blockCmp p 10 29 9 4 rfl rfl back v89 v55)
  let v29 := forceCmp t 19 4 rfl (fun back => blockCmp p 29 9 4 19 rfl rfl v89 v55 back)
  let v4 := forceCmp t 19 10 rfl (fun back => blockCmp p 29 10 19 4 rfl rfl v64 back v29)
  let u61 := forceCmp t 5 10 rfl (fun back => blockCmp p 18 19 10 5 rfl rfl u30 v4 back)
  let v60 := forceCmp t 24 23 rfl (fun back => blockCmp p 23 24 5 10 rfl rfl back v34 u61)
  let v56 := forceCmp t 23 9 rfl (fun back => blockCmp p 18 14 9 23 rfl rfl v26 v85 back)
  let v54 := forceCmp t 23 22 rfl (fun back => blockCmp p 22 23 9 28 rfl rfl back v56 u87)
  let u47 := forceCmp t 2 22 rfl (fun back => blockCmp p 24 23 22 2 rfl rfl v60 v54 back)
  let u17 := forceCmp t 2 17 rfl (fun back => blockCmp p 18 17 2 22 rfl rfl v24 back u47)
  let v21 := forceCmp t 17 3 rfl (fun back => blockCmp p 24 23 3 17 rfl rfl v60 v53 back)
  let u43 := forceCmp t 2 7 rfl (fun back => blockCmp p 7 2 17 3 rfl rfl back u17 v21)
  let u46 := forceCmp t 7 22 rfl (fun back => blockCmp p 24 23 22 7 rfl rfl v60 v54 back)
  let u52 := forceCmp t 8 23 rfl (fun back => blockCmp p 24 23 8 28 rfl rfl v60 back u83)
  let v57 := forceCmp t 23 4 rfl (fun back => blockCmp p 18 4 23 22 rfl rfl v27 back v54)
  let u79 := forceCmp t 8 13 rfl (fun back => blockCmp p 13 8 23 4 rfl rfl back u52 v57)
  let u20 := forceCmp t 13 17 rfl (fun back => blockCmp p 2 17 13 28 rfl rfl u17 back u82)
  let u16 := forceCmp t 12 17 rfl (fun back => blockCmp p 8 13 17 12 rfl rfl u79 u20 back)
  let v51 := forceCmp t 22 3 rfl (fun back => blockCmp p 12 17 3 22 rfl rfl u16 v21 back)
  let u77 := forceCmp t 7 27 rfl (fun back => blockCmp p 27 7 22 3 rfl rfl back u46 v51)
  exact blockCmp p 2 7 27 28 rfl rfl u43 u77 u84

private theorem c14 (r : ℕ → ℕ) (t : Distinct r) (p : Blocked r) (v53 : r 23 < r 3) (v23 : r 18 < r 3) (u83 : r 8 < r 28) (v88 : r 29 < r 14) (u86 : r 14 < r 28) (v89 : r 29 < r 9) (u87 : r 9 < r 28) : False := by
  let v56 := forceCmp t 23 9 rfl (fun back => blockCmp p 29 9 23 3 rfl rfl v89 back v53)
  let v26 := forceCmp t 18 14 rfl (fun back => blockCmp p 29 14 18 3 rfl rfl v88 back v23)
  let v24 := forceCmp t 18 17 rfl (fun back => blockCmp p 17 18 14 28 rfl rfl back v26 u86)
  let u84 := forceCmp t 27 28 rfl (fun back => blockCmp p 18 14 28 27 rfl rfl v26 u86 back)
  let u85 := forceCmp t 9 14 rfl (fun back => c13 r t p back v53 v24 u84 u83 v89 u87 v26)
  let v28 := forceCmp t 19 14 rfl (fun back => blockCmp p 23 9 14 19 rfl rfl v56 u85 back)
  let v4 := forceCmp t 19 10 rfl (fun back => blockCmp p 10 19 14 28 rfl rfl back v28 u86)
  let v52 := forceCmp t 23 8 rfl (fun back => blockCmp p 8 23 9 14 rfl rfl back v56 u85)
  let u60 := forceCmp t 23 24 rfl (fun back => blockCmp p 24 23 8 28 rfl rfl back v52 u83)
  let v57 := forceCmp t 23 4 rfl (fun back => blockCmp p 4 23 8 28 rfl rfl back v52 u83)
  let v5 := forceCmp t 19 0 rfl (fun back => blockCmp p 0 19 14 28 rfl rfl back v28 u86)
  let v29 := forceCmp t 19 4 rfl (fun back => blockCmp p 23 4 19 0 rfl rfl v57 back v5)
  let v55 := forceCmp t 9 4 rfl (fun back => blockCmp p 19 4 9 28 rfl rfl v29 back u87)
  let v65 := forceCmp t 29 5 rfl (fun back => blockCmp p 5 29 9 4 rfl rfl back v89 v55)
  let v25 := forceCmp t 14 4 rfl (fun back => blockCmp p 23 4 14 28 rfl rfl v57 back u86)
  let v59 := forceCmp t 24 4 rfl (fun back => blockCmp p 29 14 4 24 rfl rfl v88 v25 back)
  let v34 := forceCmp t 24 5 rfl (fun back => blockCmp p 29 5 24 4 rfl rfl v65 back v59)
  let v61 := forceCmp t 10 5 rfl (fun back => blockCmp p 23 24 5 10 rfl rfl u60 v34 back)
  let v30 := forceCmp t 19 18 rfl (fun back => blockCmp p 18 19 10 5 rfl rfl back v4 v61)
  let u82 := forceCmp t 13 28 rfl (fun back => blockCmp p 23 9 28 13 rfl rfl v56 u87 back)
  let u22 := forceCmp t 13 18 rfl (fun back => blockCmp p 19 18 13 28 rfl rfl v30 back u82)
  let v27 := forceCmp t 18 4 rfl (fun back => blockCmp p 23 4 18 17 rfl rfl v57 back v24)
  let u80 := forceCmp t 13 27 rfl (fun back => blockCmp p 27 13 18 4 rfl rfl back u22 v27)
  let v79 := forceCmp t 13 8 rfl (fun back => blockCmp p 8 13 18 4 rfl rfl back u22 v27)
  let v54 := forceCmp t 23 22 rfl (fun back => blockCmp p 22 23 9 28 rfl rfl back v56 u87)
  let u17 := forceCmp t 2 17 rfl (fun back => blockCmp p 19 18 17 2 rfl rfl v30 v24 back)
  let u47 := forceCmp t 2 22 rfl (fun back => blockCmp p 23 22 2 17 rfl rfl v54 back u17)
  let u50 := forceCmp t 8 22 rfl (fun back => blockCmp p 2 22 8 28 rfl rfl u47 back u83)
  let u46 := forceCmp t 7 22 rfl (fun back => blockCmp p 13 8 22 7 rfl rfl v79 u50 back)
  let u77 := forceCmp t 7 27 rfl (fun back => blockCmp p 13 27 7 22 rfl rfl u80 back u46)
  let v49 := forceCmp t 8 3 rfl (fun back => blockCmp p 18 3 8 28 rfl rfl v23 back u83)
  let u81 := forceCmp t 8 27 rfl (fun back => blockCmp p 7 27 8 3 rfl rfl u77 back v49)
  let v51 := forceCmp t 22 3 rfl (fun back => blockCmp p 19 18 3 22 rfl rfl v30 v23 back)
  let u13 := forceCmp t 2 12 rfl (fun back => blockCmp p 12 2 22 3 rfl rfl back u47 v51)
  let v76 := forceCmp t 27 12 rfl (fun back => blockCmp p 2 12 27 28 rfl rfl u13 back u84)
  let u16 := forceCmp t 12 17 rfl (fun back => blockCmp p 19 18 17 12 rfl rfl v30 v24 back)
  exact blockCmp p 8 27 12 17 rfl rfl u81 v76 u16

private theorem c15 (r : ℕ → ℕ) (t : Distinct r) (p : Blocked r) (u22 : r 13 < r 18) (_v64 : r 29 < r 10) (v89 : r 29 < r 9) (v24 : r 18 < r 17) (u85 : r 9 < r 14) (u86 : r 14 < r 28) (v34 : r 24 < r 5) (u53 : r 3 < r 23) (v23 : r 18 < r 3) : False := by
  let u30 := forceCmp t 18 19 rfl (fun back => blockCmp p 19 18 3 23 rfl rfl back v23 u53)
  let u6 := forceCmp t 15 19 rfl (fun back => blockCmp p 13 18 19 15 rfl rfl u22 u30 back)
  let u28 := forceCmp t 14 19 rfl (fun back => blockCmp p 15 19 14 28 rfl rfl u6 back u86)
  let u58 := forceCmp t 9 24 rfl (fun back => blockCmp p 24 9 14 19 rfl rfl back u85 u28)
  let u35 := forceCmp t 0 24 rfl (fun back => blockCmp p 29 9 24 0 rfl rfl v89 u58 back)
  let v60 := forceCmp t 24 23 rfl (fun back => blockCmp p 3 23 24 5 rfl rfl u53 back v34)
  let u3 := forceCmp t 0 15 rfl (fun back => blockCmp p 15 0 24 23 rfl rfl back u35 v60)
  let v19 := forceCmp t 13 3 rfl (fun back => cycleBad back u22 v23)
  let u57 := forceCmp t 4 23 rfl (fun back => blockCmp p 13 3 23 4 rfl rfl v19 u53 back)
  let u27 := forceCmp t 4 18 rfl (fun back => blockCmp p 13 18 4 23 rfl rfl u22 back u57)
  let u18 := forceCmp t 16 17 rfl (fun back => blockCmp p 4 18 17 16 rfl rfl u27 v24 back)
  let v12 := forceCmp t 16 15 rfl (fun back => blockCmp p 0 15 16 17 rfl rfl u3 back u18)
  let v14 := forceCmp t 16 12 rfl (fun back => blockCmp p 12 16 15 19 rfl rfl back v12 u6)
  let u87 := forceCmp t 9 28 rfl (fun back => cycleBad u85 u86 back)
  let v90 := forceCmp t 29 28 rfl (fun back => cycleBad u87 back v89)
  let u56 := forceCmp t 9 23 rfl (fun back => blockCmp p 3 23 9 14 rfl rfl u53 back u85)
  let u52 := forceCmp t 8 23 rfl (fun back => blockCmp p 29 9 23 8 rfl rfl v89 u56 back)
  let u83 := forceCmp t 8 28 rfl (fun back => blockCmp p 29 28 8 23 rfl rfl v90 back u52)
  let v49 := forceCmp t 8 3 rfl (fun back => blockCmp p 18 3 8 28 rfl rfl v23 back u83)
  let u16 := forceCmp t 12 17 rfl (fun back => blockCmp p 4 18 17 12 rfl rfl u27 v24 back)
  let u21 := forceCmp t 3 17 rfl (fun back => blockCmp p 12 17 3 23 rfl rfl u16 back u53)
  let u81 := forceCmp t 8 27 rfl (fun back => blockCmp p 27 8 3 17 rfl rfl back v49 u21)
  let u76 := forceCmp t 12 27 rfl (fun back => blockCmp p 8 27 12 17 rfl rfl u81 back u16)
  let v26 := forceCmp t 18 14 rfl (fun back => blockCmp p 9 14 18 3 rfl rfl u85 back v23)
  let u84 := forceCmp t 27 28 rfl (fun back => blockCmp p 18 14 28 27 rfl rfl v26 u86 back)
  exact blockCmp p 16 12 27 28 rfl rfl v14 u76 u84

private theorem c16 (r : ℕ → ℕ) (t : Distinct r) (p : Blocked r) (u55 : r 4 < r 9) (v22 : r 18 < r 13) (u87 : r 9 < r 28) : False := by
  let u27 := forceCmp t 4 18 rfl (fun back => blockCmp p 18 4 9 28 rfl rfl back u55 u87)
  let u82 := forceCmp t 13 28 rfl (fun back => blockCmp p 4 9 28 13 rfl rfl u55 u87 back)
  exact blockCmp p 4 18 13 28 rfl rfl u27 v22 u82

private theorem c17 (r : ℕ → ℕ) (t : Distinct r) (p : Blocked r) (v23 : r 18 < r 3) (u86 : r 14 < r 28) (v88 : r 29 < r 14) (v89 : r 29 < r 9) (u87 : r 9 < r 28) (u83 : r 8 < r 28) : False := by
  let u53 := forceCmp t 3 23 rfl (fun back => c14 r t p back v23 u83 v88 u86 v89 u87)
  let u56 := forceCmp t 9 23 rfl (fun back => blockCmp p 3 23 9 28 rfl rfl u53 back u87)
  let u54 := forceCmp t 22 23 rfl (fun back => blockCmp p 29 9 23 22 rfl rfl v89 u56 back)
  let v64 := forceCmp t 29 10 rfl (fun back => blockCmp p 10 29 9 23 rfl rfl back v89 u56)
  let v26 := forceCmp t 18 14 rfl (fun back => blockCmp p 29 14 18 3 rfl rfl v88 back v23)
  let v24 := forceCmp t 18 17 rfl (fun back => blockCmp p 17 18 14 28 rfl rfl back v26 u86)
  let u85 := forceCmp t 9 14 rfl (fun back => blockCmp p 18 14 9 23 rfl rfl v26 back u56)
  let v65 := forceCmp t 29 5 rfl (fun back => blockCmp p 5 29 9 23 rfl rfl back v89 u56)
  let v60 := forceCmp t 24 23 rfl (fun back => blockCmp p 18 3 23 24 rfl rfl v23 u53 back)
  let v34 := forceCmp t 24 5 rfl (fun back => blockCmp p 29 5 24 23 rfl rfl v65 back v60)
  let v22 := forceCmp t 18 13 rfl (fun back => c15 r t p back v64 v89 v24 u85 u86 v34 u53 v23)
  let v55 := forceCmp t 9 4 rfl (fun back => c16 r t p back v22 u87)
  let v29 := forceCmp t 19 4 rfl (fun back => blockCmp p 29 9 4 19 rfl rfl v89 v55 back)
  let v59 := forceCmp t 24 4 rfl (fun back => blockCmp p 19 4 24 5 rfl rfl v29 back v34)
  let v25 := forceCmp t 14 4 rfl (fun back => blockCmp p 24 4 14 28 rfl rfl v59 back u86)
  let v57 := forceCmp t 23 4 rfl (fun back => blockCmp p 29 14 4 23 rfl rfl v88 v25 back)
  let v47 := forceCmp t 22 2 rfl (fun back => blockCmp p 2 22 23 4 rfl rfl back u54 v57)
  let v51 := forceCmp t 22 3 rfl (fun back => blockCmp p 18 3 22 2 rfl rfl v23 back v47)
  let u19 := forceCmp t 3 13 rfl (fun back => blockCmp p 13 3 23 4 rfl rfl back u53 v57)
  let v4 := forceCmp t 19 10 rfl (fun back => blockCmp p 29 10 19 4 rfl rfl v64 back v29)
  let v28 := forceCmp t 19 14 rfl (fun back => blockCmp p 9 14 19 10 rfl rfl u85 back v4)
  let u82 := forceCmp t 13 28 rfl (fun back => blockCmp p 19 14 28 13 rfl rfl v28 u86 back)
  exact blockCmp p 22 3 13 28 rfl rfl v51 u19 u82

private theorem c18 (r : ℕ → ℕ) (t : Distinct r) (p : Blocked r) (v27 : r 18 < r 4) (v65 : r 29 < r 5) (u83 : r 8 < r 28) (u24 : r 17 < r 18) (u22 : r 13 < r 18) (u23 : r 3 < r 18) : False := by
  let v17 := forceCmp t 17 2 rfl (fun back => blockCmp p 2 17 18 4 rfl rfl back u24 v27)
  let v79 := forceCmp t 13 8 rfl (fun back => blockCmp p 8 13 18 4 rfl rfl back u22 v27)
  let v57 := forceCmp t 23 4 rfl (fun back => blockCmp p 17 18 4 23 rfl rfl u24 v27 back)
  let v52 := forceCmp t 23 8 rfl (fun back => blockCmp p 13 8 23 4 rfl rfl v79 back v57)
  let u49 := forceCmp t 3 8 rfl (fun back => blockCmp p 8 3 18 4 rfl rfl back u23 v27)
  let u21 := forceCmp t 3 17 rfl (fun back => blockCmp p 17 3 8 28 rfl rfl back u49 u83)
  let v16 := forceCmp t 17 12 rfl (fun back => blockCmp p 12 17 18 4 rfl rfl back u24 v27)
  let v76 := forceCmp t 27 12 rfl (fun back => blockCmp p 3 17 12 27 rfl rfl u21 v16 back)
  let v81 := forceCmp t 27 8 rfl (fun back => blockCmp p 23 8 27 12 rfl rfl v52 back v76)
  let u60 := forceCmp t 23 24 rfl (fun back => blockCmp p 24 23 8 28 rfl rfl back v52 u83)
  let v59 := forceCmp t 24 4 rfl (fun back => blockCmp p 17 18 4 24 rfl rfl u24 v27 back)
  let v34 := forceCmp t 24 5 rfl (fun back => blockCmp p 29 5 24 4 rfl rfl v65 back v59)
  let v54 := forceCmp t 23 22 rfl (fun back => blockCmp p 22 23 24 5 rfl rfl back u60 v34)
  let u73 := forceCmp t 7 12 rfl (fun back => blockCmp p 3 17 12 7 rfl rfl u21 v16 back)
  let u46 := forceCmp t 7 22 rfl (fun back => blockCmp p 23 22 7 12 rfl rfl v54 back u73)
  let u50 := forceCmp t 8 22 rfl (fun back => blockCmp p 7 22 8 28 rfl rfl u46 back u83)
  let u47 := forceCmp t 2 22 rfl (fun back => blockCmp p 27 8 22 2 rfl rfl v81 u50 back)
  let v20 := forceCmp t 17 13 rfl (fun back => blockCmp p 13 17 2 22 rfl rfl back v17 u47)
  exact blockCmp p 17 13 8 22 rfl rfl v20 v79 u50

private theorem c19 (r : ℕ → ℕ) (t : Distinct r) (p : Blocked r) (u30 : r 18 < r 19) (u54 : r 22 < r 23) (u83 : r 8 < r 28) (u24 : r 17 < r 18) (u22 : r 13 < r 18) (u23 : r 3 < r 18) : False := by
  let u80 := forceCmp t 13 27 rfl (fun back => blockCmp p 27 13 18 19 rfl rfl back u22 u30)
  let u49 := forceCmp t 3 8 rfl (fun back => blockCmp p 8 3 18 19 rfl rfl back u23 u30)
  let u21 := forceCmp t 3 17 rfl (fun back => blockCmp p 17 3 8 28 rfl rfl back u49 u83)
  let v16 := forceCmp t 17 12 rfl (fun back => blockCmp p 12 17 18 19 rfl rfl back u24 u30)
  let v76 := forceCmp t 27 12 rfl (fun back => blockCmp p 3 17 12 27 rfl rfl u21 v16 back)
  let u51 := forceCmp t 3 22 rfl (fun back => blockCmp p 22 3 18 19 rfl rfl back u23 u30)
  let v17 := forceCmp t 17 2 rfl (fun back => blockCmp p 2 17 18 19 rfl rfl back u24 u30)
  let v47 := forceCmp t 22 2 rfl (fun back => blockCmp p 17 2 22 23 rfl rfl v17 back u54)
  let v13 := forceCmp t 12 2 rfl (fun back => blockCmp p 3 22 2 12 rfl rfl u51 v47 back)
  exact blockCmp p 13 27 12 2 rfl rfl u80 v76 v13

private theorem c20 (r : ℕ → ℕ) (t : Distinct r) (p : Blocked r) (u53 : r 3 < r 23) (u86 : r 14 < r 28) (u83 : r 8 < r 28) (v88 : r 29 < r 14) (v89 : r 29 < r 9) (u87 : r 9 < r 28) : False := by
  let u56 := forceCmp t 9 23 rfl (fun back => blockCmp p 3 23 9 28 rfl rfl u53 back u87)
  let v65 := forceCmp t 29 5 rfl (fun back => blockCmp p 5 29 9 23 rfl rfl back v89 u56)
  let u54 := forceCmp t 22 23 rfl (fun back => blockCmp p 29 9 23 22 rfl rfl v89 u56 back)
  let u23 := forceCmp t 3 18 rfl (fun back => c17 r t p back u86 v88 v89 u87 u83)
  let u26 := forceCmp t 14 18 rfl (fun back => blockCmp p 3 18 14 28 rfl rfl u23 back u86)
  let u24 := forceCmp t 17 18 rfl (fun back => blockCmp p 29 14 18 17 rfl rfl v88 u26 back)
  let u22 := forceCmp t 13 18 rfl (fun back => blockCmp p 29 14 18 13 rfl rfl v88 u26 back)
  let u27 := forceCmp t 4 18 rfl (fun back => c18 r t p back v65 u83 u24 u22 u23)
  let u57 := forceCmp t 4 23 rfl (fun back => blockCmp p 22 23 4 18 rfl rfl u54 back u27)
  let u25 := forceCmp t 4 14 rfl (fun back => blockCmp p 29 14 4 23 rfl rfl v88 back u57)
  let u59 := forceCmp t 4 24 rfl (fun back => blockCmp p 24 4 14 28 rfl rfl back u25 u86)
  let u55 := forceCmp t 4 9 rfl (fun back => blockCmp p 29 9 4 18 rfl rfl v89 back u27)
  let u29 := forceCmp t 4 19 rfl (fun back => blockCmp p 19 4 9 28 rfl rfl back u55 u87)
  let v64 := forceCmp t 29 10 rfl (fun back => blockCmp p 10 29 9 23 rfl rfl back v89 u56)
  let v30 := forceCmp t 19 18 rfl (fun back => c19 r t p back u54 u83 u24 u22 u23)
  let v4 := forceCmp t 19 10 rfl (fun back => blockCmp p 29 10 19 18 rfl rfl v64 back v30)
  let u61 := forceCmp t 5 10 rfl (fun back => blockCmp p 4 19 10 5 rfl rfl u29 v4 back)
  let u34 := forceCmp t 5 24 rfl (fun back => blockCmp p 4 24 5 10 rfl rfl u59 back u61)
  let u60 := forceCmp t 23 24 rfl (fun back => blockCmp p 29 5 24 23 rfl rfl v65 u34 back)
  let u21 := forceCmp t 3 17 rfl (fun back => blockCmp p 17 3 23 24 rfl rfl back u53 u60)
  let v47 := forceCmp t 22 2 rfl (fun back => blockCmp p 2 22 23 24 rfl rfl back u54 u60)
  let v17 := forceCmp t 17 2 rfl (fun back => blockCmp p 22 2 17 18 rfl rfl v47 back u24)
  let u49 := forceCmp t 3 8 rfl (fun back => blockCmp p 8 3 17 2 rfl rfl back u21 v17)
  let u52 := forceCmp t 8 23 rfl (fun back => blockCmp p 29 9 23 8 rfl rfl v89 u56 back)
  let u79 := forceCmp t 8 13 rfl (fun back => blockCmp p 13 8 23 24 rfl rfl back u52 u60)
  let u50 := forceCmp t 8 22 rfl (fun back => blockCmp p 22 8 13 18 rfl rfl back u79 u22)
  let u51 := forceCmp t 3 22 rfl (fun back => cycleBad u49 u50 back)
  let v46 := forceCmp t 22 7 rfl (fun back => blockCmp p 7 22 23 24 rfl rfl back u54 u60)
  let u81 := forceCmp t 8 27 rfl (fun back => blockCmp p 27 8 22 2 rfl rfl back u50 v47)
  let u77 := forceCmp t 7 27 rfl (fun back => blockCmp p 3 8 27 7 rfl rfl u49 u81 back)
  exact blockCmp p 3 22 7 27 rfl rfl u51 v46 u77

private theorem c21 (r : ℕ → ℕ) (t : Distinct r) (p : Blocked r) (u86 : r 14 < r 28) (u83 : r 8 < r 28) (u87 : r 9 < r 28) (v88 : r 29 < r 14) (v89 : r 29 < r 9) : False := by
  let v53 := forceCmp t 23 3 rfl (fun back => c20 r t p back u86 u83 v88 v89 u87)
  let v90 := forceCmp t 29 28 rfl (fun back => cycleBad u87 back v89)
  let u23 := forceCmp t 3 18 rfl (fun back => c17 r t p back u86 v88 v89 u87 u83)
  let u26 := forceCmp t 14 18 rfl (fun back => blockCmp p 3 18 14 28 rfl rfl u23 back u86)
  let u22 := forceCmp t 13 18 rfl (fun back => blockCmp p 29 14 18 13 rfl rfl v88 u26 back)
  let u82 := forceCmp t 13 28 rfl (fun back => blockCmp p 29 28 13 18 rfl rfl v90 back u22)
  let v19 := forceCmp t 13 3 rfl (fun back => blockCmp p 23 3 13 28 rfl rfl v53 back u82)
  let v65 := forceCmp t 29 5 rfl (fun back => blockCmp p 5 29 14 18 rfl rfl back v88 u26)
  let u24 := forceCmp t 17 18 rfl (fun back => blockCmp p 29 14 18 17 rfl rfl v88 u26 back)
  let u27 := forceCmp t 4 18 rfl (fun back => c18 r t p back v65 u83 u24 u22 u23)
  let u55 := forceCmp t 4 9 rfl (fun back => blockCmp p 29 9 4 18 rfl rfl v89 back u27)
  let u29 := forceCmp t 4 19 rfl (fun back => blockCmp p 19 4 9 28 rfl rfl back u55 u87)
  let v64 := forceCmp t 29 10 rfl (fun back => blockCmp p 10 29 14 18 rfl rfl back v88 u26)
  let v30 := forceCmp t 19 18 rfl (fun back => blockCmp p 23 3 18 19 rfl rfl v53 u23 back)
  let v4 := forceCmp t 19 10 rfl (fun back => blockCmp p 29 10 19 18 rfl rfl v64 back v30)
  let u57 := forceCmp t 4 23 rfl (fun back => blockCmp p 23 4 19 10 rfl rfl back u29 v4)
  let v56 := forceCmp t 23 9 rfl (fun back => blockCmp p 29 9 23 3 rfl rfl v89 back v53)
  let v54 := forceCmp t 23 22 rfl (fun back => blockCmp p 22 23 9 28 rfl rfl back v56 u87)
  let u48 := forceCmp t 21 22 rfl (fun back => blockCmp p 4 23 22 21 rfl rfl u57 v54 back)
  let u51 := forceCmp t 3 22 rfl (fun back => blockCmp p 21 22 3 18 rfl rfl u48 back u23)
  let u80 := forceCmp t 13 27 rfl (fun back => blockCmp p 27 13 3 22 rfl rfl back v19 u51)
  let u46 := forceCmp t 7 22 rfl (fun back => blockCmp p 4 23 22 7 rfl rfl u57 v54 back)
  let u77 := forceCmp t 7 27 rfl (fun back => blockCmp p 13 27 7 22 rfl rfl u80 back u46)
  let u84 := forceCmp t 27 28 rfl (fun back => blockCmp p 23 9 28 27 rfl rfl v56 u87 back)
  let u44 := forceCmp t 7 21 rfl (fun back => blockCmp p 21 7 27 28 rfl rfl back u77 u84)
  let u59 := forceCmp t 4 24 rfl (fun back => blockCmp p 24 4 19 10 rfl rfl back u29 v4)
  let u61 := forceCmp t 5 10 rfl (fun back => blockCmp p 4 19 10 5 rfl rfl u29 v4 back)
  let u34 := forceCmp t 5 24 rfl (fun back => blockCmp p 4 24 5 10 rfl rfl u59 back u61)
  let u58 := forceCmp t 9 24 rfl (fun back => blockCmp p 5 24 9 28 rfl rfl u34 back u87)
  let u36 := forceCmp t 20 24 rfl (fun back => blockCmp p 29 9 24 20 rfl rfl v89 u58 back)
  let u42 := forceCmp t 20 21 rfl (fun back => blockCmp p 7 21 20 24 rfl rfl u44 back u36)
  let v33 := forceCmp t 20 0 rfl (fun back => blockCmp p 0 20 21 22 rfl rfl back u42 u48)
  let v85 := forceCmp t 14 9 rfl (fun back => blockCmp p 23 9 14 18 rfl rfl v56 back u26)
  let u28 := forceCmp t 14 19 rfl (fun back => blockCmp p 19 14 9 24 rfl rfl back v85 u58)
  let u5 := forceCmp t 0 19 rfl (fun back => blockCmp p 29 14 19 0 rfl rfl v88 u28 back)
  exact blockCmp p 20 0 19 18 rfl rfl v33 u5 v30

private theorem c22 (r : ℕ → ℕ) (t : Distinct r) (p : Blocked r) (u22 : r 13 < r 18) (u53 : r 3 < r 23) (v23 : r 18 < r 3) (u50 : r 8 < r 22) (v86 : r 28 < r 14) (u57 : r 4 < r 23) (v26 : r 18 < r 14) (u87 : r 9 < r 28) : False := by
  let v19 := forceCmp t 13 3 rfl (fun back => cycleBad back u22 v23)
  let u80 := forceCmp t 13 27 rfl (fun back => blockCmp p 27 13 3 23 rfl rfl back v19 u53)
  let v79 := forceCmp t 13 8 rfl (fun back => blockCmp p 8 13 18 14 rfl rfl back u22 v26)
  let u46 := forceCmp t 7 22 rfl (fun back => blockCmp p 13 8 22 7 rfl rfl v79 u50 back)
  let u77 := forceCmp t 7 27 rfl (fun back => blockCmp p 13 27 7 22 rfl rfl u80 back u46)
  let u27 := forceCmp t 4 18 rfl (fun back => blockCmp p 13 18 4 23 rfl rfl u22 back u57)
  let u55 := forceCmp t 4 9 rfl (fun back => blockCmp p 9 4 18 3 rfl rfl back u27 v23)
  let u84 := forceCmp t 27 28 rfl (fun back => blockCmp p 4 9 28 27 rfl rfl u55 u87 back)
  exact blockCmp p 7 27 28 14 rfl rfl u77 u84 v86

private theorem c23 (r : ℕ → ℕ) (t : Distinct r) (p : Blocked r) (u83 : r 8 < r 28) (u87 : r 9 < r 28) (v89 : r 29 < r 9) (v88 : r 29 < r 14) : False := by
  let v86 := forceCmp t 28 14 rfl (fun back => c21 r t p back u83 u87 v88 v89)
  let u52 := forceCmp t 8 23 rfl (fun back => blockCmp p 23 8 28 14 rfl rfl back u83 v86)
  let u85 := forceCmp t 9 14 rfl (fun back => cycleBad u87 v86 back)
  let u56 := forceCmp t 9 23 rfl (fun back => blockCmp p 8 23 9 14 rfl rfl u52 back u85)
  let v65 := forceCmp t 29 5 rfl (fun back => blockCmp p 5 29 9 23 rfl rfl back v89 u56)
  let v49 := forceCmp t 8 3 rfl (fun back => blockCmp p 3 8 28 14 rfl rfl back u83 v86)
  let v26 := forceCmp t 18 14 rfl (fun back => blockCmp p 8 28 14 18 rfl rfl u83 v86 back)
  let v23 := forceCmp t 18 3 rfl (fun back => blockCmp p 8 3 18 14 rfl rfl v49 back v26)
  let u53 := forceCmp t 3 23 rfl (fun back => blockCmp p 29 9 23 3 rfl rfl v89 u56 back)
  let v60 := forceCmp t 24 23 rfl (fun back => blockCmp p 18 3 23 24 rfl rfl v23 u53 back)
  let v34 := forceCmp t 24 5 rfl (fun back => blockCmp p 29 5 24 23 rfl rfl v65 back v60)
  let v66 := forceCmp t 29 25 rfl (fun back => blockCmp p 25 29 9 23 rfl rfl back v89 u56)
  let u30 := forceCmp t 18 19 rfl (fun back => blockCmp p 19 18 3 23 rfl rfl back v23 u53)
  let u50 := forceCmp t 8 22 rfl (fun back => blockCmp p 22 8 28 14 rfl rfl back u83 v86)
  let u25 := forceCmp t 4 14 rfl (fun back => blockCmp p 8 28 14 4 rfl rfl u83 v86 back)
  let u57 := forceCmp t 4 23 rfl (fun back => blockCmp p 8 23 4 14 rfl rfl u52 back u25)
  let v22 := forceCmp t 18 13 rfl (fun back => c22 r t p back u53 v23 u50 v86 u57 v26 u87)
  let v55 := forceCmp t 9 4 rfl (fun back => c16 r t p back v22 u87)
  let v29 := forceCmp t 19 4 rfl (fun back => blockCmp p 29 9 4 19 rfl rfl v89 v55 back)
  let v6 := forceCmp t 19 15 rfl (fun back => blockCmp p 15 19 4 23 rfl rfl back v29 u57)
  let u8 := forceCmp t 11 15 rfl (fun back => blockCmp p 18 19 15 11 rfl rfl u30 v6 back)
  let u68 := forceCmp t 11 25 rfl (fun back => blockCmp p 29 25 11 15 rfl rfl v66 back u8)
  let v59 := forceCmp t 24 4 rfl (fun back => blockCmp p 19 4 24 5 rfl rfl v29 back v34)
  let v36 := forceCmp t 24 20 rfl (fun back => blockCmp p 20 24 4 14 rfl rfl back v59 u25)
  let u9 := forceCmp t 1 15 rfl (fun back => blockCmp p 18 19 15 1 rfl rfl u30 v6 back)
  let u39 := forceCmp t 1 20 rfl (fun back => blockCmp p 24 20 1 15 rfl rfl v36 back u9)
  let v64 := forceCmp t 29 10 rfl (fun back => blockCmp p 10 29 9 23 rfl rfl back v89 u56)
  let v4 := forceCmp t 19 10 rfl (fun back => blockCmp p 29 10 19 4 rfl rfl v64 back v29)
  let u61 := forceCmp t 5 10 rfl (fun back => blockCmp p 18 19 10 5 rfl rfl u30 v4 back)
  let u32 := forceCmp t 5 20 rfl (fun back => blockCmp p 1 20 5 10 rfl rfl u39 back u61)
  let u63 := forceCmp t 5 25 rfl (fun back => blockCmp p 11 25 5 20 rfl rfl u68 back u32)
  let v2 := forceCmp t 15 10 rfl (fun back => blockCmp p 24 5 10 15 rfl rfl v34 u61 back)
  let u37 := forceCmp t 1 6 rfl (fun back => blockCmp p 6 1 15 10 rfl rfl back u9 v2)
  let v62 := forceCmp t 25 10 rfl (fun back => blockCmp p 18 19 10 25 rfl rfl u30 v4 back)
  let v69 := forceCmp t 25 6 rfl (fun back => blockCmp p 1 6 25 10 rfl rfl u37 back v62)
  exact blockCmp p 24 5 25 6 rfl rfl v34 u63 v69

private theorem c24 (r : ℕ → ℕ) (t : Distinct r) (p : Blocked r) (v22 : r 18 < r 13) (v54 : r 23 < r 22) (v66 : r 29 < r 25) (v19 : r 13 < r 3) (u84 : r 27 < r 28) (v4 : r 19 < r 10) (v83 : r 28 < r 8) (u82 : r 13 < r 28) (v88 : r 29 < r 14) : False := by
  let v23 := forceCmp t 18 3 rfl (fun back => cycleBad back v22 v19)
  let v26 := forceCmp t 18 14 rfl (fun back => blockCmp p 29 14 18 3 rfl rfl v88 back v23)
  let v86 := forceCmp t 28 14 rfl (fun back => blockCmp p 18 14 28 8 rfl rfl v26 back v83)
  let v77 := forceCmp t 27 7 rfl (fun back => blockCmp p 7 27 28 14 rfl rfl back u84 v86)
  let v78 := forceCmp t 27 26 rfl (fun back => blockCmp p 26 27 28 14 rfl rfl back u84 v86)
  let v79 := forceCmp t 13 8 rfl (fun back => cycleBad back u82 v83)
  let u30 := forceCmp t 18 19 rfl (fun back => blockCmp p 19 18 13 8 rfl rfl back v22 v79)
  let v62 := forceCmp t 25 10 rfl (fun back => blockCmp p 18 19 10 25 rfl rfl u30 v4 back)
  let u72 := forceCmp t 25 26 rfl (fun back => blockCmp p 27 26 25 10 rfl rfl v78 back v62)
  let u75 := forceCmp t 7 26 rfl (fun back => blockCmp p 29 25 26 7 rfl rfl v66 u72 back)
  let u46 := forceCmp t 7 22 rfl (fun back => blockCmp p 23 22 7 26 rfl rfl v54 back u75)
  let v80 := forceCmp t 27 13 rfl (fun back => blockCmp p 18 13 27 7 rfl rfl v22 back v77)
  let v51 := forceCmp t 22 3 rfl (fun back => blockCmp p 27 13 3 22 rfl rfl v80 v19 back)
  exact blockCmp p 27 7 22 3 rfl rfl v77 u46 v51

private theorem c25 (r : ℕ → ℕ) (t : Distinct r) (p : Blocked r) (v88 : r 29 < r 14) (v89 : r 29 < r 9) (v90 : r 29 < r 28) : False := by
  let u87 := forceCmp t 9 28 rfl (fun back => c12 r t p back v88 v90 v89)
  let v83 := forceCmp t 28 8 rfl (fun back => c23 r t p back u87 v89 v88)
  let v52 := forceCmp t 23 8 rfl (fun back => blockCmp p 29 28 8 23 rfl rfl v90 v83 back)
  let v56 := forceCmp t 23 9 rfl (fun back => blockCmp p 29 9 23 8 rfl rfl v89 back v52)
  let u58 := forceCmp t 9 24 rfl (fun back => blockCmp p 24 9 28 8 rfl rfl back u87 v83)
  let v55 := forceCmp t 9 4 rfl (fun back => blockCmp p 4 9 28 8 rfl rfl back u87 v83)
  let v65 := forceCmp t 29 5 rfl (fun back => blockCmp p 5 29 9 4 rfl rfl back v89 v55)
  let v54 := forceCmp t 23 22 rfl (fun back => blockCmp p 22 23 9 28 rfl rfl back v56 u87)
  let v66 := forceCmp t 29 25 rfl (fun back => blockCmp p 25 29 9 4 rfl rfl back v89 v55)
  let v53 := forceCmp t 23 3 rfl (fun back => blockCmp p 3 23 9 28 rfl rfl back v56 u87)
  let u82 := forceCmp t 13 28 rfl (fun back => blockCmp p 23 9 28 13 rfl rfl v56 u87 back)
  let v19 := forceCmp t 13 3 rfl (fun back => blockCmp p 23 3 13 28 rfl rfl v53 back u82)
  let u84 := forceCmp t 27 28 rfl (fun back => blockCmp p 23 9 28 27 rfl rfl v56 u87 back)
  let v64 := forceCmp t 29 10 rfl (fun back => blockCmp p 10 29 28 8 rfl rfl back v90 v83)
  let v29 := forceCmp t 19 4 rfl (fun back => blockCmp p 29 9 4 19 rfl rfl v89 v55 back)
  let v4 := forceCmp t 19 10 rfl (fun back => blockCmp p 29 10 19 4 rfl rfl v64 back v29)
  let u22 := forceCmp t 13 18 rfl (fun back => c24 r t p back v54 v66 v19 u84 v4 v83 u82 v88)
  let v27 := forceCmp t 18 4 rfl (fun back => blockCmp p 29 9 4 18 rfl rfl v89 v55 back)
  let v59 := forceCmp t 24 4 rfl (fun back => blockCmp p 13 18 4 24 rfl rfl u22 v27 back)
  let v34 := forceCmp t 24 5 rfl (fun back => blockCmp p 29 5 24 4 rfl rfl v65 back v59)
  let u85 := forceCmp t 9 14 rfl (fun back => blockCmp p 14 9 24 5 rfl rfl back u58 v34)
  let u35 := forceCmp t 0 24 rfl (fun back => blockCmp p 29 9 24 0 rfl rfl v89 u58 back)
  let v25 := forceCmp t 14 4 rfl (fun back => blockCmp p 0 24 4 14 rfl rfl u35 v59 back)
  let u86 := forceCmp t 14 28 rfl (fun back => blockCmp p 13 28 14 4 rfl rfl u82 back v25)
  let u26 := forceCmp t 14 18 rfl (fun back => blockCmp p 18 14 28 8 rfl rfl back u86 v83)
  exact blockCmp p 23 9 14 18 rfl rfl v56 u85 u26

private theorem c26 (r : ℕ → ℕ) (t : Distinct r) (p : Blocked r) (v83 : r 28 < r 8) (u22 : r 13 < r 18) (v89 : r 29 < r 9) (v90 : r 29 < r 28) : False := by
  let v64 := forceCmp t 29 10 rfl (fun back => blockCmp p 10 29 28 8 rfl rfl back v90 v83)
  let u88 := forceCmp t 14 29 rfl (fun back => c25 r t p back v89 v90)
  let u86 := forceCmp t 14 28 rfl (fun back => cycleBad u88 v90 back)
  let v25 := forceCmp t 14 4 rfl (fun back => blockCmp p 4 14 28 8 rfl rfl back u86 v83)
  let v65 := forceCmp t 29 5 rfl (fun back => blockCmp p 5 29 28 8 rfl rfl back v90 v83)
  let v34 := forceCmp t 24 5 rfl (fun back => blockCmp p 14 29 5 24 rfl rfl u88 v65 back)
  let v59 := forceCmp t 24 4 rfl (fun back => blockCmp p 14 4 24 5 rfl rfl v25 back v34)
  let u28 := forceCmp t 14 19 rfl (fun back => blockCmp p 19 14 28 8 rfl rfl back u86 v83)
  let u31 := forceCmp t 0 5 rfl (fun back => blockCmp p 14 29 5 0 rfl rfl u88 v65 back)
  let u5 := forceCmp t 0 19 rfl (fun back => blockCmp p 14 19 0 5 rfl rfl u28 back u31)
  let u82 := forceCmp t 13 28 rfl (fun back => blockCmp p 29 28 13 18 rfl rfl v90 back u22)
  let v85 := forceCmp t 14 9 rfl (fun back => cycleBad back u88 v89)
  let v58 := forceCmp t 24 9 rfl (fun back => blockCmp p 14 9 24 5 rfl rfl v85 back v34)
  let v87 := forceCmp t 28 9 rfl (fun back => blockCmp p 24 9 28 8 rfl rfl v58 back v83)
  let u55 := forceCmp t 4 9 rfl (fun back => blockCmp p 13 28 9 4 rfl rfl u82 v87 back)
  let u29 := forceCmp t 4 19 rfl (fun back => blockCmp p 0 19 4 9 rfl rfl u5 back u55)
  let u4 := forceCmp t 10 19 rfl (fun back => blockCmp p 24 4 19 10 rfl rfl v59 u29 back)
  let v19 := forceCmp t 13 3 rfl (fun back => blockCmp p 3 13 28 9 rfl rfl back u82 v87)
  let v52 := forceCmp t 23 8 rfl (fun back => blockCmp p 29 28 8 23 rfl rfl v90 v83 back)
  let v57 := forceCmp t 23 4 rfl (fun back => blockCmp p 14 4 23 8 rfl rfl v25 back v52)
  let v53 := forceCmp t 23 3 rfl (fun back => blockCmp p 13 3 23 4 rfl rfl v19 back v57)
  let u26 := forceCmp t 14 18 rfl (fun back => blockCmp p 18 14 28 8 rfl rfl back u86 v83)
  let u49 := forceCmp t 3 8 rfl (fun back => blockCmp p 29 28 8 3 rfl rfl v90 v83 back)
  let u23 := forceCmp t 3 18 rfl (fun back => blockCmp p 14 18 3 8 rfl rfl u26 back u49)
  let v30 := forceCmp t 19 18 rfl (fun back => blockCmp p 23 3 18 19 rfl rfl v53 u23 back)
  exact blockCmp p 29 10 19 18 rfl rfl v64 u4 v30

private theorem c27 (r : ℕ → ℕ) (t : Distinct r) (p : Blocked r) (v34 : r 24 < r 5) (u27 : r 4 < r 18) (v30 : r 19 < r 18) (u88 : r 14 < r 29) (v90 : r 29 < r 28) : False := by
  let v65 := forceCmp t 29 5 rfl (fun back => blockCmp p 24 5 29 28 rfl rfl v34 back v90)
  let v25 := forceCmp t 14 4 rfl (fun back => blockCmp p 4 14 29 5 rfl rfl back u88 v65)
  let v59 := forceCmp t 24 4 rfl (fun back => blockCmp p 14 4 24 5 rfl rfl v25 back v34)
  let v35 := forceCmp t 24 0 rfl (fun back => blockCmp p 0 24 4 18 rfl rfl back v59 u27)
  let u28 := forceCmp t 14 19 rfl (fun back => blockCmp p 19 14 29 5 rfl rfl back u88 v65)
  let u31 := forceCmp t 0 5 rfl (fun back => blockCmp p 14 29 5 0 rfl rfl u88 v65 back)
  let u5 := forceCmp t 0 19 rfl (fun back => blockCmp p 14 19 0 5 rfl rfl u28 back u31)
  exact blockCmp p 24 0 19 18 rfl rfl v35 u5 v30

private theorem c28 (r : ℕ → ℕ) (t : Distinct r) (p : Blocked r) (v87 : r 28 < r 9) (u60 : r 23 < r 24) (v5 : r 19 < r 0) (u23 : r 3 < r 18) (u84 : r 27 < r 28) (u83 : r 8 < r 28) : False := by
  let v49 := forceCmp t 8 3 rfl (fun back => blockCmp p 3 8 28 9 rfl rfl back u83 v87)
  let u81 := forceCmp t 8 27 rfl (fun back => blockCmp p 27 8 3 18 rfl rfl back v49 u23)
  let v77 := forceCmp t 27 7 rfl (fun back => blockCmp p 7 27 28 9 rfl rfl back u84 v87)
  let u52 := forceCmp t 8 23 rfl (fun back => blockCmp p 23 8 27 7 rfl rfl back u81 v77)
  let v58 := forceCmp t 24 9 rfl (fun back => blockCmp p 8 28 9 24 rfl rfl u83 v87 back)
  let v35 := forceCmp t 24 0 rfl (fun back => blockCmp p 19 0 24 9 rfl rfl v5 back v58)
  exact blockCmp p 8 23 24 0 rfl rfl u52 u60 v35

private theorem c29 (r : ℕ → ℕ) (t : Distinct r) (p : Blocked r) (v53 : r 23 < r 3) (v5 : r 19 < r 0) (v89 : r 29 < r 9) (u88 : r 14 < r 29) (u34 : r 5 < r 24) (_u55 : r 4 < r 9) (u23 : r 3 < r 18) (u84 : r 27 < r 28) (u83 : r 8 < r 28) : False := by
  let u60 := forceCmp t 23 24 rfl (fun back => blockCmp p 24 23 3 18 rfl rfl back v53 u23)
  let u87 := forceCmp t 9 28 rfl (fun back => c28 r t p back u60 v5 u23 u84 u83)
  let u58 := forceCmp t 9 24 rfl (fun back => blockCmp p 5 24 9 28 rfl rfl u34 back u87)
  let u35 := forceCmp t 0 24 rfl (fun back => blockCmp p 29 9 24 0 rfl rfl v89 u58 back)
  let v28 := forceCmp t 19 14 rfl (fun back => blockCmp p 14 19 0 24 rfl rfl back v5 u35)
  let v85 := forceCmp t 14 9 rfl (fun back => cycleBad back u88 v89)
  exact blockCmp p 19 14 9 24 rfl rfl v28 v85 u58

private theorem c30 (r : ℕ → ℕ) (t : Distinct r) (p : Blocked r) (u27 : r 4 < r 18) (u23 : r 3 < r 18) (v89 : r 29 < r 9) (u82 : r 13 < r 28) (u83 : r 8 < r 28) (v30 : r 19 < r 18) (v90 : r 29 < r 28) : False := by
  let u88 := forceCmp t 14 29 rfl (fun back => c25 r t p back v89 v90)
  let u34 := forceCmp t 5 24 rfl (fun back => c27 r t p back u27 v30 u88 v90)
  let u65 := forceCmp t 5 29 rfl (fun back => blockCmp p 14 29 5 24 rfl rfl u88 back u34)
  let v31 := forceCmp t 5 0 rfl (fun back => blockCmp p 0 5 29 9 rfl rfl back u65 v89)
  let v5 := forceCmp t 19 0 rfl (fun back => blockCmp p 5 0 19 18 rfl rfl v31 back v30)
  let u55 := forceCmp t 4 9 rfl (fun back => blockCmp p 29 9 4 18 rfl rfl v89 back u27)
  let u84 := forceCmp t 27 28 rfl (fun back => blockCmp p 5 29 28 27 rfl rfl u65 v90 back)
  let u53 := forceCmp t 3 23 rfl (fun back => c29 r t p back v5 v89 u88 u34 u55 u23 u84 u83)
  let v56 := forceCmp t 23 9 rfl (fun back => blockCmp p 5 29 9 23 rfl rfl u65 v89 back)
  let v87 := forceCmp t 28 9 rfl (fun back => blockCmp p 3 23 9 28 rfl rfl u53 v56 back)
  let v19 := forceCmp t 13 3 rfl (fun back => blockCmp p 3 13 28 9 rfl rfl back u82 v87)
  exact blockCmp p 13 3 23 9 rfl rfl v19 u53 v56

private theorem c31 (r : ℕ → ℕ) (t : Distinct r) (p : Blocked r) (u23 : r 3 < r 18) (v30 : r 19 < r 18) (v89 : r 29 < r 9) (u22 : r 13 < r 18) (v90 : r 29 < r 28) : False := by
  let u88 := forceCmp t 14 29 rfl (fun back => c25 r t p back v89 v90)
  let v85 := forceCmp t 14 9 rfl (fun back => cycleBad back u88 v89)
  let u82 := forceCmp t 13 28 rfl (fun back => blockCmp p 29 28 13 18 rfl rfl v90 back u22)
  let u83 := forceCmp t 8 28 rfl (fun back => c26 r t p back u22 v89 v90)
  let v27 := forceCmp t 18 4 rfl (fun back => c30 r t p back u23 v89 u82 u83 v30 v90)
  let v79 := forceCmp t 13 8 rfl (fun back => blockCmp p 8 13 18 4 rfl rfl back u22 v27)
  let v57 := forceCmp t 23 4 rfl (fun back => blockCmp p 13 18 4 23 rfl rfl u22 v27 back)
  let v52 := forceCmp t 23 8 rfl (fun back => blockCmp p 13 8 23 4 rfl rfl v79 back v57)
  let u60 := forceCmp t 23 24 rfl (fun back => blockCmp p 24 23 8 28 rfl rfl back v52 u83)
  let v55 := forceCmp t 9 4 rfl (fun back => blockCmp p 3 18 4 9 rfl rfl u23 v27 back)
  let v64 := forceCmp t 29 10 rfl (fun back => blockCmp p 10 29 9 4 rfl rfl back v89 v55)
  let u1 := forceCmp t 0 10 rfl (fun back => blockCmp p 14 29 10 0 rfl rfl u88 v64 back)
  let u35 := forceCmp t 0 24 rfl (fun back => blockCmp p 23 24 0 10 rfl rfl u60 back u1)
  let u87 := forceCmp t 9 28 rfl (fun back => blockCmp p 8 28 9 4 rfl rfl u83 back v55)
  let u58 := forceCmp t 9 24 rfl (fun back => blockCmp p 0 24 9 28 rfl rfl u35 back u87)
  let v65 := forceCmp t 29 5 rfl (fun back => blockCmp p 5 29 9 4 rfl rfl back v89 v55)
  let v59 := forceCmp t 24 4 rfl (fun back => blockCmp p 3 18 4 24 rfl rfl u23 v27 back)
  let v34 := forceCmp t 24 5 rfl (fun back => blockCmp p 29 5 24 4 rfl rfl v65 back v59)
  exact blockCmp p 14 9 24 5 rfl rfl v85 u58 v34

private theorem c32 (r : ℕ → ℕ) (t : Distinct r) (p : Blocked r) (v65 : r 29 < r 5) (v5 : r 19 < r 0) (u88 : r 14 < r 29) : False := by
  let u28 := forceCmp t 14 19 rfl (fun back => blockCmp p 19 14 29 5 rfl rfl back u88 v65)
  let u31 := forceCmp t 0 5 rfl (fun back => blockCmp p 14 29 5 0 rfl rfl u88 v65 back)
  exact blockCmp p 14 19 0 5 rfl rfl u28 v5 u31

private theorem c33 (r : ℕ → ℕ) (t : Distinct r) (p : Blocked r) (v30 : r 19 < r 18) (u22 : r 13 < r 18) (v90 : r 29 < r 28) (v89 : r 29 < r 9) : False := by
  let v23 := forceCmp t 18 3 rfl (fun back => c31 r t p back v30 v89 u22 v90)
  let v5 := forceCmp t 19 0 rfl (fun back => blockCmp p 0 19 18 3 rfl rfl back v30 v23)
  let u88 := forceCmp t 14 29 rfl (fun back => c25 r t p back v89 v90)
  let u65 := forceCmp t 5 29 rfl (fun back => c32 r t p back v5 u88)
  let u34 := forceCmp t 5 24 rfl (fun back => blockCmp p 24 5 29 28 rfl rfl back u65 v90)
  let v53 := forceCmp t 23 3 rfl (fun back => blockCmp p 19 18 3 23 rfl rfl v30 v23 back)
  let u60 := forceCmp t 23 24 rfl (fun back => blockCmp p 5 24 23 3 rfl rfl u34 back v53)
  let v4 := forceCmp t 19 10 rfl (fun back => blockCmp p 10 19 18 3 rfl rfl back v30 v23)
  let v64 := forceCmp t 29 10 rfl (fun back => blockCmp p 19 10 29 9 rfl rfl v4 back v89)
  let u1 := forceCmp t 0 10 rfl (fun back => blockCmp p 14 29 10 0 rfl rfl u88 v64 back)
  let u35 := forceCmp t 0 24 rfl (fun back => blockCmp p 23 24 0 10 rfl rfl u60 back u1)
  let v28 := forceCmp t 19 14 rfl (fun back => blockCmp p 14 19 0 24 rfl rfl back v5 u35)
  let v85 := forceCmp t 14 9 rfl (fun back => cycleBad back u88 v89)
  let v58 := forceCmp t 24 9 rfl (fun back => blockCmp p 19 14 9 24 rfl rfl v28 v85 back)
  exact blockCmp p 19 0 24 9 rfl rfl v5 u35 v58

private theorem c34 (r : ℕ → ℕ) (t : Distinct r) (p : Blocked r) (u65 : r 5 < r 29) (u22 : r 13 < r 18) (v90 : r 29 < r 28) (v89 : r 29 < r 9) : False := by
  let u30 := forceCmp t 18 19 rfl (fun back => c33 r t p back u22 v90 v89)
  let v79 := forceCmp t 13 8 rfl (fun back => blockCmp p 8 13 18 19 rfl rfl back u22 u30)
  let v56 := forceCmp t 23 9 rfl (fun back => blockCmp p 5 29 9 23 rfl rfl u65 v89 back)
  let v52 := forceCmp t 23 8 rfl (fun back => blockCmp p 13 8 23 9 rfl rfl v79 back v56)
  let u83 := forceCmp t 8 28 rfl (fun back => blockCmp p 5 29 28 8 rfl rfl u65 v90 back)
  let v57 := forceCmp t 23 4 rfl (fun back => blockCmp p 4 23 8 28 rfl rfl back v52 u83)
  let u55 := forceCmp t 4 9 rfl (fun back => blockCmp p 5 29 9 4 rfl rfl u65 v89 back)
  let u27 := forceCmp t 4 18 rfl (fun back => blockCmp p 13 18 4 9 rfl rfl u22 back u55)
  let u24 := forceCmp t 17 18 rfl (fun back => blockCmp p 23 4 18 17 rfl rfl v57 u27 back)
  let v17 := forceCmp t 17 2 rfl (fun back => blockCmp p 2 17 18 19 rfl rfl back u24 u30)
  let v54 := forceCmp t 23 22 rfl (fun back => blockCmp p 22 23 4 18 rfl rfl back v57 u27)
  let u80 := forceCmp t 13 27 rfl (fun back => blockCmp p 27 13 18 19 rfl rfl back u22 u30)
  let v16 := forceCmp t 17 12 rfl (fun back => blockCmp p 12 17 18 19 rfl rfl back u24 u30)
  let u84 := forceCmp t 27 28 rfl (fun back => blockCmp p 5 29 28 27 rfl rfl u65 v90 back)
  let v76 := forceCmp t 27 12 rfl (fun back => blockCmp p 17 12 27 28 rfl rfl v16 back u84)
  let u13 := forceCmp t 2 12 rfl (fun back => blockCmp p 13 27 12 2 rfl rfl u80 v76 back)
  let u47 := forceCmp t 2 22 rfl (fun back => blockCmp p 23 22 2 12 rfl rfl v54 back u13)
  let v20 := forceCmp t 17 13 rfl (fun back => blockCmp p 13 17 2 22 rfl rfl back v17 u47)
  let u50 := forceCmp t 8 22 rfl (fun back => blockCmp p 2 22 8 28 rfl rfl u47 back u83)
  exact blockCmp p 17 13 8 22 rfl rfl v20 v79 u50

private theorem c35 (r : ℕ → ℕ) (t : Distinct r) (p : Blocked r) (v55 : r 9 < r 4) (u4 : r 10 < r 19) (v89 : r 29 < r 9) : False := by
  let v64 := forceCmp t 29 10 rfl (fun back => blockCmp p 10 29 9 4 rfl rfl back v89 v55)
  let v29 := forceCmp t 19 4 rfl (fun back => blockCmp p 29 9 4 19 rfl rfl v89 v55 back)
  exact blockCmp p 29 10 19 4 rfl rfl v64 u4 v29

private theorem c36 (r : ℕ → ℕ) (t : Distinct r) (p : Blocked r) (u22 : r 13 < r 18) (v89 : r 29 < r 9) (v90 : r 29 < r 28) : False := by
  let u88 := forceCmp t 14 29 rfl (fun back => c25 r t p back v89 v90)
  let v85 := forceCmp t 14 9 rfl (fun back => cycleBad back u88 v89)
  let v65 := forceCmp t 29 5 rfl (fun back => c34 r t p back u22 v90 v89)
  let v25 := forceCmp t 14 4 rfl (fun back => blockCmp p 4 14 29 5 rfl rfl back u88 v65)
  let v34 := forceCmp t 24 5 rfl (fun back => blockCmp p 14 29 5 24 rfl rfl u88 v65 back)
  let v59 := forceCmp t 24 4 rfl (fun back => blockCmp p 14 4 24 5 rfl rfl v25 back v34)
  let u30 := forceCmp t 18 19 rfl (fun back => c33 r t p back u22 v90 v89)
  let u4 := forceCmp t 10 19 rfl (fun back => blockCmp p 13 18 19 10 rfl rfl u22 u30 back)
  let u55 := forceCmp t 4 9 rfl (fun back => c35 r t p back u4 v89)
  let u27 := forceCmp t 4 18 rfl (fun back => blockCmp p 13 18 4 9 rfl rfl u22 back u55)
  let u23 := forceCmp t 3 18 rfl (fun back => blockCmp p 24 4 18 3 rfl rfl v59 u27 back)
  let u53 := forceCmp t 3 23 rfl (fun back => blockCmp p 23 3 18 19 rfl rfl back u23 u30)
  let u49 := forceCmp t 3 8 rfl (fun back => blockCmp p 8 3 18 19 rfl rfl back u23 u30)
  let u83 := forceCmp t 8 28 rfl (fun back => c26 r t p back u22 v89 v90)
  let u87 := forceCmp t 9 28 rfl (fun back => blockCmp p 3 8 28 9 rfl rfl u49 u83 back)
  let u56 := forceCmp t 9 23 rfl (fun back => blockCmp p 3 23 9 28 rfl rfl u53 back u87)
  let u24 := forceCmp t 17 18 rfl (fun back => blockCmp p 24 4 18 17 rfl rfl v59 u27 back)
  let v54 := forceCmp t 23 22 rfl (fun back => c19 r t p u30 back u83 u24 u22 u23)
  exact blockCmp p 14 9 23 22 rfl rfl v85 u56 v54

private theorem c37 (r : ℕ → ℕ) (t : Distinct r) (p : Blocked r) (u55 : r 4 < r 9) (u26 : r 14 < r 18) (v90 : r 29 < r 28) (v22 : r 18 < r 13) (v27 : r 18 < r 4) : False := by
  let v23 := forceCmp t 18 3 rfl (fun back => blockCmp p 3 18 4 9 rfl rfl back v27 u55)
  let v51 := forceCmp t 22 3 rfl (fun back => blockCmp p 14 18 3 22 rfl rfl u26 v23 back)
  let v87 := forceCmp t 28 9 rfl (fun back => blockCmp p 18 4 9 28 rfl rfl v27 u55 back)
  let v82 := forceCmp t 28 13 rfl (fun back => blockCmp p 18 13 28 9 rfl rfl v22 back v87)
  let u19 := forceCmp t 3 13 rfl (fun back => blockCmp p 29 28 13 3 rfl rfl v90 v82 back)
  let v47 := forceCmp t 22 2 rfl (fun back => blockCmp p 2 22 3 13 rfl rfl back v51 u19)
  let v24 := forceCmp t 18 17 rfl (fun back => blockCmp p 17 18 4 9 rfl rfl back v27 u55)
  let u17 := forceCmp t 2 17 rfl (fun back => blockCmp p 14 18 17 2 rfl rfl u26 v24 back)
  let v20 := forceCmp t 17 13 rfl (fun back => blockCmp p 29 28 13 17 rfl rfl v90 v82 back)
  exact blockCmp p 22 2 17 13 rfl rfl v47 u17 v20

private theorem c38 (r : ℕ → ℕ) (t : Distinct r) (p : Blocked r) (v65 : r 29 < r 5) (v89 : r 29 < r 9) (v90 : r 29 < r 28) : False := by
  let u88 := forceCmp t 14 29 rfl (fun back => c25 r t p back v89 v90)
  let u26 := forceCmp t 14 18 rfl (fun back => blockCmp p 18 14 29 5 rfl rfl back u88 v65)
  let v22 := forceCmp t 18 13 rfl (fun back => c36 r t p back v89 v90)
  let v25 := forceCmp t 14 4 rfl (fun back => blockCmp p 4 14 29 5 rfl rfl back u88 v65)
  let v34 := forceCmp t 24 5 rfl (fun back => blockCmp p 14 29 5 24 rfl rfl u88 v65 back)
  let v59 := forceCmp t 24 4 rfl (fun back => blockCmp p 14 4 24 5 rfl rfl v25 back v34)
  let v27 := forceCmp t 18 4 rfl (fun back => blockCmp p 24 4 18 13 rfl rfl v59 back v22)
  let v55 := forceCmp t 9 4 rfl (fun back => c37 r t p back u26 v90 v22 v27)
  let v66 := forceCmp t 29 25 rfl (fun back => blockCmp p 25 29 9 4 rfl rfl back v89 v55)
  let u69 := forceCmp t 6 25 rfl (fun back => blockCmp p 14 29 25 6 rfl rfl u88 v66 back)
  let u5 := forceCmp t 0 19 rfl (fun back => c32 r t p v65 back u88)
  let u30 := forceCmp t 18 19 rfl (fun back => blockCmp p 0 19 18 13 rfl rfl u5 back v22)
  let v64 := forceCmp t 29 10 rfl (fun back => blockCmp p 10 29 9 4 rfl rfl back v89 v55)
  let v29 := forceCmp t 19 4 rfl (fun back => blockCmp p 29 9 4 19 rfl rfl v89 v55 back)
  let v4 := forceCmp t 19 10 rfl (fun back => blockCmp p 29 10 19 4 rfl rfl v64 back v29)
  let v62 := forceCmp t 25 10 rfl (fun back => blockCmp p 18 19 10 25 rfl rfl u30 v4 back)
  let u38 := forceCmp t 6 20 rfl (fun back => blockCmp p 20 6 25 10 rfl rfl back u69 v62)
  let v32 := forceCmp t 20 5 rfl (fun back => blockCmp p 14 29 5 20 rfl rfl u88 v65 back)
  let u61 := forceCmp t 5 10 rfl (fun back => blockCmp p 18 19 10 5 rfl rfl u30 v4 back)
  exact blockCmp p 6 20 5 10 rfl rfl u38 v32 u61

private theorem c39 (r : ℕ → ℕ) (t : Distinct r) (p : Blocked r) (v89 : r 29 < r 9) (v90 : r 29 < r 28) : False := by
  let v22 := forceCmp t 18 13 rfl (fun back => c36 r t p back v89 v90)
  let u65 := forceCmp t 5 29 rfl (fun back => c38 r t p back v89 v90)
  let u82 := forceCmp t 13 28 rfl (fun back => blockCmp p 5 29 28 13 rfl rfl u65 v90 back)
  let u55 := forceCmp t 4 9 rfl (fun back => blockCmp p 5 29 9 4 rfl rfl u65 v89 back)
  let v87 := forceCmp t 28 9 rfl (fun back => c16 r t p u55 v22 back)
  exact blockCmp p 18 13 28 9 rfl rfl v22 u82 v87

private theorem c40 (r : ℕ → ℕ) (t : Distinct r) (p : Blocked r) (u30 : r 18 < r 19) (u2 : r 10 < r 15) (v68 : r 25 < r 11) (v78 : r 27 < r 26) (u22 : r 13 < r 18) : False := by
  let u80 := forceCmp t 13 27 rfl (fun back => blockCmp p 27 13 18 19 rfl rfl back u22 u30)
  let u70 := forceCmp t 11 26 rfl (fun back => blockCmp p 13 27 26 11 rfl rfl u80 v78 back)
  let u8 := forceCmp t 11 15 rfl (fun back => blockCmp p 10 15 11 26 rfl rfl u2 back u70)
  let u6 := forceCmp t 15 19 rfl (fun back => blockCmp p 13 18 19 15 rfl rfl u22 u30 back)
  exact blockCmp p 25 11 15 19 rfl rfl v68 u8 u6

private theorem c41 (r : ℕ → ℕ) (t : Distinct r) (p : Blocked r) (u55 : r 4 < r 9) (v90 : r 29 < r 28) : False := by
  let u89 := forceCmp t 9 29 rfl (fun back => c39 r t p back v90)
  let u64 := forceCmp t 10 29 rfl (fun back => blockCmp p 4 9 29 10 rfl rfl u55 u89 back)
  let u4 := forceCmp t 10 19 rfl (fun back => blockCmp p 19 10 29 28 rfl rfl back u64 v90)
  let u2 := forceCmp t 10 15 rfl (fun back => blockCmp p 15 10 29 28 rfl rfl back u64 v90)
  let u66 := forceCmp t 25 29 rfl (fun back => blockCmp p 4 9 29 25 rfl rfl u55 u89 back)
  let v68 := forceCmp t 25 11 rfl (fun back => blockCmp p 11 25 29 28 rfl rfl back u66 v90)
  let u72 := forceCmp t 25 26 rfl (fun back => blockCmp p 26 25 29 28 rfl rfl back u66 v90)
  let u87 := forceCmp t 9 28 rfl (fun back => cycleBad u89 v90 back)
  let u84 := forceCmp t 27 28 rfl (fun back => blockCmp p 4 9 28 27 rfl rfl u55 u87 back)
  let v78 := forceCmp t 27 26 rfl (fun back => blockCmp p 25 26 27 28 rfl rfl u72 back u84)
  let u27 := forceCmp t 4 18 rfl (fun back => blockCmp p 18 4 9 28 rfl rfl back u55 u87)
  let u82 := forceCmp t 13 28 rfl (fun back => blockCmp p 4 9 28 13 rfl rfl u55 u87 back)
  let u22 := forceCmp t 13 18 rfl (fun back => blockCmp p 4 18 13 28 rfl rfl u27 back u82)
  let v30 := forceCmp t 19 18 rfl (fun back => c40 r t p back u2 v68 v78 u22)
  let u62 := forceCmp t 10 25 rfl (fun back => blockCmp p 25 10 19 18 rfl rfl back u4 v30)
  let v69 := forceCmp t 25 6 rfl (fun back => blockCmp p 6 25 29 28 rfl rfl back u66 v90)
  let v61 := forceCmp t 10 5 rfl (fun back => blockCmp p 5 10 19 18 rfl rfl back u4 v30)
  let u65 := forceCmp t 5 29 rfl (fun back => blockCmp p 4 9 29 5 rfl rfl u55 u89 back)
  let u32 := forceCmp t 5 20 rfl (fun back => blockCmp p 20 5 29 28 rfl rfl back u65 v90)
  let u38 := forceCmp t 6 20 rfl (fun back => blockCmp p 10 5 20 6 rfl rfl v61 u32 back)
  exact blockCmp p 10 25 6 20 rfl rfl u62 v69 u38

private theorem c42 (r : ℕ → ℕ) (t : Distinct r) (p : Blocked r) (u4 : r 10 < r 19) (v29 : r 19 < r 4) (u34 : r 5 < r 24) (_v30 : r 19 < r 18) : False := by
  let v61 := forceCmp t 10 5 rfl (fun back => blockCmp p 5 10 19 4 rfl rfl back u4 v29)
  let v59 := forceCmp t 24 4 rfl (fun back => blockCmp p 10 19 4 24 rfl rfl u4 v29 back)
  exact blockCmp p 10 5 24 4 rfl rfl v61 u34 v59

private theorem c43 (r : ℕ → ℕ) (t : Distinct r) (p : Blocked r) (v59 : r 24 < r 4) (v28 : r 19 < r 14) (v90 : r 29 < r 28) (u65 : r 5 < r 29) (u35 : r 0 < r 24) : False := by
  let v31 := forceCmp t 5 0 rfl (fun back => blockCmp p 0 5 29 28 rfl rfl back u65 v90)
  let u3 := forceCmp t 0 15 rfl (fun back => blockCmp p 15 0 24 4 rfl rfl back u35 v59)
  let u63 := forceCmp t 5 25 rfl (fun back => blockCmp p 25 5 0 15 rfl rfl back v31 u3)
  let v25 := forceCmp t 14 4 rfl (fun back => blockCmp p 0 24 4 14 rfl rfl u35 v59 back)
  let u88 := forceCmp t 14 29 rfl (fun back => blockCmp p 5 29 14 4 rfl rfl u65 back v25)
  let u66 := forceCmp t 25 29 rfl (fun back => blockCmp p 19 14 29 25 rfl rfl v28 u88 back)
  let v68 := forceCmp t 25 11 rfl (fun back => blockCmp p 11 25 29 28 rfl rfl back u66 v90)
  let u8 := forceCmp t 11 15 rfl (fun back => blockCmp p 5 0 15 11 rfl rfl v31 u3 back)
  exact blockCmp p 5 25 11 15 rfl rfl u63 v68 u8

private theorem c44 (r : ℕ → ℕ) (t : Distinct r) (p : Blocked r) (v30 : r 19 < r 18) (u65 : r 5 < r 29) (v90 : r 29 < r 28) (u22 : r 13 < r 18) : False := by
  let u89 := forceCmp t 9 29 rfl (fun back => c33 r t p v30 u22 v90 back)
  let v55 := forceCmp t 9 4 rfl (fun back => c41 r t p back v90)
  let v31 := forceCmp t 5 0 rfl (fun back => blockCmp p 0 5 29 28 rfl rfl back u65 v90)
  let v5 := forceCmp t 19 0 rfl (fun back => blockCmp p 5 0 19 18 rfl rfl v31 back v30)
  let v29 := forceCmp t 19 4 rfl (fun back => blockCmp p 9 4 19 0 rfl rfl v55 back v5)
  let u34 := forceCmp t 5 24 rfl (fun back => blockCmp p 24 5 29 28 rfl rfl back u65 v90)
  let v4 := forceCmp t 19 10 rfl (fun back => c42 r t p back v29 u34 v30)
  let v64 := forceCmp t 29 10 rfl (fun back => blockCmp p 19 10 29 28 rfl rfl v4 back v90)
  let u56 := forceCmp t 9 23 rfl (fun back => blockCmp p 23 9 29 10 rfl rfl back u89 v64)
  let u87 := forceCmp t 9 28 rfl (fun back => cycleBad u89 v90 back)
  let u58 := forceCmp t 9 24 rfl (fun back => blockCmp p 5 24 9 28 rfl rfl u34 back u87)
  let u1 := forceCmp t 0 10 rfl (fun back => blockCmp p 9 29 10 0 rfl rfl u89 v64 back)
  let u35 := forceCmp t 0 24 rfl (fun back => blockCmp p 9 24 0 10 rfl rfl u58 back u1)
  let v28 := forceCmp t 19 14 rfl (fun back => blockCmp p 14 19 0 24 rfl rfl back v5 u35)
  let u59 := forceCmp t 4 24 rfl (fun back => c43 r t p back v28 v90 u65 u35)
  let u27 := forceCmp t 4 18 rfl (fun back => blockCmp p 13 18 4 24 rfl rfl u22 back u59)
  let u23 := forceCmp t 3 18 rfl (fun back => blockCmp p 9 4 18 3 rfl rfl v55 u27 back)
  let u53 := forceCmp t 3 23 rfl (fun back => blockCmp p 9 23 3 18 rfl rfl u56 back u23)
  let u60 := forceCmp t 23 24 rfl (fun back => blockCmp p 19 0 24 23 rfl rfl v5 u35 back)
  let u19 := forceCmp t 3 13 rfl (fun back => blockCmp p 13 3 23 24 rfl rfl back u53 u60)
  let u82 := forceCmp t 13 28 rfl (fun back => blockCmp p 5 29 28 13 rfl rfl u65 v90 back)
  let u51 := forceCmp t 3 22 rfl (fun back => blockCmp p 22 3 13 28 rfl rfl back u19 u82)
  let u32 := forceCmp t 5 20 rfl (fun back => blockCmp p 20 5 29 28 rfl rfl back u65 v90)
  let u86 := forceCmp t 14 28 rfl (fun back => blockCmp p 3 13 28 14 rfl rfl u19 u82 back)
  let u26 := forceCmp t 14 18 rfl (fun back => blockCmp p 3 18 14 28 rfl rfl u23 back u86)
  let u88 := forceCmp t 14 29 rfl (fun back => blockCmp p 5 29 14 18 rfl rfl u65 back u26)
  let u66 := forceCmp t 25 29 rfl (fun back => blockCmp p 19 14 29 25 rfl rfl v28 u88 back)
  let v69 := forceCmp t 25 6 rfl (fun back => blockCmp p 6 25 29 28 rfl rfl back u66 v90)
  let u36 := forceCmp t 20 24 rfl (fun back => blockCmp p 19 4 24 20 rfl rfl v29 u59 back)
  let v38 := forceCmp t 20 6 rfl (fun back => blockCmp p 25 6 20 24 rfl rfl v69 back u36)
  let v33 := forceCmp t 20 0 rfl (fun back => blockCmp p 19 0 20 6 rfl rfl v5 back v38)
  let u42 := forceCmp t 20 21 rfl (fun back => blockCmp p 21 20 0 10 rfl rfl back v33 u1)
  let v48 := forceCmp t 22 21 rfl (fun back => blockCmp p 5 20 21 22 rfl rfl u32 u42 back)
  let u54 := forceCmp t 22 23 rfl (fun back => blockCmp p 9 23 22 21 rfl rfl u56 back v48)
  let v47 := forceCmp t 22 2 rfl (fun back => blockCmp p 2 22 23 24 rfl rfl back u54 u60)
  let u45 := forceCmp t 2 21 rfl (fun back => blockCmp p 5 20 21 2 rfl rfl u32 u42 back)
  let u72 := forceCmp t 25 26 rfl (fun back => blockCmp p 26 25 29 28 rfl rfl back u66 v90)
  let u84 := forceCmp t 27 28 rfl (fun back => blockCmp p 5 29 28 27 rfl rfl u65 v90 back)
  let v78 := forceCmp t 27 26 rfl (fun back => blockCmp p 25 26 27 28 rfl rfl u72 back u84)
  let v71 := forceCmp t 26 6 rfl (fun back => blockCmp p 5 20 6 26 rfl rfl u32 v38 back)
  let v40 := forceCmp t 21 6 rfl (fun back => blockCmp p 27 26 6 21 rfl rfl v78 v71 back)
  let u15 := forceCmp t 2 16 rfl (fun back => blockCmp p 16 2 21 6 rfl rfl back u45 v40)
  exact blockCmp p 3 22 2 16 rfl rfl u51 v47 u15

private theorem c45 (r : ℕ → ℕ) (t : Distinct r) (p : Blocked r) (u65 : r 5 < r 29) (u22 : r 13 < r 18) (v90 : r 29 < r 28) : False := by
  let v55 := forceCmp t 9 4 rfl (fun back => c41 r t p back v90)
  let u34 := forceCmp t 5 24 rfl (fun back => blockCmp p 24 5 29 28 rfl rfl back u65 v90)
  let v31 := forceCmp t 5 0 rfl (fun back => blockCmp p 0 5 29 28 rfl rfl back u65 v90)
  let u30 := forceCmp t 18 19 rfl (fun back => c44 r t p back u65 v90 u22)
  let u5 := forceCmp t 0 19 rfl (fun back => blockCmp p 13 18 19 0 rfl rfl u22 u30 back)
  let u29 := forceCmp t 4 19 rfl (fun back => blockCmp p 5 0 19 4 rfl rfl v31 u5 back)
  let u59 := forceCmp t 4 24 rfl (fun back => blockCmp p 5 24 4 19 rfl rfl u34 back u29)
  let u27 := forceCmp t 4 18 rfl (fun back => blockCmp p 13 18 4 24 rfl rfl u22 back u59)
  let u23 := forceCmp t 3 18 rfl (fun back => blockCmp p 9 4 18 3 rfl rfl v55 u27 back)
  let u53 := forceCmp t 3 23 rfl (fun back => blockCmp p 23 3 18 19 rfl rfl back u23 u30)
  let v79 := forceCmp t 13 8 rfl (fun back => blockCmp p 8 13 18 19 rfl rfl back u22 u30)
  let u89 := forceCmp t 9 29 rfl (fun back => c34 r t p u65 u22 v90 back)
  let u87 := forceCmp t 9 28 rfl (fun back => cycleBad u89 v90 back)
  let u58 := forceCmp t 9 24 rfl (fun back => blockCmp p 5 24 9 28 rfl rfl u34 back u87)
  let u35 := forceCmp t 0 24 rfl (fun back => blockCmp p 9 24 0 19 rfl rfl u58 back u5)
  let u83 := forceCmp t 8 28 rfl (fun back => blockCmp p 5 29 28 8 rfl rfl u65 v90 back)
  let u24 := forceCmp t 17 18 rfl (fun back => blockCmp p 9 4 18 17 rfl rfl v55 u27 back)
  let v54 := forceCmp t 23 22 rfl (fun back => c19 r t p u30 back u83 u24 u22 u23)
  let u60 := forceCmp t 23 24 rfl (fun back => blockCmp p 0 24 23 22 rfl rfl u35 back v54)
  let v52 := forceCmp t 23 8 rfl (fun back => blockCmp p 13 8 23 24 rfl rfl v79 back u60)
  let v57 := forceCmp t 23 4 rfl (fun back => blockCmp p 4 23 8 28 rfl rfl back v52 u83)
  exact blockCmp p 3 23 4 19 rfl rfl u53 v57 u29

private theorem c46 (r : ℕ → ℕ) (t : Distinct r) (p : Blocked r) (u34 : r 5 < r 24) (v79 : r 13 < r 8) (u83 : r 8 < r 28) (v65 : r 29 < r 5) : False := by
  let u60 := forceCmp t 23 24 rfl (fun back => blockCmp p 29 5 24 23 rfl rfl v65 u34 back)
  let v52 := forceCmp t 23 8 rfl (fun back => blockCmp p 13 8 23 24 rfl rfl v79 back u60)
  let v57 := forceCmp t 23 4 rfl (fun back => blockCmp p 4 23 8 28 rfl rfl back v52 u83)
  let v88 := forceCmp t 29 14 rfl (fun back => blockCmp p 14 29 5 24 rfl rfl back v65 u34)
  let u59 := forceCmp t 4 24 rfl (fun back => blockCmp p 29 5 24 4 rfl rfl v65 u34 back)
  let u25 := forceCmp t 4 14 rfl (fun back => blockCmp p 29 14 4 24 rfl rfl v88 back u59)
  let u86 := forceCmp t 14 28 rfl (fun back => blockCmp p 23 8 28 14 rfl rfl v52 u83 back)
  exact blockCmp p 23 4 14 28 rfl rfl v57 u25 u86

private theorem c47 (r : ℕ → ℕ) (t : Distinct r) (p : Blocked r) (u59 : r 4 < r 24) (v34 : r 24 < r 5) (v1 : r 10 < r 0) (u30 : r 18 < r 19) (u5 : r 0 < r 19) (v55 : r 9 < r 4) : False := by
  let u27 := forceCmp t 4 18 rfl (fun back => blockCmp p 18 4 24 5 rfl rfl back u59 v34)
  let u23 := forceCmp t 3 18 rfl (fun back => blockCmp p 9 4 18 3 rfl rfl v55 u27 back)
  let u49 := forceCmp t 3 8 rfl (fun back => blockCmp p 8 3 18 19 rfl rfl back u23 u30)
  let u58 := forceCmp t 9 24 rfl (fun back => cycleBad u59 back v55)
  let u35 := forceCmp t 0 24 rfl (fun back => blockCmp p 9 24 0 19 rfl rfl u58 back u5)
  let u64 := forceCmp t 10 29 rfl (fun back => blockCmp p 29 10 0 24 rfl rfl back v1 u35)
  let u22 := forceCmp t 13 18 rfl (fun back => blockCmp p 9 4 18 13 rfl rfl v55 u27 back)
  let u82 := forceCmp t 13 28 rfl (fun back => blockCmp p 28 13 18 19 rfl rfl back u22 u30)
  let v65 := forceCmp t 29 5 rfl (fun back => blockCmp p 4 24 5 29 rfl rfl u59 v34 back)
  let v90 := forceCmp t 29 28 rfl (fun back => blockCmp p 13 28 29 5 rfl rfl u82 back v65)
  let u83 := forceCmp t 8 28 rfl (fun back => blockCmp p 10 29 28 8 rfl rfl u64 v90 back)
  let u24 := forceCmp t 17 18 rfl (fun back => blockCmp p 9 4 18 17 rfl rfl v55 u27 back)
  let u25 := forceCmp t 4 14 rfl (fun back => blockCmp p 14 4 24 5 rfl rfl back u59 v34)
  let v88 := forceCmp t 29 14 rfl (fun back => blockCmp p 4 14 29 5 rfl rfl u25 back v65)
  let v26 := forceCmp t 18 14 rfl (fun back => blockCmp p 10 29 14 18 rfl rfl u64 v88 back)
  let v86 := forceCmp t 28 14 rfl (fun back => blockCmp p 17 18 14 28 rfl rfl u24 v26 back)
  exact blockCmp p 3 8 28 14 rfl rfl u49 u83 v86

private theorem c48 (r : ℕ → ℕ) (t : Distinct r) (p : Blocked r) (u30 : r 18 < r 19) (u84 : r 27 < r 28) (_u2 : r 10 < r 15) (u22 : r 13 < r 18) (v90 : r 29 < r 28) (v1 : r 10 < r 0) (u83 : r 8 < r 28) : False := by
  let v79 := forceCmp t 13 8 rfl (fun back => blockCmp p 8 13 18 19 rfl rfl back u22 u30)
  let v65 := forceCmp t 29 5 rfl (fun back => c45 r t p back u22 v90)
  let v34 := forceCmp t 24 5 rfl (fun back => c46 r t p back v79 u83 v65)
  let u5 := forceCmp t 0 19 rfl (fun back => blockCmp p 13 18 19 0 rfl rfl u22 u30 back)
  let v55 := forceCmp t 9 4 rfl (fun back => c41 r t p back v90)
  let v59 := forceCmp t 24 4 rfl (fun back => c47 r t p back v34 v1 u30 u5 v55)
  let v35 := forceCmp t 24 0 rfl (fun back => blockCmp p 10 0 24 4 rfl rfl v1 back v59)
  let u28 := forceCmp t 14 19 rfl (fun back => blockCmp p 24 0 19 14 rfl rfl v35 u5 back)
  let u86 := forceCmp t 14 28 rfl (fun back => blockCmp p 27 28 14 19 rfl rfl u84 back u28)
  let v25 := forceCmp t 14 4 rfl (fun back => blockCmp p 24 4 14 28 rfl rfl v59 back u86)
  let u89 := forceCmp t 9 29 rfl (fun back => c36 r t p u22 back v90)
  let u56 := forceCmp t 9 23 rfl (fun back => blockCmp p 23 9 29 5 rfl rfl back u89 v65)
  let v58 := forceCmp t 24 9 rfl (fun back => blockCmp p 9 24 0 19 rfl rfl back v35 u5)
  let v60 := forceCmp t 24 23 rfl (fun back => cycleBad u56 back v58)
  let u52 := forceCmp t 8 23 rfl (fun back => blockCmp p 24 23 8 28 rfl rfl v60 back u83)
  let u57 := forceCmp t 4 23 rfl (fun back => blockCmp p 13 8 23 4 rfl rfl v79 u52 back)
  let u54 := forceCmp t 22 23 rfl (fun back => blockCmp p 14 4 23 22 rfl rfl v25 u57 back)
  let u27 := forceCmp t 4 18 rfl (fun back => blockCmp p 13 18 4 23 rfl rfl u22 back u57)
  let u24 := forceCmp t 17 18 rfl (fun back => blockCmp p 9 4 18 17 rfl rfl v55 u27 back)
  let u23 := forceCmp t 3 18 rfl (fun back => blockCmp p 9 4 18 3 rfl rfl v55 u27 back)
  exact c19 r t p u30 u54 u83 u24 u22 u23

private theorem c49 (r : ℕ → ℕ) (t : Distinct r) (p : Blocked r) (v26 : r 18 < r 14) (u83 : r 8 < r 28) (u23 : r 3 < r 18) : False := by
  let u49 := forceCmp t 3 8 rfl (fun back => blockCmp p 8 3 18 14 rfl rfl back u23 v26)
  let v86 := forceCmp t 28 14 rfl (fun back => blockCmp p 3 18 14 28 rfl rfl u23 v26 back)
  exact blockCmp p 3 8 28 14 rfl rfl u49 u83 v86

private theorem c50 (r : ℕ → ℕ) (t : Distinct r) (p : Blocked r) (u4 : r 10 < r 19) (u22 : r 13 < r 18) (v90 : r 29 < r 28) : False := by
  let u89 := forceCmp t 9 29 rfl (fun back => c36 r t p u22 back v90)
  let u64 := forceCmp t 10 29 rfl (fun back => blockCmp p 9 29 10 19 rfl rfl u89 back u4)
  let u83 := forceCmp t 8 28 rfl (fun back => blockCmp p 10 29 28 8 rfl rfl u64 v90 back)
  let u84 := forceCmp t 27 28 rfl (fun back => blockCmp p 10 29 28 27 rfl rfl u64 v90 back)
  let u2 := forceCmp t 10 15 rfl (fun back => blockCmp p 15 10 29 28 rfl rfl back u64 v90)
  let v1 := forceCmp t 10 0 rfl (fun back => blockCmp p 0 10 29 28 rfl rfl back u64 v90)
  let v30 := forceCmp t 19 18 rfl (fun back => c48 r t p back u84 u2 u22 v90 v1 u83)
  let u23 := forceCmp t 3 18 rfl (fun back => blockCmp p 10 19 18 3 rfl rfl u4 v30 back)
  let u26 := forceCmp t 14 18 rfl (fun back => c49 r t p back u83 u23)
  let u88 := forceCmp t 14 29 rfl (fun back => blockCmp p 10 29 14 18 rfl rfl u64 back u26)
  let v65 := forceCmp t 29 5 rfl (fun back => c45 r t p back u22 v90)
  let v34 := forceCmp t 24 5 rfl (fun back => blockCmp p 14 29 5 24 rfl rfl u88 v65 back)
  let u24 := forceCmp t 17 18 rfl (fun back => blockCmp p 10 19 18 17 rfl rfl u4 v30 back)
  let u27 := forceCmp t 4 18 rfl (fun back => c18 r t p back v65 u83 u24 u22 u23)
  exact c27 r t p v34 u27 v30 u88 v90

private theorem c51 (r : ℕ → ℕ) (t : Distinct r) (p : Blocked r) (v34 : r 24 < r 5) (v65 : r 29 < r 5) (u89 : r 9 < r 29) (u35 : r 0 < r 24) (v2 : r 15 < r 10) (v4 : r 19 < r 10) (v29 : r 19 < r 4) (u58 : r 9 < r 24) : False := by
  let u85 := forceCmp t 9 14 rfl (fun back => blockCmp p 14 9 24 5 rfl rfl back u58 v34)
  let v28 := forceCmp t 19 14 rfl (fun back => blockCmp p 9 14 19 10 rfl rfl u85 back v4)
  let v88 := forceCmp t 29 14 rfl (fun back => blockCmp p 19 14 29 5 rfl rfl v28 back v65)
  let v59 := forceCmp t 24 4 rfl (fun back => blockCmp p 19 4 24 5 rfl rfl v29 back v34)
  let v25 := forceCmp t 14 4 rfl (fun back => blockCmp p 0 24 4 14 rfl rfl u35 v59 back)
  let v66 := forceCmp t 29 25 rfl (fun back => blockCmp p 25 29 14 4 rfl rfl back v88 v25)
  let v61 := forceCmp t 10 5 rfl (fun back => blockCmp p 9 24 5 10 rfl rfl u58 v34 back)
  let v8 := forceCmp t 15 11 rfl (fun back => blockCmp p 11 15 10 5 rfl rfl back v2 v61)
  let v63 := forceCmp t 25 5 rfl (fun back => blockCmp p 9 24 5 25 rfl rfl u58 v34 back)
  let v68 := forceCmp t 25 11 rfl (fun back => blockCmp p 15 11 25 5 rfl rfl v8 back v63)
  exact blockCmp p 9 29 25 11 rfl rfl u89 v66 v68

private theorem c52 (r : ℕ → ℕ) (t : Distinct r) (p : Blocked r) (u22 : r 13 < r 18) (v90 : r 29 < r 28) : False := by
  let u89 := forceCmp t 9 29 rfl (fun back => c36 r t p u22 back v90)
  let v55 := forceCmp t 9 4 rfl (fun back => c41 r t p back v90)
  let v4 := forceCmp t 19 10 rfl (fun back => c50 r t p back u22 v90)
  let v29 := forceCmp t 19 4 rfl (fun back => blockCmp p 9 4 19 10 rfl rfl v55 back v4)
  let v65 := forceCmp t 29 5 rfl (fun back => c45 r t p back u22 v90)
  let u56 := forceCmp t 9 23 rfl (fun back => blockCmp p 23 9 29 5 rfl rfl back u89 v65)
  let v64 := forceCmp t 29 10 rfl (fun back => blockCmp p 19 10 29 28 rfl rfl v4 back v90)
  let u58 := forceCmp t 9 24 rfl (fun back => blockCmp p 24 9 29 10 rfl rfl back u89 v64)
  let u1 := forceCmp t 0 10 rfl (fun back => blockCmp p 9 29 10 0 rfl rfl u89 v64 back)
  let u35 := forceCmp t 0 24 rfl (fun back => blockCmp p 9 24 0 10 rfl rfl u58 back u1)
  let v2 := forceCmp t 15 10 rfl (fun back => blockCmp p 9 29 10 15 rfl rfl u89 v64 back)
  let u34 := forceCmp t 5 24 rfl (fun back => c51 r t p back v65 u89 u35 v2 v4 v29 u58)
  let u59 := forceCmp t 4 24 rfl (fun back => blockCmp p 29 5 24 4 rfl rfl v65 u34 back)
  let u27 := forceCmp t 4 18 rfl (fun back => blockCmp p 13 18 4 24 rfl rfl u22 back u59)
  let u23 := forceCmp t 3 18 rfl (fun back => blockCmp p 9 4 18 3 rfl rfl v55 u27 back)
  let u53 := forceCmp t 3 23 rfl (fun back => blockCmp p 9 23 3 18 rfl rfl u56 back u23)
  let v88 := forceCmp t 29 14 rfl (fun back => blockCmp p 14 29 5 24 rfl rfl back v65 u34)
  let u25 := forceCmp t 4 14 rfl (fun back => blockCmp p 29 14 4 24 rfl rfl v88 back u59)
  let u57 := forceCmp t 4 23 rfl (fun back => blockCmp p 3 23 4 14 rfl rfl u53 back u25)
  let v5 := forceCmp t 19 0 rfl (fun back => blockCmp p 0 19 4 23 rfl rfl back v29 u57)
  let u31 := forceCmp t 0 5 rfl (fun back => blockCmp p 9 29 5 0 rfl rfl u89 v65 back)
  let v63 := forceCmp t 25 5 rfl (fun back => blockCmp p 19 0 5 25 rfl rfl v5 u31 back)
  let v69 := forceCmp t 25 6 rfl (fun back => blockCmp p 6 25 5 24 rfl rfl back v63 u34)
  let u66 := forceCmp t 25 29 rfl (fun back => blockCmp p 9 29 25 6 rfl rfl u89 back v69)
  let u60 := forceCmp t 23 24 rfl (fun back => blockCmp p 29 5 24 23 rfl rfl v65 u34 back)
  let u19 := forceCmp t 3 13 rfl (fun back => blockCmp p 13 3 23 24 rfl rfl back u53 u60)
  let u82 := forceCmp t 13 28 rfl (fun back => blockCmp p 29 28 13 18 rfl rfl v90 back u22)
  let u86 := forceCmp t 14 28 rfl (fun back => blockCmp p 3 13 28 14 rfl rfl u19 u82 back)
  let u26 := forceCmp t 14 18 rfl (fun back => blockCmp p 3 18 14 28 rfl rfl u23 back u86)
  exact blockCmp p 25 29 14 18 rfl rfl u66 v88 u26

private theorem c53 (r : ℕ → ℕ) (t : Distinct r) (p : Blocked r) (v4 : r 19 < r 10) (u30 : r 18 < r 19) (v32 : r 20 < r 5) (u59 : r 4 < r 24) (_u34 : r 5 < r 24) (v90 : r 29 < r 28) : False := by
  let v55 := forceCmp t 9 4 rfl (fun back => c41 r t p back v90)
  let v29 := forceCmp t 19 4 rfl (fun back => blockCmp p 9 4 19 10 rfl rfl v55 back v4)
  let v6 := forceCmp t 19 15 rfl (fun back => blockCmp p 15 19 4 24 rfl rfl back v29 u59)
  let u61 := forceCmp t 5 10 rfl (fun back => blockCmp p 18 19 10 5 rfl rfl u30 v4 back)
  let v39 := forceCmp t 20 1 rfl (fun back => blockCmp p 1 20 5 10 rfl rfl back v32 u61)
  let v2 := forceCmp t 15 10 rfl (fun back => blockCmp p 20 5 10 15 rfl rfl v32 u61 back)
  let v9 := forceCmp t 15 1 rfl (fun back => blockCmp p 20 1 15 10 rfl rfl v39 back v2)
  exact blockCmp p 18 19 15 1 rfl rfl u30 v6 v9

private theorem c54 (r : ℕ → ℕ) (t : Distinct r) (p : Blocked r) (v65 : r 29 < r 5) (u34 : r 5 < r 24) (v90 : r 29 < r 28) : False := by
  let v55 := forceCmp t 9 4 rfl (fun back => c41 r t p back v90)
  let v22 := forceCmp t 18 13 rfl (fun back => c52 r t p back v90)
  let v27 := forceCmp t 18 4 rfl (fun back => blockCmp p 9 4 18 13 rfl rfl v55 back v22)
  let v88 := forceCmp t 29 14 rfl (fun back => blockCmp p 14 29 5 24 rfl rfl back v65 u34)
  let u89 := forceCmp t 9 29 rfl (fun back => c25 r t p v88 back v90)
  let u56 := forceCmp t 9 23 rfl (fun back => blockCmp p 23 9 29 5 rfl rfl back u89 v65)
  let u87 := forceCmp t 9 28 rfl (fun back => cycleBad u89 v90 back)
  let u59 := forceCmp t 4 24 rfl (fun back => blockCmp p 29 5 24 4 rfl rfl v65 u34 back)
  let v23 := forceCmp t 18 3 rfl (fun back => blockCmp p 3 18 4 24 rfl rfl back v27 u59)
  let u60 := forceCmp t 23 24 rfl (fun back => blockCmp p 29 5 24 23 rfl rfl v65 u34 back)
  let v53 := forceCmp t 23 3 rfl (fun back => blockCmp p 18 3 23 24 rfl rfl v23 back u60)
  let v19 := forceCmp t 13 3 rfl (fun back => blockCmp p 9 23 3 13 rfl rfl u56 v53 back)
  let u82 := forceCmp t 13 28 rfl (fun back => blockCmp p 9 28 13 3 rfl rfl u87 back v19)
  let u30 := forceCmp t 18 19 rfl (fun back => blockCmp p 19 18 13 28 rfl rfl back v22 u82)
  let v32 := forceCmp t 20 5 rfl (fun back => blockCmp p 9 29 5 20 rfl rfl u89 v65 back)
  let u4 := forceCmp t 10 19 rfl (fun back => c53 r t p back u30 v32 u59 u34 v90)
  let u64 := forceCmp t 10 29 rfl (fun back => blockCmp p 9 29 10 19 rfl rfl u89 back u4)
  let u83 := forceCmp t 8 28 rfl (fun back => blockCmp p 10 29 28 8 rfl rfl u64 v90 back)
  let u79 := forceCmp t 8 13 rfl (fun back => c46 r t p u34 back u83 v65)
  let u52 := forceCmp t 8 23 rfl (fun back => blockCmp p 9 23 8 13 rfl rfl u56 back u79)
  let u25 := forceCmp t 4 14 rfl (fun back => blockCmp p 29 14 4 24 rfl rfl v88 back u59)
  let u57 := forceCmp t 4 23 rfl (fun back => blockCmp p 8 23 4 14 rfl rfl u52 back u25)
  let u54 := forceCmp t 22 23 rfl (fun back => blockCmp p 18 4 23 22 rfl rfl v27 u57 back)
  let v48 := forceCmp t 22 21 rfl (fun back => blockCmp p 21 22 23 24 rfl rfl back u54 u60)
  let v61 := forceCmp t 10 5 rfl (fun back => blockCmp p 20 5 10 19 rfl rfl v32 back u4)
  let u2 := forceCmp t 10 15 rfl (fun back => blockCmp p 15 10 5 24 rfl rfl back v61 u34)
  let v1 := forceCmp t 10 0 rfl (fun back => blockCmp p 0 10 29 14 rfl rfl back u64 v88)
  let u42 := forceCmp t 20 21 rfl (fun back => blockCmp p 22 21 20 5 rfl rfl v48 back v32)
  let v33 := forceCmp t 20 0 rfl (fun back => blockCmp p 10 0 20 21 rfl rfl v1 back u42)
  let u31 := forceCmp t 0 5 rfl (fun back => blockCmp p 9 29 5 0 rfl rfl u89 v65 back)
  let u5 := forceCmp t 0 19 rfl (fun back => blockCmp p 18 19 0 5 rfl rfl u30 back u31)
  let v39 := forceCmp t 20 1 rfl (fun back => blockCmp p 1 20 0 19 rfl rfl back v33 u5)
  let u29 := forceCmp t 4 19 rfl (fun back => blockCmp p 10 19 4 24 rfl rfl u4 back u59)
  let u6 := forceCmp t 15 19 rfl (fun back => blockCmp p 9 4 19 15 rfl rfl v55 u29 back)
  let v9 := forceCmp t 15 1 rfl (fun back => blockCmp p 20 1 15 19 rfl rfl v39 back u6)
  let v41 := forceCmp t 21 1 rfl (fun back => blockCmp p 10 15 1 21 rfl rfl u2 v9 back)
  let v50 := forceCmp t 22 8 rfl (fun back => blockCmp p 8 22 21 1 rfl rfl back v48 v41)
  let u81 := forceCmp t 8 27 rfl (fun back => blockCmp p 27 8 23 24 rfl rfl back u52 u60)
  let u78 := forceCmp t 26 27 rfl (fun back => blockCmp p 22 8 27 26 rfl rfl v50 u81 back)
  let v46 := forceCmp t 22 7 rfl (fun back => blockCmp p 7 22 23 24 rfl rfl back u54 u60)
  let u84 := forceCmp t 27 28 rfl (fun back => blockCmp p 10 29 28 27 rfl rfl u64 v90 back)
  let v77 := forceCmp t 27 7 rfl (fun back => blockCmp p 22 7 27 28 rfl rfl v46 back u84)
  let v80 := forceCmp t 27 13 rfl (fun back => blockCmp p 18 13 27 7 rfl rfl v22 back v77)
  exact blockCmp p 26 27 13 3 rfl rfl u78 v80 v19

private theorem c55 (r : ℕ → ℕ) (t : Distinct r) (p : Blocked r) (u66 : r 25 < r 29) (u2 : r 10 < r 15) (u32 : r 5 < r 20) (u62 : r 10 < r 25) (u6 : r 15 < r 19) (v90 : r 29 < r 28) : False := by
  let v68 := forceCmp t 25 11 rfl (fun back => blockCmp p 11 25 29 28 rfl rfl back u66 v90)
  let v8 := forceCmp t 15 11 rfl (fun back => blockCmp p 25 11 15 19 rfl rfl v68 back u6)
  let v69 := forceCmp t 25 6 rfl (fun back => blockCmp p 6 25 29 28 rfl rfl back u66 v90)
  let v38 := forceCmp t 20 6 rfl (fun back => blockCmp p 10 25 6 20 rfl rfl u62 v69 back)
  let v67 := forceCmp t 11 6 rfl (fun back => blockCmp p 5 20 6 11 rfl rfl u32 v38 back)
  exact blockCmp p 10 15 11 6 rfl rfl u2 v8 v67

private theorem c56 (r : ℕ → ℕ) (t : Distinct r) (p : Blocked r) (u59 : r 4 < r 24) (u65 : r 5 < r 29) (v90 : r 29 < r 28) : False := by
  let v31 := forceCmp t 5 0 rfl (fun back => blockCmp p 0 5 29 28 rfl rfl back u65 v90)
  let v22 := forceCmp t 18 13 rfl (fun back => c45 r t p u65 back v90)
  let u82 := forceCmp t 13 28 rfl (fun back => blockCmp p 5 29 28 13 rfl rfl u65 v90 back)
  let u30 := forceCmp t 18 19 rfl (fun back => blockCmp p 19 18 13 28 rfl rfl back v22 u82)
  let v27 := forceCmp t 18 4 rfl (fun back => blockCmp p 4 18 13 28 rfl rfl back v22 u82)
  let u35 := forceCmp t 0 24 rfl (fun back => blockCmp p 18 4 24 0 rfl rfl v27 u59 back)
  let u5 := forceCmp t 0 19 rfl (fun back => blockCmp p 18 19 0 24 rfl rfl u30 back u35)
  let u28 := forceCmp t 14 19 rfl (fun back => blockCmp p 5 0 19 14 rfl rfl v31 u5 back)
  let u88 := forceCmp t 14 29 rfl (fun back => blockCmp p 5 29 14 19 rfl rfl u65 back u28)
  let u89 := forceCmp t 9 29 rfl (fun back => c39 r t p back v90)
  let v55 := forceCmp t 9 4 rfl (fun back => c41 r t p back v90)
  let u29 := forceCmp t 4 19 rfl (fun back => blockCmp p 5 0 19 4 rfl rfl v31 u5 back)
  let u4 := forceCmp t 10 19 rfl (fun back => blockCmp p 9 4 19 10 rfl rfl v55 u29 back)
  let u64 := forceCmp t 10 29 rfl (fun back => blockCmp p 9 29 10 19 rfl rfl u89 back u4)
  let u2 := forceCmp t 10 15 rfl (fun back => blockCmp p 15 10 29 28 rfl rfl back u64 v90)
  let u32 := forceCmp t 5 20 rfl (fun back => blockCmp p 20 5 29 28 rfl rfl back u65 v90)
  let v1 := forceCmp t 10 0 rfl (fun back => blockCmp p 0 10 29 28 rfl rfl back u64 v90)
  let u62 := forceCmp t 10 25 rfl (fun back => blockCmp p 25 10 0 24 rfl rfl back v1 u35)
  let u6 := forceCmp t 15 19 rfl (fun back => blockCmp p 9 4 19 15 rfl rfl v55 u29 back)
  let v66 := forceCmp t 29 25 rfl (fun back => c55 r t p back u2 u32 u62 u6 v90)
  let u26 := forceCmp t 14 18 rfl (fun back => blockCmp p 18 14 29 25 rfl rfl back u88 v66)
  let v23 := forceCmp t 18 3 rfl (fun back => blockCmp p 3 18 4 24 rfl rfl back v27 u59)
  let v85 := forceCmp t 14 9 rfl (fun back => blockCmp p 9 14 18 3 rfl rfl back u26 v23)
  let u56 := forceCmp t 9 23 rfl (fun back => blockCmp p 23 9 29 25 rfl rfl back u89 v66)
  let u60 := forceCmp t 23 24 rfl (fun back => blockCmp p 10 0 24 23 rfl rfl v1 u35 back)
  let v53 := forceCmp t 23 3 rfl (fun back => blockCmp p 18 3 23 24 rfl rfl v23 back u60)
  exact blockCmp p 14 9 23 3 rfl rfl v85 u56 v53

private theorem c57 (r : ℕ → ℕ) (t : Distinct r) (p : Blocked r) (u34 : r 5 < r 24) (v90 : r 29 < r 28) : False := by
  let u89 := forceCmp t 9 29 rfl (fun back => c39 r t p back v90)
  let u87 := forceCmp t 9 28 rfl (fun back => cycleBad u89 v90 back)
  let u58 := forceCmp t 9 24 rfl (fun back => blockCmp p 5 24 9 28 rfl rfl u34 back u87)
  let v22 := forceCmp t 18 13 rfl (fun back => c52 r t p back v90)
  let u65 := forceCmp t 5 29 rfl (fun back => c54 r t p back u34 v90)
  let u82 := forceCmp t 13 28 rfl (fun back => blockCmp p 5 29 28 13 rfl rfl u65 v90 back)
  let u30 := forceCmp t 18 19 rfl (fun back => blockCmp p 19 18 13 28 rfl rfl back v22 u82)
  let v31 := forceCmp t 5 0 rfl (fun back => blockCmp p 0 5 29 28 rfl rfl back u65 v90)
  let v59 := forceCmp t 24 4 rfl (fun back => c56 r t p back u65 v90)
  let v29 := forceCmp t 19 4 rfl (fun back => blockCmp p 5 24 4 19 rfl rfl u34 v59 back)
  let v5 := forceCmp t 19 0 rfl (fun back => blockCmp p 5 0 19 4 rfl rfl v31 back v29)
  let v35 := forceCmp t 24 0 rfl (fun back => blockCmp p 18 19 0 24 rfl rfl u30 v5 back)
  let v25 := forceCmp t 14 4 rfl (fun back => blockCmp p 5 24 4 14 rfl rfl u34 v59 back)
  let u88 := forceCmp t 14 29 rfl (fun back => blockCmp p 5 29 14 4 rfl rfl u65 back v25)
  let u61 := forceCmp t 5 10 rfl (fun back => blockCmp p 10 5 24 4 rfl rfl back u34 v59)
  let v4 := forceCmp t 19 10 rfl (fun back => blockCmp p 5 10 19 4 rfl rfl u61 back v29)
  let v64 := forceCmp t 29 10 rfl (fun back => blockCmp p 18 19 10 29 rfl rfl u30 v4 back)
  let u1 := forceCmp t 0 10 rfl (fun back => blockCmp p 14 29 10 0 rfl rfl u88 v64 back)
  exact blockCmp p 9 24 0 10 rfl rfl u58 v35 u1

private theorem c58 (r : ℕ → ℕ) (t : Distinct r) (p : Blocked r) (v4 : r 19 < r 10) (v90 : r 29 < r 28) : False := by
  let v34 := forceCmp t 24 5 rfl (fun back => c57 r t p back v90)
  let v65 := forceCmp t 29 5 rfl (fun back => blockCmp p 24 5 29 28 rfl rfl v34 back v90)
  let u89 := forceCmp t 9 29 rfl (fun back => c39 r t p back v90)
  let v64 := forceCmp t 29 10 rfl (fun back => blockCmp p 19 10 29 28 rfl rfl v4 back v90)
  let u58 := forceCmp t 9 24 rfl (fun back => blockCmp p 24 9 29 10 rfl rfl back u89 v64)
  let u1 := forceCmp t 0 10 rfl (fun back => blockCmp p 9 29 10 0 rfl rfl u89 v64 back)
  let u35 := forceCmp t 0 24 rfl (fun back => blockCmp p 9 24 0 10 rfl rfl u58 back u1)
  let v2 := forceCmp t 15 10 rfl (fun back => blockCmp p 9 29 10 15 rfl rfl u89 v64 back)
  let v55 := forceCmp t 9 4 rfl (fun back => c41 r t p back v90)
  let v29 := forceCmp t 19 4 rfl (fun back => blockCmp p 9 4 19 10 rfl rfl v55 back v4)
  exact c51 r t p v34 v65 u89 u35 v2 v4 v29 u58

private theorem c59 (r : ℕ → ℕ) (t : Distinct r) (p : Blocked r) (v90 : r 29 < r 28) : False := by
  let u89 := forceCmp t 9 29 rfl (fun back => c39 r t p back v90)
  let u4 := forceCmp t 10 19 rfl (fun back => c58 r t p back v90)
  let u64 := forceCmp t 10 29 rfl (fun back => blockCmp p 9 29 10 19 rfl rfl u89 back u4)
  let u2 := forceCmp t 10 15 rfl (fun back => blockCmp p 15 10 29 28 rfl rfl back u64 v90)
  let v1 := forceCmp t 10 0 rfl (fun back => blockCmp p 0 10 29 28 rfl rfl back u64 v90)
  let v55 := forceCmp t 9 4 rfl (fun back => c41 r t p back v90)
  let v22 := forceCmp t 18 13 rfl (fun back => c52 r t p back v90)
  let v27 := forceCmp t 18 4 rfl (fun back => blockCmp p 9 4 18 13 rfl rfl v55 back v22)
  let v34 := forceCmp t 24 5 rfl (fun back => c57 r t p back v90)
  let v59 := forceCmp t 24 4 rfl (fun back => blockCmp p 18 4 24 5 rfl rfl v27 back v34)
  let v35 := forceCmp t 24 0 rfl (fun back => blockCmp p 10 0 24 4 rfl rfl v1 back v59)
  let u30 := forceCmp t 18 19 rfl (fun back => blockCmp p 10 19 18 13 rfl rfl u4 back v22)
  let v65 := forceCmp t 29 5 rfl (fun back => blockCmp p 24 5 29 28 rfl rfl v34 back v90)
  let u31 := forceCmp t 0 5 rfl (fun back => blockCmp p 9 29 5 0 rfl rfl u89 v65 back)
  let u5 := forceCmp t 0 19 rfl (fun back => blockCmp p 18 19 0 5 rfl rfl u30 back u31)
  let v58 := forceCmp t 24 9 rfl (fun back => blockCmp p 9 24 0 19 rfl rfl back v35 u5)
  let u66 := forceCmp t 25 29 rfl (fun back => blockCmp p 24 9 29 25 rfl rfl v58 u89 back)
  let v68 := forceCmp t 25 11 rfl (fun back => blockCmp p 11 25 29 28 rfl rfl back u66 v90)
  let u28 := forceCmp t 14 19 rfl (fun back => blockCmp p 24 0 19 14 rfl rfl v35 u5 back)
  let v85 := forceCmp t 14 9 rfl (fun back => blockCmp p 24 9 14 19 rfl rfl v58 back u28)
  let u56 := forceCmp t 9 23 rfl (fun back => blockCmp p 23 9 29 5 rfl rfl back u89 v65)
  let u26 := forceCmp t 14 18 rfl (fun back => blockCmp p 18 14 9 23 rfl rfl back v85 u56)
  let u53 := forceCmp t 3 23 rfl (fun back => blockCmp p 14 9 23 3 rfl rfl v85 u56 back)
  let u23 := forceCmp t 3 18 rfl (fun back => blockCmp p 14 18 3 23 rfl rfl u26 back u53)
  let u6 := forceCmp t 15 19 rfl (fun back => blockCmp p 3 18 19 15 rfl rfl u23 u30 back)
  let v8 := forceCmp t 15 11 rfl (fun back => blockCmp p 25 11 15 19 rfl rfl v68 back u6)
  let v3 := forceCmp t 15 0 rfl (fun back => blockCmp p 24 0 15 11 rfl rfl v35 back v8)
  let v9 := forceCmp t 15 1 rfl (fun back => blockCmp p 1 15 0 5 rfl rfl back v3 u31)
  let u87 := forceCmp t 9 28 rfl (fun back => cycleBad u89 v90 back)
  let v36 := forceCmp t 24 20 rfl (fun back => blockCmp p 20 24 9 28 rfl rfl back v58 u87)
  let u72 := forceCmp t 25 26 rfl (fun back => blockCmp p 26 25 29 28 rfl rfl back u66 v90)
  let u84 := forceCmp t 27 28 rfl (fun back => blockCmp p 10 29 28 27 rfl rfl u64 v90 back)
  let v78 := forceCmp t 27 26 rfl (fun back => blockCmp p 25 26 27 28 rfl rfl u72 back u84)
  let v70 := forceCmp t 26 11 rfl (fun back => blockCmp p 10 15 11 26 rfl rfl u2 v8 back)
  let u7 := forceCmp t 1 11 rfl (fun back => blockCmp p 27 26 11 1 rfl rfl v78 v70 back)
  let u39 := forceCmp t 1 20 rfl (fun back => blockCmp p 24 20 1 11 rfl rfl v36 back u7)
  exact blockCmp p 10 15 1 20 rfl rfl u2 v9 u39

private theorem c60 (r : ℕ → ℕ) (t : Distinct r) (p : Blocked r) (u5 : r 0 < r 19) (v35 : r 24 < r 0) (_u4 : r 10 < r 19) (u56 : r 9 < r 23) (v55 : r 9 < r 4) (_v84 : r 28 < r 27) (v83 : r 28 < r 8) : False := by
  let v58 := forceCmp t 24 9 rfl (fun back => blockCmp p 9 24 0 19 rfl rfl back v35 u5)
  let u28 := forceCmp t 14 19 rfl (fun back => blockCmp p 24 0 19 14 rfl rfl v35 u5 back)
  let v85 := forceCmp t 14 9 rfl (fun back => blockCmp p 24 9 14 19 rfl rfl v58 back u28)
  let u52 := forceCmp t 8 23 rfl (fun back => blockCmp p 14 9 23 8 rfl rfl v85 u56 back)
  let v87 := forceCmp t 28 9 rfl (fun back => blockCmp p 24 9 28 8 rfl rfl v58 back v83)
  let v29 := forceCmp t 19 4 rfl (fun back => blockCmp p 28 9 4 19 rfl rfl v87 v55 back)
  let v57 := forceCmp t 23 4 rfl (fun back => blockCmp p 0 19 4 23 rfl rfl u5 v29 back)
  exact blockCmp p 28 8 23 4 rfl rfl v83 u52 v57

private theorem c61 (r : ℕ → ℕ) (t : Distinct r) (p : Blocked r) (v5 : r 19 < r 0) (u56 : r 9 < r 23) (u4 : r 10 < r 19) (u64 : r 10 < r 29) (u31 : r 0 < r 5) (v65 : r 29 < r 5) : False := by
  let v30 := forceCmp t 19 18 rfl (fun back => blockCmp p 18 19 0 5 rfl rfl back v5 u31)
  let u23 := forceCmp t 3 18 rfl (fun back => blockCmp p 10 19 18 3 rfl rfl u4 v30 back)
  let u53 := forceCmp t 3 23 rfl (fun back => blockCmp p 9 23 3 18 rfl rfl u56 back u23)
  let v29 := forceCmp t 19 4 rfl (fun back => blockCmp p 4 19 0 5 rfl rfl back v5 u31)
  let v57 := forceCmp t 23 4 rfl (fun back => blockCmp p 10 19 4 23 rfl rfl u4 v29 back)
  let v88 := forceCmp t 29 14 rfl (fun back => c32 r t p v65 v5 back)
  let u25 := forceCmp t 4 14 rfl (fun back => blockCmp p 10 29 14 4 rfl rfl u64 v88 back)
  exact blockCmp p 3 23 4 14 rfl rfl u53 v57 u25

private theorem c62 (r : ℕ → ℕ) (t : Distinct r) (p : Blocked r) (v65 : r 29 < r 5) (u4 : r 10 < r 19) (u89 : r 9 < r 29) : False := by
  let u56 := forceCmp t 9 23 rfl (fun back => blockCmp p 23 9 29 5 rfl rfl back u89 v65)
  let u64 := forceCmp t 10 29 rfl (fun back => blockCmp p 9 29 10 19 rfl rfl u89 back u4)
  let u31 := forceCmp t 0 5 rfl (fun back => blockCmp p 9 29 5 0 rfl rfl u89 v65 back)
  let u5 := forceCmp t 0 19 rfl (fun back => c61 r t p back u56 u4 u64 u31 v65)
  let v55 := forceCmp t 9 4 rfl (fun back => blockCmp p 4 9 29 5 rfl rfl back u89 v65)
  let u90 := forceCmp t 28 29 rfl (fun back => c59 r t p back)
  let v84 := forceCmp t 28 27 rfl (fun back => blockCmp p 27 28 29 5 rfl rfl back u90 v65)
  let v83 := forceCmp t 28 8 rfl (fun back => blockCmp p 8 28 29 5 rfl rfl back u90 v65)
  let u35 := forceCmp t 0 24 rfl (fun back => c60 r t p u5 back u4 u56 v55 v84 v83)
  let u58 := forceCmp t 9 24 rfl (fun back => blockCmp p 0 24 9 29 rfl rfl u35 back u89)
  let v34 := forceCmp t 24 5 rfl (fun back => blockCmp p 28 29 5 24 rfl rfl u90 v65 back)
  let u85 := forceCmp t 9 14 rfl (fun back => blockCmp p 14 9 24 5 rfl rfl back u58 v34)
  let u87 := forceCmp t 9 28 rfl (fun back => blockCmp p 28 9 24 5 rfl rfl back u58 v34)
  let v82 := forceCmp t 28 13 rfl (fun back => blockCmp p 13 28 29 5 rfl rfl back u90 v65)
  let v22 := forceCmp t 18 13 rfl (fun back => blockCmp p 9 28 13 18 rfl rfl u87 v82 back)
  let v26 := forceCmp t 18 14 rfl (fun back => blockCmp p 9 14 18 13 rfl rfl u85 back v22)
  let v27 := forceCmp t 18 4 rfl (fun back => blockCmp p 9 4 18 13 rfl rfl v55 back v22)
  let v59 := forceCmp t 24 4 rfl (fun back => blockCmp p 18 4 24 5 rfl rfl v27 back v34)
  let v25 := forceCmp t 14 4 rfl (fun back => blockCmp p 0 24 4 14 rfl rfl u35 v59 back)
  let u88 := forceCmp t 14 29 rfl (fun back => blockCmp p 10 29 14 4 rfl rfl u64 back v25)
  exact blockCmp p 18 14 29 5 rfl rfl v26 u88 v65

private theorem c63 (r : ℕ → ℕ) (t : Distinct r) (p : Blocked r) (v29 : r 19 < r 4) (u3 : r 0 < r 15) (u1 : r 0 < r 10) (u6 : r 15 < r 19) (u4 : r 10 < r 19) : False := by
  let v8 := forceCmp t 15 11 rfl (fun back => blockCmp p 11 15 19 4 rfl rfl back u6 v29)
  let u62 := forceCmp t 10 25 rfl (fun back => blockCmp p 25 10 19 4 rfl rfl back u4 v29)
  let u68 := forceCmp t 11 25 rfl (fun back => blockCmp p 0 10 25 11 rfl rfl u1 u62 back)
  exact blockCmp p 0 15 11 25 rfl rfl u3 v8 u68

private theorem c64 (r : ℕ → ℕ) (t : Distinct r) (p : Blocked r) (v34 : r 24 < r 5) (u5 : r 0 < r 19) (u58 : r 9 < r 24) (u4 : r 10 < r 19) (u65 : r 5 < r 29) (u35 : r 0 < r 24) : False := by
  let v59 := forceCmp t 24 4 rfl (fun back => blockCmp p 4 24 5 29 rfl rfl back v34 u65)
  let u31 := forceCmp t 0 5 rfl (fun back => cycleBad u35 v34 back)
  let u88 := forceCmp t 14 29 rfl (fun back => blockCmp p 0 5 29 14 rfl rfl u31 u65 back)
  let v25 := forceCmp t 14 4 rfl (fun back => blockCmp p 24 4 14 29 rfl rfl v59 back u88)
  let v60 := forceCmp t 24 23 rfl (fun back => blockCmp p 23 24 5 29 rfl rfl back v34 u65)
  let u53 := forceCmp t 3 23 rfl (fun back => blockCmp p 0 24 23 3 rfl rfl u35 v60 back)
  let u3 := forceCmp t 0 15 rfl (fun back => blockCmp p 15 0 5 29 rfl rfl back u31 u65)
  let u1 := forceCmp t 0 10 rfl (fun back => blockCmp p 10 0 24 4 rfl rfl back u35 v59)
  let u85 := forceCmp t 9 14 rfl (fun back => blockCmp p 14 9 24 5 rfl rfl back u58 v34)
  let u28 := forceCmp t 14 19 rfl (fun back => blockCmp p 0 19 14 29 rfl rfl u5 back u88)
  let u6 := forceCmp t 15 19 rfl (fun back => blockCmp p 9 14 19 15 rfl rfl u85 u28 back)
  let u29 := forceCmp t 4 19 rfl (fun back => c63 r t p back u3 u1 u6 u4)
  let u57 := forceCmp t 4 23 rfl (fun back => blockCmp p 3 23 4 19 rfl rfl u53 back u29)
  let u86 := forceCmp t 14 28 rfl (fun back => blockCmp p 28 14 4 23 rfl rfl back v25 u57)
  let u52 := forceCmp t 8 23 rfl (fun back => blockCmp p 0 24 23 8 rfl rfl u35 v60 back)
  let u83 := forceCmp t 8 28 rfl (fun back => blockCmp p 14 28 8 23 rfl rfl u86 back u52)
  let u90 := forceCmp t 28 29 rfl (fun back => blockCmp p 0 5 29 28 rfl rfl u31 u65 back)
  let u50 := forceCmp t 8 22 rfl (fun back => blockCmp p 22 8 28 29 rfl rfl back u83 u90)
  let v36 := forceCmp t 24 20 rfl (fun back => blockCmp p 20 24 4 19 rfl rfl back v59 u29)
  let v42 := forceCmp t 21 20 rfl (fun back => blockCmp p 9 24 20 21 rfl rfl u58 v36 back)
  let u48 := forceCmp t 21 22 rfl (fun back => blockCmp p 8 22 21 20 rfl rfl u50 back v42)
  let u54 := forceCmp t 22 23 rfl (fun back => blockCmp p 0 24 23 22 rfl rfl u35 v60 back)
  let v41 := forceCmp t 21 1 rfl (fun back => blockCmp p 1 21 22 23 rfl rfl back u48 u54)
  let v61 := forceCmp t 10 5 rfl (fun back => blockCmp p 24 5 10 19 rfl rfl v34 back u4)
  let u39 := forceCmp t 1 20 rfl (fun back => blockCmp p 9 24 20 1 rfl rfl u58 v36 back)
  let u32 := forceCmp t 5 20 rfl (fun back => blockCmp p 1 20 5 29 rfl rfl u39 back u65)
  let u2 := forceCmp t 10 15 rfl (fun back => blockCmp p 15 10 5 20 rfl rfl back v61 u32)
  let u9 := forceCmp t 1 15 rfl (fun back => blockCmp p 10 15 1 20 rfl rfl u2 back u39)
  exact blockCmp p 21 1 15 19 rfl rfl v41 u9 u6

private theorem c65 (r : ℕ → ℕ) (t : Distinct r) (p : Blocked r) (v60 : r 24 < r 23) (u50 : r 8 < r 22) (u66 : r 25 < r 29) (u86 : r 14 < r 28) (v49 : r 8 < r 3) (u4 : r 10 < r 19) (u34 : r 5 < r 24) : False := by
  let u61 := forceCmp t 5 10 rfl (fun back => blockCmp p 10 5 24 23 rfl rfl back u34 v60)
  let u30 := forceCmp t 18 19 rfl (fun back => blockCmp p 5 10 19 18 rfl rfl u61 u4 back)
  let v23 := forceCmp t 18 3 rfl (fun back => blockCmp p 8 3 18 19 rfl rfl v49 back u30)
  let u53 := forceCmp t 3 23 rfl (fun back => blockCmp p 5 24 23 3 rfl rfl u34 v60 back)
  let v26 := forceCmp t 18 14 rfl (fun back => blockCmp p 14 18 3 23 rfl rfl back v23 u53)
  let u84 := forceCmp t 27 28 rfl (fun back => blockCmp p 18 14 28 27 rfl rfl v26 u86 back)
  let u29 := forceCmp t 4 19 rfl (fun back => blockCmp p 5 10 19 4 rfl rfl u61 u4 back)
  let u59 := forceCmp t 4 24 rfl (fun back => blockCmp p 5 24 4 19 rfl rfl u34 back u29)
  let u65 := forceCmp t 5 29 rfl (fun back => blockCmp p 29 5 24 23 rfl rfl back u34 v60)
  let u90 := forceCmp t 28 29 rfl (fun back => c56 r t p u59 u65 back)
  let v77 := forceCmp t 27 7 rfl (fun back => blockCmp p 7 27 28 29 rfl rfl back u84 u90)
  let u54 := forceCmp t 22 23 rfl (fun back => blockCmp p 5 24 23 22 rfl rfl u34 v60 back)
  let v46 := forceCmp t 22 7 rfl (fun back => blockCmp p 27 7 22 23 rfl rfl v77 back u54)
  let u63 := forceCmp t 5 25 rfl (fun back => blockCmp p 25 5 24 23 rfl rfl back u34 v60)
  let v78 := forceCmp t 27 26 rfl (fun back => blockCmp p 26 27 28 29 rfl rfl back u84 u90)
  let u72 := forceCmp t 25 26 rfl (fun back => blockCmp p 27 26 25 29 rfl rfl v78 back u66)
  let u75 := forceCmp t 7 26 rfl (fun back => blockCmp p 5 25 26 7 rfl rfl u63 u72 back)
  exact blockCmp p 8 22 7 26 rfl rfl u50 v46 u75

private theorem c66 (r : ℕ → ℕ) (t : Distinct r) (p : Blocked r) (u53 : r 3 < r 23) (u87 : r 9 < r 28) (u5 : r 0 < r 19) (v49 : r 8 < r 3) (u60 : r 23 < r 24) : False := by
  let u19 := forceCmp t 3 13 rfl (fun back => blockCmp p 13 3 23 24 rfl rfl back u53 u60)
  let u34 := forceCmp t 5 24 rfl (fun back => blockCmp p 3 23 24 5 rfl rfl u53 u60 back)
  let u90 := forceCmp t 28 29 rfl (fun back => c57 r t p u34 back)
  let v82 := forceCmp t 28 13 rfl (fun back => blockCmp p 3 13 28 29 rfl rfl u19 back u90)
  let u23 := forceCmp t 3 18 rfl (fun back => blockCmp p 18 3 23 24 rfl rfl back u53 u60)
  let v30 := forceCmp t 19 18 rfl (fun back => blockCmp p 8 3 18 19 rfl rfl v49 u23 back)
  let u22 := forceCmp t 13 18 rfl (fun back => blockCmp p 0 19 18 13 rfl rfl u5 v30 back)
  exact blockCmp p 9 28 13 18 rfl rfl u87 v82 u22

private theorem c67 (r : ℕ → ℕ) (t : Distinct r) (p : Blocked r) (u83 : r 8 < r 28) (u28 : r 14 < r 19) (u5 : r 0 < r 19) (u34 : r 5 < r 24) (u29 : r 4 < r 19) (u89 : r 9 < r 29) (u58 : r 9 < r 24) (u4 : r 10 < r 19) : False := by
  let u90 := forceCmp t 28 29 rfl (fun back => c57 r t p u34 back)
  let u52 := forceCmp t 8 23 rfl (fun back => blockCmp p 23 8 28 29 rfl rfl back u83 u90)
  let u56 := forceCmp t 9 23 rfl (fun back => blockCmp p 8 23 9 29 rfl rfl u52 back u89)
  let u87 := forceCmp t 9 28 rfl (fun back => blockCmp p 8 28 9 24 rfl rfl u83 back u58)
  let v49 := forceCmp t 8 3 rfl (fun back => blockCmp p 3 8 28 29 rfl rfl back u83 u90)
  let u50 := forceCmp t 8 22 rfl (fun back => blockCmp p 22 8 28 29 rfl rfl back u83 u90)
  let u66 := forceCmp t 25 29 rfl (fun back => blockCmp p 8 28 29 25 rfl rfl u83 u90 back)
  let u86 := forceCmp t 14 28 rfl (fun back => blockCmp p 8 28 14 19 rfl rfl u83 back u28)
  let u60 := forceCmp t 23 24 rfl (fun back => c65 r t p back u50 u66 u86 v49 u4 u34)
  let v53 := forceCmp t 23 3 rfl (fun back => c66 r t p back u87 u5 v49 u60)
  let u85 := forceCmp t 9 14 rfl (fun back => blockCmp p 14 9 23 3 rfl rfl back u56 v53)
  let u79 := forceCmp t 8 13 rfl (fun back => blockCmp p 13 8 23 24 rfl rfl back u52 u60)
  let u57 := forceCmp t 4 23 rfl (fun back => blockCmp p 8 23 4 19 rfl rfl u52 back u29)
  let v19 := forceCmp t 13 3 rfl (fun back => blockCmp p 4 23 3 13 rfl rfl u57 v53 back)
  let u82 := forceCmp t 13 28 rfl (fun back => blockCmp p 14 28 13 3 rfl rfl u86 back v19)
  let u22 := forceCmp t 13 18 rfl (fun back => blockCmp p 18 13 28 29 rfl rfl back u82 u90)
  let u26 := forceCmp t 14 18 rfl (fun back => blockCmp p 8 13 18 14 rfl rfl u79 u22 back)
  let u23 := forceCmp t 3 18 rfl (fun back => blockCmp p 9 14 18 3 rfl rfl u85 u26 back)
  exact blockCmp p 9 23 3 18 rfl rfl u56 v53 u23

private theorem c68 (r : ℕ → ℕ) (t : Distinct r) (p : Blocked r) (v49 : r 8 < r 3) (v23 : r 18 < r 3) (u58 : r 9 < r 24) (v53 : r 23 < r 3) (u28 : r 14 < r 19) (v83 : r 28 < r 8) : False := by
  let v87 := forceCmp t 28 9 rfl (fun back => blockCmp p 9 28 8 3 rfl rfl back v83 v49)
  let v56 := forceCmp t 23 9 rfl (fun back => blockCmp p 28 9 23 3 rfl rfl v87 back v53)
  let v86 := forceCmp t 28 14 rfl (fun back => blockCmp p 14 28 8 3 rfl rfl back v83 v49)
  let v26 := forceCmp t 18 14 rfl (fun back => blockCmp p 28 14 18 3 rfl rfl v86 back v23)
  let u85 := forceCmp t 9 14 rfl (fun back => blockCmp p 18 14 9 24 rfl rfl v26 back u58)
  exact blockCmp p 23 9 14 19 rfl rfl v56 u85 u28

private theorem c69 (r : ℕ → ℕ) (t : Distinct r) (p : Blocked r) (v23 : r 18 < r 3) (v53 : r 23 < r 3) (u88 : r 14 < r 29) (v83 : r 28 < r 8) (v52 : r 23 < r 8) (u58 : r 9 < r 24) (u59 : r 4 < r 24) (u28 : r 14 < r 19) : False := by
  let u49 := forceCmp t 3 8 rfl (fun back => c68 r t p back v23 u58 v53 u28 v83)
  let v26 := forceCmp t 18 14 rfl (fun back => blockCmp p 14 18 3 8 rfl rfl back v23 u49)
  let v86 := forceCmp t 28 14 rfl (fun back => blockCmp p 18 14 28 8 rfl rfl v26 back v83)
  let v27 := forceCmp t 18 4 rfl (fun back => blockCmp p 4 18 3 8 rfl rfl back v23 u49)
  let v57 := forceCmp t 23 4 rfl (fun back => blockCmp p 18 4 23 8 rfl rfl v27 back v52)
  let v25 := forceCmp t 14 4 rfl (fun back => blockCmp p 23 4 14 29 rfl rfl v57 back u88)
  exact blockCmp p 28 14 4 24 rfl rfl v86 v25 u59

private theorem c70 (r : ℕ → ℕ) (t : Distinct r) (p : Blocked r) (v53 : r 23 < r 3) (v52 : r 23 < r 8) (u58 : r 9 < r 24) (u4 : r 10 < r 19) (u28 : r 14 < r 19) (u89 : r 9 < r 29) (v83 : r 28 < r 8) (u1 : r 0 < r 10) (u59 : r 4 < r 24) : False := by
  let u5 := forceCmp t 0 19 rfl (fun back => cycleBad u1 u4 back)
  let u64 := forceCmp t 10 29 rfl (fun back => blockCmp p 9 29 10 19 rfl rfl u89 back u4)
  let u88 := forceCmp t 14 29 rfl (fun back => blockCmp p 0 10 29 14 rfl rfl u1 u64 back)
  let u23 := forceCmp t 3 18 rfl (fun back => c69 r t p back v53 u88 v83 v52 u58 u59 u28)
  let v30 := forceCmp t 19 18 rfl (fun back => blockCmp p 23 3 18 19 rfl rfl v53 u23 back)
  let u31 := forceCmp t 0 5 rfl (fun back => blockCmp p 5 0 19 18 rfl rfl back u5 v30)
  let u65 := forceCmp t 5 29 rfl (fun back => c62 r t p back u4 u89)
  let u3 := forceCmp t 0 15 rfl (fun back => blockCmp p 15 0 5 29 rfl rfl back u31 u65)
  let u62 := forceCmp t 10 25 rfl (fun back => blockCmp p 25 10 19 18 rfl rfl back u4 v30)
  let u68 := forceCmp t 11 25 rfl (fun back => blockCmp p 0 10 25 11 rfl rfl u1 u62 back)
  let u8 := forceCmp t 11 15 rfl (fun back => blockCmp p 0 15 11 25 rfl rfl u3 back u68)
  let v6 := forceCmp t 19 15 rfl (fun back => blockCmp p 11 15 19 18 rfl rfl u8 back v30)
  let u86 := forceCmp t 14 28 rfl (fun back => blockCmp p 28 14 19 15 rfl rfl back u28 v6)
  let v25 := forceCmp t 14 4 rfl (fun back => blockCmp p 4 14 28 8 rfl rfl back u86 v83)
  let u29 := forceCmp t 4 19 rfl (fun back => blockCmp p 10 19 4 24 rfl rfl u4 back u59)
  let u57 := forceCmp t 4 23 rfl (fun back => blockCmp p 23 4 19 15 rfl rfl back u29 v6)
  exact blockCmp p 14 4 23 3 rfl rfl v25 u57 v53

private theorem c71 (r : ℕ → ℕ) (t : Distinct r) (p : Blocked r) (u60 : r 23 < r 24) (u1 : r 0 < r 10) (u4 : r 10 < r 19) (u28 : r 14 < r 19) (u29 : r 4 < r 19) (u89 : r 9 < r 29) (u58 : r 9 < r 24) (v83 : r 28 < r 8) (u59 : r 4 < r 24) : False := by
  let v52 := forceCmp t 23 8 rfl (fun back => blockCmp p 28 8 23 24 rfl rfl v83 back u60)
  let u53 := forceCmp t 3 23 rfl (fun back => c70 r t p back v52 u58 u4 u28 u89 v83 u1 u59)
  let u19 := forceCmp t 3 13 rfl (fun back => blockCmp p 13 3 23 24 rfl rfl back u53 u60)
  let u90 := forceCmp t 28 29 rfl (fun back => c59 r t p back)
  let v82 := forceCmp t 28 13 rfl (fun back => blockCmp p 3 13 28 29 rfl rfl u19 back u90)
  let u57 := forceCmp t 4 23 rfl (fun back => blockCmp p 3 23 4 19 rfl rfl u53 back u29)
  let u27 := forceCmp t 4 18 rfl (fun back => blockCmp p 18 4 23 8 rfl rfl back u57 v52)
  let v79 := forceCmp t 13 8 rfl (fun back => blockCmp p 4 23 8 13 rfl rfl u57 v52 back)
  let u22 := forceCmp t 13 18 rfl (fun back => blockCmp p 4 18 13 8 rfl rfl u27 back v79)
  let v30 := forceCmp t 19 18 rfl (fun back => blockCmp p 28 13 18 19 rfl rfl v82 u22 back)
  let u62 := forceCmp t 10 25 rfl (fun back => blockCmp p 25 10 19 18 rfl rfl back u4 v30)
  let u56 := forceCmp t 9 23 rfl (fun back => blockCmp p 3 23 9 29 rfl rfl u53 back u89)
  let u85 := forceCmp t 9 14 rfl (fun back => blockCmp p 14 9 23 8 rfl rfl back u56 v52)
  let u6 := forceCmp t 15 19 rfl (fun back => blockCmp p 9 14 19 15 rfl rfl u85 u28 back)
  let v8 := forceCmp t 15 11 rfl (fun back => blockCmp p 11 15 19 18 rfl rfl back u6 v30)
  let u25 := forceCmp t 4 14 rfl (fun back => blockCmp p 14 4 23 8 rfl rfl back u57 v52)
  let u64 := forceCmp t 10 29 rfl (fun back => blockCmp p 9 29 10 19 rfl rfl u89 back u4)
  let u88 := forceCmp t 14 29 rfl (fun back => blockCmp p 0 10 29 14 rfl rfl u1 u64 back)
  let u66 := forceCmp t 25 29 rfl (fun back => blockCmp p 4 14 29 25 rfl rfl u25 u88 back)
  let v68 := forceCmp t 25 11 rfl (fun back => blockCmp p 15 11 25 29 rfl rfl v8 back u66)
  exact blockCmp p 0 10 25 11 rfl rfl u1 u62 v68

private theorem c72 (r : ℕ → ℕ) (t : Distinct r) (p : Blocked r) (u23 : r 3 < r 18) (u3 : r 0 < r 15) (u54 : r 22 < r 23) (u6 : r 15 < r 19) (u30 : r 18 < r 19) (v86 : r 28 < r 14) (u88 : r 14 < r 29) : False := by
  let u26 := forceCmp t 14 18 rfl (fun back => blockCmp p 3 18 14 29 rfl rfl u23 back u88)
  let u24 := forceCmp t 17 18 rfl (fun back => blockCmp p 28 14 18 17 rfl rfl v86 u26 back)
  let v17 := forceCmp t 17 2 rfl (fun back => blockCmp p 2 17 18 19 rfl rfl back u24 u30)
  let u51 := forceCmp t 3 22 rfl (fun back => blockCmp p 22 3 18 19 rfl rfl back u23 u30)
  let v18 := forceCmp t 17 16 rfl (fun back => blockCmp p 16 17 18 19 rfl rfl back u24 u30)
  let u12 := forceCmp t 15 16 rfl (fun back => blockCmp p 17 16 15 19 rfl rfl v18 back u6)
  let u15 := forceCmp t 2 16 rfl (fun back => blockCmp p 0 15 16 2 rfl rfl u3 u12 back)
  let u47 := forceCmp t 2 22 rfl (fun back => blockCmp p 3 22 2 16 rfl rfl u51 back u15)
  exact blockCmp p 17 2 22 23 rfl rfl v17 u47 u54

private theorem c73 (r : ℕ → ℕ) (t : Distinct r) (p : Blocked r) (u49 : r 3 < r 8) (v84 : r 28 < r 27) (u29 : r 4 < r 19) (u52 : r 8 < r 23) (u89 : r 9 < r 29) (v23 : r 18 < r 3) : False := by
  let v27 := forceCmp t 18 4 rfl (fun back => blockCmp p 4 18 3 8 rfl rfl back v23 u49)
  let v81 := forceCmp t 27 8 rfl (fun back => blockCmp p 18 3 8 27 rfl rfl v23 u49 back)
  let v77 := forceCmp t 27 7 rfl (fun back => blockCmp p 7 27 8 23 rfl rfl back v81 u52)
  let v87 := forceCmp t 28 9 rfl (fun back => blockCmp p 9 28 27 7 rfl rfl back v84 v77)
  let u55 := forceCmp t 4 9 rfl (fun back => blockCmp p 28 9 4 19 rfl rfl v87 back u29)
  exact blockCmp p 18 4 9 29 rfl rfl v27 u55 u89

private theorem c74 (r : ℕ → ℕ) (t : Distinct r) (p : Blocked r) (u1 : r 0 < r 10) (u29 : r 4 < r 19) (u89 : r 9 < r 29) (u4 : r 10 < r 19) (u35 : r 0 < r 24) (u5 : r 0 < r 19) : False := by
  let u64 := forceCmp t 10 29 rfl (fun back => blockCmp p 9 29 10 19 rfl rfl u89 back u4)
  let u88 := forceCmp t 14 29 rfl (fun back => blockCmp p 0 10 29 14 rfl rfl u1 u64 back)
  let u28 := forceCmp t 14 19 rfl (fun back => blockCmp p 0 19 14 29 rfl rfl u5 back u88)
  let u58 := forceCmp t 9 24 rfl (fun back => blockCmp p 0 24 9 29 rfl rfl u35 back u89)
  let u65 := forceCmp t 5 29 rfl (fun back => c62 r t p back u4 u89)
  let u34 := forceCmp t 5 24 rfl (fun back => c64 r t p back u5 u58 u4 u65 u35)
  let v83 := forceCmp t 28 8 rfl (fun back => c67 r t p back u28 u5 u34 u29 u89 u58 u4)
  let u59 := forceCmp t 4 24 rfl (fun back => blockCmp p 5 24 4 19 rfl rfl u34 back u29)
  let v60 := forceCmp t 24 23 rfl (fun back => c71 r t p back u1 u4 u28 u29 u89 u58 v83 u59)
  let u52 := forceCmp t 8 23 rfl (fun back => blockCmp p 0 24 23 8 rfl rfl u35 v60 back)
  let v86 := forceCmp t 28 14 rfl (fun back => blockCmp p 14 28 8 23 rfl rfl back v83 u52)
  let v84 := forceCmp t 28 27 rfl (fun back => blockCmp p 27 28 14 19 rfl rfl back v86 u28)
  let u3 := forceCmp t 0 15 rfl (fun back => blockCmp p 15 0 24 23 rfl rfl back u35 v60)
  let u54 := forceCmp t 22 23 rfl (fun back => blockCmp p 0 24 23 22 rfl rfl u35 v60 back)
  let u6 := forceCmp t 15 19 rfl (fun back => blockCmp p 28 14 19 15 rfl rfl v86 u28 back)
  let u61 := forceCmp t 5 10 rfl (fun back => blockCmp p 10 5 24 23 rfl rfl back u34 v60)
  let u30 := forceCmp t 18 19 rfl (fun back => blockCmp p 5 10 19 18 rfl rfl u61 u4 back)
  let v23 := forceCmp t 18 3 rfl (fun back => c72 r t p back u3 u54 u6 u30 v86 u88)
  let v49 := forceCmp t 8 3 rfl (fun back => c73 r t p back v84 u29 u52 u89 v23)
  let v87 := forceCmp t 28 9 rfl (fun back => blockCmp p 9 28 8 3 rfl rfl back v83 v49)
  let u55 := forceCmp t 4 9 rfl (fun back => blockCmp p 28 9 4 19 rfl rfl v87 back u29)
  let u27 := forceCmp t 4 18 rfl (fun back => blockCmp p 18 4 9 29 rfl rfl back u55 u89)
  let v26 := forceCmp t 18 14 rfl (fun back => blockCmp p 28 14 18 3 rfl rfl v86 back v23)
  let v24 := forceCmp t 18 17 rfl (fun back => blockCmp p 17 18 14 29 rfl rfl back v26 u88)
  let v21 := forceCmp t 17 3 rfl (fun back => blockCmp p 28 8 3 17 rfl rfl v83 v49 back)
  let u53 := forceCmp t 3 23 rfl (fun back => blockCmp p 0 24 23 3 rfl rfl u35 v60 back)
  let v17 := forceCmp t 17 2 rfl (fun back => blockCmp p 2 17 3 23 rfl rfl back v21 u53)
  exact blockCmp p 4 18 17 2 rfl rfl u27 v24 v17

private theorem c76 (r : ℕ → ℕ) (t : Distinct r) (p : Blocked r) (v28 : r 19 < r 14) (u5 : r 0 < r 19) (u65 : r 5 < r 29) : False := by
  let u31 := forceCmp t 0 5 rfl (fun back => blockCmp p 5 0 19 14 rfl rfl back u5 v28)
  let v88 := forceCmp t 29 14 rfl (fun back => blockCmp p 0 19 14 29 rfl rfl u5 v28 back)
  exact blockCmp p 0 5 29 14 rfl rfl u31 u65 v88

private theorem c77 (r : ℕ → ℕ) (t : Distinct r) (p : Blocked r) (v59 : r 24 < r 4) (u34 : r 5 < r 24) (u4 : r 10 < r 19) : False := by
  let u61 := forceCmp t 5 10 rfl (fun back => blockCmp p 10 5 24 4 rfl rfl back u34 v59)
  let u29 := forceCmp t 4 19 rfl (fun back => blockCmp p 5 10 19 4 rfl rfl u61 u4 back)
  exact blockCmp p 5 24 4 19 rfl rfl u34 v59 u29

private theorem c78 (r : ℕ → ℕ) (t : Distinct r) (p : Blocked r) (v23 : r 18 < r 3) (u60 : r 23 < r 24) (u28 : r 14 < r 19) (u88 : r 14 < r 29) (u59 : r 4 < r 24) (u58 : r 9 < r 24) (v83 : r 28 < r 8) : False := by
  let v53 := forceCmp t 23 3 rfl (fun back => blockCmp p 18 3 23 24 rfl rfl v23 back u60)
  let v52 := forceCmp t 23 8 rfl (fun back => blockCmp p 28 8 23 24 rfl rfl v83 back u60)
  exact c69 r t p v23 v53 u88 v83 v52 u58 u59 u28

private theorem c79 (r : ℕ → ℕ) (t : Distinct r) (p : Blocked r) (u53 : r 3 < r 23) (v1 : r 10 < r 0) (u5 : r 0 < r 19) (_u28 : r 14 < r 19) (u26 : r 14 < r 18) (v52 : r 23 < r 8) (u60 : r 23 < r 24) (u89 : r 9 < r 29) : False := by
  let u19 := forceCmp t 3 13 rfl (fun back => blockCmp p 13 3 23 24 rfl rfl back u53 u60)
  let u4 := forceCmp t 10 19 rfl (fun back => cycleBad u5 back v1)
  let u56 := forceCmp t 9 23 rfl (fun back => blockCmp p 3 23 9 29 rfl rfl u53 back u89)
  let u85 := forceCmp t 9 14 rfl (fun back => blockCmp p 14 9 23 8 rfl rfl back u56 v52)
  let u22 := forceCmp t 13 18 rfl (fun back => blockCmp p 9 14 18 13 rfl rfl u85 u26 back)
  let u90 := forceCmp t 28 29 rfl (fun back => c50 r t p u4 u22 back)
  let v82 := forceCmp t 28 13 rfl (fun back => blockCmp p 3 13 28 29 rfl rfl u19 back u90)
  let v30 := forceCmp t 19 18 rfl (fun back => blockCmp p 28 13 18 19 rfl rfl v82 u22 back)
  let u33 := forceCmp t 0 20 rfl (fun back => blockCmp p 20 0 19 18 rfl rfl back u5 v30)
  let v87 := forceCmp t 28 9 rfl (fun back => blockCmp p 9 28 13 18 rfl rfl back v82 u22)
  let u54 := forceCmp t 22 23 rfl (fun back => blockCmp p 28 9 23 22 rfl rfl v87 u56 back)
  let v48 := forceCmp t 22 21 rfl (fun back => blockCmp p 21 22 23 24 rfl rfl back u54 u60)
  let u36 := forceCmp t 20 24 rfl (fun back => blockCmp p 3 23 24 20 rfl rfl u53 u60 back)
  let u42 := forceCmp t 20 21 rfl (fun back => blockCmp p 22 21 20 24 rfl rfl v48 back u36)
  exact blockCmp p 10 0 20 21 rfl rfl v1 u33 u42

private theorem c80 (r : ℕ → ℕ) (t : Distinct r) (p : Blocked r) (u5 : r 0 < r 19) (u35 : r 0 < r 24) (u89 : r 9 < r 29) (u4 : r 10 < r 19) : False := by
  let u65 := forceCmp t 5 29 rfl (fun back => c62 r t p back u4 u89)
  let u28 := forceCmp t 14 19 rfl (fun back => c76 r t p back u5 u65)
  let u58 := forceCmp t 9 24 rfl (fun back => blockCmp p 0 24 9 29 rfl rfl u35 back u89)
  let u34 := forceCmp t 5 24 rfl (fun back => c64 r t p back u5 u58 u4 u65 u35)
  let u59 := forceCmp t 4 24 rfl (fun back => c77 r t p back u34 u4)
  let u29 := forceCmp t 4 19 rfl (fun back => blockCmp p 10 19 4 24 rfl rfl u4 back u59)
  let v1 := forceCmp t 10 0 rfl (fun back => c74 r t p back u29 u89 u4 u35 u5)
  let u62 := forceCmp t 10 25 rfl (fun back => blockCmp p 25 10 0 24 rfl rfl back v1 u35)
  let u60 := forceCmp t 23 24 rfl (fun back => blockCmp p 10 0 24 23 rfl rfl v1 u35 back)
  let u88 := forceCmp t 14 29 rfl (fun back => blockCmp p 5 29 14 19 rfl rfl u65 back u28)
  let v83 := forceCmp t 28 8 rfl (fun back => c67 r t p back u28 u5 u34 u29 u89 u58 u4)
  let u23 := forceCmp t 3 18 rfl (fun back => c78 r t p back u60 u28 u88 u59 u58 v83)
  let u26 := forceCmp t 14 18 rfl (fun back => blockCmp p 3 18 14 29 rfl rfl u23 back u88)
  let v52 := forceCmp t 23 8 rfl (fun back => blockCmp p 28 8 23 24 rfl rfl v83 back u60)
  let v53 := forceCmp t 23 3 rfl (fun back => c79 r t p back v1 u5 u28 u26 v52 u60 u89)
  let v30 := forceCmp t 19 18 rfl (fun back => blockCmp p 23 3 18 19 rfl rfl v53 u23 back)
  let u33 := forceCmp t 0 20 rfl (fun back => blockCmp p 20 0 19 18 rfl rfl back u5 v30)
  let u38 := forceCmp t 6 20 rfl (fun back => blockCmp p 10 0 20 6 rfl rfl v1 u33 back)
  let u69 := forceCmp t 6 25 rfl (fun back => blockCmp p 10 25 6 20 rfl rfl u62 back u38)
  let v56 := forceCmp t 23 9 rfl (fun back => blockCmp p 9 23 3 18 rfl rfl back v53 u23)
  let u66 := forceCmp t 25 29 rfl (fun back => blockCmp p 23 9 29 25 rfl rfl v56 u89 back)
  let v37 := forceCmp t 6 1 rfl (fun back => blockCmp p 1 6 25 29 rfl rfl back u69 u66)
  let u31 := forceCmp t 0 5 rfl (fun back => blockCmp p 5 0 19 18 rfl rfl back u5 v30)
  let u3 := forceCmp t 0 15 rfl (fun back => blockCmp p 15 0 5 29 rfl rfl back u31 u65)
  let u2 := forceCmp t 10 15 rfl (fun back => cycleBad u3 back v1)
  let u39 := forceCmp t 1 20 rfl (fun back => blockCmp p 10 0 20 1 rfl rfl v1 u33 back)
  let u9 := forceCmp t 1 15 rfl (fun back => blockCmp p 10 15 1 20 rfl rfl u2 back u39)
  let v6 := forceCmp t 19 15 rfl (fun back => blockCmp p 6 1 15 19 rfl rfl v37 u9 back)
  let u86 := forceCmp t 14 28 rfl (fun back => blockCmp p 28 14 19 15 rfl rfl back u28 v6)
  let u40 := forceCmp t 6 21 rfl (fun back => blockCmp p 21 6 25 29 rfl rfl back u69 u66)
  let v42 := forceCmp t 21 20 rfl (fun back => blockCmp p 10 0 20 21 rfl rfl v1 u33 back)
  let v85 := forceCmp t 14 9 rfl (fun back => blockCmp p 23 9 14 18 rfl rfl v56 back u26)
  let u36 := forceCmp t 20 24 rfl (fun back => blockCmp p 14 9 24 20 rfl rfl v85 u58 back)
  let u48 := forceCmp t 21 22 rfl (fun back => blockCmp p 22 21 20 24 rfl rfl back v42 u36)
  let u50 := forceCmp t 8 22 rfl (fun back => blockCmp p 6 21 22 8 rfl rfl u40 u48 back)
  exact blockCmp p 14 28 8 22 rfl rfl u86 v83 u50

private theorem c81 (r : ℕ → ℕ) (t : Distinct r) (p : Blocked r) (v53 : r 23 < r 3) (u85 : r 9 < r 14) (u23 : r 3 < r 18) : False := by
  let v56 := forceCmp t 23 9 rfl (fun back => blockCmp p 9 23 3 18 rfl rfl back v53 u23)
  let u26 := forceCmp t 14 18 rfl (fun back => blockCmp p 23 3 18 14 rfl rfl v53 u23 back)
  exact blockCmp p 23 9 14 18 rfl rfl v56 u85 u26

private theorem c82 (r : ℕ → ℕ) (t : Distinct r) (p : Blocked r) (u35 : r 0 < r 24) (u4 : r 10 < r 19) (u89 : r 9 < r 29) : False := by
  let v5 := forceCmp t 19 0 rfl (fun back => c80 r t p back u35 u89 u4)
  let v28 := forceCmp t 19 14 rfl (fun back => blockCmp p 14 19 0 24 rfl rfl back v5 u35)
  let u58 := forceCmp t 9 24 rfl (fun back => blockCmp p 0 24 9 29 rfl rfl u35 back u89)
  let u85 := forceCmp t 9 14 rfl (fun back => blockCmp p 19 14 9 24 rfl rfl v28 back u58)
  let v30 := forceCmp t 19 18 rfl (fun back => blockCmp p 18 19 0 24 rfl rfl back v5 u35)
  let u23 := forceCmp t 3 18 rfl (fun back => blockCmp p 10 19 18 3 rfl rfl u4 v30 back)
  let u53 := forceCmp t 3 23 rfl (fun back => c81 r t p back u85 u23)
  let u60 := forceCmp t 23 24 rfl (fun back => blockCmp p 19 0 24 23 rfl rfl v5 u35 back)
  let u19 := forceCmp t 3 13 rfl (fun back => blockCmp p 13 3 23 24 rfl rfl back u53 u60)
  let v86 := forceCmp t 28 14 rfl (fun back => blockCmp p 10 19 14 28 rfl rfl u4 v28 back)
  let v82 := forceCmp t 28 13 rfl (fun back => blockCmp p 3 13 28 14 rfl rfl u19 back v86)
  let u22 := forceCmp t 13 18 rfl (fun back => blockCmp p 10 19 18 13 rfl rfl u4 v30 back)
  let v87 := forceCmp t 28 9 rfl (fun back => blockCmp p 9 28 13 18 rfl rfl back v82 u22)
  let u56 := forceCmp t 9 23 rfl (fun back => blockCmp p 3 23 9 14 rfl rfl u53 back u85)
  let u54 := forceCmp t 22 23 rfl (fun back => blockCmp p 28 9 23 22 rfl rfl v87 u56 back)
  let v46 := forceCmp t 22 7 rfl (fun back => blockCmp p 7 22 23 24 rfl rfl back u54 u60)
  let v84 := forceCmp t 28 27 rfl (fun back => blockCmp p 27 28 9 23 rfl rfl back v87 u56)
  let u21 := forceCmp t 3 17 rfl (fun back => blockCmp p 17 3 23 24 rfl rfl back u53 u60)
  let v47 := forceCmp t 22 2 rfl (fun back => blockCmp p 2 22 23 24 rfl rfl back u54 u60)
  let u24 := forceCmp t 17 18 rfl (fun back => blockCmp p 10 19 18 17 rfl rfl u4 v30 back)
  let v17 := forceCmp t 17 2 rfl (fun back => blockCmp p 22 2 17 18 rfl rfl v47 back u24)
  let v43 := forceCmp t 7 2 rfl (fun back => blockCmp p 3 17 2 7 rfl rfl u21 v17 back)
  let u77 := forceCmp t 7 27 rfl (fun back => blockCmp p 28 27 7 2 rfl rfl v84 back v43)
  let v51 := forceCmp t 22 3 rfl (fun back => blockCmp p 3 22 7 27 rfl rfl back v46 u77)
  let u80 := forceCmp t 13 27 rfl (fun back => blockCmp p 7 27 13 18 rfl rfl u77 back u22)
  exact blockCmp p 22 3 13 27 rfl rfl v51 u19 u80

private theorem c83 (r : ℕ → ℕ) (t : Distinct r) (p : Blocked r) (v28 : r 19 < r 14) (u23 : r 3 < r 18) (u4 : r 10 < r 19) (u65 : r 5 < r 29) (v35 : r 24 < r 0) (v60 : r 24 < r 23) : False := by
  let u85 := forceCmp t 9 14 rfl (fun back => blockCmp p 10 19 14 9 rfl rfl u4 v28 back)
  let v5 := forceCmp t 19 0 rfl (fun back => blockCmp p 24 0 19 14 rfl rfl v35 back v28)
  let v30 := forceCmp t 19 18 rfl (fun back => blockCmp p 3 18 19 0 rfl rfl u23 back v5)
  let u22 := forceCmp t 13 18 rfl (fun back => blockCmp p 10 19 18 13 rfl rfl u4 v30 back)
  let v61 := forceCmp t 10 5 rfl (fun back => blockCmp p 5 10 19 14 rfl rfl back u4 v28)
  let v34 := forceCmp t 24 5 rfl (fun back => blockCmp p 10 5 24 23 rfl rfl v61 back v60)
  let u88 := forceCmp t 14 29 rfl (fun back => blockCmp p 24 5 29 14 rfl rfl v34 u65 back)
  let u26 := forceCmp t 14 18 rfl (fun back => blockCmp p 13 18 14 29 rfl rfl u22 back u88)
  let u58 := forceCmp t 9 24 rfl (fun back => blockCmp p 24 9 14 18 rfl rfl back u85 u26)
  let u87 := forceCmp t 9 28 rfl (fun back => blockCmp p 28 9 24 0 rfl rfl back u58 v35)
  let v86 := forceCmp t 28 14 rfl (fun back => blockCmp p 10 19 14 28 rfl rfl u4 v28 back)
  let v59 := forceCmp t 24 4 rfl (fun back => blockCmp p 4 24 5 29 rfl rfl back v34 u65)
  let v25 := forceCmp t 14 4 rfl (fun back => blockCmp p 24 4 14 29 rfl rfl v59 back u88)
  let v82 := forceCmp t 28 13 rfl (fun back => blockCmp p 13 28 14 4 rfl rfl back v86 v25)
  exact blockCmp p 9 28 13 18 rfl rfl u87 v82 u22

private theorem c84 (r : ℕ → ℕ) (t : Distinct r) (p : Blocked r) (u85 : r 9 < r 14) (u28 : r 14 < r 19) (v35 : r 24 < r 0) : False := by
  let u58 := forceCmp t 9 24 rfl (fun back => blockCmp p 24 9 14 19 rfl rfl back u85 u28)
  let u5 := forceCmp t 0 19 rfl (fun back => blockCmp p 9 14 19 0 rfl rfl u85 u28 back)
  exact blockCmp p 9 24 0 19 rfl rfl u58 v35 u5

private theorem c85 (r : ℕ → ℕ) (t : Distinct r) (p : Blocked r) (u30 : r 18 < r 19) (_v36 : r 24 < r 20) (u54 : r 22 < r 23) (u52 : r 8 < r 23) (u88 : r 14 < r 29) (u28 : r 14 < r 19) (u23 : r 3 < r 18) : False := by
  let u51 := forceCmp t 3 22 rfl (fun back => blockCmp p 22 3 18 19 rfl rfl back u23 u30)
  let u49 := forceCmp t 3 8 rfl (fun back => blockCmp p 8 3 18 19 rfl rfl back u23 u30)
  let u90 := forceCmp t 28 29 rfl (fun back => c59 r t p back)
  let v83 := forceCmp t 28 8 rfl (fun back => blockCmp p 3 8 28 29 rfl rfl u49 back u90)
  let v86 := forceCmp t 28 14 rfl (fun back => blockCmp p 14 28 8 23 rfl rfl back v83 u52)
  let u26 := forceCmp t 14 18 rfl (fun back => blockCmp p 3 18 14 29 rfl rfl u23 back u88)
  let u24 := forceCmp t 17 18 rfl (fun back => blockCmp p 28 14 18 17 rfl rfl v86 u26 back)
  let v17 := forceCmp t 17 2 rfl (fun back => blockCmp p 2 17 18 19 rfl rfl back u24 u30)
  let v47 := forceCmp t 22 2 rfl (fun back => blockCmp p 17 2 22 23 rfl rfl v17 back u54)
  let v50 := forceCmp t 22 8 rfl (fun back => blockCmp p 28 8 22 2 rfl rfl v83 back v47)
  let v82 := forceCmp t 28 13 rfl (fun back => blockCmp p 13 28 14 19 rfl rfl back v86 u28)
  let v20 := forceCmp t 17 13 rfl (fun back => blockCmp p 28 13 17 2 rfl rfl v82 back v17)
  let u79 := forceCmp t 8 13 rfl (fun back => blockCmp p 17 13 8 23 rfl rfl v20 back u52)
  let v46 := forceCmp t 22 7 rfl (fun back => blockCmp p 7 22 8 13 rfl rfl back v50 u79)
  let v84 := forceCmp t 28 27 rfl (fun back => blockCmp p 27 28 14 18 rfl rfl back v86 u26)
  let v13 := forceCmp t 12 2 rfl (fun back => blockCmp p 3 22 2 12 rfl rfl u51 v47 back)
  let u76 := forceCmp t 12 27 rfl (fun back => blockCmp p 28 27 12 2 rfl rfl v84 back v13)
  let u81 := forceCmp t 8 27 rfl (fun back => blockCmp p 12 27 8 23 rfl rfl u76 back u52)
  let u77 := forceCmp t 7 27 rfl (fun back => blockCmp p 3 8 27 7 rfl rfl u49 u81 back)
  exact blockCmp p 3 22 7 27 rfl rfl u51 v46 u77

private theorem c86 (r : ℕ → ℕ) (t : Distinct r) (p : Blocked r) (u23 : r 3 < r 18) (v60 : r 24 < r 23) (u4 : r 10 < r 19) (u89 : r 9 < r 29) (u56 : r 9 < r 23) : False := by
  let u65 := forceCmp t 5 29 rfl (fun back => c62 r t p back u4 u89)
  let v35 := forceCmp t 24 0 rfl (fun back => c82 r t p back u4 u89)
  let u28 := forceCmp t 14 19 rfl (fun back => c83 r t p back u23 u4 u65 v35 v60)
  let v85 := forceCmp t 14 9 rfl (fun back => c84 r t p back u28 v35)
  let v58 := forceCmp t 24 9 rfl (fun back => blockCmp p 14 9 24 0 rfl rfl v85 back v35)
  let v36 := forceCmp t 24 20 rfl (fun back => blockCmp p 20 24 9 29 rfl rfl back v58 u89)
  let u54 := forceCmp t 22 23 rfl (fun back => blockCmp p 14 9 23 22 rfl rfl v85 u56 back)
  let u52 := forceCmp t 8 23 rfl (fun back => blockCmp p 14 9 23 8 rfl rfl v85 u56 back)
  let u88 := forceCmp t 14 29 rfl (fun back => cycleBad u89 back v85)
  let v30 := forceCmp t 19 18 rfl (fun back => c85 r t p back v36 u54 u52 u88 u28 u23)
  let v5 := forceCmp t 19 0 rfl (fun back => blockCmp p 24 0 19 18 rfl rfl v35 back v30)
  let u86 := forceCmp t 14 28 rfl (fun back => blockCmp p 28 14 19 0 rfl rfl back u28 v5)
  let u83 := forceCmp t 8 28 rfl (fun back => blockCmp p 14 28 8 23 rfl rfl u86 back u52)
  let u90 := forceCmp t 28 29 rfl (fun back => c59 r t p back)
  let v49 := forceCmp t 8 3 rfl (fun back => blockCmp p 3 8 28 29 rfl rfl back u83 u90)
  let u81 := forceCmp t 8 27 rfl (fun back => blockCmp p 27 8 3 18 rfl rfl back v49 u23)
  let u62 := forceCmp t 10 25 rfl (fun back => blockCmp p 25 10 19 18 rfl rfl back u4 v30)
  let v61 := forceCmp t 10 5 rfl (fun back => blockCmp p 5 10 19 18 rfl rfl back u4 v30)
  let v34 := forceCmp t 24 5 rfl (fun back => blockCmp p 10 5 24 9 rfl rfl v61 back v58)
  let v59 := forceCmp t 24 4 rfl (fun back => blockCmp p 4 24 5 29 rfl rfl back v34 u65)
  let u27 := forceCmp t 4 18 rfl (fun back => blockCmp p 8 3 18 4 rfl rfl v49 u23 back)
  let u57 := forceCmp t 4 23 rfl (fun back => blockCmp p 8 23 4 18 rfl rfl u52 back u27)
  let u29 := forceCmp t 4 19 rfl (fun back => blockCmp p 10 19 4 23 rfl rfl u4 back u57)
  let u6 := forceCmp t 15 19 rfl (fun back => blockCmp p 24 4 19 15 rfl rfl v59 u29 back)
  let v8 := forceCmp t 15 11 rfl (fun back => blockCmp p 11 15 19 18 rfl rfl back u6 v30)
  let u66 := forceCmp t 25 29 rfl (fun back => blockCmp p 24 9 29 25 rfl rfl v58 u89 back)
  let v68 := forceCmp t 25 11 rfl (fun back => blockCmp p 15 11 25 29 rfl rfl v8 back u66)
  let v63 := forceCmp t 25 5 rfl (fun back => blockCmp p 24 5 25 11 rfl rfl v34 back v68)
  let v31 := forceCmp t 5 0 rfl (fun back => blockCmp p 14 19 0 5 rfl rfl u28 v5 back)
  let u72 := forceCmp t 25 26 rfl (fun back => blockCmp p 26 25 5 0 rfl rfl back v63 v31)
  let v78 := forceCmp t 27 26 rfl (fun back => blockCmp p 10 25 26 27 rfl rfl u62 u72 back)
  let u84 := forceCmp t 27 28 rfl (fun back => blockCmp p 14 28 27 26 rfl rfl u86 back v78)
  let v77 := forceCmp t 27 7 rfl (fun back => blockCmp p 7 27 28 29 rfl rfl back u84 u90)
  let u75 := forceCmp t 7 26 rfl (fun back => blockCmp p 10 25 26 7 rfl rfl u62 u72 back)
  let u12 := forceCmp t 15 16 rfl (fun back => blockCmp p 16 15 19 18 rfl rfl back u6 v30)
  let u24 := forceCmp t 17 18 rfl (fun back => blockCmp p 10 19 18 17 rfl rfl u4 v30 back)
  let v18 := forceCmp t 17 16 rfl (fun back => blockCmp p 15 16 17 18 rfl rfl u12 back u24)
  let v10 := forceCmp t 16 11 rfl (fun back => blockCmp p 10 25 11 16 rfl rfl u62 v68 back)
  let v70 := forceCmp t 26 11 rfl (fun back => blockCmp p 17 16 11 26 rfl rfl v18 v10 back)
  let u44 := forceCmp t 7 21 rfl (fun back => blockCmp p 21 7 26 11 rfl rfl back u75 v70)
  exact blockCmp p 8 27 7 21 rfl rfl u81 v77 u44

private theorem c87 (r : ℕ → ℕ) (t : Distinct r) (p : Blocked r) (u53 : r 3 < r 23) (u4 : r 10 < r 19) (u89 : r 9 < r 29) : False := by
  let v35 := forceCmp t 24 0 rfl (fun back => c82 r t p back u4 u89)
  let v60 := forceCmp t 24 23 rfl (fun back => blockCmp p 3 23 24 0 rfl rfl u53 back v35)
  let u56 := forceCmp t 9 23 rfl (fun back => blockCmp p 3 23 9 29 rfl rfl u53 back u89)
  let v23 := forceCmp t 18 3 rfl (fun back => c86 r t p back v60 u4 u89 u56)
  let v26 := forceCmp t 18 14 rfl (fun back => blockCmp p 14 18 3 23 rfl rfl back v23 u53)
  let u85 := forceCmp t 9 14 rfl (fun back => blockCmp p 18 14 9 23 rfl rfl v26 back u56)
  let v28 := forceCmp t 19 14 rfl (fun back => c84 r t p u85 back v35)
  let v61 := forceCmp t 10 5 rfl (fun back => blockCmp p 5 10 19 14 rfl rfl back u4 v28)
  let v34 := forceCmp t 24 5 rfl (fun back => blockCmp p 10 5 24 23 rfl rfl v61 back v60)
  let v86 := forceCmp t 28 14 rfl (fun back => blockCmp p 10 19 14 28 rfl rfl u4 v28 back)
  let u65 := forceCmp t 5 29 rfl (fun back => c62 r t p back u4 u89)
  let v59 := forceCmp t 24 4 rfl (fun back => blockCmp p 4 24 5 29 rfl rfl back v34 u65)
  let u88 := forceCmp t 14 29 rfl (fun back => blockCmp p 24 5 29 14 rfl rfl v34 u65 back)
  let v25 := forceCmp t 14 4 rfl (fun back => blockCmp p 24 4 14 29 rfl rfl v59 back u88)
  let v83 := forceCmp t 28 8 rfl (fun back => blockCmp p 8 28 14 4 rfl rfl back v86 v25)
  let v6 := forceCmp t 19 15 rfl (fun back => blockCmp p 15 19 14 29 rfl rfl back v28 u88)
  let v29 := forceCmp t 19 4 rfl (fun back => blockCmp p 24 4 19 15 rfl rfl v59 back v6)
  let v57 := forceCmp t 23 4 rfl (fun back => blockCmp p 10 19 4 23 rfl rfl u4 v29 back)
  let v52 := forceCmp t 23 8 rfl (fun back => blockCmp p 28 8 23 4 rfl rfl v83 back v57)
  let v36 := forceCmp t 24 20 rfl (fun back => blockCmp p 20 24 23 8 rfl rfl back v60 v52)
  let u30 := forceCmp t 18 19 rfl (fun back => blockCmp p 19 18 3 23 rfl rfl back v23 u53)
  let u9 := forceCmp t 1 15 rfl (fun back => blockCmp p 18 19 15 1 rfl rfl u30 v6 back)
  let u39 := forceCmp t 1 20 rfl (fun back => blockCmp p 24 20 1 15 rfl rfl v36 back u9)
  let v5 := forceCmp t 19 0 rfl (fun back => blockCmp p 24 0 19 14 rfl rfl v35 back v28)
  let v33 := forceCmp t 20 0 rfl (fun back => blockCmp p 18 19 0 20 rfl rfl u30 v5 back)
  let u7 := forceCmp t 1 11 rfl (fun back => blockCmp p 11 1 20 0 rfl rfl back u39 v33)
  let u66 := forceCmp t 25 29 rfl (fun back => blockCmp p 19 14 29 25 rfl rfl v28 u88 back)
  let v68 := forceCmp t 25 11 rfl (fun back => blockCmp p 1 11 25 29 rfl rfl u7 back u66)
  let v63 := forceCmp t 25 5 rfl (fun back => blockCmp p 24 5 25 11 rfl rfl v34 back v68)
  let v31 := forceCmp t 5 0 rfl (fun back => blockCmp p 18 19 0 5 rfl rfl u30 v5 back)
  let u8 := forceCmp t 11 15 rfl (fun back => blockCmp p 18 19 15 11 rfl rfl u30 v6 back)
  let u3 := forceCmp t 0 15 rfl (fun back => blockCmp p 25 11 15 0 rfl rfl v68 u8 back)
  exact blockCmp p 25 5 0 15 rfl rfl v63 v31 u3

private theorem c88 (r : ℕ → ℕ) (t : Distinct r) (p : Blocked r) (v34 : r 24 < r 5) (v33 : r 20 < r 0) (v24 : r 18 < r 17) (u30 : r 18 < r 19) (v28 : r 19 < r 14) (v53 : r 23 < r 3) (u65 : r 5 < r 29) : False := by
  let u88 := forceCmp t 14 29 rfl (fun back => blockCmp p 24 5 29 14 rfl rfl v34 u65 back)
  let v6 := forceCmp t 19 15 rfl (fun back => blockCmp p 15 19 14 29 rfl rfl back v28 u88)
  let v12 := forceCmp t 16 15 rfl (fun back => blockCmp p 18 19 15 16 rfl rfl u30 v6 back)
  let u18 := forceCmp t 16 17 rfl (fun back => blockCmp p 18 17 16 15 rfl rfl v24 back v12)
  let v60 := forceCmp t 24 23 rfl (fun back => blockCmp p 23 24 5 29 rfl rfl back v34 u65)
  let v21 := forceCmp t 17 3 rfl (fun back => blockCmp p 24 23 3 17 rfl rfl v60 v53 back)
  let v11 := forceCmp t 16 1 rfl (fun back => blockCmp p 1 16 17 3 rfl rfl back u18 v21)
  let v36 := forceCmp t 24 20 rfl (fun back => blockCmp p 20 24 23 3 rfl rfl back v60 v53)
  let u9 := forceCmp t 1 15 rfl (fun back => blockCmp p 18 19 15 1 rfl rfl u30 v6 back)
  let u39 := forceCmp t 1 20 rfl (fun back => blockCmp p 24 20 1 15 rfl rfl v36 back u9)
  exact blockCmp p 16 1 20 0 rfl rfl v11 u39 v33

private theorem c89 (r : ℕ → ℕ) (t : Distinct r) (p : Blocked r) (v28 : r 19 < r 14) (v35 : r 24 < r 0) (u4 : r 10 < r 19) (v53 : r 23 < r 3) (u65 : r 5 < r 29) : False := by
  let v61 := forceCmp t 10 5 rfl (fun back => blockCmp p 5 10 19 14 rfl rfl back u4 v28)
  let u85 := forceCmp t 9 14 rfl (fun back => blockCmp p 10 19 14 9 rfl rfl u4 v28 back)
  let v23 := forceCmp t 18 3 rfl (fun back => c81 r t p v53 u85 back)
  let u30 := forceCmp t 18 19 rfl (fun back => blockCmp p 10 19 18 3 rfl rfl u4 back v23)
  let v5 := forceCmp t 19 0 rfl (fun back => blockCmp p 24 0 19 14 rfl rfl v35 back v28)
  let v33 := forceCmp t 20 0 rfl (fun back => blockCmp p 18 19 0 20 rfl rfl u30 v5 back)
  let v24 := forceCmp t 18 17 rfl (fun back => blockCmp p 17 18 19 0 rfl rfl back u30 v5)
  let u34 := forceCmp t 5 24 rfl (fun back => c88 r t p back v33 v24 u30 v28 v53 u65)
  let u59 := forceCmp t 4 24 rfl (fun back => blockCmp p 10 5 24 4 rfl rfl v61 u34 back)
  let u27 := forceCmp t 4 18 rfl (fun back => blockCmp p 18 4 24 0 rfl rfl back u59 v35)
  let u55 := forceCmp t 4 9 rfl (fun back => blockCmp p 9 4 18 3 rfl rfl back u27 v23)
  let v22 := forceCmp t 18 13 rfl (fun back => blockCmp p 13 18 19 0 rfl rfl back u30 v5)
  let u58 := forceCmp t 9 24 rfl (fun back => blockCmp p 10 5 24 9 rfl rfl v61 u34 back)
  let u87 := forceCmp t 9 28 rfl (fun back => blockCmp p 28 9 24 0 rfl rfl back u58 v35)
  exact c16 r t p u55 v22 u87

private theorem c90 (r : ℕ → ℕ) (t : Distinct r) (p : Blocked r) (u59 : r 4 < r 24) (u28 : r 14 < r 19) (v35 : r 24 < r 0) (v83 : r 28 < r 8) (v53 : r 23 < r 3) (u65 : r 5 < r 29) : False := by
  let u25 := forceCmp t 4 14 rfl (fun back => blockCmp p 14 4 24 0 rfl rfl back u59 v35)
  let v86 := forceCmp t 28 14 rfl (fun back => blockCmp p 4 14 28 8 rfl rfl u25 back v83)
  let u34 := forceCmp t 5 24 rfl (fun back => blockCmp p 4 24 5 29 rfl rfl u59 back u65)
  let u60 := forceCmp t 23 24 rfl (fun back => blockCmp p 5 24 23 3 rfl rfl u34 back v53)
  let v5 := forceCmp t 19 0 rfl (fun back => blockCmp p 23 24 0 19 rfl rfl u60 v35 back)
  exact blockCmp p 28 14 19 0 rfl rfl v86 u28 v5

private theorem c91 (r : ℕ → ℕ) (t : Distinct r) (p : Blocked r) (u4 : r 10 < r 19) (u89 : r 9 < r 29) : False := by
  let v35 := forceCmp t 24 0 rfl (fun back => c82 r t p back u4 u89)
  let v53 := forceCmp t 23 3 rfl (fun back => c87 r t p back u4 u89)
  let u65 := forceCmp t 5 29 rfl (fun back => c62 r t p back u4 u89)
  let u28 := forceCmp t 14 19 rfl (fun back => c89 r t p back v35 u4 v53 u65)
  let v85 := forceCmp t 14 9 rfl (fun back => c84 r t p back u28 v35)
  let v58 := forceCmp t 24 9 rfl (fun back => blockCmp p 14 9 24 0 rfl rfl v85 back v35)
  let v56 := forceCmp t 23 9 rfl (fun back => blockCmp p 14 9 23 3 rfl rfl v85 back v53)
  let v52 := forceCmp t 23 8 rfl (fun back => blockCmp p 8 23 9 29 rfl rfl back v56 u89)
  let u90 := forceCmp t 28 29 rfl (fun back => c59 r t p back)
  let v83 := forceCmp t 28 8 rfl (fun back => blockCmp p 23 8 28 29 rfl rfl v52 back u90)
  let v87 := forceCmp t 28 9 rfl (fun back => blockCmp p 24 9 28 8 rfl rfl v58 back v83)
  let v59 := forceCmp t 24 4 rfl (fun back => c90 r t p back u28 v35 v83 v53 u65)
  let v34 := forceCmp t 24 5 rfl (fun back => c77 r t p v59 back u4)
  let v60 := forceCmp t 24 23 rfl (fun back => blockCmp p 23 24 5 29 rfl rfl back v34 u65)
  let v23 := forceCmp t 18 3 rfl (fun back => blockCmp p 24 23 3 18 rfl rfl v60 v53 back)
  let v27 := forceCmp t 18 4 rfl (fun back => blockCmp p 24 4 18 3 rfl rfl v59 back v23)
  let v55 := forceCmp t 9 4 rfl (fun back => blockCmp p 18 4 9 29 rfl rfl v27 back u89)
  let v82 := forceCmp t 28 13 rfl (fun back => blockCmp p 13 28 9 4 rfl rfl back v87 v55)
  let v19 := forceCmp t 13 3 rfl (fun back => blockCmp p 24 23 3 13 rfl rfl v60 v53 back)
  let v86 := forceCmp t 28 14 rfl (fun back => blockCmp p 14 28 13 3 rfl rfl back v82 v19)
  let v61 := forceCmp t 10 5 rfl (fun back => blockCmp p 24 5 10 19 rfl rfl v34 back u4)
  let v36 := forceCmp t 24 20 rfl (fun back => blockCmp p 20 24 9 29 rfl rfl back v58 u89)
  let v54 := forceCmp t 23 22 rfl (fun back => blockCmp p 22 23 9 29 rfl rfl back v56 u89)
  let u48 := forceCmp t 21 22 rfl (fun back => blockCmp p 24 23 22 21 rfl rfl v60 v54 back)
  let v42 := forceCmp t 21 20 rfl (fun back => blockCmp p 24 20 21 22 rfl rfl v36 back u48)
  let u32 := forceCmp t 5 20 rfl (fun back => blockCmp p 21 20 5 29 rfl rfl v42 back u65)
  let u2 := forceCmp t 10 15 rfl (fun back => blockCmp p 15 10 5 20 rfl rfl back v61 u32)
  let u39 := forceCmp t 1 20 rfl (fun back => blockCmp p 10 5 20 1 rfl rfl v61 u32 back)
  let u9 := forceCmp t 1 15 rfl (fun back => blockCmp p 10 15 1 20 rfl rfl u2 back u39)
  let v29 := forceCmp t 19 4 rfl (fun back => blockCmp p 28 9 4 19 rfl rfl v87 v55 back)
  let v6 := forceCmp t 19 15 rfl (fun back => blockCmp p 1 15 19 4 rfl rfl u9 back v29)
  exact blockCmp p 28 14 19 15 rfl rfl v86 u28 v6

private theorem c92 (r : ℕ → ℕ) (t : Distinct r) (p : Blocked r) (u28 : r 14 < r 19) (v34 : r 24 < r 5) (u89 : r 9 < r 29) : False := by
  let v4 := forceCmp t 19 10 rfl (fun back => c91 r t p back u89)
  let u86 := forceCmp t 14 28 rfl (fun back => blockCmp p 28 14 19 10 rfl rfl back u28 v4)
  let v85 := forceCmp t 14 9 rfl (fun back => blockCmp p 9 14 19 10 rfl rfl back u28 v4)
  let u61 := forceCmp t 5 10 rfl (fun back => blockCmp p 14 19 10 5 rfl rfl u28 v4 back)
  let v60 := forceCmp t 24 23 rfl (fun back => blockCmp p 23 24 5 10 rfl rfl back v34 u61)
  let v2 := forceCmp t 15 10 rfl (fun back => blockCmp p 24 5 10 15 rfl rfl v34 u61 back)
  let v58 := forceCmp t 24 9 rfl (fun back => blockCmp p 14 9 24 5 rfl rfl v85 back v34)
  let u64 := forceCmp t 10 29 rfl (fun back => blockCmp p 24 9 29 10 rfl rfl v58 u89 back)
  let v8 := forceCmp t 15 11 rfl (fun back => blockCmp p 11 15 10 29 rfl rfl back v2 u64)
  let u6 := forceCmp t 15 19 rfl (fun back => blockCmp p 14 19 15 11 rfl rfl u28 back v8)
  let v30 := forceCmp t 19 18 rfl (fun back => blockCmp p 18 19 10 29 rfl rfl back v4 u64)
  let u23 := forceCmp t 3 18 rfl (fun back => blockCmp p 15 19 18 3 rfl rfl u6 v30 back)
  let u53 := forceCmp t 3 23 rfl (fun back => blockCmp p 24 23 3 18 rfl rfl v60 back u23)
  let u56 := forceCmp t 9 23 rfl (fun back => blockCmp p 3 23 9 29 rfl rfl u53 back u89)
  let u52 := forceCmp t 8 23 rfl (fun back => blockCmp p 14 9 23 8 rfl rfl v85 u56 back)
  let u83 := forceCmp t 8 28 rfl (fun back => blockCmp p 14 28 8 23 rfl rfl u86 back u52)
  let v59 := forceCmp t 24 4 rfl (fun back => blockCmp p 4 24 5 10 rfl rfl back v34 u61)
  let v29 := forceCmp t 19 4 rfl (fun back => blockCmp p 24 4 19 10 rfl rfl v59 back v4)
  let v55 := forceCmp t 9 4 rfl (fun back => blockCmp p 19 4 9 29 rfl rfl v29 back u89)
  let u87 := forceCmp t 9 28 rfl (fun back => blockCmp p 8 28 9 4 rfl rfl u83 back v55)
  let v57 := forceCmp t 23 4 rfl (fun back => blockCmp p 15 19 4 23 rfl rfl u6 v29 back)
  let u19 := forceCmp t 3 13 rfl (fun back => blockCmp p 13 3 23 4 rfl rfl back u53 v57)
  let u90 := forceCmp t 28 29 rfl (fun back => c59 r t p back)
  let v82 := forceCmp t 28 13 rfl (fun back => blockCmp p 3 13 28 29 rfl rfl u19 back u90)
  let u22 := forceCmp t 13 18 rfl (fun back => blockCmp p 15 19 18 13 rfl rfl u6 v30 back)
  exact blockCmp p 9 28 13 18 rfl rfl u87 v82 u22

private theorem c93 (r : ℕ → ℕ) (t : Distinct r) (p : Blocked r) (v85 : r 14 < r 9) (v34 : r 24 < r 5) (u89 : r 9 < r 29) : False := by
  let v28 := forceCmp t 19 14 rfl (fun back => c92 r t p back v34 u89)
  let u88 := forceCmp t 14 29 rfl (fun back => cycleBad u89 back v85)
  let u65 := forceCmp t 5 29 rfl (fun back => blockCmp p 19 14 29 5 rfl rfl v28 u88 back)
  let v60 := forceCmp t 24 23 rfl (fun back => blockCmp p 23 24 5 29 rfl rfl back v34 u65)
  let v56 := forceCmp t 23 9 rfl (fun back => blockCmp p 19 14 9 23 rfl rfl v28 v85 back)
  let v52 := forceCmp t 23 8 rfl (fun back => blockCmp p 8 23 9 29 rfl rfl back v56 u89)
  let v81 := forceCmp t 27 8 rfl (fun back => blockCmp p 24 23 8 27 rfl rfl v60 v52 back)
  let v4 := forceCmp t 19 10 rfl (fun back => c91 r t p back u89)
  let v58 := forceCmp t 24 9 rfl (fun back => blockCmp p 14 9 24 5 rfl rfl v85 back v34)
  let u64 := forceCmp t 10 29 rfl (fun back => blockCmp p 24 9 29 10 rfl rfl v58 u89 back)
  let v30 := forceCmp t 19 18 rfl (fun back => blockCmp p 18 19 10 29 rfl rfl back v4 u64)
  let v53 := forceCmp t 23 3 rfl (fun back => blockCmp p 3 23 9 29 rfl rfl back v56 u89)
  let v23 := forceCmp t 18 3 rfl (fun back => blockCmp p 24 23 3 18 rfl rfl v60 v53 back)
  let v49 := forceCmp t 8 3 rfl (fun back => blockCmp p 19 18 3 8 rfl rfl v30 v23 back)
  let v77 := forceCmp t 27 7 rfl (fun back => blockCmp p 7 27 8 3 rfl rfl back v81 v49)
  let v54 := forceCmp t 23 22 rfl (fun back => blockCmp p 22 23 9 29 rfl rfl back v56 u89)
  let u46 := forceCmp t 7 22 rfl (fun back => blockCmp p 24 23 22 7 rfl rfl v60 v54 back)
  let v51 := forceCmp t 22 3 rfl (fun back => blockCmp p 19 18 3 22 rfl rfl v30 v23 back)
  exact blockCmp p 27 7 22 3 rfl rfl v77 u46 v51

private theorem c94 (r : ℕ → ℕ) (t : Distinct r) (p : Blocked r) (v30 : r 19 < r 18) (v83 : r 28 < r 8) (v34 : r 24 < r 5) (u89 : r 9 < r 29) (v53 : r 23 < r 3) (v60 : r 24 < r 23) : False := by
  let v23 := forceCmp t 18 3 rfl (fun back => blockCmp p 24 23 3 18 rfl rfl v60 v53 back)
  let v49 := forceCmp t 8 3 rfl (fun back => blockCmp p 19 18 3 8 rfl rfl v30 v23 back)
  let v87 := forceCmp t 28 9 rfl (fun back => blockCmp p 9 28 8 3 rfl rfl back v83 v49)
  let v56 := forceCmp t 23 9 rfl (fun back => blockCmp p 28 9 23 3 rfl rfl v87 back v53)
  let u85 := forceCmp t 9 14 rfl (fun back => c93 r t p back v34 u89)
  let v52 := forceCmp t 23 8 rfl (fun back => blockCmp p 8 23 9 14 rfl rfl back v56 u85)
  let v26 := forceCmp t 18 14 rfl (fun back => blockCmp p 9 14 18 3 rfl rfl u85 back v23)
  let u65 := forceCmp t 5 29 rfl (fun back => blockCmp p 23 9 29 5 rfl rfl v56 u89 back)
  let u88 := forceCmp t 14 29 rfl (fun back => blockCmp p 24 5 29 14 rfl rfl v34 u65 back)
  let v22 := forceCmp t 18 13 rfl (fun back => blockCmp p 13 18 14 29 rfl rfl back v26 u88)
  let u79 := forceCmp t 8 13 rfl (fun back => blockCmp p 19 18 13 8 rfl rfl v30 v22 back)
  exact blockCmp p 24 23 8 13 rfl rfl v60 v52 u79

private theorem c95 (r : ℕ → ℕ) (t : Distinct r) (p : Blocked r) (u30 : r 18 < r 19) (v34 : r 24 < r 5) (u89 : r 9 < r 29) : False := by
  let v4 := forceCmp t 19 10 rfl (fun back => c91 r t p back u89)
  let v64 := forceCmp t 29 10 rfl (fun back => blockCmp p 18 19 10 29 rfl rfl u30 v4 back)
  let u58 := forceCmp t 9 24 rfl (fun back => blockCmp p 24 9 29 10 rfl rfl back u89 v64)
  let u61 := forceCmp t 5 10 rfl (fun back => blockCmp p 18 19 10 5 rfl rfl u30 v4 back)
  exact blockCmp p 9 24 5 10 rfl rfl u58 v34 u61

private theorem c96 (r : ℕ → ℕ) (t : Distinct r) (p : Blocked r) (v60 : r 24 < r 23) (v53 : r 23 < r 3) (u89 : r 9 < r 29) (v34 : r 24 < r 5) : False := by
  let v30 := forceCmp t 19 18 rfl (fun back => c95 r t p back v34 u89)
  let u83 := forceCmp t 8 28 rfl (fun back => c94 r t p v30 back v34 u89 v53 v60)
  let u85 := forceCmp t 9 14 rfl (fun back => c93 r t p back v34 u89)
  let v23 := forceCmp t 18 3 rfl (fun back => blockCmp p 24 23 3 18 rfl rfl v60 v53 back)
  let v26 := forceCmp t 18 14 rfl (fun back => blockCmp p 9 14 18 3 rfl rfl u85 back v23)
  let u90 := forceCmp t 28 29 rfl (fun back => c59 r t p back)
  let u65 := forceCmp t 5 29 rfl (fun back => blockCmp p 8 28 29 5 rfl rfl u83 u90 back)
  let u88 := forceCmp t 14 29 rfl (fun back => blockCmp p 24 5 29 14 rfl rfl v34 u65 back)
  let v22 := forceCmp t 18 13 rfl (fun back => blockCmp p 13 18 14 29 rfl rfl back v26 u88)
  let v82 := forceCmp t 28 13 rfl (fun back => blockCmp p 19 18 13 28 rfl rfl v30 v22 back)
  let v19 := forceCmp t 13 3 rfl (fun back => blockCmp p 24 23 3 13 rfl rfl v60 v53 back)
  let v86 := forceCmp t 28 14 rfl (fun back => blockCmp p 14 28 13 3 rfl rfl back v82 v19)
  let v4 := forceCmp t 19 10 rfl (fun back => c91 r t p back u89)
  let u64 := forceCmp t 10 29 rfl (fun back => blockCmp p 8 28 29 10 rfl rfl u83 u90 back)
  let v29 := forceCmp t 19 4 rfl (fun back => blockCmp p 4 19 10 29 rfl rfl back v4 u64)
  let v59 := forceCmp t 24 4 rfl (fun back => blockCmp p 19 4 24 5 rfl rfl v29 back v34)
  let v25 := forceCmp t 14 4 rfl (fun back => blockCmp p 24 4 14 29 rfl rfl v59 back u88)
  exact blockCmp p 8 28 14 4 rfl rfl u83 v86 v25

private theorem c97 (r : ℕ → ℕ) (t : Distinct r) (p : Blocked r) (v53 : r 23 < r 3) (v34 : r 24 < r 5) (u89 : r 9 < r 29) : False := by
  let u90 := forceCmp t 28 29 rfl (fun back => c59 r t p back)
  let u60 := forceCmp t 23 24 rfl (fun back => c96 r t p back v53 u89 v34)
  let v65 := forceCmp t 29 5 rfl (fun back => blockCmp p 23 24 5 29 rfl rfl u60 v34 back)
  let v83 := forceCmp t 28 8 rfl (fun back => blockCmp p 8 28 29 5 rfl rfl back u90 v65)
  let v30 := forceCmp t 19 18 rfl (fun back => c95 r t p back v34 u89)
  let u85 := forceCmp t 9 14 rfl (fun back => c93 r t p back v34 u89)
  let v23 := forceCmp t 18 3 rfl (fun back => c81 r t p v53 u85 back)
  let v49 := forceCmp t 8 3 rfl (fun back => blockCmp p 19 18 3 8 rfl rfl v30 v23 back)
  let v87 := forceCmp t 28 9 rfl (fun back => blockCmp p 9 28 8 3 rfl rfl back v83 v49)
  let u56 := forceCmp t 9 23 rfl (fun back => blockCmp p 23 9 29 5 rfl rfl back u89 v65)
  exact blockCmp p 28 9 23 3 rfl rfl v87 u56 v53

private theorem c98 (r : ℕ → ℕ) (t : Distinct r) (p : Blocked r) (u87 : r 9 < r 28) (v84 : r 28 < r 27) (v30 : r 19 < r 18) (v83 : r 28 < r 8) (v82 : r 28 < r 13) : False := by
  let u77 := forceCmp t 7 27 rfl (fun back => blockCmp p 9 28 27 7 rfl rfl u87 v84 back)
  let v22 := forceCmp t 18 13 rfl (fun back => blockCmp p 9 28 13 18 rfl rfl u87 v82 back)
  let v80 := forceCmp t 27 13 rfl (fun back => blockCmp p 19 18 13 27 rfl rfl v30 v22 back)
  let u46 := forceCmp t 7 22 rfl (fun back => blockCmp p 22 7 27 13 rfl rfl back u77 v80)
  let v50 := forceCmp t 22 8 rfl (fun back => blockCmp p 9 28 8 22 rfl rfl u87 v83 back)
  let u79 := forceCmp t 8 13 rfl (fun back => blockCmp p 19 18 13 8 rfl rfl v30 v22 back)
  exact blockCmp p 7 22 8 13 rfl rfl u46 v50 u79

private theorem c99 (r : ℕ → ℕ) (t : Distinct r) (p : Blocked r) (v65 : r 29 < r 5) (v34 : r 24 < r 5) (u89 : r 9 < r 29) : False := by
  let u90 := forceCmp t 28 29 rfl (fun back => c59 r t p back)
  let v84 := forceCmp t 28 27 rfl (fun back => blockCmp p 27 28 29 5 rfl rfl back u90 v65)
  let v30 := forceCmp t 19 18 rfl (fun back => c95 r t p back v34 u89)
  let v83 := forceCmp t 28 8 rfl (fun back => blockCmp p 8 28 29 5 rfl rfl back u90 v65)
  let v82 := forceCmp t 28 13 rfl (fun back => blockCmp p 13 28 29 5 rfl rfl back u90 v65)
  let v87 := forceCmp t 28 9 rfl (fun back => c98 r t p back v84 v30 v83 v82)
  let v58 := forceCmp t 24 9 rfl (fun back => blockCmp p 28 9 24 5 rfl rfl v87 back v34)
  let u66 := forceCmp t 25 29 rfl (fun back => blockCmp p 24 9 29 25 rfl rfl v58 u89 back)
  let v28 := forceCmp t 19 14 rfl (fun back => c92 r t p back v34 u89)
  let v88 := forceCmp t 29 14 rfl (fun back => blockCmp p 19 14 29 5 rfl rfl v28 back v65)
  let v69 := forceCmp t 25 6 rfl (fun back => blockCmp p 6 25 29 14 rfl rfl back u66 v88)
  let u85 := forceCmp t 9 14 rfl (fun back => c93 r t p back v34 u89)
  let v36 := forceCmp t 24 20 rfl (fun back => blockCmp p 20 24 9 14 rfl rfl back v58 u85)
  let u72 := forceCmp t 25 26 rfl (fun back => blockCmp p 26 25 29 14 rfl rfl back u66 v88)
  let v55 := forceCmp t 9 4 rfl (fun back => blockCmp p 4 9 29 5 rfl rfl back u89 v65)
  let v27 := forceCmp t 18 4 rfl (fun back => blockCmp p 28 9 4 18 rfl rfl v87 v55 back)
  let v22 := forceCmp t 18 13 rfl (fun back => blockCmp p 28 13 18 4 rfl rfl v82 back v27)
  let v80 := forceCmp t 27 13 rfl (fun back => blockCmp p 19 18 13 27 rfl rfl v30 v22 back)
  let v78 := forceCmp t 27 26 rfl (fun back => blockCmp p 25 26 27 13 rfl rfl u72 back v80)
  let u71 := forceCmp t 6 26 rfl (fun back => blockCmp p 28 27 26 6 rfl rfl v84 v78 back)
  let u38 := forceCmp t 6 20 rfl (fun back => blockCmp p 24 20 6 26 rfl rfl v36 back u71)
  let v4 := forceCmp t 19 10 rfl (fun back => c62 r t p v65 back u89)
  let v62 := forceCmp t 25 10 rfl (fun back => blockCmp p 19 10 25 6 rfl rfl v4 back v69)
  let v35 := forceCmp t 24 0 rfl (fun back => blockCmp p 0 24 9 14 rfl rfl back v58 u85)
  let u64 := forceCmp t 10 29 rfl (fun back => blockCmp p 24 9 29 10 rfl rfl v58 u89 back)
  let v1 := forceCmp t 10 0 rfl (fun back => blockCmp p 24 0 10 29 rfl rfl v35 back u64)
  let v33 := forceCmp t 20 0 rfl (fun back => blockCmp p 25 10 0 20 rfl rfl v62 v1 back)
  exact blockCmp p 25 6 20 0 rfl rfl v69 u38 v33

private theorem c100 (r : ℕ → ℕ) (t : Distinct r) (p : Blocked r) (v34 : r 24 < r 5) (u89 : r 9 < r 29) : False := by
  let u85 := forceCmp t 9 14 rfl (fun back => c93 r t p back v34 u89)
  let v30 := forceCmp t 19 18 rfl (fun back => c95 r t p back v34 u89)
  let u53 := forceCmp t 3 23 rfl (fun back => c97 r t p back v34 u89)
  let u23 := forceCmp t 3 18 rfl (fun back => blockCmp p 19 18 3 23 rfl rfl v30 back u53)
  let u65 := forceCmp t 5 29 rfl (fun back => c99 r t p back v34 u89)
  let u88 := forceCmp t 14 29 rfl (fun back => blockCmp p 24 5 29 14 rfl rfl v34 u65 back)
  let u26 := forceCmp t 14 18 rfl (fun back => blockCmp p 3 18 14 29 rfl rfl u23 back u88)
  let u58 := forceCmp t 9 24 rfl (fun back => blockCmp p 24 9 14 18 rfl rfl back u85 u26)
  let v28 := forceCmp t 19 14 rfl (fun back => c92 r t p back v34 u89)
  let v5 := forceCmp t 19 0 rfl (fun back => c76 r t p v28 back u65)
  let v60 := forceCmp t 24 23 rfl (fun back => blockCmp p 3 23 24 5 rfl rfl u53 back v34)
  let v35 := forceCmp t 24 0 rfl (fun back => blockCmp p 19 0 24 23 rfl rfl v5 back v60)
  let u87 := forceCmp t 9 28 rfl (fun back => blockCmp p 28 9 24 0 rfl rfl back u58 v35)
  let u22 := forceCmp t 13 18 rfl (fun back => blockCmp p 9 14 18 13 rfl rfl u85 u26 back)
  let u82 := forceCmp t 13 28 rfl (fun back => blockCmp p 9 28 13 18 rfl rfl u87 back u22)
  let u90 := forceCmp t 28 29 rfl (fun back => c59 r t p back)
  let u20 := forceCmp t 13 17 rfl (fun back => blockCmp p 17 13 28 29 rfl rfl back u82 u90)
  let u24 := forceCmp t 17 18 rfl (fun back => blockCmp p 9 14 18 17 rfl rfl u85 u26 back)
  let v63 := forceCmp t 25 5 rfl (fun back => blockCmp p 9 24 5 25 rfl rfl u58 v34 back)
  let v31 := forceCmp t 5 0 rfl (fun back => blockCmp p 19 0 5 29 rfl rfl v5 back u65)
  let v69 := forceCmp t 25 6 rfl (fun back => blockCmp p 6 25 5 0 rfl rfl back v63 v31)
  let v1 := forceCmp t 10 0 rfl (fun back => blockCmp p 9 24 0 10 rfl rfl u58 v35 back)
  let v4 := forceCmp t 19 10 rfl (fun back => c91 r t p back u89)
  let v61 := forceCmp t 10 5 rfl (fun back => blockCmp p 9 24 5 10 rfl rfl u58 v34 back)
  let v32 := forceCmp t 20 5 rfl (fun back => blockCmp p 19 10 5 20 rfl rfl v4 v61 back)
  let u42 := forceCmp t 20 21 rfl (fun back => blockCmp p 21 20 5 29 rfl rfl back v32 u65)
  let v33 := forceCmp t 20 0 rfl (fun back => blockCmp p 10 0 20 21 rfl rfl v1 back u42)
  let v38 := forceCmp t 20 6 rfl (fun back => blockCmp p 25 6 20 0 rfl rfl v69 back v33)
  let u36 := forceCmp t 20 24 rfl (fun back => blockCmp p 9 24 20 6 rfl rfl u58 back v38)
  let v59 := forceCmp t 24 4 rfl (fun back => blockCmp p 4 24 5 29 rfl rfl back v34 u65)
  let v27 := forceCmp t 18 4 rfl (fun back => blockCmp p 20 24 4 18 rfl rfl u36 v59 back)
  let v17 := forceCmp t 17 2 rfl (fun back => blockCmp p 2 17 18 4 rfl rfl back u24 v27)
  let v19 := forceCmp t 13 3 rfl (fun back => blockCmp p 3 13 28 29 rfl rfl back u82 u90)
  let u51 := forceCmp t 3 22 rfl (fun back => blockCmp p 22 3 18 4 rfl rfl back u23 v27)
  let u47 := forceCmp t 2 22 rfl (fun back => blockCmp p 13 3 22 2 rfl rfl v19 u51 back)
  exact blockCmp p 13 17 2 22 rfl rfl u20 v17 u47

private theorem c101 (r : ℕ → ℕ) (t : Distinct r) (p : Blocked r) (u53 : r 3 < r 23) (v19 : r 13 < r 3) (v4 : r 19 < r 10) (u66 : r 25 < r 29) (v29 : r 19 < r 4) (u34 : r 5 < r 24) (u22 : r 13 < r 18) (v30 : r 19 < r 18) : False := by
  let v60 := forceCmp t 24 23 rfl (fun back => blockCmp p 13 3 23 24 rfl rfl v19 u53 back)
  let u63 := forceCmp t 5 25 rfl (fun back => blockCmp p 25 5 24 23 rfl rfl back u34 v60)
  let u57 := forceCmp t 4 23 rfl (fun back => blockCmp p 13 3 23 4 rfl rfl v19 u53 back)
  let u27 := forceCmp t 4 18 rfl (fun back => blockCmp p 13 18 4 23 rfl rfl u22 back u57)
  let u59 := forceCmp t 4 24 rfl (fun back => blockCmp p 5 24 4 18 rfl rfl u34 back u27)
  let u36 := forceCmp t 20 24 rfl (fun back => blockCmp p 19 4 24 20 rfl rfl v29 u59 back)
  let v38 := forceCmp t 20 6 rfl (fun back => blockCmp p 6 20 24 23 rfl rfl back u36 v60)
  let v69 := forceCmp t 25 6 rfl (fun back => blockCmp p 20 6 25 29 rfl rfl v38 back u66)
  let v62 := forceCmp t 25 10 rfl (fun back => blockCmp p 19 10 25 6 rfl rfl v4 back v69)
  let v5 := forceCmp t 19 0 rfl (fun back => blockCmp p 0 19 4 23 rfl rfl back v29 u57)
  let v39 := forceCmp t 20 1 rfl (fun back => blockCmp p 1 20 24 23 rfl rfl back u36 v60)
  let v33 := forceCmp t 20 0 rfl (fun back => blockCmp p 19 0 20 1 rfl rfl v5 back v39)
  let u82 := forceCmp t 13 28 rfl (fun back => blockCmp p 28 13 3 23 rfl rfl back v19 u53)
  let u65 := forceCmp t 5 29 rfl (fun back => blockCmp p 29 5 24 23 rfl rfl back u34 v60)
  let u90 := forceCmp t 28 29 rfl (fun back => c44 r t p v30 u65 back u22)
  let u64 := forceCmp t 10 29 rfl (fun back => blockCmp p 13 28 29 10 rfl rfl u82 u90 back)
  let v1 := forceCmp t 10 0 rfl (fun back => blockCmp p 20 0 10 29 rfl rfl v33 back u64)
  let v68 := forceCmp t 25 11 rfl (fun back => blockCmp p 11 25 10 0 rfl rfl back v62 v1)
  let v6 := forceCmp t 19 15 rfl (fun back => blockCmp p 15 19 4 23 rfl rfl back v29 u57)
  let u42 := forceCmp t 20 21 rfl (fun back => blockCmp p 21 20 24 23 rfl rfl back u36 v60)
  let u54 := forceCmp t 22 23 rfl (fun back => blockCmp p 19 4 23 22 rfl rfl v29 u57 back)
  let v48 := forceCmp t 22 21 rfl (fun back => blockCmp p 20 21 22 23 rfl rfl u42 back u54)
  let v40 := forceCmp t 21 6 rfl (fun back => blockCmp p 5 25 6 21 rfl rfl u63 v69 back)
  let v67 := forceCmp t 11 6 rfl (fun back => blockCmp p 22 21 6 11 rfl rfl v48 v40 back)
  let u8 := forceCmp t 11 15 rfl (fun back => blockCmp p 19 15 11 6 rfl rfl v6 back v67)
  exact blockCmp p 5 25 11 15 rfl rfl u63 v68 u8

private theorem c102 (r : ℕ → ℕ) (t : Distinct r) (p : Blocked r) (v35 : r 24 < r 0) (v53 : r 23 < r 3) (v30 : r 19 < r 18) (u87 : r 9 < r 28) (u60 : r 23 < r 24) (u58 : r 9 < r 24) : False := by
  let v52 := forceCmp t 23 8 rfl (fun back => blockCmp p 8 23 24 0 rfl rfl back u60 v35)
  let u85 := forceCmp t 9 14 rfl (fun back => blockCmp p 14 9 24 0 rfl rfl back u58 v35)
  let v23 := forceCmp t 18 3 rfl (fun back => c81 r t p v53 u85 back)
  let v49 := forceCmp t 8 3 rfl (fun back => blockCmp p 19 18 3 8 rfl rfl v30 v23 back)
  let u83 := forceCmp t 8 28 rfl (fun back => blockCmp p 9 28 8 3 rfl rfl u87 back v49)
  let u90 := forceCmp t 28 29 rfl (fun back => c59 r t p back)
  exact blockCmp p 23 8 28 29 rfl rfl v52 u83 u90

private theorem c103 (r : ℕ → ℕ) (t : Distinct r) (p : Blocked r) (v23 : r 18 < r 3) (_u60 : r 23 < r 24) (u22 : r 13 < r 18) (u87 : r 9 < r 28) (v55 : r 9 < r 4) (v30 : r 19 < r 18) : False := by
  let v27 := forceCmp t 18 4 rfl (fun back => blockCmp p 9 4 18 3 rfl rfl v55 back v23)
  let v79 := forceCmp t 13 8 rfl (fun back => blockCmp p 8 13 18 4 rfl rfl back u22 v27)
  let v49 := forceCmp t 8 3 rfl (fun back => blockCmp p 19 18 3 8 rfl rfl v30 v23 back)
  let u83 := forceCmp t 8 28 rfl (fun back => blockCmp p 9 28 8 3 rfl rfl u87 back v49)
  let u90 := forceCmp t 28 29 rfl (fun back => c52 r t p u22 back)
  let u52 := forceCmp t 8 23 rfl (fun back => blockCmp p 23 8 28 29 rfl rfl back u83 u90)
  let v5 := forceCmp t 19 0 rfl (fun back => blockCmp p 0 19 18 3 rfl rfl back v30 v23)
  let v29 := forceCmp t 19 4 rfl (fun back => blockCmp p 9 4 19 0 rfl rfl v55 back v5)
  let v53 := forceCmp t 23 3 rfl (fun back => blockCmp p 19 18 3 23 rfl rfl v30 v23 back)
  let v57 := forceCmp t 23 4 rfl (fun back => blockCmp p 19 4 23 3 rfl rfl v29 back v53)
  exact blockCmp p 13 8 23 4 rfl rfl v79 u52 v57

private theorem c104 (r : ℕ → ℕ) (t : Distinct r) (p : Blocked r) (u82 : r 13 < r 28) (u87 : r 9 < r 28) (v30 : r 19 < r 18) (u89 : r 9 < r 29) : False := by
  let u22 := forceCmp t 13 18 rfl (fun back => blockCmp p 19 18 13 28 rfl rfl v30 back u82)
  let u90 := forceCmp t 28 29 rfl (fun back => c52 r t p u22 back)
  let v19 := forceCmp t 13 3 rfl (fun back => blockCmp p 3 13 28 29 rfl rfl back u82 u90)
  let v4 := forceCmp t 19 10 rfl (fun back => c91 r t p back u89)
  let u66 := forceCmp t 25 29 rfl (fun back => blockCmp p 13 28 29 25 rfl rfl u82 u90 back)
  let u64 := forceCmp t 10 29 rfl (fun back => blockCmp p 13 28 29 10 rfl rfl u82 u90 back)
  let v29 := forceCmp t 19 4 rfl (fun back => blockCmp p 4 19 10 29 rfl rfl back v4 u64)
  let u34 := forceCmp t 5 24 rfl (fun back => c100 r t p back u89)
  let v53 := forceCmp t 23 3 rfl (fun back => c101 r t p back v19 v4 u66 v29 u34 u22 v30)
  let u60 := forceCmp t 23 24 rfl (fun back => blockCmp p 5 24 23 3 rfl rfl u34 back v53)
  let v55 := forceCmp t 9 4 rfl (fun back => blockCmp p 19 4 9 28 rfl rfl v29 back u87)
  let u23 := forceCmp t 3 18 rfl (fun back => c103 r t p back u60 u22 u87 v55 v30)
  let v56 := forceCmp t 23 9 rfl (fun back => blockCmp p 9 23 3 18 rfl rfl back v53 u23)
  let u84 := forceCmp t 27 28 rfl (fun back => blockCmp p 23 9 28 27 rfl rfl v56 u87 back)
  let v78 := forceCmp t 27 26 rfl (fun back => blockCmp p 26 27 28 29 rfl rfl back u84 u90)
  let u72 := forceCmp t 25 26 rfl (fun back => blockCmp p 27 26 25 29 rfl rfl v78 back u66)
  let u20 := forceCmp t 13 17 rfl (fun back => blockCmp p 17 13 28 29 rfl rfl back u82 u90)
  let v76 := forceCmp t 27 12 rfl (fun back => blockCmp p 12 27 28 29 rfl rfl back u84 u90)
  let v85 := forceCmp t 14 9 rfl (fun back => c81 r t p v53 back u23)
  let u58 := forceCmp t 9 24 rfl (fun back => blockCmp p 5 24 9 28 rfl rfl u34 back u87)
  let u28 := forceCmp t 14 19 rfl (fun back => blockCmp p 19 14 9 24 rfl rfl back v85 u58)
  let u35 := forceCmp t 0 24 rfl (fun back => c102 r t p back v53 v30 u87 u60 u58)
  let u5 := forceCmp t 0 19 rfl (fun back => blockCmp p 14 19 0 24 rfl rfl u28 back u35)
  let u24 := forceCmp t 17 18 rfl (fun back => blockCmp p 0 19 18 17 rfl rfl u5 v30 back)
  let v16 := forceCmp t 17 12 rfl (fun back => blockCmp p 27 12 17 18 rfl rfl v76 back u24)
  let v74 := forceCmp t 26 12 rfl (fun back => blockCmp p 13 17 12 26 rfl rfl u20 v16 back)
  let u31 := forceCmp t 0 5 rfl (fun back => blockCmp p 5 0 19 4 rfl rfl back u5 v29)
  let v63 := forceCmp t 25 5 rfl (fun back => blockCmp p 0 5 25 26 rfl rfl u31 back u72)
  let v68 := forceCmp t 25 11 rfl (fun back => blockCmp p 11 25 5 24 rfl rfl back v63 u34)
  let v21 := forceCmp t 17 3 rfl (fun back => blockCmp p 23 3 17 12 rfl rfl v53 back v16)
  let v52 := forceCmp t 23 8 rfl (fun back => blockCmp p 8 23 9 29 rfl rfl back v56 u89)
  let v77 := forceCmp t 27 7 rfl (fun back => blockCmp p 7 27 28 29 rfl rfl back u84 u90)
  let v81 := forceCmp t 27 8 rfl (fun back => blockCmp p 23 8 27 7 rfl rfl v52 back v77)
  let u49 := forceCmp t 3 8 rfl (fun back => blockCmp p 27 8 3 18 rfl rfl v81 back u23)
  let v18 := forceCmp t 17 16 rfl (fun back => blockCmp p 16 17 3 8 rfl rfl back v21 u49)
  let u1 := forceCmp t 0 10 rfl (fun back => cycleBad u5 v4 back)
  let u33 := forceCmp t 0 20 rfl (fun back => blockCmp p 20 0 10 29 rfl rfl back u1 u64)
  let v69 := forceCmp t 25 6 rfl (fun back => blockCmp p 6 25 5 24 rfl rfl back v63 u34)
  let u36 := forceCmp t 20 24 rfl (fun back => blockCmp p 14 9 24 20 rfl rfl v85 u58 back)
  let v38 := forceCmp t 20 6 rfl (fun back => blockCmp p 25 6 20 24 rfl rfl v69 back u36)
  let v67 := forceCmp t 11 6 rfl (fun back => blockCmp p 0 20 6 11 rfl rfl u33 v38 back)
  let u10 := forceCmp t 11 16 rfl (fun back => blockCmp p 17 16 11 6 rfl rfl v18 back v67)
  let u14 := forceCmp t 12 16 rfl (fun back => blockCmp p 25 11 16 12 rfl rfl v68 u10 back)
  exact blockCmp p 25 26 12 16 rfl rfl u72 v74 u14

private theorem c105 (r : ℕ → ℕ) (t : Distinct r) (p : Blocked r) (u87 : r 9 < r 28) (v30 : r 19 < r 18) (u89 : r 9 < r 29) : False := by
  let v82 := forceCmp t 28 13 rfl (fun back => c104 r t p back u87 v30 u89)
  let u56 := forceCmp t 9 23 rfl (fun back => blockCmp p 23 9 28 13 rfl rfl back u87 v82)
  let u19 := forceCmp t 3 13 rfl (fun back => blockCmp p 9 28 13 3 rfl rfl u87 v82 back)
  let u53 := forceCmp t 3 23 rfl (fun back => blockCmp p 9 23 3 13 rfl rfl u56 back u19)
  let u23 := forceCmp t 3 18 rfl (fun back => blockCmp p 19 18 3 23 rfl rfl v30 back u53)
  let v55 := forceCmp t 9 4 rfl (fun back => blockCmp p 4 9 28 13 rfl rfl back u87 v82)
  let v22 := forceCmp t 18 13 rfl (fun back => blockCmp p 9 28 13 18 rfl rfl u87 v82 back)
  let v27 := forceCmp t 18 4 rfl (fun back => blockCmp p 9 4 18 13 rfl rfl v55 back v22)
  let u49 := forceCmp t 3 8 rfl (fun back => blockCmp p 8 3 18 4 rfl rfl back u23 v27)
  let u90 := forceCmp t 28 29 rfl (fun back => c59 r t p back)
  let v83 := forceCmp t 28 8 rfl (fun back => blockCmp p 3 8 28 29 rfl rfl u49 back u90)
  let u79 := forceCmp t 8 13 rfl (fun back => blockCmp p 19 18 13 8 rfl rfl v30 v22 back)
  let u52 := forceCmp t 8 23 rfl (fun back => blockCmp p 9 23 8 13 rfl rfl u56 back u79)
  let v86 := forceCmp t 28 14 rfl (fun back => blockCmp p 14 28 8 23 rfl rfl back v83 u52)
  let u34 := forceCmp t 5 24 rfl (fun back => c100 r t p back u89)
  let v59 := forceCmp t 24 4 rfl (fun back => blockCmp p 3 18 4 24 rfl rfl u23 v27 back)
  let v25 := forceCmp t 14 4 rfl (fun back => blockCmp p 5 24 4 14 rfl rfl u34 v59 back)
  let v57 := forceCmp t 23 4 rfl (fun back => blockCmp p 28 14 4 23 rfl rfl v86 v25 back)
  exact blockCmp p 28 8 23 4 rfl rfl v83 u52 v57

private theorem c106 (r : ℕ → ℕ) (t : Distinct r) (p : Blocked r) (u56 : r 9 < r 23) (v83 : r 28 < r 8) (v87 : r 28 < r 9) (v5 : r 19 < r 0) (_v4 : r 19 < r 10) (u34 : r 5 < r 24) (u79 : r 8 < r 13) : False := by
  let u52 := forceCmp t 8 23 rfl (fun back => blockCmp p 9 23 8 13 rfl rfl u56 back u79)
  let v60 := forceCmp t 24 23 rfl (fun back => blockCmp p 28 8 23 24 rfl rfl v83 u52 back)
  let v35 := forceCmp t 24 0 rfl (fun back => blockCmp p 19 0 24 23 rfl rfl v5 back v60)
  let v58 := forceCmp t 24 9 rfl (fun back => blockCmp p 28 9 24 0 rfl rfl v87 back v35)
  let v86 := forceCmp t 28 14 rfl (fun back => blockCmp p 14 28 8 23 rfl rfl back v83 u52)
  let v28 := forceCmp t 19 14 rfl (fun back => blockCmp p 28 14 19 0 rfl rfl v86 back v5)
  let u85 := forceCmp t 9 14 rfl (fun back => blockCmp p 19 14 9 23 rfl rfl v28 back u56)
  exact blockCmp p 5 24 9 14 rfl rfl u34 v58 u85

private theorem c107 (r : ℕ → ℕ) (t : Distinct r) (p : Blocked r) (v35 : r 24 < r 0) (u66 : r 25 < r 29) (u64 : r 10 < r 29) (v6 : r 19 < r 15) (u60 : r 23 < r 24) (u89 : r 9 < r 29) (v85 : r 14 < r 9) : False := by
  let v58 := forceCmp t 24 9 rfl (fun back => blockCmp p 14 9 24 0 rfl rfl v85 back v35)
  let v36 := forceCmp t 24 20 rfl (fun back => blockCmp p 20 24 9 29 rfl rfl back v58 u89)
  let u39 := forceCmp t 1 20 rfl (fun back => blockCmp p 23 24 20 1 rfl rfl u60 v36 back)
  let u9 := forceCmp t 1 15 rfl (fun back => blockCmp p 19 15 1 20 rfl rfl v6 back u39)
  let v3 := forceCmp t 15 0 rfl (fun back => blockCmp p 23 24 0 15 rfl rfl u60 v35 back)
  let u41 := forceCmp t 1 21 rfl (fun back => blockCmp p 21 1 15 0 rfl rfl back u9 v3)
  let v53 := forceCmp t 23 3 rfl (fun back => blockCmp p 3 23 24 0 rfl rfl back u60 v35)
  let v56 := forceCmp t 23 9 rfl (fun back => blockCmp p 14 9 23 3 rfl rfl v85 back v53)
  let v54 := forceCmp t 23 22 rfl (fun back => blockCmp p 22 23 9 29 rfl rfl back v56 u89)
  let v42 := forceCmp t 21 20 rfl (fun back => blockCmp p 23 24 20 21 rfl rfl u60 v36 back)
  let u48 := forceCmp t 21 22 rfl (fun back => blockCmp p 23 22 21 20 rfl rfl v54 back v42)
  let u7 := forceCmp t 1 11 rfl (fun back => blockCmp p 11 1 21 22 rfl rfl back u41 u48)
  let u65 := forceCmp t 5 29 rfl (fun back => blockCmp p 23 9 29 5 rfl rfl v56 u89 back)
  let u34 := forceCmp t 5 24 rfl (fun back => blockCmp p 23 24 5 29 rfl rfl u60 back u65)
  let u63 := forceCmp t 5 25 rfl (fun back => blockCmp p 25 5 24 9 rfl rfl back u34 v58)
  let u61 := forceCmp t 5 10 rfl (fun back => blockCmp p 10 5 24 9 rfl rfl back u34 v58)
  let u2 := forceCmp t 10 15 rfl (fun back => blockCmp p 1 15 10 29 rfl rfl u9 back u64)
  let u8 := forceCmp t 11 15 rfl (fun back => blockCmp p 5 10 15 11 rfl rfl u61 u2 back)
  let u68 := forceCmp t 11 25 rfl (fun back => blockCmp p 5 25 11 15 rfl rfl u63 back u8)
  let v4 := forceCmp t 19 10 rfl (fun back => c91 r t p back u89)
  let u37 := forceCmp t 1 6 rfl (fun back => blockCmp p 6 1 15 0 rfl rfl back u9 v3)
  let v69 := forceCmp t 25 6 rfl (fun back => blockCmp p 1 6 25 29 rfl rfl u37 back u66)
  let v62 := forceCmp t 25 10 rfl (fun back => blockCmp p 19 10 25 6 rfl rfl v4 back v69)
  exact blockCmp p 1 11 25 10 rfl rfl u7 u68 v62

private theorem c108 (r : ℕ → ℕ) (t : Distinct r) (p : Blocked r) (v56 : r 23 < r 9) (v5 : r 19 < r 0) (u89 : r 9 < r 29) (v6 : r 19 < r 15) (u23 : r 3 < r 18) : False := by
  let v53 := forceCmp t 23 3 rfl (fun back => blockCmp p 3 23 9 29 rfl rfl back v56 u89)
  let v85 := forceCmp t 14 9 rfl (fun back => c81 r t p v53 back u23)
  let u66 := forceCmp t 25 29 rfl (fun back => blockCmp p 23 9 29 25 rfl rfl v56 u89 back)
  let u64 := forceCmp t 10 29 rfl (fun back => blockCmp p 23 9 29 10 rfl rfl v56 u89 back)
  let u60 := forceCmp t 23 24 rfl (fun back => blockCmp p 24 23 3 18 rfl rfl back v53 u23)
  let u35 := forceCmp t 0 24 rfl (fun back => c107 r t p back u66 u64 v6 u60 u89 v85)
  let u58 := forceCmp t 9 24 rfl (fun back => blockCmp p 0 24 9 29 rfl rfl u35 back u89)
  let u28 := forceCmp t 14 19 rfl (fun back => blockCmp p 19 14 9 24 rfl rfl back v85 u58)
  exact blockCmp p 14 19 0 24 rfl rfl u28 v5 u35

private theorem c109 (r : ℕ → ℕ) (t : Distinct r) (p : Blocked r) (u83 : r 8 < r 28) (v87 : r 28 < r 9) (u89 : r 9 < r 29) : False := by
  let u55 := forceCmp t 4 9 rfl (fun back => blockCmp p 8 28 9 4 rfl rfl u83 v87 back)
  let u29 := forceCmp t 4 19 rfl (fun back => blockCmp p 19 4 9 29 rfl rfl back u55 u89)
  let u90 := forceCmp t 28 29 rfl (fun back => cycleBad u89 back v87)
  let u52 := forceCmp t 8 23 rfl (fun back => blockCmp p 23 8 28 29 rfl rfl back u83 u90)
  let u56 := forceCmp t 9 23 rfl (fun back => blockCmp p 8 23 9 29 rfl rfl u52 back u89)
  let u53 := forceCmp t 3 23 rfl (fun back => blockCmp p 28 9 23 3 rfl rfl v87 u56 back)
  let v4 := forceCmp t 19 10 rfl (fun back => c87 r t p u53 back u89)
  let u64 := forceCmp t 10 29 rfl (fun back => blockCmp p 8 28 29 10 rfl rfl u83 u90 back)
  exact blockCmp p 4 19 10 29 rfl rfl u29 v4 u64

private theorem c110 (r : ℕ → ℕ) (t : Distinct r) (p : Blocked r) (u60 : r 23 < r 24) (v85 : r 14 < r 9) (u89 : r 9 < r 29) (v30 : r 19 < r 18) : False := by
  let v87 := forceCmp t 28 9 rfl (fun back => c105 r t p back v30 u89)
  let v83 := forceCmp t 28 8 rfl (fun back => c109 r t p back v87 u89)
  let v52 := forceCmp t 23 8 rfl (fun back => blockCmp p 28 8 23 24 rfl rfl v83 back u60)
  let v56 := forceCmp t 23 9 rfl (fun back => blockCmp p 14 9 23 8 rfl rfl v85 back v52)
  let v4 := forceCmp t 19 10 rfl (fun back => c91 r t p back u89)
  let u64 := forceCmp t 10 29 rfl (fun back => blockCmp p 23 9 29 10 rfl rfl v56 u89 back)
  let v29 := forceCmp t 19 4 rfl (fun back => blockCmp p 4 19 10 29 rfl rfl back v4 u64)
  let v55 := forceCmp t 9 4 rfl (fun back => blockCmp p 19 4 9 29 rfl rfl v29 back u89)
  let v82 := forceCmp t 28 13 rfl (fun back => blockCmp p 13 28 9 4 rfl rfl back v87 v55)
  let v27 := forceCmp t 18 4 rfl (fun back => blockCmp p 28 9 4 18 rfl rfl v87 v55 back)
  let v22 := forceCmp t 18 13 rfl (fun back => blockCmp p 28 13 18 4 rfl rfl v82 back v27)
  let v5 := forceCmp t 19 0 rfl (fun back => blockCmp p 0 19 18 13 rfl rfl back v30 v22)
  let v6 := forceCmp t 19 15 rfl (fun back => blockCmp p 15 19 18 13 rfl rfl back v30 v22)
  let v23 := forceCmp t 18 3 rfl (fun back => c108 r t p v56 v5 u89 v6 back)
  let v49 := forceCmp t 8 3 rfl (fun back => blockCmp p 19 18 3 8 rfl rfl v30 v23 back)
  let v86 := forceCmp t 28 14 rfl (fun back => blockCmp p 14 28 8 3 rfl rfl back v83 v49)
  let u66 := forceCmp t 25 29 rfl (fun back => blockCmp p 23 9 29 25 rfl rfl v56 u89 back)
  let u35 := forceCmp t 0 24 rfl (fun back => c107 r t p back u66 u64 v6 u60 u89 v85)
  let u58 := forceCmp t 9 24 rfl (fun back => blockCmp p 0 24 9 29 rfl rfl u35 back u89)
  let u26 := forceCmp t 14 18 rfl (fun back => blockCmp p 18 14 9 24 rfl rfl back v85 u58)
  exact blockCmp p 28 14 18 3 rfl rfl v86 u26 v23

private theorem c111 (r : ℕ → ℕ) (t : Distinct r) (p : Blocked r) (v85 : r 14 < r 9) (v30 : r 19 < r 18) (u89 : r 9 < r 29) : False := by
  let v87 := forceCmp t 28 9 rfl (fun back => c105 r t p back v30 u89)
  let v83 := forceCmp t 28 8 rfl (fun back => c109 r t p back v87 u89)
  let u34 := forceCmp t 5 24 rfl (fun back => c93 r t p v85 back u89)
  let v60 := forceCmp t 24 23 rfl (fun back => c110 r t p back v85 u89 v30)
  let u52 := forceCmp t 8 23 rfl (fun back => blockCmp p 5 24 23 8 rfl rfl u34 v60 back)
  let v86 := forceCmp t 28 14 rfl (fun back => blockCmp p 14 28 8 23 rfl rfl back v83 u52)
  let u56 := forceCmp t 9 23 rfl (fun back => blockCmp p 8 23 9 29 rfl rfl u52 back u89)
  let u28 := forceCmp t 14 19 rfl (fun back => blockCmp p 19 14 9 23 rfl rfl back v85 u56)
  let v4 := forceCmp t 19 10 rfl (fun back => c91 r t p back u89)
  exact blockCmp p 28 14 19 10 rfl rfl v86 u28 v4

private theorem c112 (r : ℕ → ℕ) (t : Distinct r) (p : Blocked r) (u55 : r 4 < r 9) (u89 : r 9 < r 29) : False := by
  let u29 := forceCmp t 4 19 rfl (fun back => blockCmp p 19 4 9 29 rfl rfl back u55 u89)
  let u64 := forceCmp t 10 29 rfl (fun back => blockCmp p 4 9 29 10 rfl rfl u55 u89 back)
  let u4 := forceCmp t 10 19 rfl (fun back => blockCmp p 4 19 10 29 rfl rfl u29 back u64)
  exact c91 r t p u4 u89

private theorem c113 (r : ℕ → ℕ) (t : Distinct r) (p : Blocked r) (u19 : r 3 < r 13) (v49 : r 8 < r 3) (v84 : r 28 < r 27) (v52 : r 23 < r 8) (v54 : r 23 < r 22) (v51 : r 22 < r 3) : False := by
  let v47 := forceCmp t 22 2 rfl (fun back => blockCmp p 2 22 3 13 rfl rfl back v51 u19)
  let v13 := forceCmp t 12 2 rfl (fun back => blockCmp p 23 22 2 12 rfl rfl v54 v47 back)
  let u76 := forceCmp t 12 27 rfl (fun back => blockCmp p 28 27 12 2 rfl rfl v84 back v13)
  let u81 := forceCmp t 8 27 rfl (fun back => blockCmp p 12 27 8 3 rfl rfl u76 back v49)
  let v46 := forceCmp t 22 7 rfl (fun back => blockCmp p 7 22 3 13 rfl rfl back v51 u19)
  let v80 := forceCmp t 27 13 rfl (fun back => blockCmp p 22 3 13 27 rfl rfl v51 u19 back)
  let v77 := forceCmp t 27 7 rfl (fun back => blockCmp p 22 7 27 13 rfl rfl v46 back v80)
  exact blockCmp p 23 8 27 7 rfl rfl v52 u81 v77

private theorem c114 (r : ℕ → ℕ) (t : Distinct r) (p : Blocked r) (v30 : r 19 < r 18) (v5 : r 19 < r 0) (u89 : r 9 < r 29) (u58 : r 9 < r 24) : False := by
  let v87 := forceCmp t 28 9 rfl (fun back => c105 r t p back v30 u89)
  let u36 := forceCmp t 20 24 rfl (fun back => blockCmp p 28 9 24 20 rfl rfl v87 u58 back)
  let v55 := forceCmp t 9 4 rfl (fun back => c112 r t p back u89)
  let v82 := forceCmp t 28 13 rfl (fun back => blockCmp p 13 28 9 4 rfl rfl back v87 v55)
  let v27 := forceCmp t 18 4 rfl (fun back => blockCmp p 28 9 4 18 rfl rfl v87 v55 back)
  let v22 := forceCmp t 18 13 rfl (fun back => blockCmp p 28 13 18 4 rfl rfl v82 back v27)
  let v80 := forceCmp t 27 13 rfl (fun back => blockCmp p 19 18 13 27 rfl rfl v30 v22 back)
  let v83 := forceCmp t 28 8 rfl (fun back => c109 r t p back v87 u89)
  let v4 := forceCmp t 19 10 rfl (fun back => c91 r t p back u89)
  let u34 := forceCmp t 5 24 rfl (fun back => c100 r t p back u89)
  let u79 := forceCmp t 8 13 rfl (fun back => blockCmp p 19 18 13 8 rfl rfl v30 v22 back)
  let v56 := forceCmp t 23 9 rfl (fun back => c106 r t p back v83 v87 v5 v4 u34 u79)
  let v6 := forceCmp t 19 15 rfl (fun back => blockCmp p 15 19 18 13 rfl rfl back v30 v22)
  let v23 := forceCmp t 18 3 rfl (fun back => c108 r t p v56 v5 u89 v6 back)
  let v49 := forceCmp t 8 3 rfl (fun back => blockCmp p 19 18 3 8 rfl rfl v30 v23 back)
  let v84 := forceCmp t 28 27 rfl (fun back => blockCmp p 27 28 9 4 rfl rfl back v87 v55)
  let u35 := forceCmp t 0 24 rfl (fun back => blockCmp p 28 9 24 0 rfl rfl v87 u58 back)
  let u60 := forceCmp t 23 24 rfl (fun back => blockCmp p 19 0 24 23 rfl rfl v5 u35 back)
  let v52 := forceCmp t 23 8 rfl (fun back => blockCmp p 28 8 23 24 rfl rfl v83 back u60)
  let u85 := forceCmp t 9 14 rfl (fun back => c111 r t p back v30 u89)
  let v54 := forceCmp t 23 22 rfl (fun back => blockCmp p 22 23 9 14 rfl rfl back v56 u85)
  let v51 := forceCmp t 22 3 rfl (fun back => blockCmp p 19 18 3 22 rfl rfl v30 v23 back)
  let v19 := forceCmp t 13 3 rfl (fun back => c113 r t p back v49 v84 v52 v54 v51)
  let v76 := forceCmp t 27 12 rfl (fun back => blockCmp p 12 27 13 3 rfl rfl back v80 v19)
  let v21 := forceCmp t 17 3 rfl (fun back => blockCmp p 28 8 3 17 rfl rfl v83 v49 back)
  let v16 := forceCmp t 17 12 rfl (fun back => blockCmp p 27 12 17 3 rfl rfl v76 back v21)
  let u24 := forceCmp t 17 18 rfl (fun back => blockCmp p 19 18 17 12 rfl rfl v30 back v16)
  let v59 := forceCmp t 24 4 rfl (fun back => blockCmp p 17 18 4 24 rfl rfl u24 v27 back)
  let u90 := forceCmp t 28 29 rfl (fun back => c59 r t p back)
  let u65 := forceCmp t 5 29 rfl (fun back => blockCmp p 28 29 5 24 rfl rfl u90 back u34)
  let v26 := forceCmp t 18 14 rfl (fun back => blockCmp p 9 14 18 13 rfl rfl u85 back v22)
  let v88 := forceCmp t 29 14 rfl (fun back => blockCmp p 17 18 14 29 rfl rfl u24 v26 back)
  let u25 := forceCmp t 4 14 rfl (fun back => blockCmp p 5 29 14 4 rfl rfl u65 v88 back)
  exact blockCmp p 20 24 4 14 rfl rfl u36 v59 u25

private theorem c115 (r : ℕ → ℕ) (t : Distinct r) (p : Blocked r) (u85 : r 9 < r 14) (u89 : r 9 < r 29) : False := by
  let u34 := forceCmp t 5 24 rfl (fun back => c100 r t p back u89)
  let u58 := forceCmp t 9 24 rfl (fun back => blockCmp p 5 24 9 14 rfl rfl u34 back u85)
  let v4 := forceCmp t 19 10 rfl (fun back => c91 r t p back u89)
  let v28 := forceCmp t 19 14 rfl (fun back => blockCmp p 9 14 19 10 rfl rfl u85 back v4)
  let u90 := forceCmp t 28 29 rfl (fun back => c59 r t p back)
  let u65 := forceCmp t 5 29 rfl (fun back => blockCmp p 28 29 5 24 rfl rfl u90 back u34)
  let v5 := forceCmp t 19 0 rfl (fun back => c76 r t p v28 back u65)
  let u30 := forceCmp t 18 19 rfl (fun back => c114 r t p back v5 u89 u58)
  let v35 := forceCmp t 24 0 rfl (fun back => blockCmp p 18 19 0 24 rfl rfl u30 v5 back)
  let v64 := forceCmp t 29 10 rfl (fun back => blockCmp p 18 19 10 29 rfl rfl u30 v4 back)
  let u1 := forceCmp t 0 10 rfl (fun back => blockCmp p 9 29 10 0 rfl rfl u89 v64 back)
  exact blockCmp p 9 24 0 10 rfl rfl u58 v35 u1

private theorem c116 (r : ℕ → ℕ) (t : Distinct r) (p : Blocked r) (u89 : r 9 < r 29) : False := by
  let u90 := forceCmp t 28 29 rfl (fun back => c59 r t p back)
  let v85 := forceCmp t 14 9 rfl (fun back => c115 r t p back u89)
  let u30 := forceCmp t 18 19 rfl (fun back => c111 r t p v85 back u89)
  let v4 := forceCmp t 19 10 rfl (fun back => c91 r t p back u89)
  let v64 := forceCmp t 29 10 rfl (fun back => blockCmp p 18 19 10 29 rfl rfl u30 v4 back)
  let v83 := forceCmp t 28 8 rfl (fun back => blockCmp p 8 28 29 10 rfl rfl back u90 v64)
  let u56 := forceCmp t 9 23 rfl (fun back => blockCmp p 23 9 29 10 rfl rfl back u89 v64)
  let u52 := forceCmp t 8 23 rfl (fun back => blockCmp p 14 9 23 8 rfl rfl v85 u56 back)
  let v86 := forceCmp t 28 14 rfl (fun back => blockCmp p 14 28 8 23 rfl rfl back v83 u52)
  let u26 := forceCmp t 14 18 rfl (fun back => blockCmp p 18 14 9 23 rfl rfl back v85 u56)
  let v23 := forceCmp t 18 3 rfl (fun back => blockCmp p 3 18 19 10 rfl rfl back u30 v4)
  exact blockCmp p 28 14 18 3 rfl rfl v86 u26 v23

private theorem c117 (r : ℕ → ℕ) (t : Distinct r) (p : Blocked r) (v5 : r 19 < r 0) (v4 : r 19 < r 10) (u30 : r 18 < r 19) : False := by
  let v35 := forceCmp t 24 0 rfl (fun back => blockCmp p 18 19 0 24 rfl rfl u30 v5 back)
  let u90 := forceCmp t 28 29 rfl (fun back => c58 r t p v4 back)
  let v64 := forceCmp t 29 10 rfl (fun back => blockCmp p 18 19 10 29 rfl rfl u30 v4 back)
  let u1 := forceCmp t 0 10 rfl (fun back => blockCmp p 28 29 10 0 rfl rfl u90 v64 back)
  let v59 := forceCmp t 24 4 rfl (fun back => blockCmp p 4 24 0 10 rfl rfl back v35 u1)
  let v29 := forceCmp t 19 4 rfl (fun back => blockCmp p 24 4 19 10 rfl rfl v59 back v4)
  let v31 := forceCmp t 5 0 rfl (fun back => blockCmp p 18 19 0 5 rfl rfl u30 v5 back)
  let u65 := forceCmp t 5 29 rfl (fun back => blockCmp p 28 29 5 0 rfl rfl u90 back v31)
  let v89 := forceCmp t 29 9 rfl (fun back => c116 r t p back)
  let u55 := forceCmp t 4 9 rfl (fun back => blockCmp p 5 29 9 4 rfl rfl u65 v89 back)
  let v6 := forceCmp t 19 15 rfl (fun back => blockCmp p 15 19 4 9 rfl rfl back v29 u55)
  let v33 := forceCmp t 20 0 rfl (fun back => blockCmp p 18 19 0 20 rfl rfl u30 v5 back)
  let v39 := forceCmp t 20 1 rfl (fun back => blockCmp p 1 20 0 10 rfl rfl back v33 u1)
  let v2 := forceCmp t 15 10 rfl (fun back => blockCmp p 28 29 10 15 rfl rfl u90 v64 back)
  let v9 := forceCmp t 15 1 rfl (fun back => blockCmp p 20 1 15 10 rfl rfl v39 back v2)
  exact blockCmp p 18 19 15 1 rfl rfl u30 v6 v9

private theorem c118 (r : ℕ → ℕ) (t : Distinct r) (p : Blocked r) (u86 : r 14 < r 28) (v23 : r 18 < r 3) (v83 : r 28 < r 8) : False := by
  let u26 := forceCmp t 14 18 rfl (fun back => blockCmp p 18 14 28 8 rfl rfl back u86 v83)
  let u49 := forceCmp t 3 8 rfl (fun back => blockCmp p 14 28 8 3 rfl rfl u86 v83 back)
  exact blockCmp p 14 18 3 8 rfl rfl u26 v23 u49

private theorem c119 (r : ℕ → ℕ) (t : Distinct r) (p : Blocked r) (v4 : r 19 < r 10) (u30 : r 18 < r 19) : False := by
  let u5 := forceCmp t 0 19 rfl (fun back => c117 r t p back v4 u30)
  let v23 := forceCmp t 18 3 rfl (fun back => blockCmp p 3 18 19 10 rfl rfl back u30 v4)
  let u90 := forceCmp t 28 29 rfl (fun back => c58 r t p v4 back)
  let v64 := forceCmp t 29 10 rfl (fun back => blockCmp p 18 19 10 29 rfl rfl u30 v4 back)
  let v83 := forceCmp t 28 8 rfl (fun back => blockCmp p 8 28 29 10 rfl rfl back u90 v64)
  let v86 := forceCmp t 28 14 rfl (fun back => c118 r t p back v23 v83)
  let v28 := forceCmp t 19 14 rfl (fun back => blockCmp p 28 14 19 10 rfl rfl v86 back v4)
  let u35 := forceCmp t 0 24 rfl (fun back => blockCmp p 24 0 19 14 rfl rfl back u5 v28)
  let v65 := forceCmp t 29 5 rfl (fun back => c76 r t p v28 u5 back)
  let v34 := forceCmp t 24 5 rfl (fun back => blockCmp p 28 29 5 24 rfl rfl u90 v65 back)
  let u61 := forceCmp t 5 10 rfl (fun back => blockCmp p 18 19 10 5 rfl rfl u30 v4 back)
  let v58 := forceCmp t 24 9 rfl (fun back => blockCmp p 9 24 5 10 rfl rfl back v34 u61)
  let u85 := forceCmp t 9 14 rfl (fun back => blockCmp p 0 19 14 9 rfl rfl u5 v28 back)
  exact blockCmp p 0 24 9 14 rfl rfl u35 v58 u85

private theorem c120 (r : ℕ → ℕ) (t : Distinct r) (p : Blocked r) (v23 : r 18 < r 3) (v65 : r 29 < r 5) (u5 : r 0 < r 19) (u28 : r 14 < r 19) (v1 : r 10 < r 0) (v60 : r 24 < r 23) (v56 : r 23 < r 9) : False := by
  let v53 := forceCmp t 23 3 rfl (fun back => blockCmp p 18 3 23 9 rfl rfl v23 back v56)
  let v36 := forceCmp t 24 20 rfl (fun back => blockCmp p 20 24 23 3 rfl rfl back v60 v53)
  let v89 := forceCmp t 29 9 rfl (fun back => blockCmp p 23 9 29 5 rfl rfl v56 back v65)
  let u90 := forceCmp t 28 29 rfl (fun back => c38 r t p v65 v89 back)
  let v82 := forceCmp t 28 13 rfl (fun back => blockCmp p 13 28 29 5 rfl rfl back u90 v65)
  let v19 := forceCmp t 13 3 rfl (fun back => blockCmp p 24 23 3 13 rfl rfl v60 v53 back)
  let v86 := forceCmp t 28 14 rfl (fun back => blockCmp p 14 28 13 3 rfl rfl back v82 v19)
  let v26 := forceCmp t 18 14 rfl (fun back => blockCmp p 28 14 18 3 rfl rfl v86 back v23)
  let v88 := forceCmp t 29 14 rfl (fun back => blockCmp p 18 14 29 5 rfl rfl v26 back v65)
  let v66 := forceCmp t 29 25 rfl (fun back => blockCmp p 25 29 14 19 rfl rfl back v88 u28)
  let u69 := forceCmp t 6 25 rfl (fun back => blockCmp p 28 29 25 6 rfl rfl u90 v66 back)
  let u38 := forceCmp t 6 20 rfl (fun back => blockCmp p 24 20 6 25 rfl rfl v36 back u69)
  let v32 := forceCmp t 20 5 rfl (fun back => blockCmp p 28 29 5 20 rfl rfl u90 v65 back)
  let u71 := forceCmp t 6 26 rfl (fun back => blockCmp p 26 6 20 5 rfl rfl back u38 v32)
  let v84 := forceCmp t 28 27 rfl (fun back => blockCmp p 27 28 14 19 rfl rfl back v86 u28)
  let v72 := forceCmp t 26 25 rfl (fun back => blockCmp p 28 29 25 26 rfl rfl u90 v66 back)
  let u78 := forceCmp t 26 27 rfl (fun back => blockCmp p 28 27 26 25 rfl rfl v84 back v72)
  let v37 := forceCmp t 6 1 rfl (fun back => blockCmp p 1 6 26 27 rfl rfl back u71 u78)
  let u64 := forceCmp t 10 29 rfl (fun back => blockCmp p 28 29 10 0 rfl rfl u90 back v1)
  let u2 := forceCmp t 10 15 rfl (fun back => blockCmp p 15 10 29 9 rfl rfl back u64 v89)
  let u33 := forceCmp t 0 20 rfl (fun back => blockCmp p 6 20 0 19 rfl rfl u38 back u5)
  let u39 := forceCmp t 1 20 rfl (fun back => blockCmp p 10 0 20 1 rfl rfl v1 u33 back)
  let u9 := forceCmp t 1 15 rfl (fun back => blockCmp p 10 15 1 20 rfl rfl u2 back u39)
  let v58 := forceCmp t 24 9 rfl (fun back => cycleBad back v60 v56)
  let v35 := forceCmp t 24 0 rfl (fun back => blockCmp p 10 0 24 9 rfl rfl v1 back v58)
  let u67 := forceCmp t 6 11 rfl (fun back => blockCmp p 11 6 20 5 rfl rfl back u38 v32)
  let u6 := forceCmp t 15 19 rfl (fun back => blockCmp p 28 14 19 15 rfl rfl v86 u28 back)
  let v8 := forceCmp t 15 11 rfl (fun back => blockCmp p 6 11 15 19 rfl rfl u67 back u6)
  let v3 := forceCmp t 15 0 rfl (fun back => blockCmp p 24 0 15 11 rfl rfl v35 back v8)
  exact blockCmp p 6 1 15 0 rfl rfl v37 u9 v3

private theorem c121 (r : ℕ → ℕ) (t : Distinct r) (p : Blocked r) (v65 : r 29 < r 5) (u5 : r 0 < r 19) (u30 : r 18 < r 19) : False := by
  let u90 := forceCmp t 28 29 rfl (fun back => c59 r t p back)
  let v83 := forceCmp t 28 8 rfl (fun back => blockCmp p 8 28 29 5 rfl rfl back u90 v65)
  let u4 := forceCmp t 10 19 rfl (fun back => c119 r t p back u30)
  let u64 := forceCmp t 10 29 rfl (fun back => blockCmp p 28 29 10 19 rfl rfl u90 back u4)
  let v89 := forceCmp t 29 9 rfl (fun back => c116 r t p back)
  let v1 := forceCmp t 10 0 rfl (fun back => blockCmp p 0 10 29 9 rfl rfl back u64 v89)
  let v58 := forceCmp t 24 9 rfl (fun back => blockCmp p 10 29 9 24 rfl rfl u64 v89 back)
  let v35 := forceCmp t 24 0 rfl (fun back => blockCmp p 10 0 24 9 rfl rfl v1 back v58)
  let u28 := forceCmp t 14 19 rfl (fun back => blockCmp p 24 0 19 14 rfl rfl v35 u5 back)
  let v60 := forceCmp t 24 23 rfl (fun back => blockCmp p 23 24 0 19 rfl rfl back v35 u5)
  let v56 := forceCmp t 23 9 rfl (fun back => blockCmp p 10 29 9 23 rfl rfl u64 v89 back)
  let u23 := forceCmp t 3 18 rfl (fun back => c120 r t p back v65 u5 u28 v1 v60 v56)
  let u55 := forceCmp t 4 9 rfl (fun back => c35 r t p back u4 v89)
  let u27 := forceCmp t 4 18 rfl (fun back => blockCmp p 3 18 4 9 rfl rfl u23 back u55)
  let v82 := forceCmp t 28 13 rfl (fun back => blockCmp p 13 28 29 5 rfl rfl back u90 v65)
  let v22 := forceCmp t 18 13 rfl (fun back => blockCmp p 28 13 18 19 rfl rfl v82 back u30)
  let u57 := forceCmp t 4 23 rfl (fun back => blockCmp p 23 4 18 13 rfl rfl back u27 v22)
  let u79 := forceCmp t 8 13 rfl (fun back => blockCmp p 4 18 13 8 rfl rfl u27 v22 back)
  let u52 := forceCmp t 8 23 rfl (fun back => blockCmp p 4 23 8 13 rfl rfl u57 back u79)
  let v86 := forceCmp t 28 14 rfl (fun back => blockCmp p 14 28 8 23 rfl rfl back v83 u52)
  let v85 := forceCmp t 14 9 rfl (fun back => c84 r t p back u28 v35)
  let u26 := forceCmp t 14 18 rfl (fun back => blockCmp p 3 18 14 9 rfl rfl u23 back v85)
  let u88 := forceCmp t 14 29 rfl (fun back => blockCmp p 29 14 18 13 rfl rfl back u26 v22)
  let v25 := forceCmp t 14 4 rfl (fun back => blockCmp p 4 14 29 5 rfl rfl back u88 v65)
  exact blockCmp p 28 14 4 23 rfl rfl v86 v25 u57

private theorem c122 (r : ℕ → ℕ) (t : Distinct r) (p : Blocked r) (u23 : r 3 < r 18) (_u88 : r 14 < r 29) (u30 : r 18 < r 19) (_v85 : r 14 < r 9) : False := by
  let u51 := forceCmp t 3 22 rfl (fun back => blockCmp p 22 3 18 19 rfl rfl back u23 u30)
  let u5 := forceCmp t 0 19 rfl (fun back => blockCmp p 3 18 19 0 rfl rfl u23 u30 back)
  let u65 := forceCmp t 5 29 rfl (fun back => c121 r t p back u5 u30)
  let u53 := forceCmp t 3 23 rfl (fun back => blockCmp p 23 3 18 19 rfl rfl back u23 u30)
  let u4 := forceCmp t 10 19 rfl (fun back => blockCmp p 3 18 19 10 rfl rfl u23 u30 back)
  let v89 := forceCmp t 29 9 rfl (fun back => c87 r t p u53 u4 back)
  let u55 := forceCmp t 4 9 rfl (fun back => blockCmp p 5 29 9 4 rfl rfl u65 v89 back)
  let u27 := forceCmp t 4 18 rfl (fun back => blockCmp p 3 18 4 9 rfl rfl u23 back u55)
  let v56 := forceCmp t 23 9 rfl (fun back => blockCmp p 5 29 9 23 rfl rfl u65 v89 back)
  let u19 := forceCmp t 3 13 rfl (fun back => blockCmp p 13 3 23 9 rfl rfl back u53 v56)
  let u90 := forceCmp t 28 29 rfl (fun back => c59 r t p back)
  let v87 := forceCmp t 28 9 rfl (fun back => cycleBad back u90 v89)
  let v82 := forceCmp t 28 13 rfl (fun back => blockCmp p 3 13 28 9 rfl rfl u19 back v87)
  let v22 := forceCmp t 18 13 rfl (fun back => blockCmp p 28 13 18 19 rfl rfl v82 back u30)
  let u59 := forceCmp t 4 24 rfl (fun back => blockCmp p 24 4 18 13 rfl rfl back u27 v22)
  let v31 := forceCmp t 5 0 rfl (fun back => blockCmp p 0 5 29 9 rfl rfl back u65 v89)
  let u63 := forceCmp t 5 25 rfl (fun back => blockCmp p 25 5 0 19 rfl rfl back v31 u5)
  let u34 := forceCmp t 5 24 rfl (fun back => blockCmp p 4 24 5 25 rfl rfl u59 back u63)
  let u64 := forceCmp t 10 29 rfl (fun back => blockCmp p 28 29 10 19 rfl rfl u90 back u4)
  let v1 := forceCmp t 10 0 rfl (fun back => blockCmp p 0 10 29 9 rfl rfl back u64 v89)
  let v58 := forceCmp t 24 9 rfl (fun back => blockCmp p 10 29 9 24 rfl rfl u64 v89 back)
  let v35 := forceCmp t 24 0 rfl (fun back => blockCmp p 10 0 24 9 rfl rfl v1 back v58)
  let v60 := forceCmp t 24 23 rfl (fun back => blockCmp p 3 23 24 0 rfl rfl u53 back v35)
  let u54 := forceCmp t 22 23 rfl (fun back => blockCmp p 5 24 23 22 rfl rfl u34 v60 back)
  let v46 := forceCmp t 22 7 rfl (fun back => blockCmp p 7 22 23 9 rfl rfl back u54 v56)
  let u49 := forceCmp t 3 8 rfl (fun back => blockCmp p 8 3 18 19 rfl rfl back u23 u30)
  let u29 := forceCmp t 4 19 rfl (fun back => blockCmp p 5 0 19 4 rfl rfl v31 u5 back)
  let u57 := forceCmp t 4 23 rfl (fun back => blockCmp p 3 23 4 19 rfl rfl u53 back u29)
  let u79 := forceCmp t 8 13 rfl (fun back => blockCmp p 4 18 13 8 rfl rfl u27 v22 back)
  let u52 := forceCmp t 8 23 rfl (fun back => blockCmp p 4 23 8 13 rfl rfl u57 back u79)
  let u81 := forceCmp t 8 27 rfl (fun back => blockCmp p 27 8 23 9 rfl rfl back u52 v56)
  let u77 := forceCmp t 7 27 rfl (fun back => blockCmp p 3 8 27 7 rfl rfl u49 u81 back)
  exact blockCmp p 3 22 7 27 rfl rfl u51 v46 u77

private theorem c123 (r : ℕ → ℕ) (t : Distinct r) (p : Blocked r) (u5 : r 0 < r 19) (u30 : r 18 < r 19) : False := by
  let u90 := forceCmp t 28 29 rfl (fun back => c59 r t p back)
  let u4 := forceCmp t 10 19 rfl (fun back => c119 r t p back u30)
  let u64 := forceCmp t 10 29 rfl (fun back => blockCmp p 28 29 10 19 rfl rfl u90 back u4)
  let v89 := forceCmp t 29 9 rfl (fun back => c116 r t p back)
  let v1 := forceCmp t 10 0 rfl (fun back => blockCmp p 0 10 29 9 rfl rfl back u64 v89)
  let v58 := forceCmp t 24 9 rfl (fun back => blockCmp p 10 29 9 24 rfl rfl u64 v89 back)
  let v35 := forceCmp t 24 0 rfl (fun back => blockCmp p 10 0 24 9 rfl rfl v1 back v58)
  let v60 := forceCmp t 24 23 rfl (fun back => blockCmp p 23 24 0 19 rfl rfl back v35 u5)
  let u65 := forceCmp t 5 29 rfl (fun back => c121 r t p back u5 u30)
  let v31 := forceCmp t 5 0 rfl (fun back => blockCmp p 0 5 29 9 rfl rfl back u65 v89)
  let u28 := forceCmp t 14 19 rfl (fun back => blockCmp p 5 0 19 14 rfl rfl v31 u5 back)
  let u88 := forceCmp t 14 29 rfl (fun back => blockCmp p 5 29 14 19 rfl rfl u65 back u28)
  let v85 := forceCmp t 14 9 rfl (fun back => blockCmp p 24 9 14 19 rfl rfl v58 back u28)
  let v23 := forceCmp t 18 3 rfl (fun back => c122 r t p back u88 u30 v85)
  let v56 := forceCmp t 23 9 rfl (fun back => blockCmp p 5 29 9 23 rfl rfl u65 v89 back)
  let v53 := forceCmp t 23 3 rfl (fun back => blockCmp p 18 3 23 9 rfl rfl v23 back v56)
  let v34 := forceCmp t 24 5 rfl (fun back => blockCmp p 5 24 23 3 rfl rfl back v60 v53)
  let u63 := forceCmp t 5 25 rfl (fun back => blockCmp p 25 5 0 19 rfl rfl back v31 u5)
  let v72 := forceCmp t 26 25 rfl (fun back => blockCmp p 24 5 25 26 rfl rfl v34 u63 back)
  let v66 := forceCmp t 29 25 rfl (fun back => blockCmp p 26 25 29 9 rfl rfl v72 back v89)
  let v82 := forceCmp t 28 13 rfl (fun back => blockCmp p 13 28 29 25 rfl rfl back u90 v66)
  let v19 := forceCmp t 13 3 rfl (fun back => blockCmp p 24 23 3 13 rfl rfl v60 v53 back)
  let v86 := forceCmp t 28 14 rfl (fun back => blockCmp p 14 28 13 3 rfl rfl back v82 v19)
  let u26 := forceCmp t 14 18 rfl (fun back => blockCmp p 18 14 29 25 rfl rfl back u88 v66)
  exact blockCmp p 28 14 18 3 rfl rfl v86 u26 v23

private theorem c124 (r : ℕ → ℕ) (t : Distinct r) (p : Blocked r) (u30 : r 18 < r 19) : False := by
  let v5 := forceCmp t 19 0 rfl (fun back => c123 r t p back u30)
  let v35 := forceCmp t 24 0 rfl (fun back => blockCmp p 18 19 0 24 rfl rfl u30 v5 back)
  let u4 := forceCmp t 10 19 rfl (fun back => c119 r t p back u30)
  let v23 := forceCmp t 18 3 rfl (fun back => blockCmp p 3 18 19 0 rfl rfl back u30 v5)
  let u90 := forceCmp t 28 29 rfl (fun back => c59 r t p back)
  let v1 := forceCmp t 10 0 rfl (fun back => cycleBad back u4 v5)
  let u64 := forceCmp t 10 29 rfl (fun back => blockCmp p 28 29 10 0 rfl rfl u90 back v1)
  let v89 := forceCmp t 29 9 rfl (fun back => c116 r t p back)
  let v56 := forceCmp t 23 9 rfl (fun back => blockCmp p 10 29 9 23 rfl rfl u64 v89 back)
  let v53 := forceCmp t 23 3 rfl (fun back => blockCmp p 18 3 23 9 rfl rfl v23 back v56)
  let v31 := forceCmp t 5 0 rfl (fun back => blockCmp p 18 19 0 5 rfl rfl u30 v5 back)
  let u65 := forceCmp t 5 29 rfl (fun back => blockCmp p 28 29 5 0 rfl rfl u90 back v31)
  let u28 := forceCmp t 14 19 rfl (fun back => c89 r t p back v35 u4 v53 u65)
  let u86 := forceCmp t 14 28 rfl (fun back => blockCmp p 28 14 19 0 rfl rfl back u28 v5)
  let v22 := forceCmp t 18 13 rfl (fun back => blockCmp p 13 18 19 0 rfl rfl back u30 v5)
  let v87 := forceCmp t 28 9 rfl (fun back => cycleBad back u90 v89)
  let v82 := forceCmp t 28 13 rfl (fun back => blockCmp p 18 13 28 9 rfl rfl v22 back v87)
  let u55 := forceCmp t 4 9 rfl (fun back => c35 r t p back u4 v89)
  let u29 := forceCmp t 4 19 rfl (fun back => blockCmp p 10 19 4 9 rfl rfl u4 back u55)
  let u57 := forceCmp t 4 23 rfl (fun back => blockCmp p 23 4 19 0 rfl rfl back u29 v5)
  let v19 := forceCmp t 13 3 rfl (fun back => blockCmp p 4 23 3 13 rfl rfl u57 v53 back)
  exact blockCmp p 14 28 13 3 rfl rfl u86 v82 v19

private theorem c125 (r : ℕ → ℕ) (t : Distinct r) (p : Blocked r) (v35 : r 24 < r 0) (v23 : r 18 < r 3) : False := by
  let u90 := forceCmp t 28 29 rfl (fun back => c59 r t p back)
  let v30 := forceCmp t 19 18 rfl (fun back => c124 r t p back)
  let v4 := forceCmp t 19 10 rfl (fun back => blockCmp p 10 19 18 3 rfl rfl back v30 v23)
  let v89 := forceCmp t 29 9 rfl (fun back => c116 r t p back)
  let v64 := forceCmp t 29 10 rfl (fun back => blockCmp p 19 10 29 9 rfl rfl v4 back v89)
  let v83 := forceCmp t 28 8 rfl (fun back => blockCmp p 8 28 29 10 rfl rfl back u90 v64)
  let u1 := forceCmp t 0 10 rfl (fun back => blockCmp p 28 29 10 0 rfl rfl u90 v64 back)
  let v60 := forceCmp t 24 23 rfl (fun back => blockCmp p 23 24 0 10 rfl rfl back v35 u1)
  let v82 := forceCmp t 28 13 rfl (fun back => blockCmp p 13 28 29 10 rfl rfl back u90 v64)
  let v59 := forceCmp t 24 4 rfl (fun back => blockCmp p 4 24 0 10 rfl rfl back v35 u1)
  let v27 := forceCmp t 18 4 rfl (fun back => blockCmp p 24 4 18 3 rfl rfl v59 back v23)
  let v22 := forceCmp t 18 13 rfl (fun back => blockCmp p 28 13 18 4 rfl rfl v82 back v27)
  let u79 := forceCmp t 8 13 rfl (fun back => blockCmp p 19 18 13 8 rfl rfl v30 v22 back)
  let u52 := forceCmp t 8 23 rfl (fun back => blockCmp p 24 23 8 13 rfl rfl v60 back u79)
  let v29 := forceCmp t 19 4 rfl (fun back => blockCmp p 24 4 19 10 rfl rfl v59 back v4)
  let v53 := forceCmp t 23 3 rfl (fun back => blockCmp p 19 18 3 23 rfl rfl v30 v23 back)
  let v57 := forceCmp t 23 4 rfl (fun back => blockCmp p 19 4 23 3 rfl rfl v29 back v53)
  exact blockCmp p 28 8 23 4 rfl rfl v83 u52 v57

private theorem c126 (r : ℕ → ℕ) (t : Distinct r) (p : Blocked r) (v23 : r 18 < r 3) : False := by
  let v30 := forceCmp t 19 18 rfl (fun back => c124 r t p back)
  let v5 := forceCmp t 19 0 rfl (fun back => blockCmp p 0 19 18 3 rfl rfl back v30 v23)
  let v6 := forceCmp t 19 15 rfl (fun back => blockCmp p 15 19 18 3 rfl rfl back v30 v23)
  let u90 := forceCmp t 28 29 rfl (fun back => c59 r t p back)
  let v89 := forceCmp t 29 9 rfl (fun back => c116 r t p back)
  let u35 := forceCmp t 0 24 rfl (fun back => c125 r t p back v23)
  let u58 := forceCmp t 9 24 rfl (fun back => blockCmp p 19 0 24 9 rfl rfl v5 u35 back)
  let v66 := forceCmp t 29 25 rfl (fun back => blockCmp p 25 29 9 24 rfl rfl back v89 u58)
  let u68 := forceCmp t 11 25 rfl (fun back => blockCmp p 28 29 25 11 rfl rfl u90 v66 back)
  let u8 := forceCmp t 11 15 rfl (fun back => blockCmp p 19 15 11 25 rfl rfl v6 back u68)
  let v4 := forceCmp t 19 10 rfl (fun back => blockCmp p 10 19 18 3 rfl rfl back v30 v23)
  let v64 := forceCmp t 29 10 rfl (fun back => blockCmp p 19 10 29 9 rfl rfl v4 back v89)
  let v2 := forceCmp t 15 10 rfl (fun back => blockCmp p 28 29 10 15 rfl rfl u90 v64 back)
  let v67 := forceCmp t 11 6 rfl (fun back => blockCmp p 6 11 15 10 rfl rfl back u8 v2)
  let u36 := forceCmp t 20 24 rfl (fun back => blockCmp p 29 9 24 20 rfl rfl v89 u58 back)
  let v38 := forceCmp t 20 6 rfl (fun back => blockCmp p 11 6 20 24 rfl rfl v67 back u36)
  let v33 := forceCmp t 20 0 rfl (fun back => blockCmp p 19 0 20 6 rfl rfl v5 back v38)
  let u1 := forceCmp t 0 10 rfl (fun back => blockCmp p 28 29 10 0 rfl rfl u90 v64 back)
  let u69 := forceCmp t 6 25 rfl (fun back => blockCmp p 28 29 25 6 rfl rfl u90 v66 back)
  let u62 := forceCmp t 10 25 rfl (fun back => blockCmp p 20 6 25 10 rfl rfl v38 u69 back)
  exact blockCmp p 20 0 10 25 rfl rfl v33 u1 u62

private theorem c127 (r : ℕ → ℕ) (t : Distinct r) (p : Blocked r) (v5 : r 19 < r 0) (u35 : r 0 < r 24) : False := by
  let u90 := forceCmp t 28 29 rfl (fun back => c59 r t p back)
  let v30 := forceCmp t 19 18 rfl (fun back => blockCmp p 18 19 0 24 rfl rfl back v5 u35)
  let u58 := forceCmp t 9 24 rfl (fun back => blockCmp p 19 0 24 9 rfl rfl v5 u35 back)
  let v89 := forceCmp t 29 9 rfl (fun back => c114 r t p v30 v5 back u58)
  let v87 := forceCmp t 28 9 rfl (fun back => cycleBad back u90 v89)
  let u34 := forceCmp t 5 24 rfl (fun back => blockCmp p 28 9 24 5 rfl rfl v87 u58 back)
  let u65 := forceCmp t 5 29 rfl (fun back => blockCmp p 28 29 5 24 rfl rfl u90 back u34)
  let v28 := forceCmp t 19 14 rfl (fun back => blockCmp p 14 19 0 24 rfl rfl back v5 u35)
  let u85 := forceCmp t 9 14 rfl (fun back => blockCmp p 19 14 9 24 rfl rfl v28 back u58)
  let u23 := forceCmp t 3 18 rfl (fun back => c126 r t p back)
  let u53 := forceCmp t 3 23 rfl (fun back => c81 r t p back u85 u23)
  let u56 := forceCmp t 9 23 rfl (fun back => blockCmp p 3 23 9 14 rfl rfl u53 back u85)
  exact blockCmp p 5 29 9 23 rfl rfl u65 v89 u56

private theorem c128 (r : ℕ → ℕ) (t : Distinct r) (p : Blocked r) (u35 : r 0 < r 24) : False := by
  let u90 := forceCmp t 28 29 rfl (fun back => c59 r t p back)
  let u5 := forceCmp t 0 19 rfl (fun back => c127 r t p back u35)
  let v30 := forceCmp t 19 18 rfl (fun back => c124 r t p back)
  let u31 := forceCmp t 0 5 rfl (fun back => blockCmp p 5 0 19 18 rfl rfl back u5 v30)
  let v89 := forceCmp t 29 9 rfl (fun back => c116 r t p back)
  let v65 := forceCmp t 29 5 rfl (fun back => blockCmp p 0 5 29 9 rfl rfl u31 back v89)
  let v82 := forceCmp t 28 13 rfl (fun back => blockCmp p 13 28 29 5 rfl rfl back u90 v65)
  let u22 := forceCmp t 13 18 rfl (fun back => blockCmp p 0 19 18 13 rfl rfl u5 v30 back)
  let u27 := forceCmp t 4 18 rfl (fun back => blockCmp p 28 13 18 4 rfl rfl v82 u22 back)
  let u59 := forceCmp t 4 24 rfl (fun back => blockCmp p 0 24 4 18 rfl rfl u35 back u27)
  let v34 := forceCmp t 24 5 rfl (fun back => blockCmp p 28 29 5 24 rfl rfl u90 v65 back)
  let u29 := forceCmp t 4 19 rfl (fun back => blockCmp p 19 4 24 5 rfl rfl back u59 v34)
  let v61 := forceCmp t 10 5 rfl (fun back => blockCmp p 4 24 5 10 rfl rfl u59 v34 back)
  let u4 := forceCmp t 10 19 rfl (fun back => blockCmp p 4 19 10 5 rfl rfl u29 back v61)
  let u64 := forceCmp t 10 29 rfl (fun back => blockCmp p 28 29 10 19 rfl rfl u90 back u4)
  let v1 := forceCmp t 10 0 rfl (fun back => blockCmp p 0 10 29 9 rfl rfl back u64 v89)
  let v87 := forceCmp t 28 9 rfl (fun back => cycleBad back u90 v89)
  let v58 := forceCmp t 24 9 rfl (fun back => blockCmp p 28 9 24 5 rfl rfl v87 back v34)
  exact blockCmp p 10 0 24 9 rfl rfl v1 u35 v58

private theorem c129 (r : ℕ → ℕ) (t : Distinct r) (p : Blocked r) (v66 : r 29 < r 25) (v2 : r 15 < r 10) (v32 : r 20 < r 5) (v63 : r 25 < r 5) (v62 : r 25 < r 10) : False := by
  let u90 := forceCmp t 28 29 rfl (fun back => c59 r t p back)
  let u68 := forceCmp t 11 25 rfl (fun back => blockCmp p 28 29 25 11 rfl rfl u90 v66 back)
  let u8 := forceCmp t 11 15 rfl (fun back => blockCmp p 15 11 25 5 rfl rfl back u68 v63)
  let u69 := forceCmp t 6 25 rfl (fun back => blockCmp p 28 29 25 6 rfl rfl u90 v66 back)
  let u38 := forceCmp t 6 20 rfl (fun back => blockCmp p 20 6 25 10 rfl rfl back u69 v62)
  let v61 := forceCmp t 10 5 rfl (fun back => blockCmp p 6 20 5 10 rfl rfl u38 v32 back)
  exact blockCmp p 11 15 10 5 rfl rfl u8 v2 v61

private theorem c130 (r : ℕ → ℕ) (t : Distinct r) (p : Blocked r) (v64 : r 29 < r 10) (v88 : r 29 < r 14) (v32 : r 20 < r 5) (v63 : r 25 < r 5) : False := by
  let u23 := forceCmp t 3 18 rfl (fun back => c126 r t p back)
  let u90 := forceCmp t 28 29 rfl (fun back => c59 r t p back)
  let v2 := forceCmp t 15 10 rfl (fun back => blockCmp p 28 29 10 15 rfl rfl u90 v64 back)
  let v35 := forceCmp t 24 0 rfl (fun back => c128 r t p back)
  let u1 := forceCmp t 0 10 rfl (fun back => blockCmp p 28 29 10 0 rfl rfl u90 v64 back)
  let v62 := forceCmp t 25 10 rfl (fun back => blockCmp p 24 0 10 25 rfl rfl v35 u1 back)
  let u66 := forceCmp t 25 29 rfl (fun back => c129 r t p back v2 v32 v63 v62)
  let v26 := forceCmp t 18 14 rfl (fun back => blockCmp p 25 29 14 18 rfl rfl u66 v88 back)
  let v60 := forceCmp t 24 23 rfl (fun back => blockCmp p 23 24 0 10 rfl rfl back v35 u1)
  let u53 := forceCmp t 3 23 rfl (fun back => blockCmp p 24 23 3 18 rfl rfl v60 back u23)
  let v89 := forceCmp t 29 9 rfl (fun back => c116 r t p back)
  let v56 := forceCmp t 23 9 rfl (fun back => blockCmp p 25 29 9 23 rfl rfl u66 v89 back)
  let v85 := forceCmp t 14 9 rfl (fun back => blockCmp p 3 23 9 14 rfl rfl u53 v56 back)
  exact blockCmp p 3 18 14 9 rfl rfl u23 v26 v85

private theorem c131 (r : ℕ → ℕ) (t : Distinct r) (p : Blocked r) (v65 : r 29 < r 5) : False := by
  let v35 := forceCmp t 24 0 rfl (fun back => c128 r t p back)
  let v30 := forceCmp t 19 18 rfl (fun back => c124 r t p back)
  let v5 := forceCmp t 19 0 rfl (fun back => blockCmp p 24 0 19 18 rfl rfl v35 back v30)
  let v88 := forceCmp t 29 14 rfl (fun back => c32 r t p v65 v5 back)
  let u90 := forceCmp t 28 29 rfl (fun back => c59 r t p back)
  let v32 := forceCmp t 20 5 rfl (fun back => blockCmp p 28 29 5 20 rfl rfl u90 v65 back)
  let u31 := forceCmp t 0 5 rfl (fun back => blockCmp p 28 29 5 0 rfl rfl u90 v65 back)
  let v63 := forceCmp t 25 5 rfl (fun back => blockCmp p 19 0 5 25 rfl rfl v5 u31 back)
  let u64 := forceCmp t 10 29 rfl (fun back => c130 r t p back v88 v32 v63)
  let v89 := forceCmp t 29 9 rfl (fun back => c116 r t p back)
  let u4 := forceCmp t 10 19 rfl (fun back => blockCmp p 19 10 29 9 rfl rfl back u64 v89)
  let v29 := forceCmp t 19 4 rfl (fun back => blockCmp p 4 19 0 5 rfl rfl back v5 u31)
  let u55 := forceCmp t 4 9 rfl (fun back => blockCmp p 10 29 9 4 rfl rfl u64 v89 back)
  exact blockCmp p 10 19 4 9 rfl rfl u4 v29 u55

private theorem c132 (r : ℕ → ℕ) (t : Distinct r) (p : Blocked r) (u64 : r 10 < r 29) : False := by
  let v89 := forceCmp t 29 9 rfl (fun back => c116 r t p back)
  let u2 := forceCmp t 10 15 rfl (fun back => blockCmp p 15 10 29 9 rfl rfl back u64 v89)
  let u4 := forceCmp t 10 19 rfl (fun back => blockCmp p 19 10 29 9 rfl rfl back u64 v89)
  let v30 := forceCmp t 19 18 rfl (fun back => c124 r t p back)
  let v61 := forceCmp t 10 5 rfl (fun back => blockCmp p 5 10 19 18 rfl rfl back u4 v30)
  let v58 := forceCmp t 24 9 rfl (fun back => blockCmp p 10 29 9 24 rfl rfl u64 v89 back)
  let v34 := forceCmp t 24 5 rfl (fun back => blockCmp p 10 5 24 9 rfl rfl v61 back v58)
  let u65 := forceCmp t 5 29 rfl (fun back => c131 r t p back)
  let v59 := forceCmp t 24 4 rfl (fun back => blockCmp p 4 24 5 29 rfl rfl back v34 u65)
  let u55 := forceCmp t 4 9 rfl (fun back => blockCmp p 10 29 9 4 rfl rfl u64 v89 back)
  let u29 := forceCmp t 4 19 rfl (fun back => blockCmp p 10 19 4 9 rfl rfl u4 back u55)
  let u6 := forceCmp t 15 19 rfl (fun back => blockCmp p 24 4 19 15 rfl rfl v59 u29 back)
  let v9 := forceCmp t 15 1 rfl (fun back => blockCmp p 1 15 19 18 rfl rfl back u6 v30)
  let u32 := forceCmp t 5 20 rfl (fun back => blockCmp p 20 5 29 9 rfl rfl back u65 v89)
  let u39 := forceCmp t 1 20 rfl (fun back => blockCmp p 10 5 20 1 rfl rfl v61 u32 back)
  exact blockCmp p 10 15 1 20 rfl rfl u2 v9 u39

private theorem c133 (r : ℕ → ℕ) (t : Distinct r) (p : Blocked r) (u63 : r 5 < r 25) : False := by
  let v35 := forceCmp t 24 0 rfl (fun back => c128 r t p back)
  let v30 := forceCmp t 19 18 rfl (fun back => c124 r t p back)
  let v5 := forceCmp t 19 0 rfl (fun back => blockCmp p 24 0 19 18 rfl rfl v35 back v30)
  let u90 := forceCmp t 28 29 rfl (fun back => c59 r t p back)
  let v64 := forceCmp t 29 10 rfl (fun back => c132 r t p back)
  let u1 := forceCmp t 0 10 rfl (fun back => blockCmp p 28 29 10 0 rfl rfl u90 v64 back)
  let v59 := forceCmp t 24 4 rfl (fun back => blockCmp p 4 24 0 10 rfl rfl back v35 u1)
  let u23 := forceCmp t 3 18 rfl (fun back => c126 r t p back)
  let u65 := forceCmp t 5 29 rfl (fun back => c131 r t p back)
  let v89 := forceCmp t 29 9 rfl (fun back => c116 r t p back)
  let u55 := forceCmp t 4 9 rfl (fun back => blockCmp p 5 29 9 4 rfl rfl u65 v89 back)
  let u27 := forceCmp t 4 18 rfl (fun back => blockCmp p 3 18 4 9 rfl rfl u23 back u55)
  let v36 := forceCmp t 24 20 rfl (fun back => blockCmp p 20 24 4 18 rfl rfl back v59 u27)
  let v34 := forceCmp t 24 5 rfl (fun back => blockCmp p 5 24 4 18 rfl rfl back v59 u27)
  let u69 := forceCmp t 6 25 rfl (fun back => blockCmp p 24 5 25 6 rfl rfl v34 u63 back)
  let u38 := forceCmp t 6 20 rfl (fun back => blockCmp p 24 20 6 25 rfl rfl v36 back u69)
  let u33 := forceCmp t 0 20 rfl (fun back => blockCmp p 6 20 0 10 rfl rfl u38 back u1)
  let v28 := forceCmp t 19 14 rfl (fun back => blockCmp p 14 19 0 20 rfl rfl back v5 u33)
  let u88 := forceCmp t 14 29 rfl (fun back => blockCmp p 24 5 29 14 rfl rfl v34 u65 back)
  let v72 := forceCmp t 26 25 rfl (fun back => blockCmp p 24 5 25 26 rfl rfl v34 u63 back)
  let v66 := forceCmp t 29 25 rfl (fun back => blockCmp p 26 25 29 9 rfl rfl v72 back v89)
  exact blockCmp p 19 14 29 25 rfl rfl v28 u88 v66

private theorem c134 (r : ℕ → ℕ) (t : Distinct r) (p : Blocked r)  : False := by
  let v63 := forceCmp t 25 5 rfl (fun back => c133 r t p back)
  let u65 := forceCmp t 5 29 rfl (fun back => c131 r t p back)
  let v89 := forceCmp t 29 9 rfl (fun back => c116 r t p back)
  let v31 := forceCmp t 5 0 rfl (fun back => blockCmp p 0 5 29 9 rfl rfl back u65 v89)
  let u72 := forceCmp t 25 26 rfl (fun back => blockCmp p 26 25 5 0 rfl rfl back v63 v31)
  let v35 := forceCmp t 24 0 rfl (fun back => c128 r t p back)
  let u90 := forceCmp t 28 29 rfl (fun back => c59 r t p back)
  let v64 := forceCmp t 29 10 rfl (fun back => c132 r t p back)
  let u1 := forceCmp t 0 10 rfl (fun back => blockCmp p 28 29 10 0 rfl rfl u90 v64 back)
  let v59 := forceCmp t 24 4 rfl (fun back => blockCmp p 4 24 0 10 rfl rfl back v35 u1)
  let u61 := forceCmp t 5 10 rfl (fun back => cycleBad u65 v64 back)
  let v30 := forceCmp t 19 18 rfl (fun back => c124 r t p back)
  let v4 := forceCmp t 19 10 rfl (fun back => blockCmp p 5 10 19 18 rfl rfl u61 back v30)
  let v29 := forceCmp t 19 4 rfl (fun back => blockCmp p 24 4 19 10 rfl rfl v59 back v4)
  let u55 := forceCmp t 4 9 rfl (fun back => blockCmp p 5 29 9 4 rfl rfl u65 v89 back)
  let v6 := forceCmp t 19 15 rfl (fun back => blockCmp p 15 19 4 9 rfl rfl back v29 u55)
  let v3 := forceCmp t 15 0 rfl (fun back => blockCmp p 25 5 0 15 rfl rfl v63 v31 back)
  let u32 := forceCmp t 5 20 rfl (fun back => blockCmp p 20 5 29 9 rfl rfl back u65 v89)
  let u39 := forceCmp t 1 20 rfl (fun back => blockCmp p 25 5 20 1 rfl rfl v63 u32 back)
  let u33 := forceCmp t 0 20 rfl (fun back => blockCmp p 1 20 0 10 rfl rfl u39 back u1)
  let u12 := forceCmp t 15 16 rfl (fun back => blockCmp p 16 15 0 20 rfl rfl back v3 u33)
  let u14 := forceCmp t 12 16 rfl (fun back => blockCmp p 19 15 16 12 rfl rfl v6 u12 back)
  let u74 := forceCmp t 12 26 rfl (fun back => blockCmp p 25 26 12 16 rfl rfl u72 back u14)
  let v69 := forceCmp t 25 6 rfl (fun back => blockCmp p 6 25 5 0 rfl rfl back v63 v31)
  let u9 := forceCmp t 1 15 rfl (fun back => blockCmp p 19 15 1 20 rfl rfl v6 back u39)
  let u37 := forceCmp t 1 6 rfl (fun back => blockCmp p 25 6 1 15 rfl rfl v69 back u9)
  let v84 := forceCmp t 28 27 rfl (fun back => blockCmp p 27 28 29 10 rfl rfl back u90 v64)
  let v68 := forceCmp t 25 11 rfl (fun back => blockCmp p 11 25 5 0 rfl rfl back v63 v31)
  let v8 := forceCmp t 15 11 rfl (fun back => blockCmp p 25 11 15 0 rfl rfl v68 back v3)
  let v70 := forceCmp t 26 11 rfl (fun back => blockCmp p 19 15 11 26 rfl rfl v6 v8 back)
  let u78 := forceCmp t 26 27 rfl (fun back => blockCmp p 28 27 26 11 rfl rfl v84 back v70)
  let v71 := forceCmp t 26 6 rfl (fun back => blockCmp p 1 6 26 27 rfl rfl u37 back u78)
  let u38 := forceCmp t 6 20 rfl (fun back => blockCmp p 15 0 20 6 rfl rfl v3 u33 back)
  exact blockCmp p 12 26 6 20 rfl rfl u74 v71 u38


/-- Every permutation of the Cartesian product edges has an increasing four-edge simple path. -/
theorem lower_four (L : List ((ℕ × ℕ) × (ℕ × ℕ))) (h : L.Perm (rows ++ cols)) :
    pathFrom L [] 4 := by
  apply Classical.byContradiction
  intro ha
  obtain ⟨t,p⟩ := rank_facts L h ha
  exact c134 _ t p

/-- The interleaving is optimal even among completely unrestricted edge orders of C₃ □ C₅. -/
theorem product_exact : optimal shuffled 4 := by
  refine ⟨improved_length, ?_⟩
  intro L perm
  exact lower_four L (perm.trans shuffle_ok.1)

#print axioms D30X6.lower_four
#print axioms D30X6.product_exact
end D30X6
