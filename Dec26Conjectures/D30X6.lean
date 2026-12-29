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
