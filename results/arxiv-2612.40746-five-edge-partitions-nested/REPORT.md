# Splitting 3-edge-connected graphs into connected pieces of five edges

**Status: partial result, checked in Lean and audited separately.** It covers many graphs with nested 3-edge cuts. It does **not** settle part
size 5 for all 3-edge-connected graphs, and it says nothing about other part sizes.

## The question
An *s-partition* of a graph divides its edges into connected pieces with exactly s edges each; one last piece may have between 1 and s edges.
Jünger, Reinelt and Pulleyblank (J. Graph Theory 9 (1985) 539-549) proved: 3-edge-connected graphs have a 4-partition, and 4-edge-connected graphs
have an s-partition for every s. Conjecture 1.1 of Barát, Blázsik, Máčajová and Mazák (arXiv:2612.40746, attributed to those three authors through
Catlin's survey) says every 3-edge-connected graph has an s-partition for every s. It is already **false for large s**: others disproved it first for every s >= 53868 (`1337isnot1337/solved-conjectures`, 27 December 2026), and [another result in this repository](../arxiv-2612.40746-partition-counterexamples/REPORT.md) extends that to every s >= 46. As far as we know, 5 <= s <= 45 is still open. This note is about s = 5.

## What is proved (finite simple graphs)
Call a set K of vertices *hard* if it has at least two vertices, exactly three edges leave it, and the number of edges inside K leaves remainder
1, 2 or 3 when divided by 5.

1. `five_partition_of_no_five_hard` (main theorem). A 3-edge-connected graph without five pairwise disjoint hard sets has a 5-partition.
2. `five_partition_of_easy_three_cuts`. A 3-edge-connected graph has a 5-partition if, for every 3-edge cut with at least two vertices on both sides,
   the number of edges inside each side is 0 or 4 modulo 5. Any number of such cuts, nested in any way, is allowed.
3. `three_edge_connected_has_five_partition`. A 3-edge-connected graph has a 5-partition if it does not have five pairwise disjoint sets, each with at
   least two vertices and exactly three leaving edges.
4. `five_partition_of_cubic_easy_three_cuts`. Theorem 2 for cubic graphs: the condition becomes "each side has 1 or 7 vertices modulo 10".

The file also reproves the two theorems of our earlier file `NightN04a.lean` (every 3-edge cut isolates one vertex; cyclically 4-edge-connected
cubic graphs). This work extends that one. Theorem 3 is strictly stronger than the first of these: a cube with any four vertices replaced by triangles
is covered now and was not before.

Theorem 2 really has no depth limit. Start with a cube and repeatedly replace a vertex of the newest block by the 12-vertex Möbius ladder with one
vertex removed (11 vertices, 15 inner edges). Every nontrivial 3-edge cut then has 0 or 4 inner edges modulo 5 on each side, and the depth grows by one
each time. (This is a hand argument; the computer check went to depth 7.)

In plain words: a network that needs at least three cuts to fall apart can be divided into connected pieces of five links, with at most one smaller
piece, provided it does not contain five separate "awkward" parts hanging on just three links each.

## What is not proved
- 3-edge-connected graphs with five or more pairwise disjoint hard sets.
- Part sizes other than 5, and graphs with parallel edges.
- No counterexample was found either.

## Idea of the proof
Remove vertices one at a time and record, for each connected set C with one reserved boundary edge, which choices of the other boundary edges can be
completed inside C. The earlier proof kept the invariant "not covered by three nested conditions modulo 5". New here:
- a side of a 3-edge cut with 0 or 4 inner edges modulo 5 behaves at least as well as a single vertex of degree 3, so such cuts can be nested freely;
- a set containing one, two or three disjoint hard sets satisfies a weaker invariant: not covered by two conditions, not covered by one, or just
  nonempty. The argument breaks when four disjoint hard sets avoid the starting vertex;
- 3-edge cuts of a 3-edge-connected graph do not cross, so the starting vertex can be placed inside a smallest hard set. That gives "five".

## Verification
- `Dec26Conjectures/PmD5.lean`, Lean 4.37.0-rc1 with Mathlib, SHA-256 `18163a12063e461c4b9b8fb7d699b1d2227de9c72604d5ccf17bab8cd8f0e2ea`.
- Exit code 0, no warnings. Axioms: `propext`, `Classical.choice`, `Quot.sound`. No `sorry`, `native_decide`,
  `set_option` or added axioms. The compiled file was replayed with `leanchecker`, exit code 0.
- `Restate.lean` states the main theorem without the file's own definitions: 3-edge-connected means that every proper nonempty vertex set has at least
  three leaving edges, and inner edges are the edges of the induced subgraph. Lean derives this version from the file, with the same axioms.
- Author's Python check: 5286 random cubic samples satisfying theorem 1 (repeats possible), up to 30 vertices, all with a checked 5-partition.
- Auditor's separate Python check, sharing no code. It lists all vertex subsets directly and also covers non-cubic graphs. 30,682 different labelled
  graphs satisfying theorem 1, with 0 to 4 disjoint hard sets (27,380 of them not cubic), all have a checked 5-partition. 822 of these satisfy theorem 2
  and have nontrivial 3-edge cuts. The nested family above was checked for depth 1 to 7 (18 to 78 vertices).
- Controls: two different solvers agree on 250 small random graphs in the audit (243 with, 7 without a 5-partition) and on 300 in the author's
  check (4 without). A spider and two disjoint edges correctly have no partition; a 4-cycle is correctly rejected as not 3-edge-connected.

## Mistakes corrected along the way
- The first version of theorem 2 also put its condition on the side "all vertices but one", which quietly restricted the total number of edges. The
  Python control exposed this. The final version only looks at cuts with at least two vertices on both sides.

## Earlier work found (searched again on 29 December 2026)
| Source | What it has |
|---|---|
| Jünger, Reinelt, Pulleyblank 1985 | s <= 4 for 3-edge-connected graphs; all s for 4-edge-connected graphs |
| Dyer, Frieze, *On the complexity of partitioning graphs into connected subgraphs* (1985), Theorem 1.2 | quotes the 1985 paper in one sentence for k = 1, 2, 3: k-edge-connected graphs have a (k+1)-partition but "not necessarily" a (k+2)-partition. See below |
| Klimošová, Thomassé, *Edge-partitioning 3-edge-connected graphs into paths* ([arXiv:1907.11600](https://arxiv.org/abs/1907.11600)) | for every s, a 3-edge-connected graph whose minimum degree is large enough (depending on s) and whose number of edges is divisible by s splits into paths with s edges. This includes s = 5, with no condition on hard sets, but does not cover cubic or other low-degree graphs |
| arXiv:2612.40746 (24 December 2026) | 2-edge-connected cubic counterexamples for every s >= 4; says the 3-edge-connected conjecture is open "to the best of our knowledge" |
| `1337isnot1337/solved-conjectures` | conjecture false for s >= 53868, with Lean proof; states that it says nothing about smaller s |
| `nahatav/nontheorems`, `notes/cubic-s-partitions.md` | computer search: no 3-edge-connected counterexample with 5 to 10 vertices; no theorem for s = 5 |

**Sources that do not quite agree.** Read literally, Dyer and Frieze's sentence for k = 3 says that some 3-edge-connected graph has no 5-partition. The
abstract of the 1985 paper itself says "not necessarily" for connected graphs (s = 3) and for 2-edge-connected graphs (s = 4), but makes no such
statement for 3-edge-connected graphs. The 2026 paper calls the 3-edge-connected conjecture open. So the sentence is probably a loose summary, but we could
not open the full 1985 paper to be sure. The theorems here are true either way.

**Does this follow from known results?** We found no route to the full statements, but some special cases are known. Catlin and Lai (*Supereulerian graphs and the Petersen graph*, J. Combin. Theory Ser. B, 1996) proved that a 3-edge-connected graph with at most 10 edge cuts of size 3 has a spanning closed trail or can be contracted to the Petersen graph. A spanning closed trail gives an s-partition for every s. Cuts around a single vertex count here, so this never covers a cubic graph with more than 10 vertices. Klimošová and Thomassé cover graphs of very large minimum degree (see the table). The 1985 theorem for every s needs 4-edge-connectivity, and its theorem for
3-edge-connected graphs stops at s = 4. A Hamiltonian path in the line graph would give every s at once, but the well-known conjecture of that kind
(Thomassen: 4-connected line graphs are Hamiltonian) is open and does not cover cubic graphs with nontrivial 3-edge cuts, whose line graphs are not
4-connected.

GitHub code and issue search, the PALOMAR registry, the folder list of `FlareZ123/sniper` and a web search showed no result for s = 5 like theorems
1-4. That is not a proof that they are new.

## Not checked
- Full text of the 1985 paper (only its abstract was read), and the surveys of Catlin (1992) and Faudree, Flandrin, Ryjáček (1997).
- Repository searches used file names, titles and code search; GitHub cuts off some very large listings.
- No human expert has reviewed the statements or the proof.

## Exploration, not proof
Computer experiments with a richer invariant (five possible values per boundary edge instead of two) never reached a dead end for cubic graphs. With the
two-value method used here, dead ends do occur as soon as sides with 1, 2 or 3 inner edges modulo 5 are unrestricted. This suggests that a full proof
needs something like the richer invariant; no inductive form of it was found. These experiments were not repeated in the audit.

## Reproduce
`lake env lean Dec26Conjectures/PmD5.lean` in a Lean 4.37.0-rc1 project with Mathlib (about 20 seconds, 1.6 GB). Python checks: `python check.py 7 240`
(author, standard library only), `python audit_check.py 200` (auditor, needs numpy) and `python tower.py` (the nested family; keep it next to
`audit_check.py` and `nest_check.py`).
