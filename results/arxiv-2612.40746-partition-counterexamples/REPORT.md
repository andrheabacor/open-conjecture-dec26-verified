# Connected edge partitions: the Jünger–Reinelt–Pulleyblank conjecture fails for every part size s ≥ 46

29 December 2026

## Verdict: partial result, with a Lean 4 proof
- The conjecture itself was **already disproved by others** on 27 December 2026, for every s ≥ 53868 (Claude and Cinna Davis; Lean version by Farzan Ahmed Hossain; `1337isnot1337/solved-conjectures`, `results/connected-edge-partitions`). That disproof is theirs.
- **What is added here:** the conjecture already fails for every s ≥ 46.
- **Also:** there are cubic counterexamples (every vertex has degree 3) for every s ≥ 82, for s ≥ 64 with s ≡ 1 (mod 3), and for s ≥ 47 with s ≡ 2 (mod 3).
- **Still open, as far as we know:** 5 ≤ s ≤ 45 (one 1985 source can be read as saying that s = 5 fails; see Prior work). For cubic graphs, also the multiples of 3 from 48 to 81. (This file alone also leaves the cubic sizes s = 46, 49, 52, 55, 58 and 61 open; our later file `PmP04bFix.lean` settles them, see [its report](../arxiv-2612.40746-partition-counterexamples-cubic/REPORT.md).)

## The conjecture
An *s-partition* divides the edges of a graph among connected subgraphs with exactly s edges each. One final part may be smaller, with between 1 and s edges.

> Every 3-edge-connected graph has an s-partition for every positive integer s, where the final part is allowed to have between 1 and s edges.

This is Conjecture 1.1 of [arXiv:2612.40746v1](https://arxiv.org/abs/2612.40746v1) (Barát, Blázsik, Máčajová, Mazák), attributed there to Jünger, Reinelt and Pulleyblank ([J. Graph Theory 9 (1985) 539–549](https://doi.org/10.1002/jgt.3190090416)) through Catlin's survey. It is true for s ≤ 4, and for all s if the graph is 4-edge-connected (1985).

**In plain English:** you cannot always cut a well-connected network into connected pieces of equal size s. This was known for pieces of 53868 or more edges. It already happens for pieces of 46 edges.

## Theorems proved in Lean
File `NightN04b.lean`, namespace `NightN04b`, SHA-256 `21e69cf9292ffb4cae5d08cdfc119c14eec3d63041543e73bf763e29ca65da40`.
1. `HasSPartition G s` (definition): subgraphs P 0, …, P (k−1) of G, all connected, with pairwise disjoint edge sets whose union is the edge set of G. All but the last have exactly s edges, and the last has between 1 and s. "3-edge-connected" is Mathlib's `SimpleGraph.IsEdgeConnected 3`.
2. `exists_counterexample`: for every s ≥ 46 there is a finite simple 3-edge-connected graph with exactly 1611·s edges and no s-partition.
3. `conjecture_false`: for each s ≥ 46, the statement "every finite simple 3-edge-connected graph has an s-partition" is false.
4. `exists_cubic_counterexample`: for s ≥ 82, or s ≡ 1 (mod 3) and s ≥ 64, or s ≡ 2 (mod 3) and s ≥ 47, there is such a graph in which every vertex has exactly three neighbours. Its number of edges is a multiple of s.
5. `hasSPartition_of_connected`: a connected graph with 1 to s edges has an s-partition (a check of the definition).

The number of edges is always a multiple of s, so the final part would also need exactly s edges. Allowing a smaller final part does not help.

## Idea of the proof
**Taken from the earlier disproof.** The gadget (three ports, each joined to two large hubs), the fact that at most one part fits inside a gadget and that it blocks a port, the link to Hamiltonian cycles, and the divisibility argument for a closed group of gadgets all appear in the proof by Claude and Cinna Davis. That proof does not try to optimise its bound.

**What is different.** Every vertex of the skeleton is replaced, not only one side of a bipartite graph. The skeleton is built from the Petersen graph instead of the 54-vertex Ellingham–Horton graph. The count is done separately in many copies, so the used subgraph does not have to be connected as a whole. This is what allows small deficits, and so a small s.

1. The skeleton K has 2k copies of the Petersen graph with one vertex removed (9 vertices each). They are joined along a cycle of length 2k and its long diagonals. K is cubic and 3-edge-connected, with n = 18k vertices.
2. Each skeleton vertex c becomes three ports, each joined to two hubs. The hubs and the six port edges have 2s − d(c) edges together, with d(c) ≥ 4, and each hub has at most s − 4 edges.
3. Take an s-partition with p parts. Let F be the set of skeleton edges whose part continues into hubs at both ends. Counting gives: the number of vertices c with deg_F(c) ≠ 2 is at most 4n − 2p.
4. The sizes are chosen so that p = 35k + 1. The bound is then 2k − 2, less than the number of copies, so in some copy every vertex has degree 2 in F.
5. The Petersen graph has no Hamiltonian cycle. So in that copy, F contains a 5-cycle that no edge of F leaves, or a 9-cycle through the whole copy.
6. The parts that meet such a closed set S use Σ(2s − d(c)) + t edges with 0 ≤ t ≤ 3|S|. This must be a multiple of s. But t < Σ d(c) < s, a contradiction.

With d0 the smallest d used, this needs s > 18·d0 − 27. General graphs allow d0 = 4, so s ≥ 46. Cubic graphs need d ≡ 2s (mod 3), so d0 is 4, 5 or 6.

## Checks
- **Lean.** Lean 4.37.0-rc1 with Mathlib: exit 0, no warnings. No `sorry`, `native_decide`, `set_option` or added axiom. The theorems use only `propext`, `Classical.choice` and `Quot.sound`. `leanchecker` replayed the compiled file without error.
- **Definition.** A second version of the main theorem was derived in Lean from the first, with the definitions written out again: deleting any two edges leaves the graph connected, and every edge lies in exactly one part. Two disjoint edges are proved to have no 2-partition.
- **Graphs.** A separate Python program built the graphs for s = 46, 47, 59, 100 (general) and 47, 50, 64, 67, 82, 83, 84, 99 (cubic). It confirmed that they are simple and 3-edge-connected, with the stated edge counts and degrees. Deleting two edges around one copy was detected. The connectivity test agreed with a max-flow test on 379 random graphs, with both answers occurring.
- **Arithmetic and cases.** All size conditions hold for every claimed s below 2000, and fail for every unclaimed s from 14 up (general: 14 to 45; cubic: below 82). The 5-cycle/9-cycle case analysis was repeated in Python. The same test on K₃,₃, which is Hamiltonian, does find open cases, as it should.
- **Definition in Python.** An exact solver agreed with plain enumeration on small graphs. It also reproduced published cases without a partition: the 60-edge graph of arXiv:2612.40746 for s = 4, and a 30-vertex ring for s = 9.
- **A small version, decided exactly.** The same gadget was put on a skeleton with 10 vertices, where the counting argument also predicts that no s-partition exists. This small graph is not 3-edge-connected, so it is not a counterexample itself. An exact search confirmed the prediction in 12 cases with s = 25, 26, 27. When one hypothesis was dropped (fewer parts, a hub large enough for a whole part, or too small deficits), a partition did exist in all 5 cases tried. The search method was itself compared with the exact solver on small graphs.

The full graphs have at least 74106 edges. No computer search confirmed directly that they have no s-partition; that rests on the Lean proof.

## Why the method seems to stop at 45 (a heuristic, not a theorem)
The threshold is 5 times 9, where 9 is the number of skeleton vertices for each obstruction. An obstruction is roughly a set of vertices of a 3-connected cubic graph that no cycle passes through. By the nine-point theorem (Holton, McKay, Plummer, Thomassen 1982; quoted from memory), any 9 vertices of such a graph lie on a cycle, and the Petersen graph shows that 10 would be false. So a smaller s probably needs a different gadget.

Limited searches for smaller s found no counterexample. Most of them had no positive control, so they say nothing firm about 5 ≤ s ≤ 45.

## Prior work (checked 29 December 2026)
| Source | What it has |
|---|---|
| Jünger, Reinelt, Pulleyblank 1985 | True for s ≤ 4, and for all s if 4-edge-connected (from its abstract) |
| Dyer, Frieze, *On the complexity of partitioning graphs into connected subgraphs* ([1985](https://doi.org/10.1016/0166-218X(85)90008-3)), Theorem 1.2 | Quotes the 1985 paper in one sentence for k = 1, 2, 3: k-edge-connected graphs have a (k+1)-partition but "not necessarily" a (k+2)-partition. Read literally, for k = 3 this says that the conjecture already fails for s = 5. The abstract of the 1985 paper makes no such statement for 3-edge-connected graphs, and the 2026 paper calls the conjecture open, so this is probably a loose summary. We could not open the full 1985 paper to be sure |
| arXiv:2612.40746v1, 24 December 2026 | 2-edge-connected cubic graphs without s-partitions for every s ≥ 4. Says the 3-edge-connected conjecture is open |
| [`nahatav/nontheorems`](https://github.com/nahatav/nontheorems/blob/main/notes/cubic-s-partitions.md), 26 December 2026 | A 30-vertex cubic graph without a 9-partition. It is only 2-edge-connected, so it is not a counterexample to the conjecture. Also reports that 3-edge-connected graphs with at most 10 vertices have all s-partitions |
| [`1337isnot1337/solved-conjectures`](https://github.com/1337isnot1337/solved-conjectures/tree/main/results/connected-edge-partitions), 27–28 December 2026 | **First disproof**, for s ≥ 53868, with 3-connected cubic graphs with 267·s edges. States that nothing is claimed for 5 ≤ s < 53868 |

We found no bound between 46 and 53868 for 3-edge-connected graphs in GitHub issues, code and commits, the PALOMAR registry, MathOverflow, Mathematics Stack Exchange or web searches. "Not found" does not prove that this is the first.

## Not checked
- No independent mathematician has read the proof.
- Only the abstract of the 1985 paper was read, not its full text. Catlin's survey was not read.
- The heuristic about 45 has not been checked by anyone else.

## Reproduce
In a Lean project with Lean 4.37.0-rc1 and Mathlib, run `lake env lean NightN04b.lean`. It takes about one minute at most and about 1.6 GB of memory.
