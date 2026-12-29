# Connected edge partitions: more cubic counterexamples to the Jünger–Reinelt–Pulleyblank conjecture

29 December 2026

*This report describes `PmP04bFix.lean`, SHA-256 `efc5e8800f1908cd454ad878c19fcc5c71225ba5eccf94c209d2482876969d70`.*

## Verdict: partial result, a small extension of our own earlier one
- The conjecture was **already disproved by others** on 27 December 2026, for every s ≥ 53868 and with cubic graphs (Claude and Cinna Davis; Lean version by Farzan Ahmed Hossain; `1337isnot1337/solved-conjectures`, `results/connected-edge-partitions`). Our earlier file `NightN04b.lean` lowered this to s ≥ 46 for general graphs.
- **What is added here:** cubic counterexamples (every vertex has degree 3) for every s ≥ 46 with s ≡ 1 (mod 3). `NightN04b.lean` needed s ≥ 64 for these. So the new sizes are only **s = 46, 49, 52, 55, 58 and 61**, and only for cubic graphs. For general graphs these sizes were already covered.
- **Together with the earlier cases:** there is a cubic counterexample for every s ≥ 46 that is not a multiple of 3, and for every s ≥ 82.
- **Still open, as far as we know:** 5 ≤ s ≤ 45 for 3-edge-connected graphs. For 3-edge-connected cubic graphs, also the multiples of 3 from 48 to 81. We looked for a counterexample with s < 46 and did not find one.
- **Strength:** modest. A mathematician would call this a refinement of a known disproof. It is best read as an update to the `NightN04b.lean` result.

## The conjecture
An *s-partition* divides the edges of a graph among connected subgraphs with exactly s edges each. One final part may be smaller, with between 1 and s edges.

> Every 3-edge-connected graph has an s-partition for every positive integer s, where the final part is allowed to have between 1 and s edges.

This is Conjecture 1.1 of [arXiv:2612.40746v1](https://arxiv.org/abs/2612.40746v1) (Barát, Blázsik, Máčajová, Mazák), attributed there to Jünger, Reinelt and Pulleyblank ([J. Graph Theory 9 (1985) 539–549](https://doi.org/10.1002/jgt.3190090416)) through Catlin's survey. The paper calls the cubic case "a naturally interesting regime to consider". The conjecture is true for s ≤ 4.

**In plain English:** you cannot always cut a well-connected network into connected pieces of equal size s, even if exactly three lines meet at every junction. This now holds for every s from 46 on that is not a multiple of 3, and for every s from 82 on.

## Theorems proved in Lean
File `PmP04bFix.lean`, namespace `PmP04bFix`.
1. `HasSPartition G s` (definition): connected subgraphs P 0, …, P (k−1) of G with pairwise disjoint edge sets whose union is the edge set of G. All but the last have exactly s edges, and the last has between 1 and s. "3-edge-connected" is Mathlib's `SimpleGraph.IsEdgeConnected 3`: the graph stays connected after deleting any set of fewer than three edges.
2. `exists_cubic_counterexample_one`: for s ≥ 46 with s ≡ 1 (mod 3) there is a finite simple 3-edge-connected graph in which every vertex has exactly three neighbours, with 8235·s edges and no s-partition. **This is the new theorem.**
3. `exists_cubic_counterexample`: such a graph exists for every s ≥ 46 that is not a multiple of 3 and for every s ≥ 82, with "the number of edges is a multiple of s" in place of the exact number. The other residues repeat the proof of `NightN04b.lean`.
4. `cubic_conjecture_false`: for every s ≥ 46 that is not a multiple of 3, the conjecture fails already for cubic graphs.
5. `hasSPartition_of_connected`: a connected graph with 1 to s edges has an s-partition (a check of the definition).

The number of edges is always a multiple of s, so the final part would also need exactly s edges. Allowing a smaller final part does not help.

## Idea of the proof
**Taken from the earlier disproof** by Claude and Cinna Davis: the gadget with three ports, each joined to two large hubs; the fact that a part inside a gadget blocks a port; the link to Hamiltonian cycles; and the divisibility argument for a closed group of gadgets. **Taken from `NightN04b.lean`:** the skeleton made of copies of the Petersen graph minus a vertex, and counting in each copy separately.

**What is different here.** A gadget has 2s − d edges, and in a cubic graph d ≡ 2s (mod 3). For s ≡ 1 the old proof had to use d = 5, because with d = 2 two whole parts can fit inside one gadget. Here d = 2 is used.
1. The skeleton has 92 copies of the Petersen graph minus a vertex. Every skeleton vertex is first replaced by K₂,₃, which gives 4140 vertices, and each of these by a gadget with d = 2. In 45 of them one hub is smaller by s − 46 edges, so that the total is 8235·s.
2. Two parts inside one gadget leave no port for any other part. So a gadget without waste has 0 or 2 used ports. Counting gives at most 4·4140 − 2·8235 = 90 other gadgets, so in one of the 92 copies there are none.
3. By parity, each K₂,₃ in that copy has 0 or 2 used outer edges. It cannot be 0: the parts there would use 10s − 10 − x + t edges, with x equal to 0 or s − 46 and 6 ≤ t ≤ 9, which is not a multiple of s.
4. So each has exactly 2. The Petersen graph has no Hamiltonian cycle, so there is a closed group of n = 5 or 9 copies of K₂,₃. It would use 10ns − 10n − x + t edges with 6n ≤ t ≤ 9n, again not a multiple of s.

## Checks
- **Lean.** Lean 4.37.0-rc1 with Mathlib: exit 0, no warnings. No `sorry`, `native_decide`, `set_option` or added axiom. The four theorems above use only `propext`, `Classical.choice` and `Quot.sound`. `leanchecker` replayed the compiled file without error, and failed as it should on a module that does not exist.
- **Definition.** A second version of theorem 3 was derived in Lean, with the definitions written out again (`PmP04bRestated.lean`): deleting any two edges leaves the graph connected, every vertex has exactly three neighbours, and every edge lies in exactly one part.
- **Graphs** (`check_graphs.py`). A Python program built the graphs of the new theorem for s = 46, 49, 52, 55, 58, 61, 67 and 82. They are simple, cubic and 3-edge-connected, with 8235·s edges. The program reads one table from the Lean file and rebuilds the rest. With one skeleton edge deleted, it reports a 2-edge cut. Its connectivity test agreed with deleting all pairs of edges on 617 random cubic graphs (557 yes, 60 no).
- **Finite steps and arithmetic** (`check_graphs.py`). The K₂,₃ step and the Petersen step were enumerated. The same test on a cubic graph with a Hamiltonian cycle does find open cases, as it should. The arithmetic of the new theorem holds for every s ≡ 1 (mod 3) from 46 to 4999, and the same formulas fail for every s ≡ 1 (mod 3) from 7 to 43.
- **A second set of graphs** (`check_real.py`). A later reviewer rebuilt the graphs for s = 46 to 64 with s ≡ 1 (mod 3) without reading the Lean file, taking the Petersen graph from its usual definition. The graphs were cut into pieces along 3-edge cuts, and each piece was tested by deleting edges. All are simple, cubic and 3-edge-connected with 8235·s edges. A gadget with one edge missing fails the test, as it should.
- **The two counting lemmas on real partitions** (`check_lemmas.py`). A random search built 28226 partitions of small graphs made of the same kind of gadget with d = 2 (s = 5 to 8, on 2 or 4 skeleton vertices). All satisfy the counting inequality, and in 23732 of them it is tight or one short of tight. The closed-group statement held in all 42454 cases met. With one hub made too large, 7497 of 11840 partitions break the inequality, as expected.
- **A small version, decided exactly** (`check_small.py`). Gadgets with d = 2 were put on a skeleton with 10 vertices, where the counting step also predicts no s-partition. This graph has bridges, so it is not a counterexample itself. An exact search confirmed the prediction in 6 of 6 cases (s = 7 and 8). When one hypothesis was dropped (one part fewer, or a hub large enough for a whole part), a partition did exist in 3 of 3 cases. The search agreed with plain enumeration on 716 small graphs (663 yes, 53 no). Larger cases (s = 9) and a small version containing K₂,₃ ran out of memory, so the K₂,₃ step was checked in Python by enumeration only.

The full graphs of the new theorem have at least 378810 edges. No computer search confirmed directly that they have no s-partition; that rests on the Lean proof.

**Correction to an earlier draft.** Three comments in the draft Lean file named the draft itself where `NightN04b.lean` was meant. One of them therefore seemed to claim more than the file proves. The comments are corrected here and the namespace is renamed; no statement or proof changed.

## Attempts below s = 46 (experiments, not proofs)
Short random searches with a simplified model for s = 41 to 45 found nothing. One variant of the model printed "SUCCESS", but it left out cases, so nothing is claimed from it. These searches suggest that the method stops at 45, but do not show it, and they were not checked independently.

## Prior work (checked twice on 29 December 2026)
| Source | What it has |
|---|---|
| Jünger, Reinelt, Pulleyblank 1985 | True for s ≤ 4, and for all s if 4-edge-connected (as quoted in the 2026 paper) |
| arXiv:2612.40746v1, 24 December 2026 | 2-edge-connected cubic graphs without s-partitions for every s ≥ 4. Says the 3-edge-connected conjecture is open |
| [`nahatav/nontheorems`](https://github.com/nahatav/nontheorems/blob/main/notes/cubic-s-partitions.md), 26–27 December 2026 | A 30-vertex cubic graph without a 9-partition, only 2-edge-connected |
| [`1337isnot1337/solved-conjectures`](https://github.com/1337isnot1337/solved-conjectures/tree/main/results/connected-edge-partitions), 27–28 December 2026 | **First disproof**, for s ≥ 53868, with cubic graphs. States that nothing is claimed for 5 ≤ s < 53868 |
| `Matthew-Eucaristo/math-problems`, question Q084 | Lists the question as open, no result |
| Our other files on this question, 29 December 2026 | Cases where an s-partition does exist (s = 5 for some classes of graphs; every s for highly connected cubic graphs). No overlap with this file |
| Our `NightN04b.lean`, 29 December 2026 | s ≥ 46 for general graphs; cubic for s ≥ 82, s ≥ 64 with s ≡ 1, and s ≥ 47 with s ≡ 2 (mod 3) |

We found no other bound for 3-edge-connected graphs in GitHub issues, code and commits, the PALOMAR registry, MathOverflow or web searches. "Not found" does not prove that this is the first.

## Not checked
- No independent mathematician has read the proof.
- The 1985 paper and Catlin's survey were not read directly.
- GitHub cut short the file listings of two large repositories (`lefttosolve2/open-math-agents`, `blakestone-x/math`). The daily arXiv listings were not read. For the GitHub users `lean4human` and `Ranbaixin`, only the names of the 12 most recently updated repositories were read.

## Reproduce
In a Lean project with Lean 4.37.0-rc1 and Mathlib, run `lake env lean PmP04bFix.lean`. It takes about 15 seconds and 1.7 GB of memory. `PmP04bRestated.lean` imports the compiled file.

For the Python checks (standard library only), run `python check_graphs.py PmP04bFix.lean`, then `python check_small.py a`, `python check_small.py e` and `python check_small.py f`. Also `python check_real.py` and `python check_lemmas.py`. Each takes under two minutes and at most about 0.7 GB of memory.
