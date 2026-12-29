# The altitude of the seven-dimensional hypercube is six

**Theorem.** In every linear order of the undirected edges of Q₇ there is a path of six edges, with seven distinct vertices, whose labels strictly increase in traversal order. Some linear order has no such path of seven edges. Consequently **f(Q₇) = 6**.

[Shashanka Kulamarva, *Altitude of Hypercubes*, §6, item 2](https://arxiv.org/html/2612.43876v1#S6.I1.i2) asks about “Determining f(Q₆) and f(Q₇)” to decide whether the pattern f(Q_d) = d − 1 persists at both dimensions. The separately established f(Q₆) = 5 and the present value **answer the entire item affirmatively**. The paper mentions the bound at dimension eight to explain why the pattern must end by then. The two modules here concern dimension seven only.

## Why six edges are forced

**From an arbitrary order to a colouring.** Suppose there is no increasing six-edge path. At each vertex sort the seven incident edges and number their positions from 1 to 7. A priori an edge may get different positions at its ends. The key assertion of `CubeSeven.rigidity` is that under the avoidance hypothesis the positions agree. This works even if disjoint edges can tie. Here is how the proof forces agreement.

* At a vertex consider three-step walks going strictly downhill in edge labels. Call a choice of first edge live if such a walk exists, rich if the second edge can vary, and branching if the last edge can vary with the second fixed. Use the reverse order for uphill walks. A downhill walk read backwards followed by an uphill walk starting higher would give the desired path unless a vertex repeats. Translate the common vertex to zero. A repeated vertex means some consecutive block toggles every coordinate evenly. A finite case check of directions, together with consistency of comparisons on a square, excludes a rich or branching downhill choice below a rich uphill one.
* Write N for the number of vertices. Among the 7N directed edges, reversal preserves cardinality. Keeping the directions above some member of a given set at the same vertex loses at most N members, since only the least member at each vertex can be lost. Iterating these operations, with a second smaller choice when required, gives at least 4N rich and at least 4N branching choices in each orientation. The union of the two downhill sets meets the rich uphill set in at most one choice per vertex by the exclusion above. Thus the union has at most 7N + N − 4N = 4N members. The downhill sets coincide. The equality cases, using also that a live choice cannot lie below two rich uphill choices, identify the live ranks as 3 through 7 and the rich ranks as 4 through 7.
* At each vertex write d for the first position whose edge has rank greater than 1 at the opposite end. The equality cases imply 1 ≤ d ≤ 3. Opposite ranks exceed 1, 2 and 3 precisely from positions d, d + 1 and d + 2 onward, respectively. Apply the same description in reverse. An index of 1 forces a reverse index of 3 by the possible collisions of the walks. Crossing rank-two edges injects vertices of index 3 into vertices of index 1. Using this in both orientations makes the implication an equivalence. If the index were 1, crossing the local rank-three edge would give a vertex of index 3 where the incoming edge has rank 4. From this vertex, the descending arm starting at rank 3 and a suitable ascending arm starting at rank 4 must meet at their last vertex. The descending arm forces its index to differ from 1, the ascending arm forces its reverse index to equal 3, a contradiction. Thus both indices equal 2. The two descriptions now give equality of ranks at both ends.

These ranks form a proper edge-colouring by 1 through 7. Comparisons along any path are preserved because consecutive edges meet. Hence `CubeSeven.reduction` reduces the lower bound to proper seven-colourings.

**Eliminating the colouring.** At every vertex the directions in colour order form a permutation. Follow colours 3, 2, 1 from a vertex and pair that arm with each of (4, 5, 6), (4, 5, 7) and (4, 6, 7). Each concatenation must repeat a vertex. Applying the resulting direction constraints also with colours reversed forces the second direction of the descending arm to be the original colour-4 direction, and its last direction to be the original colour-3 direction. In the exceptional case for the second direction, the reverse constraints at the opposite corner of a square put colour 4 in a direction already occupied by another colour. The remaining exception for the last direction would assign both colours 2 and 6 to the same edge.

Following these identities around squares gives the following necessary swaps of directions between colour positions. The crossed colour keeps its own direction. Other entries can remain unspecified.

| Colour crossed | Positions exchanging directions |
|---|---|
| 1 or 3 | 2 and 4 |
| 2 | 1 and 3 |
| 4 | 1 and 3, also 5 and 7 |
| 5 or 7 | 4 and 6 |
| 6 | 5 and 7 |

Name the directions by their colours at the origin. At each neighbour reached by colours 1, 5, 2, 7 and 3, three entries are now fixed. For any two such neighbours, travel from each to the opposite corner of their square. Their forced assignments there must agree on directions and on colours. The Lean proof checks that its lists cover all permutations of the remaining four entries and that no selection passes the pairwise tests. This proves `CubeSevenLocal.coloured`. Applying the reduction yields `CubeSevenLocal.lower`. No external solver or certificate is needed.

## Kulamarva's upper bound

[Kulamarva, Theorems 5 and 15 and Definition 12](https://arxiv.org/html/2612.43876v1) supplies the bound and construction. On coordinates 1 through 4 split the indices into {1,3} and {2,4}. Classify an edge by its direction and the parity in the opposite group. Use the class order (3,0), (1,1), (2,1), (4,0), (1,0), (3,1), (2,0), (4,1), then append directions 5, 6, 7 as three further classes.

Number these tiers from zero. For zero-based direction i, the label is 896 times the tier plus 128i plus the smaller endpoint in binary integer notation. This distinguishes edges and respects tier order. Incident edges have distinct tiers, so seven increasing edges would have to begin with four edges in the first eight tiers. The finite check shows these four steps return to their start, contradicting simplicity. The formal results are `CubeSevenLocal.witness_total` and `CubeSevenLocal.upper`.

## Statement and independent checks

A vertex is a seven-bit word and a step toggles one bit. `Total` gives equal labels to the two presentations of each edge and forbids equality across different edges. Sorting the 448 labels gives the paper's bijection onto 1 through 448. Conversely any such bijection supplies labels satisfying `Total`. This equivalence is a mathematical interpretation of the encoding. `Six` and `Seven` start at arbitrary vertices, allow repeated directions, require distinct vertices throughout and compare each consecutive pair strictly. A longer path would contain a seven-edge prefix. Thus the universal lower bound and existential upper example in `CubeSevenLocal.altitude_seven` give exactly the stated minimum of maxima.

An independent Python sweep built the edges from Hamming distance and processed them in increasing order. Before each edge, all stored paths use earlier edges only. Extending from either endpoint while rejecting visited vertices therefore enumerates every increasing simple path up to seven edges. There were 512 of length six and none of length seven. One example is 114, 115, 113, 112, 96, 64, 0, with labels 1010, 2033, 3696, 7776, 8768, 9728. A direction-first order admitted seven. Allowing repeated vertices produced the increasing walk 112, 116, 118, 114, 112, 96, 64, 0. Missing edges, asymmetric labels, ties and a reversed path were rejected. This tests the witness only.

## Prior work and limits

| Source | Finding as of 30 December 2026 |
|---|---|
| [Kulamarva](https://arxiv.org/abs/2612.43876) | The submission history showed v1 only. Lemma 11 and Theorem 5 give 4 ≤ f(Q₇) ≤ 6. Restricting to a six-face with the separate six-cube result gives five. Forcing six requires a further argument. |
| [De Silva, Molla, Pfender, Retter and Tait](https://doi.org/10.37236/5036) | Their logarithmic cube lower bound does not force six. The induced-edge test of Lemma 3 also falls short. The six vertices 0, 1, 2, 3, 4, 5 already induce seven edges, so 2ζ₆ − 6 + 1 is at least 9, above the average degree 7. |
| [Buchanan, Cumberland Conference abstract](https://calum-buchanan.github.io/talks/MonotonePaths-abstract.pdf) | Joint work with Neal Bushaw, Van Magnan, Puck Rombach and Per Wagenius announces hypercube results without stating dimensions or values. The explicit extremal assertion concerns four-edge paths. Author-page and title searches found no explicit seven-cube result. The talk or unpublished work may overlap. |
| [Caleshu, AltitudeQ4](https://github.com/Caleshu/math-conjectures/tree/main/Conjectures/AltitudeQ4) and broader searches | The product upper bound and small cases do not supply this lower bound. Web, GitHub issues including pull requests, PALOMAR and same-day searches of code, repository trees, OEIS and Stack Exchange surfaced no matching answer. Some trees were truncated and user lists and broad results sampled. |

The contribution here is the lower bound. No priority claim is made. The separate certificate proof, dimension eight and exhaustive searches of all edge orders were outside this review.

## Reproduction

Use Lean 4.37.0-rc1 with Mathlib. Preserve the module names under `Dec26Conjectures`. From the package root, put a fresh output directory first on the Lean search path, create its `Dec26Conjectures` subdirectory and run these commands in the configured Lean environment. Here `out` denotes the fresh directory.

```sh
lean -o out/Dec26Conjectures/D30Q7.olean Dec26Conjectures/D30Q7.lean
leanchecker -v Dec26Conjectures.D30Q7
lean -o out/Dec26Conjectures/D30Q7H.olean Dec26Conjectures/D30Q7H.lean
leanchecker -v Dec26Conjectures.D30Q7H
```

Both compilations and both replays exited zero without warnings. The only option in either source is `set_option Elab.async false` to limit concurrent elaboration. All seven printed axiom lists contain only `propext`, `Classical.choice` and `Quot.sound`. Source SHA-256 values matched before and after.

| Source | SHA-256 |
|---|---|
| D30Q7.lean | `55f623b06b5a2ed2d831577ac294aa6795c1202aebbfa0b53b50ffc245df466c` |
| D30Q7H.lean | `9ec906b55d449dca2ce9882bf5d9b36661e1ccfdb5d4120e9ce6d49155cc47a4` |

Run `python check.py` with Python 3.10 or later and assertions enabled for the independent sweep. The six-cube result is used from its separate review after matching the source hash. It is not a dependency of either proof module.

