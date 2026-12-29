# Connected six-edge partitions of three-edge-connected cubic graphs

**Result.** Every finite simple 3-edge-connected cubic graph has a partition of its edges into connected subgraphs with six edges apiece, except that a final subgraph may have three edges. If six divides the number of edges, every part has exactly six edges.

This settles the cubic case at size six. It is a partial result on the question below. It gives no conclusion for arbitrary 3-edge-connected graphs at size six or for size five. The contribution is a short application of classical graph theory with a standalone Lean proof. There is no claim of priority.

## The question

Barát, Blázsik, Máčajová and Mazák, [*Simple cubic graphs without connected s-partitions*, Conjecture 1.1](https://arxiv.org/html/2612.40746v1#S1), attribute the following to Jünger, Reinelt and Pulleyblank via Catlin.

> Every 3-edge-connected graph has an s-partition for every positive integer s, where the final part is allowed to have between 1 and s edges.

The authors also use an exact-size convention for their own counterexamples. The conjecture explicitly permits a remainder. Their Theorem 1.2 gives examples at edge connectivity two even when the edge count is divisible by six, so the connectivity bound here is sharp.

## What Lean proves

* **`D30J2.cubic_has_six_partition`** gives an ordered family of connected subgraphs of the input graph. Their edge sets are pairwise disjoint and cover all edges. Every part has between one and six edges, and every part before the last has six. Parts can share vertices. No induced-subgraph, path, planarity or additional cut condition is imposed.
* **`D30J2.cubic_six_decomposition`** adds divisibility of the edge count by six and gives the exact decomposition directly in terms of subgraphs, disjointness, coverage and cardinalities.

In both statements the vertex type is finite, every vertex has degree three and deleting fewer than three edges preserves reachability between every pair of vertices. Decidability instances for the finite counts can be supplied classically. The empty type satisfies these universal hypotheses and the empty family covers it. For nonempty inputs the degree sum gives an even vertex count and an edge count of three times half that count. Thus any genuinely short final part has exactly three edges. The first theorem states the bound on the last part, and this arithmetic explains the sharper description.

## Argument formalized

Take a perfect matching in the cubic graph. Indeed, after deleting any set of vertices, every odd component has at least three boundary edges, all ending in the deleted set. The whole graph has even order, so such a component is a proper subset. Counting at most three edges per deleted vertex gives Tutte's condition.

The unused edges form a 2-regular graph. Give each vertex one distinct incident edge of this graph. One can orient its cycles and take outgoing edges. Lean uses Hall's theorem instead. Any set of vertices has twice as many incidences as vertices, and each incident edge accounts for at most two of those incidences. There are as many unused edges as vertices, so the assignment uses all of them.

A matching edge and the edges assigned to its endpoints form a connected triple. The triples partition the edge set. If two matched pairs are joined by an edge, that edge belongs to one of their triples and touches the matching edge of the other. The union is connected.

To pair the triples, consider the graph on matched pairs where two distinct pairs are adjacent whenever their triples have connected union. Count boundaries in the original graph, preserving multiplicity. Each matched pair has four boundary edges. A nonempty proper union of matched pairs has an even number of vertices and hence an even boundary by the degree sum. Three-edge-connectivity raises the lower bound on this boundary to four.

If there are an odd number of pairs, reserve one pair and its triple. The active set now has even size. Delete any set $U$ of active pairs and let $q$ count the odd components left in the auxiliary graph. Each such component is a nonempty proper subset of the active set. Their original edge boundaries are disjoint because an original edge between two components would give an auxiliary adjacency. All boundary edges lead to $U$ or to the possible reserved pair. Consequently

$$4q \le 4|U|+4.$$

The parity of $q$ equals that of $|U|$, since the active set started even. Hence $q\le |U|$. A second application of Tutte's theorem pairs all active triples. Merge each pair of triples, then append the reserved triple if present. The partition bookkeeping and parts of the cut arguments build on the earlier formalizations `PmD5` and `PmD6`. Neither is imported.

## How much follows from earlier work

Akiyama and Kano's path-factor theorem gives a short alternative for **both** possible remainders. [Kano, Ruiz and Urrutia, *Jin Akiyama: A Friend and His Mathematics*, p. 8 and reference 32](https://www.matem.unam.mx/~urrutia/online_papers/Akiyama-Article.pdf#page=8) state that a 3-connected cubic graph of order divisible by four has a spanning family of disjoint four-vertex paths containing any two prescribed edges. They credit Akiyama and Kano, *Path factors of a graph*. The prescribed edges matter in the following reduction. This argument is separate from the Lean proof.

1. A nonempty simple 3-edge-connected cubic graph is 3-vertex-connected. A cut vertex cannot supply three edges to each of two components. If two vertices separate the graph, the same count forces exactly two components, three edges from each component to the separating pair and no edge within the pair. Both separating vertices meet both components. Adding to one component the separating vertex with two neighbours in it gives a cut of size two, a contradiction.
2. For order divisible by four apply the path-factor theorem directly. For order congruent to two modulo four replace one vertex by a triangle, attaching its three former neighbours to distinct triangle vertices. The new simple cubic graph remains 3-edge-connected. A cut keeping the triangle together lifts from the original graph. A cut splitting it uses two triangle edges and must cross another edge because deleting the three triangle edges leaves a connected graph. Indeed the old graph minus the replaced vertex is connected and each triangle vertex has an outside neighbour.
3. The expanded order is divisible by four. Prescribe two triangle edges. They share a vertex, so they belong to one four-vertex path containing all three triangle vertices. Contracting the triangle gives a single two-vertex path and leaves all other four-vertex paths intact.
4. Take the two outer edges of each four-vertex path and the possible two-vertex path as a perfect matching. Orient the complementary cycles and form triples as above. The middle edge of each four-vertex path belongs to one of its two triples and joins them. The possible two-vertex path supplies the final triple.

Thus the older theorem also handles the nondivisible case after a local construction. The edge-partition conclusion requires this conversion and the assignment of the remaining edges. The mathematical advance is modest.

## Prior-art checks, 30 December 2026 NZDT

| Source | Relevance |
|---|---|
| [Jünger, Reinelt and Pulleyblank, 1985](https://doi.org/10.1002/jgt.3190090416) | Their abstract gives size four at connectivity three, and all sizes at connectivity four. |
| [Barát et al., arXiv record](https://arxiv.org/abs/2612.40746) | Only version 1 appeared in the submission history checked. The introduction distinguishes the two size conventions. |
| [Chen, Fan and Sun, Theorem 1.4](https://www.aimspress.com/aimspress-data/math/2026/2/PDF/math-11-02-200.pdf#page=2) and Kano et al. above | The former states existence of the four-vertex path factor. The latter records the stronger prescribed-edge version used above. |
| [Claude and Cinna Davis, written proof](https://itsdavis.com/solved-conjectures/results/connected-edge-partitions/proof/), [discussion](https://github.com/1337isnot1337/solved-conjectures/issues/3561), [written result](https://github.com/1337isnot1337/solved-conjectures/pull/3576), [formalization](https://github.com/1337isnot1337/solved-conjectures/pull/3728) | Counterexamples for all sizes from 53,868 disprove the general conjecture and leave size six untouched. |
| Earlier formalizations in this collection | `PmD6` uses the stronger lower bound of 15 on cuts separating cycles at size six. `NightN04a` and `PmD5` address size five. The large-size counterexamples do not cover six. |
| [Q084](https://github.com/Matthew-Eucaristo/math-problems/blob/main/docs/explore/q84.html), GitHub code, issues, pull requests and repository listings | The guide poses the problem. Searches for the identifier, names, connected edge partitions and related terms found no earlier direct statement solving this cubic six-edge case. |
| Web, arXiv, OEIS, PALOMAR and Stack Exchange API | Found related enumeration, path-factor and vertex-partition material. No direct earlier six-edge result identified. |

The repository checks included FlareZ123/sniper's problem folders and issues, alvinhhh/solved-conjectures, meta1529-dev/lean-math-results, anaxia-research/anaxia-radar, lefttosolve2/open-math-agents, blakestone-x/math, 1337isnot1337/solved-conjectures, Matthew-Eucaristo/math-problems, rainwangphy/aftd, google-deepmind/formal-conjectures including pull requests, google-deepmind/formal-papers, dsj1984/whatssettled-data and recent repository listings for lean4human and Ranbaixin. Some trees were truncated and the listings do not cover every file or discussion.

## Verification and limits

The audited source is `D30J2.lean`, SHA-256 `d0a5238261e423edb90fa68d19ebc6317e2bc25d92cdaacc365d7eec72e45af1`. It compiled without warnings under Lean 4.37.0-rc1 with Mathlib. Both theorems depend only on `propext`, `Classical.choice` and `Quot.sound`. Independent kernel replay of the newly compiled module passed. The hash was unchanged. Both statements also compiled with the hypotheses and conclusion written out without custom predicates.

An independent Python search grew connected edge sets and searched for exact covers, allowing one remainder. It found valid partitions for all eligible simple cubic graphs through eight vertices up to relabelling, as well as the Petersen, Frucht, Heawood, dodecahedral and Desargues graphs and the prism over a nine-cycle. The tests included impossible inputs and deliberately invalid partitions. They are checks, not the proof.

To reproduce the formal checks in the stated Lean environment, compile the module to a fresh module directory, prepend that directory to the Lean search path, run `leanchecker -v Dec26Conjectures.D30J2`, and inspect both axiom lines. The independent test programs use Python with NetworkX and assertions enabled. Run `check.py` for the direct search, `orbits.py` for the enumeration check and `reduction.py` for the separate literature argument.

The original *Path factors of a graph* proof and the full 1985 edge-partition paper were not inspected. The stronger path-factor statement was checked in Kano's later account. Searches cannot certify priority. There was no exhaustive test above eight vertices, no audit of other part sizes and no external peer review.