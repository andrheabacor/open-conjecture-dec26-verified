# A smaller minimally 1-tough graph of minimum degree three

**Theorem.** There is a finite simple undirected graph on **37,916,509,290 vertices** with toughness exactly 1, minimum degree exactly 3 and vertex connectivity exactly 3. Deleting any single edge lowers its toughness below 1.

## The question and the comparison

Luo and Wu, [*Minimally 1-tough graphs of minimum degree three*, §6](https://arxiv.org/html/2612.38255v1#S6), ask “can one find a smaller construction, and how large can the minimum degree be?” The preceding sentence discusses the order of a counterexample. The theorem answers the **first question** in full.

In [§2](https://arxiv.org/html/2612.38255v1#S2) the authors take a prime q > 10³⁶ and set the number of hubs to q + 2. [Section 3](https://arxiv.org/html/2612.38255v1#S3) includes all those hubs as vertices. The new example has fewer vertices than the hubs alone in every graph in that stated range. Lean proves the comparison with q + 2 for every natural q > 10³⁶. Identifying q + 2 with the paper’s hub count is a direct reading of the paper.

Luo and Wu already gave counterexamples to Kriesell’s conjecture. The result here concerns their size. It does not determine the smallest possible order or the largest possible minimum degree. It makes no claim about uniqueness of tight cuts, uniqueness of edge witnesses or the quantitative bound on toughness after edge deletion in their Theorem 1.2.

## Meaning of the formal statement

For a vertex set S let c(G − S) count the components of the graph induced on the remaining vertices. The condition for t-toughness is t · c(G − S) ≤ |S| whenever c(G − S) ≥ 2. Exact toughness 1 means 1-toughness and failure at every larger real threshold. For a finite noncomplete graph this agrees with the paper’s minimum cut ratio. A complete graph cannot meet the exactness condition. Edge minimality is tested on every actual edge, with all vertices retained.

The proof gives a single graph with all the claimed properties. Removing any zero, one or two vertices leaves at most one component. The order ensures that vertices remain, so the remainder is connected. Some set of exactly three vertices disconnects it.

## Construction and proof outline

The proof develops the hub and path method of Luo and Wu. It uses finite choices of bijections followed by minimisation over a finite set of spanning subgraphs. The construction specifies a graph by these operations and requires no enumeration of its edge set in the proof.

1. **Count the vertices.** There are 8⁷ arrays of 4 × 4 endpoint hubs. For each such hub there are two ordinary path indices. There are also two special paths. The other hubs, called letters, consist of 8⁸ grid points, 2¹⁰ groups of twice 2¹³ reserved letters, and two extra letters. Thus there are 67,108,866 hubs and just as many paths. Each path contains two endpoints and 281 pairs of internal positions. The total order is (2²⁶ + 2) × (1 + 2 + 2 × 281) = 37,916,509,290.
2. **Control vertex cuts.** Start with the hubs forming a clique, disjoint paths, and edges called spokes from path positions to hubs. Each position has a spoke. A set of hubs marks its neighbours on each path. A path is active when it has a marked endpoint or two consecutive marks. The incidence design makes every nonempty proper hub set activate strictly more paths than its size. With equal numbers of hubs and paths this suffices for 1-toughness. Conversely, the same strict inequality is necessary in every 1-tough spanning subgraph. To see the obstruction, keep just those hubs and delete the marked positions of inactive paths. Those marks are isolated interior positions, so each creates one extra piece detached from the remaining hubs.
3. **Share positions safely.** On an ordinary path, a private pair of letters marks just one ordered consecutive pair among all ordinary paths, even allowing reversal or repetition. Grid lines use eight layers and seven coordinates, each constant or increasing with the layer modulo eight. For fixed path, endpoint incidence and lower layer, all choices of higher layer have the same left letter. Thus 112 grid pairs use 28 cells. Reserved group g uses cell g modulo 281. Different groups are incompatible with each other and with grid letters. Extra incidences separate incompatible letters on every ordinary path. Tests involving reserved letters have three separated copies. A reserved letter is excluded within one cell of its assigned location, so two letters together cannot block all three copies. The proof rules out unintended compatible pairs, including across cell boundaries.
4. **Preserve degree under minimisation.** Choose an inclusion-minimal 1-tough spanning subgraph. Deleting all hubs forces every path edge to remain and gives a cut attaining toughness 1. Strict expansion on a single letter forces its incidences on the special paths. A private pair must activate an ordinary path in addition to the two special paths, forcing both designated spokes. Eight letters of a line together with one endpoint hub force the corresponding endpoint spoke. These constraints give every vertex at least three neighbours. An ordinary endpoint has at most three, proving equality.
5. **Check connectivity.** An intact special path connects the surviving letter hubs. If both special paths are damaged by two deletions, all ordinary paths remain intact and shared reserved letters link them through intermediate paths. The forced spokes connect the surviving pieces and hubs in either case. Deleting the three neighbours of a degree-three vertex isolates it while another vertex remains.

## Lean declarations

All names below are in the namespace `D30X1`.

| Declaration | What it proves |
| --- | --- |
| `Frame.Grid.coassigned` | Compatible designated left and right letters sharing a cell form an assigned pair for the right letter’s block. |
| `Frame.Grid.intended` | Every compatible pair at consecutive ordinary positions, including test incidences, occupies the two intended positions of an assigned block. |
| `Frame.Grid.board_good` | The incidence structure satisfies the balance, coverage, privacy, expansion and line conditions used in the proof. |
| `Frame.Grid.vertex_count` | The vertex type has exactly 37,916,509,290 elements. |
| `kriesell_counterexample_three_connected` | On that type there is a minimally 1-tough graph with minimum degree and vertex connectivity both exactly three. |
| `smaller_example` | One existential statement includes the graph properties, exact size, the auxiliary inequality below 152,672,670,150 and the comparison with q + 2 for all natural q > 10³⁶. |

The four component and toughness definitions follow [The Formal Conjectures Authors, Mathoverflow 210811](https://github.com/google-deepmind/formal-conjectures/blob/d3dbc6f0a6e87ee69238d653b045db30ca5a6c63/FormalConjectures/Mathoverflow/210811.lean) under Apache 2.0. The construction and Lean proof were developed with Codex. The independent audit used a fresh compilation and separate Python checks.

## Verification and reproduction

The SHA-256 of `D30X1.lean` is `6305d6fd74273a5986fb1d34f017412d1c3725231735bea89de14bf6d8227c94`.

Use Lean and Mathlib v4.37.0-rc1. In a matching Lake project, compile the module `Dec26Conjectures.D30X1` with `lake env lean -o`, directing the object into a fresh directory under its module name. Put that directory first on `LEAN_PATH` inside the Lake environment and run `leanchecker -v Dec26Conjectures.D30X1`. Compilation and replay both exited successfully without warnings. The six axiom reports list only `propext`, `Classical.choice` and `Quot.sound`. Source and object hashes were stable across replay.

Run `python check.py` with Python 3.10 or newer and assertions enabled. The independent checker counts components by graph traversal and computes exact cut ratios on small graphs. It distinguishes the edge-minimal six-cycle from the nonminimal complete bipartite graph K₃,₃, which has toughness 1 and both minimum degree and connectivity 3. It also verifies all five nine-vertex examples listed by [OEIS A366756](https://oeis.org/A366756). All have minimum degree 2.

On all 6,561 covered frames consisting of two adjacent hubs and two four-vertex paths, direct cut tests and strict expansion agree in 5,041 positive and 1,520 negative cases. Separate checks verify the order, all nonempty subsets of one endpoint array, all one-coordinate layer comparisons, grid placements and station spacing. Deliberate errors in a code, placement or guard arrangement are detected. Python does not build the entire graph or enumerate its cuts. The general proof is in Lean.

## Prior art checked on 30 December 2026, New Zealand time

| Source | Finding |
| --- | --- |
| [arXiv record](https://arxiv.org/abs/2612.38255), web searches and [math.CO listings](https://github.com/ehijano/rss_fetch/tree/HEAD/rss_data/math.CO) | The record listed only v1. Searches by identifier, title, authors, order and problem terms, including the available 23–29 December listings, found the original family and related work. |
| [PALOMAR results](https://data.palomar-registry.org/api/v1/results?q=Kriesell) and Formal Conjectures [8738](https://github.com/google-deepmind/formal-conjectures/pull/8738), [9611](https://github.com/google-deepmind/formal-conjectures/pull/9611) and [10240](https://github.com/google-deepmind/formal-conjectures/pull/10240) | The relevant records include problem statements, a counterexample at toughness 4/3, and bounds or restrictions for regular graphs. These do not supply the requested example at toughness 1. |
| Public repositories, code, issues and pull requests | Screened FlareZ123/sniper, alvinhhh/solved-conjectures, meta1529-dev/lean-math-results, anaxia-research/anaxia-radar, lefttosolve2/open-math-agents, blakestone-x/math, 1337isnot1337/solved-conjectures, Matthew-Eucaristo/math-problems, rainwangphy/aftd, google-deepmind/formal-conjectures, dsj1984/whatssettled-data, lean4human and Ranbaixin. Related matches concerned other toughness thresholds, Hamiltonicity or a different conjecture about Steiner trees. |
| OEIS and Stack Exchange API | The small examples above do not qualify. MathOverflow 210811 asks about a different threshold and degree one. Its comments and answer list supplied no matching construction. |

**Search limit.** No public construction of this order or smaller satisfying all the conditions was found in the material examined. Some recursive repository listings were truncated. Targeted subtree checks and code searches supplemented them. The lean4human search covered the first 2,500 repositories ordered by update time. The searches cannot establish priority or exclude unindexed or newly announced work.
