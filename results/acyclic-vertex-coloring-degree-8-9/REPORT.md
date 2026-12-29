# Acyclic vertex colouring from lists of 20 colours at degree eight and 25 at nine

**Result.** Let D ≥ 5 be an integer and let G be any finite simple graph in which every vertex has degree at most D. Give each vertex v an arbitrary set L(v) of

**B(D) = ⌊(D+1)²/4⌋ distinct colours.**

One can choose a colour from each vertex’s own list so that adjacent vertices receive different colours and every cycle uses at least three colours. In particular **20 suffice at D = 8 and 25 at D = 9**. Identical lists give the ordinary colouring statements. Larger lists can be reduced to the specified size.

**Assessment.** All four review gates pass for the improvement at eight and nine. The research goal was “One clean improved universal bound”. [Kostochka and Stocker (2011), Theorem 4.2](https://kostochk.web.illinois.edu/docs/2012/amc11s.pdf#page=6) give B(D)+1 colours, hence 21 and 26. They state an algorithm for ordinary colouring. Their count also works with separate lists of that size because at each step it excludes at most B(D) colours. The improvement here concerns existence. It gives no running-time guarantee and determines neither optimum. No published question asking for this exact formula was identified. This is a partial result on bounded-degree colouring.

## Formal statements and interpretation

| Theorem | What it proves |
|---|---|
| `D30S2Even.acyclic_list_even` | For any natural m ≥ 3 and every degree less than 2m+1, lists of m(m+1) colours suffice. Take m = 4 for eight. |
| `D30S2Even.acyclic_twenty` | Every graph as above with degree at most eight admits such a colouring into a common palette of 20. |
| `D30S2.acyclic_list` | For any natural m ≥ 3 and every degree less than 2m, lists of m² colours suffice. Take m = 5 for nine. |
| `D30S2.acyclic_sixteen` | Degree at most seven permits the common palette of 16. Stronger bounds are known. |

Both list theorems quantify over finite vertex types, simple graphs and an arbitrary nonempty colour type. The palette need not be finite. The finite lists have exactly the stated cardinality. Decidable equality and adjacency are available classically. The bound is pointwise, so isolated vertices, disconnected graphs, smaller actual maximum degree and the empty graph are covered. The only extra empty-palette case would have no vertices and is trivial outside the statements.

The two definitions of `Acyclic` agree. Its first clause requires properness on the selected set A. Its second forbids any nonempty subset using at most two colours in which every vertex has two distinct neighbours within the subset. A bicoloured cycle supplies such a set, even with chords. Conversely, in the finite induced subgraph on such a set, take a longest simple path. Its endpoint has a neighbour other than its predecessor. That neighbour must be earlier on the path, closing a cycle. The final theorems set A to all vertices. This equivalence is a mathematical explanation, without a separate formal translation to walks.

## Why one fewer colour works

The proof uses the rainbow partial colouring of Kostochka and Stocker. Choose a largest properly and acyclically list-coloured set A for which every uncoloured vertex sees distinct colours among its neighbours in A. Call these its old colours. If a colour in an uncoloured vertex’s list is absent from the old colours at that vertex and all its uncoloured neighbours, it can be used immediately. The outside condition is preserved and no new bicoloured cycle is possible, since the new vertex has no two equally coloured old neighbours.

Suppose no such move exists. Let b be the largest number of old neighbours of any uncoloured vertex. At a vertex x attaining b, the closed neighbourhood among uncoloured vertices has at most D+1−b members. Their old colours must cover L(x). Consequently

B(D) ≤ b(D+1−b) ≤ B(D).

Every inequality is tight. Each member has b old neighbours and the corresponding old colour sets partition L(x). This holds at every maximizer. Write D+1 = 2m+t with t equal to zero or one. Then b is m or m+t and the closed neighbourhood has at least m vertices. The maximizers are closed under uncoloured adjacency and induce minimum degree at least m−1 ≥ 2.

Direct a shortest cycle in that induced graph. Give each cycle vertex any old colour of its successor. Its own old neighbours cannot have that colour, and among adjacent uncoloured vertices only its successor can already see it. Distinct cycle vertices adjacent or sharing an **uncoloured** neighbour are at most two steps apart around the cycle, by a chord or two-edge shortcut argument. Their successors are also within two steps and have disjoint old colour sets by the partition property. The formal proof minimizes the size of a nonempty set closed under adjacent successors with no immediate reversals. Restriction to the image forces injectivity, and a forbidden shortcut would give a smaller such set.

These simultaneous choices are proper and preserve the outside condition. On a new bicoloured cycle each new vertex would need two neighbours of the same colour. Two old neighbours are impossible by the original outside condition, and two new ones by the distance-two check. Thus each has exactly one new neighbour on that cycle. The two endpoints of this new edge would each have to be the other’s successor, an immediate reversal. The contradiction proves maximality was possible only with all vertices coloured. This step handles equality without changing any previously assigned colour.

## Prior art and finite degrees

| Source | Relevance to this result |
|---|---|
| [Fertin and Raspaud](https://dmtcs.episciences.org/articles/3450) and [Kostochka and Stocker](https://doi.org/10.26493/1855-3974.198.541) | The earlier D(D−1)/2 bound for D ≥ 5 gives 28 and 36. The later B(D)+1 bound gives 21 and 26. |
| [Lists at five and six](https://doi.org/10.1016/j.disc.2019.07.001), [ordinary degree seven](https://link.springer.com/article/10.1007/s00373-020-02254-w), [lists through seven](https://link.springer.com/article/10.1007/s10114-022-0097-7) | The degree-seven ordinary bound is 12. Wang, Miao, Li and Liu report 13-choosability. Even taking the abstract’s strict list inequality literally, 14 suffice. No novelty is claimed at five through seven. |
| [Cai, Wang and Yu, 2019](https://api.zbmath.org/v1/document/7144851) | The summary requires D ≥ 11 and girth at least 2D. The bound is 9D. |
| [Gonçalves, Montassier and Pinlou, 2020](https://www.lirmm.fr/~pinlou/pdf/gmp20.pdf) | Sections 3 and 4 give general bounds with a list extension. See the finite calculation below. Theorem 2 with γ = D gives ⌈D(1+√(2D+4))⌉, hence 44 and 52. A smaller γ cannot cover every graph, as shown by the complete bipartite graph K(2,D). |
| [Kirousis and Livieratos, 2021](https://arxiv.org/abs/2111.02352) and [2022, version 7](https://arxiv.org/abs/2202.13846) | Both records are withdrawn. The second cites errors in Lemmas 5 and 14. Neither abstract supplies a usable threshold at eight or nine. |
| [Bradshaw, 2022](https://doi.org/10.1002/jgt.22827) and [Acyclic Colorings of Graphs with Obstructions, 2025](https://doi.org/10.1137/23M1556162) | Asymptotic order and forbidden-subgraph results do not supply the two finite unrestricted guarantees in the material reviewed. |
| [Peng and Wu, 2026](https://doi.org/10.5281/zenodo.25021314), [version 1.0.0 manuscript](https://github.com/zxcipo753/online-pattern-paintability/blob/v1.0.0/paper.tex) | The acyclic vertex painting theorem is asymptotic. Even the edge term Dz²/k in its displayed sufficient load estimate would require Dz²/k ≤ z−1, hence k ≥ 4D for z > 1. This alone exceeds 20 and 25. It limits that estimate, not what a painting strategy might achieve. |

### Correction to the initial comparison

The earlier comparison only used the simplified formulas. Set A = D^(4/3). The two strict upper bounds in the 2020 paper are 1.5A+5D−14 for D ≥ 24 and 1.5A+D+8A/(D^(2/3)−4)+1 for D ≥ 9, the latter threshold given explicitly in §3.2. The smaller applicable expression first beats B among degrees 8–37 at 37, giving 355 against 361. At 36 it gives 344 against 342. For the second expression F, the ratio (F−D/2)/D² decreases for D ≥ 37 and is already less than 1/4 there, so F < B(D) throughout that tail. For graphs of smaller actual maximum degree one can adjoin a disjoint star of degree D.

**The crossover at 37 is not a record threshold.** [Remark 13](https://www.lirmm.fr/~pinlou/pdf/gmp20.pdf#page=10) reports 194 at degree 27 against B(27) = 196. Direct substitution of the displayed α = 0.225 and X in equation (4) gives about 194.0064, so rounding that evaluation up yields 195. Either value beats 196. The calculation below avoids relying on that rounding.

In the §3.1 record polynomial take an integer s = αD^(4/3) for the number of highest ranked distance-two vertices, breaking ties consistently and taking all if fewer exist. With x = 1/y, rounding the square count **up** gives the sufficient cost

R = D + s + y + ⌈D⁴/(8s)⌉/y + D(D−1)⁴/(2y³).

This is their Q(x)/x before fixing X. The following are independent parameter choices in the published argument, not a published table or additional Lean results.

| D | B(D) | s | y | ⌈R⌉ |
|---|---|---|---|---|
| 8 | 20 | 6 | 15 | 38 |
| 9 | 25 | 7 | 17 | 44 |
| 22 | 132 | 22 | 57 | 136 |
| 23 | 144 | 24 | 61 | 144 |
| 24 | 156 | 25 | 64 | 152 |
| 27 | 196 | 30 | 74 | 177 |
| 36 | 342 | 44 | 108 | 254 |

The same test gives a tie at 23 and strictly better bounds for every D from 24 through 36. To check the other side, drop the rounding, minimize over real s > 0 by the arithmetic–geometric mean inequality and put y = 2t². The resulting lower bound is f(t) = D + 2t² + D²/(2t) + D(D−1)⁴/(16t⁶). Since f″ ≥ 4, each rational u > 0 gives a global lower certificate f(u)−f′(u)²/8. Exact rational evaluation places these certificates above B(D) for D = 8 through 22. This comparison concerns only that record polynomial. It gives no lower bound on the colouring number itself. In particular there is no assertion of priority throughout 8–22.

## Independent checks and reproduction

The two supplied SHA-256 hashes matched before and after fresh compilation and replay.

| Module | SHA-256 |
|---|---|
| `Dec26Conjectures.D30S2` | `0ed38be07273a25933caa1306a6bf868e1aaa8e9707e02a971dfdbcf136fb7d4` |
| `Even` | `e1e76472b4627dc388ca1679bc5c14b69c3506f963d21ae9fa9a799218e1d762` |
| `Single` (review adaptation) | `82e5f5f55e5733d7c7621be41bf9791b60f6ce9bc71d40dfd6fc3bc996c28dd4` |

The two submissions are independent modules with parallel definitions. **Lead with the even theorem** for the tighter degree-eight example, and use the odd theorem for degree nine. Neither original module proves both cases alone. As a separate packaging check the reviewer generalized the even proof to D+1 = 2m+t, 0 ≤ t ≤ 1, with list size m(m+t). The resulting standalone `S2ParityCheck.acyclic_list_all` states the floor formula directly. It uses the author's cycle argument. The first scratch check used an unavailable tactic for the final identity. Using the already imported arithmetic tactic resolved that issue. No submitted source was changed.

All three final modules compiled with no warnings under Lean 4.37.0-rc1. Their five public theorem checks printed exactly `[propext, Classical.choice, Quot.sound]`. No prohibited declarations or option changes were found. Each fresh object was independently replayed with exit status zero. To reproduce in a matching Mathlib environment, check each source hash, compile each module with `lake env lean -R <source-root> -o <output>/<module-path>.olean <source>`, preserving its module layout. Put the fresh output first on the Lean search path, run `lake env leanchecker -v <module>` for each module, and compare hashes again. The scripts below need Python with assertions enabled. The graph check used NetworkX 3.4.2.

- `graphs.py` compares all nonempty internal-minimum-degree-two subsets against explicitly enumerated simple cycles for all labelled graphs through five vertices and every assignment of three named colours. Of 254,254 pairs, both definitions accept 34,762. The two approaches also agree on the forbidden-set relationship before colouring. Tests at D = 5 through 10 cover the empty graph, a three-colour square, complete bipartite graphs with varying lists, and deliberately invalid edge colours, list choices, list sizes, missing vertices, excessive degrees, outside repeats and alternating squares.
- The tight fixtures start with a regular uncoloured core of degree D−b and b uniquely coloured leaves at each core vertex. Each core list contains precisely the visible old colours. Both orientations and all successor choices on a selected shortest cycle were tested for (D,b) = (5,3), (6,3), (6,4), (8,4), (8,5), (9,5). All 12,824 extensions passed. With one extra edge joining old leaves, making two adjacent vertices point at each other creates a bicoloured square in every fixture. This control fails as intended.
- `tally.py` independently counts accepted assignments by colour-class sizes and bipartite forest counts and rechecks the hashes. `finite.py` reproduces the finite comparisons with exact rational witnesses and controls on both sides of the threshold. The earlier `bounds.py` was rerun for the simplified comparison only.

## Scope of the search

The review reused the earlier citation, repository, PALOMAR and numerical notes after matching both hashes. It independently read the original benchmark, the 2020 polynomial and list extension, the relevant 2026 painting argument, withdrawal notices and several later abstracts. Additional searches covered English and selected Chinese terms, OpenAlex, zbMATH, DataCite, indexed arXiv and OEIS material, and GitHub repositories, issues and pull requests. The [formal-conjectures item on Erdős 797](https://github.com/google-deepmind/formal-conjectures/pull/6340) concerns asymptotic bounds. The [planar list problem](https://github.com/google-deepmind/formal-conjectures/pull/11867) is restricted to a different class.

No equal or stronger unrestricted result for eight or nine was located. This is a bounded search. Some repository trees were truncated, some DataCite queries timed out, the Stack Exchange API was throttled, and the SSRN copy could not be inspected. There was no Stack Exchange question underlying this target. No complete full-text, non-English, private-branch or human referee review, rebuild of Mathlib, verification of all outside proofs or search over every possible improvement to their techniques was performed. The numerical and graph checks supplement the formal proofs.
