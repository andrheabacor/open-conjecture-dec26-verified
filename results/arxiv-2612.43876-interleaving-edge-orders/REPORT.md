# An optimal shuffle on the Cartesian product of a triangle and a pentagon

**Yes, interleaving can help.** On \(C_3\square C_5\), concatenating the two product lists from optimal factor orders gives a longest increasing path of five edges. A shuffle preserving every comparison within each list reduces that maximum to four. A separate lower-bound certificate proves that even unrestricted orders cannot do better.

## Question and scope

Shashanka Kulamarva asks in [*Altitude of Hypercubes*, §6, item 4](https://arxiv.org/html/2612.43876v1#S6.I1.i4), “can the construction be improved by interleaving the two orderings instead of ranking all G-edges below all H-edges?” We take interleaving in the strict sense of a shuffle of the **two complete lists** in [Definition 17](https://arxiv.org/html/2612.43876v1#Thmtheorem17), including the prescribed comparisons across copies.

One witness settles this existence question. The same item separately asks when equality holds in the product bound. No characterization, uniform saving or improvement for hypercubes follows here.

For a finite simple undirected graph, an edge order assigns distinct consecutive ranks. An increasing path has distinct vertices and strictly increasing edge ranks in its direction of traversal. Its length counts edges. The altitude \(f\) is the minimum over orders of the longest such length.

## The two lists

Use coordinates \((x,y)\) with \(x\in\{0,1,2\}\) and \(y\in\{0,1,2,3,4\}\). Each move changes exactly one coordinate along its cycle. Write \(ij\) for the undirected edge joining \(i\) and \(j\).

| Factor | Edge order | Vertex enumeration |
|---|---|---|
| Triangle | 01, 12, 20 | 2, 1, 0 |
| Pentagon | 01, 23, 12, 40, 34 | 4, 3, 2, 1, 0 |

In the triangle two adjacent edges can always be traversed in increasing order, and there are only three vertices. In the pentagon, avoiding three rising edges in either direction would force the comparisons of cyclically consecutive edge ranks to alternate all the way around an odd cycle. This is impossible. The displayed order has ranks 1, 3, 2, 5, 4 around the cycle, with no monotone run of four including across the wrap. Thus the factor orders are optimal with values two and three.

Let \(A\) list the triangle edges row by row in the indicated order of \(y\). Let \(B\) list all three copies of each successive pentagon edge in the indicated order of \(x\). Each list contains 15 distinct edges. Concatenation \(AB\) forces an increasing path to take its horizontal steps in a single row followed by its vertical steps in a single column. The bound of five is attained by
\[
(0,1),(1,1),(2,1),(2,0),(2,4),(2,3).
\]

Take the next unused edges successively in the following quantities.

| List | B | A | B | A | B | A |
|---|---:|---:|---:|---:|---:|---:|
| Edges | 9 | 2 | 3 | 4 | 3 | 9 |

The resulting order retains both lists on projection. It contains the four-edge increasing path
\[
(0,0),(0,1),(0,2),(1,2),(2,2)
\]
with ranks \(3,9,22,23\).

## Why five edges are impossible after the shuffle

Call the three vertical copies of a pentagon edge a bundle. Each bundle is a matching and is consecutive, so a path uses at most one of its edges. First come bundles 01, 23 and 12. Then come the first two horizontal edges in row 4, bundle 40, the remaining edge in row 4 and all of row 3, bundle 34, and finally rows 2, 1 and 0.

Split an increasing path according to its use of bundle 40.

- **From row 4 to row 0.** Only the first two horizontal edges of row 4 can precede the crossing. Only horizontal moves in row 0 can follow. To reach five edges would require two on both sides. Taking 01 then 12 in row 4 ends at \(x=2\). From this vertex in row 0, neither first step allows a second increasing step to a fresh vertex.
- **From row 0 to row 4.** At most one edge precedes the crossing, since row 0 has so far met only the initial bundle 01. At most the last horizontal edge of row 4 and a step to row 3 can follow. Row 3 is finished by then.
- **No crossing of bundle 40.** If bundle 34 is used, it ends the path since both incident rows are then finished. At most one earlier vertical step can reach those rows, since bundle 23 precedes 12 and the initial bundle 01 misses row 2. At most two horizontal steps fit in one triangle. If bundle 34 is also absent, the first three bundles allow at most two vertical steps because 01 and 23 are disjoint. All remaining steps lie in one triangle.

Thus the maximum is exactly four. This already proves a strict improvement over the sum of the optimal factor values. A proper four-edge colouring would not explain this bound. Four matchings on 15 vertices cover at most 28 of the 30 edges.

## Formal scope and independent checks

The primary Lean proof, `D30X6.lean`, establishes the improvement. Its `scan_spec` relates Boolean search to choosing a subsequence of the ordered edges in either orientation, extending only at the current endpoint to a fresh vertex. The first step records both endpoints. Testing existence at length \(k\) and absence at \(k+1\) suffices because longer paths have prefixes. The two `optimal` statements quantify over all permutations of the corresponding factor lists.

| Lean result in namespace `D30X6` | Meaning |
|---|---|
| `triangle_optimal`, `pentagon_optimal` | The displayed factor orders achieve the minimum maxima 2 and 3. |
| `shuffle_ok` | The new order is a permutation with both entire lists as its projections. |
| `original_length`, `improved_length` | The two maxima are 5 and 4. |
| `interleaving_improves` | All the preceding properties hold together, with a strict saving. |
| `lower_four`, `product_exact` in the self-contained extension `Compact.lean` only | Every permutation of the product edges has an increasing four-edge simple path, so \(f(C_3\square C_5)=4\). |

The extension includes the primary proof. It numbers the product edges, turns an avoiding permutation into distinct ranks, and derives a contradiction from order comparisons and forbidden increasing four-edge paths. Its generated proof uses `set_option Elab.async false`. The primary proof uses no option override. A SAT solver aided discovery. Neither proof requires trusting solver output.

Fresh Lean 4.37.0-rc1 compilation and independent kernel replay succeeded separately for both sources without warnings. All inspected axiom sets were contained in `propext`, `Classical.choice` and `Quot.sound`. Source hashes were unchanged.

| Source | SHA-256 |
|---|---|
| `D30X6.lean` | `5f51f86e8c28cbdb9f19b1a759687201f12265e961820433bb86266c7b3d1b64` |
| `Compact.lean` | `1f57a6ca7b64f4f6658e24dffbbba56650eff65956f1bc0da651ca25c9236a10` |

For an independent reproduction with Python 3.10 or later, run `python check.py`, `python lower.py` and `python context.py` in the directory containing the three scripts. The first builds adjacency from cycle membership and labels from Definition 17, then enumerates oriented simple vertex paths independently of the order. It checks all factor orders and finds three increasing five-edge paths before the shuffle, none after, and 18 increasing four-edge paths after. Controls include a reversed traversal, a repeated vertex, an out-of-order path, malformed lists and a valid shuffle that fails to improve the maximum.

The second search assigns a comparison to each pair of incident edges, forbids cyclic comparisons at a vertex and requires a descent on each oriented four-edge simple path. Every avoiding total order would induce such comparisons. Even these weaker local requirements are inconsistent. The same search accepts the displayed order when only five-edge paths are forbidden and rejects the concatenation under that condition. The third script independently recounts paths by processing edges in rank order and grouping paths by last vertex and visited set. It also checks the cases of the short argument above and the graph identification below.

## Context and credit

The question and the original concatenation are Kulamarva’s. The X6 proof author supplied the shuffle and Lean certificates. Independent review supplied the direct case argument, comparison searches and the following assessment of scope.

- T. C. Clark, B. Falvai, N. D. R. Henderson and C. M. Mynhardt, [*Altitude of 4-Regular Circulants* (2004)](https://doi.org/10.1080/09728600.2004.12088789), Proposition 12, already give results for grids and for products of cycles of lengths at least four. The triangle lies outside that cycle-product statement. The map \((x,y)\mapsto5x+3y\pmod {15}\) identifies this graph with the connected circulant of steps 3 and 5. It contains triangles, and their Conjecture 2 predicts altitude four. They mention small computations for related families. We make no priority claim for the numerical value. The certificate confirms this instance only.
- [Kulamarva’s Theorem 15](https://arxiv.org/html/2612.43876v1#Thmtheorem15) already gives strict subadditivity for the square of a four-cycle. In its displayed split, the relative order of directions 1 and 3 flips with the parity of the other factor. The present construction preserves all fixed comparisons. [Caleshu’s hypercube project](https://github.com/Caleshu/math-conjectures/tree/main/Conjectures/AltitudeQ4) also discusses concatenation and hypercube bounds.
- The existential question alone admits small examples. As a scale check, on \(P_3\square P_3\) take both edge orders 01, 12 and both vertex enumerations 2, 1, 0. Taking 1 from \(A\), 5 from \(B\), 5 from \(A\), then 1 from \(B\) gives maximum three in place of four. This supplementary review example was checked by two Python enumerations in `context.py`. It is outside the Lean statements. The unrestricted grid altitude was already covered by the 2004 paper.

### Prior-art search, 30 December 2026

| Source | Coverage |
|---|---|
| [arXiv record](https://arxiv.org/abs/2612.43876) and article | Only v1 was listed. The comments describe length and figures. The product question appears in the concluding section. |
| Literature, web, OpenAlex and indexed OEIS pages | Paper identifier, title, author, altitude, increasing paths, shuffles, products, grids, prisms and circulants. The closest older work located is discussed above. |
| MathOverflow and Mathematics Stack Exchange via the API | Identifier, hypercube altitude and edge-ordering searches yielded no matching question or answer. |
| GitHub | Code, issues and pull requests, including FlareZ123/sniper problem folders and issues, google-deepmind/formal-conjectures and Caleshu/math-conjectures. |
| Further public project inventories and PALOMAR | Checked alvinhhh/solved-conjectures, meta1529-dev/lean-math-results, anaxia-research/anaxia-radar, lefttosolve2/open-math-agents, blakestone-x/math, 1337isnot1337/solved-conjectures, Matthew-Eucaristo/math-problems, rainwangphy/aftd, dsj1984/whatssettled-data and public repository listings for lean4human and Ranbaixin. Queried the PALOMAR results API by identifier, title, author and topic. |

No earlier solution preserving both complete product lists was located. Search results and repository inventories were bounded. Two large recursive trees were truncated, selected subtrees were checked separately, and the lean4human inventory was capped at 500 entries. A filename search can miss a proof embedded in an unrelated file. This review does not establish priority, exhaust unpublished computations or substitute for human peer review.
