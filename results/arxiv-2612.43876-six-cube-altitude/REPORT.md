# The altitude of the six-dimensional hypercube is five

**Result.** Every ordering of the undirected edges of Q₆ has a simple path of five edges with strictly increasing labels. An explicit ordering has no such path of six edges. Thus **f(Q₆) = 5**.

Shashanka Kulamarva, [Altitude of Hypercubes, §6 item 2](https://arxiv.org/html/2612.43876v1#S6.I1.i2), asks for the “Exact small values” and singles out “Determining f(Q₆) and f(Q₇)”. Theorem 5 and Lemma 11 leave four or five in dimension six. This settles the six-dimensional case and confirms the pattern d − 1 there. The joint question remains incomplete. This proof supplies neither the value at seven nor the value at eight.

## Why five edges are forced

Let N be the number of vertices. Keep both orientations of each edge, giving 6N directed edges. Give an edge the same label in both orientations and require distinct labels at each vertex. This even allows equal labels on disjoint edges.

In any set of directed edges, deleting the least-labelled outgoing edge at each nonempty tail removes at most N edges. Write L for this operation, H for deleting the greatest instead and R for reversal. Starting from the full set, form two sets by performing the following operations in the order printed.

* L, R, L, L leave at least 3N directed edges.
* H, R, H, R leave at least 4N directed edges.

They intersect since 3N + 4N > 6N. Fix a common edge vw, of direction j. The second construction gives a larger edge wz of direction k and a larger continuation beyond z. The final two deletions in the first construction leave **two** choices of smaller edge vu, each having a still smaller incident edge at u. Indeed, both deleted minima were present just after reversal, which certifies the continuation at their other endpoints. Choose direction i of vu different from k.

Along the resulting increasing walk the three middle directions i, j, k are distinct. Strict increase forbids immediate reversal. A repeated vertex would enclose an even subwalk, hence one of length two or four. Each four-step window contains all three distinct middle directions. It cannot toggle every bit an even number of times. This proves simplicity.

## Upper bound and fidelity

The upper bound is due to [Kulamarva, Theorems 5 and 15](https://arxiv.org/html/2612.43876v1). Use his eight parity classes on the first four coordinates, followed by directions five and six. Break ties by direction and then by the smaller endpoint. Incident edges have distinct tiers. Six increasing edges would force the first four into the initial eight tiers, where every increasing four-edge walk closes. This contradicts simplicity. The formal proof checks this finite property directly.

The formal vertices are six bits. A step toggles exactly one of six coordinates. An edge is specified by a vertex and direction, with reversal identifying its other presentation. The predicate Total requires equal labels under reversal and ties only for the same undirected edge. Ranking the 192 distinct labels produces a bijection onto the integers from 1 to 192 without changing any comparison. Conversely every source ordering gives such labels. Five describes the path from its middle and Six from its start. Both require all vertices distinct. Reversal symmetry justifies the two backward steps in Five. Any longer increasing simple path has a six-edge prefix.

| Lean result | Meaning |
|---|---|
| CubeSix.lower | Every proper weak ordering has an increasing simple five-edge path. |
| CubeSix.witness_total | The displayed refinement is a genuine edge order up to rank compression. |
| CubeSix.upper | The refinement has no increasing simple six-edge path. |
| CubeSix.altitude_six | Both quantified assertions hold, determining the altitude. |

## Prior art and significance

The substantive contribution here is the lower bound. The familiar estimates examined do not give it immediately. The search was bounded and establishes no priority.

| Source | Finding |
|---|---|
| [Kulamarva, arXiv:2612.43876](https://arxiv.org/abs/2612.43876) | Only v1 appeared in the submission history checked on 30 December 2026. The stated upper bound gives five. Lemma 11 gives four. A six-edge increasing trail alone need not contain a simple five-edge window. For example, in integer notation the trail 0, 4, 5, 7, 6, 4, 12 repeats 4 in both windows. Its edges can be labelled in traversal order. |
| [De Silva, Molla, Pfender, Retter and Tait, Lemma 3 and Theorem 5](https://www.math.cmu.edu/~mtait/increasingpathsEJC.pdf) and [Tait’s slides](https://www.math.cmu.edu/~mtait/increasingpaths.pdf) | The logarithmic bound rounds up to three. The stronger sufficient condition for length k in a connected graph of average degree d is **2ζₖ − k + 1 < d**, where ζₖ is the maximum number of edges induced by k vertices. In Q₆, ζ₅ = 5. A square with a pendant vertex attains five. Six would require K₂,₃ by bipartiteness, impossible since two distinct cube vertices have at most two common neighbours. The test becomes **6 < 6**, which fails. At k = 4 a square gives ζ₄ = 4 and the test succeeds. |
| [Buchanan, 2026 Cumberland abstract](https://calum-buchanan.github.io/talks/MonotonePaths-abstract.pdf) | Joint with Neal Bushaw, Van Magnan, Puck Rombach and Per Wagenius. The quantified extremal claim concerns four edges. The separate hypercube announcement supplies no dimensions or bounds. No matching paper, thesis result, slides or data giving five for Q₆ surfaced in the searches. The talk or unpublished work could overlap. |
| [Buchanan’s publications](https://calum-buchanan.github.io/), [dissertation](https://calum-buchanan.github.io/papers/Buchanan_Dissertation_Published.pdf), [Bushaw](https://thenealon.github.io/), [Rombach](https://puckrombach.com/), [Martinsson’s thesis](https://publications.lib.chalmers.se/records/fulltext/248704/248704.pdf), [Bucić et al., Theorem 1.2](https://mkwn.github.io/NLMPEOG.pdf) | Author and title searches included the five coauthors. The matching file on Buchanan’s public website tree was the abstract. Martinsson discusses the older cube bound. The general near-linear asymptotic estimate gives no explicit guarantee of five here. |
| [Caleshu’s AltitudeQ4](https://github.com/Caleshu/math-conjectures/tree/main/Conjectures/AltitudeQ4) | Gives the general product upper bound and small cases through dimension four. No six-dimensional lower bound located there. |
| Other searches | Checked arXiv metadata and text, web results, OEIS, PALOMAR JSON, MathOverflow and Math Stack Exchange via API, GitHub code and issues including pull requests. Queried the paper identifier, title and combinations of hypercube, altitude, increasing or monotone paths and Q6. Checked the sniper problem folders and issues, formal-conjectures tree and issues, and inventories for alvinhhh, meta1529-dev, anaxia-research, lefttosolve2, blakestone-x, 1337isnot1337, Matthew-Eucaristo, rainwangphy, dsj1984, lean4human and Ranbaixin. No matching proof found. Two recursive trees were truncated, lean4human was capped at 1,000 repositories and broad searches were sampled. These checks do not exclude unindexed or unpublished work. |

## Reproduction and limits

Source **HypercubeSix.lean**, SHA-256 `14ae3d2a5181b4619cd9b6955f9827dda5b8652fe45a2c317f1a597ed1b2eda0`. The hash matched before and after. In a Lean 4.37.0-rc1 environment with Mathlib, run `lean -o HypercubeSix.olean HypercubeSix.lean` in a clean directory, then include that directory first on LEAN_PATH and run `leanchecker -v HypercubeSix`. Both exited successfully in the independent review. No warnings or prohibited constructs appeared. Only `set_option Elab.async false` is used. All four axiom reports list only propext, Classical.choice and Quot.sound.

The independent Python check reconstructed adjacency by comparing binary tuples and enumerated increasing simple paths in both directions using the paper’s one-based class list. It found 256 five-edge paths and no six-edge path in the witness. One path is 0, 4, 5, 7, 23, 55. Direction order instead admits six. The same constructions in dimensions four and five gave maxima three and four, respectively. The check rejected repeated vertices, reversed increases, duplicate labels and missing edges. It also tested every five-direction pattern satisfying the proof’s conditions, checked both induced-edge maxima by translation to zero and sampled 32 seeded edge permutations. The universal lower bound rests on the formal argument. No exhaustive enumeration of edge permutations or human peer review is claimed.

The separate dimension-seven proposal would require a verified reduction from an avoiding edge ordering to the local constraints, including symmetry breaking, an exact encoding and a kernel-checked contradiction, plus the matching upper bound. Dimension eight would then need a verified restriction to a seven-dimensional face and the matching product upper bound. Neither extension is certified here.
