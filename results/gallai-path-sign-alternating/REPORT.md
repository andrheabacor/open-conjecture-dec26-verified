# Gallai's path decomposition bound for sign-alternating bipartite graphs

**Verdict: PARTIAL.** Erdos problem 583 (Gallai's conjecture) stays open. Lean 4 proves the strong bound
`floor(n/2)` for a class of bipartite graphs and several named subclasses, and proves that the class is
strictly larger than the biconvex bipartite graphs.

- Date: 29 December 2026. Lean `v4.37.0-rc1` with Mathlib.
- Lean file: `PmL1.lean`, 1,880 lines, namespace `Dec26.PmL1`
- SHA-256: `e1cddaa24f7437f0e90d24592ea263bf4fdc371c3db75c839c94a863685e4910`
- Source: google-deepmind/formal-conjectures, `FormalConjectures/ErdosProblems/583.lean`, `erdos_583`: every
  connected graph on n vertices has an edge partition into at most `ceil(n/2)` paths. `IsDecomposition` and
  `IsPathSubgraph` are identical to the source at commit `01fdb69a`, where `erdos_583` is tagged `research open`.
- Written and checked by AI (Claude). No human mathematician has reviewed it.

## Main theorem in plain English

Write a bipartite graph as a 0/1 table (rows are one side, columns the other). Suppose the rows and columns can
be ordered, and the 1s given signs + and -, so that signs alternate along every row and every column. Then the
graph splits into at most half as many paths as it has vertices. Connectivity is not needed. In Lean the
positions only have to be distinct within each neighbourhood.

## What is proved (axioms: `propext`, `Classical.choice`, `Quot.sound`)

| Lean name | Meaning |
|---|---|
| `pathDecomp_signAlternating` | `floor(n/2)` for every sign-alternating bipartite graph |
| `pathDecomp_oddGap` | same, when consecutive neighbour positions always differ by an odd number |
| `pathDecomp_laminar` | same, when one side's neighbourhoods are pairwise nested or disjoint |
| `pathDecomp_forestBlowup` | same, when each vertex of any forest is replaced by an independent set of any size |
| `pathDecomp_oddBlowup_evenCycle` | same for even cycles, every part size odd, sizes may differ |
| `IsSignAlternating.oddBlowup` | the class is closed under blow-ups with odd part sizes |
| `IsSignAlternating.glue`, `pathDecomp_glue` | the class is closed under gluing two members at one vertex |
| `IsBiconvex.isLocallyBiconvex`, `IsLocallyBiconvex.isOddGap`, `IsLaminarBipartite.isOddGap`, `isOddGap_forestBlowup`, `IsOddGap.isSignAlternating` | the inclusions |
| `wheelGraph_isOddGap`, `wheelGraph_not_isBiconvex` | a 9-vertex graph with odd gaps that is not biconvex under any labelling |
| `hexagon_isSignAlternating`, `hexagon_not_isOddGap` | C6 is sign-alternating but has no odd-gap labelling |
| `spider_isLaminarBipartite`, `spider_not_isBiconvex` | a 7-vertex laminar graph that is not biconvex under any labelling |
| `erdos_583_signAlternating`, `_oddGap`, `_laminar`, `_forestBlowup`, `_biconvex` | the same with the literal `erdos_583` conclusion |

So biconvex < odd gap < sign-alternating, both strict whatever labelling is used.

## Proof idea

1. Insert edges in order of `f(u)+f(v)`. Along an increasing walk each side only moves up, so walks are paths.
2. Direct each edge by its sign, so in and out alternate at every vertex. Then each vertex needs at most one path
   start, counting both the orientation and its reverse, so one of the two uses at most `floor(n/2)` paths.
3. Odd gaps give the sign "parity of `f(u)+f(v)`".
4. Laminar: order the points so every set is an interval, and place each set at its depth.
5. Forest blow-up: remove one edge, tile the two halves with blocks, then shift the two sides of one half separately.
6. Gluing: shift one graph so its neighbours of the shared vertex come after the other's; flip its signs if needed.

The core argument is short (about half a page on paper).

## Limits

- Nothing is proved for general graphs, or for all bipartite graphs. An informal counting argument (not in Lean)
  shows almost all bipartite graphs are not sign-alternating.
- Many members were already covered by known results: at most one even-degree vertex (Lovasz), even-degree vertices
  inducing a forest (Pyber), 2-degenerate, planar, small block degree. The three small witnesses only show
  strictness; their path bounds are not new.
- Complete bipartite graphs were known, often with a better number: Constantinou and Ellinas (2017) give exact minimum
  decompositions in three of four parity cases.
- Some forest blow-ups also follow by cutting the graph into complete bipartite pieces and using their result, for
  example many cases of four large even parts in a row. We see no such shortcut for long chains or general trees with
  unequal even parts.
- Closure under gluing suggests that a graph is sign-alternating when all its blocks are. That is not formalised.
- Not proved: convex (one-sided) bipartite graphs, and cycle blow-ups with even part sizes.

## Prior art (checked 29 December 2026)

| Source | Relation |
|---|---|
| 1337isnot1337/solved-conjectures, uniform independent blow-ups (14 Dec, no Lean; read in full) | **Nearest result.** `p(Q[m]) <= m p(Q)` when all parts have the same size m, and `p(C[m]) = m+1`. This already gives forest and even-cycle blow-ups with EQUAL parts. Unequal parts are not covered |
| science-prince/ai-math-research-2026, "balanced directed fibre tracks" (22 Dec, paper proof) | **Nearest method.** Also pairs in-edges with out-edges at each vertex along an acyclic order. Its class needs fibres that are even cliques or have all internal degrees odd, so it is different. The same repository has exact counts for some doubled graphs |
| Constantinou and Ellinas, J. Comb. Optim. 2017 | minimum decompositions of complete bipartite graphs |
| xiaoyuyu6420/gallai-path-decomposition | exact `p(K_{4,n})` for odd n, clique chains |
| Justin Williams, gallaiatlas.com (Dec 2026 preprints) | block degree at most 9, large girth, cut-vertex formulas, `131n/200` in general. No blow-up or matrix-order class listed |
| jeroen11dijk/erdos-583 | Lean: Lovasz, Pyber, cacti, gluing at a cut vertex |
| Balllvin/no-more-guessing, tanoy2k/erdos-583-lean4-bounds, lefttosolve2/open-math-agents | Lean: small degree, small order, few even vertices, forests, cycles joined by bridges |
| AlexxRussell, zxcipo753, hapybeing, truth-mines, palmentropyc | general or asymptotic bounds with weaker constants or error terms; maximum degree 6 |
| Chen and Wu, arXiv 2310.11189 and 2310.11704 | Cartesian products (abstracts read) |
| arXiv 2409.06298; 2510.12806 | Levi graphs; Eulerian graphs with a `3n/5` bound |

We found no earlier statement for biconvex, laminar, odd-gap or sign-alternating graphs, or for forest blow-ups with
unequal parts. "Not found" is not "first", and because the proof is short parts may be folklore.

## Independent checks

- Author's Python: all 104,522 alternating {0,1,-1} matrices of sizes 2x3, 3x3, 3x4, 4x4, and 11,000 random structured cases.
- Reviewer's separate Python, with a different construction: 6,000 random sign-alternating graphs up to 28 vertices;
  all 40,835 supports of alternating matrices in five sizes up to 4x4 (531 also compared with the exact path number);
  4,000 random forest blow-ups, 2,001 of them with every degree even. No failures.
- The three strictness examples were confirmed by searching labellings, without using the ones in the proof.
- Controls: a flipped sign is rejected, a triangle needs 2 paths (more than `floor(3/2)`), and closed walks, missing
  edges and repeated edges are rejected.

## Verification

- `lake env lean PmL1.lean`: exit 0, no warnings. `leanchecker -v` replay of the compiled module: exit 0.
- No `sorry`, `admit`, `native_decide`, `axiom`, `unsafe`, `implemented_by`, `extern`, `set_option` or bare `import Mathlib`.
- Not done: Mathlib was not replayed, no second kernel, not compiled inside formal-conjectures, no human expert review.
