# Dot products with the Petersen graph preserve locally irregular chromatic index 2

**Verdict: partial result.** The conjecture that every snark of girth at least 4 has locally irregular chromatic index 2 (Botler and Lomenha, arXiv:2612.37965, Conjecture 2) remains open. It is neither proved nor disproved here. What is proved, and checked in Lean 4, is a closure theorem: joining the Petersen graph to a cubic graph of index 2 by a dot product, along any two disjoint edges of that cubic graph, gives another graph of index 2.

I found no earlier statement of this theorem in the places listed below. That is not a claim to be first. The method is a finite gadget check, so the result is modest.

Lean file: `PmS01Fix.lean`, sha256 `3bcc92108d08fb6fdad55c7a3536e3fcba839e313270597c43530d2eb827679c`.

## The problem

A graph is *locally irregular* if adjacent vertices always have different degrees. The *locally irregular chromatic index* of G, written χ'irr(G), is the least number of colours in an edge colouring whose every colour class is locally irregular. One colour never works for a nonempty cubic graph, so 2 is the smallest possible value there.

The source defines a snark as a cubic bridgeless graph that is not 3-edge-colourable. Its Conjecture 2 reads: "If G is a snark with girth at least 4, then χ'irr(G) = 2." The source proves this for the flower, Goldberg, Loupekine, Blanuša 1 and Blanuša 2 families, and reports it for every such snark of order at most 20. A later public computation reports it up to order 24 (see `nahatav` below).

This work adds "connected" to the definition of a snark. The source leaves it unstated; see `disconnected_counterexample` below.

## Results

**The dot product used here.** Take a cubic graph G and two disjoint edges s0s1 and s2s3. Delete both. Take the Petersen graph and delete two adjacent vertices u and v. Join s0 and s1 to the two remaining neighbours of u, and s2 and s3 to the two remaining neighbours of v. This is Isaacs' dot product (1975) with the Petersen graph on the vertex-deleted side.

**Theorem 1** (`chiIrr_dotPetersen`). If G is cubic and χ'irr(G) = 2, then every such dot product has index 2. G need not be a snark, connected or of any particular girth.

**Theorem 2** (`GoodSnark.dotPetersen`). If G is a connected snark of girth at least 4 with index 2, then so is every such dot product.

**Corollary 3** (`PetersenDot.good`). Every graph obtained from the Petersen graph by repeating this step any number of times, with a free choice of disjoint edges each time, satisfies the conjecture.

| Other theorems in the file | Plain meaning |
|---|---|
| `splits_splice`, `isSnark_splice` | The general versions of Theorems 1 and 2, for any 4-terminal piece with the "absorbing" and "snark pole" properties defined in the file. |
| `p4_absorbs` | The Petersen piece has the absorbing property. |
| `p4_eq_petersen_minus_edge` | That piece really is the Petersen graph minus two adjacent vertices, with the terminals paired as described. |
| `petersen_good` | The Petersen graph is itself a snark of girth at least 4 with index 2. |
| `exists_good_snark` | The class in Corollary 3 has a member of every order 10 + 8n. |
| `counterexample_descends` | Contrapositive of Theorem 1: if the product does not have index 2, neither does G. It says nothing about whether G is a snark. |
| `counterexample_descends_in_class` | If G is a connected snark of girth at least 4 and the product does not have index 2, then G is already a counterexample. |
| `disconnected_counterexample` | The Petersen graph plus a separate 10-vertex cubic graph is bridgeless, triangle-free and not 3-edge-colourable, but does not have index 2. This is a remark on wording, not a disproof. |
| `bridged_counterexample` | A connected cubic graph on 22 vertices, triangle-free and not 3-edge-colourable, that has a bridge and does not have index 2. So "bridgeless" is needed. |

## Proof in outline

**Two colours.** Call the colours red and blue, and let d(x) be the number of red edges at x. In a cubic graph the blue degree is 3 - d(x). So a 2-colouring is locally irregular exactly when d(x) ≠ d(y) for *every* edge xy.

**What crosses the join.** Start from such a colouring of G. Give each new link the colour of the deleted edge at its end in G. No red degree in G changes. The Petersen piece now only sees two things for each deleted edge: its colour, and the red degrees of its two ends. A red edge has ends of degree 1 to 3, a blue edge has ends of degree 0 to 2, and the two degrees differ. That is 2 × 6 = 12 possibilities for each edge, so 12 × 12 = 144 in total.

**Filling the piece.** For each of the 144 states, some colouring of the 10 edges of the piece gives different red degrees along every edge of the piece and every link. Sixteen explicit fillings cover all states. They are the list `p4Wit` in the Lean file, and Lean checks the cover. This proves Theorem 1.

**Snark properties.** Suppose the product had a proper 3-edge-colouring. The piece has 8 vertices, so by parity each colour appears an even number of times on the four links. If the two links at the deleted edge s0s1 had different colours, the other two links would carry the same two colours. Putting back u and v and giving uv the third colour would then 3-edge-colour the Petersen graph, which is impossible. So each pair of links has a single colour, and putting back the two deleted edges 3-edge-colours G, a contradiction. (Lean replaces the parity step by a finite check.) The eight ends of the links are distinct, so no triangle crosses the join. The piece is connected and bridgeless, and a path in G that used a deleted edge can be rerouted through the piece, so the product is connected and bridgeless too. Theorem 2 follows, and Corollary 3 is an induction.

## Limits

- Only one direction of the dot product is covered: two edges are removed from G and two adjacent vertices from the Petersen graph. Removing edges from the Petersen graph and vertices from G is not covered, and the analogue of Theorem 1 is false there: a computer check found a cubic graph G of order 8 and index 2 for which such a product of order 16 does not have index 2.
- Theorem 1 needs G to have index 2. It gives no information when G has index 3.
- Many snarks are not of the form in Corollary 3, so this does not settle the conjecture.
- The orders 10 + 8n are not new. The source's two Blanuša families already have 8k + 10 vertices. The source builds those families from the same Petersen piece, attached in one fixed pattern. What is added is the free choice of edges and of the starting graph.
- Small members of the class in Corollary 3 are already covered by other public work. Order 18 gives only the two Blanuša snarks. Order 26 gives 105 different graphs, and 68 of them satisfy the hypotheses of one of the two averwyn theorems on bipartite index three and five listed below. The other 37 satisfy neither. All orders from 26 up lie beyond the computer checks.

## Prior art and credit

| Source | Relation to this work |
|---|---|
| F. Botler and W. Lomenha, *Locally irregular coloring of some cubic graphs*, arXiv:2612.37965 | Source of the conjecture. Covers five snark families. Its text does not mention dot products. |
| R. Isaacs, *Infinite families of nontrivial trivalent graphs which are not Tait colorable*, Amer. Math. Monthly 82 (1975) | The dot product, and the standard argument that it preserves non-3-edge-colourability. No novelty is claimed for that part. |
| `averwyn/snark-coloring-notes`, files `mixed-edges/cuts/Chain.md` and `mixed-edges/cuts/Twists.md` (December 2026) | **Closest earlier work found.** Chain.md joins copies of one fixed 26-vertex snark. Each join removes two edges on one side and two adjacent vertices on the other, which is a dot product, although the note does not use the name. It proves a stronger property for these chains: a 2-colouring in which the vertices seeing both colours induce paths of at most two vertices. Twists.md extends this to independently twisted joins and gets at least 2^(k-1) non-isomorphic snarks of order 24k + 2. These notes do not cover Petersen pieces attached to an arbitrary cubic graph. The present theorem does not imply their results. |
| `averwyn/snarks-bipartite-index-three` (December 2026) | Index 2 for triangle-free snarks that become bipartite after deleting three edges. This includes the Petersen graph, one of its two dot products of order 18, and 2 of the 105 graphs of order 26. |
| `averwyn/snark-coloring-notes`, file `independent-sets/index-five/IndexFive.tex` (December 2026) | A conditional, computer-assisted theorem for bipartite index five. Its hypotheses hold for 66 of the 105 graphs of order 26. |
| The same repository, `independent-sets/cutwidth/Width.tex` | Index 2 under a condition on a vertex order: gaps of at most six edges, and at most nine consecutive gaps larger than three. It cannot apply to a graph of order above 12 whose only edge cuts of size at most three isolate one vertex. |
| `averwyn/petersen-locally-irregular-coloring` (December 2026) | Generalized Petersen graphs of girth at least five. No dot products. |
| `nahatav/nontheorems`, file `problems/december-2026.md` (December 2026) | A computer check of the conjecture for every snark of girth at least 4 up to order 24, including all 14,059 of order 24. No infinite family. |
| B. Lužar, M. Maceková, S. Rindošová, R. Soták, K. Sroková and K. Štorgel, *Locally irregular edge-coloring of subcubic graphs*, arXiv:2210.04649 | Studies cubic graphs that need three colours and counts them by girth up to order 24. Its Conjecture 6.1 asks whether three colours suffice for all decomposable graphs of maximum degree 3. |
| B. Lužar, J. Przybyło and R. Soták, *New bounds for locally irregular chromatic index of bipartite and subcubic graphs*, arXiv:1611.02341 | Four colours suffice for every decomposable subcubic graph. |
| `So-Zes/subcubic-locally-irregular` (3 December 2026) | A proof with a Lean formalization that three colours suffice, which is Conjecture 6.1 above. See the next section. |
| `Caleshu/math-conjectures`, folder `ResearchNotes/SubcubicLocalIrregularity` (December 2026) | Also claims a proof of Conjecture 6.1. See the next section. |

These repositories describe their contents as AI-assisted or not refereed. Their proofs and computations were not fully checked here.

**Searches.** On 29 December 2026: GitHub repositories, code, issues and commits; file names in the main public repositories of AI-assisted conjecture work (some of those listings were truncated); the PALOMAR registry; MathOverflow and Mathematics Stack Exchange; several general web searches combining "locally irregular", "snark" and "dot product". arXiv:2612.37965 still showed only version 1. An index page for this conjecture in `Matthew-Eucaristo/math-problems` lists it as open. No dot-product result and no resolution of the conjecture was found.

## Withdrawn claim

An earlier version of this work also stated that a finite cubic graph of girth at least 5, with an independent set whose removal leaves a tree, has index at most 3. **That statement is withdrawn as a contribution and has been removed from the Lean file.** It is a special case of the three-colour theorem for every finite decomposable graph of maximum degree at most 3. The earliest public proof found is `So-Zes/subcubic-locally-irregular`, dated 3 December 2026, which includes a Lean formalization. `Caleshu/math-conjectures` also claims the theorem, and treats the same tree case assuming only that there are no triangles. Neither proof was rebuilt or fully checked here.

## Verification

**Lean.** Lean 4.37.0-rc1 with Mathlib `v4.37.0-rc1` (revision `31ce06ea`).
- The file compiles with exit code 0 and no warnings.
- The 13 theorems whose axioms are printed at its end, including every theorem named above, use only `propext`, `Classical.choice` and `Quot.sound`.
- `leanchecker` replayed the compiled module through the kernel with exit code 0.
- The hash was the same before and after these checks.
- There is no `sorry`, `native_decide`, added axiom or `set_option`.
- A separate audit file proves the exact edge set of the dot product as defined in Lean, and that the hypotheses of Theorem 1 can be met. It also restates Theorem 1 with four named vertices and the index written out in full.

**Independent programs.** Two separate Python programs were used. They support the theorem but are not part of its proof. The first uses only the standard library. It works from the definitions, and builds the Petersen graph as the Kneser graph K(5,2) instead of copying it from the Lean file.

| Check | Outcome |
|---|---|
| Petersen piece, for each of the 15 possible deleted edges | all 144 states filled |
| Petersen with Petersen, all 300 products (75 pairs of disjoint edges, 4 ways each) | all have index 2, are connected triangle-free snarks |
| 20 random chains of three products, orders 18, 26 and 34 | all 60 graphs have index 2 and are connected triangle-free snarks |
| 400 random cubic graphs of order 6 to 14 | 298 had index 2, and all 298 products had index 2 |
| The two counterexample graphs, read from the Lean file | both have the stated properties, and index 3 |

Controls that should fail, and do:

| Control | Outcome |
|---|---|
| Complete graph on 4 vertices | index 3, as known (the complete bipartite graph K3,3 correctly gives 2) |
| Piece with one edge removed | 14 or 16 states cannot be filled |
| Piece with terminals wrongly paired | 88 states cannot be filled |
| 300 products with wrongly paired links | none is a snark |
| Random cubic graphs of index 3 (102 of the 400) | 12 products still have index 3, so the hypothesis on G matters |

A second program was written for the audit without using the first one:

| Check | Outcome |
|---|---|
| All 27 connected cubic graphs of order 4 to 10 | 17 have index 2 and 10 have index 3 |
| Those 17, with every pair of disjoint edges and both pairings | in all 2,238 products, a fixed 2-colouring of G extends without changing any colour in G |
| The 16 fillings listed in the Lean file | cover all 144 states; dropping any one leaves a state uncovered |
| All 300 Petersen with Petersen products | index 2, connected triangle-free snarks |
| Graphs in Corollary 3, up to isomorphism | 2 of order 18, 105 of order 26 |

## Not checked

- MathSciNet, zbMATH, Google Scholar and paywalled papers.
- Full correctness of the averwyn, So-Zes, Caleshu and nahatav proofs and computations, and the PDF files in the averwyn repositories.
- Whether averwyn's remaining sufficient conditions cover any of the other products.
- The source's own computer check up to order 20.
- No human referee has reviewed this work. The proof, the Lean code and this report were produced with AI assistance.

## Reproduce

1. In a Lean project with toolchain `leanprover/lean4:v4.37.0-rc1` and a matching Mathlib, run `lake env lean PmS01Fix.lean`. It takes about 15 seconds and 1.7 GB of memory.
2. For the kernel replay, compile the file to an `.olean` on the Lean path and run `lake env leanchecker -v` followed by the module name.
3. The Python checks need no special data. They can be rebuilt from the definitions above, and the tables list the expected counts.
