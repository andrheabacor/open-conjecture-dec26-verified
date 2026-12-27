# F8: star edge colouring, `st'(G) ≤ Δ² − Δ + 1`

**Verdict: PARTIAL.** The conjecture "Δ = 3 ⇒ 6 colours" is neither proved nor disproved here. This module proves the universal bound `st'(G) ≤ Δ² − Δ + 1` in Lean 4 for every finite simple graph and every finite loopless multigraph with maximum degree at most Δ (where Δ ≥ 3).

> Every finite graph, and every finite loopless multigraph, of maximum degree at most Δ, where Δ ≥ 3, has a star edge colouring with Δ² − Δ + 1 colours. The bound was known for bipartite graphs (Melinder 2020), whose recursion, following Wang, Wang and Wang, we build on. In the sources searched up to 27 December 2026 we found no earlier statement for all graphs. For 4 ≤ Δ ≤ 13 it is smaller than every explicit bound found: 13 instead of 14 at Δ = 4, 21 instead of 37 at Δ = 5, 31 instead of 56 at Δ = 6. Combining published tools would give about 29 and 34 in the last two cases. The case Δ = 3 reproves the 7 colours of Dvořák, Mohar and Šámal. For Δ ≥ 14 the bound of Cai, Yang and Yu is better. Formally verified in Lean 4.

## Result

For every finite simple graph with maximum degree at most Δ, where Δ ≥ 3,

> **st′(G) ≤ Δ(Δ−1) + 1 = Δ² − Δ + 1.**

The proof covers loopless multigraphs too. Every constant is explicit and nothing is assumed about the graph beyond finiteness.

| Δ | Best explicit universal bound found | This work | Status |
|---|---|---|---|
| 3 | 7 (Dvořák–Mohar–Šámal 2013); a 2025 paper claims 6, see below | 7 | reproof (not new) |
| 4 | 14 (Wang–Wang–Wang, AMC 2019) | **13** | smaller than stated |
| 5 | 37 via the strong chromatic index; Cai–Yang–Yu formula gives 44 | **21** | smaller than stated (~29 combined) |
| 6 | 56 via the strong index (PALOMAR-2026-12-25-000056) and via Cai–Yang–Yu; 57 in arXiv:2609.33945 | **31** | smaller than stated (~34 combined) |
| general | `⌈2Δ^{3/2}(1/Δ+2)^{1/2}+2Δ⌉ = ⌈2Δ√(2Δ+1)+2Δ⌉` (Cai–Yang–Yu 2019, confirmed from abstract); `⌈16(Δ−1)^{3/2}⌉` for Δ ≥ 7 (Liu–Deng 2008); `Δ·2^{O(√log Δ)}` with no explicit constant (DMS) | **Δ²−Δ+1** | smaller than explicit formulas for 4 ≤ Δ ≤ 13 |

At Δ = 13 the comparison is 157 against 162. At Δ = 14 it is 183 against 179, so Cai–Yang–Yu (2019) is smaller from Δ = 14 onward.

### Credit, related work, and limits of comparisons

- **Recursion credit:** The bound `Δ² − Δ + 1` was already known for **bipartite** graphs (Melinder, 2020 thesis), using the same recursion following Wang, Wang and Wang (2018, 2019). The substantive new content here is class 2 graphs (requiring Δ + 1 colours for an ordinary edge colouring), the exceptional `K_{2Δ−1}` case, and loopless multigraphs.
- **Sparrman (2022):** [Sparrman's 2022 thesis](https://liu.diva-portal.org/smash/get/diva2:1694555/FULLTEXT01.pdf) gives bounds for complete multipartite graphs and remarks that any graph can be split into bipartite pieces and Melinder's bound applied, without stating a maximum-degree bound for general graphs.
- **Combined published tools:** Published tools (partition inequality of Wang–Wang–Wang 2018, Petersen 2-factors, Vizing matchings, Brooks' bound) combined with 14 at Δ = 4 give about **29** at Δ = 5 and about **34** at Δ = 6 (optimistic estimates computed in [`REVIEW.md`](REVIEW.md); no source stating those numbers was found).
- **Search limits:** "Best explicit universal bound found" reflects the bounded search documented in [`REVIEW.md`](REVIEW.md), not proof of worldwide priority. No human expert has refereed this work.

## Two problems with the statement given in the task

1. **Path length.** The initial brief forbade two-coloured paths with *three* edges. That is strong edge colouring, for which K₃,₃ needs 9 colours, so neither 6 nor 7 could hold for Δ = 3. The standard definition (Liu–Deng, DMS, Lei–Shi survey) forbids two-coloured paths and cycles with **four** edges. The Lean file uses the standard definition. The theorem `three_edge_version_fails` proves that the three-edge version already fails with 8 colours on K₃,₃.
2. **The same slip is in `formal-conjectures` PR #11643** (open, not merged when read; independently confirmed at head `cdfffc34` in [`REVIEW.md`](REVIEW.md)). Its definition uses `p.length = 3`, so its "6 colours" and "7 colours" statements are both false as written. Nothing was posted there.

## Lean

- File: [Dec26Conjectures/F8StarEdgeClaude.lean](../../Dec26Conjectures/F8StarEdgeClaude.lean) (3,399 lines, 165,722 bytes)
- SHA-256: `cf6816bacc9b314bc4facacc95267614631d14efae38842feb30f91e8e1bd084`
- Prover run: `lake env lean Dec26Conjectures/F8StarEdgeClaude.lean` (`LEAN_NUM_THREADS=2`), exit 0, no errors, no warnings, 29.2 s, peak physical memory **1,747 MiB (~1,832 MB) for a single process**.
- Independent 4-gate audit ([`REVIEW.md`](REVIEW.md)): `LEAN_NUM_THREADS=1`, exit 0 in 33.2 s (1,881 MB whole-process-tree peak with a 1,550 MB hard working-set limit on `lean.exe`; an uncapped tree measurement crossed 2,003 MB, a resource note that does not affect correctness), `lake env leanchecker -v Dec26Conjectures.F8StarEdgeClaude` exit 0 in 60.9 s (824 MB tree RSS), all 63 named theorems strictly standard axioms (`61` `[propext, Classical.choice, Quot.sound]`, `1` `[propext, Quot.sound]`, `1` none), and `Fidelity.lean` textbook equivalence proofs for simple graphs and multigraphs.
- No `sorry`, `admit`, `native_decide`, custom `axiom`, `unsafe`, `implemented_by`, `set_option`, or linter suppressions. Narrow imports, `module`.

| Theorem (namespace `F8StarEdgeClaude`) | Statement |
|---|---|
| `starEdgeColourable_of_maxDegree_le` | 3 ≤ Δ, maxDegree ≤ Δ ⇒ Δ(Δ−1)+1 colours |
| `starChromaticIndex_le` | 3 ≤ Δ(G) ⇒ st′(G) ≤ Δ(G)² − Δ(G) + 1 |
| `starEdgeColourable_seven_of_maxDegree_le_three` | Δ ≤ 3 ⇒ 7 |
| `starEdgeColourable_thirteen_of_maxDegree_le_four` | Δ ≤ 4 ⇒ 13 |
| `starEdgeColourable_twentyOne_of_maxDegree_le_five` | Δ ≤ 5 ⇒ 21 |
| `starEdgeColourable_thirtyOne_of_maxDegree_le_six` | Δ ≤ 6 ⇒ 31 |
| `multi` | the same bound for loopless multigraphs |
| `cycleGraph_five_not_three` | C₅ is not star 3-edge-colourable, so Δ ≥ 3 is needed |
| `three_edge_version_fails` | the three-edge definition fails with 8 colours on K₃,₃ |

`#print axioms` gives exactly `[propext, Classical.choice, Quot.sound]` for all nine headline theorems.

## Proof in outline

Induction on Δ, and inside it on the number of edges, over loopless multigraphs.

1. **Small cuts.** If a cut of size at most Δ−2 has an edge on each side, contract each side, colour both parts, permute the colours (Hall) and glue.
2. **Matching.** Otherwise Tutte's theorem and a parity count give a matching M that covers every vertex of degree Δ, except possibly one vertex w when Δ ≥ 4.
3. **Colour M** with 2(Δ−1) colours so that equal colours are never joined by an edge. This is greedy. In the one tight case, a single extra edge takes a colour of M, which avoids Brooks' theorem.
4. **Colour the rest** by induction, since it has maximum degree at most Δ−1. The numbers add up: `(Δ−1)(Δ−2)+1 + 2(Δ−1) = Δ(Δ−1)+1`.
5. **If w is missed**, remove its edges first and colour them last with a Hall-type assignment.
6. **Base Δ = 3.** After M is coloured with 4 colours, paths and cycles remain. Three more colours suffice, except that one edge of each 5-cycle reuses a colour of M. A count of 5 slots against 4 colours shows that such an edge exists.

## Independent checks (Python & Node)

**Prover checks (separate checker based on vertex walks):**

- **Bound:** 4,699 graphs coloured within Δ²−Δ+1 and checked, 0 failures (the 67 graphs with Δ < 3 were given 7 colours). Includes the networkx atlas with at least one edge (≤ 7 vertices), 1,600 random regular graphs and 1,600 other random graphs with Δ up to 6, K₄–K₇, K₂,₂–K₆,₆, Petersen, Heawood, McGee, Tutte–Coxeter, Q₄, Q₅ and others.
- **Exact values (exhaustive):** C₅ = 4, K₄ = 5, K₃,₃ = 6, prism = 6, Petersen = 5, Heawood = 5, cube = 4, K₄,₄ = 7, K₅ = 9, octahedron = 9, K₆ = 12.
- **Hunt for a counterexample with Δ = 3:** all 621 connected cubic graphs on at most 14 vertices need at most 6 colours (26 need exactly 6). So do 2,000 random cubic graphs on 16–40 vertices. No counterexample to the 6-colour conjecture was found.
- **Star-assignment step (Node):** Δ = 4 exhaustive up to symmetry (37,820 cases); Δ = 3, 5, 6 random (1.5 million cases); 0 failures.
- The checker caught a bug in the first version of the Python solver, which considered only one direction along each path. The numbers above come from the corrected version.

**Independent 4-gate audit verifier ([`REVIEW.md`](REVIEW.md)):**

- Tested **825 simple graphs** (Δ up to 7) and **1,022 loopless multigraphs** (Δ up to 6, including dipoles, fat cycles/triangles, configuration-model multigraphs, heavy-multiplicity graphs, and all 51 four-vertex multigraphs with Δ = 3 or 4), **0 failures**.
- Rejected all fixed and planted negative controls (6 fixed, 1,344 P₅, 60 C₄, and 216 improper faults).

## Prior art

Checked (27 December 2026): `google-deepmind/formal-conjectures` (`main` and PRs), `teorth/optimizationproblems` (all 197 files searched by content, 0 star-edge matches), direct check of `FlareZ123/sniper` (`problems/` and issues, 0 star-edge-colouring overlap), unscoped GitHub code/issue/repo/commit searches, PALOMAR JSON API (revision 4680), arXiv API, web search (English and Chinese), Crossref, and Semantic Scholar citations.

- In the sources searched up to 27 December 2026, no earlier source was found stating `Δ² − Δ + 1` for all graphs, or an explicit bound below 14, 37 and 56 for Δ = 4, 5 and 6.
- **A published claim for Δ = 3.** Fernando and Athapattu, *J. Natn. Sci. Foundation Sri Lanka* 53(4), 2025, 317–331 ([doi:10.4038/jnsfsr.v53i4.12645](https://doi.org/10.4038/jnsfsr.v53i4.12645)), say they prove 6 colours for every simple connected subcubic graph (its abstract says it "partially" answers the conjecture). Neither the prover nor the auditor verified that proof. Treat the Δ = 3 six-colour conjecture as **open / unverified here**.
- **Related method.** `vibemathing/problem-opg-37271` PR #29 (marked "candidate only") uses a similar trick for 5-cycles in the cubic case: a rare matching colour on the opposite edge.
- `lefttosolve2/open-math-agents`, `graph-theory-AI` and `oneski` have statements, reductions or dossiers for the cubic and complete-graph questions. No universal bound for Δ ≥ 4 was found there.

**Gaps in the search:** OpenAlex refused requests (HTTP 429). The papers by Wang et al., Cai et al. and Dębski are paywalled and were read only as abstracts or through the survey; Liu–Deng 2008 was read through the survey. `blakestone-x/math` and `dsj1984/whatssettled-data` were only partly read because downloads broke off. Default branches only; private, unindexed and most non-English work could be missed.

## Auxiliary artifacts

Auxiliary prover scripts, verification logs, search scripts, and independent audit logs (`scan.log`, `resources.log`, `Fidelity.lean`, `verify_independent.py`, `bounds.py`, `searches.log`) are retained separately in the research archive.
