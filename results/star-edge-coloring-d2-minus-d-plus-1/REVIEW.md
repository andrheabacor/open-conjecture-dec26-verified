# F8-Claude independent audit: star edge colouring, `st'(G) ≤ Δ² − Δ + 1`

27 December 2026 NZDT · **Overall: VERIFIED, with required priority wording** · auditor `Math Review [F8]`, no subagents · [Dec26Conjectures/F8StarEdgeClaude.lean](../../Dec26Conjectures/F8StarEdgeClaude.lean) (not modified)

SHA-256 `cf6816bacc9b314bc4facacc95267614631d14efae38842feb30f91e8e1bd084` · 165,722 bytes · 3,399 lines

| Gate | Verdict | Deciding evidence |
|---|---|---|
| 1. Kernel and axioms | VERIFIED, with a memory note | Source check, compile and `leanchecker` replay all exit 0. 63 of 63 named theorems use only allowed axioms. Memory stayed under 2.0 GB only with a working-set limit (see below). |
| 2. Fidelity | VERIFIED | Both 4-edge paths and 4-edge cycles are forbidden. I proved the match with a textbook definition in Lean, for simple graphs and multigraphs. |
| 3. Independent verifier | VERIFIED | 825 simple graphs and 1,022 loopless multigraphs coloured within the bound, 0 failures. All negative controls rejected. |
| 4. Prior art | VERIFIED within the search below | See the breakdown. |

### Gate 4 by claim

| Claim | Survives? | Why |
|---|---|---|
| `Δ² − Δ + 1` for **all** graphs, Δ ≥ 3 | **Yes, as a general statement** | Found before only for bipartite graphs (Melinder 2020). It beats the stated explicit bounds only for 4 ≤ Δ ≤ 13. |
| Δ = 4: 13 colours | **Yes** | Best found is 14 (Wang–Wang–Wang 2019). Their 13 is for bipartite graphs. The gain is one colour. |
| Δ = 5: 21 colours | **Yes** | Best stated is 37. Combining published tools gives about 29. |
| Δ = 6: 31 colours | **Yes** | Best stated is 56. Combining published tools gives about 34. |
| Δ = 3: 7 colours | **Not new** | Dvořák–Mohar–Šámal 2013, already for multigraphs. The file says so. |
| Δ ≥ 14 | **True, but not an improvement** | Cai–Yang–Yu is smaller (179 against 183 at Δ = 14). |

## Gate 1. Kernel, axioms, replay

- **Scan** (`scan.log`), all text including comments. Zero matches for `sorry`, `admit`, `native_decide`, `unsafe`, `implemented_by`, `extern`, `set_option`, `nolint`, `linter`, `csimp`, `macro`, `elab`, `run_cmd`, `#eval`. `axiom` occurs 9 times, each in a `#print axioms` line (3389–3397). `decide` occurs 9 times, all plain kernel `decide`. The only attribute is `@[expose] public section`. No wholesale `import Mathlib`. No hidden, zero-width or bidirectional characters.
- **Runs** (`resources.log`), all with `LEAN_NUM_THREADS=1`:

| Step | Exit | Seconds | Peak RSS, whole process tree | Peak RSS, Lean process |
|---|---|---|---|---|
| Exact source check (`lean.log`), no warnings or errors | 0 | 33.2 | 1,881 MB | 1,550 MB (limited) |
| Compile to `olean\` (`compile.log`) | 0 | 35.9 | 1,873 MB | 1,550 MB (limited) |
| `leanchecker -v Dec26Conjectures.F8StarEdgeClaude` (`checker.log`) | 0 | 60.9 | 824 MB | 502 MB |
| All-theorem axiom audit (`all_axioms.log`) | 0 | 3.7 | 810 MB | 496 MB |
| Fidelity proofs (`fidelity.log`) | 0 | 4.0 | 844 MB | 527 MB |

- **Memory note.** My first run had no working-set limit, and my own cap stopped it when the process tree (cmd + lake + lean, shared pages counted per process) reached 2,003 MB. The passing runs put a hard Windows working-set limit of 1,550 MB on `lean.exe`. So the check fits under 2.0 GB when limited, but **its natural tree total goes above 2.0 GB**. The author's "1,747 MB" is MiB for one process, about 1,832 MB. This is a resource finding and does not affect correctness.
- **Replay output:** `replaying Dec26Conjectures.F8StarEdgeClaude`, exit 0. `.olean`, `.olean.server` and `.olean.private` were all present. The replay checks this module against its compiled imports. It does not rebuild Mathlib.
- **Axioms:** 63 named theorems and lemmas. 61 use `[propext, Classical.choice, Quot.sound]`, one uses `[propext, Quot.sound]`, one uses none.
- Nothing was written into `LeanLab`, and `lake build` was not run.

## Gate 2. Meaning of the statements

**Simple graphs (lines 3208–3225).** `IsStarEdgeColouring` has three separate clauses: properness, no bicoloured path with `length = 4` (edges), and no bicoloured cycle with `length = 4`. `Bicoloured` means at most two colours. This is the standard definition.

**Multigraphs (lines 57–60).** `Star.star` allows `u = w` or repeated edges in its hypotheses, but properness makes those cases impossible.

`Fidelity.lean` proves the following against definitions I wrote from the literature:

- `audited_implies_textbook` and `headline_textbook`: the headline theorem gives a colouring in the explicit vertex-by-vertex sense, for both P₅ and C₄.
- `star_iff`: `Star` is **equivalent** to the textbook multigraph notion.
- `index_attained`: `starChromaticIndex` is a true minimum when Δ ≥ 3, not the junk value of `sInf ∅`.
- `cycle_clause_has_content`: the cycle clause rules out the 2-colouring of C₄.
- The theorem applies in any universe and to the empty graph.

**Hypotheses.** Only finiteness, `3 ≤ Δ` and `maxDegree ≤ Δ`. There is no connectivity, regularity, bipartite or nonempty assumption. `multi` takes any finite edge set on a finite vertex type, requires no loops, and counts parallel edges in the degree. The quantifier order is correct: the colouring may depend on the graph, the number of colours may not. `starChromaticIndex_le` uses natural subtraction safely, because Δ² ≥ Δ. `cycleGraph_five_not_three` and `three_edge_version_fails` say what the report claims.

**`formal-conjectures` PR #11643: the author is right.** Read through the GitHub API at head `cdfffc34` (open, not merged). `IsStarEdgeColoring` uses `p.IsPath → p.length = 3`, and its text says "no path with three edges". With properness that is strong edge colouring, for which K₃,₃ needs 9 colours, so the PR's 6-colour and 7-colour statements are both false as written (`pr11643.patch` archived). Nothing was posted. One request, for the PR's general comments, failed on the network.

## Gate 3. Independent verifier

`verify_independent.py`, `verify_independent.log`, `verify_independent.json`. Written from the definition. No author script was read or run. Seed 20261227, 35.6 s.

- **Negative controls, all rejected for the right reason:** planted P₅, planted C₄, improper colouring, improper parallel pair, and P₅ and C₄ running through a parallel edge. A further 1,344 P₅, 60 C₄ and 216 improper faults planted in valid colourings were all caught.
- **Positive controls, all accepted:** a bicoloured 3-edge path, a 2-cycle of parallel edges with two colours, and similar cases.
- **Exact values:** C₅ = 4, K₄ = 5, K₅ = 9, K₃,₃ = 6, K₃,₄ = 7, K₄,₄ = 7, prism = 6, Petersen = 5, Heawood = 5, cube = 4. K₃,₃ needs 9 under the 3-edge definition. The solver agreed with brute force on all 450 small instances.
- **Simple graphs:** 825 (Δ up to 7), including the atlas to 6 vertices, K₄–K₇, K₂,₂–K₅,₅, named, regular and irregular graphs.
- **Loopless multigraphs:** 1,022 (Δ up to 6). 131 adversarial (dipoles, fat cycles and triangles, thickened matchings, hubs), 600 configuration-model (534 with parallel edges), 240 heavy-multiplicity, and all 51 on four vertices with Δ = 3 or 4.
- **Failures:** 0.

These tests support the theorem on small cases. The proof of the general statement is the Lean file.

## Gate 4. Prior art

### Published universal bounds

`bounds.py`, `bounds.log`, exact integer arithmetic.

| Δ | This work | Cai–Yang–Yu 2019 | Liu–Deng 2008 | Other | Best stated | Best combination (optimistic) |
|---|---|---|---|---|---|---|
| 3 | 7 | 22 | – | 7, DMS 2013 | 7 | 7 |
| 4 | **13** | 32 | – | 14, WWW 2019 | 14 | 14 |
| 5 | **21** | 44 | – | 37, strong index | 37 | 29 |
| 6 | **31** | 56 | – | 56, strong index | 56 | 34 |
| 7 | **43** | 69 | 236 | 79, strong index | 69 | 55 |
| 8 | **57** | 82 | 297 | | 82 | 62 |
| 9 | **73** | 97 | 363 | | 97 | 89 |
| 10 | **91** | 112 | 432 | | 112 | 98 |
| 11 | **111** | 128 | 506 | | 128 | 128 |
| 12 | **133** | 144 | 584 | | 144 | 142 |
| 13 | **157** | 162 | 666 | | 162 | 162 |
| 14 | 183 | **179** | 750 | | 179 | 179 |

- **Cai–Yang–Yu formula confirmed** from the paper's own abstract: `⌈2Δ^{3/2}(1/Δ+2)^{1/2}+2Δ⌉`, which equals `⌈2Δ√(2Δ+1)+2Δ⌉`. The author's figures are correct.
- **Strong chromatic index cannot pre-empt this result.** For Δ ≥ 4 the blown-up C₅ needs more strong colours than Δ² − Δ + 1 (20, 29, 45 at Δ = 4, 5, 6).
- **Combinations.** I used the partition inequality of Wang–Wang–Wang 2018 with Vizing matchings and Petersen 2-factors, and assumed Brooks' bound always applies. No combination I tried reached the claimed value for 4 ≤ Δ ≤ 13. I found no source stating these combined numbers. This is not a proof that no combination works.

### Sources checked

| Source | Finding |
|---|---|
| [Dvořák–Mohar–Šámal 2013](https://arxiv.org/abs/1011.3376), read | 7 for subcubic multigraphs. General bound Δ·2^{O(√log Δ)} with no explicit constant. |
| [Wang–Wang–Wang 2019](https://doi.org/10.1016/j.amc.2018.08.035), abstract | 14 for Δ = 4, 13 if bipartite. No later improvement found, including among its 13 listed citing papers. |
| [Wang–Wang–Wang 2018](https://doi.org/10.1016/j.amc.2018.03.079), through the survey | Partition inequality, planar and outerplanar bounds. |
| [Melinder 2020](https://www.diva-portal.org/smash/get/diva2:1421729/FULLTEXT01.pdf), key proof read | Δ² − Δ + 1 for bipartite graphs, using the same recursion as F8. |
| **[Sparrman 2022](https://liu.diva-portal.org/smash/get/diva2:1694555/FULLTEXT01.pdf), read. Missed by the author.** | Bounds for complete multipartite graphs. Remarks that any graph can be split into bipartite pieces and Melinder's bound applied. States no maximum-degree bound for general graphs. |
| [Lei–Shi survey 2020](https://arxiv.org/abs/2009.08017), read | Lists 14 at Δ = 4. States Δ² − Δ + 1 for bipartite graphs only. |
| [Kerdjoudj–Raspaud 2019](https://doi.org/10.1016/j.dam.2019.01.030), [Han–Li–Luo–Miao 2019](https://doi.org/10.1016/j.disc.2019.02.018), through the survey | k-degenerate bounds. With k = Δ they are at least 24 at Δ = 4. |
| Bezegová et al. 2016, Lei–Shi–Song 2018, Lužar et al. 2019, Casselgren et al. 2021 | Trees, outerplanar, subcubic, bipartite or biregular. Not general at Δ ≥ 4. |
| "Pradeep–Vijayakumar" ([2016](https://doi.org/10.1016/j.endm.2016.05.014)) | Title limits it to subcubic graphs. Not read. |
| "Dvořák–Postle" | No star edge colouring result found under these names. |
| [Fernando–Athapattu 2025](https://doi.org/10.4038/jnsfsr.v53i4.12645), abstract | Subcubic only. Its own abstract says it "partially" answers the 6-colour conjecture. Not verified. |
| [Dębski, "Edge colorings avoiding patterns"](https://www.sciencedirect.com/science/article/abs/pii/S0195669823001439), abstract | Needs a pattern with at least (vertices + colours − 2) edges. The bicoloured P₅ has 4 and would need 5, so it does not apply. |
| [D-chromatic index, 2026](https://arxiv.org/abs/2609.01875) | A different notion (rainbow diamonds) that does not imply star colouring. |
| Horacek thesis 2019; 1-planar 2022; K₂,ₜ-free planar 2023 | Sparse or planar classes only. |

### How new is the method?

Melinder's step removes one colour class and pays 2Δ − 2 colours. For any **class 1** graph (Δ-edge-colourable), that step and Brooks' theorem already give the same recursion, except in the K₂Δ₋₁ case, which Melinder settles only for bipartite graphs. With 7 at Δ = 3, this gives 13, 21, 31 for non-exceptional class 1 graphs. I did not find this written down. The substantive new content is therefore class 2 graphs, the exceptional case and multigraphs. The recursion should be credited to Wang–Wang–Wang and Melinder.

### Repositories and indexes (27 December 2026)

- **[teorth/optimizationproblems](https://github.com/teorth/optimizationproblems): gap closed.** All 197 files read by content search, 0 star-edge matches.
- **Supplemental direct check of `FlareZ123/sniper`:** checked `problems/` listing and issues matching `"star edge"` (50 issues) and `"star chromatic"` (8 issues) — 0 star-edge-colouring overlap (hits concern unrelated problems such as exclusive-star mappings, star decompositions, chromatic Galois groups, and chromatic cohomology torsion).
- **Full content search, no general bound:** `formal-conjectures` `main` (2,939 files), `oamd-org/research`, `Matthew-Eucaristo/math-problems`, `RyGuy108/conjecture-lab`, `isitsolved/lean-receipts`, `AccelerateHumanity/open-math-swarm`, `1337isnot1337/solved-conjectures`, both `vibemathing` star-index repositories, `graph-theory-AI/graph-conjectures` (two files over 40 MB skipped), and small repositories on tori, Erdős–Gyárfás numbers and star-index scripts. Hits concern cubic graphs, complete graphs, tori or equal matchings.
- **Partial:** `blakestone-x/math` and `dsj1984/whatssettled-data`. Downloads broke off repeatedly. One file in the first (cubic, "FAILED — screened only") and one record in the second (complete graphs, OEIS A304525) mention the topic. The `whatssettled` file list was complete, the `blakestone` one truncated.
- **`lefttosolve2/open-math-agents`** (14 GB): searched through GitHub, plus six star-index pull requests. Cubic and complete graphs only.
- **GitHub, unscoped:** 20 code queries, 16 issue and PR queries (one failed on the network), 4 repository queries and 1 commit query, about 8 s apart. Exact strings are in `searches.log`. The commit query returned the archive commit of this result, which is not prior art.
- **PALOMAR JSON API, revision 4680:** no star-edge entry. The three broadest queries were read on the first page only.
- **arXiv API:** 18 papers matching the star edge terms, none with a general bound at Δ ≥ 4. **Crossref:** about 35 relevant titles. **Semantic Scholar:** citations of DMS (55), WWW (13) and Cai–Yang–Yu (2). **Stack Exchange API:** one question, title only. **Web search:** English and Chinese.

### Search limits

- OpenAlex refused requests again (rate limit).
- The Wang et al., Cai et al. and Dębski papers are paywalled and were read as abstracts or through the survey. Liu–Deng 2008 was read only through the survey.
- Deng–Liu–Feng 2025 and several low-visibility journal papers were judged by title.
- Default branches only. Private, unindexed and most non-English work could be missed. A "first ever" claim is not supported.

### Wording that can be defended

> Every finite graph, and every finite loopless multigraph, of maximum degree at most Δ, where Δ ≥ 3, has a star edge colouring with Δ² − Δ + 1 colours. The bound was known for bipartite graphs (Melinder 2020), whose recursion, following Wang, Wang and Wang, we build on. In the sources we searched up to 27 December 2026 we found no earlier statement for all graphs. For 4 ≤ Δ ≤ 13 it is smaller than every explicit bound we found: 13 instead of 14 at Δ = 4, 21 instead of 37 at Δ = 5, 31 instead of 56 at Δ = 6. Combining published tools would give about 29 and 34 in the last two cases. The case Δ = 3 reproves the 7 colours of Dvořák, Mohar and Šámal. For Δ ≥ 14 the bound of Cai, Yang and Yu is better. Formally verified in Lean 4.

**Do not write:** "first", "optimal", "improves the bound for all Δ", "new for Δ = 3", or anything suggesting the 6-colour conjecture is settled.

## Corrections for the author's report

These do not block promotion, and the published `REPORT.md` incorporates them:

1. Cite Sparrman 2022, and credit the recursion to Wang–Wang–Wang and Melinder.
2. The combined-tools estimates are about 29 at Δ = 5 and 34 at Δ = 6, not "roughly 30" and "32–34".
3. State memory as MiB for a single process. The tree total goes above 2.0 GB without a limit.
4. The Cai–Yang–Yu formula is now confirmed, so that caveat can go. Multigraphs have now been tested numerically.

## Reproduce

From the audit workspace: `python -I kernel.py lean compile checker`, `python all_axioms.py`, `python verify_independent.py`, `python -I bounds.py`. The live searches (`searches.py`, `repo_grep.py`, `last_checks.py`) will change over time. No commits, pushes, posts or edits were made outside the audit workspace.
