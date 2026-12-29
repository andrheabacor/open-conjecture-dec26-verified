# Acyclic edge colouring conjecture (Fiamčík 1978; Alon–Sudakov–Zaks 2001): report

Date: 27 December 2026 (NZDT). Agent: Claude, working alone (no subagents).

## Verdict: PARTIAL

The conjecture a′(G) ≤ Δ(G)+2 is **neither proved nor disproved** here. Two explicit bounds for small maximum degree are proved in Lean 4 for every finite simple graph:

| Theorem | Best earlier explicit bound found | Conjecture |
|---|---|---|
| **Δ ≤ 5 ⇒ a′ ≤ 10** | 14 (disputed or unrefereed sources) or 16 (undisputed) | 7 |
| **Δ ≤ 6 ⇒ a′ ≤ 13** | 17 (disputed or unrefereed sources) or 20 (undisputed) | 8 |

I found neither bound in the literature or in any Lean project, so they are new *as far as this search shows*. No expert has checked the novelty.

These are reproofs, not advances:
- Δ ≤ 3 ⇒ a′ ≤ Δ+2 (classical, and formalized in Lean by others).
- Δ ≤ 4 ⇒ a′ ≤ 8 (weaker than the published bound 6).

## The brief says Δ = 4 may be open; the literature says it is settled

- **Δ = 4, a′ ≤ 6: published as proved.** Basavaraju–Chandran (2009) cover the non-regular case. Wang–Shu–Wang, [arXiv:1209.2471](https://arxiv.org/abs/1209.2471), Theorem 2, state the 4-regular case, and there are two later journal papers (2017): one on 4-regular graphs without 3-cycles, and one completing the case of all graphs with Δ = 4. I read the abstract, introduction and theorem statements, not the full proof. I found no Lean formalization.
- **Δ = 5, a′ ≤ 7: appears open.** I found no upper bound specific to Δ = 5 or Δ = 6.
- **Full conjecture: open.** I found no proof and no counterexample.

## Key idea: recolour a whole star

Delete a vertex u, colour G−u, then colour all edges at u together. Let w₁,…,w_r be the neighbours of u and C_i the colours already used at w_i, so |C_i| ≤ Δ−1. Choose distinct c_i ∉ C_i.

A new two-coloured cycle through w_i and w_j needs a path from w_i to w_j alternating in the colours c_i, c_j. Each w_i misses its own colour c_i, so it is an *end* of that path. Hence:

1. a conflict forces c_j ∈ C_i and c_i ∈ C_j;
2. for a fixed w_i and a fixed ordered colour pair, **at most one** w_j is in conflict.

Property 2 is what the usual greedy count ignores. What is left is a finite statement `StarExt r d k` about r lists of at most d colours out of k. If `StarExt Δ (Δ−1) k` holds, then a′ ≤ k for all graphs of maximum degree at most Δ.

| Δ | k that works | k−1 |
|---|---|---|
| 3 | 5 | fails |
| 4 | 8 | fails |
| 5 | 10 | fails |
| 6 | 13 | fails |

- The values fit ⌊5Δ/2⌋ − 2. Later work in this repository proves in Lean that this is exact for the method at Δ = 7 and 8, and that the method cannot go lower for any Δ ≥ 2. That it always reaches this value for Δ ≥ 9 is only a guess.
- "Fails" comes from a computer search (not Lean) and means that *this method* cannot do better. It is not a lower bound for a′.
- Going lower needs recolouring beyond the star. I did not attempt it.

## Lean

File: [F2AcyclicEdgeClaude.lean](<repo-root>/Dec26Conjectures/F2AcyclicEdgeClaude.lean). Output: [lean_check_output.txt](work/f2-acyclic-edge-claude/lean_check_output.txt).

| Theorem | Statement |
|---|---|
| `acyclicEdgeColourable_ten_of_maxDegree_le_five` | Δ ≤ 5 ⇒ 10 colours |
| `acyclicEdgeColourable_thirteen_of_maxDegree_le_six` | Δ ≤ 6 ⇒ 13 colours |
| `acyclicEdgeColourable_two_mul_maxDegree` | Δ ≤ 5 ⇒ 2Δ colours |
| `acyclicEdgeColourable_eight_of_maxDegree_le_four` | Δ ≤ 4 ⇒ 8 colours |
| `conjecture_of_maxDegree_le_three` | the solved variant in the source file |
| `complete_four_not_four` | K₄ has no acyclic 4-edge-colouring, so 5 is best for Δ = 3 |

- **Result of the required command:** exit code 0, no errors, no warnings, 655 seconds with one Lean thread, sampled peak 2,797 MB committed and 935 MB physical memory.
- **Axioms:** every printed theorem uses exactly `[propext, Classical.choice, Quot.sound]`.
- **Source scan:** no `sorry`, `admit`, `native_decide` or added `axiom`; no `import Mathlib`; `lake build` was never run.
- **Definitions:** the four colouring definitions match the formal-conjectures source word for word (checked by script), in a different namespace; `AcyclicEdgeColoringConjectureFor` differs only in writing `AcyclicEdgeColourable G (…)` instead of `G.AcyclicEdgeColourable (…)`.
- **How the finite step is trusted:** a JavaScript program finds the case tree, but Lean does not trust it. A checker proved sound in the file (`starExt_of_run`) replays the tree with `decide +kernel`: about 262,000 steps for Δ = 6 and 6,500 for Δ = 5.
- SHA-256 of the Lean file: `32e774747e02ce3e3d2eac632a375ea7b564afc640ca6504a674ed1f9a2ae35d`

## Sanity checks

- **Lean:** K₃ and C₄ are not 2-colourable, K₄ is not 4-colourable. The theorems are instantiated on K₃, K₄, K₅, K₆ and C₇.
- **Python, exact:** a′(K₃)=3, a′(K₄)=5, a′(K₅)=5, a′(K₆)=7, a′(K₃,₃)=5, a′(C_n)=3 for n = 3..12. These match the known values.
- **Method, end to end:** 1,200 random regular graphs (300 for each Δ = 3, 4, 5, 6; at most 30 vertices) were coloured vertex by vertex with 5, 8, 10, 13 colours. The process never got stuck, and an independent test confirmed every colouring.

## Counterexample hunt: nothing found

Every search listed below finished, and every graph in it has a′ ≤ Δ+2. Generated graph counts match the known numbers of connected regular graphs.

| Family | Result |
|---|---|
| all connected 4-regular graphs, n ≤ 11 | a′ = 5, except K₆ minus a perfect matching (6) |
| all connected 5-regular graphs, n ≤ 10 (64 graphs) | 6 for 59 graphs, 7 for 5 graphs (K₆, all three on 8 vertices, one on 10) |
| K₄,₄; Q₄; (4,5)- and (4,6)-cages; line graphs of Petersen, K₃,₃, Heawood | 5 |
| C_a × C_b, 3 ≤ a ≤ b ≤ 7 | 5 |
| K₅,₅ | 7 |
| Q₅, icosahedron, Clebsch, (5,6)-cage, K₄×K₃, K₅×K₂, K₆,₆ minus a perfect matching | 6 |
| connected 4-regular circulants, n ≤ 22 | at most 6 |
| connected 5-regular circulants, n ≤ 22 (even n) | at most 7 |

An n = 12 run for Δ = 4 was stopped unfinished and is not counted. These are small graphs, so this is no evidence about large ones. For Δ = 4 a counterexample would also contradict the published theorem.

## Prior-art check (unscoped)

Searched: formal-conjectures source, GitHub code/repositories/issues, arXiv, OpenAlex, the open web, and the [PALOMAR registry](https://palomar-registry.org/) through its search API.

- **PALOMAR** (revision 4680, 4,677 results): 11 text queries and 3 repository queries. **No entry on acyclic edge colouring.** I read only the first 25 hits of the broad queries "edge colo(u)ring" and "maximum degree"; the specific queries returned complete lists.
- **General bounds:**

| Bound | Status | Δ=5 | Δ=6 |
|---|---|---|---|
| 4(Δ−1), Esperet–Parreau | published; Lean-verified by others | 16 | 20 |
| ⌈3.142(Δ−1)⌉+1, [arXiv:2602.14859](https://arxiv.org/abs/2602.14859) | preprint; steps disputed on Zenodo | 14 | 17 |
| ⌈3.0478(Δ−1)⌉+1, [Tao's page 55a](https://teorth.github.io/optimizationproblems/constants/55a.html) | listed there as unrefereed | 14 | 17 |
| ⌈(k+1)Δ/2⌉+1 for k-degenerate graphs, [arXiv:2305.01948](https://arxiv.org/abs/2305.01948) | published | 14 (non-regular) | – |

- **Withdrawn:** a claimed bound of 2Δ−1 by Kirousis–Livieratos was withdrawn on 14 October 2024. It would have given 9 and 11, which is better than the bounds here.
- **Asymptotic (1+o(1))Δ claims** (2026) give nothing for Δ = 5 or 6.
- **Lean, Δ ≤ 3:** already formalized by `dumbjack/acyclic-edge-coloring-lean`, `matheusmonteiro15/acyclic-edge-coloring-subcubic` and `lefttosolve2/open-math-agents`.

## Limits and disclosures

- **Memory:** the 3 GB committed limit was **exceeded during development** (up to about 4.5 GB) and again by one Δ = 6 build that I stopped at 3.5 GB. Lean's `module` header and packed certificates fixed this. The final run's peak is given above.
- **Novelty** rests on searches. Older Russian-language papers and paywalled full texts were not checked.
- The method's failure at k−1 is computed, not formalized, in this file. It was later proved in Lean as `starExt_lower` in `F2cAcyclicD7Codex.lean`.
- `networkx` was installed only inside `dev/pylib`. Nothing outside the assigned folder and Lean file was changed. Nothing was committed, pushed or published.

## Reproduce

- **Lean:** from `LeanLab`, run `cmd /c "lake env lean Dec26Conjectures\F2AcyclicEdgeClaude.lean 2>&1"`.
- **Certificates:** in `compute`, run `WL=500 node emit.js 6 5 13 600`. In `dev`, run `python -X utf8 fin.py`, then `build.py` with `TPL=final_template.lean`.
- **Searches:** `compute/exact_hunt.py`, `compute/hunt_more.py`, `compute/starcheck.py`, with `PYTHONPATH=../dev/pylib`.
