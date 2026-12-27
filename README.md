# Open Conjecture Proofs (Lean 4 — 4-Gate Verified)

Machine-checked Lean 4 proofs of previously open mathematical problems. Every result in this repository has passed a four-gate audit before publication:

1. **Lean 4 kernel verification** — compiles cleanly with `lake env lean` (exit 0, zero warnings, zero linter suppressions, no `sorry`, `admit`, `native_decide`, or custom axioms). Every headline theorem depends only on standard axioms (`propext`, `Classical.choice`, `Quot.sound`).
2. **Semantic fidelity** — formal definitions and theorem statements match the source paper's exact definitions and scope, with no hidden weakening or missing edge cases.
3. **Independent computational verification** — separate verification scripts (not the prover's generator or solver) independently check witnesses, certificates, and edge cases.
4. **Global prior-art audit** — unscoped public GitHub, arXiv, OpenAlex, PALOMAR, and web searches run prior to publication. Results with valid proofs where earlier public solutions are found are excluded from this repository.

## Verified Results

| Problem | Source | Verdict | Lean Module | Key Theorem |
|---|---|---|---|---|
| LinkStones on the ordinary 8×8 board | [arXiv:2612.31793v1](https://arxiv.org/abs/2612.31793) (p. 2) | First player wins (opening `(1,1)`, 0-indexed) | [`Dec26Conjectures/C7LinkStones.lean`](Dec26Conjectures/C7LinkStones.lean) | `C7LinkStones.first_player_wins_8x8` |
| Acyclic edge coloring (`Δ ≤ 5` and `Δ ≤ 6`) | Fiamčík 1978 / Alon–Sudakov–Zaks 2001 ([`formal-conjectures`](https://github.com/google-deepmind/formal-conjectures/blob/d3dbc6f0a6e87ee69238d653b045db30ca5a6c63/FormalConjectures/Paper/AcyclicEdgeColoringConjecture.lean)) | `Δ ≤ 5 ⇒ a'(G) ≤ 10`; `Δ ≤ 6 ⇒ a'(G) ≤ 13` (qualified novelty*) | [`Dec26Conjectures/F2AcyclicEdgeClaude.lean`](Dec26Conjectures/F2AcyclicEdgeClaude.lean) | `F2AcyclicEdgeClaude.acyclicEdgeColourable_ten_of_maxDegree_le_five`, `acyclicEdgeColourable_thirteen_of_maxDegree_le_six` |
| Kashima's conjecture on 2-connected subgraphs | [arXiv:2612.39670](https://arxiv.org/abs/2612.39670) (Conj. 1.3) / [arXiv:2608.17478](https://arxiv.org/abs/2608.17478) | **Proved in full:** `δ(G) ≥ √(3n)` forces 2-connected subgraphs of every order `4..n` | [`Dec26Conjectures/W6Kashima2ConnClaude.lean`](Dec26Conjectures/W6Kashima2ConnClaude.lean) | `W6Kashima.kashima_conjecture`, `W6Kashima.kashima_nat` |
| Tuza's conjecture partial bound (`3τ ≤ t + 2ν`) | Tuza 1981 / CDHT 2016 ([arXiv:1605.01816](https://arxiv.org/abs/1605.01816)) / [`formal-conjectures`](https://github.com/google-deepmind/formal-conjectures/blob/d3dbc6f0a6e87ee69238d653b045db30ca5a6c63/FormalConjectures/Wikipedia/TuzaConjecture.lean) | `3τ(G) ≤ t(G) + 2ν(G)` and `t ≤ 4ν ⇒ τ ≤ 2ν` (full conjecture remains open; qualified novelty†) | [`Dec26Conjectures/F5TuzaClaude.lean`](Dec26Conjectures/F5TuzaClaude.lean) | `F5TuzaClaude.three_mul_cover_le`, `tuza_of_triangleCount_le`, `tuza_of_edge_threshold_lt_two` |

---

## LinkStones on the Ordinary 8×8 Board (`arXiv:2612.31793v1`)

- **Question:** Oginuma and Shinoda, *A New Combinatorial Game, LinkStones: Definition and Properties*, `arXiv:2612.31793v1` (p. 2, before Theorem 1): *"The outcome on an 8×8 board has not yet been determined."*
- **Answer:** The first player has a winning strategy on the ordinary initially empty 8×8 board by opening at `(1,1)` (0-indexed; `(2,2)` in 1-indexed coordinates).
- **Main Lean theorems** (namespace `C7LinkStones`):
  - `first_player_wins_8x8 : FirstPlayerWins 8 8` (also aliased as `main`)
  - `opening_8x8` — after opening `(1,1)`, the player to move loses
  - `first_player_reply_set_8x8` — explicit reply-set formulation without recursive `Wins`
  - `stuck_iff_full` — on a nonempty board, no legal move exists iff the board is full
  - `paper_theorem1_upto_8`, `win_4x4`–`win_7x7` — strip and smaller square confirmations
- **Verification summary** (Lean `v4.37.0-rc1`, 27 December 2026):
  - Exit 0, zero warnings, zero `sorry`/`admit`/`native_decide`/custom axioms, finite checks evaluated by the Lean kernel via `decide +kernel`.
  - All 58 audited theorems use only `[propext, Classical.choice, Quot.sound]` (`T8x8_0_ok` uses `[propext, Classical.choice]`).
  - Targeted `lake env leanchecker -v Dec26Conjectures.C7LinkStones` module replay passed.
  - Independent Python audit checked all 15 first replies, 3,976 losing-state table entries, 20,265,192 legal opponent moves (zero gaps or duplicates), and 1,196 full playouts to completion (1,196/1,196 first-player wins).
- **Honest prior-art caveat:** Oginuma's January 2025 master's thesis full text could not be obtained directly during the audit. Both authors' later GPW 2025 Japanese conference paper (§3, §7) and December 2026 arXiv preprint explicitly leave the 8×8 board open. As with any negative literature search, unpublished or unindexed work cannot be ruled out.
- **Documentation:**
  - [`results/arxiv-2612.31793-linkstones-8x8/REPORT.md`](results/arxiv-2612.31793-linkstones-8x8/REPORT.md)
  - [`results/arxiv-2612.31793-linkstones-8x8/REVIEW.md`](results/arxiv-2612.31793-linkstones-8x8/REVIEW.md)

## Reproduction

```bash
lake exe cache get
lake env lean Dec26Conjectures/C7LinkStones.lean
```

`C7LinkStones.lean` checks in roughly 8–11 minutes on 2–4 threads with ~3.5 GB peak resident RAM (9.9 MB source containing the checked certificate table). `Dec26Conjectures/C7LinkStones.lean` SHA-256:

```text
44d0fb5ecc04760dbe301ccfdc171d341f0d7c289574de2241e33885a72b7eab
```

---

## Acyclic Edge Coloring Bounds for `Δ ≤ 5` and `Δ ≤ 6` (Fiamčík 1978)

- **Context:** The Acyclic Edge Coloring Conjecture asserts `a'(G) ≤ Δ(G) + 2` for every finite simple graph `G` (giving 7 and 8 colours at `Δ = 5, 6`). The full conjecture remains open. These two theorems prove improved universal bounds at `Δ ≤ 5` and `Δ ≤ 6` by deleting a vertex and colouring its incident star simultaneously via a kernel-checked finite certificate (`StarExt`).
- **Main Lean theorems** (namespace `F2AcyclicEdgeClaude`):
  - `acyclicEdgeColourable_ten_of_maxDegree_le_five` — every finite simple graph with `Δ(G) ≤ 5` satisfies `a'(G) ≤ 10`
  - `acyclicEdgeColourable_thirteen_of_maxDegree_le_six` — every finite simple graph with `Δ(G) ≤ 6` satisfies `a'(G) ≤ 13`
  - Also includes `acyclicEdgeColourable_two_mul_maxDegree` (`Δ ≤ 5`), `acyclicEdgeColourable_eight_of_maxDegree_le_four`, `conjecture_of_maxDegree_le_three`, and `complete_four_not_four` (reproofs/sanity results, not new records).
- **Comparison against general bounds found:**

| Maximum degree | Theorem here | Best undisputed general bound found | Disputed / unrefereed claims | Conjectured |
|---|---|---|---|---|
| `Δ ≤ 5` | **10** | 16 (`4(Δ−1)`, Esperet–Parreau) | 14 ([arXiv:2602.14859](https://arxiv.org/abs/2602.14859), [Tao 55a](https://teorth.github.io/optimizationproblems/constants/55a.html)) | 7 |
| `Δ ≤ 6` | **13** | 20 (`4(Δ−1)`, Esperet–Parreau) | 17 ([arXiv:2602.14859](https://arxiv.org/abs/2602.14859), [Tao 55a](https://teorth.github.io/optimizationproblems/constants/55a.html)) | 8 |

- **\*Qualified novelty statement (from independent audit):** Earlier `2Δ − 1` claims would have given 9 and 11 colours, but their proofs were withdrawn in [January 2022 (`arXiv:1901.07856`)](https://arxiv.org/abs/1901.07856) and [October 2024 (`arXiv:2202.13846`)](https://arxiv.org/abs/2202.13846). No earlier valid general bound of 10 or fewer (`Δ ≤ 5`) or 13 or fewer (`Δ ≤ 6`) was found in the sources searched. Because OpenAlex returned HTTP 429, DBLP challenged bulk requests, and GitHub indexing is incomplete, **absolute worldwide priority remains unproven**.
- **Verification summary** (Lean `v4.37.0-rc1`, 27 December 2026):
  - Exact SHA-256 match, exit 0, zero warnings, zero `sorry`/`admit`/`native_decide`/custom axioms/linter suppressions. File uses `module` and `set_option Elab.async false` only (neither bypasses soundness).
  - Targeted `lake env leanchecker -v Dec26Conjectures.F2AcyclicEdgeClaude` module replay passed in 1,132.97 s (1.04 GB peak sampled working set).
  - All 514 named proofs (including private lemmas and segment certificates) depend strictly on subsets of `[propext, Classical.choice, Quot.sound]`.
  - All five upstream `google-deepmind/formal-conjectures` definitions (`EdgeColouring.lean` & `AcyclicEdgeColoringConjecture.lean` at `d3dbc6f0a6e87ee69238d653b045db30ca5a6c63`) were proved equivalent by `Iff.rfl`.
  - Independent Python audit verified 268,759 certificate operations across 449 segments (full symbolic multiset coverage `C(41,10)` and `C(76,13)`), 3,018 full graph colouring runs (78,624 edges), and rejected all 12 deliberately corrupted certificates.
- **Documentation:**
  - [`results/acyclic-edge-coloring-d5-d6/REPORT.md`](results/acyclic-edge-coloring-d5-d6/REPORT.md)
  - [`results/acyclic-edge-coloring-d5-d6/REVIEW.md`](results/acyclic-edge-coloring-d5-d6/REVIEW.md)
- **Reproduction:**

```bash
LEAN_NUM_THREADS=1 lake env lean Dec26Conjectures/F2AcyclicEdgeClaude.lean
```

Checks in roughly 10 minutes on 1 thread with ~1.3 GB peak physical RAM (1.57 MB source). `Dec26Conjectures/F2AcyclicEdgeClaude.lean` SHA-256:

```text
32e774747e02ce3e3d2eac632a375ea7b564afc640ca6504a674ed1f9a2ae35d
```

---

## Kashima's Conjecture on 2-Connected Subgraphs (`arXiv:2612.39670`, Conjecture 1.3)

- **Statement:** Every 2-connected `n`-vertex finite simple graph `G` with minimum degree `δ(G) ≥ √(3n)` contains a 2-connected subgraph of order `ℓ` for every `ℓ ∈ {4, 5, …, n}` (Conjecture 1.3 of Tian & Ye, [arXiv:2612.39670](https://arxiv.org/abs/2612.39670); first recorded as Conjecture 2 in Ozeki & Ueoro, [arXiv:2608.17478](https://arxiv.org/abs/2608.17478)).
- **Summary (defensible priority wording from independent audit):** A Lean 4–verified proof of Kashima's conjecture with no lower limit on `n` and no additive error. This improves the best published bound we know of, `(1 + √7)√n ≈ 3.646√n` (Tian & Ye, 23 December 2026). The *leading constant* `√3` is best possible by Kashima's ring construction (`n = t(3t − 2)`, `δ = √(3n + 1) − 2`, leaving a gap of just under `2` in `δ`; sharpness is checked numerically and argued in `arXiv:2608.17478`, not formalized in Lean). We found no earlier proof, disproof, or improvement on `(1 + √7)√n` in the sources searched on 27 December 2026. The proof has not been reviewed by a human expert.
- **Main Lean theorems** (namespace `W6Kashima`):
  - `kashima_conjecture` — real square-root form: `√(3 * (Fintype.card V : ℝ)) ≤ (G.minDegree : ℝ)`
  - `kashima_nat` — integer form: `3 * Fintype.card V ≤ G.minDegree ^ 2`
  - `Is2Connected.connected` — the 2-connectivity predicate implies connectivity
- **Verification summary** (Lean `v4.37.0-rc1`, 27 December 2026):
  - Exact SHA-256 match (`82,114` bytes, `1,664` lines), exit 0, zero warnings, zero `sorry`/`admit`/`native_decide`/custom axioms/`set_option`/linter suppressions, four narrow Mathlib imports.
  - Targeted `lake env leanchecker -v Dec26Conjectures.W6Kashima2ConnClaude` module replay passed in 44.3 s (781 MB peak sampled job working set; negative control with `debug.skipKernelTC` was rejected by `leanchecker`).
  - All 443 constants (411 theorems) depend strictly on subsets of `[propext, Classical.choice, Quot.sound]` (395 use all three, 11 use `propext`, 5 use none; only `Rch._unsafe_rec` is compiler-generated and unused).
  - Separate Lean semantic check proved `Is2Connected` equivalent to standard 2-vertex-connectivity (`≥ 3` vertices, connected, no cut vertex) and Diestel's form, confirmed `√(3n) ≤ d ↔ 3n ≤ d²`, and confirmed the witness is an induced 2-connected subgraph of exact order `ℓ`.
  - Independent Python audit tested 5,028 graphs meeting `δ² ≥ 3n` (including *every* such graph with `n ≤ 10`, edge-minimal augmented Kashima rings, circulants, clustered graphs, and random graphs), 0 failures. Negative controls confirmed Kashima's rings miss exactly order `5` (`t = 2, n = 8, δ = 3`), `8` (`t = 3, n = 21, δ = 6`), and `11` (`t = 4, n = 40, δ = 9`).
- **Search disclosures & caveats:** `AccelerateHumanity/open-math-swarm` branch `cloud/p02` holds a scouting note (`work/p02/scout/c001.json`) marking this conjecture `"open"` with no attempt or result on any branch; `Javiops/open-lemma` marks it open; `chy4pro/automath` has only mining notes; direct check of `FlareZ123/sniper` found only Kashima–Ozeki Conjecture 6 (unrelated odd coloring of `k`-trees). GitHub code search is incomplete, arXiv API was rate-limited, and the `L ≥ ℓ + 1` branch was not exercised by the 230 algorithmic test runs (resting on the Lean kernel proof and line-by-line audit). Mathlib `.olean` files were trusted without rebuilding.
- **Documentation:**
  - [`results/arxiv-2612.39670-kashima-2conn/REPORT.md`](results/arxiv-2612.39670-kashima-2conn/REPORT.md)
  - [`results/arxiv-2612.39670-kashima-2conn/REVIEW.md`](results/arxiv-2612.39670-kashima-2conn/REVIEW.md)
- **Reproduction:**

```bash
LEAN_NUM_THREADS=1 lake env lean Dec26Conjectures/W6Kashima2ConnClaude.lean
```

Checks in ~25–30 s on 1 thread with ~1.3 GB peak physical RAM (82 KB source). `Dec26Conjectures/W6Kashima2ConnClaude.lean` SHA-256:

```text
368628404dda89060389ea0b6e318a4e0e230070831fceeabee959f962ef8687
```

---

## Tuza's Conjecture Partial Bound: `3τ(G) ≤ t(G) + 2ν(G)`

- **Context:** Tuza's conjecture (1981) asks whether every finite simple graph satisfies `τ(G) ≤ 2ν(G)`, where `ν(G)` is the maximum number of edge-disjoint triangles and `τ(G)` is the minimum number of edges meeting every triangle. **The full conjecture remains open.** This module proves a sharp universal inequality relating `τ`, `ν`, and the triangle count `t(G)`, closing the `ν/t ∈ [1/4, 1/3]` gap left open by Chen, Diao, Hu and Tang (2016, [arXiv:1605.01816](https://arxiv.org/abs/1605.01816)).
- **Main Lean theorems** (namespace `F5TuzaClaude`):
  - `three_mul_cover_le` — `3τ(G) ≤ t(G) + 2ν(G)` for every finite simple graph
  - `tuza_of_triangleCount_le` — `t(G) ≤ 4ν(G) ⇒ τ(G) ≤ 2ν(G)` (`4` cannot be raised without proving the full conjecture; conditional on the conjecture being open)
  - `four_mul_packing_le_of_extremal` — `τ(G) ≥ 2ν(G) ⇒ t(G) ≥ 4ν(G)` (improves the `ν/t ≤ 1/3` observation credited to Puleo)
  - `three_mul_cover_eq_k4` — equality `3τ = t + 2ν` holds at `K₄`
  - `tuza_of_threshold_gt_four` — for any real `c > 4`, proving Tuza when `t ≤ cν` (every edge in a triangle) proves the full conjecture *(known mathematical reduction — Chen, Diao, Hu and Tang 2016, Theorem 3.3; only the Lean formalization is new)*
  - `triangle_threshold` — combines the new `t ≤ 4ν` half with the known `c > 4` half
  - `tuza_of_edge_threshold_lt_two` — for any real `c < 2`, proving Tuza when `c·t ≤ |E|` (every edge in a triangle) implies the full conjecture *(the sufficient half `|E| ≥ 2t` is Theorem 3.6 of Chen et al. 2016 and is not re-formalized here)*
  - `core`, `exchange` — the matching/independent-set lemma (`2|H| ≤ 3|M| + 2|I|`) and Gallai-style exchange lemma behind the main inequality
- **Related literature & unverified remarks:** The hard cubic case of `core` also follows from Biedl et al. (matching size `≥ (4n − 1)/9` in connected cubic graphs, as quoted in Munaro's thesis) together with Brooks' theorem (`α ≥ n/3`). See also Aharoni and Zerbib ([arXiv:1611.07497](https://arxiv.org/abs/1611.07497)), Henning, Löwenstein and Rautenbach (2012), Munaro (*Graphs and Combinatorics*, 2018), and Haxell, Kostochka and Thomassé. The `ν/|E|` heuristic paper argument and the conditional `4τ ≤ t + 4ν` remark included in `REPORT.md` are **not in Lean and not independently verified**.
- **Verification summary** (Lean `v4.37.0-rc1`, 27 December 2026):
  - Exact SHA-256 match (`64,773` bytes, `1,359` lines), exit 0 in 8.62 s (1.334 GB peak RSS on 1 thread), zero warnings, zero `sorry`/`admit`/`native_decide`/custom axioms/`set_option`/linter suppressions, no `import Mathlib`.
  - Targeted `lake env leanchecker -v Dec26Conjectures.F5TuzaClaude` module replay passed in 46.17 s (0.734 GB peak RSS).
  - All 9 `#print axioms` lines and all 56 `theorem` declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
  - All four definitions (`IsTriangleCover`, `IsTrianglePacking`, `triangleCoverNumber`, `trianglePackingNumber`) match upstream `google-deepmind/formal-conjectures` (`d3dbc6f0a6e87ee69238d653b045db30ca5a6c63`) by `rfl`/`Iff.rfl` (`Bridge.lean`), and finite `sInf`/`sSup` attainment is confirmed.
  - Independent Python audit (`verify_f5.py`, 485.3 s) tested 170,085 graph checks (including every graph type on ≤ 7 vertices and all 133,632 one-vertex extensions covering all 8-vertex graphs), 0 violations, and 4/4 negative controls failed as expected.
- **†Qualified novelty & prior-art disclosures:** No earlier statement of `3τ ≤ t + 2ν`, `t ≤ 4ν ⇒ τ ≤ 2ν`, `τ ≥ 2ν ⇒ t ≥ 4ν`, or the `c < 2` edge-ratio reduction was found in the sources searched on 27 December 2026 (including a direct check of `FlareZ123/sniper`, where all 26 Tuza hits concern Caro–Tuza supersaturation with zero overlap). This is **not** a priority guarantee and no human expert has refereed this work: Chen, Diao, Hu and Tang's 2018 follow-up (*Covering Triangles in Edge-Weighted Graphs*, [doi:10.1007/s00224-018-9860-7](https://doi.org/10.1007/s00224-018-9860-7), Springer 503 / ResearchGate 403), Chapter 2 of Tang's 2020 CityU PhD thesis, and restricted Zenodo deposit `10.5281/zenodo.19771943` could not be read directly.
- **Documentation:**
  - [`results/tuza-3tau-le-t-plus-2nu/REPORT.md`](results/tuza-3tau-le-t-plus-2nu/REPORT.md)
  - [`results/tuza-3tau-le-t-plus-2nu/REVIEW.md`](results/tuza-3tau-le-t-plus-2nu/REVIEW.md)
- **Reproduction:**

```bash
LEAN_NUM_THREADS=1 lake env lean Dec26Conjectures/F5TuzaClaude.lean
```

Checks in ~9 s on 1 thread with ~1.33 GB peak physical RAM (64.8 KB source). `Dec26Conjectures/F5TuzaClaude.lean` SHA-256:

```text
a16097d996ee45a838555982f76152c312893ff84b09d6282f047d44c00f006b
```
