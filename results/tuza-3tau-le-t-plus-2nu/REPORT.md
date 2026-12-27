# F5: Tuza's conjecture (1981)

Date: 27 December 2026. Track: `f5-tuza-claude`.

## Verdict: PARTIAL

Tuza's conjecture (`τ(G) ≤ 2ν(G)` for every finite simple graph) **remains open**. Nothing here proves or disproves it.

What is proved, and checked in Lean, is a sharp inequality valid for every finite simple graph:

> **3τ(G) ≤ t(G) + 2ν(G)**

Here `t` is the number of triangles, `ν` the maximum number of edge-disjoint triangles, and `τ` the minimum number of edges meeting every triangle. It gives Tuza's bound for every graph with `t ≤ 4ν`, and the constant 4 cannot be raised without proving the whole conjecture.

The closest earlier result found is Chen, Diao, Hu and Tang (2016), who proved Tuza's bound for `t ≤ 3ν` and described the gap between 1/3 and 1/4 as what was left on this route. A bounded search found no earlier statement of the inequality or of the `t ≤ 4ν` case. That is not a guarantee of priority (one 2018 follow-up paper and a 2020 thesis chapter could not be read directly; see [Limits and disclosures](#limits-and-disclosures)). An independent 4-gate audit subsequently passed all four gates (see [`REVIEW.md`](REVIEW.md)); no human expert has refereed this work.

## Theorems in Lean

File: [Dec26Conjectures/F5TuzaClaude.lean](../../Dec26Conjectures/F5TuzaClaude.lean), namespace `F5TuzaClaude`.

| Theorem | Statement |
|---|---|
| `three_mul_cover_le` | `3τ ≤ t + 2ν` for every graph on a finite vertex type |
| `tuza_of_triangleCount_le` | `t ≤ 4ν` implies `τ ≤ 2ν` |
| `four_mul_packing_le_of_extremal` | `τ ≥ 2ν` implies `t ≥ 4ν`, so every extremal graph and every counterexample has at least `4ν` triangles |
| `three_mul_cover_eq_k4` | equality in the main inequality at K4 |
| `tuza_of_threshold_gt_four` | for any real `c > 4`, proving Tuza when `t ≤ cν` (graphs with every edge in a triangle) proves the full conjecture *(known mathematical reduction — Chen, Diao, Hu and Tang 2016, Theorem 3.3; Lean formalization is new)* |
| `triangle_threshold` | both halves together: `t ≤ 4ν` is a theorem, and for each `c > 4` the `t ≤ cν` case is equivalent to the full conjecture |
| `tuza_of_edge_threshold_lt_two` | for any real `c < 2`, proving Tuza when `c·t ≤ \|E\|` (graphs with every edge in a triangle) proves the full conjecture |
| `core`, `exchange` | the two combinatorial lemmas behind the main inequality |

The definitions `IsTriangleCover`, `IsTrianglePacking`, `triangleCoverNumber` and `trianglePackingNumber` are word-for-word those of `FormalConjectures/Wikipedia/TuzaConjecture.lean` in `google-deepmind/formal-conjectures` (verified identical via `rfl`/`Iff.rfl` at commit `d3dbc6f0a6e87ee69238d653b045db30ca5a6c63` in [`REVIEW.md`](REVIEW.md)). `TuzaConjecture` in the file is the same statement as `tuza_conjecture` there, written as a `Prop`. It is used only as a hypothesis target or in equivalences and is never asserted.

## Proof of the main inequality

Induct on the number of triangles.

1. **Some edge lies in at least 3 triangles.** Delete it. `t` falls by at least 3, `τ` falls by at most 1, and `ν` does not rise. The inequality for the smaller graph gives it for the original.
2. **Every edge lies in at most 2 triangles.** Let H be the graph whose vertices are the triangles of G, adjacent when they share an edge. Then H has maximum degree at most 3. Three pairwise adjacent triangles are three faces of a K4, so the fourth face is present too: every triangle of H lies in a K4 of H.
3. **Lemma `core`.** Such an H has a matching M and an independent set I with `2|H| ≤ 3|M| + 2|I|`.
4. **Finish.** The independent set is a packing, so `|I| ≤ ν`. Cover each matched pair by its shared edge and each other triangle by one edge, so `τ ≤ |H| − |M|`. Hence `3τ ≤ 3|H| − 3|M| ≤ |H| + 2|I| ≤ t + 2ν`.

For `core`, vertices of degree 0, 1 and 2 and K4 components are removed by local reductions. In the remaining cubic, triangle-free case, the matching-exchange lemma `exchange` (in the style of Gallai's lemma) finds a vertex z whose closed neighbourhood can be removed while the matching number drops by at least 2.

The graph hypothesis is needed. For the family of three faces of a K4 without the fourth, `t = 3`, `ν = 1`, `τ = 2`, and the inequality fails.

## Related literature

The independent audit noted that the hard cubic case of `core` also follows from published results — Biedl et al. (every connected cubic graph on `n` vertices has a matching of size at least `(4n − 1)/9`, as quoted in Munaro's thesis) together with Brooks' theorem (`α ≥ n/3`) — and flagged the following closely related papers:

- **Aharoni and Zerbib**, [arXiv:1611.07497](https://arxiv.org/abs/1611.07497): the same matching and independent-set skeleton, for conflict degree at most 2.
- **Henning, Löwenstein and Rautenbach (2012)**: a related inequality for subcubic graphs.
- **Munaro (*Graphs and Combinatorics*, 2018)** and **Haxell, Kostochka and Thomassé**: subcubic triangle graphs and K4-free flat graphs.

## Comparison with Chen, Diao, Hu and Tang

*Sufficient conditions for Tuza's conjecture on packing and covering triangles*, [arXiv:1605.01816](https://arxiv.org/abs/1605.01816). Their results concern graphs in which every edge is in a triangle.

| Ratio | Proved in 2016 to give Tuza | 2016: any smaller constant gives the full conjecture | Now |
|---|---|---|---|
| `ν/t` | ≥ 1/3 | below 1/4 | **≥ 1/4 suffices.** 4 cannot be raised without proving the full conjecture (Lean) |
| `\|E\|/t` | ≥ 2 | below 3/2 | below 2 already implies the full conjecture — any constant below 2 implies the full conjecture (new half in Lean; the sufficient half `\|E\| ≥ 2t` is Theorem 3.6 of Chen et al. 2016, not re-formalized) |
| `ν/\|E\|` | ≥ 1/4 | below 1/5 | below 1/4 implies the full conjecture under a heuristic paper argument (**paper argument only — not in Lean and not independently verified**) |

- **Credit for `c > 4`:** the K4-padding reduction behind `tuza_of_threshold_gt_four` is **Chen, Diao, Hu and Tang (2016), Theorem 3.3**. Only the Lean formalization is new.
- Note that "4 cannot be raised" and "any constant below 2 implies the full conjecture" are conditional statements: if Tuza's conjecture itself is true, every constant holds unconditionally.
- They note that extremal graphs satisfy `ν/t ≤ 1/3`, crediting Puleo. This improves to `ν/t ≤ 1/4`, attained by K4.
- The `|E|/t` construction takes two copies of a counterexample plus a large book (many triangles on one common edge).

**Paper argument for `ν/|E|` (NOT in Lean and NOT independently verified).** Suppose F has `τ(F) ≥ 2ν(F) + 1` and fix δ > 0. Baron and Kahn ([arXiv:1408.4870](https://arxiv.org/abs/1408.4870)) give arbitrarily large graphs B with `τ(B) > (1/2 − ε)|E(B)|` and `ν(B) < (1/4 + ε)|E(B)|`. The bound `τ ≤ 2ν + o(n²)` (Krivelevich; Haxell and Rödl) forces `ν(B) ≥ (1/4 − ε′)|E(B)|` for these dense graphs. Add k disjoint copies of F, where k is a small constant (depending on δ and F) times `|E(B)|`. For small ε, ε′ the union still has `ν/|E| ≥ 1/4 − δ`. If Tuza held for the union, then `k ≤ 2ν(B) − τ(B) ≤ 3ε|E(B)|`, which is false once ε is small enough. This relies on the cited theorems as published and has not been formalized in Lean or independently verified.

## Prior-art map (searched globally on 27 December 2026)

Most 2026 items below are preprints or repositories. "Reported" means the claim was read without checking or rebuilding its proof.

**General constant `τ ≤ Cν`.** The published bound is Haxell's 66/23 ≈ 2.87. Later reported improvements include:

| Bound | Source as reported |
|---|---|
| 63/22, 165/59 | Yi; Wang (arXiv:2609.13831) |
| 81/29 | Hughes (PALOMAR-2026-11-22-000018) |
| 8/3 | Vuong (arXiv:2612.12882) |
| 1132/425 | Peng and Wu; also 195/76 for K4-free graphs |
| 624/235 ≈ 2.655 | AaKanrui, Lean |
| 3378/1273 ≈ 2.6536 | ProgramComputer, Lean |
| 3462/1411 ≈ 2.4536 and 49/20 = 2.45 | Shi, working manuscripts; independent check pending when read |

This line is crowded and moving quickly, so this work did not compete on the constant.

**Restricted classes (reported).** Maximum degree ≤ 7 and ≤ 10; low maximum average degree; 4-colourable, planar, tripartite, random, split and very dense graphs; every edge in at most 3 triangles (AI Math Experiments, `tuza-overlap-three`, Lean); no triangle with two edges of multiplicity ≥ 3 (1337isnot1337, `tuza-single-spine-triangles`); books and two-hub graphs; small `ν` (Lean files for `ν ≤ 3` and both branches of a `ν = 4` reduction in `lefttosolve2/open-math-agents`).

**Closest to this result.**

- **Chen et al. 2016**, above.
- **`open-math-agents`**, reduction `TuzaConjecture.tuza_conjecture.R1.H2.R2`: records `2τ ≤ t + ν`, hence `t ≤ 3ν`, and leaves `t > 3ν` open.
- **`tuza-single-spine-triangles`** has the nearest proof technique: the same conflict graph of maximum degree 3 and a matching/independent-set lemma. Its lemma gives `|H| − |M| ≤ 2|I|`, which is a different inequality from `core`, and its theorem needs a structural hypothesis.
- **`tuza-overlap-three`** proves `τ ≤ 2ν` when no edge is in 4 or more triangles, with a heavy-edge deletion corollary. Direct deletion from that theorem does not give the `t ≤ 4ν` case. Taking its theorem as given, combining it with the inequality here would yield `4τ ≤ t + 4ν` for all graphs. **That remark is conditional on an unverified external proof, is not in Lean, and is not independently verified or claimed as a result.**

**Trackers.** [solved-conjectures #312](https://github.com/1337isnot1337/solved-conjectures/issues/312), [open-math-research #343](https://github.com/ProgramComputer/open-math-research/issues/343). In `formal-conjectures` the general statement is marked open, both in `Wikipedia/TuzaConjecture.lean` and `ErdosProblems/167.lean`.

## Checks

**Lean (prover run).** `lake env lean Dec26Conjectures\F5TuzaClaude.lean` with `LEAN_NUM_THREADS=2`: exit 0, no warnings, 38 s, peak physical memory 948 MB. Run again at the end with identical output. All nine `#print axioms` lines are exactly `[propext, Classical.choice, Quot.sound]`. The file contains no `sorry`, `admit`, `native_decide`, custom `axiom`, `unsafe`, `implemented_by` or `set_option`, and does not `import Mathlib`. Prover output log: `lean_check_output.txt` (retained in archive).

**Independent 4-gate audit ([`REVIEW.md`](REVIEW.md)).** Separate verification ran `LEAN_NUM_THREADS=1 lake env lean` (exit 0, 8.62 s, 1.334 GB peak RSS), `lake env leanchecker -v Dec26Conjectures.F5TuzaClaude` (exit 0, 46.17 s, 0.734 GB peak RSS), axiom audits across all 56 `theorem` declarations (standard axioms only), `Bridge.lean` (`rfl`/`Iff.rfl` match to upstream `formal-conjectures`), and an independent 170,085-graph Python verification (`verify_f5.py`, 0 violations, 4/4 negative controls failing as expected).

**Python, graphs (prover sanity check).** `tuza_sanity.py` / `sanity_output.txt` (retained in archive).

- 49,289 graph checks: all 33,867 labelled graphs on up to 6 vertices, 22 named graphs, 12,000 random graphs on 7 to 12 vertices, 3,000 random triangle gluings and 400 circulants.
- No violation of `3τ ≤ t + 2ν` and no counterexample to Tuza.
- 11,333 non-trivial equality cases of the inequality; 815 graphs with `τ = 2ν`; 48,795 graphs with `t ≤ 4ν`.
- The two solvers agreed with brute force on 1,500 graphs. Additivity over disjoint unions held on 1,500 pairs.

| Graph | t | ν | τ | t + 2ν − 3τ |
|---|---|---|---|---|
| K4 | 4 | 1 | 2 | 0 |
| K5 | 10 | 2 | 4 | 2 |
| K6 | 20 | 4 | 6 | 10 |
| K7 | 35 | 7 | 9 | 22 |
| K8 | 56 | 8 | 12 | 36 |
| Wheel W5 | 5 | 2 | 3 | 0 |

**Python, core lemma (prover sanity check).** `core_sanity.py` / `core_sanity_output.txt` (retained in archive).

- 11,789 graphs satisfying the lemma's hypotheses, no violation, 111 tight. One is a 22-vertex cubic graph with no perfect matching.
- 4,000 conflict graphs built from real graphs all satisfied the hypotheses.
- Both hypothesis-dropping examples fail as expected.

After the prover graph run, one docstring line in `tuza_sanity.py` was changed; the script still parses, and the 334-second run was not repeated.

## Limits and disclosures

- **Independent audit vs. human refereeing.** An independent 4-gate audit subsequently ran `leanchecker -v`, upstream definition equivalence checks, an independent 170,085-graph Python verifier, and a global prior-art check (see [`REVIEW.md`](REVIEW.md)). However, **no human expert has refereed the proof or the novelty claim**.
- **Search limits.** GitHub code search returned nothing for multi-word phrases, so it is weak evidence. Only 260 of 3,273 matching files in one large repository were fetched, and two repository listings were truncated. A supplemental direct check of `FlareZ123/sniper` (`problems/` and issues) found 26 Tuza entries, all concerning Caro–Tuza supersaturation (zero overlap). The Semantic Scholar citation list was unavailable (HTTP 429). OpenAlex listed 7 papers citing the conference version of Chen et al.; titles were read, not full texts.
- **Not ruled out (no earlier statement found, not a priority guarantee).** The text of the same authors' 2018 follow-up, *Covering Triangles in Edge-Weighted Graphs* ([doi:10.1007/s00224-018-9860-7](https://doi.org/10.1007/s00224-018-9860-7)), could not be obtained (Springer 503, ResearchGate 403). Chapter 2 of Tang's 2020 CityU PhD thesis was not opened (click-through agreement forbids robots). A restricted Zenodo deposit (`10.5281/zenodo.19771943`) claiming a general result has no public files and could not be assessed.
- **Scope.** No subagents, no `lake build`, no commits or pushes during prover execution. The `ν/|E|` paper argument and the conditional `4τ ≤ t + 4ν` remark are outside both Lean and the independent audit.
