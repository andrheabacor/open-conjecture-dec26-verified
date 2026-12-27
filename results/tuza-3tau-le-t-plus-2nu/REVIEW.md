# Independent review of F5-Claude: Tuza's conjecture, `3τ ≤ t + 2ν`

Date: 27 December 2026. Reviewer: separate review agent (no subagents). Target: [Dec26Conjectures/F5TuzaClaude.lean](../../Dec26Conjectures/F5TuzaClaude.lean).

## Verdict: VERIFIED

This is a correct **partial** result. Tuza's conjecture itself stays open, and the target says so.

- The Lean proofs, definitions and statements hold up. I found no defect in the Lean file.
- I found no earlier statement of `3τ ≤ t + 2ν` or of "`t ≤ 4ν` implies `τ ≤ 2ν`". This is **not** a priority guarantee: one closely related 2018 paper could not be read.
- The `c > 4` reduction is **known** (Chen, Diao, Hu and Tang 2016, Theorem 3.3). Do not promote it as new mathematics.
- "Optimal", "exactly 1/4" and "exactly 2" need a condition attached. See caveat 1.

| Gate | Result | Main evidence |
|---|---|---|
| 1. Lean and kernel | **PASS** | exit 0, no warnings, allowed axioms only, `leanchecker` replay exit 0, below 2.0 GB |
| 2. Statement and mathematics | **PASS** | definitions equal to upstream by `rfl`/`Iff.rfl`; every step read; no gap found |
| 3. Independent computation | **PASS** | 170,085 graphs, no violation; construction, lemma and negative-control checks pass |
| 4. Prior art | **PASS with caveats** | main claims not found elsewhere; one component known; some sources unreadable |

## Gate 1: Lean and kernel

**File.** SHA-256 `a16097d996ee45a838555982f76152c312893ff84b09d6282f047d44c00f006b`, 64,773 bytes, 1,359 lines. No BOM, CR, control, bidirectional or zero-width characters. The hash was the same at the end of the review.

**Token scan** (`scan.log`). None of `sorry`, `admit`, `native_decide`, `unsafe`, `implemented_by`, `extern`, `partial`, `opaque`, `ofReduceBool`, `trustCompiler`, `set_option`, or macro/elaborator commands. `axiom` appears only in the nine `#print axioms` lines.

All runs used `LEAN_NUM_THREADS=1` in a job object capped at 2.0 GB. RSS is the sampled sum over the process tree.

| Step | Exit | Time | Peak RSS | Log |
|---|---|---|---|---|
| `lake env lean` | 0, zero warnings | 8.62 s | 1.334 GB | `lean.log` |
| Compile `.olean` into review workspace | 0 | 8.02 s | **1.347 GB** (highest) | `compile.log` |
| Axioms of 56 theorems | 0 | 6.27 s | 1.087 GB | `all_axioms.log` |
| `leanchecker -v` on this module | 0 | 46.17 s | 0.734 GB | `checker.log` |
| Bridge to upstream definitions | 0 | 11.44 s | 1.117 GB | `bridge.log` |

- All seven headline theorems plus `core` and `exchange` depend only on `propext`, `Classical.choice` and `Quot.sound`. So do all 56 declarations written as `theorem` at the start of a line. The one `@[simp] theorem mem_tri` was not listed separately, but any axiom it used would show up in its dependents.
- `leanchecker` replayed the target module. It did not replay Mathlib.
- `lake build` and `leanchecker --help` were never run.
- The first bridge attempt failed because of an elaboration mistake in my own restatement. It was not a target defect (`bridge_first_attempt.log`).

## Gate 2: statement and mathematics

**Fidelity.** Compared with `formal-conjectures` `main` at `d3dbc6f0a6e87ee69238d653b045db30ca5a6c63`. The four definitions are textually identical. `Bridge.lean` proves:

- the target's definitions equal the upstream ones, and `TuzaConjecture` is the upstream statement, by `rfl`/`Iff.rfl`;
- the main inequality, the `t ≤ 4ν` case, the extremal bound and both threshold results, restated in upstream terms;
- `triangleCount` equals `(cliqueFinset 3).card`;
- for finite graphs the `sInf` and `sSup` are attained, so no junk value makes a statement vacuous.

**Proof steps checked by reading the whole file:**

1. *Edge in at least 3 triangles.* Deleting it lowers `t` by at least 3 and `τ` by at most 1, and `ν` does not rise. Correct.
2. *Every edge in at most 2 triangles.* The conflict graph H has maximum degree at most 3. Three pairwise adjacent triangles either share one edge, which this case excludes, or are faces of a K4, whose fourth face is then present. Correct.
3. *`core`: `2|H| ≤ 3|M| + 2|I|`.* Strong induction. The reductions for degrees 0, 1 and 2 and for K4 components keep the hypotheses. The cubic triangle-free case uses `exchange`. Correct.
4. *Finish.* `I` is a packing and `τ ≤ |H| − |M|`, so `3τ ≤ t + 2ν`. Correct.
5. *Reductions.* `G ⊔ mK4` for `c > 4`, and `G ⊔ G ⊔ book` for `c < 2`. Integrality (`τ ≥ 2ν + 1` gives `2τ + 1 > 2(2ν + 1)`) is used correctly.

**Edge cases.** Empty vertex type, edgeless and triangle-free graphs, `ν = 0`, disconnected graphs, K4 and K5 all behave. The headline statements use no natural-number subtraction or division. Real casts are used for thresholds, and `c ≤ 0` is harmless in the edge version. `three_mul_cover_le` works in every universe. `TuzaConjecture` and the reductions quantify over `Type`, as upstream does.

**Both hypotheses in `core` are needed.** It fails for a triangle outside any K4 (6 > 5) and for K5 (10 > 8). The main inequality fails for three faces of a K4 taken without the fourth, so it is a graph result and not a general 3-uniform hypergraph result.

## Gate 3: independent computation

`verify_f5.py` and `verify_f5.log`: `ALL PASSED`, exit 0, 485.3 s. The exact solvers are my own. No author script was run or imported.

| Check | Size | Result |
|---|---|---|
| Solver against brute force | 3,000 | all agree |
| Every graph type on at most 7 vertices | 1,253 | no violation |
| Every one-vertex extension of the 7-vertex types (covers all 8-vertex graphs) | 133,632 | no violation |
| Random graphs, 9–13 vertices | 12,000 | no violation |
| K3/K4/K5 gluings | 12,000 | no violation |
| Hill-climbing for low slack | 11,200 | no violation |
| Both threshold constructions, exact invariants | 432 | all match |
| Hypothetical counterexamples, arithmetic only | 9,504 | all transfer |
| `core` on every eligible graph type up to 7 vertices; on 8-vertex extensions; on random near-cubic graphs; on real conflict graphs | 136; 1,968; 749; 6,000 | all hold |
| `exchange`, all maximum matchings, up to 6 vertices | 6,166 | all hold |
| Negative controls | 4 | all fail as they should |

- The graph rows count labelled or repeated graphs, not distinct isomorphism types. Named graphs (K3–K8, books, wheels, Petersen, icosahedron, Paley 13, disjoint unions and others) also pass.
- Equality occurs at K4, disjoint K4s, K4s sharing one vertex, W5 and K4□K4.
- Graphs with `3ν < t ≤ 4ν`, where the 2016 theorem is silent, are common: 20,013 of the 133,632 extensions.

**Two faults in my own script, both fixed:**

- Run 1 passed until its solver became too slow on disjoint K4s (`verify_f5_run1_aborted.log`).
- Run 2 stopped with an assertion in my `core` test. An operator-precedence error let a graph outside the lemma's hypotheses through (a C3 with an isolated vertex) (`verify_f5_run2_script_bug.log`). One negative control was also written so that it could not fail. I fixed both, added direct tests of the filter, and reran everything.

## Gate 4: prior art, claim by claim

| Claim | Finding |
|---|---|
| `3τ ≤ t + 2ν` | **Not found.** Nearest: `3τ ≤ t + 3ν`, which is what CDHT 2016 Theorem 3.1 amounts to; and `2τ ≤ t + ν` in `lefttosolve2/open-math-agents` (R1.H2.R2). The new bound is at least as strong as both, because `ν ≤ t`. |
| `t ≤ 4ν ⇒ τ ≤ 2ν` | **Not found.** CDHT 2016 Corollary 3.2 has `t ≤ 3ν`. That paper names the interval from 1/4 to 1/3 for `ν/t` as the gap left to bridge, and this result closes it. |
| `τ ≥ 2ν ⇒ t ≥ 4ν` | **Not found.** Improves the `ν/t ≤ 1/3` observation that CDHT credit to Puleo. Immediate from the main inequality. |
| `c > 4` implies the full conjecture | **Known.** CDHT 2016 Theorem 3.3, with the same K4 padding. The formalization is the contribution. The target's report says this. |
| `triangle_threshold` | Combines the new `t ≤ 4ν` half with the known `c > 4` half. |
| `c < 2` in `c·t ≤ \|E\|` implies the full conjecture | **Not found.** CDHT 2016 Theorem 3.8 reaches only constants below 3/2. The sufficient half (`\|E\| ≥ 2t`) is their Theorem 3.6 and is not in this Lean file. |
| Equality at K4 | Elementary. |

CDHT 2016 is Chen, Diao, Hu and Tang, [arXiv:1605.01816](https://arxiv.org/abs/1605.01816), read in full.

**How deep is it?** Moderate. The hard case of `core` also follows from published results: Biedl et al. (a connected cubic graph on n vertices has a matching of size at least (4n − 1)/9, as quoted in Munaro's thesis) together with Brooks' theorem (an independent set of size at least n/3). The report should cite related techniques it does not mention:

- Aharoni and Zerbib, [arXiv:1611.07497](https://arxiv.org/abs/1611.07497): the same matching and independent-set skeleton, for conflict degree at most 2.
- Henning, Löwenstein and Rautenbach (2012): a related inequality for subcubic graphs.
- Munaro (*Graphs and Combinatorics*, 2018) and Haxell, Kostochka and Thomassé: subcubic triangle graphs and K4-free flat graphs.

**Sources searched.** arXiv papers up to late December 2026, including two the report does not cite and that do not overlap ([2610.15539](https://arxiv.org/abs/2610.15539), whose "`c < 2`" is a different condition, and [2611.11128](https://arxiv.org/abs/2611.11128)); citing-paper lists; PALOMAR; `formal-conjectures`; GitHub issues, repositories, commits and code; and text from about 80 repositories, searched in several notations (`grep_texts.log`, `grep_broad.log`, `github_search.log`).

- Supplemental direct check of `FlareZ123/sniper` (`problems/` and issues): 26 Tuza hits, all concerning Caro–Tuza supersaturation, zero overlap.

### Not read or incomplete

- **Most important: Chen, Diao, Hu and Tang, *Covering Triangles in Edge-Weighted Graphs* (2018), [doi:10.1007/s00224-018-9860-7](https://doi.org/10.1007/s00224-018-9860-7).** Full text not obtained: Springer returned 503 every time and ResearchGate 403. Its advertised weighted conditions use 1/3, 1/4 and 2, the same constants as 2016, which suggests no overlap but does not prove it.
- Tang's 2020 CityU thesis covers the same material in Chapter 2. The PDF sits behind a click-through agreement that forbids robots, so I did not open it: `http://lbms03.cityu.edu.hk/theses/ftt/phd-cs-53948823.pdf`
- Zenodo deposit `10.5281/zenodo.19771943` is restricted and claims a general result. It cannot be assessed. Other Zenodo items were judged from search snippets or page descriptions only.
- Semantic Scholar and OpenAlex rate-limited some citation queries (HTTP 429). zbMATH was skipped because its robots.txt disallows this agent.
- GitHub searches returned at most the first 100 results per query, and code search misses content. GitHub's rate limit or dropped connections cut off a few late queries.
- Several repository downloads were cut short. I fetched the missing files whose names looked relevant (`fill_truncated.log`), except in `samuelmasse/tuza-rank-four-lean`, where only 150 of 1,456 were fetched. Very large generated files were skipped, and `open-math-agents` and `trureturing` were searched only through GitHub and selected files.

## Caveats to carry into any promotion

1. **"Optimal threshold" is conditional.** If Tuza's conjecture is true, then every constant works and 4 is not optimal in the ordinary sense. What is proved: any `c > 4` version is equivalent to the full conjecture. The report's body says this, but its table says "Threshold is exactly 1/4" and "exactly 2". Suggested wording: "4 cannot be raised without proving the full conjecture."
2. **Credit the `c > 4` reduction** to Chen, Diao, Hu and Tang.
3. **Outside this verification:** the `ν/|E|` threshold of 1/4 in the report is a paper argument only. It is not in Lean and I did not check it. The same goes for the report's conditional `4τ ≤ t + 4ν` remark.
4. **Priority:** have a person read the 2018 paper or Chapter 2 of the thesis before any public claim of novelty. Until then, say "no earlier statement found".
5. The report's line that neither `leanchecker` nor an independent review was run is now out of date.

## Scope

I wrote only inside the review workspace. The target file and the prover workspace were not modified, nothing was copied to the verified folder, and there were no commits, pushes or subagents.
