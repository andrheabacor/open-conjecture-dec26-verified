# F2c-Codex independent audit: acyclic edge colouring at maximum degree 7 and 8

> **Gate 1 completed on 28 December 2026, after this audit was written.** The audit below was on hold only because the single 36 MB file had not finished a full run. It has now. On an otherwise quiet PC, the exact file (SHA-256 `5b30d01ca9f3995acc31396d6987838d6588da1312c171ef1d1321fa86c14bd5`) compiled with exit 0 and no warnings in 82 minutes, using one thread and a hard 1.55 GB limit on the Lean process (1.87 GB peak for the whole job). `leanchecker` then replayed the exact module with exit 0 in 75 minutes (1.24 GB peak). All ten printed theorems use only `propext`, `Classical.choice` and `Quot.sound`. This run was made by the project coordinator, not by the auditor. The rest of the audit is unchanged.

The logs and scripts named here are kept with the audit and are not in this repository.

28 December 2026 NZDT · auditor `Math Review [F2c]` (Claude Opus 5.6), no subagents · [audited source](../../Dec26Conjectures/F2cAcyclicD7Codex.lean) (not modified)

SHA-256 `5b30d01ca9f3995acc31396d6987838d6588da1312c171ef1d1321fa86c14bd5` · 36,304,135 bytes · 36,041 lines

## Verdict

| Question | Answer |
|---|---|
| Δ ≤ 7 ⇒ a′(G) ≤ 15, and `StarExt 7 6 k ↔ 15 ≤ k` | **VERIFIED** |
| Δ ≤ 8 ⇒ a′(G) ≤ 18, and `StarExt 8 7 k ↔ 18 ≤ k` | **VERIFIED** |
| Did the exact file meet Gate 1 as the brief wrote it? | **NO.** I have no completed run of the single 36 MB file. |
| Overall | **Mathematics VERIFIED. Promotion of this file is ON HOLD** until the requester decides on Gate 1 (options below). |

Nothing I found suggests an error in either theorem. The open item is a resource limit.

| Gate | Δ ≤ 7 | Δ ≤ 8 | Deciding evidence |
|---|---|---|---|
| 1. Kernel, replay, axioms | Passed on the split copy. **Exact-file run not completed.** | Same | 18/18 pieces check and replay. 11,309/11,309 theorems use only allowed axioms. |
| 2. Fidelity and checker | PASS | PASS | Five `Iff.rfl` proofs against the pinned upstream text |
| 3. Independent verifier | PASS | PASS | Every case of both certificates replayed. 0 graph failures. |
| 4. Prior art | PASS within the documented search | PASS within the documented search | No earlier claim of ≤ 15 or ≤ 18 found |

### Options for Gate 1

1. **Accept the split check** as the kernel evidence. It covers the same source text.
2. **Approve one more exact-file run** with a hard memory cap on `lean.exe` (the F8 audit used 1,550 MB), or with a higher limit.
3. **Publish in split form.** No piece needed more than 1.32 GB or 13 minutes. That would be a new set of files and needs its own hash check.

I did not choose option 2 myself, because the brief says to stop and report if memory passes 2.0 GB.

## Gate 1. Kernel, replay, axioms

**Hash, size and scan: PASS** (scan.log). Whole file, comments included.

- Zero matches for `sorry`, `admit`, `native_decide`, `unsafe`, `implemented_by`, `extern`, `nolint`, `linter`, `trustCompiler`, `ofReduce`, `skipKernelTC`, `debug`, `csimp`, `opaque`, `macro`, `run_cmd`, `#eval`, `initialize`.
- `axiom` occurs only in 10 `#print axioms` lines.
- Exactly three `set_option` lines, all on the allowed list: `Elab.async false`, `maxRecDepth 4096`, `maxHeartbeats 2000000`.
- Five specific Mathlib imports. No hidden, zero-width or bidirectional characters.

**Exact single file: NOT COMPLETED.** Two attempts, one thread each.

| Attempt | Outcome | Time | Peak, whole process tree | Peak, Lean process | Errors printed |
|---|---|---|---|---|---|
| 1. Check (log (`lean_attempt1_timelimit.log`), telemetry (`resources_lean_attempt1_timelimit.json`)) | Stopped by my tools' 2-hour limit | 7,193 s | 1.460 GB | not recorded | none |
| 2. Compile, same file (log (`compile_stopped_over_2GB.log`), telemetry (`resources_compile_stopped_over_2GB.json`)) | Stopped by my guard at the 2.0 GB rule | 3,226 s | **2.003 GB** | 1.679 GB | none |

The tree figure adds cmd, lake and Lean, and counts shared pages more than once. Neither attempt gave a Lean exit code, so neither counts as a pass. No exact-file `.olean` exists, so `leanchecker` could not replay the exact module either. The author's report says its own combined run was also unfinished. The brief's estimate of 15–25 minutes is too low for this PC.

**Same text, split into 18 modules: PASS.** make_split.py cuts only at the author's own link lemmas. The pieces rejoin **byte for byte** to the audited SHA-256 (split.json (`split/split.json`)). Each piece gets only a header (imports, namespace, `variable` lines, the same options) and closing `end` lines.

| Step | Exit | Total time | Largest peak, whole tree |
|---|---|---|---|
| Check and compile, 18 modules (logs (`splitlogs`), summary (`runsplit.log`)) | 0 for all, no warnings | 6,711 s | 1.316 GB |
| `leanchecker -v`, 18 modules (logs (`replaylogs`), summary (`runreplay.log`)) | 0 for all | 4,881 s | 1.180 GB |
| Axioms of every theorem (log (`all_axioms.log`), check (`all_axioms.json`)) | 0 | 105 s | 0.971 GB |

- 295 + 10,829 = 11,124 certificate segments, all checked.
- 11,309 theorems and lemmas in the source, 11,309 in the axiom log, none missing. All are within `[propext, Classical.choice, Quot.sound]`. No `sorryAx`, no `ofReduceBool`.
- The replay checks these modules against compiled Mathlib. It does not rebuild Mathlib.

**What the split does and does not show.** The same declarations, in the same order, with the same text, pass the same kernel. It does not show that the one-file form finishes within 2.0 GB.

## Gate 2. Meaning and checker

**Definitions** (Fidelity_split.lean, log (`Fidelity_split.log`), exit 0). The upstream text was fetched at commit `d3dbc6f0a6e87ee69238d653b045db30ca5a6c63`.

- `same1` to `same5`: all five definitions match upstream by `Iff.rfl`.
- `upstream7`, `upstream8`: both bounds hold for the upstream predicate, for any finite `{V : Type*}`. The only hypothesis is the degree bound.
- `plain7`, `plain8` (my addition): there is one colour per edge, edges sharing a vertex differ, and every cycle has at least three colours. My first proof of this lemma had errors in my own script (kept (`Fidelity_attempt1_my_script_errors.log`)).

**Checker.** I read the reduction, all definitions, every soundness lemma and the lower bound, and found no gap.

- **Reduction.** Vertices are inserted one at a time. A conflict is an alternating path that would close a two-coloured cycle. Endpoint uniqueness follows from properness and acyclicity.
- **Push and reuse.** Reuse needs a real row permutation, a column injection, matching columns and a type already closed. A pointer past the stack gives an empty ban set and is rejected.
- **Cut.** The budget inequality is strict, and every mask cheaper than the threshold must already be closed. Zero thresholds and zero remaining colours are rejected.
- **Reserve and witness.** A reservation needs a strict counting inequality after earlier ones. Missing conflict children fail, and so do surplus witnesses.
- **Chaining.** Adjacent segments share the same stack term. The first stack is the empty prefix and the last is empty.
- **Lower bounds.** `starExt_lower` gives 2d + ⌊r/2⌋ ≤ k. This limits the extension method. It is **not** a lower bound for any graph's a′.

Soundness is itself proved in Lean, so the C search program does not have to be trusted.

**Lean against Python** (NegControls_split.lean, exit 0): Lean's `exec` agrees with my checker on 54 bit-flipped segments (42 rejected, 12 accepted), and on the hand-made controls.

## Gate 3. Independent verifier

verify_independent.py (log (`verify_independent.log`)) was written from scratch and reads the literals from the `.lean` file. I did not run, import or read the author's `verify.py`, `unpack.py`, `solver.c` or `compact.c`.

| | Δ 7, 15 colours | Δ 8, 18 colours |
|---|---:|---:|
| Segments | 295 | 10,829 |
| Cases | 24,723 | 662,837 |
| Reuse steps | 15,544 | 333,287 |
| Cuts | 2,212 | 55,938 |
| Winning ends | 6,967 | 273,612 |
| Witnesses | 35,230 | 1,514,201 |
| Conflict children | 28,263 | 1,240,589 |
| Masks checked at cuts | 283,136 | 14,320,128 |

All equal the author's table.

- **A false alarm of mine.** My first run rejected 117 segments, because 271 reuse steps leave out a trailing column index 0. Lean reads the missing digit as 0, and all 271 completed maps are valid. My rule was stricter than Lean's, so I corrected it and kept the first log (`verify_attempt1_strict_colcount.log`).
- **Negative controls** (log (`negative_controls.log`)): 12,474 of 12,474 targeted corruptions rejected. In the "colour already present" test, 496 of 595 were rejected for a different reason than intended (not injective). Of 3,570 random bit flips, 35 were accepted. I read these as valid alternative proofs, and Lean confirmed the 12 I sent it.
- **Graphs** (log (`graph_checks.log`)): random insertion order, no recolouring, a fresh union-find check. 560 runs at Δ ≤ 7 and 585 at Δ ≤ 8, **0 failures**. These include K₈, K₇,₇, K₉, K₈,₈, hypercubes, Hoffman–Singleton, random regular, irregular and disconnected graphs. Five broken colourings were all rejected.
- **Abstract stars** (log (`stress_checks.log`)): 15,000 random systems, all solved. The obstruction has 0 solutions at 14 and 17 colours, 35,640 at 15 and 576,576 at 18.
- **The report's two example graphs** (log (`realised_check.log`)): confirmed. With old edges fixed, the 158-vertex graph has 0 extensions at 14 colours and the 261-vertex graph has 0 at 17. One more colour works. From scratch they need 7 and 8.

## Gate 4. Prior art

| Source | Δ = 7 | Δ = 8 | Status |
|---|---:|---:|---|
| **This work** | **15** | **18** | |
| Esperet–Parreau, 4(Δ−1) | 24 | 28 | Published, not disputed in anything I found |
| Giotis et al., ⌈3.74(Δ−1)⌉+1 | 24 | 28 | Proof step disputed |
| Fialho–de Lima–Procacci, 3.569(Δ−1), read as ⌈·⌉+1 | 23 | 26 | Proof step disputed |
| Kirousis–Livieratos–Singh, arXiv:2602.14859 | 20 | 23 | Proof step disputed |
| Tao's list 55a, starred 3.04776…, same form | 20 | 23 | Unverified, rests on the previous row |
| arXiv:1901.07856 and arXiv:2202.13846, 2Δ−1 | 13 | 15 | **Both withdrawn by their authors** |
| Conjecture, Δ+2 | 9 | 10 | Open |

- The disputes are Ali Uyar's Lean-checked counterexamples to proof *steps* (5 December 2026). They leave the *statements* undecided. This work beats those numbers either way.
- An SSRN copy (abstract 4949117) of the second withdrawn paper still states 2Δ−1. If that were true it would beat this work, so the write-up must mention the withdrawals.
- The December 2026 `zxcipo753` repositories have short descriptions that read as if they cover all graphs. The theorems I read need very large degree (for example D ≥ exp(2^500)), or concern random or complete graphs. None covers 7 or 8.
- The sibling track `F2b` in this workspace has weaker bounds, 16 and 22.

**Search coverage**

| Where | How complete |
|---|---|
| GitHub search, unscoped, 5 per page, at least 7 s apart | 36 queries and about 50 extra pages. Pages that failed were retried. |
| `teorth/optimizationproblems` (all issues), `open-math-swarm`, `oamd-org/research`, `Matthew-Eucaristo`, `RyGuy108`, `1337isnot1337`, `lean-receipts`, `ishanpakuwal`, `Ranbaixin/unsorry` | Every file read by script |
| `lean4human` | All 7,798 repository names. Two are on this topic. Neither gives a degree bound. |
| `Ranbaixin` | All 67 repository names |
| `FlareZ123/sniper` | **Partial.** Never downloaded in full. All 2,290 problem folder names listed, none on this topic. 4,000 issues and PRs read, not all. |
| `whatssettled-data`, `12fn`, `isitsolved/journal`, `verified-math-bounds` | Every file name, part of the contents |
| `blakestone-x/math` | **Partial.** All 466 top folders, README and ledger. Not every subfolder. |
| `open-math-agents` (14 GB) | **Partial.** File tree and topic files. Only reductions and case splits found. |
| PALOMAR JSON API, Crossref, arXiv, web search | Done. Nothing competing. |
| OpenAlex | **Not searched.** Its shared daily quota was used up. |

### Wording

> We give Lean-checked proofs that every finite simple graph of maximum degree at most 7 has an acyclic edge colouring with 15 colours, and at most 8 with 18 colours. The best undisputed general bound we found, 4(Δ−1) by Esperet and Parreau, gives 24 and 28. Later smaller coefficients, whose proofs have been questioned, would give 20 and 23. Two papers claiming 2Δ−1 were withdrawn. In a documented search to 27 December 2026 we found no earlier bound this small for all graphs at either degree. 15 and 18 are the exact limits of this star-extension method. They are not lower bounds for graphs, and the Δ+2 conjecture stays open.

Do not write "first", "optimal", "best possible" or "solves the conjecture".

## Before publishing

1. Decide Gate 1 (options above).
2. The author's `REPORT.md` still says "Combined verification in progress". Update it with the real outcome.
3. Use the wording above and name the withdrawn papers.

## Disclosures

- Early in the search I fetched four arXiv abstract pages 4 seconds apart. Their `robots.txt` asks for 15. I kept to 15 or more afterwards.
- I started one `leanchecker` run on the exact module before noticing its `.olean` did not exist. It failed at once and means nothing (`checker_exact_not_run_no_olean.log`).
- `lake build` was never run. Nothing was written to `LeanLab`, and nothing was committed, pushed or posted.
- About 0.8 GB of downloaded search material is still in `prior_art/`. I have not deleted it.
