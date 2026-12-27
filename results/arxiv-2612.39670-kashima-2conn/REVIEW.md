# Independent 4-Gate Audit: Kashima's Conjecture (`arXiv:2612.39670`)

27 December 2026 NZDT · **VERIFIED** · [Audited Lean source](../../Dec26Conjectures/W6Kashima2ConnClaude.lean) (read only)

> Every 2-connected graph G on n vertices with δ(G) ≥ √(3n) contains a 2-connected subgraph of order ℓ for every ℓ ∈ {4, 5, …, n}.

| Gate | Verdict | Decisive test |
|---|---|---|
| 1. Kernel and axioms | **PASS** | Exact hash. Source check and targeted `leanchecker` replay both exit 0. All 443 constants use only the three standard axioms. |
| 2. Statement fidelity | **PASS** | Matches Conjecture 1.3 word for word. Equivalence with the textbook definition is itself proved in Lean. |
| 3. Independent computation | **PASS** | 5,028 graphs at the threshold, 0 failures. The proof, run as an algorithm on 230 graphs, broke no asserted inequality. Every negative control fired. |
| 4. Prior art | **PASS, within the limits below** | No proof, disproof or improvement on `(1 + √7)√n` found. |
| **Overall** | **VERIFIED** | Two wording corrections identified and applied in the published summary and report. |

No human expert has reviewed this proof. The certificate is the Lean kernel check, plus this audit of what the statement means.

## Wording corrections applied before publication

Neither point affects the theorem:

1. **Qualify "optimal".** Kashima's graphs have `δ = √(3n+1) − 2`, so they show that the *leading constant* `√3` cannot be lowered. They do not show that `√(3n)` is the exact threshold: a gap of just under `2` in `δ` remains. Sharpness is not formalized in Lean.
2. **Note the `open-math-swarm` branch lead.** Default-branch code search misses branch `cloud/p02`, which holds a scouting note on this exact conjecture (marked `"open"`, no proof or attempt on any branch; details in Gate 4).

## Gate 1: kernel, axioms, replay

- **File.** SHA-256 `368628404dda89060389ea0b6e318a4e0e230070831fceeabee959f962ef8687`, `82,114` bytes, `1,664` lines, rechecked unchanged at the end of the audit.
- **Scan** of the full UTF-8 text, comments included:
  - 0 matches: `sorry`, `admit`, `native_decide`, `unsafe`, `implemented_by`, `extern`, `set_option`, `nolint`, `linter`, `opaque`, `partial`, `macro`, `elab`, `notation`, `instance`, `attribute`.
  - `axiom`: 3 matches, all `#print axioms` (lines 1662–1664).
  - No control, format or bidirectional Unicode characters. No wholesale `import Mathlib`; four specific Mathlib imports (lines 1–4).
- **Environment.** Lean `4.37.0-rc1`, Mathlib `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`, `LEAN_NUM_THREADS=1`.

| Step | Exit | Wall | Largest process | Whole job |
|---|---:|---:|---:|---:|
| `lake env lean Dec26Conjectures/W6Kashima2ConnClaude.lean` | 0 | 29.6 s | 1,284 MB | 1,615 MB |
| `lake env lean -o <audit .olean> ...` | 0 | 20.7 s | 1,295 MB | 1,616 MB |
| `lake env leanchecker -v Dec26Conjectures.W6Kashima2ConnClaude` | 0 | 44.3 s | 459 MB | 781 MB |

- **Output.** Source check printed only the three axiom lines, zero warnings or errors. Replay printed `replaying Dec26Conjectures.W6Kashima2ConnClaude` and exited 0.
- **Memory.** Sampled every 50 ms with a 2.0 GB hard stop, never triggered. Job totals can count shared pages twice.
- **Checker negative control.** A deliberately false theorem pushed past the kernel with `debug.skipKernelTC` passed `#print axioms` as axiom-free, and `leanchecker` rejected it with a type mismatch.
- **Full-module axioms.**
  - All 36 source lemmas/theorems and all 443 constants in the module (411 theorems) checked.
  - Of the 411 theorems: 395 use `[propext, Classical.choice, Quot.sound]`, 11 use `propext` only, and 5 use none. No `axiom` or `opaque` declarations.
  - One compiler-generated unused helper, `Rch._unsafe_rec`, carries `unsafe`; nothing in the module uses it.
- **Limit.** The replay checks this module against the installed Mathlib `.olean` files; it does not rebuild Mathlib.

## Gate 2: statement fidelity

**Source text.** Verified directly against both live arXiv texts:

- Tian–Ye v1 (`arXiv:2612.39670`), Conjecture 1.3: *"Every 2-connected n-vertex graph G with δ(G) ≥ √(3n) contains a 2-connected subgraph of order ℓ for every ℓ ∈ {4,5,…,n}."*
- Ozeki–Ueoro v2 (`arXiv:2608.17478`), Conjecture 2: the same statement, with *"graph G of order n"*.

A separate Lean semantic audit file proved the following (exit 0, standard axioms only):

| Item | Finding |
|---|---|
| `Is2Connected` | Equivalent to "finite, at least 3 vertices, connected, no cut vertex", and to Diestel's form (more than 2 vertices, connected after deleting any fewer than 2). |
| Edge cases | False for 0, 1, or 2 vertices, for infinite vertex types, and for disconnected graphs. On 3 vertices it holds only for `K₃`. Mathlib's `Connected` requires a nonempty graph, so nothing passes vacuously. |
| Loops, multi-edges | Impossible: `SimpleGraph` adjacency is irreflexive and symmetric. |
| `minDegree` | Attained by some vertex and a lower bound for all. Mathlib's default 0 for empty graphs never applies. Degree equals neighbour count for any decidability instance. |
| Square root | `√(3n) ≤ d ↔ 3n ≤ d²` in both directions for natural `n` and `d`. `Real.sqrt_le_left` is used in the right direction. |
| Subgraph `H` | `H.coe` is a simple graph on `H.verts` whose edges are edges of `G`. The witness is an induced subgraph. |
| Order | `H.verts.ncard = l` is a true count (`G` is finite). |
| Quantifiers | For all `G`, then all `ℓ` with `4 ≤ ℓ ≤ n`, there exists `H`. Any universe. No hidden large-`n`, regularity, planarity, or additive-error assumption. |
| Not vacuous | `K₅` satisfies every hypothesis (`15 ≤ 16`). Hypotheses force `n ≥ 5`. |

An unfolded restatement using no author definitions and no Mathlib subgraph API follows directly from `kashima_conjecture`.

**Proof read line by line.** No vacuous premise and no gap found:

- `Con` and `NS` describe connected sets and sets without a cut vertex. A single edge counts as `NS`, and the final step requires at least 3 vertices so `K₂` never leaks into the conclusion.
- `flex_all` yields every order from `|S| + 2` to `|S ∪ F|`. The parity vertex lies outside `S` via the "at least two" clause of `exists_gadget`.
- `exists_start` and `exists_frame` prove all `Frame` fields rather than assuming them.
- The four cycle-length cases in `main_step` (`L = ℓ`, `L = ℓ − 1`, `L ≤ ℓ − 2`, `L ≥ ℓ + 1`) are exhaustive; `has_all` starts at order 4 and inducts up to `n`.

**Glued-clique note confirmed.** In the earlier scout note's glued-clique family (`n = k² + 1`, `δ = k − 1`), the hub is a cut vertex for `k = 3, 4, 5`, so those graphs are not 2-connected and say nothing about sharpness.

## Gate 3: independent verification

Fresh Python verification scripts were written from scratch without reading or executing the author's scripts. The 2-connectivity test agreed with NetworkX on 6,000 random graphs.

| Family, all with `δ² ≥ 3n` | Graphs | Failures |
|---|---:|---:|
| Every 2-connected graph, `n ≤ 7` | 6 | 0 |
| **Every** graph, `n = 8 / 9 / 10` | 46 / 70 / 3,547 | 0 |
| Kashima rings raised to `⌈√(3n)⌉`, then edge-minimal (`n = 8, 21`) | 210 | 0 |
| Circulants at threshold degree, `n = 8–16` | 135 | 0 |
| Two- and three-blob graphs, edge-minimal, `n = 8–16` | 450 | 0 |
| Random, edge-minimal, `n = 8–16` | 540 | 0 |
| Edge switching to minimise witness counts, `n = 8–13` | 24 | 0 |
| **Total** | **5,028** | **0** |

**Negative controls.** Kashima rings constructed per `arXiv:2608.17478` are all 2-connected with `(δ + 2)² = 3n + 1`:

| `t` | `n` | `δ` | Missing orders | Method |
|---:|---:|---:|---|---|
| 2 | 8 | 3 | exactly `{5}` | all subsets of order 5; witnesses for the rest |
| 3 | 21 | 6 | exactly `{8}` | all 203,490 subsets of order 8; witnesses for the rest |
| 4 | 40 | 9 | exactly `{11}` | all symmetry classes |

*Exploratory.* At `δ + 1` (still below `√(3n)`), 190 sampled graphs (`t = 2, 3`) missed no order, consistent with the remaining `< 2` gap in `δ`.

**Algorithmic test of the proof.** Running the Lean argument on 230 graphs built all 5,828 required orders (995 geodesic cycles all `≤ d + 2`, max `d − 1`; 1,308 flexible-edge interpolations; 1,231 averaging steps; 102 ears). The branch `L ≥ ℓ + 1` did not arise in these 230 graphs and rests on the Lean proof and line-by-line reading.

## Gate 4: prior art, searched 27 December 2026

**Finding.** No earlier proof, disproof, or improvement on `(1 + √7)√n` found in the sources searched.

**Literature**

| Source | Status |
|---|---|
| [Tian–Ye, `2612.39670`](https://arxiv.org/abs/2612.39670) | v1 only, 23 Dec 2026. Proves `(1 + √7)√n` and states the conjecture as open. |
| [Ozeki–Ueoro, `2608.17478`](https://arxiv.org/abs/2608.17478) | v2, 30 Aug 2026. Proves `2n^(2/3) + 6n^(1/3) + 2`. |
| [Liu–Ning, `2603.11662`](https://arxiv.org/abs/2603.11662) | v2, 15 Dec 2026. Proves `n/4 + 2`; cites Ozeki–Ueoro and reports no resolution. |
| [Yang, `2607.18964`](https://arxiv.org/abs/2607.18964) | v3, 31 Jul 2026. `δ ≥ n/q` for large `n`. |

- Liu and Ning refuted Yin and Wu's earlier `√n` conjecture (for `n ∈ {8, 14, 22, 32, 74, 112, 158}`), not Kashima's `√(3n)` conjecture.
- Recent arXiv `math.CO` listings (24–25 Dec, first 50 of 121 entries for 23 Dec) and six web searches found no other paper on this problem.

**Three flagged catalogues (all refs inspected via local mirrors, then deleted)**

| Repository | Result |
|---|---|
| `AccelerateHumanity/open-math-swarm` | **Not solved.** 69 branches, 1 tag, 0 PRs/issues. Queued in `cloud/batches/c001.json`. Branch `cloud/p02` (25 Dec) has a scouting note (`work/p02/scout/c001.json`): tractability 1.5, `"open"`, suggested `K_{2,t}`-absorption attack. No branch has a work folder, result, or Lean file for it. |
| `Javiops/open-lemma` | Listed as `"status": "open"`, novelty unchecked. 11 branches and all PR refs (incl. PR #27): no solution. |
| `chy4pro/automath` | One branch (last pushed 12 Oct). Mining/labelling notes only. |

**Global GitHub search** (unscoped, `per_page=5`, `≥ 7 s` spacing)

| Query | Code | Issues/PRs | Commits | Repos |
|---|---:|---:|---:|---:|
| `"2612.39670"` | 6 | 0 | 0 | 0 |
| `"2608.17478"` | 8 | 0 | 0 | 0 |
| `"Kashima" "2-connected"` | 39 | 4 | 1 | 0 |
| `"sqrt(3n)" "2-connected"` | 0 | 19 | 0 (incomplete) | 0 |
| `"Tian" "Ye" "2-connected"` | 789 | 46 | 0 | 0 |
| `"2-connected subgraph of order"` | 1 | 2 | 0 | 0 |

Hits are arXiv mirrors, the catalogues above, unrelated work, and numeric coincidences (the single commit is this project's own archive). Eighteen further phrase, Lean, and LaTeX variants found nothing relevant.

**Named registries (no relevant hit):** `dsj1984/whatssettled-data` (tsunami records only), `google-deepmind/formal-conjectures` (one different Kashima file), `lefttosolve2/open-math-agents`, `oamd-org/research`, `blakestone-x/math`, `Matthew-Eucaristo/math-problems`, `RyGuy108/conjecture-lab`, `1337isnot1337/solved-conjectures`, `isitsolved/lean-receipts`, `lean4human`, `Ranbaixin`, plus cloned searches of `12fn/open-math-progress`, `ishanpakuwal/open-math-proofs`, and `octopus-sios/math-killer`. Direct check of `FlareZ123/sniper` (repository tree and issues) found only Kashima–Ozeki Conjecture 6 (odd coloring of `k`-trees, unrelated).

**PALOMAR JSON API** (revision 4680, 13 queries): 0 results for `"Kashima"`, both arXiv IDs, `"Ueoro"`, `"Tian Ye"`, and `"Is2Connected"`; nothing relevant on page 1 of broader queries.

**Search limits**

- GitHub code search indexes default branches only and is incomplete. At most 20 code results were viewed per query (769 of 789 `"Tian Ye"` hits and 19 of 39 `"Kashima"` hits were not viewed).
- Initial repo-level `OR` queries gave false zeros and were discarded and rerun separately for the 12 named repos.
- Rate limits and dropped connections forced several retries; registry searches cover default branches except the three catalogues mirrored across all refs; broad PALOMAR queries read page 1 only.
- arXiv asks for 15 s between requests; the first two abstract fetches were 4 s apart, and later fetches waited at least 10 s (mostly 16 s).
- Private, unindexed, very recent, or non-English work could be missed. No expert or original author was contacted.

### Defensible priority wording

> A Lean 4–verified proof of Kashima's conjecture (Conjecture 1.3 of arXiv:2612.39670, first recorded in arXiv:2608.17478): every 2-connected n-vertex graph with minimum degree at least √(3n) has a 2-connected subgraph of every order from 4 to n. This improves the best published bound we know of, (1 + √7)√n. The leading constant √3 is best possible, by Kashima's construction. We found no earlier proof in the sources searched on 27 December 2026. The proof has not been reviewed by a human expert.
