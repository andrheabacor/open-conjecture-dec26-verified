# M6-Codex independent audit

27 December 2026 NZDT · **VERIFIED: all four gates pass** · [Audited Lean source](../../Dec26Conjectures/M6Mo515749Codex.lean)

Question 1 of [MathOverflow 515749](https://mathoverflow.net/questions/515749) asks whether h(n) = max Hₙ is finite for every n. **It is not.** Hₙ is infinite for every n ≥ 3,649. It stays infinite for every n ≥ 7,897 when all three sides must be distinct.

| Gate | Verdict | Decisive test |
|---|---|---|
| 1. Lean kernel and axioms | VERIFIED | Source check, compile and targeted `leanchecker` replay all exit 0 on one thread, each below 2.0 GB. All 133 named theorems, and all 1,737 in the compiled module, use only the three standard axioms. |
| 2. Fidelity to the question | VERIFIED | I restated the question separately and proved in Lean that the audited file refutes it. |
| 3. Independent Python check | VERIFIED | All 7,850 certificate triangles, both entry chains at real size, exhaustive closures for n = 1 to 64. 14 named and 4,640 systematic corruptions rejected. |
| 4. Prior art | VERIFIED within the search limits below | No earlier answer, proof or disproof found. The one external hit states the question with a `sorry`. |
| **Overall** | **VERIFIED** | Fix the four wording items below before publication. |

## Fix before publication

None of these affects the theorems. The published `REPORT.md` follows all four.

1. **Do not publish the sentence "every element of S belongs to H₃₆₄₉, hence 840ᵏ·s ∈ H₃₆₄₉".** It appeared in the audit brief, not in the Lean file or the author's report, and it is false. Every integer Heron area is a multiple of 6. So 84 of the 250 seed values, for example 13,000, exceed 3,649 and can never enter H₃₆₄₉. The proof instead reaches a common multiple D·S, where D has 83 digits, and then uses d ↦ 840·d². At 20,400, where S is present from the start, the scales are 840^(2ʲ−1), not every power of 840.
2. **Refresh the stale author records.** `status_audit.json` still holds the old hash, and `REPORT.md` still says 42 checked statements. The file now has 44. See the provenance note in section 1.
3. **Do not call 3,649 or 7,897 the smallest possible start.** Neither is shown to be minimal. The author says so too.
4. **Keep the author's search results separate from the theorem.** I did not audit the closure tables for n = 65 to 200, the claim that Hₙ is finite up to 199, the seed exclusion searches, the "least return depth" statements, or the informal three-value argument in `THREE.md`. They should not be published as verified on the strength of this review.

## 1. Kernel and provenance

**File.** SHA-256 `491bbdd8e1bb0703f9b1354dd2a0262d44c8b325fd37c4cac20671944ab678ba`, 565,526 bytes, 9,424 lines, UTF-8, no BOM. The hash was rechecked before and after every Lean run and at the end.

**Hash discrepancy.** The original brief gave `7397c7fa…`. The live file did not match, although its size did. A follow-up message gave the live hash and a timeline. File timestamps agree with it:

| Time (NZDT) | File | Evidence |
|---|---|---|
| 18:12:37 | `status_audit.json` | Records `7397c7fa…` and 42 checked statements |
| 18:17:08 | Lean source | Last modified. Includes `mixed_period_2_return` and `mixed_period_3_return` |
| 18:17:50 | `lean_check_output.txt` | 44 axiom lines, including those two |

I had no copy of the `7397c7fa…` version, so I could not compare the two. This verdict covers only `491bbdd8…`, which I audited from scratch.

**Static scan (`scan.log`), comments included.**

| Pattern | Matching lines |
|---|---:|
| `sorry`, `admit`, `native_decide`, `unsafe`, `implemented_by`, `set_option`, `nolint`, `linter`, `opaque`, `macro`, `elab` | 0 each |
| `axiom` | 44, all `#print axioms` (lines 9378–9422) |
| `extern` | 1, the word "external" in a comment, line 4215 |
| Bare `import Mathlib` | 0. There are 14 specific Mathlib imports |
| Hidden directional, zero-width or control characters | 0 |
| `decide +kernel` | 1,405. Checked by the kernel, no compiler trust |

**Runs.** Lean 4.37.0-rc1, `LEAN_NUM_THREADS=1`, one of my jobs at a time. Resource log (`resources.log`), runner (`gate1.py`).

| Run | Exit | Seconds | Peak for the whole job | Largest process |
|---|---:|---:|---:|---:|
| Exact source command (`lean.log`) | 0 | 54.12 | 1,764,323,328 B | 1,433,505,792 B |
| Compile to the audit folder (`compile.log`) | 0 | 33.61 | 1,903,984,640 B | 1,582,391,296 B |
| `leanchecker -v` (`checker.log`) | 0 | 49.45 | 792,293,376 B | 470,241,280 B |
| Axiom audit (`all_axioms.log`) | 0 | 13.66 | 1,135,251,456 B | 812,707,840 B |
| Fidelity proof (`fidelity.log`) | 0 | 10.30 | 1,210,408,960 B | 893,358,080 B |

There were zero warnings and zero errors in the source check. Its output has exactly the 44 expected axiom lines and nothing else. `leanchecker` printed `replaying Dec26Conjectures.M6Mo515749Codex`. It replays this module's declarations against the installed Mathlib files and does not rebuild Mathlib. Memory was sampled every 50 ms as physical working set, so shared pages may be counted twice. The compile came within 5% of the 2.0 GB cap.

**Axioms.** AllAxioms.lean reads the compiled module itself, so private lemmas are covered. Name matching (`axiom_map.log`) found all 133 theorems named in the source (49 public, 84 private).

| Axioms used | Named theorems |
|---|---:|
| propext, Classical.choice, Quot.sound | 90 |
| propext, Classical.choice | 24 |
| propext, Quot.sound | 1 |
| propext | 18 |

The module has 3,660 constants, none of them an axiom, and none depends on anything outside the allowed three. Five are flagged unsafe or partial: `Rows.ctorIdx._impl` and four `_unsafe_rec` helpers. Lean generates these for running code. They are not in the source, and kernel-checked theorems cannot refer to them.

## 2. Fidelity to the question

The question text (`mo/question.json`) and all five revisions (`mo/revisions.json`) came from the Stack Exchange API. The page HTML was not fetched.

| Question | Lean | Result |
|---|---|---|
| "Start with {1,…,n}" | `base : 0 < x → x ≤ n → Grows n x` | Exact. No 0 and no n+1 |
| "area of any triangle whose side lengths are already present" | `area` needs all three sides already derived | Exact |
| "Side lengths may be repeated" | No distinctness condition | Exact. Isosceles triangles are explicitly allowed |
| Sorted a ≤ b ≤ c with a+b > c | All three strict inequalities, any order | Equivalent. Collinear triples are excluded |
| (a+b+c)(−a+b+c)(a−b+c)(a+b−c) = 16k², k positive | `0 < k` and (4k)² + (a²+b²+c²)² = 4(a²b²+b²c²+c²a²) | Equivalent. There is no subtraction on natural numbers |
| "Repeat until a full pass adds nothing" | Inductive closure | Same set |
| "Is h(n) finite for every n?" | `¬ ∀ n, 1 ≤ n → (HeronBeanstalk n).Finite` | Exact negation |

Fidelity.lean proves these points instead of relying on reading:

- `H_eq`: the question's pass-by-pass process gives exactly `HeronBeanstalk n`.
- `area_real`: the area rule equals the usual real-number Heron formula √(s(s−a)(s−b)(s−c)).
- `question1_false`: it is false that Hₙ has a greatest element for every n ≥ 1.
- `no_max` and `scalene_no_max`: every n ≥ 3,649, or n ≥ 7,897 for distinct sides, gives elements above any bound.
- `upstream_false`: the statement proposed in Formal Conjectures PR 12326 is false.
- `zero_not_mem` and `not_degenerate`: 0 never enters, and collinear triples are never accepted.

The headline theorems have no hypothesis beyond the stated lower bound on n. `infinite_of_integer_cycle` and `infinite_of_replication` require a nonempty set of positive integers and ratio at least 2. The certificates supply both.

**Why the argument is sound.** Each row says that a triangle with sides in the available set has area r·q. Scaling its sides by d multiplies the area by d², so d·S ⊆ H gives (r·d²)·S ⊆ H. The new scale is at least twice the old one, so the set is unbounded. Entry stages may mix depths, because each stage establishes an actual common scale before the next begins. The masks include bit 0, but a side of length 0 cannot satisfy the strict inequalities. In the scalene version a < b < c is required in every row and is preserved by scaling.

## 3. Independent verification

verify_independent.py uses only the Python standard library. It reads the Lean source directly. No author script or data file was run, imported or read for it. I had read the author's report first, so the method was known to me. Log (`verify.log`), results (`verify_independent.json`).

| Check | Result |
|---|---|
| Rows parsed | 7,850, equal to every `.row` in the file, across 24 checked tables |
| Seed, ratio 840 | 250 rows, 250 distinct positive targets, 350 to 20,400, 33 isosceles. 840·S ⊆ Areas(S) |
| Entry from {1,…,3649} | 1,706 rows in stages of 7, 455, 396, 331, 267 and 250. Ends at D·S |
| Scalene seed, ratio 1,680 | 330 rows, 330 distinct positive targets, 745 to 29,750, no repeated side. 1,680·S ⊆ ScaleneAreas(S) |
| Scalene entry from {1,…,7897} | 2,284 rows in stages of 4, 708, 495, 407, 340 and 330. a < b < c in every row |
| Continued growth | Four more full rounds from each start at real size. The largest values reach 1,366 and 1,495 digits |
| Homogeneous returns | Four sets at depths 2, 3, 2 and 3, with 704, 1,046, 632 and 898 triangles. All factors match, including the two late additions |
| Record derivations | 1,250 steps and all 11 `record_n_mem` values |
| Published examples | H₅ matches exactly. My exhaustive closures match the question's table for every n from 1 to 64, including A = 842571492360192 at n = 26 and B at n = 52 |

Every area was computed with `math.isqrt` on exact integers and compared with 16A². Both entry chains were replayed with full-size integers, starting from nothing but {1,…,n}.

The Lean lower-bound table equals the true maximum at n = 1 and n = 5 to 64. At n = 2, 3 and 4 it gives only 1, which is valid but not tight.

**Negative controls.** All 14 named corruptions were rejected for the intended reason:

- a broken triangle inequality, a collinear triple, a zero side and a zero target
- a changed area, a changed side and a side outside the set
- a wrong ratio, and a deleted supporting row
- an isosceles triangle placed in the scalene seed, a duplicated side and an unsorted scalene row
- each starting interval shortened by one

The isosceles control was (2180, 2180, 3640) with target 1,300. It is a genuine triangle with the correct area and all sides in the scalene seed, so only the distinct-sides rule could reject it. Separately, all 4,640 changes of ±1 to a single entry of either seed were rejected.

Shortening the start by one breaks these particular derivations. It does not show that 3,649 or 7,897 is the least possible start.

## 4. Prior art

**MathOverflow.** Checked at 18:42 and 19:29 NZDT on 27 December 2026. Zero answers, three comments, no accepted answer, not closed. Last edit and last activity were both 5 October 2026, 21:58 UTC. No comment gives a proof or disproof. The only linked question is 515674, the Pythagorean version.

**GitHub.** 35 global searches (`github.log`) with no repository filter, and 15 follow-ups (`follow.log`), at least 7.5 seconds apart.

| Query group | Result |
|---|---|
| `"515749"` | 183 issues or PRs, 293 commits, 0 repositories. Only the PR below and this project's own commits are relevant in the top five |
| `515749 Heron`, `515749 beanstalk` in code | 944 and 97. The top five of each are unrelated |
| `"Heron beanstalk"`, `"Heron beanstalks"` | Issues: only the PR below. Code and repositories: 0. Commits: only this project's own |
| `HeronBeanstalk`, `heron_beanstalk`, `Mathoverflow515749`, `mathoverflow_515749` | 0 in code. Four commit hits for `heron_beanstalk`: two are ours, two unrelated |
| `842571492360192` | 34 code hits. The top five are permutation group tables, a product table and unrelated algebra |
| The n = 52 value B | 0 |
| Heron with self-similar, or infinite integer-area closure | Nothing relevant in the results shown |

**The one relevant external hit** is [Formal Conjectures PR 12326](https://github.com/google-deepmind/formal-conjectures/pull/12326), opened 26 December 2026 by AIandLabor. It is open, unmerged and has no comments. Its theorem asserts that every Hₙ is finite, tagged as an open question, with `sorry` as the proof. The audited result refutes that statement. Snapshot (`fc_pr12326.log`).

**Named repositories.** Log (`repos.log`), direct path checks (`ltts_direct.log`), final checks (`final_checks.log`).

| Repository | Outcome |
|---|---|
| `google-deepmind/formal-conjectures` | Only PR 12326 |
| `lefttosolve2/open-math-agents` | The complete `statements` listing (58,856 files) has no `mo-515749`. That exact name also returns 404 under `proofs`. Its 70 code hits for the number showed no relevant file in the top five |
| `ishanpakuwal/open-math-proofs` | Code search was incomplete, so I scanned the contents of all 413 files. No match |
| `12fn/open-math-progress` | Code search was incomplete. The full file listing has no matching name. Contents not fully checked |
| `dsj1984/whatssettled-data` | File listing failed. Code and issue searches for the number and "beanstalk" returned 0 |
| `AccelerateHumanity/open-math-swarm`, `oamd-org/research`, `Matthew-Eucaristo/math-problems`, `RyGuy108/conjecture-lab`, `1337isnot1337/solved-conjectures`, `isitsolved/lean-receipts` | Complete file listings, no matching name. "beanstalk" returned 0. The few hits for the number were in unrelated files |
| `blakestone-x/math`, `FlareZ123/sniper` | File listings truncated. Searches for the number and "beanstalk" returned 0 |
| `lean4human`, `Ranbaixin` | Account-wide searches found nothing relevant. Only 200 of 7,795 lean4human repositories were listed by name |

**Other sources.**

- PALOMAR JSON API (`palomar.log`), revision 4680: 0 results for beanstalk, Heron, Heronian, Heron beanstalk and 515749. The titles shown for broader area and self-similar queries were unrelated.
- arXiv and Crossref (`papers.log`): no match among 26 "Heron triangles" and 8 "Heronian triangles" papers by title. One query to each service timed out.
- [Hexagon 2612.04400](https://hexagonmath.org/2612.04400v1), 19 December 2026, treats the Pythagorean version, where every closure is finite. Its page does not mention Heron. I did not read its PDF. Log (`hexagon.log`), how it was found (`lead_cassidy.log`).
- Eight web searches found no earlier treatment of this closure or of a self-reproducing Heron set. Nearby work covers enumeration, medians, elliptic curves and amicable triangles, for example [Kurz](https://arxiv.org/abs/1401.6150) and [amicable Heron triangles](https://arxiv.org/abs/2101.09768).

**Internal lineage.** The idea was not new within this project. Earlier on 27 December, `M6-Claude` formalised the criterion that a finite self-scaling set forces an infinite beanstalk, together with a near miss inside H₂₆. `M6b-Claude` extended it to any fixed depth and any positive rational ratio, and ruled out sets of one or two elements. Both reported Question 1 as unsettled. `M6-Codex` found the actual sets, the smaller starting points and the scalene version. Credit should name all three. This is internal history, not external prior art.

**Search limits.**

- GitHub code search covers indexed default branches only. I viewed at most five hits per query, so the large result sets were not read in full.
- An exact search for the question's URL missed PR 12326, which contains that URL. A zero from GitHub is therefore weak evidence.
- OEIS disallows automated `/search`, so I did not query it. Web search is the only OEIS coverage.
- Private, deleted, very recent, unindexed or non-English work could have been missed.

### Defensible wording

> We give a Lean-verified negative answer to Question 1 of MathOverflow 515749: the Heron beanstalk Hₙ is infinite for every n ≥ 3,649, and for every n ≥ 7,897 even if all three sides must be distinct. We found no earlier public proof or disproof in the sources searched on 27 December 2026.

Avoid "first ever", "smallest n" and any claim that Question 2 is fully answered.

The logs and scripts named here are kept with the audit and are not in this repository.

## Method notes

- No subagents were used. The target file, the author's folder and `LeanLab` were not modified by this audit. Nothing was committed, pushed or promoted.
- My own scripts had errors that I fixed before the final runs: a wrong regular expression, an over-strict assertion about the lower-bound table, a slow residue table, a print call, and a first version of `Fidelity.lean` that did not compile. The failed run is still in the resource log.
- To reproduce, run `python gate1.py` with `scan`, `lean`, `compile`, `checker`, `axioms` and `fidelity` in turn, then `python axiom_map.py` and `python -I verify_independent.py 64`.
