# Acyclic edge colouring at maximum degree 7 and 8

**Verdict: new upper bounds. The conjecture stays open.**

> We give Lean-checked proofs that every finite simple graph of maximum degree at most 7 has an acyclic edge colouring with 15 colours, and at most 8 with 18 colours. The best undisputed general bound we found, 4(Δ−1) by Esperet and Parreau, gives 24 and 28. Later smaller coefficients, whose proofs have been questioned, would give 20 and 23. Two papers claiming 2Δ−1 were withdrawn. In a documented search to 27 December 2026 we found no earlier bound this small for all graphs at either degree. 15 and 18 are the exact limits of this star-extension method. They are not lower bounds for graphs, and the Δ+2 conjecture stays open.

An acyclic edge colouring gives edges that share a vertex different colours, and no two colours together contain a cycle. The conjecture (Fiamčík 1978; Alon, Sudakov and Zaks 2001) says Δ+2 colours are always enough.

| Maximum degree | This work | Best undisputed bound found | Disputed bounds | Conjectured |
|---:|---:|---:|---:|---:|
| 7 | **15** | 24 | 20 | 9 |
| 8 | **18** | 28 | 23 | 10 |

- **Undisputed:** [Esperet and Parreau](https://arxiv.org/abs/1206.1535), 4(Δ−1).
- **Disputed:** [arXiv:2602.14859](https://arxiv.org/abs/2602.14859) and [Tao's list 55a](https://teorth.github.io/optimizationproblems/constants/55a.html). [Published objections](https://www.aliuyar.dev/math/acyclic-edge-coloring-counterexamples/) concern steps in the proofs and leave the statements undecided.
- **Withdrawn:** [arXiv:1901.07856](https://arxiv.org/abs/1901.07856) and [arXiv:2202.13846](https://arxiv.org/abs/2202.13846) claimed 2Δ−1, which would give 13 and 15. Their authors withdrew both. An SSRN copy of the second (abstract 4949117) still states the claim.

## Why it works

1. Remove a vertex, colour the rest, then colour all the edges at that vertex at once. The old colours rule out some choices, because certain pairs would close a two-coloured cycle.
2. Whether this last step always works is a finite question about at most 7 or 8 lists of old colours. It is called `StarExt` in the Lean file.
3. A computer search split that question into 24,723 cases for degree 7 and 662,837 for degree 8, and closed them all. The Lean file contains the resulting certificate and a checker that Lean proves sound, so the search program does not have to be trusted.

The method cannot go lower: with 14 and 17 colours the last step can fail. A cleverer method might still do better.

## Lean

- File: [Dec26Conjectures/F2cAcyclicD7Codex.lean](../../Dec26Conjectures/F2cAcyclicD7Codex.lean) (36,041 lines, 36,304,135 bytes)
- SHA-256: `5b30d01ca9f3995acc31396d6987838d6588da1312c171ef1d1321fa86c14bd5`
- Lean 4.37.0-rc1, one thread, exact file: exit 0, no warnings, 82 minutes, 1.87 GB peak for the whole job with a 1.55 GB limit on the Lean process. `leanchecker` replay: exit 0, 75 minutes.
- No `sorry`, `native_decide` or custom axioms. An audit of all 11,309 theorems and lemmas, run on a copy split into 18 parts, found only `propext`, `Classical.choice` and `Quot.sound`.
- The file sets three options: `Elab.async false`, `maxRecDepth 4096` and `maxHeartbeats 2000000`.
- It is **not** imported by `Dec26Conjectures.lean`, because checking it takes over an hour.

| Theorem (namespace `F2cAcyclicD7Codex`) | Statement |
|---|---|
| `acyclicEdgeColourable_fifteen_of_maxDegree_le_seven` | maximum degree ≤ 7 gives 15 colours |
| `acyclicEdgeColourable_eighteen_of_maxDegree_le_eight` | maximum degree ≤ 8 gives 18 colours |
| `starExt_7_6_iff`, `starExt_8_7_iff` | the star step works exactly from 15 and 18 colours up |

## Limits

- No human expert has reviewed this.
- This is not a claim to be first. Three large repositories were only partly searched, four more were searched by file name with part of their contents, and OpenAlex was not searched.
- The author's own large graph test suites were not part of the audit. The audit ran 1,145 separate graph colourings with no failures.

## Credit

`F2c-Codex` wrote the proof. The star reduction and basic list lemmas come from `F2-Claude`, which proved [10 and 13 colours at degrees 5 and 6](../acyclic-edge-coloring-d5-d6/REPORT.md). A separate Claude run did the audit in [REVIEW.md](REVIEW.md).
