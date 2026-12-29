# Independent review of the smaller-construction theorem

**All four gates pass. Publishable. Full answer to the first question in [Luo and Wu, §6](https://arxiv.org/html/2612.38255v1#S6).** The second question asks how large the minimum degree can be and remains outside this result.

**Source SHA-256** `6305d6fd74273a5986fb1d34f017412d1c3725231735bea89de14bf6d8227c94`

| Gate | Evidence |
| --- | --- |
| 1. Kernel | Fresh Lean 4.37.0-rc1 compilation and isolated `leanchecker -v Dec26Conjectures.D30X1` replay both exited 0 without warnings. All six declarations use only `propext`, `Classical.choice` and `Quot.sound`. No prohibited construct, linter suppression or option override was found. Source and object hashes were unchanged. |
| 2. Fidelity | The count of components on the induced complement, exact real threshold, deletion of each actual edge, minimum degree equality and both cut bounds apply to one finite simple undirected graph. Its size excludes vacuity. Sections 2 and 3 give q + 2 hubs for every prime q > 10³⁶, exceeding 37,916,509,290. |
| 3. Independent computation | Direct cut ratios, edge deletions, small positive and negative controls, all 6,561 two-hub test frames, the order calculation and incidence checks passed. Deliberately damaged placements and encodings failed as expected. The full graph was verified symbolically in Lean. |
| 4. Prior art and substance | No equal or smaller qualifying public construction was found. The published parameter range cannot attain this size. Sharing positions while retaining expansion and forcing enough edges after minimisation is a substantive construction. The search scope and gaps are recorded in the report. |

No prior audit results were reused. No changes to the proof are required. The result makes no claim of priority, optimal order or preservation of the separate structural conclusions in Theorem 1.2.
