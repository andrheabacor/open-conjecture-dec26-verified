# Independent audit of N04b (afternoon run, 29 December 2026)

**Verdict: publishable as a labelled PARTIAL result.** No change to the Lean file is needed. Use the REPORT.md in this folder, not the author's: it adds a credit and a prior-art row that were missing.

SHA-256 of NightN04b.lean, before and after: 21e69cf9292ffb4cae5d08cdfc119c14eec3d63041543e73bf763e29ca65da40

## Gate 1, kernel: PASS
- Own compile: exit 0, no warnings (`check.log`). Only propext, Classical.choice, Quot.sound.
- `leanchecker -v` on my own .olean: exit 0 (`leanchecker.log`). The .olean is byte-identical to the one of the earlier, cut-off audit.
- No sorry, admit, native_decide, axiom, unsafe, implemented_by, extern, set_option or linter options.

## Gate 2, fidelity: PASS
- Read directly: abstract page and HTML of arXiv:2612.40746v1. Conjecture 1.1 allows a final part with between 1 and s edges. `HasSPartition` says exactly this.
- The remainder is harmless: the graphs have a multiple of s edges, so a final part of 1..s edges must have s edges. `HasSPartition.coloring` proves this.
- The paper's own notion (all parts exactly s) coincides when s divides the number of edges, as the paper says.
- `SimpleGraph.IsEdgeConnected 3` means: still connected after deleting any set of fewer than 3 edges. `Ax.lean` (reused from the earlier audit, read and rerun) derives the main theorem with the definitions written out again, and proves that two disjoint edges have no 2-partition.
- Docstrings do not claim more than is proved. The file header credits the earlier disproof.

## Gate 3, independent Python: PASS
`check_all.py`, `controls.py`; logs A to D and `controls.log`. Written by me from the description, no shared code.
- A: 12 real graphs (6 residue/size types), all as stated. Controls: 379 random graphs against max-flow, bridges, 2-edge cuts, two edges deleted.
- B: arithmetic for all claimed s < 2000, and no unclaimed s passes. Petersen case analysis: 8 cases, 6 with a closed 5-cycle, 2 with a 9-cycle. K33 control finds open cases.
- C: exact solver equals enumeration (972 yes, 34 no) and reproduces published negative cases.
- D: exact decision on a 10-vertex skeleton: no partition in 12 of 12 predicted cases plus the baseline in `controls.log`; a partition exists in 5 of 5 controls with one hypothesis dropped.
- My own mistakes on the way: the first connectivity test collided on Python's integer hash and wrongly rejected good graphs, and a control counted isolated vertices wrongly. Both fixed. One long D run was stopped by me after its 12 negative cases; its controls were run separately.

## Gate 4, prior art and value: PASS, as partial
- Folder of the first disproof: no change since 28 December 12:13 UTC, bound still 53868. No smaller bound for 3-edge-connected graphs found anywhere.
- Missed by the author: `nahatav/nontheorems` (26 December), a 30-vertex cubic graph without a 9-partition. Only 2-edge-connected, so no conflict. Added to the table.
- Missing credit: the three-port, two-hub gadget, the "one inside part blocks a port" step and the closed-group divisibility step are all in the earlier PROOF.md, which the author had saved. Now credited.
- Is it trivial or folklore? Not folklore. It is an optimisation of a known method, but with real new steps (Petersen copies, replacing every vertex, counting per copy without connectivity). It lowers the bound from 53868 to 46 and leaves 41 sizes. A mathematician would call it a solid incremental improvement, not a new disproof.

## Not checked
- The full graphs were not searched directly for an s-partition (at least 74106 edges); that rests on Lean.
- The 1985 paper and Catlin's survey were not read directly.
- Recursive listings of lefttosolve2/open-math-agents and blakestone-x/math were cut off by GitHub; those were covered only by GitHub-wide search.
- The remark on why the method stops at 45 is a heuristic.
