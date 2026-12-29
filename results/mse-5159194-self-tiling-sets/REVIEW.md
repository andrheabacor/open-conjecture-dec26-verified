# Audit N08-r2: perfect self-tiling sets (Math.SE 5159194), 29 Dec 2026

Audited: `PmN08Fix.lean`, SHA-256 `110028a444c2e09b863d16b65697f2790e1a89ed0e7fac8f00ce8669cd7ee02a` (same before and after).

**Verdict: publishable as a PARTIAL result.** No change to the Lean file is needed. Wording changes were made only in the `REPORT.md` in this folder; use that copy.

## Earlier objections
| Objection | Status |
|---|---|
| Use the cleaned copy (`32b5f53e...`) | Resolved. My own diff shows only the namespace rename, 9 new docstrings and one reworded docstring. The file therefore has a new hash |
| Replay and audit that copy | Resolved, see gate 1 |
| Use the corrected report and update its status | Resolved, with small additions here |

## Gate 1, kernel: PASS
- Whole file: exit 0, no warnings (the log holds only the two axiom lines), peak 1942 MB. Both headlines use only `propext, Classical.choice, Quot.sound`.
- Replay: my own cut into three modules, the first cut at the same section heading as the author's, the second elsewhere; the script asserts that the pieces rejoin to the exact file. `leanchecker` exits 0 on each, and `-v` confirms all three were replayed. A made-up module name is rejected.
- Limit: this is not a replay of one whole-file `.olean`, which does not fit under the 2 GB cap. I accept the split because it covers every line in order. Mathlib itself was not replayed.
- No forbidden constructs. `Elab.async false` is the only option and is declared. The two local macros are plain tactic abbreviations.
- My first attempt at the split failed on a missing `--root` option; those runs were discarded.

## Gate 2, fidelity: PASS
Read against Sallows 2012 and 2014 (downloaded afresh) and the question text from the API.
- n shapes, one common scale factor, one copy of each piece, reflections allowed, exact cover with disjoint interiors: matches `TiledBy` and `tiles`.
- "Perfect" (2014, p. 101) means connected and distinct in shape. Lean asks for a connected interior, which also excludes weakly connected pieces, and `SameShape` allows any scale and any isometry.
- The side lengths of `A`, `B`, `C`, in cyclic order, match the poster's; computed by hand and by program.
- The docstrings claim no more than is proved. The report says that "polygon" is not in the theorem and that the poster's question is not answered.

## Gate 3, independent Python: PASS
`audit.py`, written for this audit; it searches for the placements itself.
- All n from 293 to 469, 700 to 711, and 1009 pass. Within 286 to 344 only 288 and 292 fail, as the report's bound says.
- Literal cell-by-cell cover at 345, 347, 349, 353, 360, 361.
- Order 3 in exact arithmetic: 2 tilings for each enlarged piece, also when half-lattice positions are allowed.
- Rejected as they should be: duplicated group, shifted label, wrong bar length, wrong order-3 trio. Accepted: mirror images and a turned rectangle.
- The author's `check.py` was also rerun for order 3 and the controls, and agrees.

## Gate 4, novelty and triviality: PASS, with limits
- No earlier theorem covering all large orders was found in: both papers, Sallows's website (last updated 2020), Wikipedia, the works OpenAlex lists as citing either paper (by title), Stack Exchange, PALOMAR, GitHub issues and repositories, the named collections, and web search.
- Math.SE still has no answer.
- Triviality: the proof is elementary, and a specialist could find it. It is not a direct consequence of the known method. Sallows says prime orders "will not work" for rep-tile dissection, and Wikipedia lists only that method and computer search. Mixing groups of 4 and 3 is what gets past this. I judge it modest, not folklore. That is a judgement, not proof of novelty.
- It does not settle Sallows's missing orders 12 and 14, and the report now says so.

## Not checked
Sallows's book, full texts of citing works, MathSciNet, zbMATH, Gardner's book. Delahaye's and Erickson's posts were not reopened; that line of the report relies on the earlier audit. File listings of `lefttosolve2/open-math-agents` and `blakestone-x/math` came back cut short. Python covers sampled orders only; the general case rests on Lean.
