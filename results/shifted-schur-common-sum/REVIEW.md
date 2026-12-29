# Independent review of PmA2 (A2, round 1)

**Verdict: publishable as a modest, partial extension.** No change to the Lean file. Publish the REPORT.md from this review folder, not the author's, because credit and prior art were corrected.

SHA-256 `45383b52d8a15196e75e0e50c78027888c9d97cafdb29d66eef4ffe04ae1ea83`, the same before and after.

## Gate 1, kernel: PASS
- Own compile to a fresh .olean: exit 0, no warnings, peak 1.95 GB.
- `leanchecker` replay of that .olean: exit 0. Control: a deliberately false module was rejected.
- Four headline theorems on `propext`, `Classical.choice`, `Quot.sound` only.
- No sorry, native_decide, added axiom, unsafe code, macros or linter suppression. One option, `Elab.async false`, declared.

## Gate 2, meaning: PASS
- The arXiv source was fetched again (v1 is still the only version). System S_1, "variables may take equal values" and "least N" match the Lean definitions.
- A separate Lean file proves that the definition is the same as colouring only 1..N, that forcing is monotone in N, and spells out k = 4, c = -4 on 1..21. A control claiming 4k+5 at c = -k-2 fails to compile.
- Docstrings claim no more than is proved, and mark -1 <= c <= k as known.

## Gate 3, independent numbers: PASS
- Own program, a different method from the author's (keeps every surviving colouring): two shifts for k = 0..7 including the endpoint, three shifts for k = -1..6, no mismatch. A literal check over all colourings agrees for k = 0..2.
- Controls: 5, 9, 13, 17 for single shifts; opposite parity never forced up to 16; c = -k-4 gives 8, 13, 17, 21; five shifts at k = 4 give 22.
- The unproved evidence was also tested: all shifts together for k = -1..11, and three and four shifts in [-k, k] for k up to 8, all give 4k+5. The author's larger SAT runs were not repeated.

## Gate 4, novelty and depth: PASS, modest
- **Correction.** The author had not read the Vestal-Glackin paper. It is open access and was read here. Its last section names "equations with c <= -1" as future work, but gives no result or conjecture for them. Its real-number version with another starting point does not cover this range: moving the start leaves c + start unchanged, so its condition is still c >= -1 here.
- LuminaBench's Lean statement was read: two equations, -1 <= c <= k only. Nothing matching was found in the paper's source, the listed trackers, PALOMAR, GitHub search or web search.
- Our own companion on the common-addend system is already public and is now credited. It is a different system.
- Not trivial: the two-equation case gives no common z for three equations, and the label method used for c >= -1 does not cover c < -1. A strict referee may still call it routine, since it is a finite case check found by computer. It should be presented as a small extension.

## Not checked
MathSciNet, zbMATH, Google Scholar; the thesis in full; PALOMAR beyond the first page of each search; some trackers only by file name. No human expert review. Mathlib was not replayed. "Not found" does not mean "first".
