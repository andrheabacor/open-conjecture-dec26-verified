# Audit of PM-L3 (round 1), 29 Dec 2026

**Outcome: publishable, as a modest new result, with my corrected REPORT.md. No change to the Lean file.**

SHA-256 `7bb6cbeee205fb537f7520073b0a2b598e30746683994a2b376fc01b3a08ad50`, same before and after, same as the author's.

## Gate 1, kernel: PASS
- Own compile (`gate1.sh`, `lean.log`): exit 0, no warnings, six theorems on `[propext, Classical.choice, Quot.sound]`.
- `leanchecker` replay of my own .olean: exit 0. Control with a missing module: exit 1.
- Search for forbidden constructs, `set_option`, macros, notation: none.

## Gate 2, fidelity: PASS
- I downloaded the arXiv source of 2511.19833 and read Conjecture 6.1. `Fid.lean` proves that the source's closed sets (one rooted set per element, stem `N v`) are exactly the complements of `selfSupporting N`, and restates the gap as a rational average. Both compile on the three allowed axioms.
- `N v = {σ v}` with no loops is a disjoint union of directed cycles of length at least 2. `fromRel ... Connected` is weak connectivity. `digraph_gap` is stated without natural-number subtraction, so nothing is lost. `gap_sharp` also shows its hypotheses are satisfiable.
- Docstrings claim no more than is proved, and do not claim novelty.

## Gate 3, own Python: PASS
`own.py`, `own.log`. Same exhaustive counts as the author (761,804 digraphs; bound attained 15, 224, 2,365 times), plus all out-degree-1 digraphs on 6 and 7 vertices, 71,000 random ones up to 9 vertices, and 28,263 graphs. No violation. Controls (false bound `n-1`, a loop, a disconnected digraph, a planted non-cycle) behave as they should. The `conn` field in the log is an unused counter that always shows 0.

## Gate 4, novelty and depth: PASS, modest
- **Depth.** The equality case is short once the injection is known. The gap is a real induction. I looked for an easy route: for out-degree 1 it is a few lines, and it would extend if adding arcs never lowered the excess. That holds for n = 3 and 4 but fails at n = 7 (`mono.py`: 6 drops to 5), so the shortcut is closed. I found no other quick proof, which does not prove there is none.
- **Interest.** Mislan's October 2026 paper says its sharpness example is not a classification of equality cases, and its Question 10.2 asks for one and for conditions forcing strict slack. This settles a special case.
- **Prior art added by me.** Kashiwabara's own Lean repository `dr1nds` targets the inequality for the one-premise case; `richcfno1/formal-math-studies` also discusses it. I found no equality or gap statement in the parts I read. The graph equality case stays marked "not claimed as new".
- **Duffus-Sands.** The survey shows it is a different, generalised-mean inequality, so the author's worry about it is smaller than stated.
- Searched: the repositories in the run rules by file name (two listings were truncated), GitHub code and issue search, PALOMAR (first page of 25), Stack Exchange API, web.

## Corrections made in my REPORT.md
Added the missing credits, the exact link to the conjecture, the meaning of the gap for the average, the failed shortcut and the Mislan question. Removed local paths.

## Not checked
Imrich-Sauer-Woess 1993 (Springer returned 503) and Duffus-Sands 1999 (403) in full. The Lozin-Zamaraev PDF timed out, so that credit relies on the earlier file and on two other sources. `dr1nds` was not compiled. No second kernel, and Mathlib was not rebuilt.
