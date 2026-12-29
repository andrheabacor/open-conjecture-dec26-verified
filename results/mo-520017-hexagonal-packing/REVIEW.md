# Audit of N10: hexagonal packing coverage (MO 520017), claim N <= 35

**Verdict: publishable as a small PARTIAL result, using the corrected REPORT.md in this folder.** Partial result, correct and publishable with corrected credit. Every set of N points can be covered by a hexagonal packing only if N <= 35. Someone else had already reached 36 on 25 December 2026 for exactly this question, so this improves the best bound found by one point. The exact value is still unknown (now between 14 and 35).

SHA-256 of the Lean file, before and after: `045d5b41e5f521e48a5a3d8b206d8fec5bfca151ed1266496931fc217bf2c729`

## Gate 1, kernel
PASS. Own clean compile: exit 0, zero warnings, 326.6 s, 1765 MB. All 4 headline theorems within [propext, Classical.choice, Quot.sound]. leanchecker -v replay of my own .olean: exit 0, 328 s. No sorry/admit/native_decide/axiom/unsafe/etc; set_option only maxRecDepth and Elab.async. SHA-256 identical before and after. Logs: compile.log, compile.run, checker.log, checker.run.

## Gate 2, fidelity
PASS for the Lean file. Coverable = some rotation (unit complex u) and shift c of 2Z+2wZ puts every point within distance 1 of a centre; this is exactly the hexagonal packing in MO 520017, fetched through the API. Closed disks make the non-covering result stronger. Reflections add nothing because the packing is mirror symmetric. hexagonal_cover_le correctly extends the 36-point witness to all N>=36. Lean docstrings claim no novelty. The rescaling follow-up in the question is not addressed. The author's REPORT.md had two leftover placeholders and wrong best-known bounds; corrected in my copy.

## Gate 3, independent check
PASS. Independent Python branch and bound from the definition excludes all placements of the 36 points (4,085,228 boxes, float64 with 1e-9 margin); separate minimiser gives worst distance 1.000267 (squared 1.000534). Positive control: published 37-point set also excluded. Negative controls: scaling by 0.999 and 1.02 gives a cover, and all 36 one-point deletions give a covering placement. Certificate count 610,502 boxes in 273 chained slices confirmed. Files: indep.py, indep.log, count.py.

## Gate 4, prior art and value
PASS as a small partial result, only with corrected credit. The author missed the exact same problem: Benbennick's dots-and-coins page and prove2.me (25 Dec 2026) already have 14 <= N <= 36 with Lean proofs (37-point set). So the gain is one point (36 to 35), not 50 to 35 or 37 to 35. The method is not new. No equal or better bound found in CCCG 2011/2012, arXiv 2612.13642, 2612.16399, the 38-point repo, GitHub, prove2.me, the listed trackers or web search. Not folklore and not a one-line argument, but a mathematician would call it an incremental computational record.

Main missed source: https://github.com/dbenbenn/dots-and-coins (table row sigma_rotlat, "shifted and turned"), with
https://prove2.me/theorems/8469c9b1-764a-5f55-8fdf-a64989c35fbb (37 points) and
https://prove2.me/theorems/09ae408a-5753-5392-9cd6-81614c23b1ad (14 points).

## What I corrected in my copy of the report
- Best known range before this work: 14 <= N <= 36, not 12 <= N <= 37.
- Removed the leftover words SEARCHNOTE and GENNOTE, local file names and paths.
- Said that the rescaling part of the question is untouched, and listed the 36 points.

## Required
No Lean change. The published REPORT.md is the corrected version: it must credit Benbennick for 14 <= N <= 36 and say the improvement is by one.

## Not checked
Proofs behind other people's bounds; whether 35 or fewer points work; social media, Discord and sites closed to automated reading; the Hexagon preprints; the 2012 paper's figures. leanchecker replayed only this module and trusts Mathlib. The independent Python uses floating point with a margin, not exact arithmetic. No human mathematician has reviewed it. No deliberately broken file was fed to leanchecker as a control.
