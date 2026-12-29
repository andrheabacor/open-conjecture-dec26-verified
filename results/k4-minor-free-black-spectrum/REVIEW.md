# Audit P05-r1: black spectra of subcubic graphs without a K4 minor (29 Dec 2026)

Audited: `PmP05.lean`, SHA-256 `f6ea4185f8973e0461fe0dc4feda34226726f513d0c5ca21851840acb9f93b8c` (same before and after).

**Verdict: publishable as a PARTIAL result.** No change to the Lean file. Use the `REPORT.md` in this folder, not the author's: the author's report missed the closest earlier paper.

## Gate 1, kernel: PASS
- Own compile of an identical copy: exit 0, log holds only the three axiom lines, all within `propext, Classical.choice, Quot.sound`. Peak 1255 MB.
- `leanchecker -v` on my own whole-file .olean: exit 0, "replaying RevP05". A made-up module name exits 1. Mathlib not replayed.
- No forbidden constructs, no `set_option`, no macros.

## Gate 2, fidelity: PASS
- Paper fetched again. `Valid`, `blackSpectrum`, `Subcubic` match its Section 2. On finite graphs `ncard` has no trap; all theorems assume `Fintype V`.
- `HasK4Minor` is the standard branch-set definition. `kernel/src/Sanity.lean`: K4 has the minor, and the hypotheses can be met (single edge).
- Headline statements and docstrings say no more than is proved. Only forests are formally deduced; cacti, outerplanar and series-parallel are standard special cases, and my report says so.
- The file header credits two sources for the 20-vertex counterexamples; arXiv:2612.27709 has them too. An omission, not an error; added in the report.

## Gate 3, independent Python: PASS
- `checks/audit.py`, written without using the author's `check.py`. Literal four-set minor test agrees with series-parallel reduction on all 1,252 non-empty graphs up to 7 vertices. Literal component spectrum agrees with the fast one on 358 graphs.
- All 1,389 graphs of the class up to 9 vertices, plus 11,164 random ones with 13 to 20 vertices: 0 failures of either theorem.
- Controls: Petersen {4, 6} is flagged as a gap; the five-leaf star {1, 2, 4, 5} shows the degree bound matters; 7 known minor cases.
- Open question, evidence only (`checks/open_target.py`): no gap in the 830 connected non-cubic subcubic graphs up to 9 vertices.

## Gate 4, novelty and triviality: PASS, with a correction to the report
- **Missed by the author:** arXiv:2611.41176 proves bounds on the gaps for forests and cacti with prescribed boundary colours, not just a "related bisection result". I read its Sections 1 to 7. In black counts its bound is 2 for forests and cacti, sharp in its weighted, fixed-boundary setting. It gives 1 (an interval) only under a condition that, for a plain forest, means maximum degree 2. So it does not contain the theorem, not even for forests. Now credited as the closest earlier work.
- Frijio (2612.19967) overlaps `k4MinorFree_balanced` for graphs with all degrees 1 or 3 and a perfect matching. Added.
- Nothing on the theorem itself in arXiv full texts (ten papers, term search; 2612.27709 from the author's download), GitHub code, issues and commits, the named collections, PALOMAR, Crossref, MathOverflow (API) or web search.
- Triviality: the gap bound of 2 does not give it, nor does any lemma in the papers read. The proof needs a strengthened induction over sixteen sets with nine tables, and a decomposition argument. The method (finite tables on graphs of small width) is familiar, and the forest case alone may well have a short proof. I judge the full theorem modest but not folklore. That is a judgement.
- Risk: a proof of the general non-cubic question would make it obsolete.

## Not checked
- The author's 64 million random cases and 443,666-graph test were not rerun; my report does not quote them.
- The unpublished hand proof about claw vertices was not audited; my report leaves it out.
- Liu's proof on hexagonmath.org and a Zenodo preprint on cubic graphs with bridges were not read. No second kernel, no expert reader, no systematic journal search.
