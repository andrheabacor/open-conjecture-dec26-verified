# Audit A1-r1: shifted Schur equations with one common addend (29 Dec 2026)

Audited: `PmA1.lean`, SHA-256 `6df9a3c9e2617348828eedc4d5c1e2b160247e84bd4e1faeffc4f0aadaf3a042` (same before and after).

**Verdict: publishable as a modest extension of a known theorem.** No change to the Lean file. Use the `REPORT.md` in this folder: it puts the earlier LuminaBench proof up front and adds the thesis abstract. No earlier review was reused.

## Gate 1, kernel: PASS
- Own compile of an identical copy: exit 0; the log holds only the five axiom lines, all `propext, Classical.choice, Quot.sound`. Peak 972 MB.
- `leanchecker -v` on my own .olean: exit 0, "replaying RevA1". A made-up module name exits 1. Mathlib not replayed.
- No forbidden constructs, `set_option`, macros or notation.

## Gate 2, fidelity: PASS
- Source fetched again: arXiv:2612.38934v1 TeX, eq. (1.3) and Theorem 1.3; also the publisher PDF of Vestal-Glackin, Conjecture 4.2 and closing section.
- `Forces` matches the paper: all variables in [1, N], one colour, repeats allowed, and one z chosen before the shifts. Colours outside [1, N] are never used. `IsRado` is the least such N.
- For C = {c, k} it is the system S_2. The headline statements and docstrings say no more than is proved. The boundary formulas agree with the text, including "the value drops if k >= 1".
- The quote "could look at equations with c <= -1" was checked on the page image.
- Optional: the file header does not mention the LuminaBench proof. It makes no false claim (it calls the case a conjecture of others and credits arXiv), so this is an omission, handled in the report.

## Gate 3, independent Python: PASS
`checks/audit.py`, own code. Its search agrees with a word-for-word version of the definition on 121 small cases.
- Theorem A: all 255 admissible sets, k = -1..6: always 4k+5. Full range also for k = 7, 8.
- Theorem B: 69 pairs, k = -1..4, all three ranges: 0 mismatches. I stopped the k = 5 run to save time; it had given no value.
- Controls: N = 4k+4 avoidable; 60 random sets with a shift below -k-2 avoidable at 4k+5; four opposite-parity sets avoidable at N = 40; published values 13 and 17 reproduced.

## Gate 4, novelty and triviality: PASS, modest
- LuminaBench `shared-schur-addend` (commit dated 2 Dec 2026): README, Spec and TeX read. Two shifts, -1 <= c <= k only. arXiv:2612.38934 is the same. Both certificates use a grid that needs c + 1 >= 0, so neither carries over to c < -1 as written.
- Glackin's thesis: abstract only (PDF returns 403). By the abstract, the number for a system equals that of its hardest equation. The later paper by the same authors has disjoint variables, and lists shared variables as conjecture and c <= -1 as future work, so overlap is unlikely but not excluded.
- No match in GitHub code, issues and repositories, the named collections (listings complete except lefttosolve2 and blakestone-x, which GitHub truncates), PALOMAR, Stack Exchange titles, Crossref or web search. lean4human and Ranbaixin: repository names only.
- Triviality: the lower bound and opposite parity are routine. The upper bound is not a direct corollary of the pair case: the z may differ from pair to pair, and serving both extreme shifts does not imply serving the middle ones (k = 1, class {2, 6, 8, 9}, z = 6 fails at shift -1). It needs its own argument, though a short elementary one. I judge it a modest research-level extension, not folklore. That is a judgement.

## Not checked
Full thesis text; papers citing Vestal-Glackin; subscription journals; second kernel; expert reader. The author's own scripts were not rerun and the new report does not quote them.
