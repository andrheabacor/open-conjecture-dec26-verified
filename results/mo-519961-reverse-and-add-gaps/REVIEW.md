# Independent audit, N03 round 2: reverse-and-add trailing zero gaps, MathOverflow 519961

**Verdict: PUBLISHABLE as it stands, with modest weight.** No change to the Lean file is needed. All four gates pass.

File: `PmN03Fix.lean`, SHA-256 `c295db4b8c9b0dfb47be2f7a62b95e07c9ab7d13752df2f7ba174dcd6bd94398`, same before and after. The author's copy is identical.

## Earlier objections
1. "`36` or `28`" now reads "`36` or `39`": resolved. My own branch search gives exactly 36 and 39 there, and Lean proves 28 is never a wait.
2. The first window now says width 27, the second 28: resolved, and matches `b1` and `s1`.
3. The report has the new hash, lists both related repositories, calls Question 3 a modest extension, and has no local paths: resolved.

Diff against the reviewed corrected copy: only the namespace name, in 11 lines. Against `PmN03.lean`: that and the two comments.

## Gate 1, kernel: PASS
- Own compile: exit 0, no warnings, 46 s, 1746 MB. Own .olean replayed by `leanchecker`, exit 0.
- Nine theorems: only propext, Classical.choice, Quot.sound.
- After stripping comments: no sorry, admit, native_decide, axiom, unsafe, implemented_by, extern, macro or linter setting. No hidden
  characters. One option, `Elab.async false`, declared. Five local notations for Nat operations.
- Reused from round 1: the rejection of 7 altered certificates. The proof text is identical, so I did not repeat it.

## Gate 2, meaning: PASS
- Question fetched again from the Stack Exchange API. rev, T, exactly k zeros, digit count, S(k) and the 2k+2 hypothesis all match.
- `Sanity.lean` (round 1's file, renamed and extended) states the gap theorem, Question 3 and the return result with Mathlib digit
  functions only, and derives them from this file. It compiles with the same three axioms.
- I read all definitions, headline statements and docstrings, and the main proofs. The carry-tree numbers follow from the lemmas:
  85, 47, 27, 45, 36, 144, and 36 or 39. The 4677...6764 remark and the `w5` table were checked numerically.
- The report claims no more than Lean proves.

## Gate 3, independent Python: PASS (`audit_core.py`, `audit_r2.py`, `audit_r2b.py`; new code)
- Gap: all m < 300,000 and 20,000 long random m. Family: 504 cases.
- Attaining lengths by all pair sums, k = 1 to 40 (only one or two middle digits for k from 13): as `attained_iff` says.
- k >= 28: a zero always returned, all eight waits seen, nothing else.
- Every branch of the carry tree by exhaustive window search with free middle carries: exactly the claimed waits. For the 144 branch,
  narrow windows were too coarse (they also allowed 140 and others); keeping wider windows leaves only 144.
- Controls: 499990000 returns after 3; k = 27 gives 140; 7, 6 or 5 in place of 8 never gives 27; ending 6765 fails 2000 of 2000.
  My planned control with 9 in place of 8 did give 27 in all 25 cases, so it was not a control. It does not affect any claim.
- The author's `check.py` rerun gives identical output. The asker's 13 witnesses all check.

## Gate 4, novelty and weight: PASS, modest
- MathOverflow: 0 answers. The asker's repository (last push 24 December) still lists sharpness for every k >= 5 as not proven.
- LychrelF: 54 notes on decimal and related topics searched for zero-ending terms; the hits concern palindromes, widths and multiples. p196-algorithm:
  keyword search only. Listed solution collections by file name, PALOMAR, GitHub and three web searches: nothing on this statement.
- Is it trivial? Question 3 alone is a routine extension of the asker's window method once a good family is found. But he asked it
  openly and did not have it. The complete list of eight waits, and the 144-step return, need two carry facts beyond that method.
  I found no sign that it is folklore. A specialist would call it a small recreational result, and the report says so.
- "Not found" is not "first".

## Report changes I made in my copy
Updated the audit status, added this check's results, and corrected which prior-art rows were rechecked.

## Not checked
MathSciNet, zbMATH, Google Scholar, a direct arXiv listing, older print sources; most of LychrelF and p196-algorithm; two collection
listings were cut off (lefttosolve2, blakestone-x); sniper's issues and the listed users' other repositories were not searched separately. No kernel checker other than leanchecker. Technical helper
proofs were not read line by line. No human has reviewed the definitions.
