# Independent review of x8

**All four gates pass for the corrected report.** Publishable as a full written asymptotic solution with partial Lean formalization. The original attribution needs correction. No Lean change is required.

## Gate 4, checked first

The [question](https://mathoverflow.net/questions/227246) was retrieved via the Stack Exchange API with its six comments and zero answers. No solution appeared there. [OMA issue 346920](https://github.com/lefttosolve2/open-math-agents/issues/346920), its timeline, both comments and the linked statement and proof at e66e98f were checked. [Cameron-Lyons](https://github.com/lefttosolve2/open-math-agents/issues/346920#issuecomment-8177686822) already gives the squared-sum proof of $m\le2k$ for $k\ge2$. Its estimate is zero at equality. The overlapping windows and parity argument remove equality, and the exact-rank lower bound is a separate substantive result. Credit the earlier $3k+3$ bound, exponential exclusion and sublinear case to OMA. The corrected report does this.

| Search | Outcome |
|---|---|
| GitHub issue and code searches | The exact MO path located the OMA statement. Checked the relevant patches of OMA PRs 133628, 134022, 178043, 182913, 183576 and 192098, the 164720 discussion, xor2k commit 73723da4dc and the Cameron-Lyons fork's default proof. No stronger matching result found. |
| Other repositories | Fresh sniper problem tree, sniper and formal-conjectures issue/PR searches, Ranbaixin repo names and first 500 lean4human names. Searched same-day cached path listings from d30-x5 for alvinhhh, meta1529-dev, anaxia-research, lefttosolve2, blakestone-x, 1337isnot1337, Matthew-Eucaristo, rainwangphy, google-deepmind and dsj1984. The OMA and blakestone-x trees were truncated. No previous audit verdict or compilation reused. |
| PALOMAR, web, indexed arXiv and OEIS searches | Queries by ID, distinct square submatrices, rank, binary deletion and nonconsecutive selections. Related [neighboring submatrix complexity](https://real.mtak.hu/22191/1/IvanyiKasa181202a.pdf) and [criss-cross deletion codes](https://yaakobi.net.technion.ac.il/files/2022/08/65_Criss_Cross_Indels_IT21.pdf) concern different requirements. No matching earlier result located. |

Search limits include incomplete indexing and path-only scans. OMA proof history returned HTTP 500, so the pinned proof and PR patches were used. No exhaustive fork, full-text or priority check, and no independent compilation of third-party claims.

## Gate 2

The question's count supports inherited-order subsets, including overlaps. The positive threshold, vacuous $k>m$ case, $k=1$ case, and transfer to every larger size are consistent. The written proof in REPORT.md checks the conditional moment estimate, simultaneous two-bit perturbation bound, both mismatch implications, disjoint row selection and independence of the exposed equations. No conditioning on the high-probability event occurs in the second union bound. The growth estimates work even at $\gamma=1$. The two formal components leave the probabilistic existence argument and the asymptotic conclusion on paper.

## Gates 1 and 3

Fresh isolated compilation and targeted leanchecker replay both exited zero for both files. The missing-module control failed as expected. No warnings, prohibited constructs or options. All four printed dependency lists were exactly [propext, Classical.choice, Quot.sound]. SHA-256 before and after was unchanged.

- D30X8.lean — ace95b71717d22c19c299d1043c8872e5db94d052dbf6dc85f54c888fa82722f
- RankStep.lean — a1fd168b4a5522964f09e59bd16bf84d0371af10b85bf97ec613df635003f4a8
- Original author report — a3e73b051b5d5a7fc8a3b5fbd5c1fafb016f63c6a85538d1561d672972605e6c

Independent Python enumeration of $(m,k)=(1,1),(2,1),(3,2),(4,2)$ gave 2, 0, 2, 0 valid arrays. An explicit positive witness for $(3,2)$ has rows 010,111,010. Controls include the constant array, vacuous larger sizes, a real rank differing from rank modulo two, and a decreasing prefix rank. Fraction-free elimination checked all binary matrices through side three and 90 generated samples. Each of 120 conditional tests gave one successful assignment among 16 hidden-sign assignments. A repeated-class control exhibits dependence. These finite tests do not establish the limiting probabilities.

To reproduce in the audit layout after the sprint guard permits work, run verify.py with Python in UTF-8 mode, then run check.py via the sprint Python runner. See verify.log, the compile and replay logs, control.log and checks.log.
