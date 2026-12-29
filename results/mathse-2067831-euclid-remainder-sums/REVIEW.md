# Independent verdict · x13

**Pass all four gates. Publishable. Full method for the nonnegative integer interpretation.** Lead with D30X13.lean because search_exact and row_width answer the expressly posed cap question. Include Row.lean as the quantitative refinement. Its uniform bound is the strongest fixed-row result. Credit the established limit to Leshner.

1. **Kernel.** Both files independently compiled without warnings and replayed with leanchecker on fresh isolated outputs. The missing-module control failed as intended. Row compilation was repeated to separate case-insensitive log names. Eleven axiom lists contained only propext, Classical.choice and Quot.sound. No forbidden constructs, options or hash changes.
2. **Fidelity.** The two orders disagree at (9,7), producing 3 and 7 respectively. The report explains zero termination, the natural-number convention, signed unboundedness under least nonnegative residues and finite candidate enumeration. The original asks for a method. Its examples are completely addressed if “without brute force” excludes scanning the full triangle in general. No search-free formula is claimed. The OEIS theorem covers all ties on 1..n and proves the unnormalised bound.
3. **Independent checks.** Direct quotient-and-subtraction sequences for all 0 ≤ b ≤ a ≤ 1,000, independently solved integer quadratic endpoints, all cap and row ties, the two orders, both deficit bounds and exact radical comparisons passed. Positive and negative controls distinguished winners, losers, included and excluded slots, operand order and a missing replay module. All 91, 64 and 63 displayed terms of A049828, A049831 and A261133 matched.
4. **Prior art.** Reread the raw Stack Exchange API post, answer list and four comments captured at 10:52 NZDT. No general method there. Live refresh returned HTTP 400 then 429. Compared OEIS, Parts IV and XI and the proof embedded in PR 47297 with the added proof from PR 52013. The proof texts agree and their SHA-256 is bede04b5ecd5d19fc219d9e59a2eb5dd2facdc77bfd01fe5a0c43cf960c4afb8. The first PR’s files endpoint returned 500. The earlier linear bound and convergence leave a genuine quantitative gap. The exact cap search and uniform estimate are nontrivial. No priority claim.

Checked PALOMAR JSON, web and indexed arXiv searches, GitHub issues and PRs, the live sniper tree and same-day API path listings for alvinhhh, meta1529-dev, anaxia-research, lefttosolve2, blakestone-x, 1337isnot1337, Matthew-Eucaristo, rainwangphy, google-deepmind, dsj1984, lean4human and Ranbaixin. The lefttosolve2 and blakestone-x trees were truncated and the two user listings covered only page one. No exhaustive literature search, independent replay of outside proofs, bit-cost analysis or test of optimality of 19. No earlier kernel or numerical verdict was reused.

**Required fixes.** None to either Lean file. Use the qualified wording and credits in the accompanying report.

| Source | SHA-256 before and after |
|---|---|
| D30X13.lean | e53997d89655cfc095c62ecb47b5ad29b5299f3f65a3c229b21fe803cfcb7fd1 |
| Row.lean | 1bad62ece4f4c4c3a8a9130a8141bcef8b2ce793f68b50eecb89f4e85d148756 |
