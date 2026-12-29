# Audit of PmM4 (MO 516850 side theorem), round 1

Verdict: **publishable as a labelled side result, using the REPORT.md in this folder. No Lean change.** MO 516850 stays open.

## Gate 1, kernel: PASS
- sha256 0663e75ec7cb6f5ea3b7db769471accd82dd8ef8ebe0ba0721bfc1b1c4b3f123 before and after.
- Own compile to own .olean: exit 0, empty of warnings, 16.3 s, 1612 MB (`compile.log`, `compile.run`).
- `leanchecker -v Dec26Conjectures.PmM4` on that .olean: exit 0, 25.3 s (`checker.log`, `checker.run`).
- 9 printed theorems within [propext, Classical.choice, Quot.sound]. Text search: no forbidden construct, set_option, macro or attribute.

## Gate 2, fidelity: PASS
- MO question, corrigendum and the original 2025 paper (repository copy; key sections, not every page) fetched by me.
- `Fid.lean` proves `reliability` = the sum over connected spanning subgraphs H <= G (exit 0, standard axioms). The first draft of this check failed on an instance mismatch in my own code and was fixed.
- Headline types printed from the .olean match the claim. Product uses the original degrees. Edge cases (n >= 4 forced, K_{2,0}, K_{2,1}, star with 0 leaves) are harmless.
- Lean docstrings do not overclaim. The threshold theorem's 1/(2p)+1 is exact for floor(1/(2p))+2 vertices.

## Gate 3, independent Python: PASS
- `verify.py`, `verify.log`: exact integers, my own algorithm, no author code.
- Whole-interval Sturm check on all 586 unlabelled graphs with min degree >= 2 and 4..7 vertices; 152 larger cases to n = 60; K_{2,m} closed form to m = 40; stars; arc identity by brute force; the source's 7, 8 and 9-vertex examples give exactly 1/2.
- Controls: the triangle fails for all p, and 582 of the 586 small graphs (3, 11, 61, 507) violate the bound at p = 1/(100n), far below the range, so the test can see violations.
- Mistake of mine: a planned control (triangle with 9 leaves, p = 0.9) turned out to satisfy the bound. It was replaced by a star. This does not affect any theorem, but shows that one-link nodes do not always break the bound.
- Two early runs stopped for my own reasons (memory cap from a bad edge order, missing Python flag).

## Gate 4, prior art and non-triviality: PASS, with credit fixes made in my REPORT.md
- MO: 0 answers. Rechecked GitHub issues, repositories and code, the listed trackers, PALOMAR, OpenAlex citations of both approximation papers, arXiv and web search.
- p = 1/2, n >= 5 belongs to Magicalliuning. Their OBSTRUCTION.md also has the arc and "trap" steps at p = 1/2, which the author's report did not say.
- Missed by the author and added: Brown-Kolokolnikov-Kooij 2024 (source of the product as a heuristic), the original 2025 paper's actual argument, koolkao's Janson bound. Also checked and unrelated: Magicalliuning/math-research-supplements (newer), jinzhuyu/bkk-average-reliability, google-deepmind/formal-papers reliability files, arXiv 2611.12302.
- No general-p bound, 1/p order or K_{2,m} obstruction found.
- Not trivial: P(no isolated vertex) >= product by Harris-FKG, so the obvious route goes the wrong way; one needs a gain from other obstructions. Not folklore as far as found: published authors got it wrong in 2025. Honest size: a modest lemma whose general-p averaging step is the main new idea; the skeleton is known at p = 1/2.

## Not checked
Mathlib was trusted, not replayed. MathSciNet, paywalled papers and social media were not searched. Tracker file lists were searched by keyword only, and two listings were truncated by GitHub. Jan (1993) and Konak-Smith degree bounds were seen only in search summaries. The Python tests cannot cover all graphs.
