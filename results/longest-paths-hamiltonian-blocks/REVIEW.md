# Review pm-P07 r2: longest paths in graphs with Hamiltonian blocks

Verdict: PASS as a small, clearly labelled PARTIAL result. No change to the Lean file is needed.
File sha256 `ba0027f8f1702f79bb1d2b6fe3f5e6be74ea5b64b81f9c0da0f4a96cbdd7de39`, the same before and after.

## Earlier objections
1. Credit: resolved, in the report, the Lean header and the docstrings. The monograph (p. 27) does attribute the proof of Theorem 15 to Klavzar and Petkovsek, so crediting both groups is right.
2. 8/9 remark: resolved. 6/7 is stated, attributed to Schmitz, and confirmed by my own code.
3. Seven-path example: resolved. `seven_fail_in_class` is in the file and passes compile, axioms and replay.
4. Re-audit under the new hash: this review.

## Gate 1, kernel: PASS
Own compile of a byte-identical copy: exit 0, no warnings, six axiom lines, all `propext, Classical.choice, Quot.sound`.
`leanchecker` replay of my .olean: exit 0. Control without the .olean: exit 1. No forbidden construct, no `set_option`. The only instances are two decidability instances. No hidden characters.
Against the earlier file, the changes are the namespace, comments and docstrings, and the added Schmitz section.

## Gate 2, fidelity: PASS
- arXiv 2612.39454 fetched again: six longest paths with empty intersection on 342 vertices; three, four and five stated open; conjecture for 3 <= k <= 6. Quoted correctly.
- The definitions of longest path, block and class are the standard ones. The class hypothesis is the one in Theorem 21 of the monograph. The two example graphs show the theorem is not vacuous.
- The seven paths in Lean match Schmitz's figure as printed in the monograph.
- The report says the three-path inequality holds whenever there is no common entry vertex. The monograph sets aside the case where a path covers the whole block. I checked by hand that the inequality still holds there: with no common entry vertex, each path has an entry in T, so |T| >= 2, and the paths miss at most |C| - 3 block vertices in total. No failure in 144,084 sampled triples; triples with a common entry vertex do fall below it (control).

## Gate 3, independent Python: PASS
`audit2.py`, standard library, blocks found by brute force from the definition, exact certified linear programme.
- Schmitz graph typed from the monograph's printed paths: 17 vertices, 19 edges, in class, longest 12, no smaller empty family than 7, coverage 6/7. Split Petersen built from the Kneser graph: in class, longest 9, coverage 8/9.
- 246,227 random graphs in the class and 722,775 random weighted cores: no violation. Weak test: the coverage was 1 every time.
- `climb2.py`, 2,400 cores near the two examples: 97 below 1, lowest 6/7, no violation, no empty family of size 4, 5 or 6. A small sample.
- My own mistake, corrected: the first version of both random tests scored cores with 120 or more longest-path sets as coverage 1 unchecked, and cut the family search to 40 sets. Both were fixed and rerun; the counts above are from the rerun, with no core skipped.
- Negative controls: Petersen and K(2,3) rejected from the class; {01,02,12} gives 2/3; the Fano plane gives 3/7. Positive control: a star gives 1.
- `g342.py`: in the 342-vertex graph's 168-vertex block, S has four degree-2 neighbours, so the block is not Hamiltonian and the graph is outside the class.
- The author's `check.py` re-run: same table.

## Gate 4, prior art and non-triviality: PASS, narrowly
- Novelty: no source found states the 2k/3 theorem or anything for k >= 5 in this class. The 2013 survey (Sections 4 and 5, not read last time) reports only the three-path theorem for it. The zbMATH summary of the 2011 paper also says three. Later papers searched for the class, the listed repositories, GitHub issues and PALOMAR gave nothing.
- Triviality: routine, but neither trivial nor folklore as far as I can tell. Averaging the published inequality over all triples is not enough, because it can fail for triples with a common entry vertex. An extra step is needed: the regrouping in the first review, or the weighting used here. A specialist could do it in a paragraph, and the report says so.
- It must be presented as a modest extension. It is not progress on the general three, four or five path questions.

## Edits in my copy of the report
Removed the history section and the "not yet audited" line. Added the survey, the Rautenbach-Sereni reference, the reason the 342-vertex graph is outside the class, and my own test counts in place of the earlier ones.

## Not checked
- The 2013 journal text (403) and the 2014 thesis (server unreachable): only abstracts or summaries. A remark on more paths there would remove the novelty.
- Original papers of Klavzar-Petkovsek, Schmitz, Walther, Zamfirescu and Skupien.
- arXiv 2006.16245, which claims the three-path case in general.
- One repository listing (blakestone-x/math) was cut short by GitHub. Code search is incomplete.

## Sources
arxiv.org/abs/2612.39454; bcc.ime.usp.br/tccs/2011/susanna/final/monografia.pdf; biblio.ugent.be/publication/6901466; arXiv 1302.5503, 1712.07086, 2012.07221, 2101.07859, 2409.07366, 2412.20729, 2510.17312; zbMATH; OpenAlex list of citing works (titles only); PALOMAR JSON; GitHub.
