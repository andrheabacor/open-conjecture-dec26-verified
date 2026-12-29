# Audit of PmM8 (WOWII Conjecture 199, 4n <= 9κ + 8), round 1

**Verdict: PUBLISHABLE as a labelled partial result.** No change to the Lean file. Use the `REPORT.md` in this folder, not the author's.
Lean SHA-256, before and after: `75f6d4bfd7cadeb67fe46ec03bc19453e4d5b115c46649e1adcc6c5e41582cff`. The author's report was corrected in wording and credits only.

## Gate 1, kernel: PASS
- Own compile: exit 0, no warnings, five axiom lines, all [propext, Classical.choice, Quot.sound] (`compile.log`).
- `leanchecker -v` on my own .olean: exit 0 (`checker.log`). Same command without that .olean: exit 1 (`checker_neg.log`).
- Text scan: no sorry, admit, native_decide, axiom declaration, unsafe, implemented_by, extern, set_option, linter option, macro or notation.

## Gate 2, fidelity: PASS
- Source read again: WOWII entry 199, status O (archived copy of 26 July 2026; the live site did not answer) and the current upstream Lean file, still `research open`.
- `Fid.lean`: both definitions agree with the pasted upstream text by `rfl`, and the headline proves the upstream statement plus the one extra hypothesis. `Neg.lean`: dropping that hypothesis fails, as it should.
- Truncated subtraction in `tree - 2` is upstream's and harmless. Docstrings claim no more than is proved, and the header says the conjecture is open.
- Read the proof structure: all hypotheses are used as described; nothing is vacuous (see the n = 56 graph).

## Gate 3, independent Python: PASS
Own code in `checks/` (own connectivity, star, tree and path routines; connectivity and star routines tested against the definitions on 400 graphs).
- All connected graphs with n <= 9: 16,926 meet the headline hypotheses, 0 failures. Counts of graphs match the known totals. Old range only.
- New range: 125 graphs in which the proof needs the two-leaf-star step (60, 40, 25 at k = 12, 16, 20). All meet the star theorem's hypotheses, all have a verified path. This closes the weak spot the author named.
- n = 56 graph rebuilt: κ = 24, tree <= 25, boundary equality, path verified.
- Negative controls: K_{k,k+2}, and star-bounded graphs with 4k + 2 vertices for k = 2, 3, 4: no path, as predicted.
- My own mistake: the first run stopped on an assertion that a *single* low vertex must sit between two I vertices. Only "a gap of low vertices" is true. Corrected; no bearing on the theorem.

## Gate 4, prior art and non-triviality: PASS, with one stated gap
- No bound of n by κ for general graphs found in Formal Conjectures, Palomar, GitHub, the listed repositories, arXiv or web search.
- Missed by the author and now credited: Svyable's "linear barrier" (10 Dec 2026), a lower bound of about 14κ/3 but only for counterexamples with a bad cut; `vjdad4m/maths`, `queelius/lefttosolve-ledger`; arXiv 1804.01258; Chen–Chen–Hu–Zhang 2023.
- Chen–Schelp 1995: full text not available. Its cycle theorem cannot contain this result. Any theorem of the form "k-connected, K_{1,r}-free, degree sum at least f(n,k,r)", with f nondecreasing in n and r, fails at K_{k,k+1} (n = 2k + 1); and through an added universal vertex it fails at K_{k,k+2}, so it reaches at most n = 2k + 1. A separate path statement in that paper is not excluded.
- Triviality: not a corollary of the standard theorems tried (Chvátal–Erdős, Win, Häggkvist–Nicoghossian, 1-tough degree conditions, the degree-sum theorem of 1804.01258). A specialist would call it a modest, technical Dirac-type improvement (2κ to 2.25κ), not folklore as far as I can find. Its interest rests on the open conjecture.

## Changes made in the report
Removed local paths and internal file names; replaced the "first range" wording by "found no earlier bound"; dropped the unproved 2.268 remark; added the credits above; updated the numerics.

## Not checked
Chen–Schelp and Markus full texts; two Zenodo notes (site refused access; search summaries only); proofs by other groups; Mathlib was not rebuilt and no second kernel was used; largest induced trees of the 125 random graphs.
