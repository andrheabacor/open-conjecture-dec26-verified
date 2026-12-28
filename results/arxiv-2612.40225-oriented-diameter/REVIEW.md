# Independent audit: oriented diameter with large minimum degree

**Verdict: publishable as a clearly labelled partial result.** The full conjecture stays open. The Lean file needed no change. The audit asked for four wording and credit fixes, and [REPORT.md](REPORT.md) includes them.

SHA-256 of the audited file: `4fd6f44df6a9bf2e96bdc658485f37dcf8604f6cf796d454aee65fa08e28e416`

## Gate 1, kernel: pass

- Clean compile: exit 0, no warnings.
- A separately built `.olean` replayed with `leanchecker -v`: exit 0. No tampered-file control was run.
- Axioms printed from a separate file for ten headline theorems: only `propext`, `Classical.choice` and `Quot.sound`.
- No `sorry`, custom axiom, `native_decide`, `unsafe`, `set_option` or hidden characters.

## Gate 2, meaning: pass

- `HamiltonianConjecture` matches the wording in the paper's TeX source, and is stated only, not claimed.
- Separate Lean checks: `od(G) ≤ k` holds exactly when some orientation has every directed distance at most `k`; unreachable pairs count as infinite; a single edge has infinite value; the triangle has value 2.
- The conditions can be met. The main theorem first applies at `n = 160`, where only the complete graph qualifies. At `n = 2^20` it covers minimum degree of about `n/50`.
- The auditor read the core lemma and main deductions. The long case analysis for `od ≤ 5` and the bridgeless ear argument were checked by Lean, not re-derived by hand.

## Gate 3, independent check: pass

Written separately in Python, sharing no code with the author.

- An exact solver reproduced known values: K₃ 2, K₄ 3, K₅ 2, C₆ 5, Petersen 6.
- No violation among all graphs on 3 to 6 vertices, or 750 random Hamiltonian graphs on 7 to 9 vertices.
- Altered certificates: a two-way edge, an extra arc and a too-small bound were rejected. Of 15 single-arc reversals, 12 were rejected and the other 3 really are valid.
- The probability lemma was checked by full enumeration in 371 cases with no violation. Replacing 3/4 by 1/2 fails in 345 of them.
- The union-bound arithmetic was recomputed for all 5,458,476 qualifying pairs `(n, δ)` with `n ≤ 4000`, with no failure.

## Gate 4, earlier work: pass, modest strength

- No earlier proof of these ranges was found. The closest work and credits are listed in [REPORT.md](REPORT.md).
- The method is standard and the proof is short. It does remove the added constant in the stated range and gives the exact maximum for infinitely many pairs `(n, δ)`. A stricter reader could call it a short note.
- Searched: GitHub code, commits, issues and repositories, PALOMAR, OpenAlex titles, Stack Exchange and the web. GitHub code search is incomplete.
- Not searched: MathSciNet, zbMATH, Google Scholar and paywalled full texts. "Not found" does not mean "first".
