# Independent audit of PmM5 (MathOverflow 515697), round 1 - 29 Dec 2026

**Result: publishable as a PARTIAL result, using the corrected REPORT.md in this folder. No Lean change needed.**
Lean file SHA-256 `0fb40c283fcb2e01b75f6c89f4124e95adbf479b1271404b71522f276e58aa65`, same before and after.

## Gate 1, kernel: PASS
- Own compile: exit 0, zero warnings, 10.3 s, 1595 MB (`lean1.log`). All 8 headline theorems: [propext, Classical.choice, Quot.sound].
- `leanchecker -v` on my own .olean: exit 0, 35 s (`checker.log`). Control: a missing module gives exit 1.
- Scan for forbidden constructs, instances, macros, notation, set_option: none.

## Gate 2, fidelity: PASS for the Lean file
- Source fetched through the Stack Exchange API. `convolutionSquare` matches the displayed formula. `Rigid d` is Question 1 in degree d.
- `Fid.lean` proves: (statement of formal-conjectures PR 12498) iff (Rigid d for all d).
- S comes before q, a and d, so it depends on g only. q = 2 is vacuous by parity. Primes q <= g are put in S. Docstrings do not claim more than is proved.
- Minor: private helpers `cw`, `leadPart`, `unitWeight`, `Window` have no docstring. They appear in no headline statement. The header mentions a "work folder report". Neither misleads.

## Gate 3, independent Python: PASS
`check.py`, `check.log`. Formula vs integral, rigidity for d <= 4, the mod-q reduction from the definition (152 + 3 windows), 2-adic weights for even g <= 60, gap systems over closed fields for g = 2, 4. All controls behave (one wrong-gap case of 137 agrees by chance on a random polynomial). The bad primes found include 7, 17 (g = 2) and 5, 23, 31, 353 (g = 4), the failures listed in Migita's own notes.

## Gate 4, prior art and depth: PASS, as a modest partial result, with corrected credit
- Migita's `proof.tex` read in full: general reduction for every even g, but finite exceptional sets only for g = 2, 4, 6. No general-g statement found in the repository. Its notes cite unpublished files on "exceptional mass", so the author may know more than is public.
- GitHub issue, code and repository searches, the listed trackers, sniper, PALOMAR, OpenAlex, Math.SE and web search: nothing equal or stronger.
- Not folklore: the question is about three months old. Not immediate from the source, since it needs the characteristic-zero statement for all g. But short; a specialist would call it a neat remark.

## Errors in the author's report, corrected in my copy
1. It said the reduction modulo 2 was a new step compared with the 27 Dec Codex note. **False.** That note already reduces the gap system modulo 2 ("The odd resultant"), and also gives a determinant proof of finiteness without height bounds. What is new in the proof is the compactness step, plus the formalisation.
2. It said the corollaries appear in no prior source. `infinite_rigid_dvd` and `infinite_rigid_not_primePow` follow at once from the case d = 2^e - 1 in the question, which the prior-art table left out.
3. "Hits no residue class pattern like this" was vague and is removed. Replaced by a short written argument that long runs do contain new degrees.
4. "First machine-checked proof" is replaced by "not found in the searches".

## Not checked
Migita's certificates and Groebner runs; the 27 Dec note's size bound and density claim; MathSciNet, zbMATH, social media, MathOverflow HTML. The replay covers this module and trusts Mathlib's .olean files.
