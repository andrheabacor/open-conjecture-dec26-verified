# Final check: Erdős 552, four-cycle versus star (29 Dec 2026)

**Verdict: publishable as a modest partial result.** This was an AI audit. No human mathematician has reviewed the work.
File: `PmE2Fix2.lean`, SHA-256 `2ae9fcdc2be52783b1a4935ecb1ee514303299393aef213cceb65138ecdb06d8`, the same before and after the audit.
Two earlier audits passed the mathematics and asked only for comment changes. This one checked those changes and tested the earlier conclusions again.

## Gate 1, kernel: PASS (all rerun)
- With comments removed, the code is identical to the previously audited version (9,703 tokens). Control: changing 214 to 215 is detected.
- Own compile: exit 0, no warnings, about 6 s, 1.3 GB. All nine printed theorems use only `propext`, `Classical.choice` and `Quot.sound`.
- `leanchecker` on the auditor's own compiled file: exit 0. Control with a missing module: exit 1.
- No `sorry`, `native_decide`, added axioms, `unsafe` or `set_option`. The graph is checked by `decide +kernel`, which is ordinary kernel evaluation.

## Gate 2, fidelity: PASS
- Every docstring and header comment was read against its statement. None claims more than Lean proves. The scope is now "odd prime-power square" everywhere, and Beltran's conjecture about
  base configurations is said to be unsettled.
- Beltran's text was reread: his conjecture covers squares q where the field with q elements exists, so the wording "every such q" is right.
- `Restatement.lean` derives the main theorem and R(199) = 214 in elementary words (exit 0). The comparison of the definition with formal-conjectures is reused from the previous audit.
- The report's title still said "odd squares". It now says "squares of odd prime powers". The description of the 213-vertex graph and the source for "199 is open" were also made more exact.

## Gate 3, independent Python: PASS (new program `check_r3.py`; `verify.py` rerun)
- q = 9, 25, 49 at selected t, including the largest: right order, minimum degree q-1, no four-cycle in the graph after deletion.
- One extra point of the line rejected 6/6 (q = 25) and 16/16 (q = 49). None exists for q = 9.
- 213-vertex graph: 1,499 edges, minimum degree 14, no four-cycle. Added edges rejected 20/20. Rebuilt from its description, its rows equal those in the Lean file.
- Auditor's own mistakes, corrected: the first extra-point control also drew points that were already deleted, so it rejected only 2 of 4 at q = 49. The first rebuild used wrong shifts for the
  two subplanes and did not match.
- These checks cover lower bounds. The upper bounds rest on the Lean proof. An earlier audit found them consistent with OEIS A006672 up to n = 38.
- The full sweeps of every t for q up to 81 come from the earlier audits. They apply here because the code is identical.

## Gate 4, prior art and depth: PASS as a modest partial result
- Fresh search on 29 December: GitHub repositories, code and issues, the listed swarm repositories, PALOMAR, DataCite, web search, and the public submissions on problem 552 (none new). No overlap found.
- A folder called "star-ramsey" in alvinhhh/solved-conjectures was not mentioned in the earlier audits. It is about a different problem (restricted size Ramsey numbers of stars and cliques).
- Yu's two-subplane values and Lopez's block deletion were reread. Neither gives a 213-vertex graph with minimum degree 14.
- Strength: about a page of proof that joins known devices. For q = 25 one value is new, and for q = 49 two are. It does not touch Erdős's $100 question.

## Not checked
The full texts of Zhang-Chen-Cheng 2017 (read through a digest), Parsons 1976, Monte Carmelo 2008 and the 2025 survey. Tligui's five values (25 December 2026), which
are not public and could include 199 or a small member of the family. MathSciNet, zbMATH, social media, erdosproblems.com. No second kernel. "Not found" does not mean "first".
