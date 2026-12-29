# Audit of pm-L1 (sign-alternating bipartite graphs, Erdos 583), round 1

**Verdict: PUBLISHABLE as a partial result, using the REPORT.md in this folder.** No change to the Lean file.
SHA-256 `e1cddaa24f7437f0e90d24592ea263bf4fdc371c3db75c839c94a863685e4910`, same before and after.

## Gate 1, kernel: PASS
- Own compile of an identical copy: exit 0, log holds only 27 axiom lines, all exactly `propext, Classical.choice, Quot.sound`. Peak 1.1 GB.
- `leanchecker -v` on my own .olean: exit 0 ("replaying RevL1"). A made-up module name exits 1. Mathlib not replayed.
- Scan: no forbidden constructs, `set_option`, macros, notation or attributes.

## Gate 2, fidelity: PASS
- `IsDecomposition` and `IsPathSubgraph` diffed against formal-conjectures at `01fdb69a`: identical. The `erdos_583_*` conclusions match the literal conclusion; the connectivity hypothesis is dropped, which is stronger.
- Read all definitions and headline statements. Biconvex and laminar are the usual notions; `T.comap pi` is the blow-up, empty parts allowed; cycle blow-ups need k >= 2 and odd parts; gluing allows at most the one shared vertex. Non-vacuity is proved by the examples.
- Docstrings claim no more than is proved.

## Gate 3, independent Python: PASS
- `checks/audit.py`, written from the Lean statements with a different construction (pair each in-edge with the next out-edge). Results in `checks/audit.log`, no failures; positive and negative controls behave.
- Strictness examples confirmed by search over labellings.
- `checks/window.py` confirms the forbidden 3x2 window behind the informal "almost all bipartite graphs are outside" remark; I also followed the counting by hand.

## Gate 4, prior art and non-triviality: PASS as a modest partial result
- No match found for the classes. Read the uniform blow-up note in full: equal parts only.
- **The author missed these, now credited:** science-prince (nearest method), Constantinou-Ellinas 2017 (complete bipartite graphs), Williams' gallaiatlas.com (block degree at most 9), jeroen11dijk and Balllvin (Lean).
- Triviality: the core proof is about half a page and uses a familiar device. But forest blow-ups with unequal even parts have all degrees even, unbounded block degree and 4-cycles, so none of the exact theorems I found covers them. Some short cases do follow by cutting into complete bipartite graphs; the report now says so. Calling this "not folklore" is a judgement, not a fact.

## Report corrections made in my copy
- Added the missing credits, the complete bipartite caveat and the AI authorship line. Removed local file details and "not audited".

## Not checked
- No human expert. Mathlib not replayed, no second kernel. Author's check.py read but not rerun.
- Chen-Wu full papers, the Williams papers beyond the site's summary pages, and lefttosolve2's proofs were not read in full. No systematic journal search.
