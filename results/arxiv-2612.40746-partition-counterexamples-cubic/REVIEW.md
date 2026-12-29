# Second independent audit of P04b (29 December 2026)

**Verdict: PUBLISHABLE as a labelled partial result**, preferably as an update to the existing N04b entry. No change to the Lean file is needed.

File: `PmP04bFix.lean`, SHA-256 `efc5e8800f1908cd454ad878c19fcc5c71225ba5eccf94c209d2482876969d70`, the same before and after.

## Earlier objection: resolved
The three comments (lines 23, 34, 2417) now name `NightN04b.lean`. I compared the file with the first version and with the earlier reviewer's corrected copy. The only other differences are the namespace lines and the four `#print axioms` lines.

## Gate 1, kernel: PASS
- Own compile to my own .olean: exit 0, no warnings. The four headline theorems use only `propext`, `Classical.choice`, `Quot.sound`.
- `leanchecker` replay of that .olean: exit 0. Control with a missing module: exit 1.
- No sorry, admit, native_decide, axiom, unsafe, implemented_by, extern, set_option, macro or linter option. `decide +kernel` is used and adds no axiom.

## Gate 2, fidelity: PASS
- Source read directly: Conjecture 1.1 of arXiv:2612.40746v1 (still version 1). The final part may have 1 to s edges, and `HasSPartition` says exactly that. It is identical to the definition in `NightN04b.lean`.
- `IsEdgeConnected 3` read in Mathlib: connected after deleting any set of fewer than 3 edges.
- `src2/Own.lean` (mine) proves the negation of the conjecture as printed, and the six new sizes, from this file. The author's restatement also compiles against my .olean.
- Header and docstrings claim no more than the theorems. The multiples of 3 from 48 to 81 are correctly left out.
- I read the statements and the main proof steps of the new case. I did not read every line of the technical lemmas; the kernel checks those.

## Gate 3, independent Python: PASS
- `check_real.py` (mine, does not read the Lean file): graphs for s = 46, 49, 52, 55, 58, 61, 64 are simple, cubic, 3-edge-connected, 8235*s edges. Deterministic test along 3-edge cuts. Controls: a graph with a 2-edge cut and a gadget with a missing edge both fail.
- `check_lemmas.py` (mine): 28226 actual partitions of small gadget graphs satisfy the counting inequality (23732 tight or one short); 42454 closed sets satisfy the divisibility step. Control with a hub too large: 7497 of 11840 violate it.
- I reran `check_graphs.py` and `check_small.py` (a, e, f) as published: same results as the author's logs.

## Gate 4, prior art and value: PASS as partial, modest
- First disproof (s >= 53868, cubic): last change 28 December 12:13 UTC, still claims nothing below 53868. The tracking issue has no smaller bound.
- Also checked: GitHub issues, commits and code; file listings of 9 repositories by name; sniper problem folders; the nahatav note (2-edge-connected only); PALOMAR; MathOverflow API; one web search. No smaller bound and no cubic result for these sizes found, apart from our own.
- Trivial or folklore? No. With d = 2 two parts fit in one gadget and the old count fails; replacing each vertex by K_{2,3} and using parity is a real extra step. But it adds only s = 46, 49, 52, 55, 58, 61, for cubic graphs, where the general conjecture was already known false. A mathematician would call it a refinement.

## Report
`REPORT.md` is the author's text with my two checks, a strength line and a row for our related files added. No mathematical claim was changed.

## Not checked
- No direct computer search shows that the full graphs have no s-partition; that rests on Lean.
- The searches below 46 were not rerun; nothing is claimed from them.
- 1985 paper and Catlin's survey not read. `blakestone-x/math` was cut short by GitHub; `lefttosolve2/open-math-agents` was covered only by GitHub-wide search. The users lean4human and Ranbaixin and the daily arXiv listing were not looked at again.
- No human expert has read it.
