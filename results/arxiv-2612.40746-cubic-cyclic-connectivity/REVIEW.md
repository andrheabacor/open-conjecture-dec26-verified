# Audit D6-r1: s-partitions of cubic graphs with cycle-separating cuts >= 3s-3

**Verdict: publishable as a labelled PARTIAL result, only with the REPORT.md in this folder.** No change to the Lean file.
SHA-256 `718951625184e5883a8cb92ff81af181905177744dc3f2f34b840cd37f1742ef`, same before and after.

## Gate 1, kernel: PASS
Own compile to my own .olean: exit 0, no warnings, 11.6 s, 1578 MB (check.log). `leanchecker -v` on that .olean: exit 0 (leanchecker.log).
Control: a module that does not exist gives exit 1 (leanchecker_neg.log). Five axiom lines, all within propext, Classical.choice, Quot.sound.
No sorry, native_decide, axiom, unsafe, set_option, macro, instance or attribute in the file.

## Gate 2, meaning: PASS
- `IsSPartition` matches the 1985 abstract (connected parts, disjoint, covering, all of size s except a last one of 1..s).
- `bd` is the edge boundary; `IsCyclicallyEdgeConnected` is the usual notion, vacuous when no cut separates two cycles.
- Restate.lean states the main theorem with none of the author's definitions (explicit cycles, set cardinalities) and derives it. Exit 0, standard axioms.
- `modulo_orientation`: symmetric zero-diagonal multiplicities; hypothesis 2*sum q = sum of degrees mod 2k is exactly sum q = number of edges mod k.
- Docstrings do not overclaim. The header credits 2013 for the theorem and Hasanvand for "all k". The precise split is: 3k-3 for odd k in 2013, for even k in
  Hasanvand. s = 6 is even, so this matters; it is now spelled out in the report.

## Gate 3, independent Python: PASS
check.py, check_py.log, no shared code. It fills the author's stated gap: a real graph with s = 6 and cycle-separating cuts >= 15 (14,880 vertices), also s = 4 and 5.
The orientation theorem was checked for k = 3..7, including edge-minimal multigraphs, with failures found below the bound.
Slip of mine, corrected: my first graph filter let through a graph of girth one too small; the program's own assertion caught it and I fixed the filter.
Cyclic edge-connectivity of the large graphs rests on a quoted theorem (Nedela-Skoviera), but the cuts of the shrunken multigraphs, which are what the proof uses, were computed.

## Gate 4, novelty and non-triviality: PASS, narrowly, after credit fixes
- Missed by the author: the orientation theorem for all k with 3k-3 is **already in Lean** in google-deepmind/formal-papers (PR 28, on the main branch since
  9 Dec 2026), in almost the same form. The two files share only two imports and one generic tactic line, so this is a separate proof, but not a first one.
- The main theorem: not found anywhere (sources in REPORT.md).
- Trivial or folklore? Given the orientation theorem it is about a page: matching, shrink the cycles, orient, chop. A specialist would call it a short corollary.
  I do not call it trivial: it needs a deep theorem, it is not covered by the 1985 theorem (cubic graphs are never 4-edge-connected), and it holds for part sizes where the
  conjecture itself fails for cubic graphs. I found no elementary route. A strict referee could still see it as a remark, and the report says how short it is.

## Changes made in my report copy
Credit for the earlier Lean proof; exact odd/even credit; first disproof credited; real-graph tests added; local paths removed.
The author's s = 6 obstruction experiments are left out: they have no second implementation and I did not check them.

## Not checked
Full text of the 1985 and 2013 papers and most citing papers; MathOverflow; the obstruction experiments; the companion results (audited separately).
No human expert has read it.
