# Audit D5-r1: 5-partitions of 3-edge-connected graphs with nested 3-edge cuts

**Verdict: publishable as a labelled PARTIAL result, with the REPORT.md in this folder.** No change to the Lean file.
SHA-256 `18163a12063e461c4b9b8fb7d699b1d2227de9c72604d5ccf17bab8cd8f0e2ea`, same before and after.

## Gate 1, kernel: PASS
- Own compile: exit 0, no warnings, 19.6 s, 1567 MB (check.log). All nine printed theorems use only propext, Classical.choice, Quot.sound.
- Own .olean replayed with `leanchecker -v`, exit 0, log names the module (leanchecker.log). Control: a missing module gives exit 1 (leanchecker_neg.log).
- No sorry, native_decide, axiom, unsafe, set_option, macros or hidden characters. `decide +kernel` is ordinary kernel evaluation.
- My slip: my first replay ran without `-v`, so its log did not show that anything had been replayed. I reran it with `-v`.

## Gate 2, meaning: PASS
- `IsSPartition` agrees with the 1985 abstract and with Conjecture 1.1 of arXiv:2612.40746 (connected, disjoint, covering, all of size s but the last, 1..s).
- My Restate.lean derives the main theorem with 3-edge-connectivity in cut form, cut size as adjacent (in, out) pairs, inner edges as edges of the induced
  subgraph, and residues 1, 2, 3 written out. Exit 0, standard axioms.
- Theorem 2 asks its condition for cuts with at least two vertices on both sides only, so the author's earlier flaw is gone. The condition 1 or 7 modulo 10 is
  right: 3|C| = 2e + 3. "No limit on nesting" is true; an explicit family is in the report.
- Docstrings claim no more than is proved, and say the full s = 5 case is not settled.

## Gate 3, independent Python: PASS
- audit_check.py: 30,682 distinct labelled graphs in the class (3302 cubic, 27380 not cubic), 0 without a checked 5-partition. The author tested cubic graphs only.
- tower.py: nested family, depth 1 to 7. nest_check.py: random nested graphs, depth up to 4; its cut finder agrees with full enumeration on 40 graphs.
- Negative controls: spider, two disjoint edges, 7 random graphs without a partition (two solvers agree on 250), 4-cycle rejected.
- My slip: the first run of nest_check.py crashed on a graph that was not 3-edge-connected. Fixed and rerun.
- "Any four vertices of the cube" checked for all 70 choices: exactly 4 disjoint hard sets, so in the class but not covered by the earlier file.

## Gate 4, novelty and non-triviality: PASS, with a stated residual risk
- 1985 abstract (through OpenAlex): "not necessarily" is said for connected (s = 3) and 2-edge-connected (s = 4) graphs, and NOT for 3-edge-connected ones.
  So Dyer and Frieze's sentence for k = 3 looks like a loose summary. The author had left this undecided; the report now says it.
- Checked: arXiv:2612.40746 (v1 only), titles of works citing the 1985 paper, web searches, GitHub code/issue/repository search, file names in the shared
  repository list, lean4human and Ranbaixin by keyword, PALOMAR. No s = 5 theorem found. The disproof for s >= 53868 still claims nothing for smaller s.
- Not a corollary that I can see: 4-edge-connectivity fails; the 3-edge-connected theorem stops at s = 4; cubic graphs with nontrivial 3-edge cuts have line
  graphs that are not 4-connected, so not even Thomassen's open conjecture covers them. The earlier project theorem does not give it by simple contraction,
  because one must show that a contracted side can imitate a single vertex. That is the new work.
- A mathematician would call it a modest, technical but real partial result. The bound "five" comes from the method and is probably not natural.

**Residual risk:** the 1985 full text and the two surveys (Catlin; Faudree, Flandrin, Ryjáček) could not be opened. No expert has read the proof.

## Changes in my copy of the report
Source conflict rewritten; explicit nested family, "does this follow" paragraph and audit numbers added; local paths removed. Some .log files and env.py here
contain local paths: do not publish those.
