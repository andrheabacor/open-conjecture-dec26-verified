# Audit S01, round 3: Petersen dot products and locally irregular colouring (arXiv 2612.37965)

**Verdict: publishable as a modest partial result.** The Lean file needs no change. The report needed corrections to its prior art, which are made in the audited `REPORT.md`. The conjecture itself (index 2 for every snark of girth at least 4) stays open.

Lean file: `PmS01Fix.lean`, sha256 `3bcc92108d08fb6fdad55c7a3536e3fcba839e313270597c43530d2eb827679c`, the same before and after all checks.

## Earlier objections

| Objection | Status |
|---|---|
| Remove the minimal-counterexample claim | Resolved. The docstring of `counterexample_descends` now says this does not follow, and a separate theorem covers the snark case |
| State in Lean that the bridged example has a bridge | Resolved. `¬ Bridgeless bridged` is part of the statement |
| Credit averwyn's `Chain.md` and `Twists.md` | Resolved. I compared the text with both files and it is accurate |
| Drop the "index at most 3" theorem | Resolved. It is gone from the claim and the file |
| Change its "Main theorem" docstring | Resolved. That whole part was removed |
| Full report led by the dot-product theorem | Resolved, after the corrections below |
| Redo hash and kernel checks | Resolved. I repeated them myself |

## Gate 1, kernel: PASS
- Clean compile to a fresh .olean: exit 0, no warnings.
- `leanchecker` replay of that .olean: exit 0.
- All 13 listed theorems use only propext, Classical.choice and Quot.sound, printed again from a separate file.
- No sorry, native_decide, added axiom, `set_option`, unsafe code or hidden characters.

## Gate 2, meaning: PASS
The arXiv source was fetched again. It is still version 1.
- Locally irregular, colour class, index, cubic, bridgeless and 3-edge-colourable match the paper. "Connected" is added to the snark definition and disclosed.
- A separate Lean file proves the exact edges of the dot product, restates Theorem 1 with four named vertices and the index written out, and shows that its hypotheses can be met.
- The Petersen piece is the paper's own "Petersen block", and Lean proves it is the Petersen graph minus two adjacent vertices.
- I found no docstring that claims more than its theorem.

## Gate 3, independent check: PASS
My program was written from the definitions, without the author's code.
- All 144 boundary states are filled for each of the 15 deleted edges, in both directions.
- All 300 Petersen with Petersen products have index 2 and are connected triangle-free snarks.
- All 27 connected cubic graphs of order 4 to 10 were generated. For the 17 with index 2, a fixed colouring extends to all 2,238 products tested, covering every pair of disjoint edges.
- The 16 fillings in the Lean file cover every state.
- Both counterexample graphs have the stated properties.
- Controls that should fail do: wrong pairing leaves 88 states unfilled, a missing edge leaves 14 or 16, wrongly paired products are not snarks, dropping any one filling leaves a gap, and the complete graph on 4 vertices has index 3.
- The author's own program was rerun and gave identical output.

## Gate 4, novelty and substance: PASS, modest
**Novelty.** I found no statement of the dot-product theorem in the paper, the averwyn repositories, GitHub, PALOMAR, Stack Exchange or web searches.

The submitted report had missed four things, now added:
- `So-Zes/subcubic-locally-irregular` (3 December 2026) has a proof with a Lean formalization that three colours suffice for all decomposable subcubic graphs. It is earlier than the Caleshu source credited for the withdrawn claim.
- `nahatav/nontheorems` reports a computer check of the conjecture up to order 24.
- averwyn's conditional theorem for bipartite index five applies to many small products.
- averwyn's cutwidth note gives another sufficient condition. It cannot reach large graphs whose only edge cuts of size at most three isolate one vertex.

**Overlap, measured.** The class in Corollary 3 has 2 graphs of order 18 (the two Blanuša snarks) and 105 of order 26. The averwyn theorems on bipartite index three and five would cover 68 of the 105. The other 37 satisfy neither hypothesis.

**Is it trivial?** The proof is a finite gadget check, and a strict referee may call it routine. I do not call it folklore. The paper handles this piece only in fixed chains, with colourings chosen by hand. Here one finite table works for every cubic graph of index 2 and every pair of disjoint edges, and gives an infinite class inside the conjecture that free choices keep enlarging. It should be presented as a small closure lemma, not as progress on the general conjecture.

## Not checked
- MathSciNet, zbMATH, Google Scholar and paywalled text. "Not found" does not mean "first".
- The correctness of the averwyn, So-Zes, Caleshu and nahatav proofs and computations.
- Whether averwyn's other criteria cover any of the remaining 37 graphs.
- Some large repositories only by file name, and two of those lists were cut short.
- The counts to order 24 in arXiv 2210.04649 were compared in an earlier round and not again.
- No human referee has read this. The audit was AI-assisted.
