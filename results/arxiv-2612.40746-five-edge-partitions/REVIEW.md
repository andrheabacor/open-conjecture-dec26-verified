# Audit N04a-r1: 5-partitions (Jünger-Reinelt-Pulleyblank, s = 5)

**Verdict: publishable as a labelled PARTIAL result, using the REPORT.md in this folder.** No change to the Lean file.
The author's own REPORT.md is an unfinished stub ("full report to follow") and must not be published.
SHA-256 `62a2f334bdd03e1a2711477f8fce0f0395969ef3f3441f41ac2ee95426c5c15a`, same before and after.

## Gate 1, kernel: PASS
Exit 0, no warnings, 12.9 s, 1536 MB (check.log). Own .olean replayed with leanchecker, exit 0 (leanchecker.log). Axioms of all five printed
theorems: propext, Classical.choice, Quot.sound. No forbidden construct, no set_option, no hidden characters. Some finite cases use
`decide +kernel`, which is ordinary kernel evaluation.

## Gate 2, meaning: PASS
- `IsSPartition` matches the source: connected parts, edge-disjoint, covering, all of size s except the last (1..s). `IsEdgeConnected 3` is Mathlib's.
- `bd` is the usual edge boundary. The cut hypothesis is exactly "each 3-edge cut isolates one vertex". `IsCyclicallyFourEdgeConnected` is the usual
  notion, and it holds vacuously for K4 and K3,3 as usual.
- Restate.lean restates theorem 1 without the author's definitions and derives it (exit 0, standard axioms).
- Not vacuous: K5 in the file; 511 further graphs in Python.
- Docstrings claim no more than is proved and say the full s = 5 case is not settled. "False for very large s" is correct.
- Limits to state: simple finite graphs only (stated in the header and theorem 1; the cubic docstring leaves it to the types).

## Gate 3, independent Python: PASS
check.py (check_py.log) and control_paper.py (control_paper.log); no shared code. All 111 cyclically 4-edge-connected cubic graphs up to
14 vertices and 400 random graphs satisfying the hypotheses have checked 5-partitions. Negative controls: two disjoint edges, a spider,
13 random graphs (two solvers agree), and the source paper's 230-vertex graph all give "none"; the prism fails both cut tests.
Slip of mine, corrected: I first ran the paper's ring with t = 0, which does have a 5-partition. For s = 5 the paper needs t = 4 modulo 5. With t = 4: none.
One search, for small 2-edge-connected graphs without a 5-partition, found none, so it gives no control.

## Gate 4, novelty and non-triviality: PASS, with a stated residual risk
Does it follow easily from known results? I tried and found no route.
- s = 4 for 3-edge-connected graphs: nothing carries over to s = 5.
- All s for 4-edge-connected graphs: it does not apply. The new content is exactly the graphs with degree-3 vertices; in the cubic case every vertex is one.
- Two edge-disjoint spanning trees, the usual tool for 4-edge-connected graphs, cannot exist in a cubic graph with more than 4 vertices.
- Hamiltonian line graph gives all s at once, but for this class that is Thomassen's / the dominating cycle conjecture, still open. So the theorem is an
  unconditional case of something widely expected. The report now says so.
- For claw-free graphs, search results report the analogous step "3-connected, 4-vertex paths" as a conjecture of Kaneko, Kelmans and Nishimura. I saw this only
  in a search summary, not in the paper.
A mathematician would call this a modest but real partial result: neither a corollary nor folklore that I could find.

Searched: arXiv source of 2612.40746 (v1 only); OpenAlex list of works citing the 1985 paper; source of arXiv:0910.4681; ten or so web searches; GitHub code, issue,
commit and repository search; file names in the RULES repositories; PALOMAR; first 100 repositories of lean4human and Ranbaixin.
nahatav/nontheorems (not in the author's table) has a computer search only.

**Residual risk:** the 1985 paper itself, Catlin's survey and the claw-free survey could not be read. The publisher and author sites refused automated access (403)
and I did not try to get round that. The 1985 abstract claims only 4-edge-connectivity for s >= 5, and the 2026 authors, who work on exactly this, call s >= 5
open for 3-edge-connected graphs. A person with library access should look at the 1985 paper.

## Changes made in my report copy
Full report written; earlier disproof credited first; conditional remark, nahatav row and "Not checked" list added; claims limited to simple graphs.
The author's "in progress" extension to nested cuts is not in the Lean file and is left out.

