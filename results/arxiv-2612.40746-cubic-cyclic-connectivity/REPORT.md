# Connected edge partitions of cubic graphs with large cyclic edge-connectivity, for every part size

**Status: PARTIAL result, checked in Lean 4.** It does not settle part size 6, or any other open part size, for all 3-edge-connected graphs.
It is a short application of a known theorem. No earlier statement of it was found, which is not proof that it is the first.

## Statement

An *s-partition* of a graph divides its edges into connected subgraphs with exactly s edges each, except that one last part may have between
1 and s edges.

> **Theorem.** Let s >= 3 and let G be a finite simple cubic graph in which every edge cut separating two cycles has at least 3s-3 edges.
> Then G has an s-partition. If s divides the number of edges, every part has exactly s edges.

For s = 6 the condition is "at least 15 edges". Cubic graphs with no cut separating two cycles, such as K4 and K3,3, also satisfy it.

## Background

M. Jünger, G. Reinelt and W. R. Pulleyblank, "On partitioning the edges of graphs into connected subgraphs", J. Graph Theory 9 (1985) 539-549,
proved that 3-edge-connected graphs have s-partitions for s <= 4, and that 4-edge-connected graphs have them for every s.
They conjectured that every 3-edge-connected graph has one for every s (Conjecture 1.1 in arXiv:2612.40746, which cites Catlin's 1992 survey).

* The conjecture is **false** for every s >= 53868, already for 3-connected cubic graphs. This was shown first by others (repository
  `1337isnot1337/solved-conjectures`, issue 3561, 27 December 2026; Lean proof by Farzan Ahmed Hossain, pull request 3728).
  A companion result of this project lowers this to s >= 46 for general graphs. For cubic graphs, the multiples of 3 from 48 to 81 remain open, as far as we know.
* A companion result of this project proves s = 5 for 3-edge-connected graphs whose 3-edge cuts each isolate one vertex.
* A cubic graph is never 4-edge-connected, because three edges meet at each vertex. So the 1985 theorem for all s does not cover the theorem here.

The theorem therefore shows that, for cubic graphs, enough cyclic edge-connectivity brings the conclusion back even for part sizes where the conjecture fails.

## Proof idea

1. G has a perfect matching (Tutte's theorem). The other edges form disjoint cycles.
2. Shrink each cycle to a point. Every cut of the resulting multigraph is a cut of G that separates two cycles, so it has at least 3s-3 edges.
3. By the modulo orientation theorem below, each matching edge can be given to one of its two end cycles so that, for every cycle except one,
   (length of the cycle) + (matching edges received) is a multiple of s.
4. A cycle with pendant edges is a closed chain of edges in which neighbours touch. Cut it into consecutive blocks of s edges.
   Only the exceptional cycle can leave a shorter last block.

## What is known and what is ours

**Known tool.** In a loopless multigraph in which every cut has at least 3k-3 edges (k >= 3), the edges can be directed so that the outdegrees have any
prescribed remainders modulo k, provided the total fits. Credit:
* Thomassen (2012): first version, with a quadratic bound.
* Lovász, Thomassen, Wu and Zhang, J. Combin. Theory Ser. B 103 (2013) 587-598: the bound 3k-3 for odd k. For even k they remark that 3k-2 is enough.
* Hasanvand, arXiv:1702.07039: the bound 3k-3 for even k too. **The case s = 6 with cuts of 15 uses this version.** The Lean proof follows this paper.

**Known in Lean too.** The same orientation theorem was already proved in Lean in `google-deepmind/formal-papers`
(`PaperLib.../ModuloOrientation.lean`, theorem `exists_orientation_modEq_of_cut_ge`, pull request 28 by GitHub user synsis, 7 to 9 December 2026).
The Lean proof here is another one. It is not a first formalisation.

**What is offered here.** The theorem for cubic graphs, that is, the combination of steps 1 to 4, and its Lean proof.
Given the orientation theorem, the argument takes about a page.

## Lean file

`PmD6.lean`, SHA-256 `718951625184e5883a8cb92ff81af181905177744dc3f2f34b840cd37f1742ef`, Lean 4.37.0-rc1 with Mathlib.

| Lean name | Meaning |
|---|---|
| `cubic_has_s_partition` | The theorem above |
| `cubic_decomposition` | All parts have exactly s edges when s divides the number of edges |
| `modulo_orientation` | The known orientation theorem |
| `control_complete_four` | The main theorem applies to K4 with s = 3 |
| `control_two_disjoint_edges` | Two disjoint edges have no 2-partition, so the definition can fail |

It compiles with no errors or warnings, and the kernel replay (`leanchecker`) passes. Axioms: `propext`, `Classical.choice`, `Quot.sound` only.
There is no `sorry`, `native_decide`, added axiom or `set_option`.
The main theorem was also restated without any of the file's own definitions, and that version was derived in Lean from the original.

## Independent computer check (Python, separate from Lean)

* Orientation theorem: exact check on random and edge-minimal small multigraphs for k = 3 to 7. It never failed with cuts of at least 3k-3 and did
  fail for some smaller cuts.
* Real cubic graphs satisfying the hypothesis: Cayley graphs with 1,092 vertices (s = 4, girth 10), 6,072 vertices (s = 5, girth 17) and
  14,880 vertices (s = 6, girth 15). For four matchings in each, a partition was built and validated. In 11 of the 12 cases the shrunken
  multigraph had several vertices, and its smallest cut was computed and met the bound. In the other case the remaining edges formed a single cycle.
  These graphs have the required cyclic edge-connectivity because it equals the girth in cubic vertex-transitive graphs (Nedela and Škoviera 1995,
  quoted from a later paper).
* Controls: two disjoint edges have no 2-partition; a damaged partition and one with a part missing are rejected.

## Limits

* Finite simple cubic graphs only. The required cut size grows with s.
* The conclusion is new only for s >= 6. For s = 3 and 4 it was known for all 3-edge-connected graphs, and for s = 5 the companion result is stronger.
* No claim that 3s-3 is best possible. It comes directly from the orientation theorem.
* Part size 6 for cubic graphs whose 3-edge cuts isolate one vertex remains open. The dominating cycle conjecture, also open, would imply it for every s.

## Prior art searched (29 December 2026)

| Source | Result |
|---|---|
| Crossref abstract of the 1985 paper; source of arXiv:2612.40746 | Statement and known cases as above; no positive result for cubic graphs with s >= 5 |
| OpenAlex list of 58 works citing the 1985 paper (titles; one abstract) | Nothing matching |
| Source of arXiv:1702.07039 and arXiv:1611.02231 (Hasanvand) | The tool; no application to cubic graphs or connected partitions |
| arXiv:1604.08603 (Bulteau and others) | Cubic graphs with parts of size 3, a different question |
| Web, GitHub issue and code search, file lists of public AI-result repositories, PALOMAR | No statement of the theorem; the earlier Lean proof of the tool was found here |

## Not checked

* Full text of the 1985 and 2013 papers, of Catlin's survey and of most citing papers.
* MathOverflow, and individual accounts of other active provers.
* No human expert has reviewed this.

## Reproduce

Place the file in a Lean 4.37.0-rc1 project with Mathlib and run `lake env lean PmD6.lean` (about 12 seconds, 1.6 GB).
