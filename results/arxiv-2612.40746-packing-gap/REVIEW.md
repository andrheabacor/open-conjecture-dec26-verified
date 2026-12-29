# Independent review of the connected edge packing and cubic results

**Recommendation.** Publish the packing theorem as a substantive partial strengthening. The companion is also sound and merits a small addendum to the cubic results. Neither settles a new general range of part sizes or a separately identified open question in full.

| File | SHA-256 before and after | Kernel | Fidelity | Independent tests | Prior work and substance |
| --- | --- | --- | --- | --- | --- |
| `D30J1Packing.lean` | `19a41cc1b980e3ba30da3ee25c4a71f7d71d2e624654a44cf7455fa5993c1575` | Pass | Pass | Pass | Pass |
| `D30J1.lean` | `8295dcdbb8c2293a45ed57918060899e74c3f9e35e7912bd356135c7d7ec3f15` | Pass | Pass | Pass | Pass, modest |

## 1. Kernel

Fresh single-threaded builds of both sources to separate new objects exited successfully without warnings. All seven headline axiom lists were confined to `propext`, `Classical.choice` and `Quot.sound`. Both objects passed `leanchecker -v`. The absent-module control failed as intended. Source scans found no banned constructs, option changes or unchecked imports. No previous compilation, replay or test output was used to pass these gates.

## 2. Fidelity

[Conjecture 1.1](https://arxiv.org/html/2612.40746v1#S1) allows a short final part. The packing predicate has no requirement to cover the graph and no restriction on the omitted edges. A separate Lean check unfolded both headline predicates, converted the packing conclusion to m ≤ 3312(m − ps) and verified the cubic counts and the last-part convention.

The packing result holds for every integer s ≥ 46 and m ≥ 2(36s)², with a finite simple 3-edge-connected witness of exactly m edges for each pair. At least m/3312 edges are omitted by every edge-disjoint packing of connected s-edge pieces. The companion `D30J1.exists_cubic_counterexample_81` gives a finite simple 3-edge-connected cubic graph on 25,542 vertices with 38,313 = 473·81 edges and no connected 81-partition. Divisibility forces every part to be full.

Two editorial details do not change these statements. The charging predicate permits two distinct gadgets each incident to an active link of the piece. The proof specifically chooses the two ends of a single link, as its comment describes. A separate Lean check verified this stronger choice. The “Two families of hubs” section heading survives from the earlier construction, though only the bipartite family is used here. No proof or headline correction is required.

## 3. Independent checks

* Rebuilt seven examples and the full cubic graph from the Petersen graph and the hub definitions. A binary cycle-basis test for cuts of size one or two agreed with direct cut enumeration on all 207 graph-atlas entries of orders two through six. The examples passed and deleting one edge at a degree-three vertex made each fail.
* Enumerated all internal edge masks of a nine-vertex Petersen fragment. All eight admissible two-active-port patterns force a closed five- or nine-vertex component. Ten of twelve patterns on the prism control escape that test.
* Constructed actual packings of 105 pieces at sizes 45 and 46 with k = 3 and r = 0. The omitted counts were zero and three. Each fragment received 35 charges. Removing any one piece preserved the upper bound. Tests rejected overlapping, disconnected and wrong-sized pieces. Sampled the size arithmetic at the threshold, at adjacent residues and far above it, with failing controls.
* The cubic calculation permits at most 26 exceptional gadgets across 27 fragments. Neither interval [156n,161n] for n = 5 or 9 contains a multiple of 81. The corresponding count fails to force the same conclusion at 78.

## 4. What is new

The old divisibility argument can fail even for the empty packing. The packing proof bounds the capacity of every saturated closed set using only full pieces. That survives arbitrary uncovered edges and crossings between fragments. Merely joining copies gives no such bound.

The cubic example inserts ordinary three-way junctions between Petersen fragments. The earlier direct links give an average of 13½ external edges per fragment. At 81 this yields exactly 2(9·156 + 13½) = 35·81, too little for the strict counting contradiction. Junctions raise the external count to 15 while limiting a confined piece to five nearby links, with 156 + 5 < 162. The proof also establishes connectivity after this change. Combined with the earlier results, this fills the one missing size 81 and brings the consecutive cubic range down to 79. The double hubs and the use of ordinary cubic vertices have precedents in [Claude and Cinna Davis](https://itsdavis.com/solved-conjectures/results/connected-edge-partitions/proof/).

Checked the arXiv version record, the 1985 abstract, the Davis proof, issue and formalization discussion, [P070 through its 537 construction](https://github.com/zycxfyh/math-public/blob/d854f615b5ef99628a795ddd434ff5814672b87c/lean/p070-connected-six/threshold537/README.md), the Q84 problem page, and both published predecessors. Web and OEIS-targeted searches, PALOMAR, Stack Exchange searches including the related CS Theory question and its answers and comments, and GitHub searches across the designated repositories and pull requests yielded no matching packing result or earlier cubic example at 81.

**Limits.** Some repository trees were truncated, some results were sampled and user repository lists were limited to the latest 100. The full 1985 paper, every citation, all packings of the large examples, optimality, and human peer review remain unchecked. No priority claim. No required fixes.
