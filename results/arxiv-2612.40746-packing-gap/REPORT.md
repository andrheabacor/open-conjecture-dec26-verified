# A uniform gap for connected edge packings

For **every integer s ≥ 46 and every integer m ≥ 2(36s)²**, there is a finite simple 3-edge-connected graph with exactly m edges in which every collection of pairwise edge-disjoint connected s-edge subgraphs leaves **at least m/3312 edges uncovered**. The graph can depend on s and m. The pieces can share vertices and the uncovered edges can be scattered arbitrarily.

This is a quantitative strengthening of earlier counterexamples. The bound says how far every packing falls short, even when there is no divisibility obstruction. The examples need not be cubic. The constants are sufficient, with no optimality claim.

## The question and the scope of the answer

Barát, Blázsik, Máčajová and Mazák record the Jünger–Reinelt–Pulleyblank conjecture via Catlin in [*Simple cubic graphs without connected s-partitions*, Conjecture 1.1](https://arxiv.org/html/2612.40746v1#S1).

> Every 3-edge-connected graph has an s-partition for every positive integer s, where the final part is allowed to have between 1 and s edges.

An s-partition covers all edges with connected parts of size s, allowing one shorter last part. A packing only counts full parts and can omit edges. Dropping a short last part from a partition would leave fewer than s edges uncovered. Here m/3312 exceeds s in the stated range, so even that possibility is excluded. This consequence is elementary arithmetic. The Lean headline is the packing inequality.

The original conjecture had already been disproved. No separate published question asking for this packing constant was identified. This result leaves the range below 46 untouched.

## What the proof establishes

* **`D30J1Packing.packing_bound`** applies to the two-hub construction on 2k Petersen fragments for k ≥ 3 and s ≥ 2. Each hub side, including its three spokes, must have fewer than s edges. At each gadget the sizes of its two sides plus three must total strictly less than 2s. Every packing then has at most 35k full pieces.
* **`D30J1Packing.examples`** constructs a finite simple 3-edge-connected graph for every integer s ≥ 46, k ≥ 3 and 0 ≤ r ≤ 2k. Its edge count is (36s − 45)k − r and it has the same packing bound. Consequently the number of omitted edges is at least k(s − 45) − r. This last expression can be nonpositive for small k and large r.
* **`D30J1Packing.packing_gap`** chooses the parameters to achieve every m in the stated range. For any p packed pieces it gives 3312ps ≤ 3311m. Since each piece uses s distinct edges and no edge belongs to two pieces, the number missed is m − ps.

The graph is a Mathlib simple graph on a finite vertex type. Edge connectivity means deleting any set of fewer than three edges preserves reachability. Positive m rules out empty or singleton examples. The empty packing is allowed. No part is required to be a path or an induced subgraph.

## Why the packing argument works

The construction reuses the Petersen fragments, ports, hubs and cut proof from `NightN04b`. Each of the 2k fragments is a Petersen graph minus one vertex. Its nine remaining vertices are replaced by gadgets. Each gadget has two hubs and three ports, with each port joined to both hubs and to a port of another gadget.

The old proof used a divisibility test on all edges inside a closed group of gadgets. That test fails for a packing. For example, with no packed pieces, a single gadget is closed. Its 2s − 4 side edges, even with any of its three incident links added, need not total a multiple of s. Joining copies of a graph without a partition would also allow pieces to cross between copies.

The new step is to count only full pieces and limit the number that a closed group can support.

1. A piece meeting just one gadget's sides places two charges there. A piece meeting several chooses one link it traverses into a hub side at both ends and places one charge at each end. Each piece contributes exactly two, however many links it traverses. Unused edges receive individual colours for bookkeeping and contribute nothing.
2. Two whole pieces cannot both be confined to the same gadget and its incident links, by the size bound. A confined piece blocks at least one port because neither side alone is large enough. Distinct crossing pieces need different active ports. Thus each gadget receives at most four charges, and equality requires exactly two active ports.
3. If a fragment received 36 charges, each of its nine gadgets would have two active ports. The Petersen calculation then gives a nonempty closed set of n gadgets, where n is five or nine. No active link leaves it.
4. Those gadgets would receive 4n charges from at least 2n full pieces. Each of these pieces meets a side there, and connectivity prevents it from reaching a side outside the set. The sides and incident links together contain fewer than 2ns edges, too few for those pieces. This contradiction uses only an upper bound on available edges and works with arbitrary omissions.

Each fragment therefore receives at most 35 charges. Summing gives 2p ≤ 35·2k. The local counting ideas have antecedents in the partition proof. The use of saturation and available capacity in place of divisibility is what permits the stronger conclusion.

For the edge count, each of the 18k gadgets initially has 2s − 4 side edges, and there are 27k external links. Shortening one hub in each of r fragments by one edge gives (36s − 45)k − r edges. Put d = 36s − 45, k = ⌊m/d⌋ + 1 and r = dk − m. This allows r = d on exact multiples. The threshold ensures k ≥ 72s and 1 ≤ r ≤ d ≤ k/2. The missed count is at least k(s − 45) − r ≥ ks/92 ≥ m/3312.

## Prior work and credit

| Source | Relation to this result |
| --- | --- |
| [Jünger, Reinelt and Pulleyblank, 1985](https://doi.org/10.1002/jgt.3190090416) | The abstract gives the short-last-part definition and the positive result for all sizes at edge connectivity four. |
| [Barát, Blázsik, Máčajová and Mazák](https://arxiv.org/abs/2612.40746) | Conjecture 1.1 is the source. Their Theorem 1.2 concerns cubic examples at edge connectivity two. The submission history checked on 30 December 2026 showed v1 only. |
| [Claude and Cinna Davis](https://itsdavis.com/solved-conjectures/results/connected-edge-partitions/proof/) and [Farzan Ahmed Hossain with Claude](https://github.com/1337isnot1337/solved-conjectures/pull/3728) | Earlier disproof for s ≥ 53,868 and its Lean formalization. The double hubs and port-blocking idea come from this work. |
| [P070, uniform construction](https://github.com/zycxfyh/math-public/blob/d854f615b5ef99628a795ddd434ff5814672b87c/lean/p070-connected-six/threshold537/README.md) | Reports cubic counterexamples with 153s edges for every s ≥ 537. It improves on the [earlier 646 range](https://github.com/zycxfyh/math-public/pull/6). |
| `NightN04b` and `PmP04bFix` | Earlier proofs cover general graphs for s ≥ 46, and cubic graphs for nonmultiples of three from 46 and all s ≥ 82. The general theorem in `NightN04b` uses 1611s edges. Neither gives this uniform packing estimate. |

A search of the literature and recent formalizations found no matching quantitative result. This is a bounded search with no priority claim.

## Verification and limits

The file compiled without warnings under Lean 4.37.0-rc1 and Mathlib. The three statements above use only `propext`, `Classical.choice` and `Quot.sound`. A separate kernel replay and a restatement in terms of the omitted count succeeded. For reproduction in a compatible Mathlib project, run `lake env lean D30J1Packing.lean` with the standalone source in the project root.

Independent tests rebuilt examples, checked cuts and enumerated the fragment obstruction. For k = 3, r = 0 and s = 46, an explicit packing uses 105 pieces and misses exactly three of 4,833 edges, attaining the bound on the number of pieces for this example. At s = 45 the analogous graph admits 105 pieces covering all 4,725 edges. This control concerns that example alone. The general upper bound rests on the Lean proof. No exhaustive search over all large graph packings, independent human review or verification of the best possible constants is claimed.

Source SHA-256 `19a41cc1b980e3ba30da3ee25c4a71f7d71d2e624654a44cf7455fa5993c1575`.
