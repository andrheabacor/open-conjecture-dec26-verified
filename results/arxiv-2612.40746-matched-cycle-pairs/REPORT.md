# Connected edge partitions from matched pairs of cycles

**Partial result.** The criterion below applies uniformly to all integers $s\ge3$. Its contribution is a larger sufficient class. It settles no new size for all 3-edge-connected cubic graphs.

## Question and conventions

[Barát, Blázsik, Máčajová and Mazák, Conjecture 1.1](https://arxiv.org/html/2612.40746v1#S1), crediting Jünger, Reinelt and Pulleyblank via Catlin, state the conjecture as follows.

> Every 3-edge-connected graph has an s-partition for every positive integer s, where the final part is allowed to have between 1 and s edges.

The [1985 paper](https://doi.org/10.1002/jgt.3190090416) allows this remainder. The 2026 paper uses exact divisibility for its own examples. A partition here covers every edge exactly once by connected subgraphs. Vertices may be shared. Every part has $s$ edges except that the last may have any size from 1 to $s$. The empty edge set permits the empty list. When $s$ divides the total size, counting forces every part to have size $s$.

## Theorem

**`J5Bundles.cubic_paired_bundles`.** Let $s\ge3$ be an integer and $G$ a finite simple cubic graph with a specified perfect matching $M$. Group the cycles of $G-M$ into singles and disjoint pairs. The two cycles in each pair must be joined by an edge of $M$. For every division of the groups into two nonempty sides, require at least one of the following.

* At least $3s-3$ edges cross the division.
* Two groups on opposite sides are joined by at least $s-1$ matching edges.

Then $G$ has an $s$-partition. There is no separate assumption of 3-edge-connectivity, no condition on a cut that splits a group and no requirement that a group already have an edge partition. With just one group there is no division to test.

In Lean, adjacency to the image of a vertex under an involution specifies the matching, since the graph has no loops. `rest` deletes just those edges. Each label in `CycleBlocks` names exactly one component of the remainder or exactly the two distinct components at the ends of a matching edge. The remainder is 2-regular, so these components are cycles. Each label occurs, and a cycle cannot be split across labels. The boundary `bd` counts undirected edges once. In the second alternative only the endpoints on the first side are counted, so each matching edge between the specified groups counts once. `HasSPartition` and `IsSPartition` use actual subgraphs and their edge sets, with precisely the convention above.

## Proof

Contract each group to one vertex. Keep all edges between groups with multiplicity, and set the internal edges aside. For each group $i$, let $a_i$ count its cycle edges and all its internal matching edges. Giving a crossing edge to its tail in an orientation makes the assigned size $a_i+d^+(i)$. Prescribe outdegree $-a_i\pmod s$ at every group except one. Choose the remaining residue so the sum is the number of crossing edges modulo $s$. The empty graph is immediate.

For every link of multiplicity $m\ge s-1$, add $3s$ parallel edges. The sum condition is unchanged modulo $s$, and every nontrivial cut now has size at least $3s-3$. Apply the prescribed-outdegree theorem of Lovász, Thomassen, Wu and Zhang in the all-moduli form used by [Hasanvand](https://arxiv.org/abs/1702.07039). If an enlarged link has $g$ edges in one chosen direction, keep $g\bmod s$ that way and put the remaining $m-(g\bmod s)$ original edges the other way. Both residues are unchanged. This reduction is elementary.

Within a group, the cycle or the two cycles plus one joining matching edge admit a spanning Euler trail. In the paired case the endpoints of the joining edge are the only odd vertices. Insert each other assigned edge at a visit to one of its endpoints in the group. Consecutive edges still meet, even though the resulting list need not itself be a trail. The Lean proof starts the cyclic lists at the connector endpoints and places the owning cycle first, ending that list with the connector. Cut the resulting lists every $s$ edges. All blocks are connected, all edges occur once, and only the designated group may leave a short block. Put it last.

The orientation and single-cycle list arguments are adapted from the earlier `PmD6` result. Equivalently, contract components of the links of multiplicity at least $s-1$. The remaining quotient has the large-cut property or just one vertex. A spanning tree of such links in each component lets one fix the prescribed residues from leaves to root, since one link can realize every residue. This explains why the bundle step alone is routine. The paired groups permit a single residue constraint across two cycles.

## Why both changes matter

Here is a separating family, proved on paper and tested on finite instances. The family is separate from the Lean theorem. It combines the cycle ring construction with a Petersen substitution.

Fix $s\ge5$, $r=s-1$ and $t\ge5$. Arrange $t$ disjoint cycles of length $2r$ in a ring. At each cycle use $r$ vertices for matching links to the preceding cycle and the other $r$ for links to the next cycle, matching the designated vertices bijectively on each link. Replace one vertex on each cycle by a fresh copy of the Petersen graph minus a vertex. In the usual drawing delete an outer vertex, attach its two outer neighbours to the two former cycle neighbours, and attach the free inner vertex to the former matching link. The $t$ replacements together create a simple cubic graph on $t(2s+6)$ vertices.

The initial ring is 3-edge-connected. A cut of size at most two cannot separate whole cycles, since that would cost at least $2r$ edges. If it splits a cycle, it splits exactly one and uses no matching edge. All other cycles lie on one side and their matching edges force all vertices of the split cycle onto that side too. The Petersen graph is also 3-edge-connected. For example, the smaller shore has at most five vertices. An acyclic shore of $u$ vertices has at least $3u-2(u-1)=u+2$ edges leaving, and a cyclic one must be a chordless pentagon by girth five. Substituting one cubic 3-edge-connected graph minus a vertex into another preserves 3-edge-connectivity. Indeed, when a cut splits both remaining pieces, a piece with $x$ internal crossing edges and $y$ ports on one side satisfies $x+y\ge3$ and $x+3-y\ge3$ by restoring the removed vertex on either side. Thus each piece contributes at least two crossings. If a piece is unsplit, contract it and use the original cut bound. This substitution argument also appears in the [Davis counterexample proof, Lemma 1](https://itsdavis.com/solved-conjectures/results/connected-edge-partitions/proof/).

Use the ring links and the four surviving spokes in each fragment as the matching. The old cycle now runs through a four-vertex path, and the inner pentagon is a second cycle. Pair these two cycles. Every nontrivial group cut crosses an entire link of multiplicity $r=s-1$, while a single group has boundary $2s-2<3s-3$.

* **Earlier cut tests.** Each fragment has three edges leaving, cycles on both sides, and 12 internal edges. At size five it is a hard shore since $12\equiv2\pmod5$. There are at least five disjoint such shores. This excludes the previous cyclic-cut, singleton-3-cut and no-five-hard-shores guarantees.
* **Allow every possible matching.** In any complementary 2-factor, either zero or two edges cross each fragment boundary. With zero, the nine vertices form one cycle by girth five. With two, restore the deleted vertex on these two edges. This yields a Petersen 2-factor, necessarily two pentagons, so one pentagon lies wholly inside the fragment. For completeness, a Petersen perfect matching uses an odd number of spokes. Three would leave the same pair of indices adjacent on the outer pentagon and the inner star, which is impossible. Five leaves the two pentagons, and with one spoke the remaining two four-vertex paths force the matching, again leaving two pentagons by rotation. Thus every fragment supplies a distinct cycle with boundary at most five.
* **Singles alone fail for every $s\ge7$.** Isolate one supplied cycle. Its boundary has at most five edges, below both thresholds. Even the earlier per-cycle divisibility argument cannot work for $s\ge16$, since a supplied cycle can own at most the 12 internal plus three incident external edges of its fragment. More than one cycle would need the single remainder exception.
* **Pairs with only the large-cut test fail for every $s\ge8$.** Two supplied cycles in one group have combined boundary at most ten, and a supplied cycle alone has boundary at most five. There are at least five supplied cycles, so the single-group exception is impossible. Each supplied cycle would therefore need its own distinct partner from outside the supplied set. Each such pair has at least one internal matching edge, so its boundary is at most its vertex count minus two. Reaching $3s-3$ requires at least $3s-1$ vertices per pair. The $t$ pairs would need more than the available $t(2s+6)$ vertices when $s\ge8$.

These exclusions concern specific sufficient conditions. They do not exclude unrelated partition arguments. In particular, the old cyclic-cut theorem is extended because its matching already gives qualifying single groups whenever all cyclic cuts have size at least $3s-3$.

## Prior art and scope

| Comparison | Implication |
|---|---|
| [Jünger, Reinelt and Pulleyblank](https://doi.org/10.1002/jgt.3190090416) and [Barát et al.](https://arxiv.org/abs/2612.40746) | Known positive cases include all sizes for 4-edge-connected graphs and sizes up to four for 3-edge-connected graphs. Only v1 was listed on the arXiv record when checked. |
| Earlier size-five and size-six results | The family evades the stated size-five tests. The unconditional cubic size-six theorem under 3-edge-connectivity already covers that size on this family. It gives no other size by itself. |
| [Large counterexamples](https://github.com/1337isnot1337/solved-conjectures/issues/3561) and the subsequent smaller counterexamples, including size 81 | These are existence results for failures. They do not imply a positive result under the present structural hypotheses. |
| [Modulo orientations](https://arxiv.org/abs/1702.07039), [contraction methods](https://doi.org/10.1016/j.disc.2022.112877) and [dominating trails](https://www.cambridge.org/core/journals/canadian-mathematical-bulletin/article/on-spanning-and-dominating-circuits-in-graphs/D18CCB6ECC399A78217A5A49F62193AF) | The tools are established. The contribution is the sufficient criterion combining them and the formal proof. |
| Targeted searches | Web, GitHub issue and pull-request searches, repository trees, PALOMAR, Stack Exchange API and an OEIS-targeted web query did not identify the same combined criterion. Some repository trees were truncated, user listings sampled and one repository empty. No priority claim. |

## Reproduction and limits

The checked source is `J5Bundles.lean`, SHA-256 `a35d46b4ef24ae6cb72ac6dd7426116e4d716792353f5124dcd1838e03dfdb6b`. Using Lean 4.37.0-rc1 with Mathlib, compile with `lake env lean -o J5Bundles.olean J5Bundles.lean` from the directory containing the module. Put that directory first on the Lean import path in the Lake environment and run `leanchecker -v J5Bundles`. The clean independent compile and replay both exited successfully. The printed dependencies are exactly `propext`, `Classical.choice` and `Quot.sound`. No forbidden proof devices or option changes were found. Hashes before and after matched.

Run `python -B check.py` with NetworkX and assertions enabled. The independent tests compare explicit group cuts with contraction and a minimum-cut algorithm. They search actual assignments by dynamic programming and produce partitions using Euler trails. They check the five-group family at sizes 5, 7, 8, 9, 11 and 16, a mixed case requiring both cut alternatives, all local 2-factor states of the Petersen fragment and controls including a fragment where a spanning path is possible. Negative controls reject malformed groupings, missing or disconnected parts, an undersized bundle and two disconnected copies of the complete graph on four vertices at size five.

The tests are finite. There was no exhaustive search of cubic graphs, complete literature or citation review, examination of the entire 1985 paper, independent re-verification of the earlier theorems, or claim of human peer review.
