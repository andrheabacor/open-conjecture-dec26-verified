# Minimum remoteness with three or four segments longer than the shortest

**Theorem.** Let D be a multiset of positive integer segment lengths with minimum h. Suppose exactly three or exactly four entries exceed h, counted with multiplicity. For every finite tree of segment sequence D having at least three branch vertices, there exists one with the same sequence and at most two branch vertices of strictly smaller remoteness. Thus every minimiser has at most two branch vertices. There is no constraint on maximum degree.

[Jandhyala, Remark 3.5](https://github.com/jvvk/mathematics/blob/6aff56ea23df4d76b20e2dc6cb994f557c0b9a2e/remoteness-three-branch-trees/paper/remoteness.tex#L298-L303) asks “whether it can fail when only three, four or five segments are longer than the shortest”. Here “it” refers to [Allie, Du Preez, Hefty and Mafunda, Conjecture 4.4](https://arxiv.org/html/2611.27685v1#S4). The theorem answers the three and four cases. The separate question about the number of all segments concerns a different parameter.

## Proof for ordinary trees and relation to the formal statements

1. Suppress every maximal path with degree-two interior and endpoints of degree other than two to a single edge of weight its length. This preserves the leaves and branch vertices (degree at least three). Conversely, expand each weight w to w unit edges with fresh degree-two internal vertices. Our constructed skeletons have no vertex of degree two, so expansion recovers exactly their prescribed segments. The branch vertices of a nonstar skeleton with several branch vertices induce a tree, since a leaf cannot lie inside a path. For at least three branch vertices there are at least two edges between branch vertices.

2. Write N = sum of the weights, Q = sum of w(w+1)/2 and f(a) = a(N−a). Remoteness is maximum transmission (sum of distances) divided by N, since the expanded tree has N+1 vertices. At any nonleaf, one neighbouring component after deletion has size s ≤ N/2. A unit step into it increases transmission by N+1−2s > 0. Root at a leaf. Assign to each segment the w vertices after its near endpoint, partitioning the remaining vertices. At near-end distance d these contribute wd + w(w+1)/2. Exchanging the order in the sum of wd gives the reduced cost F = transmission − Q. Each edge contributes w times the total edge weight strictly beyond it from the leaf. This uses [Jandhyala, §2](https://github.com/jvvk/mathematics/blob/6aff56ea23df4d76b20e2dc6cb994f557c0b9a2e/remoteness-three-branch-trees/paper/remoteness.tex#L114-L173).

3. Choose a longest edge of weight L. For two distinct entries x ≥ y, f(x)−f(y) = (x−y)(N−x−y) ≥ 0. Hence the star has maximum F equal to f(L). If the chosen edge is pendant, the cost at its tip is f(L) plus the nonnegative other charges, one strictly positive because an internal edge has positive weight beyond it. This strict sum inequality is D30X9.pendant_longest. The star wins.

4. Otherwise delete the connector L, rooting each side at its endpoint. Both sides contain at least two edges by the degree condition. On each side mark a largest edge a, preferring a pendant one if available, and take a leaf below it. Sort the remaining edges by weight. The first has weight b. In the three-long case all subsequent edges have weight h. In the four-long case record the next weight as extra only if it exceeds h, using zero for absence. The remaining k entries have weight h. This gives exactly the labels, order, optional entry and mass M of each Side. Globally there are at most two or three long edges left respectively. Thus in the three case a > h forces the opposite b = h, and in the four case at least one b = h, giving the respective few conditions. Also N = L + M₁ + M₂ and 0 < h < L.

5. For any oriented edge of weight w let d be the sum of the weights strictly below it. Its charge from the opposite side is wd. Its charge from this side's selected leaf is w(N−w−d) if on the path to that leaf, wd otherwise. In particular the mark has the first orientation at its own leaf. Its d lies between zero and M−a, as required by far. Every remaining edge has h ≤ w ≤ L, 0 ≤ d and w+d ≤ N. If the mark is internal, it has a > h because an all-h side has a pendant maximum. The path contains a different terminal edge with d = 0. Use actual flags and masses here. This verifies the second alternative of Valid.path.

6. **Necessary correction for a pendant mark.** A pendant maximum need not be incident with the root. The unmodified path flags can violate the first alternative of Valid.path, while the second has no other terminal edge on the path. For each strict ancestor of a pendant mark replace d by min(d, N−w−d) and set its flag to false. Leave every other entry unchanged. Both of its recorded charges are now the smaller of the two actual charges. This preserves all bounds and labels, and every remaining flag is now false, as required since the mark has d = 0. Each modified edge is internal and retains a positive recorded mass because its descendant side contains the mark and its other side contains L. All unmodified internal edges also have positive descendant mass. There is at least one internal edge besides L, so the sum of the two away values is strictly positive.

7. Thus both tables are valid, even for nested pendant maxima and ties. At leaf i the recorded value is hereᵢ + L Mⱼ + awayⱼ for the other side j. It is **at most** that leaf's F, by the preceding construction. Consequently the maximum C of the two recorded values is at most the original maximum F. The proof only needs this direction.

8. Apply D30X9.strict_replacement (from D30X9.three_long) or D30X9Four.four_long. They give either f(L) < C or one of the arm redistributions below with both displayed side costs strictly below C. For a double star with connector L and two groups of arms, the cost at the tip of arm x is f(x) + L times the opposite arm mass. The earlier pairwise f comparison makes the largest arm on each side attain its side maximum.
   
   - For three, keep the two largest arms on each side and distribute the remaining h arms according to the returned natural counts i,j, whose sum is the original total k₁+k₂.
   - For four, Better allows the star, the original side lists flattened into pendant arms, or Shift in either direction. Shift transfers an integral number between zero and the donor's k of its extra h arms, leaving at least its two leading arms. The maxima are unchanged as arm lengths.
   - Group, in either direction, requires b = h on the sending side, hence extra = 0. Keep r of its k+1 short arms there, with 2 ≤ r ≤ k+1. Put its marked arm and the remaining short arms with all the other side's arms. The largest lengths are h and max(a₁,a₂), with masses rh and N−L−rh. These give precisely the two Group inequalities.

   In every case the multiset is preserved and each connector endpoint has at least two arms besides the connector. Expand the resulting star or double star. Its maximum F is strictly below C, so its remoteness is strictly smaller. This completes the proof.

Lean certifies the integer inequalities and the indicated existence statements on relaxed records. It does not formalise ordinary graphs, suppression, distance identities, maximisation at leaves, the lower-bound conversion, the construction of expanded competitors, or a theorem on all graph minimisers. The two sets of definitions are separate. The pendant inequality is used from the three-long file for either case.

## What the arithmetic proves

For clarity, the inequalities also have a direct derivation. Let a,b now denote the largest lengths on the two sides, and let A = f(a)+LM₂ and B = f(b)+LM₁. If both are below C, flatten in place. Otherwise assume A ≥ C, exchanging sides if necessary. The mark a cannot be pendant, since then its recorded leaf value equals A plus the positive sum of both away values. Thus a > h. Summing both recorded values counts each mark in both orientations and counts the additional terminal edge below a in both orientations. All other contributions are nonnegative. Hence

    A + B + f(h) ≤ 2C,      f(h) > Lh.

When side two has second length h, transfer its surplus shortest arms one by one to side one. Each step lowers A by Lh and raises B by Lh. At the first strict crossing below C the second cost is below C as well, by the displayed inequality at the previous step. If no crossing occurs before two arms remain, a hypothetical additional step still gives second cost below C. That cost is f(b)+L(N−L−b) = f(L)+b(N−L−b) > f(L), so take the star. This covers the three case.

Otherwise side one has only a above h. Put a with side two and retain r of the original k+1 shortest arms on side one. The costs are U(r)=f(h)+L(N−L−rh) and V(r)=f(max(a,b))+Lrh. At r=k+1 the recorded first leaf costs at least f(h)+a(L+M₂)+LM₂, strictly above U(k+1), since the descendants of a have mass at most M₁−a. Also U+V+Lh < 2C because the omitted one of f(a), f(b) exceeds Lh. At the first r ≥ 1 with U(r) < C, either r=1 and f(L) < U(1), or r ≥ 2 and V(r) < C by the same crossing argument. This proves the grouping alternative.

## Prior work and sharpness

[Jandhyala, Theorem 1.3 and §4](https://github.com/jvvk/mathematics/blob/6aff56ea23df4d76b20e2dc6cb994f557c0b9a2e/remoteness-three-branch-trees/paper/remoteness.tex#L82-L91) treats (L,p,h,…,h) with at least one copy of h and L ≥ p ≥ h ≥ 1. This includes fewer than two long segments when there are at least three entries. A one-segment path already has no branch vertices. Jandhyala supplies the transmission identity and a paired-leaf rounding argument. The new comparison works on arbitrary sides, including the case where the opposite side has two long arms and grouping is needed.

[Levinstein](https://aixiv.online/abs/2611.02875) already gives five-long counterexamples. The example D = (336,193,27,10,10,1,1,1) appears in [study8677, §4](https://github.com/study8677/obscure-conjectures/blob/main/remoteness-minimizing-segment-trees/DISPROOF.md) and [FlareZ123/sniper](https://github.com/FlareZ123/sniper/blob/HEAD/problems/segment-sequence-minimum-remoteness/im-results/smaller-witnesses-agent3.md). Put 336 and 193 in that order on the spine, with pendant groups (10,10), (27), (1,1,1). Its maximum transmission is 157045. The best with at most two branch vertices has 157046. Thus five is the least possible number of entries above the minimum for which a third branch vertex can be forced. The five-long example and the separate minimum total segment count are prior work.

| Search | Outcome |
|---|---|
| Original arXiv record and §4, Jandhyala's source, history, repository issues and comments, indexed preprints | The arXiv record showed v1. The follow-up source matched the pinned version. No later treatment of these two cases found. |
| Global GitHub code, issues and pull requests, exact identifier, wording and four-long phrases | Found disproofs, [bounded computer checks](https://github.com/Kaistarrr/arxiv-conjecture-checks/pull/1), and mutation testing of a pruning lemma. The latter does not prove either case. |
| Sniper problems tree and issues, formal-conjectures paths, issues and PRs | Sniper gives the eight-segment threshold. The formal-conjectures remoteness hits concern an eigenvalue problem. |
| Same-day repository path lists for alvinhhh, meta1529-dev, anaxia-research, lefttosolve2, blakestone-x, 1337isnot1337, Matthew-Eucaristo, rainwangphy, google-deepmind and dsj1984, plus lean4human and Ranbaixin account listings | No matching result located. Some listings are truncated, notably lefttosolve2 and blakestone-x. Path searches can miss proofs with unrelated names. |
| PALOMAR, indexed web and OEIS searches | No answer found for three or four. No sequence identification is used in the proof. |

These are nontrivial restricted answers. No global priority claim follows from the search.

## Verification and limits

Both Lean modules were compiled afresh with Lean 4.37.0-rc1 and independently replayed with leanchecker. All four printed theorems use only propext, Classical.choice, and Quot.sound. There were no warnings, forbidden constructs or option overrides. The source and object digests remained unchanged.

| Module | SHA-256 of source |
|---|---|
| Dec26Conjectures.D30X9 | 90c8803a6b29ebe15e165b0fc3a44eba29b316ff957df8be8ae236cb697260f8 |
| Four | c1ec00446918f684639bf84fd8c32818957abe709ac928156d681a871fe460fe |

The independent Python check expands segments to unit edges, computes transmissions by breadth-first search and checks them with the subtree-size reroot identity. It enumerates every placement of 2,3,4 or 2,3,4,5 among seven edges of the three-branch skeleton with all other lengths one. It also samples longer spines, ties and nonunit minima, and tests targeted transfers and grouping. It checks raw scores against actual distances, repaired scores as lower bounds, all path constraints, and a winning expanded competitor. It tests every connector choice and admissible split for the controls. Values are maximum transmissions before normalisation.

| Spine | Pendant groups from left to right | Best at most two branches | Given three branches |
|---|---|---:|---:|
| 5,1 | (3,1), (1), (4,1) | 90 | 114 |
| 5,1 | (3,1), (2), (4,1) | 97 | 124 |
| 336,193 | (10,10), (27), (1,1,1) | 157046 | 157045 |

The first two controls also refute the uncorrected path assertion. After cutting 5, the unique side maximum 4 is pendant below the internal unit edge. That unit edge has a true flag and positive descendant mass. Neither disjunct of Valid.path holds until the correction in step 6. The last control tests the boundary at five long entries.

To reproduce the formal checks, compile each source with Lean under the stated toolchain and Mathlib, specifying the corresponding module root and a fresh output directory with matching module layout. Prepend that directory to LEAN_PATH and run leanchecker -v on each module in the table. Run the independent test with Python 3 and assertions enabled. The tests are finite. There is no graph-level Lean proof, independent replay of the literature's Lean developments, exhaustive worldwide priority search, or claim of external peer review.