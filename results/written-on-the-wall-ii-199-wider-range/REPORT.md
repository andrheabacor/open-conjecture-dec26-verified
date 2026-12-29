# Written on the Wall II, Conjecture 199 for 8n ≤ 19κ + 16

**Partial result.** Let G be a finite simple connected graph with n > 1 vertices. Write κ for its vertex connectivity and t for the maximum number of vertices in an induced tree. If t ≤ κ + 2 and **8n ≤ 19κ + 16**, then G has a Hamiltonian path. Equivalently, every counterexample to Conjecture 199 satisfies **8n ≥ 19κ + 17**. Neither the unrestricted conjecture nor optimality of the coefficient is established.

## The question and the improvement

[DeLaViña, Written on the Wall II, Conjecture 199, p. 118](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/files/wowiiaii.pdf#page=118) asks

> If G is a simple connected graph with n > 1 such that tree(G) - 2 ≤ κ(G), then G has a Hamiltonian path.

The catalogue lists the question as open. Its entry gives the date 12 January 2006. The [Formal Conjectures statement](https://github.com/google-deepmind/formal-conjectures/blob/da446a3765f9750a958671ba4df4a0f2499ae8a2/FormalConjectures/WrittenOnTheWallII/GraphConjecture199.lean) uses the same conventions, including κ(Kₙ) = n − 1 via its connectivity definition. A Hamiltonian path visits every vertex exactly once. The adjacent counterexample entry concerns Conjecture 200.

The earlier published theorem `PmM8.conjecture199_of_four_mul_card_le` imposed 4n ≤ 9κ + 8. The new real ceiling rises by κ/8, with integer ceilings obtained by rounding down. At κ = 16, for example, the bound increases from 38 to 40 vertices. The proof builds on PmM8's path repair, assembly, Chvátal–Erdős argument and definitions. It changes the selection of two-leaf stars and the matching of low paths to high paths. The proof and formalization are AI-assisted. The graph parameters follow the Formal Conjectures authors' definitions.

## What the Lean theorems say

All statements concern finite simple graphs. The names below are in namespace `D30W1`. A k-connected graph here has k < n and stays connected after deleting any set of fewer than k vertices. Write α for the independence number.

| Theorem | Meaning |
|---|---|
| `conjecture199_of_eight_mul_card_le` | For connected G with n > 1, t ≤ κ + 2 and 8n ≤ 19κ + 16 imply a Hamiltonian path. |
| `counterexample_card_lower_bound` | For connected G with n > 1 and t ≤ κ + 2, absence of a Hamiltonian path implies 8n ≥ 19κ + 17. |
| `hamiltonianPath_of_star_free` | For k ≥ 1, k-connectivity, 8n ≤ 19k + 16 and at most k + 1 independent neighbours at each vertex imply a Hamiltonian path. |
| `dense_list` | For k ≥ 1, minimum degree at least k, 8n ≤ 19k + 16, the same neighbourhood condition and a maximum independent set of size α ≥ k + 2 give a spanning list with no repetitions and adjacent consecutive entries. |
| `hamiltonianPath_of_indep` | The known Chvátal–Erdős path criterion. For a natural number k, k-connectivity and α ≤ k + 1 suffice. |

The two middle constructions with order restrictions use a natural number e with n ≤ 2k + 2 + e and 8e ≤ 3k. These inequalities imply the stated bound. Conversely take e = max(0, n − 2k − 2). The tree hypothesis uses natural subtraction, which gives exactly t ≤ κ + 2. An independent neighbourhood subset of size s induces a star of order s + 1 with its centre. Thus the tree hypothesis supplies the neighbourhood bound for k = κ.

## Proof outline

Take a maximum independent set I. When α ≤ k + 1, the proof uses the known path criterion by adjoining a universal vertex and then removing it from a spanning cyclic order. The auxiliary cyclic-list convention allows a single edge for two vertices.

Otherwise write |V ∖ I| = k + μ. Then 8μ ≤ 3k. Each member of I misses at most μ vertices outside I. Partition the complement into L, the vertices with at most μ + 1 neighbours in I, and M, the rest. Write ℓ = |L| and m = |M|. Counting edges incident to I yields

    αk ≤ ℓ(μ + 1) + m(k + 1),     5(ℓ + 1) ≤ 8μ.

The construction needs x = max(0, α − m − 1) two-leaf stars. The centres lie in L and the leaves in I. These sets are disjoint in this application. All centres are distinct and all leaves are distinct.

* If x = j + 1 and 2ℓ ≤ k, more than jk + ℓ edges run between L and I. Some centre has at least 2j + 2 neighbours in I. Set it aside, select j stars recursively, then choose two of its still unused neighbours.
* If x = j + 1 and 2ℓ > k, each member of I sees at least ℓ − μ vertices in L. The numerical lemma `large_low` gives jμ + ℓ < (α − 2j)(ℓ − μ). After j choices the remaining leaves therefore send more edges to L than could be received if each unused centre saw at most one remaining leaf.

Cover the unused low vertices by as few disjoint paths as possible. Their starts are independent, so maximal cardinality of I gives Hall's condition for matching those starts into I. No low path can end next to another low path's start, since the paths would concatenate. This saves enough neighbours to match the low ends to distinct starts of a cover of M by min(α,m) paths. The high paths may have several vertices.

The assembly uses lists whose consecutive entries are adjacent or temporarily bridge I and M. An adjacency chain by itself may repeat vertices. The multiset partition accounts for every vertex exactly once. Segment reversals then remove the temporary gaps while preserving that property. The final conversion gives Mathlib's Hamiltonian walk predicate.

## Independent checks

Two implementations agreed on all 995 connected graphs of orders 2 through 7 in the NetworkX graph atlas. One examined induced subsets, vertex deletion and a memoized path search. The other grew trees one leaf at a time, used connectivity and clique routines, and searched vertex permutations. All 197 graphs satisfying the restricted conjecture and all 208 meeting the star criterion with k = κ had a spanning path. Among the 995 graphs, 144 had no spanning path. For 1 ≤ k ≤ 6 the positive controls K(k,k+1) admit a path and the negative controls K(k,k+2) violate the tree bound and have no path. These small tests alone do not establish a strict extension.

Three examples attaining 8n = 19κ + 16 lie beyond the old ceiling. Explicit paths passed, and damaged paths failed.

| n | κ | t | α | Check |
|---:|---:|---:|---:|---|
| 21 | 8 | 10 | 10 | The small-L case, with ℓ = 3 and x = 1. All induced vertex subsets were checked. |
| 40 | 16 | 18 | 20 | A graph with a triangle and an induced pair of disjoint edges. No nonedge reaches the path closure threshold. |
| 59 | 24 | 26 | 26 | A split graph in the large-L case, with ℓ = 13 and x = 5. This tests the construction parameters. Split graphs were already known. |

**The 21-vertex check.** Use an independent set numbered 0 through 9, a three-vertex clique and eight further independent vertices h₀ through h₇. Join the clique to all eight and to 0 through 3. Join hⱼ to every vertex of the first set except j mod 3. Two different tree searches give t = 10. A path, numbering the clique 10 through 12 and hⱼ as 13 + j, is

    0, 14, 4, 15, 5, 17, 6, 18, 7, 20, 8, 13, 9, 16, 1, 10, 2, 11, 3, 12, 19.

**The 40-vertex check.** Use two sets of 20, each divided into five corresponding blocks of four. Add all cross edges except those within corresponding blocks. Add a single edge on the right between vertices in blocks 0 and 1. Fewer than 16 deletions leave at least 13 vertices on one side. Every two survivors on the other side have a common neighbour there, and every survivor has a cross neighbour. A left vertex has degree 16, so κ = 16. A perfect cross matching and the independent left side give α = 20.

In an induced tree with at least two vertices per side, a pair on either side has at most one common neighbour in the tree. The pair misses at most eight vertices in total on the other side, bounding each side by nine. With at most one vertex on one side, at most 16 cross edges and one internal edge can occur. A left vertex in block 0, its 16 neighbours and the extra right endpoint in block 0 attain order 18. Number each side modulo 20 in block order. Alternating left i and right i + 5 for i = 0 through 19 gives a spanning path.

**The 59-vertex check.** Use 26 independent vertices labelled modulo 26 and a clique of 33. For j = 0 through 12 join low vertex j to the ten consecutive labels starting at 2j. For j = 0 through 19 join high vertex j to every label except j. The minimum independent-side degree is 24. Fewer deletions leave the clique connected and each surviving independent vertex attached. Each clique vertex sees at least one independent vertex, giving α = 26. An induced tree uses at most two clique vertices. With one it has at most 26 vertices, attained at a high vertex. With two, only exclusive neighbours are available as leaves. Checking the symmetric differences gives the same upper bound. A matching between successive independent-vertex gaps and distinct common clique neighbours supplies a path, extended through the unused clique vertices.

## Position relative to earlier work

| Source checked on 30 December 2026 | Scope relevant to the comparison |
|---|---|
| [Formal Conjectures PR 8949](https://github.com/google-deepmind/formal-conjectures/pull/8949), [PR 8593](https://github.com/google-deepmind/formal-conjectures/pull/8593), [issue 8744 and comments](https://github.com/google-deepmind/formal-conjectures/issues/8744), [PALOMAR](https://data.palomar-registry.org/api/v1/results?q=GraphConjecture199) | Wilms's κ ≤ 1 result, finite checks and restricted classes. |
| [Torcivia, including the connectivity-three follow-up](https://github.com/davidtorcivia/conjecture-199), [TulaltinKerman](https://github.com/TulaltinKerman/wowii-199-kappa3-lean), [Sniper](https://github.com/FlareZ123/sniper/tree/HEAD/problems/wowii-199-induced-tree-traceability), [further structural results](https://github.com/n1ghtr1der365/wowii-199) | Small connectivities, graph classes and structural restrictions including the component-count bound. Controlling component counts alone does not supply the general spanning path construction. |
| [Split graphs](https://github.com/jakobschw17/wowii-199-split), [Ye on 2K₂-free graphs](https://hexagonmath.org/2612.08362v1) | The 40-vertex example contains an induced 2K₂ and a triangle, so neither these classes nor the triangle-free case cover the entire new range. |
| [Connectivity restrictions](https://github.com/twinkevangelism/erdos-research/blob/HEAD/counterexamples/BOUNDARY.md), [Svyable's cut bound](https://github.com/Svyable/unsolved-math-lab/blob/HEAD/wow199/LINEAR-CUT-BARRIER.md) | The former proposes n ≥ 2κ + 5 for counterexamples with κ ≥ 5. The latter gives n ≥ 2⌊(7κ + 2)/3⌋ + 4 only when some S leaves at least the size of S plus 2 components. |
| [Open Math Agents on closure](https://github.com/lefttosolve2/open-math-agents/pull/379207), [degree-sum condition](https://arxiv.org/abs/1804.01258) | On the 40-vertex example every nonedge has degree sum below 39 and α > κ + 1. Adding a universal vertex gives order 41, connectivity 17 and independence number 20. For 1 ≤ j ≤ 17, the minimum degree sum over j + 1 independent vertices is 17(j + 1), short of 41 + 17 + 19(j − 2) by 3 + 2j. |
| [Chen–Schelp](https://onlinelibrary.wiley.com/doi/abs/10.1002/jgt.3190200406), [survey including Markus](https://home.zcu.cz/~ryjacek/publications/files/027.pdf#page=13), [Chen et al.](https://www.sciencedirect.com/science/article/pii/S0096300323000115) | Related Hamiltonicity and bounded-leaf spanning tree conditions for graphs excluding induced stars. No direct implication was identified in the material available. |

The evidence supports a substantive but incremental extension of the earlier bound. No matching general result was found in the sources checked. The search cannot certify priority. Third-party proofs were not independently audited. Full texts of the original Chen–Schelp and Markus papers were not checked.

## Verification and scope

Lean v4.37.0-rc1 with Mathlib revision `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`. The standalone source compiled without warnings and its fresh module replayed with leanchecker. All five printed axiom sets were exactly `[propext, Classical.choice, Quot.sound]`. The two definitions were checked by reflexivity against the cited Formal Conjectures revision. Removing the order restriction caused the expected type mismatch. Finite checks supplement the formal proof. No second kernel or full Mathlib rebuild was used.

To reproduce the formal check, use the pinned toolchain and Mathlib, compile the module `Dec26Conjectures.D30W1` to a fresh output directory and put that directory first on the Lean search path. Run `leanchecker -v Dec26Conjectures.D30W1`. Check the five axiom lists and the source digest against the corresponding revision.

First submission, not published here, SHA-256  
`8f577b02d0f8df623c5dd0aef56542b9b0e4cd10e9fc94c4f2c06bcfc020c81a`

Published file: recompiled and replayed revision with clarified helper comments, SHA-256  
`5ee5b6ff5f55c9bfe9ee115c57431d537073f4b321c0ee2330bc1a9b0e00f734`

The two revisions have identical definitions, theorem statements and proofs. In particular, the auxiliary chain conditions permit repeated entries until a separate condition rules them out. The star selection uses separate centre and leaf roles, which are disjoint vertex sets in the main application.