# Two locally irregular colours for treelike snarks

**Partial result for Conjecture 2.** Every treelike snark of Abreu, Kaiser, Labbate and Mazzuoccolo has locally irregular chromatic index exactly two. The proof works with a finite connected bipartite core in place of the internal tree and allows two unrelated permutations of the fragments. The general conjecture is unresolved by this result.

## The question and the family

Fábio Botler and Wanderson Lomenha, [*Locally irregular coloring of some cubic graphs*, Conjecture 2](https://arxiv.org/html/2612.37965v1#Thmconjecture2), ask whether the following holds.

> If $G$ is a snark with girth at least $4$, then $\chi'_{irr}(G)=2$.

They use cubic, bridgeless and without a proper three-edge-colouring as the snark conditions. We address a connected family. Each colour must give a subgraph in which the two ends of each of its edges have different degrees in that colour. The index is the smallest number of colours that works. Adjacent edges may have the same colour.

[Abreu et al., *Treelike Snarks*, §3 and Proposition 3](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v23i3p54/pdf/#page=4) define the fragment $F_0$ by deleting a vertex $x$ of the Petersen graph, retaining a loose half-edge at each former neighbour $y,z,t$, then subdividing the two remaining edges incident with $y$. The subdivisions carry ports $a_1,a_2$, and $y,z,t$ carry $a_3,a_4,a_5$.

In the formal labelling, start with the cycle $0,1,\ldots,7,0$ and chords $1\!-\!5$ and $3\!-\!7$. Add the path $0,8,10,9,4$. Ports $(a_1,a_2,a_3,a_4,a_5)$ occur at $(8,9,10,6,2)$. Suppressing 8 and 9 and adding a vertex adjacent to 10, 6 and 2 recovers the Petersen graph. To check the labelling directly, take vertices to be the two-element subsets of $\{0,1,2,3,4\}$, adjacent when disjoint. In order, labels 0 through 7 correspond to 04, 12, 34, 02, 14, 03, 24, 13. The old vertices $x,y$ are 01 and 23, respectively. The two subdivisions can be interchanged by a symmetry fixing the other ports.

## Exact theorem

Let $H$ be a finite connected bipartite simple graph on $U$. Take a finite nonempty set $I$, a map $a:I\to U$ satisfying

$$
 \deg_H(u)+|a^{-1}(u)|=3 \quad (u\in U),
$$

and any permutations $p,q$ of $I$. Keep the edges of $H$. Add a disjoint copy of $F_0$ per index $i$ and the following edges.

| From copy $i$ | To |
|---|---|
| 10 | Core vertex $a(i)$ |
| 2 | 8 of copy $p(i)$ |
| 6 | 9 of copy $q(i)$ |

Then the assembled graph has index exactly two (`D30SN.assembly_index_two`). Fixed points are permitted. Neither possible same-copy wire duplicates an internal edge. Every port receives one edge, and the displayed equation accounts for every core degree. The construction gives a connected cubic graph. General assemblies need not be snarks.

For a cubic Halin graph, take $H$ to be the tree on the nonleaves, $I$ its original leaf positions and $a$ the parent map. Paths between nonleaves have only nonleaf internal vertices, so the core is a tree, possibly a single vertex. Each old pendant edge now ends at port $a_3$ of its leaf's fragment. There is no extra degree-two vertex. Both permutations are the directed leaf successor, giving precisely $a_5$ to the next $a_1$ and $a_4$ to the next $a_2$. This gives the treelike family up to relabelling. `D30SN.treelike_index_two` even permits any common permutation for a finite tree core satisfying the same spoke equation. Proposition 3 of Abreu et al. supplies the snark property and girth five for the actual Halin instances. The Lean theorem proves the colouring result directly on the assembled graph and does not formalise that external classification.

## How the colouring works

In a cubic graph the blue degree is three minus the red degree. Thus a red subgraph gives a valid two-colouring exactly when red degrees differ across every edge of the entire graph. Fewer than two colours cannot work on a nonempty cubic graph.

* **Prescribe parities.** `D30SN.prescribe` works on a connected cubic graph and any proper finite vertex subset. Choose an edge leaving the subset, temporarily remove its inner endpoint from the subset and recurse. The chosen edge has neither endpoint in the smaller subset, so the recursion leaves it unused. Add it if needed to correct the removed vertex's parity. No previous target changes. Apply this to the core with opposite parities on its two parts. A fragment vertex witnesses properness.
* **Extend without changing the core or spokes.** `D30SN.extend` accepts any red subgraph already distinguishing the endpoints of all core edges in a cubic layout. Colour every 2-to-8 wire blue and every 6-to-9 wire red. Use one of the following internal red edge lists. All other internal edges are blue.

| Spoke | Desired red degree at 10 | Internal red edges |
|---|---:|---|
| Blue | 0 | 0–1, 0–7, 3–4, 4–5, 5–6, 6–7, 0–8, 4–9 |
| Blue | 1 | Previous blue-spoke row plus 8–10 |
| Red | 2 | 1–5, 3–7, 5–6, 6–7, 8–10 |
| Red | 3 | Previous red-spoke row plus 9–10 |

Within either pair, choose a degree different from the red degree of the core neighbour. Each row distinguishes the endpoints of every internal edge after counting the incident wires and spoke. At 2 and 6 the red degrees are 0 and 3, respectively. At 8 and 9 they lie in $\{1,2\}$. This guarantees every wire comparison independently of both permutations.

* **Combine.** `D30SN.index_two` requires a connected cubic layout, a finite bipartite induced core and a nonempty fragment index type. It does not separately require the core to be connected. The two direct construction theorems above supply the layout and connectivity from the input data.

The definitions and cubic two-colour equivalence build on `PmS01Fix`. The proof that forests are bipartite adapts the bridge induction credited in the formal source. The specific extension above permits interacting five-port fragments without a pre-existing colouring of a cubic base graph.

## What earlier results cover

The following comparisons give concrete reasons to regard this as a substantive family result. They do not establish priority.

Consider the plane tree with two adjacent internal vertices and two leaves at each. Its treelike snark has $2+4\cdot11=46$ vertices and 69 edges.

| Reference | Comparison |
|---|---|
| [Botler and Lomenha, §3](https://arxiv.org/html/2612.37965v1#S3) | Their flower, Goldberg, stated Loupekine and two Blanuša families have orders $4k$, $8k$, $7k+1$ and $8k+10$ respectively. None is 46. They distinguish their Loupekine family from the more general original construction. |
| Earlier Petersen dot-product theorem, `PmS01Fix.chiIrr_dotPetersen` | Inserting an eight-vertex pole along two disjoint edges preserves index two when the starting cubic graph already has it. Iterating from the Petersen graph gives orders $10+8k$, excluding 46. This comparison concerns the iterated family only. |
| [averwyn, *Through Five* and related working papers](https://github.com/averwyn/snark-coloring-notes/tree/716d690dbf2af3c5abb6b5c5d4e721b1e1909b2f) | The asserted bound covers triangle-free snarks of bipartite index at most five. In our example the index is at least eight. The bipartite index counts the fewest edge deletions needed to make the graph bipartite. Each fragment needs at least two. In its eight-cycle each chord makes two five-cycles whose only common edge is that chord. Deleting it leaves the cycles from the other chord. The fragments are disjoint. |
| [averwyn, *A matching in one side of a cut with a connected remainder*](https://github.com/averwyn/snark-coloring-notes/blob/716d690dbf2af3c5abb6b5c5d4e721b1e1909b2f/index-bounds/OneSide/OneSide.md) | If all uncut edges form a matching of size $m$ in one part $A$ and the other part $Y$ is independent, then $3(\lvert A\rvert-\lvert Y\rvert)=2m$, so $3$ divides $m$. Deleting the matched endpoints leaves $46-2m$ vertices and $69-5m$ edges. A nonempty connected remainder requires $69-5m\ge45-2m$, so $m\le8$. The lower bound $m\ge8$ forces $m=8$, impossible. |
| [averwyn, *A sufficient criterion for assemblies of Petersen fragments*](https://github.com/averwyn/snark-coloring-notes/blob/716d690dbf2af3c5abb6b5c5d4e721b1e1909b2f/unified-selection/PairPoles.md) | Every vertex of every allowed four-port piece A, B or C lies on an internal five-cycle. In a treelike snark no core vertex lies on a five-cycle, as explained below. |

For the last comparison, use the numbering of *PairPoles*. The following cycles cover the vertices of A, B and C respectively, closing each string back to its first digit.

* A — 82615 and 51943.
* B — 08249, 82435, 91624 and 73426.
* C — 08519 and 73426.

In the treelike graph a cycle meeting the tree must leave it and return through different fragments. That uses two central spokes. Between their tips, a route using one wire takes at least one internal step at one end and at least three at the other, in addition to the wire. With two or more wires it needs an internal step at each end and at least two wires. Either way the cycle has more than five edges. These comparisons leave open possible overlaps with other sufficient conditions.

## Verification and scope

The reviewed source is `D30SN.lean` with SHA-256 `c57d22952ec1a2b545a991c09f4c2745436155ef07de22baf8b670526ee34775`. In the matching Lean 4.37.0-rc1 and Mathlib environment, compile as module `Dec26Conjectures.D30SN` with an object output, place that object's module root first on `LEAN_PATH` and run `leanchecker -v Dec26Conjectures.D30SN`. The independent compile and replay both exited successfully without warnings. Each of the five headline axiom reports contained only `propext`, `Classical.choice` and `Quot.sound`. There are no option changes or proof placeholders.

Independent Python checks with NetworkX 3.4.2 reconstructed the Petersen graph by disjoint pairs, generated the fragment by deletion and subdivision, and matched all five labelled ports. Enumerating all subsets of its internal edges recovered the four rows and their degrees. A separate breadth-first tree construction supplied core parities. Tests evaluated each colour class on its own edges for every pair of permutations on one- and two-vertex tree cores, shuffled wires on eligible connected graph-atlas cores, successor orders for path cores of orders 1 through 13, and a connected layout with disconnected core. Controls included exhaustive tests on $K_{3,3}$ and $K_4$, monochromatic regular graphs, a missing chord and a damaged red list. The comparison checks also verified the five-cycle coverage and the numerical constraints on a one-sided cut. These tests illustrate the construction. The proof for arbitrary sizes is in Lean.

The search on 30 December 2026 found no earlier proof covering all treelike snarks. The [arXiv record](https://arxiv.org/abs/2612.37965) showed only v1 and page and figure counts in its comments. [Question 77](https://matthew-eucaristo.github.io/math-problems/explore/q77.html) listed the general question as open. Public web, repository, preprint, registry and discussion searches are incomplete. No claim of first discovery is made. The proof establishes neither the full conjecture nor a result for all snarks of sufficiently large girth or connectivity.

