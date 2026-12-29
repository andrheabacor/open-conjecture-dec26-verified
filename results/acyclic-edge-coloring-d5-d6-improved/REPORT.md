# Nine and twelve colours for acyclic edge colouring

**Partial result on the acyclic edge colouring conjecture.** For every finite simple graph $G$, write $a'(G)$ for the least number of colours in a proper edge colouring with no two-coloured cycle. The following results hold without a restriction on order, girth, connectivity or regularity.

| Hypothesis | Conclusion | Theorem in namespace `D30A5` |
|---|---|---|
| $\Delta(G)\le 5$ | $a'(G)\le 9$ | `acyclicEdgeColourable_nine_of_maxDegree_le_five` |
| $\Delta(G)\le 6$ | $a'(G)\le 12$ | `acyclicEdgeColourable_twelve_of_maxDegree_le_six` |

These improve the previous star-extension bounds of ten and thirteen by one colour each. Neither bound is claimed to be sharp.

## The question

[Fiamčík, 1978, p. 145, remark 2](https://www.dml.cz/manakin/handle/10338.dmlcz/136170) posed the higher-degree cases. [Alon, Sudakov and Zaks, 2001, Conjecture 1](https://people.math.ethz.ch/~sudakovb/acyclic.pdf#page=2) states “a′(G) ≤ Δ(G) + 2 for all graphs G.” Their graphs are finite and simple. At degrees exactly five and six this would require seven and eight colours, respectively. These cases of the conjecture remain unresolved by the present results.

The Lean statements quantify over a finite vertex type and a simple graph with decidable adjacency. A finite simple graph always admits this representation. The maximum of the empty degree set defaults to zero. A family of subgraphs indexed by `Fin k` covers exactly the original edges, with pairwise disjoint classes. Each class is a matching. Each union of two classes is a forest, including when both indices coincide, which is automatic for a matching. Empty classes are allowed. Thus the statements give upper bounds, including for disconnected graphs and the empty graph.

## Argument

Let $r$ be the degree bound, $d=r-1$ and $k$ the palette size. Induct on a set of vertices, adjoining one vertex $u$ at a time. Each old neighbour of $u$ sees at most $d$ colours. Pad its forbidden list to size $d$ and include dummy rows to reach $r$ rows. Among all acyclic colourings of the old graph and all compatible paddings, minimise $\sum_c f(c)^2$, where $f(c)$ counts the padded rows containing $c$.

For two distinct neighbours, a proposed pair of distinct, permitted spoke colours can close a two-coloured cycle only if the neighbours are connected in the old union of those classes. That union is a forest of paths. The missing colours make the neighbours endpoints, so for a fixed initial row and ordered colour pair the other endpoint is unique.

The extra constraint comes from changing an old edge. Suppose that for the same neighbour $w$ and colour $y$, there are conflicts for $d$ distinct proposed colours $x$ at $w$, all different from an available colour $z$ outside the padded row. The first edge of each path is the same $y$-edge $wp$. For each $x$, the vertex $p$ sees $x$. Otherwise the path would end at $p$, which already sees $y$ and hence cannot be the endpoint missing $y$. These $d$ colours and $y$ exhaust the degree bound at $p$, so $p$ is not an old neighbour of $u$. Both ends of $wp$ miss $z$ and they have no common incident colour other than $y$.

Removing $wp$ therefore leaves at least one endpoint isolated in every union of $z$ with another class. Assigning $z$ to $wp$ preserves properness and acyclicity. Only the row for $w$ needs to exchange $y$ for $z$. The decrease in the objective would be $2(f(y)-f(z)-1)$, so minimality forces $f(y)\le f(z)+1$.

The two finite theorems `balancedExt_5_4_9` and `balancedExt_6_5_12` give distinct permissible choices with no conflicting pair for every abstract system satisfying the list sizes, symmetry, incidence, endpoint uniqueness and exchange constraint. The proof checks a finite search over the sets of rows containing each colour. It uses weighted incidence bounds, reuse under relabelling and branching over possible conflicts. An underfilled row or a forbidden improving exchange can close a branch only when all palette columns are known exactly. The surviving choices colour the spokes. This proves existence, with no prescribed colouring of the old graph required to survive.

## Prior art checked on 30 December 2026

| Source | Consequence for degrees five and six |
|---|---|
| [Esperet and Parreau](https://arxiv.org/abs/1206.1535) | The general estimate $4(\Delta-1)$ gives 16 and 20. |
| [Kirousis and Livieratos, 1901.07856](https://arxiv.org/abs/1901.07856) | The claimed $2\Delta-1$ would give 9 and 11. Version 7 was withdrawn on 30 January 2022 because of the second inequality in Lemma 7. |
| [Kirousis and Livieratos, 2202.13846](https://arxiv.org/abs/2202.13846) | The same claim was withdrawn in version 7 on 14 October 2024 because of errors in Lemmas 5 and 14. The [SSRN posting](https://papers.ssrn.com/sol3/papers.cfm?abstract_id=4949117) dated 6 September 2024 predates the withdrawal. No corrected proof was located. |
| [Kirousis, Livieratos and Singh, Main Theorem](https://arxiv.org/html/2602.14859v1) | The [version history](https://arxiv.org/abs/2602.14859) lists v1. The theorem uses $\lceil3.142(\Delta-1)\rceil+1$, giving 14 and 17. The abstract omits the ceiling. [Uyar](https://www.aliuyar.dev/math/acyclic-edge-coloring-counterexamples/) reports counterexamples to proof steps, including Lemma 7 and part of Corollary 1. This does not refute the numerical bound. Even accepting the theorem would leave both improvements here. |
| [Constant 55a](https://teorth.github.io/optimizationproblems/constants/55a.html) and [Peng–Wu](https://github.com/zxcipo753/asymptotic-acyclic-edge-coloring-conjecture) | The weighted counting refinements inherit a disputed probability step. Even the explicit 3.048 formula gives 14 and 17. A sufficiently-large-degree result alone gives no guarantee at either fixed degree. |
| [Anto et al., Theorem 1](https://arxiv.org/html/2305.01948v1) and [3-sparse graphs](https://doi.org/10.1016/j.disc.2026.115135) | Taking degeneracy as large as the maximum degree gives 16 and 22 from Theorem 1. The sparsity condition excludes regular graphs of degrees five and six. |
| [Open Math Agents](https://github.com/lefttosolve2/open-math-agents/pull/398827), [its bipartite case](https://github.com/lefttosolve2/open-math-agents/pull/391172), [Lean4Human](https://github.com/lean4human/L4H-20261222-202820-2831-AcyclicEdgeColouringConjecture/pull/3) and [large girth](https://github.com/lean4human/L4H-20261222-202820-2832-AcyclicEdgeColouringOfGraphsOfSufficientlyLargeGirth/pull/2) | The first two cover graphs on at most ten vertices. Repairing a fixed colouring of $K_8$ and assuming large girth are separate problems. |

The review included the [Open Problem Garden entry](https://www.openproblemgarden.org/op/acyclic_edge_coloring), [Formal Conjectures issue](https://github.com/google-deepmind/formal-conjectures/issues/7886) and [pull request discussion](https://github.com/google-deepmind/formal-conjectures/pull/7929), arXiv, web and Crossref searches, OEIS keyword searches, Stack Exchange title searches, [PALOMAR](https://data.palomar-registry.org/api/v1/results?q=acyclic%20chromatic%20index) and public proof repositories. No earlier valid proof of either unrestricted bound was located. Some repository trees were truncated. This search cannot establish priority, and the outside proofs and SSRN full text were not independently reviewed.

## Verification and credits

The proof adapts the earlier Claude star-extension argument and the higher-degree Codex certificate checker. The comparison predicates follow [The Formal Conjectures Authors, edge-colouring definitions](https://github.com/google-deepmind/formal-conjectures/blob/d3dbc6f0a6e87ee69238d653b045db30ca5a6c63/FormalConjecturesForMathlib/Combinatorics/SimpleGraph/EdgeColouring.lean) and [conjecture](https://github.com/google-deepmind/formal-conjectures/blob/d3dbc6f0a6e87ee69238d653b045db30ca5a6c63/FormalConjectures/Paper/AcyclicEdgeColoringConjecture.lean), under [Apache 2.0](https://www.apache.org/licenses/LICENSE-2.0). All five comparison definitions matched the pinned source. Lean checks definitional equivalence and applies each bound to the reference predicate.

An independent compilation with Lean 4.37.0-rc1 and Mathlib produced no warnings. All four theorems depend only on `propext`, `Classical.choice` and `Quot.sound`. Replaying the newly compiled module with `leanchecker` succeeded. The source uses sequential elaboration, maximum recursion depth 4096 and a heartbeat limit of 2000000.

An independent Python implementation decoded the embedded data, checked every segment boundary and replayed the search with sets and dictionaries. It accepted 1,495 instructions for degree five and 5,159 for degree six. It rejected malformed exchanges, contradictory short-row replacements, use of special terminals without exact columns, and sample invalid relabellings, cuts and assignments. Separate graph tests checked edge partitions, properness and two-colour forests by leaf removal. In both degrees, explicit paired examples blocked all extensions of a fixed old colouring. Recolouring one edge allowed completion in those examples. This observation makes no general claim about how many edges must change.

To reproduce the kernel checks, compile the unchanged module with object output in a clean Mathlib environment, inspect the four printed axiom lists, and run `lake env leanchecker -v Dec26Conjectures.D30A5` with the new object directory on `LEAN_PATH`. Verify the source hash before and after. The embedded certificates suffice without the original search generator.

**Source SHA-256** `e115dfffbf508ff1a8cf9ca3899f048b03ec95631ce7388b9c548e802f7ccb4a`
