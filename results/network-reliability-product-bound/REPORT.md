# When does the isolated-vertex product bound network reliability?

29 December 2026. A side result found while working on [MathOverflow 516850](https://mathoverflow.net/questions/516850) (are there arbitrarily large graphs with exactly half of their spanning subgraphs connected?). **That question is still open, and nothing here answers it.**

Lean file: `PmM4.lean`, sha256 `0663e75ec7cb6f5ea3b7db769471accd82dd8ef8ebe0ba0721bfc1b1c4b3f123` (Lean v4.37.0-rc1 with Mathlib).

## Plain English

Take a network and let every link survive independently with probability p. How likely is it that the whole network stays connected? A simple shortcut multiplies, over all nodes, the chance that the node keeps at least one link. A 2025 journal paper said this product is always an upper bound. Its authors later withdrew that, because it already fails for a triangle.

This result gives conditions that guarantee the shortcut **is** a true upper bound: no two nodes share more than one link, every node has at least two links, and the network has at least 7/p - 4 nodes. Some networks outside these conditions satisfy the bound too. It also shows that a guarantee for all such networks really needs a size condition of order 1/p, and that nodes with only one link cannot be allowed in general.

## Exact statements (all proved in Lean)

G is a finite simple graph on n vertices, 0 < p < 1, and q = 1 - p. R_p(G) is the probability that the kept edges connect all vertices, and P_p(G) = prod_v (1 - q^deg(v)).

| Lean name (`PmM4.`) | Statement |
|---|---|
| `reliability_lt_prod_linear` | Minimum degree >= 2 and n >= 7/p - 4 imply R_p(G) < P_p(G) |
| `reliability_lt_prod` | Minimum degree >= 2 and n >= 3 + 2q/p^2 imply R_p(G) < P_p(G). This is the better condition when p > 2/7; at p = 1/2 it needs n >= 7 |
| `product_fails` | For G = K_{2,m} with pm <= 1/2, P_p(G) <= R_p(G) |
| `product_bound_threshold` | Both sides together: for every p <= 1/4 some graph of minimum degree >= 2 with more than 1/(2p) + 1 vertices violates the strict bound, so the order 1/p cannot be improved |
| `star_fails` | For every star and every p, P_p < R_p, so "minimum degree >= 2" cannot be weakened to 1 |
| `reliability_lt_exp` | If n >= 7/p - 4 and the minimum degree is >= 2, then R_p(G) < exp(-expected number of isolated vertices) |
| `reliability_half` | R_{1/2}(G) is the MathOverflow quantity: connected edge sets / 2^(number of edges) |
| `weights_sum_one` | The weights in the definition add up to 1 |
| `reliability_eq_rooted` | Splitting each edge into two independent arcs does not change the probability |

`reliability` is the literal sum over edge sets F for which `fromEdgeSet F` is connected on the full vertex set, with weight p^|F| q^(m-|F|), where m is the number of edges.

## Proof idea

1. Split each edge into two independent arcs. R_p is then the chance that every vertex has a directed path to a chosen root r.
2. Success forces three things: every other vertex has an outgoing arc, some arc enters r, and no edge ij with i, j both different from r is a "trap" (i's only arc goes to j and j's only arc goes to i). Let t_v = (p/q) q^{d_v}/(1-q^{d_v}), where d_v = deg(v).
3. The first two conditions together have probability at most P_p (1 + (q/p) L_r), where L_r = t_r times the sum of t over the neighbours of r.
4. Remove the traps one at a time. Traps sharing a vertex exclude each other, and a trap at ij still leaves another neighbour of r free to point to r. Each trap costs a factor at most exp(-c t_i t_j), with c = p in the simple version.
5. The usable edges have total weight at least (1/2) sum_v L_v - (3/2) L_r. Taking r with the smallest L_r gives the condition 3 + 2q/p^2.
6. More carefully, c >= 1/3 - (q^2/(9p)) (t_i [i~r] + t_j [j~r]). Since deg(v) t_v <= 1, averaging over **all** roots shows that some root works once n >= 7/p - 4.
7. For K_{2,m}, R_p >= (1-q^2)^m - (2pq)^m (in fact an equality). Two Bernoulli inequalities finish the argument.

## Credit and related work

| Source | Relation |
|---|---|
| [Brown, Kolokolnikov, Kooij, *New approximations for network reliability*, Networks 2024](https://doi.org/10.1002/net.22215) | Uses the product as the "first-order approximation" R_1. They present it as a heuristic and call its rigorous justification open. The present result is one rigorous one-sided inequality, not a proof that the approximation is accurate |
| [Van Mieghem, Liu, J. Complex Networks 13 (2025) cnaf001](https://doi.org/10.1093/comnet/cnaf001) | Says the product, and a second approximation (1 - E[q^D])^n where D is the degree of a random vertex, are upper bounds. The argument is heuristic and has no explicit size or degree condition |
| [Liu, Van Mieghem, corrigendum, arXiv 2510.06247](https://arxiv.org/abs/2510.06247) | Withdraws that claim, with K_3 as counterexample. Gives no condition under which the bound becomes true |
| [Magicalliuning, `docs/FULL_PRODUCT.md`](https://github.com/Magicalliuning/half-connected-spanning-subgraphs-lean/blob/main/docs/FULL_PRODUCT.md) (public 27 Dec 2026) | **Proves the bound at p = 1/2 for n >= 5 and minimum degree >= 2** (a written proof, not Lean). That case is theirs and is stronger there than n >= 7. Its `docs/OBSTRUCTION.md` also has the independent-arc representation and the removal of mutual-sole-choice pairs ("traps") at p = 1/2. No credit is claimed for these ideas |
| [koolkao, half-connected-graphs](https://github.com/koolkao/half-connected-graphs) (Nov 2026) | At p = 1/2, R <= exp(-mu + lambda) for every graph, by Janson's inequality. `reliability_lt_exp` drops the correction lambda, under its extra conditions |
| [Guo, Jerrum, arXiv 1709.08561](https://arxiv.org/abs/1709.08561) | Known use of the bidirected view of reliability |

What appears to be new: the bound for **every** p with an explicit size condition, its order 1/p, the matching K_{2,m} obstruction, and the Lean proof. A search did not find these earlier. "Not found" does not mean "first".

Two remarks proved by hand only, **not in Lean**:

* By the 2025 paper's own Jensen argument, P_p(G) <= (1 - E[q^D])^n. So their second approximation is also a strict upper bound under the same two conditions.
* For K_{2,m} with pm = x fixed and m growing, the bound switches from false to true at x = 2 ln((1+sqrt 5)/2) = 0.9624... So as p tends to 0, the best constant in "n >= C/p" is at least 0.962 and at most 7.

## Checks

* **Lean:** independent compile with exit code 0 and no warnings. `leanchecker` replayed the module with exit code 0. All nine printed theorems use only `propext`, `Classical.choice` and `Quot.sound`. No `sorry`, `native_decide`, `set_option` or added axioms.
* **Definition:** a separate Lean check proves that `reliability` equals the same sum taken over connected spanning subgraphs H <= G.
* **Exact arithmetic, separate Python:** for every unlabelled graph with minimum degree >= 2 on 4 to 7 vertices (3, 11, 62 and 510 graphs), Sturm root counts show P_p - R_p > 0 on the **whole** interval of p covered by the theorems. A further 152 cases with up to 60 vertices, at p = 7/(n+4) and above, also agree.
* **Controls that must fail do fail:** the triangle for every 0 < p < 1, stars, K_{2,m} with pm <= 1/2, and almost all of the small graphs once p is far below the range.

## Limits

* This does not answer MathOverflow 516850 in either direction.
* The constant 7 is not optimal, and the gap between about 1/(2p) and 7/p is open here.
* "Cannot be weakened" means the bound fails for some graphs with one-link nodes, not for all of them.
* The replay checks this module and trusts the compiled Mathlib it imports.
* MathSciNet and paywalled journals were not searched, and no human mathematician has reviewed the result.

## Reproduce

In a Lean v4.37.0-rc1 project with Mathlib, run `lake env lean PmM4.lean`.
