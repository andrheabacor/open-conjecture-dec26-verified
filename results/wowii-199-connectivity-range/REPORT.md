# Written on the Wall II, Conjecture 199, when |V| <= (9/4)κ + 2

## Verdict: PARTIAL
The conjecture is still open. This note proves it, with a complete Lean 4 proof, for every connected graph G with

    4 |V(G)| <= 9 κ(G) + 8.

It gives no counterexample and says nothing about larger graphs.

## The question
E. DeLaVina, *Written on the Wall II* (Graffiti.pc), entry 199, dated 12 January 2006 and marked open:

> If G is a simple connected graph with n > 1 such that tree(G) - 2 ≤ κ(G), then G has a Hamiltonian path.

Here tree(G) is the number of vertices of a largest induced tree and κ(G) is the vertex connectivity. The list was read in its [archived copy of 26 July 2026](http://web.archive.org/web/20260726061534/http://cms.uhd.edu/faculty/delavinae/research/wowII/all.html). The Lean statement is the one in Google DeepMind's Formal Conjectures (`WrittenOnTheWallII/GraphConjecture199.lean`), where it was still marked `research open` on 29 December 2026.

## What is proved
File `PmM8.lean`, namespace `PmM8`.

| Theorem | Plain meaning |
|---|---|
| `conjecture199_of_four_mul_card_le` | Conjecture 199 with one extra assumption, 4n <= 9κ + 8. |
| `counterexample_card_lower_bound` | Any counterexample has 4n >= 9κ + 9. |
| `hamiltonianPath_of_star_free` | A more general fact without trees. Let 1 <= k < n <= 2k + 2 + e with 4e <= k. If G stays connected after deleting any fewer than k vertices, and no vertex has k + 2 pairwise non-adjacent neighbours, then G has a Hamiltonian path. |
| `dense_list` | The same with "every degree is at least k" in place of the connectivity assumption, provided some independent set has at least k + 2 vertices. |
| `hamiltonianPath_of_indep` | The path form of the Chvátal–Erdős theorem. **Known**; included because the proof uses it. |

Conjecture 199 follows from the star theorem because a vertex with j pairwise non-adjacent neighbours gives an induced tree on j + 1 vertices.

## How the proof works
1. If no k + 2 vertices are pairwise non-adjacent, use Chvátal–Erdős. Otherwise take a largest independent set I and let Q be the other vertices, |Q| = k + μ. Then μ <= e, and each vertex of I misses at most μ vertices of Q.
2. Call a vertex of Q *low* if it has at most μ + 1 neighbours in I. Counting edges between I and Q shows that there are at most 4μ/3 low vertices.
3. If I is too large to be separated by the non-low vertices, the same count lets us choose disjoint stars i – v – i' with v low and i, i' in I.
4. Cover the remaining low vertices by as few paths as possible. By Hall's theorem and the choice of I, each path attaches to its own vertex of I at one end, and to its own non-low vertex at the other.
5. String all pieces into one sequence through every vertex. Its only non-edges join a vertex of I to a non-low vertex of Q.
6. Remove the non-edges one at a time, each by reversing a segment of the sequence.

## Limits
- The gain is for larger connectivity. A separate unpublished Lean file of ours gives n <= 2κ + 6 (not part of this note and not re-audited for it); the theorem here beats that only from κ = 20 on. For n <= 2κ + 2 the statement reduces to Chvátal–Erdős.
- The constant 9/4 is not claimed to be best possible.
- The proof uses only induced stars, not general trees. That cannot settle the full conjecture: there are k-connected graphs on 4k + 2 vertices that satisfy the star condition and have no Hamiltonian path (checked for k = 2, 3, 4). They are not counterexamples to Conjecture 199, whose tree condition is stronger.

## Checks
**Lean 4.37.0-rc1 with Mathlib.** The file compiles with no errors or warnings, and every theorem in the table uses only `propext`, `Classical.choice` and `Quot.sound`. The compiled file was replayed by `leanchecker`. There is no `sorry`, `native_decide` or `set_option`. The two definitions agree by `rfl` with the upstream text. SHA-256: `75f6d4bfd7cadeb67fe46ec03bc19453e4d5b115c46649e1adcc6c5e41582cff`.

**Python, written from the definitions and independent of the Lean file.**

| Check | Result |
|---|---|
| All connected graphs with 2 to 9 vertices | 16,926 satisfy the headline hypotheses and all have a Hamiltonian path. These small cases lie in the already known part. |
| 125 random graphs in the new range (k = 12, 16, 20; n = 29, 38, 47), built so that the proof needs step 3 | All satisfy the star theorem's hypotheses and all have a verified Hamiltonian path. |
| Explicit graph with n = 56, κ = 24, tree <= 25 | Satisfies the headline hypotheses exactly at the boundary (4·56 = 9·24 + 8), so the new range is not empty. It has the path. |
| Controls: K_{k,k+2} for k = 2, 4, 8, and graphs on 4k + 2 vertices for k = 2, 3, 4 | Each breaks one hypothesis of the star theorem, and none has a Hamiltonian path (proved by the counting argument; confirmed by exhaustive computation up to 18 vertices). |

The random graphs were tested against the star theorem only; their largest induced trees were not computed.

## Related work
We found no earlier bound of this kind, but absence from a search is not proof of priority.

| Source | Relation |
|---|---|
| Formal Conjectures PRs [#8949](https://github.com/google-deepmind/formal-conjectures/pull/8949) and [#8593](https://github.com/google-deepmind/formal-conjectures/pull/8593), issue [#8744](https://github.com/google-deepmind/formal-conjectures/issues/8744) | κ <= 1; no counterexample on at most 11 vertices. |
| GitHub: `davidtorcivia/conjecture-199`, `TulaltinKerman/wowii-199-*`, `n1ghtr1der365/wowii-199`, `jakobschw17/wowii-199-split`, `derek1403/wowii-199-2k2-free`, `derek1403/Conjecture-199-split-graphs`, `8xp4jtb47i5h/wowii199-lean`, `yingchen066/wow199-split-lean`, `nadeaujonny/wowii-199-split-graphs`, `vjdad4m/maths`, `lefttosolve2/open-math-agents`, `queelius/lefttosolve-ledger`, `FlareZ123/sniper` | Small κ (up to 3), special graph classes and structural reductions. |
| [Svyable, "A linear barrier for separator-based counterexamples"](https://github.com/Svyable/unsolved-math-lab/blob/HEAD/wow199/LINEAR-CUT-BARRIER.md), 10 December 2026 | The closest in form. A counterexample *that has a set S with at least \|S\| + 2 components in G − S* must have at least 2⌊(7κ+2)/3⌋ + 4 vertices. Larger than our bound, but only for counterexamples of that kind; ours covers all of them. Two other groups claim that no counterexample of that kind exists (next row). |
| [davidtorcivia/conjecture-199](https://github.com/davidtorcivia/conjecture-199) ("Component bound") and [n1ghtr1der365/wowii-199](https://github.com/n1ghtr1der365/wowii-199) (Theorem 2c) | Both claim, for every graph satisfying the hypothesis of Conjecture 199 and every κ, that G − S has at most \|S\| + 1 components for every separating set S. The first also claims, with a partly computer-assisted proof, that any counterexample must be 1-tough. These are general structural results of a different kind: they do not give a Hamiltonian path in our range. We have not checked their proofs. |
| Chvátal–Erdős (1972), Win (1979) | The case where the independence number is at most κ + 1. |
| Häggkvist–Nicoghossian (1981); [the degree-sum theorem of arXiv:1804.01258](https://arxiv.org/abs/1804.01258) | Applied to G with an extra vertex joined to everything, and using only that all degrees are at least κ, these reach at most n = 2κ + 1. |
| Chen–Schelp, *Hamiltonicity for K_{1,r}-free graphs*, J. Graph Theory 20 (1995) | The nearest classical paper. We read its abstract and its K_{1,4} theorem as quoted by later authors, **not the full text**. A Hamiltonian *cycle* theorem based on connectivity, order, degree sums and a star bound cannot cover our range: K_{k,k+1} has no Hamiltonian cycle at n = 2k + 1, and adding a universal vertex to K_{k,k+2} rules out the usual reduction from paths to cycles beyond n = 2k + 1. We cannot exclude a separate statement about paths. |
| Jackson–Wormald, [*k-walks of graphs*](https://ajc.maths.uq.edu.au/pdf/2/ocr-ajc-v2-p135.pdf), Australas. J. Combin. 2 (1990) | They ask whether every j-connected K_{1,j}-free graph with j ≥ 4 has a Hamiltonian cycle. Our star theorem allows larger stars (no induced K_{1,k+2}) but gives only a path, and only for n ≤ (9/4)k + 2. It does not answer their question. |
| Chen–Chen–Hu–Zhang, Appl. Math. Comput. 445 (2023) | Spanning trees with few leaves in 2-connected K_{1,r}-free graphs. For large r the independence bound is too small to apply here. |

## Not checked
The full texts of Chen–Schelp (1995) and of Markus's work on K_{1,r}-free graphs, two Zenodo notes on Conjecture 199 (seen only as search summaries), and the correctness of the other groups' proofs.

## Reproduce
With Lean 4.37.0-rc1 and the matching Mathlib: `lake env lean PmM8.lean`. Python: `new.py`, `witness2.py`, and `small.py <folder>`, where the folder holds the lists of connected graphs in graph6 format, `graph2c.g6` to `graph9c.g6`; all three use `core.py`.
