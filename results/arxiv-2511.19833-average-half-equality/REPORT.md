# When is the average exactly one half? An equality case and a sharp gap for Conjecture 6.1 of Hachimori and Kashiwabara

**Verdict: a modest new result about a special class, with a complete Lean 4 proof.** For self-supporting vertex sets of a finite loopless digraph in which every vertex has an out-neighbour, the average size is exactly half the number of vertices only for disjoint unions of directed cycles. Every other weakly connected digraph in the class is above half by a definite, best possible amount.

- The inequality "average at least one half" is **not new** (credits below).
- Frankl's union-closed conjecture is **not** proved here.
- I found no earlier statement of the digraph equality case or of the gap. That is not a claim to be first. Two older papers could not be read (see "Not checked").
- No human has refereed this. It was written and checked with AI assistance.

Lean file: `PmL3.lean`, sha256 `7bb6cbeee205fb537f7520073b0a2b598e30746683994a2b376fc01b3a08ad50`.

## Setting

Take a finite digraph with no loops in which every vertex has at least one out-neighbour. Write `N(v)` for the out-neighbours of `v` and `n` for the number of vertices. Call a vertex set `S` *self-supporting* if every vertex of `S` has an out-neighbour in `S`. The empty set counts. These sets form a union-closed family `A`.

Define the **excess** as `e = 2·(sum of |S| over A) − n·|A|`. The average size is at least `n/2` exactly when `e ≥ 0`.

**Link to the source.** M. Hachimori and K. Kashiwabara, *Average-Rare Order Ideals in Functional Preorders* (arXiv:2511.19833), Conjecture 6.1, concerns intersection-closed families that contain the empty set and are given by rooted sets, with every element the root of at most one. If every element is the root of exactly one rooted set, with stem `N(v)`, the closed sets are exactly the complements of the self-supporting sets. The excess is then minus their "normalised degree sum". The conjecture states only the inequality and does not ask about equality. The inequality appears to be known in full: an element that is the root of no rooted set can be treated as a vertex whose only out-neighbour is itself, and Lemma 3.1 of Mislan (2026), which its author describes as the aggregate form of Theorem 4 of Lozin and Zamaraev (2024), allows this. So this report does not settle an open part of Conjecture 6.1. It adds the equality case and a gap for the loopless case.

## Results

| Lean name | Meaning | Status |
|---|---|---|
| `digraph_average_ge_half` | `e ≥ 0` | Known |
| `digraph_equality_iff` | `e = 0` if and only if the digraph is a disjoint union of directed cycles (`N(v) = {σ(v)}` for a permutation `σ`) | Not found elsewhere. A short consequence once the injection below is available |
| `digraph_gap` | If the digraph is weakly connected and is not a directed cycle, then `e ≥ n − 2` | Not found elsewhere. The main result |
| `gap_sharp` | For every `n ≥ 3`, the digraph `n−1 → … → 2 → 1 ⇄ 0` has `e = n − 2` exactly | Not found elsewhere |
| `graph_equality_iff` | In a graph with no isolated vertex, the vertex sets inducing no isolated vertex average exactly `n/2` if and only if the graph is a perfect matching | **Not claimed as new**, see the 1993 paper below |
| `graph_gap` | `e ≥ n − 2` for connected graphs with `n ≥ 3` | Special case of `digraph_gap`; not sharp for graphs |

In terms of the average itself, the gap says: average `≥ n/2 + (n−2)/(2|A|)`. Since `|A|` can be exponentially large, this is not a uniform improvement of the average. For example, `k` disjoint 2-cycles plus one vertex pointing to each have average `n/2 + (2k−1)/(2(2^(k+1)−1))`, which tends to `n/2`. (That example is a hand calculation checked for `k = 1` to `5`; it is not in the Lean file.)

Connectivity is needed: the 3-vertex example beside a disjoint 4-cycle has 7 vertices and excess only 2.

## Proof idea

Fix one out-neighbour `g(v)` for each vertex. From a pair (`S` in the family, `x` outside `S`), walk `x, g(x), g(g(x)), …` until `S` with the visited points is in the family again, and record that set and the last point. This is an injection from pairs (set, vertex outside) to pairs (set, vertex inside). So `e` counts the pairs that are missed, and pairs missed inside a member `W` stay missed in every larger member.

For the gap, use induction over connected members of the family. Take a largest proper connected member `S` of `W`.

1. **Some vertex `p` outside `S` has an arc into `S`.** Then `W` is `S` plus `p`. If `S` is not a chordless cycle, `p` creates at least one new missed pair. If it is, `W` has at least `|S| − 1` missed pairs.
2. **No arc enters `S` from the rest `Q` of `W`.** Then `Q` is a connected member and some `s` in `S` points into it. Sets made of a piece of `S` containing `s` and a smallest suitable piece `Y` of `Q` give at least `|Y|` new missed pairs each.

For equality, no missed pair means no arc enters a member from outside, which forces every choice of `g` to be a permutation.

**The obvious shortcut fails.** When every vertex has just one out-neighbour the gap is a short calculation. One cannot reduce to that case by deleting arcs, because adding an arc can lower the excess. With three disjoint 2-cycles and one more vertex pointing to two of them, adding an arc to the third lowers the excess from 6 to 5.

## Checks

- **Lean 4 (v4.37.0-rc1, Mathlib):** compiles with no errors or warnings. The six theorems use only `propext`, `Classical.choice` and `Quot.sound`. No `sorry`, `native_decide`, added axioms or `set_option`. `leanchecker` replay of a freshly built object file succeeds.
- **Two independent Python programs** agree on all 761,804 loopless digraphs with 2 to 5 vertices and every out-degree at least 1: no negative excess, no equality mismatch, no gap failure. The bound `n − 2` is attained by 15, 224 and 2,365 labelled digraphs for `n = 3, 4, 5`.
- One program also covered all 295,561 digraphs with every out-degree exactly 1 on 6 and 7 vertices, 71,000 random digraphs on 6 to 9 vertices, and all 28,263 graphs without isolated vertices on 2 to 6 vertices.
- **Negative controls:** the false bound `n − 1` fails, exactly at the cases attaining `n − 2`. If a loop is allowed, excess 0 occurs without a permutation.
- For connected graphs the smallest excess on 3, 4, 5, 6 vertices is 2, 4, 8, 12.

## Credit and prior art

| Source | Relation |
|---|---|
| W. Imrich, N. Sauer, W. Woess, *The average size of nonsingular sets in a graph* (1993), 199-205, doi 10.1007/978-94-011-2080-7_14 | The graph inequality. By its abstract: in a graph with no isolated point, the nonsingular sets containing a connected subgraph `B` average at least `(|G|+|B|)/2`. The full text was not available, so its equality case may be there |
| V. Lozin, V. Zamaraev, *Union-closed sets and Horn Boolean functions*, J. Combin. Theory Ser. A 202 (2024) 105818 | The proof of Theorem 4 gives the digraph inequality and, as described by the Mislan and `richcfno1` sources below, all of Conjecture 6.1 |
| K. Kashiwabara, `kashiwabarakenji/dr1nds` (GitHub, February 2026) | A Lean development by one of the conjecture's authors, aimed at the one-premise-per-head case of the inequality. Its proof was not checked here |
| `richcfno1/formal-math-studies`, `closure-trigger-bound` (GitHub, 2026) | States that Lozin and Zamaraev's proof covers the one-premise-per-head inequality; proves other average-rarity criteria |
| M. Mislan, *Equivalence of the RAF abundance conjecture and Frankl's union-closed sets conjecture*, Hexagon 2610.00373 (2026) | Lemma 3.1 is the inequality. Example 5.8 shows single cycles attain equality and is described there as "not a classification of equality cases". Question 10.2 asks when this kind of slack is zero and what forces it to be positive. The theorems here answer that only in the special case with no exterior part, no loops, and every reaction needing a catalyst from the core |
| E. Knill, arXiv:math/9409215 | A different theorem about the same graph families |
| H. Bruhn, O. Schaudt, *The journey of the union-closed sets conjecture* (arXiv:1309.3297) | Credits the 1993 paper with the inequality for families generated by 2-element sets; no equality statement in that passage |
| D. Duffus, B. Sands, Discrete Math. 201 (1999) 89-99 | A different inequality, a generalised mean with base 4 for distributive lattices, as described in the survey |

## Not checked

- Full texts of Imrich-Sauer-Woess (1993, and a 1988 technical report) and Duffus-Sands (1999). Lozin-Zamaraev's text was not re-read in the final audit; the credit rests on earlier reading and on two independent sources that describe it the same way.
- Which digraphs attain `n − 2` is not classified.
- The best bound for connected graphs is not determined.

## Reproduce

With Lean v4.37.0-rc1 and a matching Mathlib, run `lake env lean PmL3.lean`. A comment in the file says one section repeats a helper from an earlier file, `F3UnionClosedClaude`. That file is not needed to compile this one.
