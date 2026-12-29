# Cutting well-connected graphs into connected pieces of five edges

**Status: partial result.** It settles part size 5 for one class of graphs. It does not settle part size 5 for all 3-edge-connected graphs.

## The question
An *s-partition* of a graph divides its edges into connected pieces with exactly s edges each; one last piece may have between 1 and s edges.
Jünger, Reinelt and Pulleyblank (J. Graph Theory 9 (1985) 539-549) proved that every 3-edge-connected graph has a 4-partition and that every
4-edge-connected graph has an s-partition for every s. The conjecture recorded as Conjecture 1.1 of Barát, Blázsik, Máčajová and Mazák,
*Simple cubic graphs without connected s-partitions* (arXiv:2612.40746, 24 December 2026) says that every 3-edge-connected graph has an s-partition
for every s.

The conjecture as a whole is **already known to be false**: counterexamples for every s >= 53868 were published by others on 27 December 2026
(`1337isnot1337/solved-conjectures`, `results/connected-edge-partitions`). That work leaves small s open. This note is about s = 5.

## What is proved (all graphs finite and simple)
1. `three_edge_connected_has_five_partition`. Let G be 3-edge-connected, and suppose every edge cut with exactly three edges separates a single
   vertex from the rest. Then G has a 5-partition.
2. `cyclically_four_edge_connected_cubic_has_five_partition`. Every cubic graph in which any edge cut with a cycle on both sides has at least four
   edges has a 5-partition.
3. `five_partition_of_cut4`, the common form: minimum degree at least 3, and every edge cut with at least two vertices on both sides has at least
   four edges. Theorem 2 is a special case of this.

In plain words: take a network that stays connected when any two links are removed, and that three links can only cut in the trivial way, around one node.
It has at most one link between any two nodes. Such a network can always be divided into connected pieces of
five links, with at most one smaller piece left over.

## What is not proved
- Nothing for 3-edge-connected graphs that have a 3-edge cut with two or more vertices on each side.
- Nothing for part sizes other than 5, and nothing for graphs with parallel edges.

## Does this follow from what was known?
Not from the known results we could check.
- The 1985 theorem for all s needs 4-edge-connectivity. Here vertices of degree 3 are allowed, and in theorem 2 every vertex has degree 3.
- The 1985 theorem for 3-edge-connected graphs stops at s = 4.
- **Conditional remark.** If the line graph of G has a Hamiltonian path, then G has an s-partition for every s: cut the path into blocks of s
  consecutive edges. A conjecture of Thomassen says every 4-connected line graph is Hamiltonian; for the cubic graphs of theorem 2 this amounts to the
  dominating cycle conjecture. So theorem 2 is what those conjectures predict. They are open, and this proof does not use them.

## Idea of the proof
Remove vertices one at a time. For a connected vertex set C with one reserved boundary edge p, consider all sets x of other boundary edges for
which the edges inside C together with p and x split into connected 5-edge pieces and one piece of at most five edges containing p. The proof
carries an invariant: this family is never covered by three nested conditions "|x ∩ T| = t modulo 5", for T of size at least 1, 2 and 3. If every
nontrivial cut has at least four edges, the invariant survives putting a vertex back. The remaining finite case checks are done by the Lean kernel.

## Verification
- Lean 4.37.0-rc1 with Mathlib, file `NightN04a.lean`, SHA-256 `62a2f334bdd03e1a2711477f8fce0f0395969ef3f3441f41ac2ee95426c5c15a`.
- Compiles with exit code 0 and no warnings; the compiled file was replayed with `leanchecker`. Axioms: `propext`, `Classical.choice`, `Quot.sound`.
  No `sorry`, `native_decide`, `set_option` or added axioms.
- Theorem 1 was also restated from scratch without the file's own definitions, and Lean derived that version from it.
- Separate Python program written from the definitions: a valid 5-partition was found for all 111 cyclically 4-edge-connected cubic graphs with 4 to 14
  vertices (1, 1, 2, 5, 18, 84) and for 400 random graphs with 5 to 10 vertices satisfying the hypotheses. Controls: the 230-vertex, 2-edge-connected
  cubic graph of arXiv:2612.40746 with no 5-partition is correctly reported as having none; two different solvers agree on 400 random graphs,
  13 of them without a 5-partition; the triangular prism is correctly rejected by both cut tests.

## Earlier work found
| Source | What it has |
|---|---|
| Jünger, Reinelt, Pulleyblank 1985 | s <= 4 for 3-edge-connected graphs; all s for 4-edge-connected graphs |
| arXiv:2612.40746 (2026) | 2-edge-connected cubic counterexamples for every s >= 4; calls the 3-edge-connected case open |
| `1337isnot1337/solved-conjectures` (27 December 2026) | conjecture false for s >= 53868; no claim for 5 <= s < 53868 |
| `nahatav/nontheorems`, `notes/cubic-s-partitions.md` (26 December 2026) | computer search: no 3-edge-connected counterexample with 5 to 10 vertices; no general theorem for s = 5 |
| Klimošová, Thomassé (JCTB 2022) | partitions into paths when the minimum degree is very large |
| Kelmans, arXiv:0910.4681; Kaneko, Kelmans, Nishimura 2001 | related packing results for 3-vertex paths in claw-free graphs |

We did not find theorems 1-3 stated anywhere. That is not a proof that they are new.

## Not checked
- The full text of the 1985 paper was not available to us. Its results are quoted from its abstract and from later papers.
- The surveys of Catlin (1992) and of Faudree, Flandrin and Ryjáček (1997), which both cite the 1985 paper, could not be opened.
- No human expert has reviewed the statement or the proof.

## Reproduce
In a Lean 4.37.0-rc1 project with Mathlib, run `lake env lean NightN04a.lean`. It takes about 13 seconds and 1.6 GB of memory.
