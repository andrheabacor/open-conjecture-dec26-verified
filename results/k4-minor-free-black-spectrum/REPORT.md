# The black spectrum of a subcubic graph without a K4 minor has no gaps

**Verdict: partial result.** The question behind it stays open: is the black spectrum of *every* connected subcubic graph that is not cubic an interval? We neither prove nor disprove that. We prove it when the graph has no K4 minor.

Lean file: `PmP05.lean`, SHA-256 `f6ea4185f8973e0461fe0dc4feda34226726f513d0c5ca21851840acb9f93b8c`.

## Definitions and source
A colouring of the vertices with black and white is *valid* if every connected one-coloured piece has at most two vertices. The *black spectrum* of a graph is the set of possible numbers of black vertices in a valid colouring. *Subcubic* means that every vertex has at most three neighbours.

Source: R.-X. Hao, Y. Luo, E. Macajova, *2-quasi-bisections of subcubic graphs*, arXiv:2612.10042. Their Theorem 2.1 says that consecutive members of the black spectrum of a subcubic graph differ by at most 2. Their Conjecture 4.1 is about connected *cubic* graphs. Others have already refuted its first sentence (see below). The question about non-cubic graphs is ours, not theirs.

## Theorems (Lean 4, Mathlib)
```lean
theorem k4MinorFree_interval [Fintype V] (hG : Subcubic G) (hK4 : ¬ HasK4Minor G) :
    (blackSpectrum G).OrdConnected
theorem k4MinorFree_balanced [Fintype V] (hG : Subcubic G) (hK4 : ¬ HasK4Minor G) :
    Fintype.card V / 2 ∈ blackSpectrum G
theorem forest_interval [Fintype V] (hG : Subcubic G) (hA : G.IsAcyclic) :
    (blackSpectrum G).OrdConnected
```
1. If valid colourings with a and with b black vertices exist, there is one for every number in between.
2. There is a valid colouring with exactly floor(n/2) black vertices, so an equal split when n is even. For odd n this was already known for all subcubic graphs (arXiv:2612.10042).
3. The first statement for forests, as a corollary.

The graph is finite and simple and need not be connected. `HasK4Minor` is spelled out in the file: four disjoint connected vertex sets with an edge between any two. Subcubic cacti, outerplanar graphs and series-parallel graphs have no K4 minor, so they are covered. That is a standard fact; only the forest case is written out in Lean.

## Idea
Cut the graph into pieces with two outer connections. For each piece, sixteen sets record the possible numbers of black vertices, one for each combination of outer colours and of matches with the outer neighbours. The induction carries two things: all sixteen sets are intervals, and a table bounds how far apart they are. Nine tables for such pieces, and a few small auxiliary ones, are enough. Lean's kernel checks that they are closed under joining two pieces by an edge and under putting two pieces in parallel. A separate graph argument shows that without a K4 minor every piece with two different ends arises in this way.

## Limits
- No cubic graph is covered: every non-empty simple graph without a K4 minor has a vertex of degree at most 2.
- Non-cubic graphs that do contain a K4 minor are not covered.
- The degree bound is needed. The star with five leaves has no K4 minor and black spectrum {1, 2, 4, 5}.

## Prior work and credit (searched 29 December 2026)
| Source | What it has | Relation |
|---|---|---|
| arXiv:2612.10042 (Hao, Luo, Macajova) | steps of at most 2 for all subcubic graphs; Conjecture 4.1 | definitions and starting point |
| arXiv:2611.41176 (Mamleev, Shapko), with Lean | **the closest earlier work.** With fixed outer colours and weights, steps of at most 2 black vertices for forests and cacti (Lemma 8, Theorem 10), best possible in that setting. Steps of at most 1 under a condition that, for a plain forest, means disjoint paths | it does not give intervals for forests with a vertex of degree 3, for cacti, or for K4-minor-free graphs. The idea of tracking a piece through its outer colours is already there |
| octopus-sios/math-killer, 12 December 2026, with Lean | infinite family of cubic counterexamples to Conjecture 4.1 | theirs, not ours |
| Matthew-Eucaristo/math-problems; the-omega-institute/trureturing issue 41972; arXiv:2612.27709, Remark 5.11 | 20-vertex cubic counterexamples, including the dodecahedron | theirs, not ours |
| arXiv:2612.19967 (Frijio) | equal splits for graphs with all degrees 1 or 3 and a perfect matching, Petersen graph excepted | overlaps theorem 2 for some graphs; says nothing about intervals |
| arXiv:2612.24444, 2612.17977, 2612.35793, 2611.23885, 2512.18913 | equal or nearly equal splits of cubic graphs | no overlap found by term search in the full texts |

No earlier version of theorem 1 was found. That does not show it is the first.

## Checks
- Lean: compiles with no errors or warnings. Only the standard axioms `propext`, `Classical.choice`, `Quot.sound`. No `sorry`, `native_decide` or `set_option`. The compiled file was replayed with `leanchecker`.
- Separate Python program written from the definitions: all 1,389 subcubic K4-minor-free graphs with up to 9 vertices, and 11,164 random ones with 13 to 20 vertices. No gap, and floor(n/2) was always attained. On all graphs with up to 7 vertices the minor test was compared with a direct search for the four sets. Control: the Petersen graph gives {4, 6}, which is reported as a gap.
- Evidence only, for the open question: all 830 connected non-cubic subcubic graphs with 1 to 9 vertices have an interval spectrum; 247 of them contain a K4 minor.

## Not checked
- No human expert has reviewed the proof, and no second proof checker was run. Mathlib itself was not replayed.
- Subscription journals and theses were not searched systematically.

## Reproduce
In a Lean v4.37.0-rc1 project with a matching Mathlib: `lake env lean PmP05.lean` (about 15 seconds, 1.3 GB).
