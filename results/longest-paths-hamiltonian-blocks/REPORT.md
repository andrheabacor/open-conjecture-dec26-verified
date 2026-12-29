# Longest paths in graphs whose blocks are Hamiltonian: more than two thirds of any k meet

## Verdict: PARTIAL, and modest
A restricted theorem, proved in Lean 4 with Mathlib. It is a **short averaging extension of a published argument** by
de Rezende, Fernandes, Martin and Wakabayashi. It does not answer the open question for general graphs.

## The question
Do any k longest paths of a connected graph share a vertex? Any two do. Schmitz (1975) and Skupień (1996) showed that seven
or more need not. Ekstein, Fujita, Kabela and Teska (2018) conjectured yes for 3 <= k <= 6. arXiv 2612.39454 (December 2026)
gives six longest paths with no common vertex, on 342 vertices, and leaves k = 3, 4, 5 open. **They remain open.**

## What is proved
The class: finite connected graphs in which every block with at least three vertices is Hamiltonian.
Paths in a list may repeat.

| Lean theorem | Meaning | Status |
|---|---|---|
| `more_than_two_thirds` | For every k >= 1, more than 2k/3 of any k longest paths pass through one common vertex | No earlier statement found |
| `four_of_five`, `five_of_six` | Some 4 of any 5, and some 5 of any 6, share a vertex | Special cases of the above |
| `three_meet` | Any three share a vertex | Known: de Rezende et al. |
| `seven_fail_in_class` | A 17-vertex graph in the class has seven longest paths with no common vertex | Known graph: Schmitz 1975 |
| `all_fails_in_class` | A 12-vertex graph in the class has nine longest paths with no common vertex | Known graph: Walther; Zamfirescu |

## What is borrowed and what is added
Known ingredients, used here with credit:
1. **Block lemma** (`exists_block`): longest paths with no common vertex all use one common block. De Rezende et al. use it.
   De Rezende's 2011 monograph states it as Theorem 15 and attributes the proof to Klavžar and Petkovšek (1990). Axenovich's
   paper on three longest paths also credits the block criterion to them.
2. **Tails and arcs** (`Tail`, `arcs`, `join_tails`): attach the longest tails to the two arcs of the Hamilton cycle and compare
   with a longest path. This is the construction of de Rezende et al.
3. **Counting inequality**: for three longest paths that all use a block with Hamilton cycle C and have no common entry vertex,
   their parts inside the block have total length at least 2|C|. This is inequality (1) in the monograph's proof of Theorem 21, the case k = 3.

Added here: the averaging of that count over k paths (`cycle_sum`, `counting`), and a complete Lean proof. A specialist may
well regard the extension as routine.

## Proof in brief
Assume no vertex is on all k paths, and take the common block B, with m vertices and a Hamilton cycle. Let L be the common
length, h(u) the longest tail hanging at u outside B, and F(u) = 2h(u) - (L + 1 - m).
- Joining the tails at u and u' by either arc gives a path of length at most L. Summing this around the cycle gives
  sum of F over T <= m - |T|, where T is the set of vertices with F >= 0.
- A path that enters and leaves B at s and t misses at most (F(s) + F(t))/2 vertices of B.
- If every vertex were on at most 2k/3 of the paths, the paths would miss at least km/3 vertices of B in total. The first two
  points allow at most (k/3)(m - |T|). If |T| <= 1, one vertex would lie on all the paths, so |T| >= 2, a contradiction.

## Limits
- It does not show that all of any four, five or six longest paths share a vertex, even in this class. We know of no result
  settling k = 4, 5 or 6 there. All seven can fail, by Schmitz's graph.
- For k = 4 it gives 3 of 4, which already follows from the known k = 3 theorem. The first new case is k = 5.
- 2/3 is not claimed to be best possible. **Coverage 6/7 does occur**: in Schmitz's graph no vertex is on more than six of the
  seven paths. So the best constant valid for all k in this class lies between 2/3 and 6/7.
- The 342-vertex graph is outside the class. In its 168-vertex block, the vertex S has four neighbours of degree 2, and a
  Hamilton cycle would need all four edges at S.

## Verification
- **Lean** (v4.37.0-rc1, file `PmP07Fix.lean`, namespace `PmP07Fix`): exit 0, no warnings. All six theorems depend only on
  `propext`, `Classical.choice` and `Quot.sound`. No `sorry`, `native_decide`, added axioms or `set_option`.
- **sha256** `ba0027f8f1702f79bb1d2b6fe3f5e6be74ea5b64b81f9c0da0f4a96cbdd7de39`
- **Kernel replay** with `leanchecker`: exit 0. As a control, the same command without the compiled file fails, as it should.
- **Separate Python check** (`check.py`), which reads both example graphs from the Lean file:

| Graph | In class | Longest path | Fewest longest paths with no common vertex | Least coverage |
|---|---|---|---|---|
| Schmitz, 17 vertices, 19 edges | yes | 12 edges | 7 | 6/7 |
| Split Petersen, 12 vertices, 15 edges | yes | 9 edges | 9 | 8/9 |

  "Least coverage" is the smallest possible share, over all weightings of the graph's longest paths, held by the best vertex. It
  is computed exactly and certified by matching primal and dual solutions. The first graph is isomorphic to the one rebuilt from
  the seven paths printed for Schmitz's graph in the monograph; the second to the Petersen graph with a vertex split.
  Controls: K(2,3) and the Petersen graph are rejected from the class; the family {01, 02, 12} gives exactly 2/3; a star gives 1.
- **Independent audit of this exact file** (`audit2.py`, `climb2.py`, `g342.py`): a second compile and kernel replay gave
  the same results. Fresh code, written from the definitions, confirmed the class membership, path lengths and the values 6/7 and 8/9.
  It found no violation in 246,227 random small graphs in the class or 722,775 random weighted cores. These random tests are weak
  evidence: in all of them some vertex was on every longest path. A further 2,400 cores near the two example graphs gave values of
  6/7, 8/9 and 1 only.

## Prior art (29 December 2026)
| Source | Finding |
|---|---|
| arXiv 2612.39454 | k = 3, 4, 5 stated open |
| De Rezende, monograph, University of São Paulo, 2011, Theorems 15 and 21 | Block lemma and full k = 3 proof; nothing for more paths found |
| Shabbir, Zamfirescu and Zamfirescu, survey, 2013, Sections 4 and 5 | For this class, only the three-path theorem is reported |
| Rautenbach and Sereni, arXiv 1302.5503 | A general bound on fractional transversals of longest paths; nothing for this class |
| Axenovich, "When do three longest paths have a common vertex?" | Outerplanar case, three paths; credits the block criterion to Klavžar and Petkovšek |
| arXiv 1607.08850, 1503.01219, 1310.1376, 1712.07086 | Different statements, or the k = 3 case |
| arXiv 2006.16245 | Claims k = 3 in general; correctness not examined |
| Web, GitHub issue and PALOMAR searches | No version for k >= 4 in this class |

"Not found" does not mean "first".

## Not checked
- The full text of the 2013 journal paper and of de Rezende's 2014 master's thesis could not be opened. Their abstracts mention only
  three paths for this class, but the full texts might contain a remark on more paths.
- The original papers of Klavžar and Petkovšek, Schmitz, Walther, Zamfirescu and Skupień were not read. Those credits rest on the
  monograph, the 2013 survey, Axenovich's paper and arXiv 1310.1376.

## Reproduce
In a Lean v4.37.0-rc1 project with a matching Mathlib: `lake env lean PmP07Fix.lean`.
For the graph check (Python 3 with networkx): `python check.py PmP07Fix.lean`. For the audit code (standard library only):
`python audit2.py 240 7` and `python climb2.py 300 11`, where the numbers are seconds and random seed.
`g342.py` (networkx) takes the edge list `graph342.txt` from the ancillary files of arXiv 2612.39454.

## References
- M. Axenovich, When do three longest paths have a common vertex?
- J. Ekstein, S. Fujita, A. Kabela, J. Teska, Bounding the distance among longest paths in a connected graph, Discrete Math. 341 (2018); arXiv 1607.08850.
- S. Klavžar, M. Petkovšek, Graphs with nonempty intersection of longest paths, Ars Combin. 29 (1990) 43-52.
- D. Rautenbach, J.-S. Sereni, Transversals of longest paths and cycles, arXiv 1302.5503.
- S. F. de Rezende, undergraduate monograph (in Portuguese), University of São Paulo, 2011.
- S. F. de Rezende, C. G. Fernandes, D. M. Martin, Y. Wakabayashi, Intersecting longest paths, Discrete Math. 313 (2013) 1401-1408, doi 10.1016/j.disc.2013.02.016. Conference version: EuroComb 2011, Electron. Notes Discrete Math. 38 (2011) 743-748.
- W. Schmitz, Über längste Wege und Kreise in Graphen, Rend. Sem. Mat. Univ. Padova 53 (1975) 97-103.
- A. Shabbir, C. T. Zamfirescu, T. I. Zamfirescu, Intersecting longest paths and longest cycles: a survey, Electron. J. Graph Theory Appl. 1 (2013) 56-76.
- Z. Skupień, Smallest sets of longest paths with empty intersection, Combin. Probab. Comput. 5 (1996) 429-436.
- H. Walther, H.-J. Voss, Über Kreise in Graphen, VEB Deutscher Verlag der Wissenschaften, 1974.
- T. Zamfirescu, On longest paths and circuits in graphs, Math. Scand. 38 (1976) 211-239.
- Six longest paths with empty intersection, arXiv 2612.39454 (2026).
