# A uniform bound for acyclic list edge colouring with prescribed old colours

**Partial result.** Let $D=d+1\ge2$ be an integer upper bound for the maximum degree of a finite simple graph $G$. Put

$$B=2d+\lfloor (d+1)/2\rfloor,\qquad K=D+\left\lfloor\frac{dB}{D}\right\rfloor.$$

Every edge may have its own list of at least $K$ colours in a common finite palette. There is a proper choice from these lists for which every cycle uses at least three colours. Moreover, given any such colouring of $G-u$, one can restore $u$ **keeping every old edge colour**. In this extension statement only the edges incident to $u$ require lists of size at least $K$, the old colouring must respect its lists, and the palette must have at least $K$ elements.

[Fiamčík's conjecture, restated by Alon, Sudakov and Zaks, Conjecture 1](https://people.math.ethz.ch/~sudakovb/acyclic.pdf#page=2), asks for “$a'(G)\leq\Delta(G)+2$ for all graphs $G$.” This is the ordinary, unrestricted existence problem. Taking all lists equal to a palette of size $K$ gives the ordinary upper bound here. It does not establish the conjecture for general $G$, nor determine the optimal asymptotic coefficient or a sharp extension threshold.

## Formal statements

In `D30A7List`, `acyclicListEdgeColourable_uniform` proves existence and `extend_lists` proves preservation. A finite vertex type and decidable adjacency are used, with decidable vertex equality for deleting a vertex. Lists are symmetric functions on pairs valued in finite subsets of `Fin k`. Nonedges have no size condition. Relabelling an arbitrary finite palette is immediate mathematically and is not part of the formal statements. Existence allows an empty palette on an edgeless graph. Deletion isolates $u$ on the original vertex set. Each old colour class is a subgraph of the corresponding new class. Since the classes partition the edges, this forbids any change to an old colour. Disconnected graphs and isolated vertices are allowed. The degree cap can be loose. The numerical bound in terms of the actual degree uses $D=\Delta(G)\ge2$.

The partition, matching, two-class forest, colourability and conjecture predicates follow the [Formal Conjectures Authors' definitions](https://github.com/google-deepmind/formal-conjectures/blob/d3dbc6f0a6e87ee69238d653b045db30ca5a6c63/FormalConjecturesForMathlib/Combinatorics/SimpleGraph/EdgeColouring.lean) and [statement](https://github.com/google-deepmind/formal-conjectures/blob/d3dbc6f0a6e87ee69238d653b045db30ca5a6c63/FormalConjectures/Paper/AcyclicEdgeColoringConjecture.lean), Apache 2.0. The two-class test includes a colour paired with itself, harmless because a matching is a forest. Unused colours are allowed.

## Why the bound holds

The proof adapts the earlier star reduction and topological Hall argument credited in the module to F2 and F2b, with a second-edge observation from the A5 local analysis. At the deleted vertex make one row per neighbour and retain $K-d$ choices missing at that neighbour. Join choices in different rows if they repeat a colour or would close a bichromatic cycle. For fixed proposed colour $x$ and old colour $y$ at a neighbour $w$, the alternating path has at most one other endpoint. Moreover, for fixed $w,y$, every conflicting $x$ must occur at the far endpoint of the old $y$-edge from $w$. Otherwise the path would stop there, where $y$ is present, whereas the partner must miss $y$. This limits the number of distinct such $x$ to $d$.

In any subgraph on choices from selected rows with no remaining repeat edges, each conflict edge has at most $2d$ vertices adjacent to its endpoints. If repeat edges remain, group all endpoints of the remaining repeats of one colour. They occupy $z$ distinct rows, with $u$ other selected rows. Their conflict neighbourhoods in the original selected rows are disjoint by uniqueness, and lie in the other rows. Each such row contributes at most $d$ by the second-edge observation. Thus the least conflict degree $c$ of the group has $zc\le ud$ and $c\le d$. With $z+u\le d+1$ this gives $z+c\le d+\lfloor(d+1)/2\rfloor$. A repeat edge incident to a minimiser has at most $z+c+d\le B$ vertices adjacent to its ends.

For every $1\le n\le D$, we have $n(K-d)>(n-1)B$ since $D(K-d)>dB$. The proof uses edge deletion and neighbourhood removal to fill cycles in the independence complex over the two-element field, then a homological Hall argument to select one compatible choice per row. Vertex induction yields existence. No old edge needs recolouring.

## Numerical scope

Since $\lfloor dB/D\rfloor=B-\lceil B/D\rceil$, for $d\ge5$ we have $2<B/D<3$ and $K=\lceil7d/2\rceil-2$. The first four values are direct. Thus $K\le\lfloor 7d/2\rfloor$ throughout. Lean proves the formula with division. These simplifications and the comparisons below are ordinary arithmetic.

| $D$ | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| $K$ | 3 | 6 | 10 | 13 | 16 | 19 | 23 | 26 | 30 | 33 | 37 |

This is not a record at every degree. For ordinary colouring the five-colour subcubic result is classical. Earlier results in this collection give 8, 9, 12, 15 and 18 for caps 4 through 8 respectively. In particular there is no 14-colour result at seven or 17-colour result at eight here. Those existence results do not by themselves imply extension with a prescribed old colouring.

For comparison, the earlier sufficient condition $k\ge d$ and $2kd^2<D(k-d)^2$ in the star argument credited above gives 28 and 32 at $D=9,10$. Its least integer palette equals $K$ at $D=2,4$ and exceeds it at $D=3$ and all $D\ge5$. Indeed $(k-d)^2/k$ is increasing for $k\ge d$. For $d\ge9$ even $k=3.5d$ fails the strict inequality since $7d\ge6.25(d+1)$. The other cases follow by substitution. This is a comparison of sufficient criteria, with no priority claim.

## Comparison with general bounds, checked 30 December 2026

Here $D$ is the maximum degree, $d=D-1$, and “all” means every integer $D\ge2$ in the indicated domain. The last column compares integer palette sizes. A comparison with a disputed or withdrawn formula is arithmetic only. “Established” refers to accepted literature, without independent refereeing here. Publication and proof status are separate.

| Source | General bound and status | Exactly when $K$ is strictly smaller |
|---|---|---|
| [Fiamčík 1978, as reported in the literature](https://home.iitm.ac.in/naru/mypapers/ipl-acycl.pdf#page=1) | $D(D-1)+1$, established, journal | $D\ge3$, tie at 2 |
| [Alon–McDiarmid–Reed 1991](https://doi.org/10.1002/rsa.3240020303) | $64D$, established, peer-reviewed journal | All |
| [Molloy–Reed 1998, cited by ASZ `1.1](https://people.math.ethz.ch/~sudakovb/acyclic.pdf#page=2) | $16D$, established, peer-reviewed STOC proceedings | All |
| [Ndreca–Procacci–Scoppola 2012](https://www.sciencedirect.com/science/article/pii/S0195669811002289) | $\lceil9.62d\rceil$ for $D\ge3$, established, peer-reviewed journal | All $D\ge3$ |
| [Esperet–Parreau 2013](https://page.math.tu-berlin.de/~felsner/Lehre/SemProbMeth/01e-Esperet-Parreau.pdf#page=8) | $4d$ including lists, established, peer-reviewed journal | All |
| [Giotis–Kirousis–Psaromiligkos–Thilikos 2017](https://doi.org/10.1016/j.tcs.2016.12.011) | $\lceil3.74d\rceil+1$, peer-reviewed journal, [revised v9](https://arxiv.org/abs/1407.5374v9) proof disputed | All |
| [Gutowski–Kozik–Zhu 2018, p. 22](https://7pcc.tcs.uj.edu.pl/docs/7pcc%20abstracts.pdf#page=22) | Conference abstract announcing a factor below four. No explicit constant, threshold or full proof there. I found no source attributing 3.569 to Gutowski–Kozik–Pegden. | No exact range inferable |
| [Fialho–de Lima–Procacci 2020](https://doi.org/10.1016/j.disc.2020.112037) | $3.569d$ as printed, peer-reviewed journal, [preprint v1](https://arxiv.org/abs/1912.04436) proof disputed | Against $\lfloor3.569d\rfloor$, $D=3$ or $D\ge5$, ties at 2 and 4. Against $\lceil3.569d\rceil$, all. |
| [Kirousis–Livieratos 2019](https://arxiv.org/abs/1901.07856) and [2022](https://arxiv.org/abs/2202.13846) | $2D-1$, both withdrawn for errors, respectively Lemma 7 and Lemmas 5 and 14. The [SSRN posting](https://doi.org/10.2139/ssrn.4949117) predates the second withdrawal. | Never, tie at 2, larger from 3 |
| [Kirousis–Livieratos–Singh 2026, Main Theorem](https://arxiv.org/html/2602.14859v1) | $\lceil3.142d\rceil+1$, disputed preprint. The abstract omits the ceiling. | $2\le D\le7$ and $D=9$. Ties at 8, 10, 11. Larger from 12. |
| [Rex](https://github.com/rexmhall09/acyclic-chromatic-index-bound), [Feng and NW, constant 55a](https://teorth.github.io/optimizationproblems/constants/55a.html) | $\lceil cd\rceil+1$ for $c=3.048,3.047766084,3.0477660838335740$. Conditional counting improvements using the disputed KLS estimate, no independent graph proof established. | Each gives $2\le D\le7$, ties at 8 and 9, larger from 10 |
| [Eriksson 2026](https://github.com/lluiseriksson/acyclic-index-c55) | $\lceil3.568161d\rceil+1$, plane-tree analysis, research claim, no peer review verified | All |
| [Uyar 2026](https://www.aliuyar.dev/math/acyclic-edge-coloring-counterexamples/) | Reported Lean proof of a list bound with codegree parameter, awaiting review. The universal specialisation is $4d$. | All against the universal specialisation. Smaller codegrees can give stronger results. |
| [Shen 2008](https://arxiv.org/abs/0803.1455v1) | $D+o(D)$, [withdrawn](https://arxiv.org/abs/0803.1455) for a proof error | No finite cutoff specified. Such a rate would eventually beat $K$. |
| Peng–Wu 2026, [ordinary](https://github.com/zxcipo753/asymptotic-acyclic-edge-coloring-conjecture), [lists](https://github.com/zxcipo753/asymptotic-list-acyclic-edge-coloring) and [conflict-free matchings](https://hexagonmath.org/2612.01071v1) | For each $\epsilon>0$, $\lfloor(1+\epsilon)D\rfloor$ for sufficiently large $D$ depending on $\epsilon$. Preprints, peer review and proofs not verified here. | No fixed crossover supplied. On their domain $K$ wins exactly if $\epsilon\ge(K+1)/D-1$. For $\epsilon=1$ their $2D$ wins from 4 wherever applicable. |
| [Wu–Peng 2026, Theorem 1](https://github.com/zxcipo753/power-saving-acyclic-edge-coloring) | $D+\lfloor D^{1-2^{-82}}\rfloor$ for $D\ge\lceil\exp(2^{500})\rceil$, ordinary only, preprint, proof not independently verified | None on the stated domain. No assertion below the threshold. |

If the KLS abstract were instead read as the literal real inequality, the integer comparison would use $\lfloor3.142d\rfloor+1$. Then $K$ would beat it only for $D=2,3$, tie at $4,5,6,7,9$ and lose at 8 and from 10 onward. The table uses the Main Theorem. Against the conjectured $D+2$, $K$ wins only at $D=2$ and loses for $D\ge3$.

For the ceiling-plus-one comparisons below 3.5, direct substitution through $D=12$ suffices. From $d=12$ onward $(3.5-3.142)d>4$, so $K\ge3.5d-2>3.142d+2$. For FLM, $K$ is an integer below $3.569d$ and for $d\ge5$ is at least one unit below it. For the benchmark $2D$ alone, $K$ is smaller at 2, equal at 3 and larger for all $D\ge4$. I found no verified publication of a general all-degree $2D$ theorem in the 2025–26 search. An asymptotic bound by itself gives no guarantee at a particular small degree.

[Uyar's proof audit](https://www.aliuyar.dev/math/acyclic-edge-coloring-counterexamples/) reports finite obstructions to conditional probability estimates in GKPT v9 Lemma 4 and FLM v1 Lemma 4.5, FLM's coupling (4.7), and KLS v1 Lemma 7 and Corollary 1. [Eriksson](https://github.com/lluiseriksson/acyclic-index-c55) also challenges the unordered witness count. These objections concern proof steps. They do not refute the proposed graph inequalities. No claim is made about the equivalence of every published and preprint proof, or that every smaller coefficient is wrong.

The contribution supported by this audit is a uniform, explicit list bound with preservation of an arbitrary old colouring. It improves the established $4d$ comparison across the entire domain. I found no established all-degree theorem dominating it, or earlier equivalent general list extension guarantee. The search does not establish priority. Stronger asymptotic claims, better graph-specific guarantees and the disputed smaller coefficients preclude an unqualified record claim.

## Verification and reproduction

The independently checked source is `Dec26Conjectures/D30A7List.lean`, SHA-256 `b41a89297ac5fe59b307874d27cc166a971afa3b992d548cd4f61aeb97629be6`. A fresh compile and replay on Lean 4.37.0-rc1 with Mathlib both exited successfully. There were no warnings. The only explicit option is `set_option Elab.async false` for sequential elaboration. Both public theorems print exactly `propext`, `Classical.choice` and `Quot.sound`. The module is self-contained apart from its imports. To reproduce in a configured checkout, use a fresh output directory at the front of the module search path for the replay.

```sh
out=$(mktemp -d)
mkdir -p "$out/Dec26Conjectures"
LEAN_NUM_THREADS=1 lake env lean -o "$out/Dec26Conjectures/D30A7List.olean" Dec26Conjectures/D30A7List.lean
lake env sh -c 'LEAN_PATH="$1:$LEAN_PATH" leanchecker -v Dec26Conjectures.D30A7List' sh "$out"
```

Independent Python checks tested the formula, strict threshold and one-less failure through $D=10,000$, plus the minimum-degree inequality through $d=200$. On all labelled four-vertex graphs with a fixed vertex removed, the check enumerated proper acyclic old colourings using three colours, set old lists to singletons, and searched for extensions with common or varying new lists. Each list scheme passed 272 cases. Larger tests inserted vertices into complete graphs with final maximum degrees 5, 7, 9 and 12. Leaf removal checked the two-class forests. Controls rejected missing and extra edges, a forbidden colour, adjacent repetitions and a two-coloured square. The same square with three colours passed. The finite checks support the interpretation. The general proof is the Lean argument.

The search covered [the conjecture issue](https://github.com/google-deepmind/formal-conjectures/issues/7886), [the coefficient issue](https://github.com/google-deepmind/formal-conjectures/issues/7928), [the formalisation and review discussion](https://github.com/google-deepmind/formal-conjectures/pull/7929), indexed articles, preprints, arXiv versions, the 55a ledger, OEIS, PALOMAR, GitHub repositories, code, issues and pull requests. [Results on graphs of order at most ten](https://github.com/lefttosolve2/open-math-agents/pull/398827) and [a fixed initial colouring on eight vertices](https://github.com/lean4human/L4H-20261222-202820-2831-AcyclicEdgeColouringConjecture/issues/2) have narrower hypotheses. High girth, forbidden subgraphs, bounded codegree and sparsity assumptions were kept separate. Search indexing and truncated trees limit coverage. External proofs and reported formal counterexamples were not independently replayed or refereed. No optimality, exhaustive priority, full solution or efficient algorithm is claimed.

