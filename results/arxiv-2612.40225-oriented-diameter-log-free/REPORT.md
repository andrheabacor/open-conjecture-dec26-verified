# A log-free minimum degree condition for oriented diameter in Hamiltonian graphs

**Partial result.** For a finite simple Hamiltonian graph of order $n\ge 3$ and minimum degree $\delta$, the conjectured bound holds whenever $(\delta+1)^2\ge512n$. A second theorem gives a flexible sufficient condition for a prescribed diameter. Neither result settles the unrestricted conjecture.

## The question

J. Chang, P. Dankelmann, S. Mafunda and Y. Zhang ask in [The maximum oriented diameter of bridgeless cubic graphs, Section 6](https://arxiv.org/abs/2612.40225v1) whether the following holds.

> For every simple Hamiltonian graph $G$ of order $n$ and minimum degree $\delta$,
> $\operatorname{od}(G)\le\left\lfloor 3n/(\delta+1)\right\rfloor$.

Orient each edge in exactly one direction. In a strong orientation every vertex can reach every other vertex. Its diameter is the largest shortest directed distance among ordered pairs, measured in arcs. The oriented diameter $\operatorname{od}(G)$ is the smallest such diameter over all strong orientations.

## The two results

In both theorems $G$ is finite, simple and Hamiltonian, $n=|V(G)|\ge3$ and $\delta$ is its minimum degree.

* **D30OD.hamiltonian_log_free** proves $\operatorname{od}(G)\le\lfloor 3n/(\delta+1)\rfloor$ if $(\delta+1)^2\ge512n$.
* **D30OD.restriction_criterion** proves $\operatorname{od}(G)\le k$ for any nonnegative integers $k,R,\ell$ satisfying all three conditions
  $$n<2^\ell,\qquad 3R\le k+4,\qquad n+52(k+1)+100\ell+260+2R\le R\delta.$$
  There is no additional $512n$ hypothesis in this theorem.

For instance, $n=4098$, $\delta=1992$, $k=5$, $R=3$, $\ell=13$ give equality in the degree condition. The second theorem gives diameter at most 5, while the conjectured upper bound is 6. These parameters occur in a Hamiltonian graph. On residues modulo 4098, join each vertex to the 996 closest vertices on either side.

## Proof outline

Direct a spanning cycle cyclically, so that every choice of chord directions gives a strong orientation. Use independent fair bits for the chords. If some ordered pair has distance greater than $k$, an initial segment of a shortest path gives a pair at distance exactly $L=k+1$.

Fix endpoints and order the candidate length-$L$ walks in advance. Use positions $0,3,\ldots,3(R-1)$. They exist by $3R\le L+3$, and the selected vertices on any shortest such walk are distinct. Any forward two-arc route between two of them would shorten the walk.

Put $t=\lceil5(L+2\ell+5)/2\rceil$. The degree hypothesis implies $R(\delta-2)\ge n+2L+20t$. Removing the cycle costs at most two neighbours per selected vertex. Excluding the walk edges costs at most $2L$ incidences. While the remaining sum of neighbourhood sizes exceeds $n$, two selected vertices have a common neighbour. Reserve the two corresponding edges as a possible forward shortcut and remove them at a cost of at most four incidences. This gives $5t$ edge-disjoint tests for each candidate with distinct selected vertices. Each succeeds with probability $1/4$ on fresh bits.

Use a second independent fair bit per unordered pair to decide visibility. If the endpoints are at distance $L$, the first eligible walk stays first among visible walks whenever all its edges are visible, an event of probability at least $2^{-L}$. Its tests avoid those edges. The expected number of completely hidden tests is $5t/4$ and there are at most $5t$, so the probability of at least $t$ hidden tests is at least $1/20$.

Conversely, for a fixed mask the visible bits determine the first visible walk. If at least $t$ of its tests are hidden, the probability they all fail is at most $(3/4)^t$. Counting the same event in both orders bounds the probability of distance $L$ by $20\cdot 2^L(3/4)^t$. After summing over $n^2$ ordered pairs the bound is strictly below one. This proves the criterion without assuming independence between pairs.

For the first theorem take $d=\delta+1$, $k=\lfloor 3n/d\rfloor$, $R=\lfloor(k+4)/3\rfloor$ and $\ell=\lfloor\log_2 n\rfloor+1$. When $\ell\ge26$, the hypothesis $d^2\ge512n$ implies $477n+(300\ell+948)d\le d^2$. Together with $k+2\le3R\le k+4$ and $kd\le3n<(k+1)d$, this gives the degree condition. For $\ell\le25$ the earlier sufficient condition $d^2\ge20n\ell$ follows directly. The file adapts the latter argument and the finite probability and graph preliminaries from NightN02a.

## Comparison with earlier work

| Earlier work | What it gives |
|---|---|
| [Chang, Dankelmann, Mafunda and Zhang](https://arxiv.org/abs/2612.40225v1) | The cubic theorem and subcubic results precede the broader conjecture in Section 6. |
| [Cochran and Wang](https://arxiv.org/abs/2409.06587) | An asymptotic result with a larger coefficient and an additive term. |
| [Ai, Chen and Feng](https://arxiv.org/abs/2611.03169), proof of Proposition 6.3 | Random shortcuts and a density estimate for bridgeless graphs. The proof has an important stronger implication explained below. |
| NightN02a, earlier Lean formalization | The sufficient condition $d^2\ge20n\ell$ is better for $\ell\le25$. The new threshold is better for $\ell\ge26$. The older file also contains a more flexible counting criterion. |
| [Q095](https://github.com/Matthew-Eucaristo/math-problems/blob/HEAD/docs/explore/q95.html), [AFTD](https://github.com/rainwangphy/aftd/tree/HEAD/lean/AFTD/Kb/Tcs), [nontheorems](https://github.com/nahatav/nontheorems/blob/HEAD/problems/arxiv-2612.40225-oriented-diameter.md) | A problem listing, helper lemmas on special cases, and finite computational evidence, respectively. |

**What was already implicit.** In the density proof of Ai, Chen and Feng, the paths in a common strong orientation satisfy $d(s+1)\le3n+\Theta$ for path length $s$, with $\Theta\le14436n/d+800\ln(n+2)+41720$. If this upper estimate is less than $d$, integrality gives $s\le\lfloor3n/d\rfloor$. Thus their proof already implies the exact bound for sufficiently large $n$ with $d^2\ge Cn$ for any fixed $C>14436$. This is a deduction from their intermediate estimate. At $d^2=512n$ even its first term exceeds $d$. The contribution here is the explicit 512 threshold for Hamiltonian graphs, the separate criterion and the proof by masking. No priority claim is made for the square-root scale.

**Why the older counting criterion does not subsume this result.** Take $q=2^{124}$, $n=512q^2=2^{257}$ and $d=512q$. Such a degree is feasible by taking the circulant with steps $\pm1,\ldots,\pm(d/2-1)$ and the antipodal matching. Here $d^2=512n$ and $k=3q$. The older tuple count requires $3R\le k+4$, $n+E+R\le R\delta$ and $n^R<(4/3)^E$. The first two inequalities force $R=q+1$ and $E\le510q-2$. But $(4/3)^2<2$, so $(4/3)^E<2^{257R}=n^R$. The new criterion works with $R=q+1$ and $\ell=258$. By contrast, at $q=256$ the older displayed logarithmic threshold fails while the older tuple count still works. Comparing only the displayed thresholds can overstate the gain at individual orders.

## Verification and limits

Independent compilation and kernel replay passed with Lean 4.37.0-rc1 and Mathlib. The source SHA-256 is `2445738118709ede18c7e3a424f85f19af606cfd6de81eba0034071856c5e72c`. Both headline theorems use only `propext`, `Classical.choice` and `Quot.sound`. See [the independent review](REVIEW.md) for checks and reproduction.

The proof leaves the general Hamiltonian case unresolved. It gives neither an unrestricted bridgeless-graph theorem nor an optimality claim for 512. The literature search is a snapshot as of 30 December 2026.
