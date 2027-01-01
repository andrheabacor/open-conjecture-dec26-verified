# Avoiding sums in every row and column

**Yes for the Update to [Math.SE 5154655](https://math.stackexchange.com/questions/5154655).** For every positive integer n, one can put 1 through n² exactly once each into an n by n grid so that no row or column contains three distinct entries a, b, c with a+b=c. The original question, which forbids collinearity at every slope, remains open in the sources checked.

## What was asked

AlephSquirrel posted the question on 18 November 2026. The [revision history](https://math.stackexchange.com/posts/5154655/revisions) places the following addition on 19 November UTC, retained in the 22 November edit. Quoted from AlephSquirrel under [CC BY-SA 4.0](https://creativecommons.org/licenses/by-sa/4.0/).

> **Update:** As a stepping stone to the full problem, I’m wondering if it’s possible to solve a simplified version where we only avoid $a+b=c$ in horizontal and vertical lines.

This is a separate question in the same post. Only the directions change. The original requires distinct a, b, c. In fact, the author's example puts 1, 2 and 4 in the same row. A pair x, 2x by itself causes no violation because the rule excludes using the same entry twice.

The distinction between the questions matters even at n=3. One of the verified examples is

|   |   |   |
|---|---|---|
| 2 | 6 | 7 |
| 9 | 1 | 5 |
| 8 | 3 | 4 |

All rows and columns pass, yet the diagonal from top right to bottom left has 7+1=8. This grid illustrates the limit of the construction. It says nothing against the existence of other grids satisfying the stronger condition.

## Proof

For 1 ≤ n ≤ 63 the proof supplies a separate grid for each n. Each label occupies 12 bits, read from the low end in row order. The union of the row masks must contain every label from 1 to n². With exactly n² cells, this forces a permutation. For each row and column with label set S, and every x in S, the checker requires the intersection of S and x+S to be contained in {2x}. Any forbidden sum x+y in S with y different from x would violate this test. Lean proves the test sound and checks each packed witness by kernel reduction.

For n ≥ 64, start with label (q−1)n+t in cell (q,t), using indices from 1. Write v(x) for the position of the lowest set bit of x and Bₖ(x) for bit k, starting at 0. Adding x to any integer toggles bit v(x), since x is an odd multiple of 2 raised to that position.

**First permute within rows.** Put K = 1+⌊log₂ n⌋ and m = 2(⌊n/4⌋+1). For 0 ≤ k < K form pairs (aₖ,bₖ) = (m+2k,m+2k+1), then exchange b₂ and a₃. The paired columns are distinct and lie in (n/2,3n/4]. In row q interchange each pair for which Bₖ(q)=1, then interchange column n with $a_{v(q)}$. Let T(q,j) be the original column of the label now at (q,j).

An untouched column has a constant nonzero residue modulo n. Column n and every bₖ have residues in (n/2,3n/4], whose pairwise sums reduce to (0,n/2]. In column aₖ the multiples qn are exactly those with v(q)=k. Two of them cannot add to a third with that valuation. The other residues are aₖ or bₖ according to bit k of the row number. Adding qn would have to preserve the residue and increase the row number by q, which toggles that bit. Thus every column is clear.

**Next permute within columns.** Use donor pairs (xₖ,yₖ). For k>0 take xₖ=4(⌊n/8⌋+k)+1 and yₖ=xₖ+2. Take x₀=8(⌊n/16⌋+1)+2 and y₀=x₀+4. These rows are disjoint, with 2(xₖ−1) ≥ n and yₖ ≤ n. The bounds for both sets of pairs follow from 8k+12 ≤ n for 0 ≤ k < K, using 8k+12 ≤ 2ᵏ for k ≥ 6 by induction.

For fixed k, the two donor rows have equal v and differ in just bit 1 if k>0 or bit 2 if k=0. Thus their column permutations can differ only at a pair whose two members agree in bit k. Pair 1 differs only in bit 0, and pair 2 has equal parity by construction. Consequently T(xₖ,j) and T(yₖ,j) agree in bit k.

In column j swap each donor pair when Bₖ(T(xₖ,j))=1. Then swap row 1 with xₖ for k=v(T(1,j)). The column sets are preserved. Row 1 and rows yₖ contain only labels greater than n²/2. Each untouched row q≥2 retains its original interval, whose two smallest possible summands already sum to more than qn.

Row xₖ now has low labels of valuation k and high labels from the two original donor rows. Two low labels cannot sum to another low of that valuation or reach a high label. Two highs sum above n². A low label is at most n, too small to bridge the gap between the two donor intervals. Within either interval the retained original column indices share bit k, which adding a low label would toggle. This excludes the last case. Every operation was a swap.

## Formal statement and verification

`N1P24.horizontal_vertical` gives a bijection from pairs of indices in Fin n to Fin (n*n) for every n ≥ 1. The displayed label is the value plus 1. Distinct summand positions give unequal labels by injectivity, and their sum is larger than either. Both directions quantify over every possible third position, including the two vacuous choices. Sizes 1 and 2 have no triples of distinct cells in a line.

`stripe_free` and `band_free` exclude the exceptional column and row sums. `layout` supplies the parameters and `Layout.solves` proves coverage and both line conditions. For the small cases, `verified` transfers the mask checks to the same conditions. The final bijection follows from coverage and finite cardinality.

Lean 4.37.0-rc1 compiled the source without warnings. Independent leanchecker replay succeeded. The headline theorem depends only on propext, Classical.choice and Quot.sound. Source SHA-256 was `ebef3ea17fbf5f8f721fd5dde712c0c16cdbe9bfd04a6c83ea75908b9c240104` before and after. An independent Python check tested every n from 1 to 130 and also 159, 191, 192, 255, 256 and 257. The universal conclusion comes from the proof.

## Prior work and limits

| Source | Relevance |
|---|---|
| [AlephSquirrel, Math.SE 5154655](https://math.stackexchange.com/questions/5154655) and [hexomino, Puzzling 141442](https://puzzling.stackexchange.com/a/141442) | The asker reports searches through 31. The puzzle answer handles 22 by computer and leaves the general case open. The Math.SE post had no answers at recheck. |
| [OEIS A000755](https://oeis.org/A000755) and [Avoiding configurations of small size in the square grid](https://arxiv.org/abs/2601.14465) | Geometric questions about selecting points. Here all cells must receive labels. |
| [Weak Schur numbers](https://www.sciencedirect.com/science/article/pii/S1570866718301680) | One partition into weakly sum-free classes does not provide two partitions into n equal classes intersecting pairwise across partitions in exactly one label. |
| [S. C. Locke, Sum-free graphs (2017)](https://intlpress.com/api/bgcloud-front/resource/pdf/volume/1805864450265657345-1805864450265657345-711ba46317d2ac13e4119addf1ddfc92.pdf) | A sum-free labelling of the rook graph would suffice and would also restrict bent paths. Its degree is 2(n−1), outside the paper’s low-degree guarantees for n ≥ 3. |

No earlier general solution or immediate standard theorem giving the Update was located as of 1 January 2027 NZDT. Historical priority is unproved.
