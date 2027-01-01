# Four distinct subindices in a finite group and an infinite group

**Full answer to Problem III(c).** In each of the two examples below the right lower and upper subindices are 2 and 5, and the left lower and upper subindices are 3 and 4.

## Question and conventions

M. H. Hooshmand, [*Subindices and subfactors of infinite groups and numbers*, §1.4, III(c)](https://arxiv.org/html/2604.08724v1#S1.SS4.p1.1.6), 9 April 2026, restates a question from his 2020 paper cited there as [19].

> Give some subsets of some (finite, infinite) groups such that all its sub-indexes are different (i.e., it has no any type of index stability).

The task asks for examples. We meet the stronger literal requirement of pairwise inequality. For fixed \(A\subseteq G\), let \(R\) consist of all \(B\subseteq G\) maximal under inclusion for injectivity of \((a,b)\mapsto ab\) on \(A\times B\). Use \((a,b)\mapsto ba\) for the family \(L\). Equivalently, the translates \(Ab\) on the right or \(bA\) on the left are pairwise disjoint and no further translate can be added. There is no requirement to cover the group.

| Side | Lower | Upper |
| --- | --- | --- |
| Right, \(AB\) | \(\lvert G:A\rvert^- = \inf_{B\in R}\lvert B\rvert\) | \(\lvert G:A\rvert^+ = \sup_{B\in R}\lvert B\rvert\) |
| Left, \(BA\) | \(\lvert G:A\rvert_- = \inf_{B\in L}\lvert B\rvert\) | \(\lvert G:A\rvert_+ = \sup_{B\in L}\lvert B\rvert\) |

## A group of order 32

Take \(G=C_{16}\rtimes C_2\) with multiplication
\[
(i,e)(j,f)=(i+9^e j\bmod 16,\ e+f\bmod 2).
\]
This is an action since \(9^2\equiv 1\pmod {16}\). Label a pair by \(i+16e\), where \(0\le i<16\) and \(0\le e<2\). Choose \(A=\{0,5,6,20,30,31\}\).

| Product | A smallest maximal B | A largest maximal B |
| --- | --- | --- |
| AB | {0,16} | {0,14,17,19,21} |
| BA | {0,16,27} | {0,22,26,27} |

The theorem `N1P19.finite_example` proves finiteness and the four exact bounds. The proof verifies the group laws and the four displayed witnesses. It branches on including or skipping each available translate. Including one removes every intersecting translate from both the remaining candidates and the previously skipped choices. At a leaf, a surviving skipped choice would enlarge the family. Otherwise the size must lie within the proposed bounds. The induction in `scan_sound` proves that every maximal family is covered.

## An infinite group

Take \(G\times\mathbb Z\) with the direct product law and \(A\times\mathbb Z\). Every translate is a full integer fibre over each point of the corresponding finite translate. Two translates meet exactly when their projections meet. Since \(A\) is nonempty, projection is injective on the labels of a disjoint family. If the projection admitted another disjoint translate, a lift with integer coordinate zero would enlarge the original family. Conversely, a maximal finite family lifts to a maximal family by using integer coordinate zero throughout. Thus projection preserves the possible cardinalities in both directions on both sides.

The theorem `N1P19.infinite_example` proves infinitude and the same four extrema. The proof quantifies over arbitrary subsets, so it also excludes infinite subfactors for this example.

## Related work and scope

Hooshmand and M. M. Yousefian Arani [report no example through order 27 in §4.1, III(c)](https://arxiv.org/abs/2310.03438). Their [GAP source](https://github.com/momoeysfn/Subindices/blob/main/examples/QsIIIc.g) illustrates a run through 24. We do not rely on that search. Hooshmand's [cyclic and k-index stability study](https://arxiv.org/abs/2607.08805) addresses a different question. Hooshmand and M. Kabenyuk [show that two-element subsets have matching left and right extrema](https://arxiv.org/abs/2610.39463). The present construction makes no claim to minimal order, classification or historical priority.

## Reproduction

With Lean 4.37.0-rc1 and the project's Mathlib environment, run `lake env lean Dec26Conjectures/N1P19.lean`. Both headline theorems print only `propext`, `Classical.choice` and `Quot.sound`. The independent review gives a second way to check the finite calculation.
