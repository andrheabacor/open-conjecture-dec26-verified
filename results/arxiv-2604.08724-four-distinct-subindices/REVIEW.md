# Independent review of Hooshmand III(c)

**All four checks passed on 1 January 2027.** The result fully answers the request for examples in [§1.4, III(c)](https://arxiv.org/html/2604.08724v1#S1.SS4.p1.1.6).

## Proof and statement

A fresh Lean 4.37.0-rc1 compilation finished without warnings. Both `N1P19.finite_example` and `N1P19.infinite_example` used only `propext`, `Classical.choice` and `Quot.sound`. No proof holes, forbidden constructs or option overrides were found. With the fresh object directory first on the Lean search path, `leanchecker -v Dec26Conjectures.N1P19` replayed the module successfully. An absent control module failed as expected. The source SHA-256 before compilation, after compilation and after replay was `6ab0ecc373c732cd451c257190540a8e1127d542c3b6ea63711a54554bb45bf3`.

The explicit group operations implement the stated action and direct product. `Direct` requires uniqueness of both coordinates, with true for AB and false for BA. `MaxDirect` tests every larger subset. For these nonempty sets, `direct_iff` and `maximal_iff` justify testing disjointness and the impossibility of extension. `Subindices` proves both endpoints occur and every maximal subset has a repetition-free enumeration within bounds. This suffices for the cardinal infimum and supremum. `Four` fixes the correct side and order of all four numbers. The projection argument handles arbitrary subsets of the infinite group.

## Independent enumeration

We built the multiplication table from the two coordinates and checked identity, inverses, associativity and noncommutativity. For each side we enumerated every subset B of size zero through five. Six translates of size six cannot fit in the group. We required exactly six times the size of B distinct products and rejected any family with a direct one-element extension. Independently we enumerated maximal cliques using the difference-set collision test. The two methods returned identical families, including all four displayed witnesses.

| Size of B | Right | Left |
| --- | ---: | ---: |
| 2 | 16 | 0 |
| 3 | 0 | 128 |
| 4 | 152 | 120 |
| 5 | 32 | 0 |
| Total | 200 | 248 |

These counts are independent computational checks. The Lean theorems certify the extrema. Controls included the whole group and singleton as fixed subsets, inversion exchanging sides, a direct but extendible singleton, the colliding pair {0,5}, and the failure of each minimum witness on the opposite side.

## Prior art

Both [2604.08724](https://arxiv.org/abs/2604.08724) and [2310.03438](https://arxiv.org/abs/2310.03438) listed only v1. The first marks III(c) open. The second reports a negative search in small groups. We checked the linked GAP example, relevant later papers, OpenAlex citations, PALOMAR, OEIS, Stack Exchange, GitHub repository trees, issues and pull requests, and repeated web searches for the paper identifiers, Hooshmand, subindices, subfactors, III(c) and four distinct values. Nearby results concern k-index stability, two-element sets and the right subfactor algorithm. We found no earlier solution. Producing one subset that separates both pairs and proving all maximal sizes are bounded is the substantive step. The infinite lift is elementary.

The search cannot establish priority. Two large GitHub trees were truncated and user listings and indexed searches were limited. We did not reproduce the earlier small-order exclusion or test minimality.
