# Perfect self-tiling sets of order 3 and of every order n >= 345

**Verdict: partial result.** Existence is proved for order 3 (the set is not ours) and for every order n >= 345. No other order is proved here.

Lean file: `PmN08Fix.lean`, SHA-256 `110028a444c2e09b863d16b65697f2790e1a89ed0e7fac8f00ce8669cd7ee02a`.
Status: compiles with no errors or warnings, standard axioms only, kernel replay passed (details under "Checks").

## Definition and source
Lee Sallows, *On Self-Tiling Tile Sets*, Math. Mag. 85 (2012) 323-333, and *More On Self-Tiling Tile Sets*, Math. Mag. 87 (2014) 100-112. A self-tiling tile set (setiset) of order n is a set of n planar shapes, no two similar, each of which can be tiled by smaller copies of the whole set, with one common scale factor. Comparing areas shows that the factor must be sqrt n. The 2012 paper requires the pieces to be distinct in shape; the 2014 paper drops that requirement and calls a set *perfect* when its pieces are connected and distinct in shape. We prove the stronger, perfect version, and also rule out pieces joined only at a point. Reflected pieces are allowed.

Prompted by Math.SE question 5159194, "Perfect Self-Tiling Set of Order Three" (user Grz, December 2026). It shows an order-3 set found by computer search and asks whether it is already known. **We do not answer that question.** We only prove that the posted set has the claimed property. For context, the 2012 paper ends by calling a flawless set of order 3 an "unsolved problem".

## Theorems (Lean 4, Mathlib)
1. `trio_perfect`: the three pieces posted by Grz form a perfect self-tiling set of order 3. The discovery is Grz's; only the formal proof is ours.
2. `exists_perfect_large`: for every n >= 345 a perfect self-tiling set of order n exists.

```lean
theorem trio_perfect : IsPerfectSelfTiling 3 trio
theorem exists_perfect_large (n : ℕ) (h : 345 ≤ n) : ∃ T : Fin n → Set ℂ, IsPerfectSelfTiling n T
```

In Lean, `IsPerfectSelfTiling n T` says three things about the n sets:
- each is a *piece*: compact, equal to the closure of its interior, with nonempty connected interior, so pieces that fall apart or hang together only at a point are excluded;
- each one, enlarged sqrt n times, is exactly covered by one congruent copy of each of the n pieces, with disjoint interiors;
- no two have the same shape, even after scaling, moving and reflecting.

Theorem 2 does not say "polygon". The construction uses polygons, as its explicit description shows, but that is not part of the formal statement.

## Idea
Work on a grid with cells 1 wide and 1/sqrt n high. Every piece has n cells, in two or three vertical columns. Enlarging by sqrt n and turning by 90 degrees sends each cell to a block one cell wide and n cells high. So a vertical bar of m cells becomes an m by n rectangle.

Write n = 4b + 3a with 0 <= a <= 3. Sort the pieces into b groups of four and a groups of three. The pieces of a group together fill a 4 by n, or 3 by n, rectangle. Column lengths are chosen so that every piece can be cut into b bars of length 4 and a bars of length 3. The enlarged piece then splits into exactly one rectangle per group, and each group fills its own. The column lengths also make all n pieces different in shape.

Sallows's rep-tile method needs all parts to have the same number of units, so n must factor, and he notes that "prime orders will not work" for it. Groups of two different sizes remove that restriction.

## Limits
- 345 is a convenient bound, not an optimal one. In exact computer checks (not in Lean) the same recipe also worked for every n from 293 to 344, and failed at 292.
- Apart from order 3, nothing is claimed in Lean below 345. Sallows shows sets of orders 2, 4, 9, 10 and 16, among others with disconnected pieces.
- The orders Sallows leaves without any solution, 12 and 14, are not settled here.
- The construction is elementary. The new ingredient is the mixed group sizes.

## Checks
**Lean.** The whole file compiles with exit code 0 and no warnings. Both theorems depend only on `propext`, `Classical.choice` and `Quot.sound`. There is no `sorry`, added axiom or `native_decide`. The only option set is `Elab.async false`, to save memory.

**Kernel replay.** `leanchecker` passed on the file cut into three consecutive modules at section boundaries, with only import, namespace, `open`, `variable` and option lines added. A script confirmed that the three parts join back to the exact original text. A second, separate audit repeated this with its own three-way cut of the same file and also passed. A single compiled module for the whole file was not replayed: writing it exceeded our 2 GB memory limit. The replay trusts the compiled Mathlib imports.

**Separate Python program**, written from the definitions, in exact arithmetic for the large orders:
- every n from 293 to 469, and n = 1009: n pieces, equal area, connected, simple polygons, pairwise incongruent under all isometries, groups fill their rectangles, bars cover each piece;
- n = 345, 347, 349 and 361: also a literal cell-by-cell check that every enlarged piece is covered exactly once;
- order 3 (floating-point coordinates on the 30-60-90 grid): each enlarged piece has exactly two tilings by the three pieces placed on that grid.

A second program (`audit.py`), written separately for the audit, finds the placements by search. It agrees for every n from 293 to 469 and for 700 to 711 and 1009, does the literal cell-by-cell check at 345, 347, 349, 353, 360 and 361, and confirms the order-3 result in exact arithmetic.

Controls: a duplicated group, a shifted label and a replaced label are all rejected; a mirrored piece and a quarter-turned piece are recognised as congruent; replacing the triangle by a second quadrilateral destroys the order-3 property.

## Prior art (searched 29 December 2026)
| Place | Result |
|---|---|
| Sallows 2012, 2014 and his website | No existence theorem for all large orders. The 2014 method covers "almost any (non-prime) number of pieces"; for orders 12 and 14 "solutions are lacking completely", and the sets shown or described for 6 and 8 have disconnected pieces. His website also describes Dale Walton's order-4 sets of triangles |
| Wikipedia, Delahaye's and Erickson's posts | No general existence result. Wikipedia lists only two methods, computer search and rep-tile dissection, and notes order-4 examples published by Gardner in 1977 |
| OpenAlex: works citing either paper (titles only) | No title suggesting such a result |
| Math.SE 5159194 | No answer; comments give no earlier order-3 set. The poster's linked repository holds only files for the order-3 set |
| arXiv and web search, GitHub issue search, PALOMAR | Nothing found on this statement |
| Public Lean and open-problem collections on GitHub | No matching file or folder name. Some very large listings came back cut short, so this is not exhaustive |

We found no earlier proof of theorem 2. That is not a claim to be first.

## Not checked
Sallows's book, the full text of the citing works, MathSciNet and zbMATH. Sallows was not contacted by us. Optimality of 345 was not studied.

## Reproduce
Lean v4.37.0-rc1 with Mathlib: `lake env lean PmN08Fix.lean`. Expected: no warnings, and the two axiom lists above. Our run took about 50 seconds and 1.9 GB of memory.

Python 3.10, standard library only: `python check.py A` (order 3), `python check.py ctrl` (controls and orders 82 to 344), `python check.py full 345 347 349 361`, `python check.py range 293 470`. Second program: `python audit.py three`, `python audit.py ctrl`, `python audit.py range 293 470`, `python audit.py lit 345 347 349 361` (the last needs NumPy).
