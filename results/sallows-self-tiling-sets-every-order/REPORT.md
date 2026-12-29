# Perfect self-tiling sets exist in every order

**Verdict: existence proved for every order n >= 1.** This replaces our earlier partial result (order 3 and n >= 345). Orders 1, 2, 3, 4, 9, 10 and 16 were already known. We found no explicit earlier set with connected pieces for the others; that is not a claim of being first.

Lean file: `PmP08.lean`, SHA-256 `741d843d3ab407e6e4be70fd3d1aa21e38125481099fc6feb0448f14085ddac2`.

## Definition and source
Lee Sallows, *On Self-Tiling Tile Sets*, Math. Mag. 85 (2012) 323-333, and *More On Self-Tiling Tile Sets*, Math. Mag. 87 (2014) 100-112. A self-tiling tile set (setiset) of order n is a set of n flat shapes, each of which can be tiled by smaller copies of the whole set, with one common scale factor. Comparing areas shows that the factor must be sqrt n. The 2014 paper calls a set *perfect* when its pieces are connected and distinct in shape. Reflected pieces are allowed.

What was open or missing in those papers: the 2012 paper ends with the "unsolved problem" of a flawless set of order 3. The 2014 paper gives sets of orders 6 and 8 only with some disconnected pieces (at least one of the six, and four of the eight), says "when it comes to orders 12 and 14, solutions are lacking completely", and notes that prime orders "will not work" for its rep-tile dissection method. Neither paper asks about every order at once; that question is our own wording.

An order-3 set was posted by user Grz in Math.SE question 5159194 (December 2026). That discovery is Grz's; we only prove that the posted set works, and we do not answer whether it was known before.

## Theorem (Lean 4, Mathlib)
```lean
theorem exists_perfect (n : ℕ) (hn : 1 ≤ n) : ∃ T : Fin n → Set ℂ, IsPerfectSelfTiling n T
```
`IsPerfectSelfTiling n T` says three things about the n sets:
- each is a *piece*: compact, equal to the closure of its interior, with nonempty connected interior, so pieces that fall apart or hang together only at a point are excluded;
- each one, enlarged sqrt n times, is exactly covered by one congruent copy of each of the n pieces, with disjoint interiors;
- no two have the same shape, even after scaling, moving and reflecting.

For n = 1 the statement is trivial. The theorem does not say "polygon"; the constructions use polygons, but that is not part of the formal statement.

## Idea
For n >= 4, work on a grid with cells 1 wide and 1/sqrt n high. Enlarging by sqrt n and turning by 90 degrees sends each cell to a block one cell wide and n cells high, so a vertical bar of m cells becomes an m by n rectangle. Sort the pieces into groups so that a group of m pieces fills an m by n rectangle, and choose the pieces so that each can be cut into bars, one of length m for every group of m pieces. Each enlarged piece then splits into one rectangle per group.

| Orders | How |
|---|---|
| 1 | trivial |
| 2 | two triangles from Sallows's 2012 family |
| 3 | Grz's three pieces |
| 4 to 9 | explicit pieces of 9 to 25 cells found by computer, checked by the Lean kernel |
| 10 to 128 | the group idea with number tables found by computer, checked by the Lean kernel |
| 129 and up | one formula, with groups of four and three |

Groups of different sizes are what gets past the factorisation needed by the rep-tile method, so prime orders cause no trouble.

## Limits
- Existence only. For large n the pieces are long and thin.
- Nothing is said about polyominoes on a square grid, which need n to be a perfect square.
- The construction is elementary. The new part is the combination of the grouping idea, the tables and the small explicit sets.

## Checks
- **Lean.** The whole file compiles with exit code 0 and no warnings. The theorem depends only on `propext`, `Classical.choice` and `Quot.sound`. No `sorry`, added axiom or `native_decide`. The only option set is `Elab.async false`, to save memory.
- **Kernel replay.** `leanchecker` replayed the compiled module of the whole file, exit code 0. It trusts the compiled Mathlib imports.
- **Separate Python** (`audit.py`, `audit23.py`), written from the definitions. It takes only the pieces from the Lean file and searches for the placements itself. Every order from 4 to 420: n pieces, equal area, connected, exact cell-by-cell cover of every enlarged piece, no two congruent under any isometry (exact second moments all differ). Orders 1009 and 1010: the same without the cell-by-cell drawing. Orders 2 and 3: exact arithmetic.
- **Controls.** Rejected at 12 orders each: a mirrored duplicate piece, a piece in two parts, a piece with one cell moved. A pair congruent only by a quarter turn is recognised. Flipped and shifted copies of all pieces are accepted. Wrong pieces fail at orders 2 and 3.

## Prior art (searched 29 December 2026)
| Order | Known before | Source |
|---|---|---|
| 2 | yes | Sallows 2012 |
| 3 | yes | Math.SE 5159194, no answers so far |
| 4 | yes | Sallows 2012; per Wikipedia, C. Dudley Langford asked about order 4 decades earlier, and examples found by Gardner, Wade E. Philpott, Maurice J. Povah and others were published by Gardner in 1977 |
| 9, 10, 16 | yes | Sallows 2014 |
| 6, 8 | only with some disconnected pieces | Sallows 2014 |
| 12, 14 | "lacking completely" | Sallows 2014 |
| 5, 7, 11, 13, 15 and from 17 up | no explicit set found | see below |

Sallows writes that his 2014 method makes sets from "almost any (non-prime) number of pieces". He gives no theorem and shows no order above 16, but some larger non-prime orders, such as squares, may well be within reach of his method. The clearest new content is therefore the orders he reports as missing or excludes, the prime orders, and the statement for all n at once.

Related earlier idea: Paul Stephenson's "rep-multiple tile sets" ([Math. Gazette 87 (2003) 154-157](https://doi.org/10.1017/S0025557200172389), with a follow-up in [98 (2014) 528-530](https://doi.org/10.1017/S0025557200008354)) are sets of shapes, each of which can be cut into copies of the shapes in the set, with repeats allowed. That is broader than using each piece exactly once. We read only the first page of each note; those pages make no statement about every order. The rest was not checked.

Searched: both papers, Sallows's website (last updated 2020), Wikipedia, titles of works citing either paper in OpenAlex, Stack Exchange, PALOMAR, GitHub and several collections of AI-assisted results, and web search. No all-orders statement was found.

## Not checked
Sallows's and Gardner's books, full texts of citing works, MathSciNet, zbMATH, paywalled journals. Two very large GitHub listings were cut short. Python did not cover every order above 420; Lean does. No outside person has reviewed this.

## Reproduce
In a Lean 4.37.0-rc1 project with Mathlib: `lake env lean PmP08.lean`. Then `python audit.py PmP08.lean 4 420`, `python audit.py PmP08.lean ctrl` and `python audit23.py` (needs numpy).
