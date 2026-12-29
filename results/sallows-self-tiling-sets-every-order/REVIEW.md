# Audit P08-r1: perfect self-tiling sets of every order, 29 Dec 2026

Audited: `PmP08.lean`, SHA-256 `741d843d3ab407e6e4be70fd3d1aa21e38125481099fc6feb0448f14085ddac2` (same before and after).

**Verdict: publishable.** No change to the Lean file. Wording changed only in the `REPORT.md` in this folder; use that copy, not the author's.

## Gate 1, kernel: PASS
- Own compile: exit 0, only the axiom line in the log (propext, Classical.choice, Quot.sound), peak 1868 MB.
- Own `.olean` of the WHOLE file (byte copy), then `leanchecker`: exit 0; `-v` shows the module was replayed; a made-up module name is rejected. Mathlib itself was not replayed.
- No sorry, native_decide, axiom, unsafe, linter suppression. One option (`Elab.async false`), declared. Two local macros are tactic abbreviations. Tables use `decide +kernel`, which adds no axiom.

## Gate 2, fidelity: PASS
- Read `TiledBy`, `IsPiece`, `SameShape`, `IsPerfectSelfTiling` against both Sallows papers (downloaded; text and pp. 107-108 as images). One common scale, one copy of each, reflections allowed, exact cover, disjoint interiors, connected, distinct. Lean is stricter (connected interior).
- Order-3 pieces: side lengths match the Math.SE post. Order 2: triangles 1, sqrt2, sqrt3 and 1, sqrt3, sqrt6, the right-angled case of Sallows's family.
- Docstrings claim no more than is proved. Harmless: the heading "Orders 10 to 49" uses bar tables only for some of these; the rest come from the second table type.

## Gate 3, independent Python: PASS
- `audit.py` takes only pieces from the file, finds placements by its own search. Orders 4 to 420 all pass with a literal cell-by-cell cover (`a2`-`a5.log`); 1009 and 1010 without the drawing. Non-congruence by exact second moments, valid for every isometry; no ties occurred.
- `audit23.py`: orders 2 and 3 in exact arithmetic.
- 36 negative controls rejected, 12 positive controls accepted, quarter-turn pair recognised.
- Own mistakes: my first positive control gave negative coordinates for wide pieces (false alarm at 25 and 49), fixed. The first search was too slow; I stopped those jobs, removed their leftover entries in the runner's `pids` folder, and rewrote it. All results quoted come from the final version, except that a comment and an unused variable were tidied afterwards (4 to 40 rerun, still fine).

## Gate 4, novelty and triviality: PASS, with limits
- Math.SE still has no answers. No all-orders result found in the papers, Sallows's site, Wikipedia, OpenAlex citing titles, Stack Exchange, PALOMAR, GitHub, the named collections or the web.
- Correction to the author's report: Sallows 2014 says his method works for "almost any (non-prime) number of pieces". So some larger composite orders may be within its reach, and the report must say so. It now does.
- Trivial or folklore? Elementary, but not folklore in my judgement: the source reports orders 12 and 14 as lacking, 6 and 8 only with disconnected pieces, and excludes primes from its method. Modest recreational-geometry result. This is a judgement, not proof of novelty.

## Not checked
Books, paywalled journals, MathSciNet, zbMATH, full texts of citing works. GitHub listings of `lefttosolve2/open-math-agents` and `blakestone-x/math` were cut short. Delahaye's and Erickson's posts: relied on earlier audits. The author's statement about exhaustive searches for smaller order 5 and 7 pieces was not checked and is left out of the publication copy.
