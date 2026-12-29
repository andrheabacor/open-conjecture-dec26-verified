# Shifted Schur equations with one common addend: any number of equations, and negative shifts

**Verdict: proved, for the statements below.** They are our own extension of a known theorem. No paper we read poses them as a question. The result is modest and elementary.

Lean file: `PmA1.lean`, SHA-256 `6df9a3c9e2617348828eedc4d5c1e2b160247e84bd4e1faeffc4f0aadaf3a042`.

## Setting
Take a set C of integers, called *shifts*. For each shift c in C there is an equation `x_c + z + c = y_c`. The number z, the *addend*, is the same in all the equations. The two-colour Rado number of the system is the least N such that, however 1, ..., N are coloured with two colours, some z in 1..N has for **every** c in C a solution with x_c and y_c in 1..N and of the same colour as z. Variables may be equal.

**What was already known.** For two shifts -1 <= c <= k of equal parity the number is 4k+5, and for opposite parity no N works. This is Conjecture 4.2 of Vestal and Glackin (Congressus Numerantium 236, 2025). It was proved in Lean in LuminaBench/solved-conjectures, entry `shared-schur-addend` (2 December 2026), and again in Theorem 1.3 of Bakshi, Chandran and Nanoti, arXiv:2612.38934 (23 December 2026). **We do not claim that case.**

## What is proved (Lean 4, Mathlib, namespace `PmA1`)
Throughout, k is an integer with k >= -1.

1. **Any number of equations** (`forces_fullRange`, `isRado_of_subset`). If C contains k, and all its shifts have the parity of k and lie in [-k-2, k], the number is exactly 4k+5. One z serves all the shifts -k-2, -k, ..., k together.
2. **The lower end is exact** (`isRado_iff`). If k is the largest shift in C and all shifts have the parity of k, the number is 4k+5 if and only if no shift is below -k-2.
3. **Two equations, any c <= k of the parity of k** (`isRado_pair`). The number is
   - 4k+5 if -k-2 <= c;
   - 4k+5 + 3(-k-2-c)/2 if -3k-4 <= c < -k-2;
   - 2k+2-c if c < -3k-4.

   It is not monotone in c. For k = 2, c = -10 gives 22 but c = -12 gives 18.
4. **Opposite parity** (`not_forces_of_parity`). If C contains two shifts of opposite parity, no N works. This is the known parity colouring.

New compared with the earlier work: more than two equations, and shifts below -1.

Statement 1 does not follow at once from the two-equation case. That case gives a z for each pair, but the z may change with the pair. Nor is it enough that z serves the two extreme shifts. With k = 1, N = 9 and one colour class {2, 6, 8, 9}, z = 6 serves the shifts -3 and 1 but not -1.

## Idea of the proof
Put p = z-1 and n = k+1. Then z works exactly when its colour class has pairs at all the distances p-n, p-n+2, ..., p+n inside [0, 4n].

- **Upper bound, statement 1.** Only p = 0, p = 1 and p = m are needed, where m is the first point of the other colour. If all three fail, each gives a forbidden distance. Either two of these distances have opposite parity and shifting by either one reverses every colour, which Euclid's algorithm rules out, or a chain of four forced points gives a contradiction.
- **Upper bounds, statement 3.** Short forcing chains. The far range also uses the first point of the other colour.
- **Lower bounds.** With c = -k-2-2j, colour [k+2+j, 3k+3+2j] one way and the rest the other way. For j = 0 this is the known Burr-Loo colouring.

## Limits
- Pairs with both shifts below -1 are not covered.
- For three or more shifts, some below -k-2, we show only that the number is not 4k+5 (it is larger, or no N works). We give no exact value.
- Systems with a common sum instead of a common addend are not treated.

## Prior work and credit (searched 29 December 2026)
| Source | What it has | Relation |
|---|---|---|
| Vestal, Glackin, *A linear system involving the equation x1+x2+c=x0*, Congr. Numer. 236 (2025) 103-113 | Conjecture 4.2; the case with no shared variable. The last section says future work "could look at equations with c <= -1", or with more variables in each equation | origin of the setting; a direction, not a conjecture |
| LuminaBench/solved-conjectures, `shared-schur-addend` (2 December 2026), with Lean | proves Conjecture 4.2 | first proof we know of for two shifts with -1 <= c <= k |
| arXiv:2612.38934 (Bakshi, Chandran, Nanoti), Theorem 1.3 | proves Conjectures 4.1 and 4.2 | same two-equation case |
| Glackin, MSc thesis, South Dakota State University (2024) | by its abstract, a system of such equations has the Rado number of its hardest single equation | background; **only the abstract was read** |
| Burr and Loo (unpublished, quoted in Vestal-Glackin) | 4c+5 for one equation and its extremal colouring | our lower bound for statement 1 |
| arXiv:2603.28216 and related papers | one equation assigned to each colour | a different problem |

We found no earlier version of statements 1 to 3. That does not show that they are the first.

## Checks
- Lean: compiles with no errors or warnings. The five theorems named above use only the standard axioms `propext`, `Classical.choice`, `Quot.sound`. No `sorry`, `native_decide` or `set_option`. The compiled file was replayed with `leanchecker`.
- Separate Python program (`audit.py`), written from the definition:
  - Statement 1: all 255 shift sets it covers for k = -1, ..., 6 have least N equal to 4k+5. For k = 7 and 8 the full range was checked.
  - Statement 3: 69 pairs for k = -1, ..., 4, with c down to about -5k-12, and no mismatch. The published values 13 for shifts (0, 2) and 17 for (1, 3) come out too.
  - Controls: 60 sets with a shift below -k-2 are all avoidable at 4k+5; 4 opposite-parity sets are avoidable at N = 40.

## Not checked
- No human expert has reviewed the proof and no second proof checker was run. Mathlib itself was not replayed.
- The full text of the thesis could not be opened. Papers citing Vestal and Glackin were not searched systematically.

## Reproduce
In a Lean v4.37.0-rc1 project with a matching Mathlib: `lake env lean PmA1.lean` (a few seconds, 1 GB).
Python: `python audit.py self`, `python audit.py A 6`, `python audit.py B 4` (about 3 minutes), `python audit.py C`, `python audit.py F 8`.
