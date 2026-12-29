# Shifted Schur equations with one common sum: negative shifts, and three equations

**Verdict: proved, for the statements below.** They are our own extension of a known theorem, not the solution of a posed open problem. The result is modest: a finite case tree that works for all parameters at once. The version for every number of equations is **not** proved.

Lean file: `PmA2.lean`, namespace `Dec26.PmA2`, SHA-256 `45383b52d8a15196e75e0e50c78027888c9d97cafdb29d66eef4ffe04ae1ea83`.

## Setting
Take integers c and k, called *shifts*, and the two equations

`x1 + x2 + c = z`, `y1 + y2 + k = z`.

The sum z is the same number in both. The two-colour Rado number of the system is the least N such that, however 1, ..., N are coloured with two colours, both equations can be solved at once with all five numbers in 1..N and of one colour. Numbers may be repeated.

**What was already known.** For -1 <= c <= k of equal parity the number is 4k+5, and for opposite parity no N works. This is Conjecture 4.1 of Vestal and Glackin (2025). It was proved in Lean in LuminaBench/solved-conjectures, entry `shared-schur-output` (2 December 2026), and again in Theorem 1.3 of arXiv:2612.38934 (23 December 2026). **We do not claim that case.**

## What is proved (Lean 4 with Mathlib)
| Lean name | Statement | Status |
|---|---|---|
| `rado_common_sum` | k >= 0, -k <= c <= k, c and k of equal parity: the number is exactly 4k+5 | known for c >= -1; the part -k <= c <= -2 was not found elsewhere |
| `rado_common_sum_endpoint` | c = -k-2 (k >= 0): the number is exactly 4k+6 | not found elsewhere |
| `rado_common_sum_three` | -1 <= c1 <= c2 <= k, all of equal parity, **three** equations with the same z: the number is exactly 4k+5 | not found elsewhere |
| `not_forces_of_odd` | c and k of opposite parity: no N works | the known parity colouring, stated for all integers |

In plain English, for shifts that are all even or all odd: the known value 4k+5 stays the same when the smaller shift goes negative, down to -k. One step further, exactly one extra number is needed. When no shift is below -1, a third equation can be added without needing more numbers, provided its shift has the same parity as the others and is not larger than k.

The three-equation statement does not follow at once from the two-equation one. That one gives a z for each pair of equations, but z may change with the pair.

## Idea of the proof
- **Lower bounds.** Colour k+2, ..., 3k+3 one way and the rest the other way. This is the known Burr-Loo colouring; at c = -k-2 it also works for one more number.
- **Upper bound for c = -m < 0.** Call the colour of m red and let a be the least red number, so a <= m. The proof follows a fixed set of points given by a, m and k, and uses that 1 and a-1 are blue when a >= 2.
- **Case trees.** c >= 0: 4 leaves. Negative c: 5 leaves if a = 1, 20 if a >= 2. Endpoint: 1 and 2 leaves. Three equations: 100 leaves and 1556 forced steps.
- A SAT solver helped to find the trees. Lean checks every step, and nothing from the search is trusted.

## Not proved
- **All shifts together.** For all shifts c with -1 <= c <= k and the parity of k in one system, computation gives 4k+5 for k = -1, ..., 11 (plain search) and for k up to 29 (SAT solver, author's run only). There is no proof for general k.
- **Three or four shifts, some below -1.** Computation gives 4k+5 for all choices of shifts of equal parity in [-k, k] with largest shift k, for k up to 8 (plain search), and up to 13 for three shifts and 11 for four (SAT solver, author's run only). No proof.
- **This does not continue to every number of shifts.** For k = 4 the five shifts -4, -2, 0, 2, 4 together need 22, not 21.
- For c < -k-2 we give no formula. For c = -k-4 and k = 0, 1, 2, 3 the values are 8, 13, 17, 21.

## Prior work and credit (searched 29 December 2026)
| Source | What it has | Relation |
|---|---|---|
| Vestal, Glackin, *A linear system involving the equation x1+x2+c=x0*, Congr. Numer. 236 (2025) 103-113 | Conjecture 4.1; a proof when no variable is shared. The last section says future work "could look at equations with c <= -1" | origin of the setting; a direction, not a conjecture |
| LuminaBench/solved-conjectures, `shared-schur-output` (2 December 2026), with Lean | proves Conjecture 4.1; two equations, -1 <= c <= k | first proof we know of for that range |
| arXiv:2612.38934v1 (Bakshi, Chandran, Nanoti), Theorem 1.3 | proves Conjectures 4.1 and 4.2 | same two-equation range |
| Glackin, MSc thesis, South Dakota State University (2024) | many equations, but only with no shared variable | background |
| Our own companion result on the common **addend** system (`PmA1.lean`) | any number of equations, and negative shifts, for Conjecture 4.2's system | different system; neither result was derived from the other |
| Burr and Loo (unpublished, quoted by Vestal and Glackin) | 4c+5 for one equation, and the colouring | our lower bound |
| arXiv:2603.28216, LyLyTM/shiftedschur-lab | one equation per colour; a small census | related, no match |

We found no earlier version of the new parts. That does not show that they are the first.

## Checks
- Lean: compiles with exit 0 and no warnings. All four theorems use only the standard axioms `propext`, `Classical.choice`, `Quot.sound`. The one option set is `Elab.async false`, which only lowers memory use. The compiled file was replayed with `leanchecker`.
- Two separate Python programs, written from the definition, agree with every theorem on small cases: all admissible two-shift cases for k = 0, ..., 9 (author) and 0, ..., 7 (reviewer), and all three-shift cases for k up to 8 (author) and 6 (reviewer). Known values 5, 9, 13, 17 come out, and controls that should fail do fail.

## Not checked
- No human expert has reviewed the proof. Mathlib itself was not replayed.
- MathSciNet, zbMATH and papers citing Vestal and Glackin were not searched systematically. The thesis was read only in part.

## Reproduce
In a Lean v4.37.0-rc1 project with a matching Mathlib: `lake env lean PmA2.lean` (about 25 seconds, 2 GB).
