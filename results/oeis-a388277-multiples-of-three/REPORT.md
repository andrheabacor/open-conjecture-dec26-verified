# A counterexample to Karttunen’s divisibility conjecture for OEIS A388277

**Disproved.** On 30 November 2026, Antti Karttunen wrote in [OEIS A388277](https://oeis.org/A388277), “Conjecture: All terms are multiples of 3.” An exception is

    k = 13251004376149173877215157354043875
      = 5^3 · 7^6 · 11^2 · 13^3 · 17^2 · 19 · 29^2 · 67 · 109 · 263^2 · 307 · 4733.

## Statement and proof

Let σ(n) and τ(n) be the sum and count of the positive divisors of n. For n > 0 put U(n) = σ(n)/gcd(σ(n),n), the numerator of σ(n)/n in lowest terms. The question is whether 3 divides every odd positive k with U(2k) ≤ τ(2k).

The displayed k is 1 modulo 2 and 1 modulo 3. Put n = 2k. For each prime power p^e exactly dividing n, its contributions to σ(n) and τ(n) are 1 + p + … + p^e and e + 1. Multiplying over the coprime factors, including 2, gives

| Quantity | Exact value |
| --- | ---: |
| n | 26502008752298347754430314708087750 |
| σ(n) | 82345899490555513538124633282048000 |
| τ(n) | 580608 |
| gcd(σ(n), n) | 496394552291639621540585414750 |
| σ(n)/n in lowest terms | 165888/53389 |

Thus U(2k) = 165888 < 580608 = τ(2k). This supplies an odd member of A388277 outside the multiples of 3 and disproves the universal assertion. The witness gives an upper bound on the least exception. Its minimality and the separate question about membership of every term of [A388269](https://oeis.org/A388269) after 1 remain outside this result.

## Source and scope

The [current entry in internal format](https://oeis.org/A388277/internal) was at revision 25, dated 30 November 2026, when checked on 1 January 2027 NZDT. Its title compares [A000005](https://oeis.org/A000005) with [A017665](https://oeis.org/A017665) at 2k. The latter also describes the sum of reciprocals, since pairing d with n/d gives ∑_{d|n} 1/d = σ(n)/n. Its formula for the numerator agrees with U. The entry’s comment compares [A388270](https://oeis.org/A388270) and [A000203](https://oeis.org/A000203) at 2k, equivalently τ(2k)·[A009194](https://oeis.org/A009194)(2k) ≥ σ(2k). The gcd is positive. [A388268](https://oeis.org/A388268) applies the inequality to its argument directly, and A388269 restricts that argument to odd numbers. In A388277 the parity condition concerns k and the test uses 2k. The other OEIS questions ask for a least exception and a subsequence inclusion.

## Formal verification

The Lean proof defines U by summing the actual divisor set and dividing by the gcd. Its membership predicate uses k % 2 = 1 on natural numbers, excluding zero. A private computation certifies σ and τ at 2k using prime powers and coprimality. The result connects the arithmetic functions to the divisor set.

* **N1P4.counts** proves the reduced numerator and divisor count at twice this k.
* **N1P4.counterexample** proves membership and failure of divisibility by 3.
* **N1P4.conjecture_false** negates the universal implication for all natural k.

A fresh Lean 4.37.0-rc1 compilation and leanchecker replay passed without warnings. Each theorem depends only on propext, Classical.choice and Quot.sound. The separate numerical check factored 2k, generated all distinct divisors, summed and counted them directly, and reduced the fraction using Euclid’s algorithm. Neither the discovery search nor the independent calculation is needed as an assumption in Lean.

To reproduce in a compatible Mathlib environment, compile the source as Dec26Conjectures.N1P4 with Lean’s -o option into a fresh module directory. Prepend that directory to LEAN_PATH and run leanchecker -v Dec26Conjectures.N1P4. For a standalone check use Python with SymPy and run arithmetic.py beside Giovanni Resta’s [table](https://oeis.org/A388277/b388277.txt) saved as bfile.txt.

## Earlier work

| Source | Scope |
| --- | --- |
| Karttunen and Resta, A388277 | The table gives 177 terms below 10^12. All 177 satisfy the test and are divisible by 3. The other link is an index concerning odd perfect numbers. |
| [Formal Conjectures issue 13247](https://github.com/google-deepmind/formal-conjectures/issues/13247) and [PR 13248](https://github.com/google-deepmind/formal-conjectures/pull/13248) | Both concern this exact conjecture. The issue proposes formalisation. The open PR defines the same predicate and proves membership for 3, 117, 135, 585 and 819. Its universal statement OeisA388277.three_dvd is marked open with a proof placeholder. Neither thread contained a solution. |
| [Open Math Agents review 236570](https://github.com/lefttosolve2/open-math-agents/issues/236570) and [proof](https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a388269.lean) | The proof puts odd harmonic and odd multiply perfect numbers in A388269. A later comment partially reduces a different inclusion from A388269 to A388277. The initial claim of prior settlement was withdrawn. |

No earlier disproof was located. Checking the arithmetic once k is supplied is elementary. The substantive step is finding a suitable k with enough cancellation while avoiding 3. The search does not establish priority.