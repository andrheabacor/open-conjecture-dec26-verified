# A fourth-step test for the earliest possible return of a trailing zero

**Partial result on [MathOverflow 519961](https://mathoverflow.net/questions/519961), Question 2.** Dimitar Petkov Dimitrov proved the gap by a finite computation. The result here identifies exactly which inputs attain it. The Lean proof also uses a finite computation.

## Statement

Let R reverse the ordinary decimal digits and let T(m) = m + R(m). Take a natural number m such that n = T(m) has at least twelve digits and ends in at least five zeros. Start counting at n, so x₀ = n and xⱼ₊₁ = T(xⱼ). Continue even at a palindrome.

**None of x₁ through x₂₆ ends in zero. The number x₂₇ ends in zero if and only if x₄ starts with 87 and ends with 78.**

In particular, the test identifies a first return at step 27. If the test fails, the theorem gives no date for the next zero and does not guarantee that one ever occurs.

The namespace is `Dec26.D30R1Diagnostic`.

| Lean theorem | Meaning |
|---|---|
| `diagnostic` | The statement above. The length and divisibility conditions apply to the image n. |
| `diagnostic_source` | The same conclusion for exactly k ≥ 5 trailing zeros and at least 2k+2 digits, as in the question. |
| `diagnostic_window` | The assertion also follows from the two permitted six-digit prefixes and a suffix of the form d00000, for a number of at least twelve digits. Here d is any decimal digit. |

The source asks in Question 2, “Is there a conceptual proof of the constant 26, instead of a finite-state computation?” The criterion isolates the exceptional branch. The proof checked by Lean does not meet the request to dispense with finite-state computation. Question 4 asks, “Does a result of this type tell us anything new about the 196 problem, or is it a local phenomenon of T?” No conclusion about a palindrome on the 196 orbit follows here.

## Why step four matters

Here is a pair of examples checked by ordinary decimal addition. Each image n has exactly five trailing zeros. The first six digits and the last six digits agree between the two examples at **every time from 0 through 3**, even though the middle digits differ.

| Seed m | Image n | Fourth iterate from n | Last digit at step 27 |
|---|---|---|---|
| 10000700099999 | 109999700800000 | 879999262999978 | 0 |
| 10000791099999 | 109999810800000 | 880000131999978 | 6 |

The shared pairs of six-digit blocks are `109999 / 800000`, `110007 / 799901`, `220005 / 499912` and `440000 / 999934`, in that order. Thus even the complete history of those blocks through step three cannot decide whether the return is at step 27. At step four, just two digits at each end suffice. Both sides matter. The second example ends in 78 but misses the return. With m = 10000399999 the fourth iterate is 879995599868, which starts with 87 but also misses the return. These examples are reproducible arithmetic checks, separate from the Lean theorems.

## How the proof works

1. In the addition producing n, the outside pair of digits of m must sum to 10. The next four pairs must each sum to 9 to keep producing zeros. The same sums at the leading end give the two possible prefixes, 109999 and 110000, according to the carry from further in. The last six digits are d00000. Twelve digits suffice for these two blocks to be disjoint.
2. For width w, write p and q for the leading and trailing blocks. Reverse each block at its full width, keeping padding. The next trailing block is the last w digits of q + Rw(p). The leading block is the first w digits of p + Rw(q) + c, where the unknown middle supplies c = 0 or 1. Keeping both choices can add spurious histories, but it retains every actual one.
3. The proof follows the blocks for four steps and partitions the resulting set by the two digits at each end. It keeps more than two digits internally while checking the consequences. In the 87 / 78 class every continuation avoids a trailing zero for another 22 steps and has one on the 23rd. In the complementary class every continuation avoids a trailing zero for another 23 steps. The first four steps were checked separately. This proves both directions.
4. The last four additions in the exceptional case illustrate the timing. The sum of the outermost digits at time 23 is 9 and its neighbour is too small to supply a carry. The sum becomes 18, then 9 after growth. Now its neighbour forces a carry. The sum becomes 10 at time 26, giving a zero units digit at time 27. This explains the last few steps. The finite verification establishes which earlier states lead there.

## Credit and scope

Dimitrov's [proof and code](https://github.com/dimitarpetkovdimitrov/196-palindrome-reverse-and-add-trailing-zeros/blob/36c671eb9ab10f7f3c66a96e26aa878b880f873e/PROOF.md) supply the bound and the method of following end digits. The earlier [sharpness result](../mo-519961-reverse-and-add-gaps/REPORT.md) proves sharpness for every k ≥ 5, classifies lengths, and gives eight possible waits for k ≥ 28. Its carry tree already singles out the branch with successive decisions 1, 1, 0 after the first step for the 27-step wait at large k. Its reversal and window lemmas are reused here.

The incremental contribution is a directly readable necessary and sufficient condition for **each** qualifying input, including those with only five through 27 trailing zeros. The previous existence and waiting-time results alone do not give this test. The computational method is a small adaptation of existing work. This is a modest refinement in recreational number theory. No claim of priority is made.

## Prior art checked on 30 December 2026

| Search | Finding |
|---|---|
| MathOverflow via the Stack Exchange API and Dimitrov's repository | No answer and one formatting comment. The program stops at the first possible return. I found no partition by the fourth iterate in the proof or verification programs. |
| [Tab Ye, LychrelF](https://github.com/TabNahida/LychrelF/tree/1f91d48035a049f706bf42ea06b998b23cc7f9bc) | [Copying trajectories](https://github.com/TabNahida/LychrelF/blob/1f91d48035a049f706bf42ea06b998b23cc7f9bc/docs/copy-budget.md) and [guarded comparison](https://github.com/TabNahida/LychrelF/blob/1f91d48035a049f706bf42ea06b998b23cc7f9bc/docs/guarded-comparison.md) already hide arbitrary middle data for finite times. The [28-pair test](https://github.com/TabNahida/LychrelF/blob/1f91d48035a049f706bf42ea06b998b23cc7f9bc/docs/decimal-palindrome.md) concerns palindrome visits during returns of matching pairs. These are different events. |
| [p196-algorithm, draft PR 532](https://github.com/taco-jpg/p196-algorithm/pull/532) and its [checkpoint](https://github.com/taco-jpg/p196-algorithm/tree/c5cd7f5e67c3f79422d379ee6ac6d1da0f351284/research/checkpoints/decimal-trailing-zero-profile) | Closely related. Includes carry-dependent spacing after three and four zeros, a first return at 61 under a long high-carry condition and actual-orbit restrictions. I found no general 87 / 78 test there. |
| GitHub searches by number, wording, digits and topic | Checked the sniper problems listing and issues, formal-conjectures including [PR 2415](https://github.com/google-deepmind/formal-conjectures/pull/2415), lean4human and Ranbaixin. Also screened file names in alvinhhh, meta1529-dev, anaxia-research, lefttosolve2, blakestone-x, 1337isnot1337, Matthew-Eucaristo, rainwangphy and whatssettled-data collections. The lefttosolve2 and blakestone-x recursive listings were incomplete. |
| PALOMAR results, OEIS index, web and arXiv searches | Related reverse-and-add orbits, other bases and carry methods. No earlier statement of this criterion located in the material checked. |

This search did not cover every branch, comment, paper, print publication, subscription database or unindexed result. It cannot establish global priority.

## Verification

The audited Lean source has SHA-256 `ad485b619eadfcc0577f47b0f1770735f726ad06aa6a15f57795cd27c8b29ab8`. Lean 4.37.0-rc1 with Mathlib commit `31ce06eaadf4a200c0e1407c5f10953cf606b8f8` compiled it without warnings. Both headline theorems printed precisely `propext`, `Classical.choice` and `Quot.sound`. An independent replay with `leanchecker` succeeded. This was an AI-assisted audit without human peer review.

To reproduce in a matching Lean project, save the source as `Diagnostic.lean` at the project root. Use the project root on the Lean search path for the replay.

```sh
LEAN_NUM_THREADS=1 lake env lean -o Diagnostic.olean Diagnostic.lean
LEAN_PATH=. lake env leanchecker -v Diagnostic
```

For an independent arithmetic check, compute each next integer by adding the decimal string read backwards to the original integer. Start at T(m), record the first and last two digits after four more additions, and collect all positive times through 27 at which the last digit is zero. The list must be exactly [27] for the joint signal and empty otherwise. The examples above exercise both outcomes.
