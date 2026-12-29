# Sharp gaps between trailing zeros in reverse-and-add (MathOverflow 519961)

## Verdict

**Question 3 of MathOverflow 519961 is solved, and the answer is yes: the bound 26 is sharp for every k >= 5.**
Explicit witnesses are given, and the proof is checked in Lean 4.

For k >= 28 we also prove that a trailing zero always comes back within 144 steps, and we list the possible waits.

- Question 2 (a conceptual reason for 26) is answered only in part, because the proof still contains a finite computation.
- Questions 1 (literature) and 4 (consequences for the 196 problem) are not answered. Nothing here is news about 196.

**Credit.** The gap theorem itself is due to Dimitar Petkov Dimitrov, who asked the question and gave a computer-assisted
proof. We formalise it and drop his digit-count hypothesis.

**Weight.** This is recreational number theory. The answer to Question 3 is a modest extension of Dimitrov's own method of
following the first and last few digits: it needs one good family of numbers and a finite check. The exact list of waits
takes a little more, namely two facts about carries that following the end digits alone does not give.

## Statement and source

Source: https://mathoverflow.net/questions/519961

Write T(m) = m + rev(m) in base ten, where rev reverses the decimal digits.

**Theorem (Dimitrov).** Let n = T(m) end in exactly k >= 1 zeros and have at least 2k+2 digits. Then T^j(n) does not end in 0
for j = 1, ..., S(k), where S(k) = 3, 8, 13, 21 for k = 1, 2, 3, 4 and S(k) = 26 for k >= 5.

**Question 3.** "Are the bounds sharp for every k >= 5, not only for the tested k?" The question reports witnesses for
k = 1, ..., 10, 12, 15 and 20.

**Answer.** Yes. For every k >= 5 and a >= 1 take

    m = 10^(2k+a) + 8*10^k - 1.

Then T(m) has 2k+a+2 digits and ends in exactly k zeros, the next 26 iterates do not end in 0, and the 27th does.

## What is proved in Lean

File `PmN03Fix.lean`, namespace `Dec26.PmN03Fix`, SHA-256
`c295db4b8c9b0dfb47be2f7a62b95e07c9ab7d13752df2f7ba174dcd6bd94398`.

A "wait" is the number of steps from T(m) to the first later iterate that ends in 0.

| Theorem | Plain English |
|---|---|
| `gap` | If T(m) ends in exactly k >= 1 zeros, none of the next S(k) iterates ends in 0. No digit-count hypothesis. |
| `gap_source` | The same with the hypothesis "at least 2k+2 digits", as Dimitrov stated it. |
| `question_three` | For every k >= 5 there are values T(m), with at least 2k+2 digits and as many more as you like, that end in exactly k zeros, show no trailing zero for 26 steps, and show one at step 27. |
| `family` | The explicit witnesses above, for all k >= 5 and a >= 1. |
| `attained_iff` | Some T(m) with D digits and exactly k trailing zeros attains the bound exactly when D >= 4, 8, 8, 12 (for k = 1, 2, 3, 4) or D >= 2k+3 (for k >= 5). So for k >= 5 it is never attained at the shortest length the question allows, 2k+2 digits. |
| `sharp` | For every k >= 1 the least possible wait is S(k)+1. |
| `eight_waiting_times` | For every k >= 28 the set of waits that occur is exactly {27, 36, 39, 45, 47, 61, 85, 144}. |
| `zero_returns` | For k >= 28 every T(m) ending in exactly k zeros does get another trailing zero, first at one of those eight times, so within 144 steps. |
| `threshold_28` | 28 is the smallest starting point from which the eight-element list is always right: a wait of 140 occurs at k = 27. |

The answer to Question 3, as it stands in the file:

```lean
theorem question_three {k : ℕ} (hk : 5 ≤ k) (N : ℕ) :
    ∃ m, N ≤ numDigits (T m) ∧ 2 * k + 2 ≤ numDigits (T m) ∧ EndsInExactly (T m) k ∧
      (∀ j, 1 ≤ j → j ≤ 26 → ¬ 10 ∣ T^[j] (T m)) ∧ 10 ∣ T^[27] (T m)
```

Here `EndsInExactly n k` means that 10^k divides n and 10^(k+1) does not, and `numDigits` counts decimal digits.

## Idea of the proof

Only a few digits at each end of the number matter, and the unseen middle can affect the leading digits only through a carry
of 0 or 1. For the family, ten steps after T(m) the number has the form 4677...6764, and from there a trailing zero
appears 17 steps later whatever the middle does.

For k >= 28, long runs of zeros protect both ends. The path splits only at a few steps, according to the carry out of the
middle. If T(m) starts with 11, the wait is 61. If it starts with 109, the successive carries decide:

| Carries out of the middle | Wait |
|---|---|
| 0 | 85 |
| 1, 0 | 47 |
| 1, 1, 0 | 27 |
| 1, 1, 1, 1 | 45 |
| 1, 1, 1, 0 (then 1 is forced), 1 | 36 |
| 1, 1, 1, 0, 1, 0 (then 1 is forced), 0 | 144 |
| 1, 1, 1, 0, 1, 0, 1, 1 (then 0 is forced) | 36 or 39 |

## Checks

- **Lean:** the file compiles with exit code 0 and no warnings. Each of the nine theorems depends only on `propext`,
  `Classical.choice` and `Quot.sound`. `leanchecker` replayed the compiled file with exit code 0. The hash was the same
  before and after.
- **Constructs:** no `sorry`, `admit`, `native_decide`, `axiom`, `unsafe`, `implemented_by`, `extern` or linter setting, and no
  hidden characters. One option is set, `Elab.async false`, to keep memory use low.
- **Python** (`check.py`, plain string reversal, not based on the Lean code):
  - The family: 576 cases, k from 5 to 74 and k = 150, 400, no failure.
  - Waits for k in {28, 29, 30, 35, 50}: 44,316 randomly built values T(m). A zero always came back, all eight waits were seen
    and no other.
  - Every row of the carry table above, and each forced carry, agreed with those same values. The last row gave 39
    (3,811 times) and 36 (346 times).
  - Negative controls: 499990000, which is not of the form T(m), returns after 3 steps; a wait of 140 occurs at k = 27; with 7
    in place of 8 in the family (a = 3, k = 5 to 19) the wait is never 27; and of 500 random numbers with at least 40 trailing
    zeros that were not built as T(m), 483 have a wait outside the list or longer than 144.
- **Second Python check** (`audit_core.py`, `audit_r2.py` and `audit_r2b.py`, written separately for the final audit with digit-list arithmetic):
  - The gap for every m below 300,000 and 20,000 long random m; 504 family cases; the lengths in `attained_iff` by trying all
    pair sums for k up to 40 (one or two middle digits only for k from 13 to 40); random and exhaustive waits for k >= 28. No failure.
  - Every row of the carry table, by following all possible end digits with the middle carry left free. The table came out the same.
  - Dimitrov's 13 published witnesses all return at step S(k)+1. With 7, 6 or 5 in place of 8 in the family (a = 4) the wait is
    never 27. With 9 in place of 8 it was 27 in all 25 cases tried, so 8 is not the only choice.

## Limits

- Base ten only.
- For 1 <= k <= 27 the full list of waits, and whether a zero must return at all, are not settled here.
- Parts of the proof are finite computations carried out by the Lean kernel.

## Corrections made in this version

A separate AI review of the previous version (SHA-256 `4763878d...7311`) found every theorem correct but one false sentence in
a comment. Both comment corrections it asked for are made:

1. The last line of the comment "The tree of carries" said the wait is "36 or 28". It is 36 or 39. The theorems always said so.
2. The same comment gave width 28 for both digit windows. The first has width 27.

Apart from these comments, only the namespace name changed. No definition, statement or proof was altered. A second,
separate AI audit then checked this exact file: its own compile and `leanchecker` replay, a line-by-line comparison with the
reviewed copy, the question fetched again, and new Python code. It found nothing left to change in the Lean file.

## Prior art, checked 29 December 2026

| Where | Result |
|---|---|
| MathOverflow 519961, through the Stack Exchange API | no answers |
| [Dimitrov's repository](https://github.com/dimitarpetkovdimitrov/196-palindrome-reverse-and-add-trailing-zeros) | source of the gap theorem; last push 24 December 2026; still lists sharpness for every k >= 5 as not proven |
| [TabNahida/LychrelF](https://github.com/TabNahida/LychrelF) | related work: a large collection on Lychrel problems, some of it using windows of end digits. Several notes read in full or in part, and 54 notes on decimal and related topics searched by keyword: nothing on waits between trailing zeros |
| [taco-jpg/p196-algorithm](https://github.com/taco-jpg/p196-algorithm) | related work on the 196 problem. Keyword search and README only: nothing on waits between trailing zeros |
| [ParthGoyalll/mirroradd](https://github.com/ParthGoyalll/mirroradd) | README only: counts images of one reverse-and-add step; a different question |
| [mizopl/lychrel-bases-50-98-146-proof](https://github.com/mizopl/lychrel-bases-50-98-146-proof) | README only: Lychrel numbers in other bases; a different question |
| preprints.org 202611.0575, which the review could not open | abstract only: about adding or subtracting the digit sum; a different map |
| GitHub repository, code and issue searches; about a dozen collections of solved problems (mostly by file name, some listings cut off); PALOMAR; web searches | nothing on this statement |

The first four rows and the last were checked again in the final audit. The other rows come from earlier checks on the same day.

No earlier proof was found. That means "not found", not "first".

## Not checked

- MathSciNet, zbMATH, Google Scholar, a direct arXiv listing, and older print sources.
- All of LychrelF and p196-algorithm. Both are large and were searched by keyword.
- No proof checker other than Lean's own kernel and `leanchecker` was used.
- The proof and this report were produced with AI assistance. No person has yet reviewed the definitions.

## How to reproduce

Lean 4.37.0-rc1 with Mathlib at commit `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`.

1. Place `PmN03Fix.lean` in a Lean project that has Mathlib and run `lake env lean PmN03Fix.lean`. It takes about one minute and
   1.8 GB of memory, and prints the nine axiom lines.
2. Run `python check.py`. It takes a few seconds.
3. Run `python audit_r2.py PmN03Fix.lean` and `python audit_r2b.py witnesses.txt`, the latter with Dimitrov's file. Together they take under a minute.
