# The 256 missing ten-bit words of OEIS A379184

**Full answer to the length-ten question.** In the parity sequence [A379184](https://oeis.org/A379184), the ten-bit words that never occur are precisely those with

    w[0] = w[7]    and    w[2] = w[9].

The sequence begins at index 1. A word consists of ten consecutive terms in increasing order, with positions numbered 0 to 9. Overlaps are allowed.

## Question and attribution

Bradley Klee asked in [A379184](https://oeis.org/A379184), submitted on 17 December 2024,

> Can anyone prove the 256 missing words at L=10 are never found in unbounded searching?

Klee had already identified the pattern. In [Finding missing gems amidst chaos](https://community.wolfram.com/t/finding-missing-gems-amidst-chaos/24627), the [notebook](https://community.wolfram.com/uploads/short-url/fOnnZjZDI6cplmmi0JrBowLPcjO.nb) takes the bits in positions 0, 2, 7, 9 with weights 8, 4, 2, 1. It reports the four missing codes 0, 5, 10, 15. Their binary forms are 0000, 0101, 1010, 1111, exactly the two equalities above. Klee's [Go certificate](https://oeis.org/A379184/a379184_1.go.txt) separates these four positions from the other six. The contribution here is the proof that the observed omissions persist forever.

## Proof

Let b be [A379183](https://oeis.org/A379183). Its initial values are b(1) = 0 and b(2) = b(3) = 1. For n ≥ 4 put

    b(n) = n − b(b(n−2)).

The bit at n is b(n) modulo 2. Induction gives 0 ≤ b(n) ≤ n, with b(n) ≥ 1 for n ≥ 2. Indeed, for n ≥ 4 the index b(n−2) is between 1 and n−2, so the subtracted value lies between 0 and n−2.

**Seven-step lemma.** For every n ≥ 1, the difference b(n+7) − b(n) is either 0 or 7.

The first ten values are 0, 1, 1, 4, 5, 2, 2, 7, 8, 8. This gives the lemma for n = 1, 2, 3. For n ≥ 4 assume the result for all smaller positive indices. Write u = b(n−2) and v = b(n+5). By the lemma at n−2, either v = u or v = u+7. In the second case the lemma applies again at u, since 1 ≤ u ≤ n−2. In both cases b(v) − b(u) is 0 or 7. Subtracting the recurrence equations gives

    b(n+7) − b(n) = 7 − (b(v) − b(u)),

which proves the lemma.

**Exclusion.** If w[0] = w[7] at a positive start n, parity and the lemma force b(n+7) = b(n). This is impossible at n = 1. For n ≥ 2 the recurrence applies at n+2 and n+9. The two subtracted terms now agree, so b(n+9) − b(n+2) = 7. Hence w[2] and w[9] differ. This proves permanent absence. Positions 7 and 9 are fixed by positions 0 and 2 and the other eight positions are free, giving 2^8 = 256 excluded words.

**Completeness.** A finite certificate suffices for occurrence. The following Python calculation constructs the initial segment directly from the definition, using one-based indexing. It enumerates every ten-bit word and checks the entire complement of the observed set.

~~~python
from itertools import product
b = [None, 0, 1, 1]
for n in range(4, 15367):
    b.append(n - b[b[n-2]])
bits = tuple(x % 2 for x in b[1:])
seen = {bits[i:i+10] for i in range(len(bits)-9)}
all_words = set(product((0, 1), repeat=10))
missing = {w for w in all_words if w[0] == w[7] and w[2] == w[9]}
assert all_words - seen == missing
assert len(seen) == 768 and len(missing) == 256
assert len({bits[i:i+9] for i in range(len(bits)-8)}) == 512
~~~

The last new word, 0011111100, starts at 15,357 and ends at 15,366. All nine-bit words have occurred, so each omitted ten-bit word is irreducible in the sense of the OEIS question.

## Formal scope and independent checks

In the Lean namespace D30X15.Klee, **recurrence** gives exact subtraction for n ≥ 4, **seven** proves the lemma at every positive index, **absent** rules out both equalities together at every positive start, and **count** proves cardinality 256 by a bijection with eight bits. The finite occurrence witnesses above are outside Lean. There is no claim about longer words, other initial conditions, or the broader family in Klee's notebook.

The independent build and leanchecker replay succeeded with Lean 4.37.0-rc1. Each theorem uses only propext, Classical.choice and Quot.sound. Source SHA-256 is 0d4d01aa4b528f7542bdc2f73e0850de48eb0bfb79b02cb66dc95ae8f34738d0.

A separate zero-based computation of 100,000 terms matched all [76 integer values](https://oeis.org/A379183/b379183.txt) and [105 bits](https://oeis.org/A379184/b379184.txt) in the OEIS tables. It reproduced Klee's first word codes 420, 840, 657 and four-position codes 6, 8, 13. Each of the twelve observed four-position codes admitted all 64 fillings of the remaining six positions. Moving the sequence by one term, replacing the gap by six, or replacing the second equality by w[1] = w[8] failed the checks. Both individual equalities occur separately. The prefix ending one bit earlier contains only 767 distinct ten-bit words.

## Prior work checked on 30 December 2026, New Zealand time

| Sources | Finding |
| --- | --- |
| Official [integer sequence exports](https://github.com/oeis/oeisdata/commits/main/seq/A379/A379183.seq) and [parity sequence exports](https://github.com/oeis/oeisdata/commits/main/seq/A379/A379184.seq) | Checked every exported version available at the two paths, including comments, programs and references. One intervening tree ended at A378 and lacked the entire A379 directory. The two live OEIS records matched the latest exported revisions, 34 and 21 respectively, field for field. The editorial history endpoint is excluded by the site's crawler rules. |
| Klee's article, notebook, public replies, certificate and call-tree materials, and Wolfram's [Nestedly Recursive Functions](https://writings.stephenwolfram.com/2024/09/nestedly-recursive-functions/) | Klee asks for a proof. The sole public reply was editorial recognition. No proof of the seven-step lemma or permanent exclusion was identified. |
| [A005206](https://oeis.org/A005206), [A135414](https://oeis.org/A135414), [A163801](https://oeis.org/A163801), [A171587](https://oeis.org/A171587), [A379274](https://oeis.org/A379274), [A379275](https://oeis.org/A379275) | Related recurrences or parity words have different shifts or seeds. A171587's missing-word certificate concerns Hofstadter G. |
| Web and arXiv searches by both identifiers, initial terms, recurrence, missing gems, Klee, parity, missing words and nested recursion | No matching proof found. Related work on [generalized Hofstadter functions](https://arxiv.org/abs/2410.00529) and [perturbed Q-recursions](https://arxiv.org/abs/2603.29622) concerns other recursions. |
| Global GitHub code, commit, issue and pull request searches | No earlier solution identified. The sequence-specific Java hits implement the recurrence. Lean hits inspected for the identifiers contained unrelated numeric data. |
| [Mark Prizmic's repository](https://github.com/markprizmic1-source/oeis-conjecture-proofs), [Left to Solve](https://github.com/lefttosolve2/open-math-agents), [NOELOO6](https://github.com/NOELOO6), [lean4human](https://github.com/lean4human) | Checked repository listings, targeted code and paths. The commit search recovered the [known A300326 proof](https://github.com/markprizmic1-source/oeis-conjecture-proofs/commit/1e11a63fdab9e7ab83863c5a6e681423bdfd769f) as a positive control. Left to Solve's neighbouring A379181 files were also retrievable. The two target files were absent at the corresponding paths. |
| Other project and registry searches | Checked FlareZ123/sniper problems and issues, google-deepmind/formal-conjectures including PRs, alvinhhh/solved-conjectures, meta1529-dev/lean-math-results, anaxia-research/anaxia-radar, blakestone-x/math, 1337isnot1337/solved-conjectures, Matthew-Eucaristo/math-problems, rainwangphy/aftd, dsj1984/whatssettled-data, AAdityaisme/open-math-problem, Ranbaixin and PALOMAR. No matching result identified. |

The argument is elementary but requires an invariant on the underlying integers and induction at two different indices. The observed parity equalities alone do not establish equality of the integers. No earlier proof was located. Priority remains uncertain. Some broad result lists and repository trees were truncated, the Stack Exchange API was throttled, and unindexed material may exist. The source programs and notebook were read without execution. The billion-term experiment was unnecessary for this proof and was not repeated.
