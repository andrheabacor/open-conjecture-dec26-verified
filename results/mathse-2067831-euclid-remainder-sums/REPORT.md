# Maximising the sum of Euclidean remainders

Given an integer c ≥ 0, one can find **all** optimal integer pairs 0 ≤ b ≤ a ≤ c using O(√c) score evaluations as c grows. A second result puts **every** positive winning index in a positive row n within 19 of n/φ, where φ = (1+√5)/2.

## Question and conventions

[thinkaboutit, Math.SE 2067831](https://math.stackexchange.com/questions/2067831), [CC BY-SA 3.0](https://creativecommons.org/licenses/by-sa/3.0/), asks, in part, “Is it possible to (without brute force) find a method that enables us to pick the values of $a$ and $b$” to maximise the sum from term three under a given cap? There is no closed-form or bit-complexity requirement. We understand “without brute force” to exclude exhaustive enumeration of the triangle. The method still compares a provably small set of candidates. At small caps the filter can admit the whole triangle.

The examples take the older term modulo the newer one, beginning with 9 mod 7 = 2. The printed formula reverses these operands. In each case stop at zero and extend the sum by zeros. The post specifies c ≥ a ≥ b without explicitly requiring nonnegative starts. We take the natural integer domain suggested by the examples. If arbitrary signed integers are allowed and residues lie in [0, |divisor|), the problem is unbounded. For m > 1 the starts (−1,−m) in the example order or (−m,−m−1) in the printed order already give first remainder m−1. The signed observation is outside Lean.

## Method for the example order

Set S(a,0) = 0 and for b > 0 let S(a,b) = r + S(b,r) with r = a mod b. Put t = max(1,⌈√c⌉).

1. Run through integers a from max(0,c−4t) to c.
2. Keep 0 ≤ b ≤ a satisfying |a²−ab−b²| ≤ 80t². Binary search the increasing function b ↦ b(a+b) for the first value ≥ a²−80t² and the first value > a²+80t². Use a+1 as the sentinel. Keep indices from the first threshold up to but excluding the second.
3. Evaluate S there and return any pair with the greatest score, retaining all ties if desired.

**Proof.** In namespace D30X13, bounds gives S ≤ a and |a²−ab−b²| ≤ 5d² if b ≤ a ≤ S+d. A quotient-one step preserves a−S and negates the form. For quotient at least two, b ≤ d and 2b ≤ a ≤ d+2b. The zero case is direct.

The theorem scaled_pair constructs t ≤ f ≤ 2t and 0 < g < f by advancing from (2,1) through consecutive Fibonacci pairs. Every multiple (kf,kg) has deficit 2k. Choosing k = ⌊c/f⌋ ≤ t loses less than f to rounding. Thus near_cap gives a feasible score at least c−4t. Every winner has a ≥ c−4t and deficit at most 4t. Every winner survives, so the restricted and global winners coincide. This is search_exact for any integer t > 0 with c ≤ t².

The theorem row_width bounds the distance between any two retained indices in a single row by 480 when c ≤ t² ≤ c+2t, as for the specified t. There are at most 481 indices per row and 4t+1 rows. Binary search and Euclidean division use O(√c log(c+2)) arithmetic operations as c grows. This is a mathematical consequence. Lean proves the region and width, without a verified implementation or bit-cost model.

For c = 10 the winners are (8,5) and (10,6), each scoring 6. For c = 100 the unique winner is (97,60) with score 93.

**Printed order.** For b < a the new terms begin with b and then zero. For b = a the score is zero. The maximum is max(0,c−1), attained at (c,max(0,c−1)). Theorems printed_recurrence and printed_best cover this reading, including c = 0.

## Uniform bound in a fixed row

[Clark Kimberling’s A049828](https://oeis.org/A049828) gives S(n,k) for 1 ≤ k ≤ n. [A049831](https://oeis.org/A049831) gives its row maximum. [Tiberiu Szocs-Mihai’s A261133](https://oeis.org/A261133) selects the largest index attaining it. Put α = 1/φ. For **every n ≥ 1 and every maximising k in 1..n**, D30X13Row.bounded_error proves

    |k − αn| < 19.

In particular the largest winner has ratio error < 19/n. The 38 slots from ⌊αn⌋−18 to ⌊αn⌋+19, clipped to 1..n, suffice. These consequences follow from the unnormalised inequality. No sharpness is claimed. The row theorem excludes zero. For the cap problem b = 0 ties at c ≤ 2 and cannot win for c ≥ 3 since S(3,2) = 1.

**Proof.** Write Q = n²−nk−k² and D = n−S(n,k). In D30X13Row, bounds and converse give |Q| ≤ 5D² and D² ≤ 4|Q| for 0 ≤ k ≤ n. The latter uses a doubled threshold in Lean. When 2k ≤ n, 4Q ≥ n². Otherwise a quotient-one step preserves D and |Q|. Between consecutive indices bracketing the root, Q changes by at most 3n. A positive trial index has |Q| ≤ 3n/2, with k = 1 available for n = 1. Thus fixed_row gives D² ≤ 6n and |Q| ≤ 30n for every winner. Now |Q| = |k−αn| (k+(1+α)n) and 1+α ≥ 8/5 give the bound.

## Earlier work

The [Stack Exchange API](https://api.stackexchange.com/2.3/questions/2067831?site=math&filter=withbody) capture of 30 December 2026 NZDT showed zero [answers](https://api.stackexchange.com/2.3/questions/2067831/answers?site=math&filter=withbody) and four [comments](https://api.stackexchange.com/2.3/questions/2067831/comments?site=math&filter=withbody). Dominik suggested consecutive Fibonacci starts at Fibonacci caps and decompositions into Fibonacci sums. The asker tested two Fibonacci caps. Another commenter asked about intervening values. None gave a general method. A subsequent direct API refresh was rate-limited.

Szocs-Mihai’s [Part IV](https://mathticks.blogspot.com/2011/01/discrete-connections-part-iv.html) gives convergence of the maximum divided by n to one and conjectures the positional limit. [Part XI](https://mathticks.blogspot.com/2011/05/discrete-connections-part-xi.html) also concerns restricted intervals. Robert Leshner, with OpenAI Codex, proved the A261133 limit in [PR 47297](https://github.com/lefttosolve2/open-math-agents/pull/47297), also submitted in [PR 52013](https://github.com/lefttosolve2/open-math-agents/pull/52013) and discussed in [review 317513](https://github.com/lefttosolve2/open-math-agents/issues/317513). His inequality |k−αn| ≤ D applies to every 0 ≤ k ≤ n. His trial argument gives D = o(n) for winners and hence convergence for any tie choice. Combining that linear estimate even with D² ≤ 6n gives only √(6n) directly. The quadratic comparison gives the uniform constant and the separate cap theorem certifies an exact short search. The limiting ratio is already known.

No matching search or uniform estimate was located. This is a non-exhaustive assessment without a priority claim.

## Checks

Lean 4.37.0-rc1 compilation and independent leanchecker replay passed for both sources. All eleven printed axiom lists contained only propext, Classical.choice and Quot.sound. There were no warnings, options or prohibited constructs. An absent module failed replay as expected. Independent direct sequence generation checked all caps through 1,000 including ties, both operand orders, the quadratic bounds, exact integer window tests and the displayed OEIS terms.
