# Independent review of the two-secant construction for Erdős 552

**All four gates passed on 30 December 2026. Publishable as a partial result.** Neither the general formula nor the unbounded-deficit question is settled. No Lean change is required. The [report](REPORT.md) states the hypotheses, overlaps and credits. No prime-density claim is included.

Reviewed SHA-256 of `D30E5.lean`

`1e462a036eb0ac2db6f81d77768c9c4b034ea2980a740ebca0b7c0b634f4b979`

1. **Kernel.** Independently compiled the source into a fresh object with Lean 4.37.0-rc1. Exit zero, no warnings, no forbidden constructs or option changes. The five printed declarations use only `propext`, `Classical.choice` and `Quot.sound`. Verbose `leanchecker` replayed `D30E5` and rejected an absent module. Source hashes agreed before and after. No previous verification logs were used as evidence.
2. **Fidelity.** Compared the [question](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/552.lean) and [Ramsey definition](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjecturesForMathlib/Combinatorics/SimpleGraph/Ramsey.lean). The star has $n$ leaves and copies are ordinary. Existence and monotonicity justify the infimum. The field construction gives $q\equiv1\pmod4$, $t$ even and $n+t+q=q^2$, excluding rounding or truncated subtraction errors. A separate Lean restatement checked both the combined quantifiers, with one prime above each bound working for all positive exponents, and the exact pair $(53936,54169)$. Both used the same permitted axioms.
3. **Independent computation.** A fresh standard-library Python program used homogeneous points normalised at the first nonzero coordinate, solved the polar line equations and tested every vertex for repeated nonreturning two-step endpoints. At $q=73$ it also compared every row against direct pairwise evaluation. It checked the order, complement degree and upper-bound parity arithmetic, the prime criterion through 233, and the norm construction for $N=0,1,2,3$ using prime factors below 50,000. Beltran's overlapping cases and a triangle passed. A four-cycle, a complete graph on four vertices, the false witness $a=66$ at 233 and reducing the leaf target by one were all rejected.

| $q$ | Leaves | Vertices tested | Minimum degree | Four-cycle found |
| --- | --- | --- | --- | --- |
| 73 | 5,216 | 5,288 | 72 | No |
| 89 | 7,784 | 7,872 | 88 | No |
| 113 | 12,596 | 12,708 | 112 | No |
| 233 | 53,936 | 54,168 | 232 | No |

4. **Prior art and significance.** The contribution identified here is a uniform lower witness for nonsquare orders at odd powers of arbitrarily large eligible primes. The parity bound, polarity graph, two-line method, specific bases and square orders have precedents. The report compares Parsons, Wu–Sun–Zhang–Radziszowski, Zhang–Chen–Cheng, Beltran, the earlier square-order theorem and Ameztoy. Also checked [Boza v2](https://arxiv.org/abs/2409.12770v2), [OEIS A006672](https://oeis.org/A006672), the [problem tracker](https://www.erdosproblemaday.com/problem/552), [Formal Conjectures issue and comments](https://github.com/google-deepmind/formal-conjectures/issues/785), related pull requests, [PALOMAR results](https://data.palomar-registry.org/api/v1/results?q=C4-star), web searches and public repository trees. The searches found no matching unbounded-prime result.

**Limits.** The review did not establish priority, audit a density argument, exhaustively enumerate arbitrary graphs, test nonprime fields in Python or independently verify every cited proof. It did not access the original problem site's comments or the full 1989 source. The Stack Exchange API robots file returned HTTP 400, so no Stack Exchange search was performed. The 1976 Parsons and 2017 Finite Fields results were compared through later accounts. Two large GitHub trees were truncated and repository-name searches were bounded. This is an AI review using the same Lean toolchain, with no human peer review.
