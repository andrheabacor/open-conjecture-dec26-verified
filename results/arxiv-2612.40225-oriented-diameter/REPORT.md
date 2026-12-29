# Oriented diameter of Hamiltonian graphs with large minimum degree

**Verdict: a partial result. The full conjecture is still open.**

> Direct every edge of a graph one way. The oriented diameter `od(G)` is the smallest possible longest directed distance. Chang, Dankelmann, Mafunda and Zhang ([arXiv:2612.40225](https://arxiv.org/abs/2612.40225), end of Section 6) conjecture that every Hamiltonian graph with `n` vertices and minimum degree `δ` has `od(G) ≤ ⌊3n/(δ+1)⌋`. We give a Lean-checked proof when `(δ+1)² ≥ 20·n·(⌊log₂ n⌋ + 1)`, so for `δ` of about `√(20 n log₂ n)` and above. The same bound holds for every connected bridgeless graph when `(δ+1)² ≥ 100·n·(⌊log₂ n⌋ + 1)`. In a documented search to 29 December 2026 we found no earlier proof of these ranges.

## What is proved

File: [Dec26Conjectures/NightN02a.lean](../../Dec26Conjectures/NightN02a.lean), namespace `NightN02a`. The full conjecture appears there only as a definition, `HamiltonianConjecture`. It is not claimed as a theorem.

| Theorem | Plain meaning |
|---|---|
| `conjecture_of_large_minDegree` | The conjecture holds when `(δ+1)² ≥ 20·n·(⌊log₂ n⌋ + 1)`. |
| `bridgeless_of_large_minDegree` | The same bound for every connected graph with no bridge, Hamiltonian or not, when `(δ+1)² ≥ 100·n·(⌊log₂ n⌋ + 1)`. |
| `conjecture_of_dense` | For each fixed `ε > 0`, it holds when `δ+1 ≥ εn` and `n ≥ 1600/ε⁴`. |
| `conjecture_of_dirac` | The bound holds for every graph with `δ ≥ n/2` on at least 54 vertices. |
| `conjecture_of_dirac_band` | It holds for all `n ≥ 3` when `δ ≥ n/2` and `5(δ+1) ≤ 3n`. |
| `orientedDiameter_le_five`, `orientedDiameter_le_four` | `od ≤ 5` for every graph with `n ≥ 3` and `δ ≥ n/2`; `od ≤ 4` when `n ≤ 2δ` and `n ≤ 2^(2δ−n)`. |
| `orientedDiameter_le_three_mul_sub_one`, `max_orientedDiameter_eq` | For `n = k(δ+1)` with `k ≥ 2` and `δ+1 ≥ (k+1)(3⌊log₂ n⌋+5)`, the largest value over Hamiltonian graphs is exactly `3k − 1`. |

## Idea of the proof

Direct the Hamilton cycle one way round, and every other edge by a coin toss. If a directed distance is too long, every third vertex on a shortest path gives a group of vertices with no short directed path between them. High degree gives such groups many common neighbours, which makes this unlikely. Adding up over all groups leaves a total chance below 1, so some set of coin tosses works.

## How this fits with earlier work

The method, random orientation with a union bound, is standard. This is a modest result.

- **[arXiv:2611.03169](https://arxiv.org/abs/2611.03169) (Ai, Chen, Feng)** is the closest work. It proves `3n/(δ+1)` plus a very large constant for all bridgeless graphs, and already uses random orientation for dense graphs. The new part here is having no added constant in the stated range.
- **The lower bound `3k − 1`** is in both arXiv:2611.03169 and the source paper. The new part of `max_orientedDiameter_eq` is the matching upper bound.
- **The range `δ ≥ n/2` was mostly known for large `n`.** [arXiv:1807.00032](https://arxiv.org/abs/1807.00032) gives diameter 2 once `δ ≥ n/2 + ln n / ln(4/3)`. The new part there is a narrow window just above `n/2`, plus explicit small `n`.
- **`nahatav/nontheorems` (GitHub, December 2026)** checked the conjecture by computer for every graph with `δ ≥ 3` on at most 11 vertices, and for further families. That is computation. On at most 11 vertices it overlaps `conjecture_of_dirac_band` only at `n = 10`, `δ = 5`.
- Earlier bounds with larger constants: [arXiv:2409.06587](https://arxiv.org/abs/2409.06587).

## Limits

- Small minimum degree is not covered. This includes `δ = 3` for Hamiltonian graphs that are not cubic, and everything below about `√(n log n)`.
- For `δ ≥ n/2` on 4 to 53 vertices, the bound is proved only in part: in the band of `conjecture_of_dirac_band`, and where `orientedDiameter_le_four` or `orientedDiameter_le_two_of_count` is strong enough.
- No human expert has reviewed this, and it is not a claim to be first. MathSciNet, zbMATH, Google Scholar and paywalled papers were not searched. One 2023 paper on bounding the diameter through minimum and maximum degree could not be opened.

## Reproduce

```bash
LEAN_NUM_THREADS=1 lake env lean Dec26Conjectures/NightN02a.lean
```

Lean 4.37.0-rc1: exit 0, no warnings, only `propext`, `Classical.choice` and `Quot.sound`. SHA-256:

```text
4fd6f44df6a9bf2e96bdc658485f37dcf8604f6cf796d454aee65fa08e28e416
```

A Claude run wrote the proof. A separate Claude run did the audit in [REVIEW.md](REVIEW.md).
