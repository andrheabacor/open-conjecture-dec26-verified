# Heron beanstalks are not always finite

**Verdict: DISPROVED (Question 1).** [MathOverflow 515749](https://mathoverflow.net/questions/515749) starts with {1, …, n} and repeatedly adds the area of any triangle whose sides are already present, whenever that area is an integer. Sides may repeat. It asks whether the largest value h(n) is finite for every n.

> We give a Lean-verified negative answer to Question 1 of MathOverflow 515749: the Heron beanstalk Hₙ is infinite for every n ≥ 3,649, and for every n ≥ 7,897 even if all three sides must be distinct. We found no earlier public proof or disproof in the sources searched on 27 December 2026.

## Why it works

There is an explicit set S of 250 positive integers, from 350 to 20,400. For every s in S, some triangle with all three sides in S has area exactly 840·s.

Scaling a triangle's sides by d multiplies its area by d². So if every element of d·S is in Hₙ, then every element of (840·d²)·S is too. That step repeats forever and the scales grow without bound.

- **Start at 20,400:** S is already present, so the growth begins at once.
- **Start at 3,649:** 1,706 explicit triangles build a common multiple D·S from {1, …, 3649}, where D has 83 digits. The same step then repeats. The original values in S do not all belong to H₃₆₄₉. Integer Heron areas are multiples of 6, so 84 of the 250 values can never enter it.
- **Distinct sides only:** a second set of 330 values, from 745 to 29,750 and with ratio 1,680, uses only triangles with three different sides. It can be reached from {1, …, 7897} with 2,284 explicit triangles.

Two of the 250 triangles:

| Sides | Area | = 840 × |
|---|---:|---:|
| 700, 910, 910 | 294,000 | 350 |
| 5,800, 6,660, 10,660 | 17,136,000 | 20,400 |

## Lean

- File: [Dec26Conjectures/M6Mo515749Codex.lean](../../Dec26Conjectures/M6Mo515749Codex.lean) (9,424 lines, 565,526 bytes)
- SHA-256: `491bbdd8e1bb0703f9b1354dd2a0262d44c8b325fd37c4cac20671944ab678ba`
- Lean 4.37.0-rc1, one thread: exit 0, no warnings, 54.1 s, 1.76 GB peak for the whole job. `leanchecker` replay exit 0.
- All 133 named theorems use only `propext`, `Classical.choice` and `Quot.sound`. No `sorry`, `native_decide`, custom axioms or `set_option`.

| Theorem (namespace `M6Mo515749Codex`) | Statement |
|---|---|
| `mathoverflow_515749_disproved` | some Hₙ is infinite |
| `not_all_finite` | it is false that Hₙ is finite for every n ≥ 1 |
| `infinite_for_all_ge_3649` | Hₙ is infinite for every n ≥ 3,649 |
| `scalene_infinite_for_all_ge_7897` | the same for n ≥ 7,897 with three distinct sides |
| `scaling_seed_840` | the 250-value set reproduces itself with ratio 840 |

## Limits

- **3,649 and 7,897 are not shown to be the smallest possible starts.** The least n with Hₙ infinite is unknown.
- Question 2, on the growth of h(n), is not fully answered.
- No human expert has reviewed this.
- The prior-art search had gaps. Some GitHub searches were incomplete, and OEIS does not allow automated search. This is not a claim to be first. Details are in [REVIEW.md](REVIEW.md).

## Credit

The question is by Philip Weiss. The self-scaling criterion was first formalised within this project by `M6-Claude` and extended by `M6b-Claude`. `M6-Codex` found the explicit sets, the smaller starts and the distinct-sides version. A separate Claude run did the audit.

[Formal Conjectures PR 12326](https://github.com/google-deepmind/formal-conjectures/pull/12326) (open on 27 December 2026) states that every Hₙ is finite, as an open question without a proof. This result refutes that statement.
