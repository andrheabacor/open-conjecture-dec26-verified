# Polynomials dividing their convolution square: every even gap (MathOverflow 515697)

## Verdict: PARTIAL
The question is still open. This note settles new infinite families of degrees, with complete proofs checked by Lean 4. It gives no counterexample and no proof for all degrees.

## The question
[MathOverflow 515697](https://mathoverflow.net/questions/515697). For a complex polynomial A of degree d, put

H_A(x) = integral from 0 to x of A(t) A(x-t) dt = sum over i, j of i! j! / (i+j+1)! · a_i a_j x^(i+j+1).

Every monomial c x^d divides its H_A. Are those the only polynomials that do? Call a degree d **rigid** if the answer is yes in degree d.

On 29 December 2026 the question had no answers and one comment.

## What is proved
Namespace `PmM5`, file `PmM5.lean`.

| Theorem | Plain meaning |
|---|---|
| `rigid_even_gap` | For each even g >= 0 there is a finite set S of primes such that, for every prime q outside S and every a >= 1, the degree d with 2d+1 = q^a + g is rigid. S depends on g only, not on a. |
| `rigid_run` | For each L, all but finitely many primes q have this property: for every a >= 1, the L+1 consecutive degrees starting at (q^a - 1)/2 are all rigid. |
| `exists_long_rigid_run` | There are arbitrarily long runs of consecutive rigid degrees, arbitrarily far out. |
| `infinite_rigid_modEq` | Every arithmetic progression contains infinitely many rigid degrees. |
| `infinite_rigid_dvd`, `infinite_rigid_not_primePow` | For every odd M, infinitely many rigid d have M dividing 2d+1; infinitely many rigid d have 2d+1 not a prime power. (Not new, see below.) |
| `rigid_of_oddPrimePow` | The known case: if 2d+1 is a power of an odd prime, d is rigid. Recovered here as a check. |
| `monomial_dvd_convolutionSquare` | The easy direction: monomials do divide their convolution square. Also a check. |

`Rigid d` says: every nonzero complex polynomial of degree exactly d that divides `convolutionSquare A` equals c x^d. `convolutionSquare` is the coefficient formula displayed in the question. The full question is equivalent to `Rigid d` for all d.

## How the proof works
1. **Reduce modulo q (Migita).** If 2d+1 = q^a + g with a >= 1, g even, 0 <= g < q, and d is not rigid, scaling and reducing at a place above q gives a nonconstant solution of a small "gap system" in characteristic q. The system depends only on g.
2. **Characteristic zero, seen modulo 2.** The weights of the gap system are 2^(i+j) g(g-1)...(g-i-j+1), divided by products of the odd numbers g-1, g-3, .... So at a place above 2 every weight with i+j > 0 becomes 0. The system then says B·Q = 1, so B is constant. Hence the gap system has no nonconstant solution in characteristic zero.
3. **Only finitely many primes.** If infinitely many characteristics had a solution, the product of those fields, divided by a suitable prime ideal, would give a solution in characteristic zero. That contradicts step 2.

The proof does not compute S or bound its size.

## What was known, and what is new (checked 29 December 2026)

| Source | What it has |
|---|---|
| The question, and [Migita's repository](https://github.com/migita/binomial-count-meromorphic-waves) (commit `5d8cd5d`; [Zenodo](https://doi.org/10.5281/zenodo.22944239)) | Rigid when 2d+1 is a prime power, and when d = 2^e - 1. The reduction in step 1 for every even gap g < q. Finite sets of exceptional primes for **g = 2, 4, 6**, by stored certificates. All d <= 572 by computer (573 also reported). The case 2d+1 prime is formalised in Lean there. |
| [formal-conjectures PR 12498](https://github.com/google-deepmind/formal-conjectures/pull/12498) | The statement only, without a proof. |
| [trureturing issue 25566](https://github.com/the-omega-institute/trureturing/issues/25566) | Restricted cases and notes, no proof of new degree families. |

**New, as far as these searches show:** the finite exceptional set for *every* even g, the long runs, and the statement for *every* arithmetic progression. "Not found" does not mean "first".

**Not new:**
- Step 1 is Migita's.
- `infinite_rigid_dvd` and `infinite_rigid_not_primePow` already follow from the known degrees d = 2^e - 1. There 2d+1 = 2^(e+1) - 1, and every odd M divides infinitely many such numbers.
- An earlier unpublished written argument from this same project (27 December 2026) already had the all-gaps statement and the idea of reducing the gap system modulo 2. It used resultants and also claimed a size bound for S. The present proof replaces the resultants by step 3 and is checked by Lean. Neither the bound nor that note's density claim is verified here. The Legendre (carry-counting) lemmas in the Lean file are adapted from that work.

**Why the long runs give genuinely new degrees** (written remark, not in Lean). A prime power P covers at most the four values P, P+2, P+4, P+6 of 2d+1 through gaps 0, 2, 4, 6. A long run would therefore need prime powers in at least about a quarter of its places. By the Brun-Titchmarsh theorem primes are too sparse for that once the run is long. Proper prime powers and numbers 2^e - 1 are rarer still, and stay away from most starting primes q.

The argument is short: once Migita's reduction is available, the rest takes about a page. It is a modest partial result, not a solution.

## Limits
- The question stays open.
- S is not computed, so the theorem does not certify any particular new degree.
- The question also asks for a proof that avoids reduction modulo a prime. This proof reduces modulo q and modulo 2, so it does not answer that.
- This method really does have exceptional primes. In an independent computation the gap system for g = 2 has solutions modulo 7 and 17, and for g = 4 modulo 5, 7, 11, 13, 23, 31, 43 and 353 (primes from g+1 to 400 tested). That does not make those degrees counterexamples.

## Verification
- SHA-256 of `PmM5.lean`: `0fb40c283fcb2e01b75f6c89f4124e95adbf479b1271404b71522f276e58aa65`
- Lean 4.37.0-rc1 with Mathlib: exit 0, no warnings, about 10 s, 1.6 GB. `leanchecker` replay: exit 0.
- All eight theorems use only `propext`, `Classical.choice` and `Quot.sound`. No `sorry`, `native_decide`, custom axioms or `set_option`.
- Lean also confirms that "`Rigid d` for all d" is equivalent to the statement in formal-conjectures PR 12498.
- Independent Python, exact arithmetic:
  - the coefficient formula agrees with the integral on 6 random polynomials, and the degree-1 remainder -a^3/6 in the question is reproduced;
  - degrees 1 to 4 are rigid by Groebner bases over the rationals; a wrong kernel is correctly reported as not rigid;
  - the reduction in step 1 holds in all 152 small cases and 3 larger ones, for random A; the wrong gap fails in 136 of 137 cases;
  - the gap systems for g = 2 and 4 have no solution in characteristic zero, while a control system with all weights 1 does.

## Not checked
Migita's Groebner computations and stored certificates; journals and closed databases such as MathSciNet and zbMATH; social media. No human mathematician has reviewed this. The proof and the audit were done by AI (Claude).

## Reproduce
In a Lean project with Mathlib: `lake env lean PmM5.lean`
