# Erdős 552, four-cycle versus star: exact values at squares of odd prime powers

**Status: partial result.** An exact formula is proved for an infinite family of star sizes, and one further value is proved.
Erdős's $100 question and the general formula are not answered. Everything below marked "Lean" is checked by Lean 4 with Mathlib
(file `PmE2Fix2.lean`, namespace `PmE2Fix`), using only the axioms `propext`, `Classical.choice` and `Quot.sound`.
The work was produced with AI systems. No human mathematician has reviewed it.

## Statement

R(n) = R(C4, K_{1,n}) is the least N such that every graph on N vertices contains a four-cycle, or its complement contains a star with
n leaves. Copies need not be induced. The definition has the same body as `graphRamsey` in google-deepmind/formal-conjectures (problem 552).

**Theorem (Lean, `odd_square_exact`).** Let s be an odd prime power, q = s^2, and let t be even with 2 <= t <= s + (q+1)/2. Then
R(q^2 - q - t) = q^2 - t.

| Lean name | Statement | Plain meaning |
|---|---|---|
| `odd_square_exact` | as above | An exact answer for a run of star sizes at each of q = 9, 25, 49, 81, 121, ... |
| `odd_square_two_values` | same range, t odd, t >= 3: q^2-t <= R(q^2-q-t) <= q^2-t+1 | Between those sizes only two answers are possible |
| `odd_square_lower` | R(q^2-q-t) >= q^2-t for every t from 0 to s+(q+1)/2 | The lower bound needs no parity condition |
| `beltran` | R(q^2-q-(q+7)/2) = q^2-(q+7)/2 for q = s^2 with s an odd prime power | A formula J. Beltran had for powers of certain base orders |
| `ramsey_582`, `ramsey_2320` | R(582) = 607, R(2320) = 2369 | The answers at the largest t reached for q = 25 and q = 49 |
| `ramsey_199` | R(199) = 214 | A case described as open by B. Stolzberg on 26 December 2026 |
| `odd_lower`, `boza_upper` | known bounds, proved again | Not new |

**About Beltran's conjecture.** On 27 December 2026 Beltran proved the formula at t = (q+7)/2 for the powers of eleven base orders,
by a written proof starting from computed examples. He also conjectured that every odd square q (q a prime power, as throughout) has a "base configuration", a special deletion
set on two lines. He noted that this would give the formula at t = (q+7)/2 for all of them. The formula itself is proved here for all odd prime-power squares, by a
different deletion. His conjecture about configurations is not settled here.

## Proof of the main theorem

**Upper bound (known).** Suppose a graph on q^2-t vertices has no four-cycle and minimum degree at least q. Counting two-step walks from a vertex shows
that it is q-regular. Both q and q^2-t are odd, so the degree sum would be odd, which is impossible.

**Lower bound.** Take the polarity graph of PG(2,q) for the form X X' - Y Z' - Z Y'. Let F be the subfield with s elements and g a nonsquare in F.
Delete the subplane P of all points with coordinates in F (q+s+1 points), and any t+1-s points of
W = {(x, g/2, 1) : x^2-g is zero or a nonsquare}. The set W has (q+3)/2 points.

1. P and W are disjoint: if x is in F, then x^2-g is a nonzero element of F, and every element of F is a square in the large field.
2. A surviving point sees at most one point of P, because the pole of a line through two points of P lies in P.
3. A surviving point sees at most one point of W, because W lies on a line whose pole (0,-g/2,1) is in P and is deleted.
4. A surviving absolute point (a, a^2/2, 1) sees no deleted point of W. Here a is not 0, because (0,0,1) is in P, and so is the absolute point at infinity. If it sees (x, g/2, 1), then 2ax = a^2+g, so
   x^2-g = ((a^2-g)/(2a))^2 is a nonzero square, unless a^2 = g, when the two points coincide.

So every remaining degree is at least q-1 and the graph has q^2-t-1 vertices. This covers s-1 <= t <= s+(q+1)/2. For t <= (q-1)/2, delete the
line at infinity and t+1 points (0,y,1) for which -2y is zero or a nonsquare. The ranges overlap.

**R(199) = 214.** The upper bound is a theorem of Boza, proved again in Lean. For the lower bound, Lean checks an explicit graph on 213 vertices with
1,499 edges, minimum degree 14 and no four-cycle. The graph is the polarity graph of PG(2,16) with 60 points deleted: two subplanes of 21 points exchanged by the
polarity, and a third block of 21 points, where any two of the three sets share one point. Deleting two subplanes at once was already done by Yu.

## What appears to be new, and what is not

- **Not found in any source checked:** the lower bound for (q+7)/2 <= t <= s+(q+1)/2 at all odd prime-power squares q, and so the exact values
  there for even t. For q = 25 the only value not already covered is t = 18. For q = 49 they are t = 30 and 32.
- **Not found in any source checked:** R(199) >= 214.
- **Known:** the upper bounds (parity: Zhang, Chen, Cheng and later Boza; R(199) <= 214: Boza); every even t from 2 to 2*ceil(q/4) for odd prime powers q >= 5 (Zhang, Chen, Cheng); t = (q+7)/2 for the powers of 9, 25, 29, 49, 73, ...
  handled by Beltran. For q = 9 every value in the family was known.
- **The ideas are not new separately.** Zhang, Chen and Cheng already select the deleted points by a square condition. Yu's note, which
  is about Erdős problem 85, deletes a subplane together with points of one line when q is a power of 4, and calls the single-subplane step earlier work. Hatala, Héger and Mattheus delete subplanes for the bipartite version of the problem.
  The new step is choosing the line and its points so that both devices work together for odd q. The proof is about a page long.
- "Not found" does not mean "first".

## Sources

| Source | What it gives |
|---|---|
| X. Zhang, Y. Chen, T.C.E. Cheng, Finite Fields Appl. 45 (2017) 73-85, Theorem 7 | R(q(q-1)-t) = q^2-t for odd prime powers q >= 5 and even t with 2 <= t <= 2*ceil(q/4). Read through a detailed public digest (plasma-ai/erdos) that quotes the theorem, not the paper itself. arXiv:2506.10477 quotes the limit with a floor. If the floor were right, slightly more values here would be new |
| J. Beltran, 27 Dec 2026, Mandrilsquad1441/erdos-resultados | t = (q+7)/2 for powers of eleven base orders, plus separate values |
| Y. Yu, 2 Dec 2026, doi:10.5281/zenodo.24738808 | q = 4^k: one subplane plus points of a line, and two subplanes |
| I. Hatala, T. Héger, S. Mattheus, Discrete Math. 344 (2021) 112320 | Subplane deletion for the bipartite Ramsey number of C4 versus stars |
| L. Boza, arXiv:2409.12770v2, Theorem 4 | R(m^2+3) <= m^2+m+4 for m = 2 mod 6, m >= 8, which gives R(199) <= 214 |
| I. Ameztoy, 28 Dec 2026, erdosproblemaday.com | Deletion sets made of points on two polar lines and the two poles have at most (3q+11)/2 points. The largest set used here is not of that kind. It has q+2+s+(q+1)/2 points, which is more when s > 3 |
| R. Pinho, 28 Dec 2026, doi:10.5281/zenodo.25705143 | Graphs for n = 39 to 43 only, so no overlap |
| B. Stolzberg, 26 Dec 2026, doi:10.5281/zenodo.25664087 | The abstract calls n = 146 and n = 199 open |

**Not read:** the full text of Zhang, Chen and Cheng; Parsons 1976; Monte Carmelo 2008; the 2025 survey of Chen, Zhang and Zhang; and M. S. Tligui's note "Five exact
Ramsey numbers for the 4-cycle versus stars" (25 Dec 2026, doi:10.13140/RG.2.2.29882.02249). Its five values are not public in any place
that could be read. They could include 199 or a small member of the family, but five values cannot cover the infinite family.

## Independent checks

Five separate Python programs, written at different stages by AI agents, built the graphs from the definitions. Two are included. `check_r3.py` tests
selected t, including the largest, for q = 9, 25 and 49, looks for four-cycles in the graphs left after deletion, and rebuilds the 213-vertex graph from its description with the same rows as
in the Lean file. `verify.py` gave these results:

- q = 9, 25 and 49: every t from 0 to the limit gives the right order and minimum degree at least q-1. For q = 121 seven values of t were
  tested, including the largest. Two of the other programs covered every t for q = 81. The deleted points are chosen at random from the allowed ones.
- The whole graph has no four-cycle, checked over all pairs for q = 9, 25 and 49. Deleting points cannot create one.
- Steps 1 to 4 of the proof hold at every surviving point for the full set W, for q = 9, 25, 49 and 121.
- Negative control: deleting one further point of the line breaks the degree bound (6 of 6 for q = 25, 16 of 16 for q = 49, 10 of 10 sampled for q = 121).
  For q = 9 no such point exists. The false claim of minimum degree q is rejected for all four orders.
- The 213-vertex graph passes. The same graph is rejected for n = 198, and 100 of 100 random single-edge changes are rejected.

These programs test the lower bounds only. The upper bounds are proved in Lean, and an earlier check found them consistent with OEIS A006672 up to n = 38.

## Limits

The bound t <= s+(q+1)/2 is the limit of this construction, not a proved limit. Every value here is at least n + sqrt(n), so nothing here bears on
Erdős's question whether R(n) <= n + sqrt(n) - c infinitely often for every c.

## Reproduce

- Lean v4.37.0-rc1 with the matching Mathlib: run `lake env lean PmE2Fix2.lean` inside a project that has Mathlib. It exits with code 0, prints
  nine axiom lines and gives no warnings. It needed 7 to 80 seconds, depending on load, and 1.3 to 1.7 GB of memory.
- `leanchecker` replayed the compiled file with exit code 0. A control with a missing module failed as it should.
- `Restatement.lean`, which imports the compiled file, restates the main theorem and the value at 199 without any Ramsey vocabulary (four vertices and four edges, or a vertex with n
  non-neighbours) and derives both from this file. Adjust its import line to where the file sits in your project.
- `python verify.py PmE2Fix2.lean 3 5 7 11` takes a few seconds, `python check_r3.py PmE2Fix2.lean` one to two minutes.
- The file uses no `sorry`, `native_decide`, added axioms or `set_option`. The 213-vertex graph is checked by `decide +kernel`, which is evaluation by the Lean kernel itself.

SHA-256 of `PmE2Fix2.lean`: `2ae9fcdc2be52783b1a4935ecb1ee514303299393aef213cceb65138ecdb06d8`

Earlier drafts had the same code and differed only in comments and the namespace name. One credited the formula itself to Beltran as a conjecture. Another said "all odd squares"
where only squares of odd prime powers are proved.
