# Geometric roots and binomial support for convolution squares

**Partial answer to [MathOverflow 515697](https://mathoverflow.net/questions/515697).** Two restrictions on a complex polynomial suffice in arbitrary degree. One concerns its roots, the other its nonzero coefficients. The unrestricted question remains open in this review. Both arguments use reduction modulo a prime.

## Question

For $A(x)=\sum_{i=0}^d a_i x^i\in\mathbb C[x]$ with $a_d\ne0$, the post defines

$$
H_A(x)=\int_0^x A(t)A(x-t)\,dt
=\sum_{i,j=0}^d \frac{i!\,j!}{(i+j+1)!}\,a_i a_j x^{i+j+1}.
$$

> Are these the only cases? That is, does $A\mid H_A$ in $\mathbb C[x]$ imply $A=cx^d$?

The [source text](https://api.stackexchange.com/2.3/questions/515697?site=mathoverflow&filter=withbody) gives both forms of $H_A$. The Lean definition `D30C1.convolutionSquare` uses the double sum. The integral identity has no separate formal proof here.

## What Lean proves

All names below are in the namespace `D30C1` in [D30C1.lean](../../Dec26Conjectures/D30C1.lean).

**Geometric roots.** Let $s$ be a finite nonempty index set, $n_i$ nonnegative integers, and $a,t,c$ nonzero complex numbers. Then `geometric_roots` proves

$$
A(x)=c\prod_{i\in s}(x-a t^{n_i})\quad\Longrightarrow\quad A\nmid H_A .
$$

The same exponent can occur many times. The exponents need not be consecutive. This statement requires all roots to be nonzero.

**What forces the obstruction.** Take $d=|s|>0$ and $A(x)=c\prod_{i\in s}(x-r_i)$ with $c\ne0$ and every $r_i\ne0$. If $A\mid H_A$, then `extremal_roots` applies to every valuation ring of $\mathbb C$ with prime residue characteristic $d+1<p\le 2d+1$. At least two **different root values** attain the largest multiplicative valuation, and some root has strictly smaller valuation. The comparison uses the valuation attached to that ring. It says nothing about ordinary complex absolute values.

**Binomial support.** Call $k$ occupied if $a_k\ne0$. If $\binom dk$ is odd for every occupied $k$, then `odd_binomial_support` proves $A\mid H_A\Rightarrow A=cx^d$. This allows zero roots and includes degree zero.

More generally, `binomial_support` proves the same implication for any prime $p$ satisfying both conditions below.

- For every occupied $k$, $p\nmid\binom dk$.
- If $p$ is odd, then for every occupied $k<d$, $p\mid\binom{2d+1}{d-k}$.

The test is on the positions of nonzero coefficients. Their complex values are unrestricted.

## Proof outline

Reverse and normalise $A$ to get $B(y)=\sum_{i=0}^d b_i y^i$ with $b_i=a_{d-i}/a_d$. Write $\beta(u,v)=u!v!/(u+v+1)!$. The lemma `reflected_sol` turns divisibility into the existence of a polynomial $Q$ with

$$
B Q=\sum_{i,j=0}^d W(i,j)b_i b_j y^{i+j},\qquad
W(i,j)=\frac{\beta(d-i,d-j)}{\beta(d,d)}.
$$

Here $B(0)=1$. Once the input coefficients and relevant weights lie in a valuation ring, coefficient comparison in increasing order puts $Q$ in the ring too. The equation can then be reduced to the residue field.

### Roots

Scale the roots by dividing by a root $r$ of largest multiplicative valuation. At a prime in the stated interval the weights are integral, and those with $i+j>2d+1-p$ vanish after reduction. The right side has constant term one, so the reduced $B$ has degree at most $2d+1-p<d$. If all roots had equal valuation, the product $\prod_i(1-(r_i/r)y)$ would retain degree $d$.

If $r$ were the only distinct root value of largest valuation, the reduced product would be $(1-y)^m$, where $m$ is its multiplicity. But the weighted square of this polynomial has value one at $y=1$. Indeed, each multiplication of the input by $1-y$ leaves that evaluation unchanged by the identity

$$
W(i+1,j+1)=W(i,j+1)+W(i+1,j)\qquad(i,j<d).
$$

Starting with the constant polynomial one gives the claim for all $1\le m\le d$. This contradicts divisibility by $1-y$.

Bertrand's postulate supplies a prime in the interval, and `exists_valuationSubring` supplies the valuation ring. If $t$ has valuation one, the geometric roots all have equal valuation. Otherwise the valuations of its powers are strictly monotone in the exponent, so a tie at the maximum requires equal exponents and hence equal roots. Each case contradicts `extremal_roots`.

### Coefficients

The identity in `ratio_choose` is

$$
W(i,j)\binom di\binom dj=\binom{2d+1}{i+j}\binom{i+j}{i}.
$$

Only pairs with $b_i b_j\ne0$ contribute. For those pairs the two binomial factors on the left are units by the first support condition. If $B$ is nonconstant, `Sol.reduce` rescales the variable so the coefficients are integral and a positive-index coefficient remains nonzero after reduction.

In characteristic two, symmetric off-diagonal terms cancel and the diagonal terms with $i>0$ vanish because $\binom{2i}{i}$ is even. At odd $p$ the numerator on the right factors as $\binom{2d+1}{i}\binom{2d+1-i}{j}$. For $i>0$ the second support condition kills the first factor, and symmetry handles $i=0<j$. In either case the reduced product is one. This contradicts the surviving nonconstant coefficient of the reduced divisor.

## Prior results and scope

| Source checked on 30 December 2026 NZDT | Overlap and distinction |
|---|---|
| [Question](https://mathoverflow.net/questions/515697), [answers](https://api.stackexchange.com/2.3/questions/515697/answers?site=mathoverflow&filter=withbody) and [comments](https://api.stackexchange.com/2.3/questions/515697/comments?site=mathoverflow&filter=withbody) | The post already gives prime-power indices $2d+1$, degrees $2^e-1$, and a real-root argument for real polynomials. The API returned no answers and one comment on differentiation. |
| Alexander Migita, [paper and code](https://github.com/migita/binomial-count-meromorphic-waves/tree/5d8cd5dcfcd1c22e3df82091bf826669cfc89957), [reduction](https://github.com/migita/binomial-count-meromorphic-waves/blob/5d8cd5dcfcd1c22e3df82091bf826669cfc89957/certificates/rigidity_572/proof.md) | The prime reduction, scaling at a largest root and residual degree bound are prior work. The repository reports computations through degree 572 and formalises the prime-index case. |
| [PmM5.lean](../../Dec26Conjectures/PmM5.lean) and [its report](../mo-515697-convolution-square/REPORT.md) | The published theorems cover each fixed even gap outside a finite exceptional set of primes, long runs of degrees and arithmetic progressions. This proof adapts the valuation and reversed-coefficient machinery. The present criteria impose conditions on the input at any degree. |
| [trureturing issue 25566](https://github.com/the-omega-institute/trureturing/issues/25566) | The single-nonzero-root evaluation with arbitrary multiplicity was already recorded. Here its reduced form rules out a unique distinct maximum even when other, smaller roots are present. |
| [formal-conjectures PR 12498](https://github.com/google-deepmind/formal-conjectures/pull/12498) | The proposed formalisation states the full question and leaves the proof open. |

The geometric-root result combines the degree bound with a separate obstruction that survives multiplicity. The support test is a shorter extension of the known modular argument, with the unit condition imposed only at occupied indices. No earlier explicit statement covering either full criterion was found in the searches described in [the review](REVIEW.md). Priority is uncertain.

These results give neither a classification in unrestricted degree nor a proof avoiding modular reduction. They establish no density estimate or new interval of fully settled degrees.

## Verification

Lean 4.37.0-rc1 with Mathlib compiled the file without warnings. The four headline theorems depend only on `propext`, `Classical.choice` and `Quot.sound`. The independently compiled module passed `leanchecker -v` replay. Both proof and review were carried out by AI.

SHA-256 of `D30C1.lean` is `71afba248211166e525612bde31024f7f9b383e66af2fce4bd0932978d1d43cb`.

To repeat the source check in the repository, run `LEAN_NUM_THREADS=1 lake env lean Dec26Conjectures/D30C1.lean`. See [REVIEW.md](REVIEW.md) for replay commands, independent controls and limits.
