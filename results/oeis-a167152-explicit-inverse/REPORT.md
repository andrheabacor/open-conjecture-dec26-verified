# An explicit inverse for the Angelini–Hasler digit-sum sequence

**Question 4 is solved.** For each prescribed value we can compute its unique positive index, with zero indicating absence, by a finite sum involving decimal digits. The same sum characterizes the indices whose values end in 9. A separate consequence is that this set of indices has no natural density.

## The question

Eric Angelini and M. F. Hasler, [OEIS A167152](https://oeis.org/A167152), 2 November 2009, [comment (4)](https://github.com/oeis/oeisdata/blob/19c2adf31d931db6f3e4110521247c57fb09e0a1/seq/A167/A167152.seq), ask

> Find an explicit formula for indices n where a(n) = m*10^k - 1.

Let $s$ be the decimal digit sum. Among all injections from the positive integers to the positive integers satisfying $a(n)=s(a(a(n)))$ for every $n\ge1$, take the lexicographically earliest one. This means that at each index its term is at most that of every valid infinite sequence with the same preceding terms. The proof constructs such a sequence and establishes uniqueness at positive indices. Index zero plays no part.

## A target-only formula

For any integer $x\ge0$ define
$$
F(x)=(1+(x\bmod 9))10^{\lfloor x/9\rfloor}-1,\qquad
T(x)=9q+d-1,
$$
where $x+1$ starts with decimal digit $d$ and has $q$ more digits. Thus $F(x)$ is the smallest nonnegative integer with digit sum $x$, and $T(x)$ is the largest $i$ with $F(i)\le x$.

Write $T^i$ for $i$-fold composition, with $T^0$ the identity, and $u_+=\max(u,0)$. Put
$$
R(x)=\left\lfloor\sum_{i=0}^{x-1}
     \frac{(T^i(x)-9)_+}{2^{i+1}}\right\rfloor,\quad
J(x)=[R(x)>R((x-1)_+)],\quad
B(x)=[J(T(x))\ \land\ F(T(x))=x].
$$
The empty sum is zero. The upper bound depends only on the input. Since $T(x)<x$ for $x\ge10$ and $T(x)=x$ otherwise, the sum may stop before the first argument below ten. All later terms vanish. This is an explicit finite formula with iterated digit operations. It uses no earlier values of $a$, no search for a preimage and no unknown stopping parameter. The separate recursive evaluator in Lean is proved equal to this sum.

For **any** integer $v\ge0$, use the first applicable row.

| Condition | $I(v)$ |
|---|---|
| $v<10$ | $v$ |
| $B(v)$ | $T(v)$ |
| $\neg J(v)$ | $0$ |
| $J(v-1)$ | $v-2$ |
| Otherwise | $v-1$ |

For every $n\ge1$,
$$
a(n)=v\quad\Longleftrightarrow\quad I(v)=n.
$$
Taking $v=m10^k-1$ answers the question for every $m\ge1,\ k\ge0$, including a restriction to single-digit multipliers if desired. With $k\ge1$, the last two rows simplify to $v-1$ whenever reached, since a two-step move always lands on a multiple of ten. For instance, $I(19)=18$, $I(29)=11$, and $I(39)=0$. The value 29 is already taken when index 28 is reached, so $a(28)=30$. Zero as input has no positive preimage. Lean also allows $m=0$ by truncated natural subtraction, which encodes target zero.

For **unspecified positive** $m,k$, the targets are exactly the numbers ending in 9. The entire set of indices is given by
$$
n=9\quad\text{or}\quad
\bigl(n\ge10\ \land\ (J(n)\ \lor\ (n\bmod10=8\ \land\ \neg B(n+1)))\bigr).
$$
Allowing $k=0$ in this existential version would include every positive index.

## Proof

Call $i$ a hit if some earlier positive index produced $i$. The known forward construction fixes 1 through 9. At $i\ge10$ a hit produces $F(i)>i+2$. A fresh index produces $i+1$, or $i+2$ if $i+1$ is already taken. The formal proof verifies injectivity, the digit equation and minimality against every valid continuation before using this construction.

Let $H(x)$ count hits through $x$. Reserve the outputs $F(i)$ of hits. There are $H(T(x))$ reserved values through $x$, since $F$ increases strictly. A fresh $i$ can skip only a reserved value. Indeed, if another fresh index had already produced $i+1$, it would have to be $i-1$ skipping $i$, contradicting freshness. Reserved values all end in 9, so no two are adjacent.

After removing those reserved values from the integers starting at 10, the remaining entries occur in consecutive pairs, a fresh index followed by its output. The first remaining entry is fresh, its output is the next remaining entry, and no earlier pair can reach past that output. Equivalently, when scanning in order there is at most one unfinished pair. Its indicator $P(x)$ stays unchanged at a reserved value and flips elsewhere. Counting complete pairs and reserved values for $x\ge9$ gives
$$
x-9+H(T(x))=2H(x)+P(x), \qquad P(x)\in\{0,1\}.
$$
Taking the integer half and expanding this relation gives $H=R$. Each inner floor may be postponed because $\lfloor (c+\lfloor y\rfloor)/2\rfloor=\lfloor(c+y)/2\rfloor$ for integral $c$. Thus $J$ detects hits, and $B$ detects reserved outputs.

A reserved value has preimage $T(v)$. All terms after 9 exceed their indices, so every other $v\ge10$ occurs exactly when it is a hit. Its fresh preimage is $v-1$ unless $v-1$ was hit, in which case the preimage is $v-2$. This proves the inverse. A hit always produces a value ending in 9. A fresh index at least 10 does so exactly when its residue is 8 and its successor is unreserved. This proves the index test.

## Supplement: no natural density

Let $C(x)$ count the positive indices $n<x$ with $a(n)\equiv9\pmod{10}$. For every natural $N$ there is $M>N$ such that the counts on $[100M,110M)$ and $[300M,310M)$ are $5M$ and $6M$ in some order.

Take $e=10N+8$, $M=10^e$ and $i=9(e+2)$. Across the first interval $T(n-1),T(n),T(n+1)$ all equal $i$, and across the second all equal $i+2$. Neither interval has a reserved successor. With the constant bound denoted by $t$, the test becomes “$R(t)+n$ is odd or $n\bmod10=8$”. Since $10$ divides $i$, $T(i+2)=T(i)$ and the count identity yields $R(i+2)=R(i)+1$. The selected parity therefore switches. Residue 8 adds one index per ten in exactly one of the two intervals.

A natural density $r$ would give $|C(x)-rx|\le x/1000$ for all sufficiently large $x$. At the four endpoints this bounds the difference between the two interval counts by $(100+110+300+310)M/1000=0.82M$, contradicting the difference $M$. This concerns the **index set** for arbitrary positive multipliers and exponents. It makes no claim about the density of the image of $a$ or about one fixed pair.

## Formal results

| Declaration in D30X4 | What is certified |
|---|---|
| `exists_sequence` | Existence with the original infinite-prefix minimality condition. |
| `least_digits`, `cut_digits` | The stated decimal forms of $F$ and $T$, the latter given a leading digit and remainder. |
| `short_sum`, `fastRank_eq` | Truncation at any iterate below ten and equality of the efficient evaluator with the finite sum. |
| `jump_correct` | The jump criterion is equivalent to an earlier occurrence in any sequence satisfying the specification. |
| `inverse_formula`, `question_four` | The inverse equivalence at every positive index for all natural targets, then for the requested expression. |
| `all_indices` | The index-only equivalence for positive $m,k$. |
| `Density.bands`, `Density.no_density` | The two half-open interval counts at arbitrarily large scales and the failure of a limiting density. |

## Prior work and credit

| Source | Scope |
|---|---|
| [Angelini’s note with Hasler’s reply](https://oeis.org/A167152/a167152.pdf), [A167153](https://oeis.org/A167153), [A167154](https://oeis.org/A167154) | Examples, omitted values and changes of parity. The A167152 entry gives a forward rule depending on earlier terms. |
| [Left to Solve A167152](https://lefttosolve.com/p/oeis-a167152), [@pat198707’s proof](https://github.com/lefttosolve2/open-math-agents/pull/111509), [scope review](https://github.com/lefttosolve2/open-math-agents/issues/323551) | The accepted theorem handles the two possible outputs at a fresh index. Its hypothesis explicitly refers to prior occurrences. |
| [Left to Solve A167154](https://github.com/lefttosolve2/open-math-agents/blob/8cd3f96479d224255207dcff19e51bc18eebb742/proofs/oeis-a167154.lean), [earlier NOELOO6 proof](https://github.com/NOELOO6/lean-conjecture-proofs/blob/ef8aec4344/solutions/A167154.md), [priority correction](https://github.com/lefttosolve2/open-math-agents/issues/341941) | Construction and gaps between omissions. The earlier argument bounds the gaps by two or three. Neither supplies the finite count eliminating prior occurrences. |

The proof through `lex_first` adapts the [A167154 statement](https://github.com/lefttosolve2/open-math-agents/blob/8cd3f96479d224255207dcff19e51bc18eebb742/statements/oeis-a167154.lean) and proof by @retiredrats, proof blob `6891974a9f815be872c3226439acc2118acb2ff6`. Credit for the original problem goes to Eric Angelini and M. F. Hasler. Changes include imports, namespace, tactics, documentation and removal of the parity-gap argument. The contribution here is the hit count, explicit inversion, index test and density consequence.

[Left to Solve](https://lefttosolve.com) · Copyright 2026 Guillaume Baud and the Left to Solve contributors. Adapted code is under the [Apache License, Version 2.0](https://www.apache.org/licenses/LICENSE-2.0). Redistribute the adapted source with the full [licence](https://github.com/lefttosolve2/open-math-agents/blob/8cd3f96479d224255207dcff19e51bc18eebb742/LICENSE) and [notice](https://github.com/lefttosolve2/open-math-agents/blob/8cd3f96479d224255207dcff19e51bc18eebb742/NOTICE), retaining the attribution and change notice.

## Verification and limits

On 30 December 2026 both modules compiled independently with Lean 4.37.0-rc1 and Mathlib, without warnings. Fresh objects replayed successfully in `leanchecker`. All eleven public theorems reported only `propext`, `Classical.choice` and `Quot.sound`. No prohibited constructs or option overrides were found. To repeat the formal check, compile `Dec26Conjectures.D30X4` first and `Extension` second, placing the new object directory first on `LEAN_PATH`. Replay each module with `leanchecker -v` and compare its source hash before and after.

| Source | SHA-256 |
|---|---|
| `D30X4.lean` | `4b74f299a5dd867a1d359357fc4cfd032719a70ef94689f9ea48c6d05879e3d3` |
| `Extension.lean` | `d3ad50e368c77ecf01e67b49ca26058867649f7f12c163f4c8b96d69c93378c7` |

An independent check tried unused positive candidates in order, enumerating decimal strings by length and lexicographic order when a digit sum was forced. It checked every digit equation as soon as both terms were known. All 999 pairs in [Hasler’s table](https://oeis.org/A167152/b167152.txt) agreed in both directions. The printed list in the earlier note has a typo at index 199. Because $a(19)=199$, the digit sum of $a(199)$ must be 199. The note prints $10^{22}-1$, with digit sum 198. The table correctly gives $2\cdot10^{22}-1$.

The Lean evaluator agreed with independent generation at inputs 0 through 3200. Direct evaluation of the full sum agreed through 99. Deleting reserved values and pairing the remaining positions independently checked the digit formula through 50000 and the Lean evaluator at 366 distinct larger inputs above 3200. The interval test gave six and five selected positions at $M=1$ and ten in **both** intervals at $M=2$, ruling out the stronger claim that every scale works. At exponents $8,18,38,98,198,308$ the same test found five and six per ten in opposite bands. This used absence of reserved values and periodicity within each band. Infinite validity and nonexistence of density follow from the proofs.

Searches of OEIS, GitHub proofs and discussions, arXiv-indexed abstracts, PALOMAR, MathOverflow, Mathematics Stack Exchange and the wider web found no earlier explicit inverse or corresponding density theorem. The complete SeqFan correspondence and all unindexed or unpublished work were outside the search. Priority is unconfirmed.
