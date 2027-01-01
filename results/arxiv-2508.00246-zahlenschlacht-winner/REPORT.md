# Winning strategies for both open cases of Zahlenschlacht

**Full answer to Section 4(i) and (ii).** In each game the player who makes the last deletion wants the last two numbers to sum to a multiple of the divisor. A single inequality decides whether that player wins. A second test describes every winning deletion on any remaining board.

## Questions and rules

Tim Rammenstein, [On the Existence of Optimal Strategies in a Combinatorial Game](https://arxiv.org/html/2508.00246v1), [1 August 2025, v1](https://arxiv.org/abs/2508.00246), Definition 2.3.1 and Section 4. For integers $n\ge4$ and $d\ge2$, A moves first. The players alternately delete one remaining number from $1,\ldots,n$ until exactly two remain.

- **(i)** “Are there discernible patterns for the values of $d$” deciding the winner for odd $n$ and $7\le d\le(n-3)/2$? A wants a divisible sum. The answer below covers every odd $n\ge5$ and $d\ge2$, including the entire requested range.
- **(ii)** With even $n$, A still starts but wants a nondivisible sum. B wants a divisible sum. “Are there interesting strategies that guarantee a win for one player?” The answer gives a strategy for the winner for every even $n\ge4$ and $d\ge2$.

These are the only two questions in Section 4. The original even game has the other payoff and is treated separately in the paper, Theorem 3.2.5.

## Winner

Write D for the player seeking divisibility and E for the player avoiding it. D is A in (i) and B in (ii). Put

$$
q=\lfloor n/d\rfloor,\quad t=n\bmod d,\quad r=\lfloor(d-1)/2\rfloor,
\qquad M=qr+\min(t,r)+[d\le n]+[d\text{ even and }d\le2n],
$$

where a bracket contributes one if true and zero otherwise. **D wins exactly when $2M\le n+1$. E wins exactly when $2M>n+1$.**

For example, in (i) with $d=11$, A wins at $n=59$ with $M=30$, while B wins at $n=37$ with $M=20$. Both values of $n$ are 4 modulo 11, outside the odd-divisor families in Theorem 3.1.10. At 59 there are four unequal pairs of opposite nonzero residue counts and five multiples of 11. The pairing and three-residue openings of Section 3.1 do not cover this position. In (ii) with $n=4$, B wins for $d=5$, while A wins for $d=4$.

## How to play

A subset is **free** if no two distinct members sum to a multiple of $d$. On a current board $S$ with $m>2$ numbers, consider all free subsets of size strictly greater than $m/2$.

- D moves at odd sizes. A deletion wins for D precisely when the deleted number belongs to every such subset. If there are no such subsets, every deletion wins.
- E moves at even sizes. A deletion wins for E precisely when some such subset omits the deleted number. If the entire board is free, any deletion wins because the remaining $m-1$ numbers still form a free majority.

Apply the appropriate rule on each turn. An equivalent way to test a candidate is to remove it temporarily and compute the maximum free size on what remains. For each distinct pair of opposite residues take the larger multiplicity. For each self-opposite residue take one if present. Sum these contributions. D wants twice this sum to be at most $m$, E wants it greater than $m$. This counting shortcut follows from the disjoint residue classes. The formal deletion tests use the subsets directly.

## Proof and Lean declarations

After $n-2$ alternating deletions, the last move was by A for odd $n$ and B for even $n$. Thus D always deletes at size three. Moving back one step switches the side to move. In namespace `N1P18`, `Wins` requires a successful choice at every D turn and success against every E choice. `AvoidWins` exchanges the quantifiers and negates the terminal payoff. At size two there is just one unordered pair. The recursion therefore expresses a forced win by backward induction, with later choices allowed to depend on earlier moves. `opposite` proves complementarity.

Let $a$ be the maximum free size on a board of size $m$. The theorem `strategy` gives D a win exactly when $2a\le m+1$, for every finite board with at least two distinct natural numbers.

1. At size two the bound holds exactly when the two numbers have divisible sum.
2. At even size $2k>2$, if $a\le k$, every deletion leaves a free maximum of at most $k$. Otherwise E can delete outside a free majority, taking any deletion if the whole board is free.
3. At odd size $2k+1>2$, if $a\le k$ any deletion works for D. If $a>k+1$, one deletion cannot reduce the maximum to $k$. When $a=k+1$, all maximum free sets share a number by `forced`, the needed case of Hajnal’s intersection lemma. Deleting it reduces the maximum to $k$.

Applying the bound to the board after one legal deletion gives `winning_deletion` and `avoiding_deletion`. Since a winning side always has an eligible choice on its turn, choosing the least eligible number gives a definite strategy.

For the initial interval, `core_spec` constructs a maximum free set. Keep every number with residue in $1,\dots,r$, plus the first positive representative of each self-opposite residue present. An upper residue folds to its lower opposite in the same block. Each self-opposite class folds to its first positive representative. Distinct elements of a free set cannot collide under this map. The theorem `count_core` counts the resulting set by complete blocks, the partial block and the exceptional representatives. The theorem `zahlenschlacht` combines the results into both directions for both winners. The proof covers all stated parameters without a finite-search assumption.

## Prior work and scope

| Source | Overlap |
|---|---|
| [Rammenstein, Sections 2 and 3](https://arxiv.org/html/2508.00246v1) | The game, pairing and three-residue strategies, several winning families, and the original even payoff. |
| [Google DeepMind, formal-papers-2025](https://github.com/google-deepmind/formal-papers-2025/tree/6ef2753ce1aa0af97ab518e696ca3cd9f6a75421/arxiv/2508.00246) | The earlier formalisation treats Sections 2–3. Its `destroyCost` counts the board size minus the maximum free size. `bWinsFrom_of_destroyCost_le` already gives the avoidance direction with the matching turn convention. Its even-board equivalence `aWinsFrom_iff_isASituation_of_even_card` requires at most two occurrences per self-opposite residue. The unrestricted converse and both exact deletion tests go beyond those statements. |
| [Hajnal’s lemma, Proposition 2.12](https://web.math.princeton.edu/~nalon/PDFS/afkk2.pdf) | The common-element argument is classical and is proved inside this development. |
| [Non-Divisible Subset](https://www.hackerrank.com/challenges/non-divisible-subset/problem) | The static maximum subset problem is familiar. The alternating game requires showing when that maximum controls every adversarial continuation. |

No earlier complete answer was located in the searches described in the review. Worldwide priority is unverified. No novelty is claimed for the static subset problem, Hajnal’s lemma, or the previously known sufficient conditions. The result is a mathematical strategy with no running-time claim or separately verified executable player.

## Reproduction

With Lean 4.37.0-rc1 and the matching Mathlib environment, run

```sh
lake env lean Dec26Conjectures/N1P18.lean
```

All eight public theorems print only `propext`, `Classical.choice` and `Quot.sound`. The independently replayed source has SHA-256 `8fb286854665483aec093f84ed98f21047ef0754ccfddad5e6bc9b980af00fda`.
