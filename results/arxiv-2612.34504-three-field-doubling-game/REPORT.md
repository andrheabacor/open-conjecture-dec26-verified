# Optimal play in the strict three-field doubling game

For every positive three-field start that can reach equality, there is a uniform test for a first-player win, a second-player win or a draw. After reduction, at most 29 losing triples need to be compared at any one level. There are exactly 29 distinct losing triples per reduced level from level 6 onwards. The same list of affine formulas works from level 9 onwards. The proof in Lean treats all levels. See the [independent review](REVIEW.md) for verification and reproduction.

## Question and rules

Tom Freudenberg and Torben Schürenberg ask in [§6 of *Fair balancing of numbers under the doubling rule*](https://arxiv.org/html/2612.34504v1#S6), under “Two players”,

> Which player wins from a given initial distribution that can be made fair?

The preceding sentence sets **equality** as the winning target. [§1.5](https://arxiv.org/html/2612.34504v1#S1.SS5) identifies the three-field version and cites [*Ausgleich der Felder*, p. 1](https://moodle.bildung-lsa.de/webakademie/pluginfile.php/316/mod_resource/content/1/Ausgleich%20der%20Felder.pdf#page=1). That sheet specifies alternating turns and victory for the player producing equality. It gives no explicit rule for emptying a field or for endless play.

We follow the convention in [§1.2, observation (1)](https://arxiv.org/html/2612.34504v1#S1.SS2). Definition 1.1 initially permits a donor as large as or larger than the receiver. The subsequent restriction to “two fields with different counts” excludes emptying. In each turn choose counts $0<x<y$ and replace them by $2x,y-x$, leaving the third count alone. Repetitions are allowed. The first player to make all three counts equal wins. An infinite play is a draw. An already equal start is terminal, with no move and no player having just won. As usual its value for recursion is a loss for the side to move.

**The distinction affects the classroom example.** On the pictured board $(2,3,7)$, taking two tokens from the seven gives $(4,3,5)$, a loss for the next player. Taking three instead gives $(2,6,4)$ and the opponent wins immediately. If emptying is allowed and permanent failure to reach equality draws, the original start is drawn under [Blake Stone’s theorem](https://github.com/blakestone-x/math/blob/71e45e8965505c33492fc0c28af323d413b9b200/Doubling-Game/exact-reachability-and-minimum-spread-1530/doubling-game-two-player-shortest-extensions-review-1530.tex).

## From labelled fields to the table

Let $N$ be the sum and $g$ the gcd of the three positive counts. If $3\nmid N$, equality is impossible even if a distribution with spread one is attainable. The literal equality game then runs forever. Otherwise put $n=N/3$. A common divisor persists under every move, so equality requires $g\mid n$. For odd divisors the converse holds at each step since an odd divisor of both $2x$ and $y-x$ divides $x$ and $y$. Thus equality requires $n/g=2^s$ for some integer $s\ge0$. Conversely those conditions suffice by [Theorem 1(a)](https://arxiv.org/html/2612.34504v1#S3.SS1). If they fail, equality is impossible and every unequal positive board still has a legal move, so play draws.

Divide by $g$. Positive scaling preserves every comparison, commutes with every labelled move and reflects equality. The reduced sum is $3\cdot 2^s$. Level zero forces $(1,1,1)$. Otherwise the sum is even and the reduced counts cannot all be even. There are exactly two odds, written $a\le b$, and one even count $c$. Use $(a,b,c)$ in this order.

- Pairing an odd $x$ with $c$ leaves the other odd and $|x-c|$ as the two new odds. Sort them and put $2\min(x,c)$ last. The level is unchanged.
- Pairing the odds requires $a<b$. The unsorted output is $(2a,b-a,c)$. Divide once by two, obtaining $(a,(b-a)/2,c/2)$ at level $s-1$. The surviving $a$ is odd. At level zero the result is all ones. Otherwise exactly one of the other two entries is odd, and the same ordering rule applies.

The odd-divisor argument excludes any new odd common factor after either move. The mixed move retains an odd count and the odd-pair move adds exactly one common factor of two. Hence these updates give precisely the reduction by the **current** gcd.

Every original legal move occurs in these cases. Conversely each listed move lifts from **any** labelled representative by choosing the indicated fields and restoring the current scale. Ties between the two odds can duplicate a successor. Either choice lifts it. Permutations commute with the moves, and the scale and order changes consume no turns. Thus the correspondence preserves terminal positions, available replies and the player to move, including along repeated positions. A finite strategy tree can be transferred in either direction by lifting or projecting each edge at each history. This argument also covers strategies that use the original labels.

## Decision rule

For a nonterminal reduced board at level $s$, consult the lists below. A pair denotes its two odd entries. The even entry is always $3\cdot2^s-a-b$.

1. If the current pair is listed, **the second player can force a win**.
2. If some legal move reaches a listed pair at its resulting level, or reaches equality, **the first player can force a win**.
3. Otherwise **both players can avoid losing**, so optimal play draws.

For example, $(1,1,4)$ loses, $(1,2,3)$ wins in one move and $(1,4,19)$ draws even though equality is reachable. Allowing emptying changes $(1,1,4)$ to a draw by the move to $(0,2,4)$.

### Losing pairs

The terminal triple is the sole level-zero row. At levels $s\ge9$ use $u=2^{s-9}$. The order within each list is the certificate order. The sizes at levels 1 through 5 are 1, 3, 8, 15 and 21. Counting the rows gives 29 thereafter. For the affine list, every two rows have a coordinate with strictly ordered values at $u=1$ and slopes in the same weak order, so they remain distinct.

| Level | Ordered list of losing pairs |
| --- | --- |
| 1 | $(1,1)$ |
| 2 | $(1,1)$, $(3,5)$, $(1,7)$ |
| 3 | $(1,1)$, $(1,7)$, $(3,5)$, $(5,15)$, $(7,13)$, $(9,11)$, $(1,17)$, $(1,13)$ |
| 4 | $(1,1)$, $(1,7)$, $(1,17)$, $(3,5)$, $(9,35)$, $(11,33)$, $(13,31)$, $(15,29)$, $(9,11)$, $(1,37)$, $(1,31)$, $(7,25)$, $(13,25)$, $(5,39)$, $(1,41)$ |
| 5 | $(1,1)$, $(1,7)$, $(1,17)$, $(1,31)$, $(1,41)$, $(3,5)$, $(9,83)$, $(13,79)$, $(15,77)$, $(33,59)$, $(35,57)$, $(39,53)$, $(7,25)$, $(15,29)$, $(1,85)$, $(1,79)$, $(1,55)$, $(13,41)$, $(41,41)$, $(5,87)$, $(1,89)$ |
| 6 | $(1,1)$, $(1,7)$, $(1,17)$, $(1,31)$, $(1,41)$, $(1,55)$, $(1,79)$, $(1,89)$, $(3,5)$, $(9,179)$, $(13,175)$, $(39,149)$, $(57,131)$, $(83,105)$, $(87,101)$, $(7,25)$, $(13,79)$, $(33,59)$, $(39,53)$, $(41,41)$, $(41,109)$, $(41,97)$, $(1,181)$, $(1,175)$, $(1,151)$, $(1,103)$, $(25,103)$, $(5,183)$, $(1,185)$ |
| 7 | $(1,1)$, $(1,7)$, $(1,17)$, $(1,31)$, $(1,41)$, $(1,89)$, $(1,103)$, $(1,151)$, $(1,175)$, $(1,185)$, $(3,5)$, $(9,371)$, $(13,367)$, $(87,293)$, $(105,275)$, $(179,201)$, $(183,197)$, $(7,25)$, $(25,103)$, $(41,41)$, $(41,301)$, $(41,97)$, $(41,193)$, $(1,373)$, $(1,367)$, $(1,295)$, $(1,199)$, $(5,375)$, $(1,377)$ |
| 8 | $(1,1)$, $(1,7)$, $(1,17)$, $(1,31)$, $(1,41)$, $(1,89)$, $(1,185)$, $(1,199)$, $(1,295)$, $(1,367)$, $(1,377)$, $(3,5)$, $(9,755)$, $(13,751)$, $(183,581)$, $(201,563)$, $(371,393)$, $(375,389)$, $(7,25)$, $(25,103)$, $(41,41)$, $(41,685)$, $(41,385)$, $(1,757)$, $(1,751)$, $(1,583)$, $(1,391)$, $(5,759)$, $(1,761)$ |
| $s\ge 9$ | $(1,1)$, $(1,7)$, $(1,17)$, $(1,31)$, $(1,41)$, $(1,192u-7)$, $(1,384u-7)$, $(1,384u+7)$, $(1,576u+7)$, $(1,768u-17)$, $(1,768u-7)$, $(3,5)$, $(9,1536u-13)$, $(13,1536u-17)$, $(384u-9,1152u+5)$, $(384u+9,1152u-13)$, $(768u-13,768u+9)$, $(768u-9,768u+5)$, $(7,25)$, $(25,103)$, $(41,41)$, $(41,1536u-83)$, $(41,768u+1)$, $(1,1536u-11)$, $(1,1536u-17)$, $(1,1152u+7)$, $(1,768u+7)$, $(5,1536u-9)$, $(1,1536u-7)$ |

## Why the classification works

The module [D30X2](../../Dec26Conjectures/D30X2.lean) uses natural triples. Its `Level` predicate specifies the ordering, parity, positivity and total above, with a separate terminal case. At a positive level the first and last counts differ by parity, so the equality test in `moves` is exact on this domain. The predicate does not require gcd one. Its extra boards cause no gap for the normalized starts.

The inductive predicate `Loses` contains the terminal triple. At a nonterminal loss, every move admits an opponent reply to an earlier loss in a finite proof tree. A win is a move to a loss. These conditions express finite forcing strategies. Conversely a strategy guaranteeing eventual equality on its own turn has a finitely branching tree with no infinite path. By König’s lemma that tree is finite and yields the corresponding inductive proof. No global termination assumption is needed. If neither side can force a win, there is no move to a loss, and some move must avoid a win for the opponent, since otherwise the reply rule proves a loss. Such a move stays in the draw class. Either player can maintain safety by playing this way and taking a forced win if offered.

- **Soundness.** `listed_lose` certifies a reply to every move from each nonterminal row. The reply reaches a lower level or an earlier row at the same level. The pair (level, row index) therefore decreases on successive prescribed replies. This also explains how to continue after a winning first move. `move_wins` proves the one-step criterion and `exclusive` separates wins from losses.
- **Completeness.** `loss_mem` uses induction on the loss proof. Test the mixed move leaving $b$ untouched. Its certified reply must reach an already classified loss by induction. Reverse that reply and the test move. Checking both mixed orientations and each possible assignment of the halved odd-pair outputs covers every candidate. Each candidate is out of order, a listed row, or has an escape whose every reply misses the possible lists at levels $s,s-1,s-2$ where defined. The last case contradicts the induction hypothesis for that escape.
- **Uniformity.** The checks through level 10 use fixed values. For a block of three consecutive levels starting at 9 or above, the affine parameter $t=u-1$ advances by $t\mapsto2t+1$ at each step. Coefficient inequalities and divisibility checks justify the comparisons, subtractions, parity and halving throughout the whole parameter range. Lean checks the finite certificates by kernel reduction. The conclusions are `D30X2.losing_iff`, `D30X2.winning_iff` and `D30X2.drawing_iff`.

The labelled-board correspondence, the interpretation using strategy trees and the initial gcd test above are mathematical arguments outside Lean. The formal equivalences quantify over reduced boards satisfying `Level`.

## What this settles

[Infinilux](https://github.com/Infinilux/xiaoti-kuangzuo/blob/d56f6e79a60ef229aeb9865b8fb83231fcc98414/adjacent-math/doubling-rule-balancing/paper/TwoPlayerEqualTargetAndShortestSubcases.md) treats strict play with at least four fields, notes the forced two-field path and handles the three-field target 2. The general three-field case is explicitly left open there. This classification fills that gap. For clarity, on positive equality-reachable starts under the same strict convention, the other cases are as follows.

- One field is terminal. With two fields the forced path lasts exactly $s$ moves after scaling the target to $2^s$. In a primitive nonterminal pair both counts are odd, and every move reduces the level by one. Odd length gives the first player the win and positive even length gives the second player the win.
- For four fields the nonterminal losses are the two equal pairs. A move to a paired board wins, with equality included among the paired boards. All other nonterminal starts draw.
- For five or more fields a move directly to equality wins. Every other nonterminal start draws.

The last two statements are credited to Infinilux and are outside this formalization. Stone’s result covers the alternative convention permitting empty fields for three or more fields. The [AFTD trichotomy](https://github.com/rainwangphy/aftd/blob/06b2e65846484e970406159cf9bbb5f7ea9a991e/lean/AFTD/Kb/GameTheoryEconomics/Op4289DoublingGameOutcomeTrichotomy.lean) separates three logical outcomes without providing this table. No claim is made about priority, a different target of spread one, repetition penalties or the other questions in §6.
