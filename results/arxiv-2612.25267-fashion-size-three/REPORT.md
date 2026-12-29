# An exact all-rebel threshold for three vertices per part

**Partial answer to Goto and Sano.** Consider a complete $m$-partite graph with exactly three vertices in each part. Every player is a rebel and chooses one of $k$ actions. For $m,k\ge2$, the following rule gives the best minimum utility over all ordinary assignments, with no equilibrium requirement.

Write $m=kt+d$ with $t=\lfloor(m-1)/k\rfloor$ and $1\le d\le k$. The smallest attainable maximum number of same-action neighbours is

$$
D_k=3t-\mathbf 1_{\{(3t+2)d\le kt\}},
\qquad u_k=3(m-1)-2D_k .
$$

For instance, with 19 actions the optimum defect is eight for 62 parts and nine for 63 parts. The difference comes from how many parts can be split between actions.

## The question and the formal statement

[Yuki Goto and Yoshio Sano, *The fashion game on complete multipartite graphs*](https://arxiv.org/html/2612.25267v1#S4), §4, p. 11, write “Our results do not give an explicit value of $u_k(G,T)$ in the following cases.” Their second case concerns $k\ge3$, at least one entirely rebel part, and graphs other than complete bipartite and cocktail party graphs. The all-rebel branch asks for values beyond the cases they list. Within that gap this result covers exactly the specialization to three players per part, every player a rebel, $3\le k<m$ and $k\nmid m$. Some of these values were already known from other work.

The formal theorem uses a cap $h\ge0$. Put $b=\lfloor h/3\rfloor+1$. Then

$$
C(k,h)=kb+
\begin{cases}
\lfloor kb/(3b+2)\rfloor & h\equiv2\pmod 3,\\
0 & \text{otherwise}.
\end{cases}
$$

* **D30X7.size_three_threshold** proves that a feasible count table exists if and only if $m\le C(k,h)$, for natural $m,k,h$.
* **D30X7.capacity_bound** proves that feasibility at $h=3b-1$, $b\ge1$, implies $(3b+2)m\le 3kb(b+1)$.

**Profile** requires a nonnegative integer table $x$ with row sums three. For every occupied cell $(i,j)$ it requires $\sum_r x_{rj}\le h+x_{ij}$. **Fits** asks for such a table on finite sets of the stated sizes. **capacity** defines $C$. In the paper's notation $x_{ij}=s_i(j)$. Assigning each row's three people to actions in the indicated numbers realizes every table. A player in the cell has exactly $\sum_r x_{rj}-x_{ij}$ same-action neighbours. All players have degree $3(m-1)$, so the paper's rebel utility identity gives the utility above. Unused actions are allowed.

The conversion to individual players and the explicit optimum are mathematical consequences of the count-table theorem. For $t=0$ the defect is zero. For $t\ge1$, grouping whole parts attains $3t$, the cap $3t-2$ accommodates only $kt$ parts, and $3t-1$ works precisely under the displayed condition on $d$. These translations are not separate Lean theorems. The natural-number extension includes zero parts (vacuously feasible), zero actions (feasible only with zero parts), and one action or one part. Utility claims use the paper's $m,k\ge2$.

## Why the threshold is sharp

For $h\le3b-2$ each column has mass at most $3b$. A larger column would need every occupied cell to have size at least three, yet its mass would be at most $3b+1$, impossible for a multiple of three. Whole parts attain the bound by placing $b$ parts on each action and deleting excess rows.

At $h=3b-1$ a column above $3b$ has mass exactly $3b+1$. Mass $3b+2$ would force every occupied cell to be three. The formal proof charges a cell of size $x$ the weight $(b+1)x-\lfloor x/2\rfloor$. Each row weighs at least $3b+2$. Each column weighs at most $3b(b+1)$, since a column of mass $3b+1$ has only twos and threes among occupied cells and hence at least $b+1$ deductions.

A direct way to see the same obstruction is that each column of mass $3b+1$ needs at least $b+1$ parts and takes at least two vertices from each. Two such columns cannot meet the same part. To serve $kb+e$ parts with $e>0$ requires at least $3e$ such columns, so $3e(b+1)\le kb+e$.

Conversely, if $(3b+2)e\le kb$, use $3e$ actions each on $b-1$ whole parts and two pairs from distinct additional parts. The $6e$ remaining singletons fill $2e$ groups of three among the $(k-3e)b$ available groups on the other actions. Fill the remaining groups with whole parts. A player sharing an action of mass $3b+1$ has at least two users in their part, and all other actions have mass $3b$. This verifies the cap.

## Credit and overlap

| Prior source | Scope and comparison |
|---|---|
| [Goto and Sano](https://arxiv.org/abs/2612.25267), §§1–2, 3.14, 3.17 and §4 | Game, count model, grouping bound, regular-graph translation, fixed-action algorithm and size-two case. They credit Goddard and Xu for two actions or $k\mid m$. |
| [Lan and Lin, *On t-relaxed coloring of complete multi-partite graphs*](https://arxiv.org/abs/2106.07398), Lemma 2.1 and §§3–6 | One action meeting $r\ge2$ parts has mass at most $h+\lfloor h/(r-1)\rfloor$. The preprint states greedy optimality for caps 1 through 6 and explicitly presents proofs for 1 and 3. Its larger-cap counterexamples use unequal parts. The single-action bound alone misses disjointness between heavy actions. |
| [Lo, Treglown and Zhao](https://arxiv.org/abs/2107.02370), §§4–5, and [Yuuki Kasugai](https://arxiv.org/abs/2609.27503), Lemma 2.1 and Theorem 3.1 | Their chromatic extremum is $\delta(3,m,k)=3(m-1)-D_k$, by completing edges between different colours in different parts. Write $q=\lceil m/k\rceil$ and $a=qk-m$. The case $a=1$ is known. Kasugai covers $q\ge2$, $k\ge3$, $2\le a\le\min(q,k-1)$, including $(m,k)=(13,4)$ with defect eight. The result here also handles $q<a<k$ at part size three. |
| [ElonSG and trureturing](https://github.com/the-omega-institute/trureturing/pull/45134), [prior-work discussion](https://github.com/the-omega-institute/trureturing-requests/issues/4359), [Tomasz Hoogendijk](https://github.com/TomaszHoogendijk/palomar-proofs/tree/7ff07eda718d56f2667b9cd3df2cafd5b8aad7e0/fashion-game-palomar) | The four-part three-action case has earlier extremal antecedents. Hoogendijk gives all three-action values for equal part sizes and the positive-saving test for $m+2=k(r+1)$, $r\ge1$. Both overlap here. The parameter fixed at three in this result is part size. |
| [alvinhhh, Theorem 3](https://github.com/alvinhhh/solved-conjectures/blob/12d5289b8f8719eb0b8c7dd860d43bcdbb7a3ec6/results/fashion-game/PROOF.md), [balanced analysis](https://github.com/alvinhhh/solved-conjectures/blob/12d5289b8f8719eb0b8c7dd860d43bcdbb7a3ec6/results/fashion-game/balanced/PROOF.md) and [interval extension](https://github.com/alvinhhh/solved-conjectures/blob/12d5289b8f8719eb0b8c7dd860d43bcdbb7a3ec6/results/fashion-game/balanced/INTERVALS.md) | Earlier weights, pair-and-block constructions, exact subfamilies including six parts and five actions, and asymptotic bounds. Equation (15) already gives an exact integer optimization for all equal sizes. Here the optimization is evaluated explicitly at size three, including all rounding and all caps. |

For 62 and 63 parts with 19 actions we have $q=4$ and respectively $a=14,13$. The Lo–Treglown–Zhao lower bound on defect and equation (5) of the balanced analysis both round to eight in both cases. At cap eight each action has at most ten users. On 63 parts, serving 189 players would require at least 18 ten-user actions, each using at least four disjoint parts, which would require 72 parts. On 62 parts the construction works with 15 ten-user actions. This is a modest exact result for an infinite family. No priority claim is made.

The result leaves other part sizes, unequal parts, hybrid types, the general nonpositive classification and general variable-action complexity outside its scope. It concerns ordinary assignments, with no assertion of a fractional optimum.

## Verification

The Lean source has SHA-256 `2fa21fbc41ea3c74be8163ae112d516b08def97de8d3dedfd4e180114582b991`. Recompile with Lean 4.37.0-rc1 and matching Mathlib, placing the object under the module name Dec26Conjectures.D30X7 in a fresh directory. Prepend that directory to LEAN_PATH for a targeted leanchecker replay. Both theorem axiom listings contain only propext, Classical.choice and Quot.sound. The independent finite checks used legal action classes and direct vertex enumeration as described in the review.
