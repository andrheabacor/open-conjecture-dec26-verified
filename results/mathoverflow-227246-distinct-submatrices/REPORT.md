# Distinct square submatrices at prescribed real rank

**Full asymptotic answer by written proof, with partial Lean verification.** The finite strict upper bound and the deterministic rank argument are formalized. The existence of suitable signs is proved on paper.

## Question and result

[User76479 on MathOverflow, question 227246](https://mathoverflow.net/questions/227246), asks

> What is the largest $m\times m$ $0/1$ matrix of real rank $n$ with every square submatrix sized at least ${n^{\gamma}}\times{n^{\gamma}}$ distinct for some fixed $\gamma>0$?

The post specifies that asymptotics suffice. Fix $\gamma>0$ and set $k=\lceil n^\gamma\rceil$. Following the post's binomial count, each occurrence consists of arbitrary subsets of rows and columns in inherited order. Overlaps are allowed. A collision at a larger size restricts to one at size $k$ by keeping a position at which the row or column lists differ and using the same sets of positions in each occurrence. Thus it suffices to require distinctness at size $k$.

* For $0<\gamma<1$ there is no example for sufficiently large $n$.
* For fixed $\gamma\ge1$ and sufficiently large $n$, the maximum side $M$ satisfies
  $$\left\lfloor\frac{2k}{1+6n^{-1/5}}\right\rfloor \le M \le 2k-1.$$
  In particular $M=(2+o(1))n^\gamma$. No exact finite optimum is claimed.

## Prior work and scope of the improvement

[Open Math Agents](https://github.com/lefttosolve2/open-math-agents/blob/e66e98f51b077330bbabf6772a93b6cbadeef382/proofs/mo-227246.lean) gave $m\le3k+3$ and eventual impossibility for $0<\gamma<1$. The [first review comment](https://github.com/lefttosolve2/open-math-agents/issues/346920#issuecomment-8156524990) explains the three-row proof. **[Cameron-Lyons, 29 December 2026](https://github.com/lefttosolve2/open-math-agents/issues/346920#issuecomment-8177686822) already gave $m\le2k$ for $k\ge2$** by a squared-norm argument on the first $k+1$ rows. That argument leaves equality open. The contributions assessed here are the exclusion of equality by using overlapping windows in both directions and the matching lower bound at exact real rank. The negative answer about exponential growth was already known.

## Upper bound

Suppose $m\ge2k$. For $k=1$, four cells cannot have four distinct binary values. Otherwise use the first $2k$ rows and columns, numbered from zero. Take the window of rows $a,\ldots,a+k$ for any $0\le a<k$. Two rows in it can agree in at most $k-1$ of the selected columns. Indeed, on $k$ agreeing columns one could take either row between the same $a$ earlier rows and $k-1-a$ later rows.

In sign notation the squared norm of the sum of these $k+1$ rows is at most $(k+1)2k-2(k+1)k=0$. Every off-diagonal inner product is at most $-2$, so equality forces each pair to agree exactly $k-1$ times and each column sum in the window to vanish. Thus $k$ is odd. Subtract consecutive window sums to see that row $i+k+1$ equals row $i$ on the selected columns for $0\le i<k-1$. The same holds for columns by transposition.

Only columns $k-1,k$ are outside the resulting column pairs. Among the first $k+1$ rows each agrees with row zero an even number of times, including row zero itself. The two exceptional positions therefore both agree or both disagree with row zero. Row repetition extends this to all $2k$ rows. The exceptional columns are consequently identical or complementary, impossible because the transposed first window requires exactly $k-1$ agreements, strictly between $0$ and $2k$. This proves $m<2k$. Since $n\le m$, the sublinear case follows.

## Construction for fixed $\gamma\ge1$

Put $\delta=n^{-1/5}$, $t=\lfloor\sqrt n/2\rfloor$ and $m=\lfloor 2k/(1+6\delta)\rfloor$. Eventually $m\ge3n/2$, $m$ grows polynomially in $n$, and $k\ge(1/2+3\delta)m$. Partition the indices into $t$ classes as evenly as possible, with label map $g$. Class sizes are at most $2m/t$.

Take all signs $U_{ib},V_{aj}$ independent and uniform on $\{-1,1\}$. Let
$$S_{ij}=U_{i,g(j)}V_{g(i),j},\qquad A_{ij}=(1+S_{ij})/2.$$
Let $A_s$ flip the first $s$ diagonal bits of $A$, for $0\le s\le m$. We prove that with probability tending to one **every** $A_s$ has distinct $k$-square occurrences.

### Comparisons differing in few positions

For two distinct rows condition on all $V$. In a column class of size $b$, the number of agreements depends on one fair relative sign of the two $U$ entries. Its mean is $b/2$ and the centered value is a fair choice of $\pm c$ with $|c|\le b/2$. These variables are independent between classes, even for rows in the same class. The moment bound $\cosh(\lambda c)\le\exp(\lambda^2b^2/8)$ follows by comparing power series. Since $\sum b^2\le 2m^2/t$, exponential Markov at $\lambda=2\delta t/m$ bounds the probability of more than $(1/2+\delta)m$ agreements by
$$\exp(-\lambda\delta m+\lambda^2 m^2/(4t))=\exp(-\delta^2 t).$$
Exchange the tables for columns. Fewer than $m^2$ pairs in total give failure probability at most $m^2\exp(-\delta^2t)=o(1)$ since $\delta^2t$ has order $n^{1/10}$. Flipping a diagonal prefix changes each count by at most two, so all counts remain strictly below $k-\delta m$ once $\delta m>2$.

For a collision write $d,e$ for the numbers of mismatched row and column **positions**. If $d>0$, one mismatched row pair agrees on at least $k-e$ unchanged columns, forcing $e>\delta m$. If $e>0$, the same argument forces $d>\delta m$. Every nonidentical collision on the good event therefore has both inequalities.

### Comparisons differing in many positions

Fix the prefix and both occurrences with $d>\delta m$, without conditioning on the good event. The $d$ unequal row pairs contain at least $d/3$ disjoint pairs since each endpoint occurs at most once on each side and choosing one edge removes at most three edges including itself. The first occurrence's columns occupy at least $kt/(2m)\ge t/4$ classes. Select one position per represented class.

Reveal all $V$ and all $U$ except the entries for the selected left rows and selected left column classes. These unrevealed signs are all different. None occurs on the right of a selected comparison because the selected left and right row sets are disjoint. The prefix contributes fixed signs even when a comparison meets the diagonal. Each selected equality therefore fixes a separate fair bit. This bounds the unconditional collision probability by $2^{-dt/12}$. The probability of any such collision is at most
$$(m+1)2^{4m-\delta mt/12}=o(1)$$
because $\delta t\to\infty$. Adding the earlier failure probability proves simultaneous success. No independence between different collisions or between prefixes is required.

### Exact rank

Each of the $t^2$ class rectangles of $S$, extended by zero, is an outer product. Hence $r=\operatorname{rank}_{\mathbb R}(A)\le t^2+1\le n$ eventually. The difference $A_m-A$ is diagonal with entries $\pm1$, so $\operatorname{rank}(A_m)\ge m-r\ge n$ since $t^2+1\le n/4+1$ and $m\ge3n/2$ eventually. Successive ranks increase by at most one. The first prefix reaching rank at least $n$ has rank exactly $n$, and simultaneous success gives distinctness there. Dividing the two bounds by $n^\gamma$ proves the claimed asymptotic.

## What Lean certifies

| Theorem | Checked statement |
|---|---|
| D30X8.side_lt_twice | In the first $m$ rows and columns of a Boolean array, injectivity of size-$k$ occurrences for $k>0$ implies $m<2k$. No rank condition. |
| D30X8Rank.sample_rank | For any labeling and real tables, the sample has rank at most $t^2+1$. The second table uses reversed indices relative to the display. |
| D30X8Rank.rank_by_flips | For any binary real square of rank $r$ with $r\le n$ and $n+r\le m$, some diagonal prefix reaches rank $n$. |
| D30X8Rank.exact_rank_sample | For sign tables, $t^2+1\le n$ and $n+t^2+1\le m$ ensure a binary prefix result of rank $n$. |

The rank supplement has no distinctness conclusion. The conversion between the Boolean and real encodings, reduction from larger sizes, probability bounds, existence of a successful sample, and asymptotic deductions are written arguments. Both Lean files independently compiled and replayed without warnings or extra axioms. No priority claim is made.
