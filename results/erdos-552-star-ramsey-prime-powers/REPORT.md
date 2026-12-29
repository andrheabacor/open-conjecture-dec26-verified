# Four-cycle versus star Ramsey numbers at powers of infinitely many primes

**Partial answer to Erdős 552(i).** Let $p$ be a prime with $p\equiv1\pmod 4$ and $p\mid 2a^4+1$ for some integer $a$. For every integer $m\ge1$, put $q=p^m$ and $t=(q+7)/2$. Then

$$R(C_4,K_{1,q^2-q-t})=q^2-t.$$

There are arbitrarily large primes satisfying both hypotheses. For instance, $p=233$ works with $a=67$, giving $R(C_4,K_{1,53936})=54169$. The construction gives nonsquare orders in unbounded prime characteristics. Many individual cases were known.

## Question and scope

The [Formal Conjectures statement](https://github.com/google-deepmind/formal-conjectures/blob/ed9267601c714126399ec1e47a25d76eaabe1681/FormalConjectures/ErdosProblems/552.lean), after Burr, Erdős, Faudree, Rousseau and Schelp (1989), asks in part (i) to “Determine the Ramsey number $R(C_4,S_n)$” with $S_n=K_{1,n}$. Part (ii) asks whether, for every real $c>0$, infinitely many $n$ have $R(C_4,S_n)\le n+\sqrt n-c$.

Write $R(n)=R(C_4,K_{1,n})$. It is the least order forcing an ordinary four-cycle in a simple graph or a star with **$n$ leaves** in its complement. Extra edges are allowed. For the inputs here, $n=q^2-q-t$ and $R(n)=n+q>n+\sqrt n$. Thus none of these inputs witnesses the inequality in part (ii). The result gives neither a general determination of $R(n)$ nor a decision of part (ii).

## What Lean proves

All five declarations are in the namespace `D30E5` in [D30E5.lean](../../Dec26Conjectures/D30E5.lean).

| Declaration | Meaning |
| --- | --- |
| `field_exact` | The same formula holds when $q$ is the order of a finite field of characteristic outside $\{2,3,11\}$ containing $i,v$ with $i^2=-1$ and $2v^4=-1$. |
| `prime_powers` | The prime hypotheses above imply the formula for every positive exponent. A natural representative of $a$ suffices. |
| `powers_233` | Every positive power of $233$ works. |
| `arbitrarily_large_bases` | For each natural $N$ there is a prime $p>N$ satisfying both hypotheses, with a witness $a$. |
| `unbounded_prime_families` | For each $N$ some prime $p>N$ works in every positive degree. Combining `prime_powers` and `arbitrarily_large_bases` also gives the prime criterion and all degrees together. |

The prime criterion is sufficient. No classification of all possible primes or density theorem is claimed.

## Proof guide

**Upper bound.** In a graph of order $M=q^2-t=n+q$ avoiding the complement star, all degrees are at least $q$. In a four-cycle-free graph all nonreturning walks of length two from a fixed vertex have different endpoints. A vertex with at least $q+1$ neighbours would give at least $(q+1)(q-1)>M-1$ endpoints. Thus the graph would be $q$-regular. Here $q\equiv1\pmod4$, so $t$ is even and $Mq$ is odd, contradicting the degree sum.

**Lower bound.** Work over the field in `field_exact`. Join distinct projective points when $XX'-YZ'-ZY'=0$. Two different points have at most one common neighbour. Each polar line contains $q+1$ points, counting a point on its own polar as one incidence lost when loops are excluded. Set $r=v^2$, $h=1/2$, $j=i/2$ and $u=h+j$. Then $2r^2=-1$, $u^2=j$ and $(2ri)^2=2$.

Use affine coordinates $(x,y)=[x:y:1]$. Delete the common point at infinity $[1:0:0]$ of the lines $y=h$ and $y=j$, and their poles $(0,-h),(0,-j)$. Make two further deletions.

1. On $y=h$, retain just the five coordinates $X=\{0,\pm(1+r),\pm(1-r)\}$.
2. On $y=j$, write $x=uz$. Retain the coordinates for which $z^2-2$ is a nonzero square, excluding $Y=\{\pm1,\pm2,\pm2r\}$. There are $(q-3)/2$ such coordinates before the six exclusions. The map $b\mapsto(b+2/b)/2$ on $b\ne0$, $b^2\ne2$, has two preimages per such coordinate.

These choices delete $3+(q-5)+(q+15)/2=(3q+11)/2$ points. Every surviving vertex loses at most two incidences, including any loop. The main checks in `Config.losses` are as follows.

- Since both poles are deleted, every survivor sees at most one deleted affine point on each line. A retained point on the first line with $x\ne0$ sees the second at $z=1/x$. Here $1-2x^2=\pm4r$ is a nonzero square and $z\notin Y$. The characteristic exclusions matter in this last check.
- For a retained point on the second line with $z\ne0$, its conjugate there has coordinate $2/z$. This involution preserves both the nonzero square test and $Y$. Thus in both line cases a pole can be lost without exceeding the budget.
- A surviving absolute point $(a,b)$ with $a\ne0$ loses its loop. Its tangent meets the two lines at coordinates $x,z$ satisfying $(2x-z)^2=2-z^2$ and $z^2-2=((b-j)/(au))^2\ne0$. If the second intersection is deleted then $z\in Y$, forcing $x\in X$ or $x^2=1$. The latter forces the point of tangency onto the first line, where absolute points were deleted. Both intersections cannot be lost. The vertical axis and points at infinity are treated separately.

There remain $M-1$ vertices of minimum degree at least $q-1$. Each has at most $n-1$ non-neighbours among the other vertices. This is the required lower witness.

**Unbounded prime characteristics.** Set $b=(N+7)!$, $T=3b$, $A=54b^4-36b^2+1$ and $B=72b^3-8b$. A prime divisor $p$ of $A^2+B^2>1$ exceeds $N+7$ because the norm is $1$ modulo $b$. We have $3A=2T^4-12T^2+3$ and $3B=8T(T^2-1)$. If $B=0$ modulo $p$, then also $A=0$ and $T^2=1$, giving $3A=-7$, impossible. In the prime field $i=-A/B$ therefore has square $-1$. Expanding gives $2(T+i)^4+1=3(A+iB)=0$. Thus $p\equiv1\pmod4$ and the residue $T+i$ supplies $a$. Both roots persist in every extension.

## Prior work and contribution

| Source | Comparison |
| --- | --- |
| [Parsons (1975)](https://www.jstor.org/stable/1997368) and Parsons (1976), summarised in [Chen, Zhang and Zhang, section 2](https://ccj.pku.edu.cn/Article/DownLoad?id=679227200979013&type=ArticleFile) | Polarity constructions, the general upper bound $n+\lceil\sqrt n\rceil+1$ for $n\ge2$, square and square-plus-one cases, and earlier ranges just below a square. |
| [Wu, Sun, Zhang and Radziszowski (2015), Theorem 3](https://cs.rit.edu/~spr/PUBL/cws14.pdf) | For prime powers $Q\ge3$ they give $R(Q^2-2)=Q^2+Q-1$. The further family $Q^2-k-1$ with $0\le k\le Q$, $k\notin\{1,Q-1\}$ requires even $Q$. Here $n=(q-1)^2+(q-9)/2$ lies strictly between $(q-1)^2+1$ and $q^2-q-1$ for these prime powers, since the least admissible prime is $73$ by direct enumeration. |
| Zhang, Chen and Cheng, [Discrete Mathematics](https://doi.org/10.1016/j.disc.2016.12.005) and [Finite Fields and Their Applications](https://doi.org/10.1016/j.ffa.2016.11.012) (2017) | The former concerns $Q^2-t$. The latter is the closest classical family at $q(q-1)-t$. [A later account](https://arxiv.org/html/2506.10477v1) quotes even $t$ through $2\lfloor q/4\rfloor$. Even allowing the larger $2\lceil q/4\rceil$ endpoint, the present $t=2\lceil q/4\rceil+2$ lies beyond it. The original endpoint was not independently resolved. |
| [Juan Beltran, sections 3–6, 27 December 2026](https://github.com/Mandrilsquad1441/erdos-resultados/blob/fa62407e8e3ffa6207ce82a077298bf42223e1fc/erdos552/cuerpo_envio.md) | Same offset and formula for powers of $9,25,29,49,73,89,97,113,121,137,169$, using computed base configurations and an extension argument. The two lines, poles and external points are prior ideas. Among those prime bases the present criterion covers $73,89,113$. It does not cover $29,97,137$. |
| [Earlier square-order theorem](../../Dec26Conjectures/PmE2Fix2.lean), `PmE2Fix.odd_square_exact` and `beltran` | For $q=s^2$ with $s$ an odd prime power, every even $2\le t\le s+(q+1)/2$ is covered. This includes the present offset for **every even exponent**. The graph, polarity and parity arguments are adapted from that work. |
| [Iban Ameztoy, public summary, 28 December 2026](https://www.erdosproblemaday.com/submission/1rhdoe) | For a polarity with $q+1$ absolute points and at most two on a line, a deletion confined to two polar lines and their poles that preserves minimum degree at least $q-1$ has $2\lvert D\rvert\le3q+11$. The construction here attains the bound. This restriction alone supplies no lower witness. |

The contribution is a single algebraic choice of the retained and excluded coordinates, together with an elementary proof that suitable prime bases are unbounded. Taking odd $m$ at primes beyond Beltran's list gives nonsquare orders beyond both previous families. Nothing here settles Beltran's question of exactly which primes admit his configurations. The search found no earlier equivalent uniform result. Priority is not established.

## Verification and limits

The AI-generated proof and independent AI review have had no human peer review. Lean 4.37.0-rc1 with Mathlib compiled the exact source with zero warnings. A fresh `leanchecker` replay succeeded. The five declarations depend only on `propext`, `Classical.choice` and `Quot.sound`. The SHA-256 before and after was

`1e462a036eb0ac2db6f81d77768c9c4b034ea2980a740ebca0b7c0b634f4b979`

To reproduce the source check with the matching Lean and Mathlib environment, run `lake env lean Dec26Conjectures/D30E5.lean` at the repository root. The independent finite tests and search limits are described in [the review](REVIEW.md).
