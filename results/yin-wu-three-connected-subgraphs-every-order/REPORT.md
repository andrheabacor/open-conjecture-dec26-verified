# Three-connected subgraphs of every order from five

**Partial answer to Yin and Wu, Problem 1.** For every integer $n\ge31$,
$$
f(n,3,5)=\left\lfloor n/2\right\rfloor+
\begin{cases}
2 & n\equiv0,3\pmod4,\\
1 & n\equiv1,2\pmod4.
\end{cases}
$$
The first case also holds for all $n=4m$ and $4m-1$ with $m\ge2$. At the stronger uniform bound $2\delta(G)\ge n+3$, each prescribed edge starts a nested family of three-connected induced subgraphs, one of every order from five to $n$. Each such family may depend on the edge. The result gives an explicit range and a local strengthening. The five-vertex threshold itself is classical, and existing results already imply the formula for sufficiently large $n$.

## Question and scope

[Qianlong Yin and Baoyindureng Wu, Discrete Applied Mathematics 387 (2026), 129–136, Problem 1](https://www.sciencedirect.com/science/article/pii/S0166218X26001447) ask, for $n\ge k'\ge k+1$, “what is the minimum integer $f(n,k,k')$” ensuring that every finite simple undirected $k$-connected graph on $n$ vertices of at least that minimum degree “contains a $k$-connected subgraph of all possible orders from $k'$ to $n$?”

The specialisation here is $k=3$, $k'=5$. No claim is made for the general problem or for all smaller orders in the two other residue classes. The cutoff 31 is sufficient. Its optimality is not asserted.

## What the formal statements prove

All names below are in the Lean namespace D30KAPlus. Write $d$ for a nonnegative integer and $\delta(G)$ for minimum degree.

| Theorem | Statement |
|---|---|
| yin_wu_three_five | For every $n\ge31$, the forcing property at degree $d$ holds if and only if $d$ is at least the displayed value. |
| yin_wu | For $m\ge2$, the exact thresholds at $4m$ and $4m-1$ are $2m+2$ and $2m+1$. |
| yin_wu_rest | For $m\ge9$, the exact thresholds at $4m-2$ and $4m-3$ are $2m$ and $2m-1$. |
| half_orders | If $d\ge17$, $2d\in\{n+1,n+2\}$, $n+1-d$ is odd and $\delta(G)\ge d$, every order from five to $n$ occurs. The witnesses can be chosen separately. |
| all_orders | For $\delta(G)\ge d$ and $2d\ge n+3$, every order from five to $n$ occurs. |
| edge_chain | Under the same stronger bound, any given edge is in an induced three-connected five-set that starts a single nested chain up to the whole graph. |
| grow | Under the same stronger bound, every induced three-connected set of at least five vertices starts such a chain at its own order. |

The four upper-bound statements need no assumption of initial three-connectivity. The predicate Forces quantifies over all finite simple three-connected hosts, with decidable equality and adjacency available on finite sets by classical logic. Its lower-bound witnesses are three-connected. Robust requires at least four vertices and excludes a proper nonempty set closed under adjacency among survivors after deletion of at most two vertices. This is the component criterion for three-connectivity. Deleting vertices outside the set has no effect. Passing to the induced graph preserves every surviving connection. The function nb counts neighbours through its cardinality, misses counts non-neighbours including the vertex itself when present, and Chain uses a single family with consecutive inclusion and exact sizes. A five-vertex wheel here means a four-cycle with a hub. The formal edge conclusion specifies a three-connected induced five-set, allowing extra edges.

## Proof outline

**Lower bound.** Write $n=4m-r$ with $0\le r\le3$ in the ranges above. Join two parts of order $2m$ completely and add a perfect matching inside each part. Delete $r$ vertices. The remaining graph has minimum degree at least $2m+1-r$. Each part still has a vertex after any two further deletions, so connectivity survives. In every five-set, deleting the smaller part leaves at least three vertices of maximum degree one. Thus order five is impossible. This excludes every smaller proposed degree, while complete graphs witness that the claimed sufficient thresholds are attainable.

**Prescribed edge.** Suppose the edge $ab$ lies in no suitable five-set. Put $C=N(a)\cap N(b)$, $t=|C|$, $U=N(a)\cup N(b)$ and $p=\deg(a)$. Then $t\ge3$. Any vertex in $U$ other than $a,b$ sees at most one member of $C$, since two would form a wheel with the edge. Counting incidences from $C$ to $N(a)\setminus\{b\}$ gives $t(p+d-n-1)\le p-1$, so $2t<d$. Counting from three members of $C$ to the $w=|U|-2$ other vertices gives $3(w+d-n)\le w$. This contradicts $w\ge 2d-t-2$ and $2d\ge n+3$.

**Order five at the smaller degree.** The formal proof is self-contained. Suppose no three-connected five-set exists. An edge has a common neighbour since $2d>n$. On a triangle, if every pair had at most four common neighbours, the union of the three neighbourhoods would have size at least $3d-12>n$. Choose an edge with $c=|C|\ge5$ and put $w=|U|-2$ as above. Counting from all of $C$ gives $c(w+d-n)\le w$. If $c\le d-3$, then $h=w+d-n\ge2$ and $w\le h+d-1\le2h+c$, contradicting $ch\le w$ for $c\ge5$. Hence $c\ge d-2$.

Let $B=V\setminus C$ and let $L$ consist of vertices with at most one neighbour in $C$. Then $C\subseteq L$ and each vertex in $L$ misses at most two vertices of $B$. A vertex outside $L$ has two neighbours in $C$ and thus at most five neighbours in $B$, since two additional common neighbours would form a wheel. It misses at most five vertices of $C$, as $c\le n+1-d\le d$. Neither $L$ nor its complement can contain a vertex with two neighbours in its own class. In $L$ the three vertices would share at least $|B|-6\ge2$ neighbours in $B$. Outside $L$ they would share at least $d-5-10\ge2$ neighbours in $C$. Either gives a wheel. Each class consequently has size at most $n+1-d$, with equality requiring a perfect matching. That size is odd, so both classes have size at most $n-d$, contradicting $2d>n$.

**Reaching the next order.** Adding a vertex with three neighbours in a three-connected set preserves three-connectivity. If a proper set of order $s\ge5$ admits no such addition, counting crossing edges gives $s(d+1-s)\le2(n-s)$ and the outside degrees give $s\le n-d+1$. Under the stronger bound, $s\le d-2$, but $s(d+3-s)\ge5(d-2)>2n$ on this interval. This proves growth from every such starting set.

Under the hypotheses of half_orders, the same count confines a stall to $d-1\le s\le d$. At least five vertices in the set have at most two outside neighbours each, by the crossing-edge bound and $d\ge17$. Choose five of them and $s-4$ vertices outside containing all their outside neighbours. Each piece misses at most one other vertex per vertex internally, so both remain connected after any two deletions. Every chosen vertex in the first piece has a crossing edge, and each outside vertex accounts for at most two of the five. Two deletions therefore cannot block them all. The union gives order $s+1$, possibly replacing vertices. Induction gives all orders.

## Attribution and earlier results

| Source | What it gives |
|---|---|
| [Yin and Wu, Theorem 2.2 and concluding remarks](https://www.sciencedirect.com/science/article/pii/S0166218X26001447) | Their $f(n,k,k+1)=n-\lceil n/k\rceil+1$ starts at four when $k=3$. By monotonicity this gives the same upper bounds at $n=7,8$, but a weaker upper bound for the listed orders from 11 onward. Their other main estimate concerns $k=2$. Neither determines the requested values in general. The [bibliography](https://api.crossref.org/works/10.1016/j.dam.2026.03.003) includes Turán on cliques, Bondy on cycles, Hamidoune on critical connectivity and Reiman on four-cycles. No formula for this case was identified in those references. |
| [Surahmat and E. T. Baskoro (2001), as stated in Chen, Zhang and Zhang, Theorem A](https://www.sciencedirect.com/science/article/pii/S0195669803002208/pdf#page=2) | Their star–wheel Ramsey formula already gives the order-five threshold in all four residue classes. See the calculation below. |
| [Dzido and Jastrzębski, §3.1](https://mostwiedzy.pl/pl/publication/download/1/turan-numbers-for-odd-wheels_17708.pdf#page=2) | The joined matching construction and the equivalence of a five-vertex wheel with minimum degree at least three on five vertices are classical. |
| [Heng Yang, v3, Theorem 1.5](https://arxiv.org/html/2607.18964v3) | At $k=q=3$, all orders six through $n$ occur for sufficiently large three-connected graphs with minimum degree at least $n/3$. Together with the star–wheel result and the explicit lower examples, this implies the displayed formula for all sufficiently large $n$. The theorem supplies no cutoff of 31. |
| [Karen Gunderson, §3–4](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v27i2p37/8094) | Three-neighbour growth, the cut estimate and obstructions near half the graph have precedents in bootstrap percolation. A percolating set need not be a prescribed three-connected start. |
| [Limin Gao and Qing Cui, Hexagon 2612.10269v1, 28 December 2026](https://hexagonmath.org/2612.10269v1) | Credit for the $k=2$, starting-order-four result. They give a sharp sufficient bound for infinitely many orders and the least counterexample order at each fixed minimum degree. [Ozeki and Ueoro](https://arxiv.org/abs/2608.17478v2) and [Tian and Ye, v2](https://arxiv.org/abs/2612.39670v2) also concern $k=2$. |

In the Ramsey notation $S_t$ has $t$ vertices and $W_4$ has five. A graph with minimum degree at least $d$ has complement of maximum degree at most $n-1-d$, hence no $S_{n-d+1}$. At $n=4m-r$, $d=2m+2-r$, the star order is $2m-1$. The odd case gives $R(S_{2m-1},W_4)=4m-3\le n$. One degree lower the even case gives $R(S_{2m},W_4)=4m+1>n$. The explicit joined matching examples supply the required three-connected lower witnesses. On five vertices, three-connectivity forces minimum degree three, so the missing edges form a matching. Conversely such a graph contains a spanning wheel and is three-connected.

**Assessment.** The nontrivial additional claims are the effective range down to 31, the two infinite classes from $m=2$, and the prescribed-edge and nested results under the stronger hypothesis. The replacement argument handles a genuine obstruction to growing a given set. No matching earlier statement was found for this package. No priority claim is made.

## Verification and limits

The reviewed source has SHA-256
`320c7242a3379db3a491fc2ec3b56f449c6d48bd8775260714e2bd5960494dea`.
A fresh compilation was warning-free. All seven headline theorems used only propext, Classical.choice and Quot.sound. Leanchecker replayed the newly compiled module. A deliberately absent module failed as expected. Independent finite tests checked the wheel equivalence, the two sides of the bound and the distinction between extension and replacement.

To repeat the kernel check with Lean 4.37.0-rc1 and matching Mathlib, compile D30KAPlus.lean to a fresh D30KAPlus.olean, prepend its output directory to LEAN_PATH in the same environment and run `leanchecker -v D30KAPlus`. Compare the hash before and after and read all seven printed axiom lists.

The literature review used the published question, accessible theorem and conclusion excerpts, bibliographic records and related articles. It did not include full-text reading of every cited work or verification of all external proofs. No exhaustive global priority search or independent enumeration of large graphs is claimed.
