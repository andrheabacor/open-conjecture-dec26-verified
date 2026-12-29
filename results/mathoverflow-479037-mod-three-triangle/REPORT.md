# An integer-polynomial triangle for the modulo-three diagonal

**Yes, for the second question of [MathOverflow 479037](https://mathoverflow.net/questions/479037).** A symmetric table over $\mathbb Z[X]$ gives every output of the length-$3m$ algorithm. Its recurrence uses a fixed number of neighbouring entries. The algorithm and its divisions disappear from the rules for filling the table.

## What was asked

The [post by user231922, 17 September 2024](https://mathoverflow.net/questions/479037) asks in its last paragraph, “Is there a similar integer coefficients (say, $R_q(n,k)$) for the case where $\nu$ has length $3m$ …?” The rest of the question specifies the upper endpoint $3m-2i$ and the change to residues modulo three. The comparison table is itself given by a recurrence. The question imposes no closed form, prescribed off-diagonal rule or complexity bound.

For $m\ge1$, take $v_1,\ldots,v_{3m}$ all equal to one and $t_n=[n=1]$ for $1\le n\le m$. For $i=1,\ldots,m-1$ update in increasing order of $j$ from $i+1$ through $3m-2i$ inclusive,

$$
v_j\gets q^{-1}v_{j+((j-i)\bmod3)}+v_{j-1}.
$$

After each pass set $t_{i+1}=q^i v_{i+1}$. The first question concerns a different, length-$2m$ algorithm.

## The table

It is convenient to give the recurrence directly in row and column coordinates. For integers $0\le a\le b$ put

$$
\begin{aligned}
R(0,b)&=1,\\
R(a,a)&=X R(a-1,a-1)+R(a-1,a) &&(a\ge1),\\
R(a,b)&=R(a,b-1)+c R(a-1,b-1)+R(a-1,b)-L &&(1\le a<b),
\end{aligned}
$$

where $c=1$ if $b=a+1$ and $c=2$ otherwise. Take $L=0$ for $a<3$ and $L=R(a-3,b-1)$ for $a\ge3$. Extend by symmetry, and write $R_q$ for evaluation at $X=q$.

**For every field, every nonzero element $q$ of that field and every $1\le n\le m$, the output is $t_n=R_q(n-1,n-1)$.** In particular take nonzero integers inside the rationals, or the indeterminate inside the field of rational functions. The polynomial table also specializes at zero, where the source division is undefined.

Fill the region $0\le a\le b<m$ by increasing $a$, then increasing $b$. Every dependency is already present, including the correction three rows back. This gives a unique table for these rules, without requiring uniqueness among all possible answers. The diagonal starts with $1$, $X+1$, $X^2+2X+3$, $X^3+3X^2+7X+12$.

## Why the recurrence works

Write $W_i(d)$ for the polynomial representing $q^i v_{i+1+d}$ just after pass $i$, valid when $3i+d<3m$. The initial state is pass zero. In each update the right-hand entry is still old, even if its offset is zero. The left neighbour has just been updated except on the first step, where it is unchanged. The resulting polynomial rules are

$$
\begin{aligned}
W_0(d)&=1,\\
W_{i+1}(0)&=XW_i(0)+W_i(2),\\
W_{i+1}(d+1)-W_{i+1}(d)&=W_i(d+2+((d+2)\bmod3)).
\end{aligned}
$$

The polynomial rules extend to all nonnegative indices. In the actual vector, pass $i\ge1$ reads no farther right than $3m-2i+2\le3m$. Its leftmost read is $i$. The proof keeps the old entries in the previous active range.

Retain $B(i,0)=W_i(0)$ and $B(i,r+1)=W_i(3r+2)$ for $r\ge0$. The key elimination is

$$
 W_i(3r+4)+W_i(3r+3)
 =B(i,r+1)+B(i,r+2)-L,
$$

using $a=i+1$, $b=i+r+2$ in the definition of $L$. For $i\ge1$ the two summands on the left are $W_i(3r+5)-W_{i-1}(3r+6)$ and $W_i(3r+2)+W_{i-1}(3r+5)$. The leftover difference is zero at $i=1$ and equals $-W_{i-2}(3r+8)$ for $i\ge2$. At $i=0$ the identity follows from the constant row.

Those two summands are precisely the increments from $W_{i+1}(3r)$ to $W_{i+1}(3r+2)$. For $r>0$ the value at $3r$ already includes one extra $B(i,r+1)$ beyond $B(i+1,r)$. For $r=0$ it is the diagonal itself. This proves the off-diagonal rule, including its exceptional coefficient. Hence $R(a,b)=B(a,b-a)$ for $a\le b$. The first entry of each pass is recorded once and survives all later passes. The case $m=1$ returns just $1$.

## The formal-series companion

For $d\ge0$ set $G_d=\sum_{i\ge0}B(i,d)z^i$ in $\mathbb Z[X][[z]]$. Put $F=G_0$, $A=1+zXF$, $D=F-A$, $T_0=F-zG_1=A$ and $T_d=G_d$ for $d>0$. Then

$$
 T_{d+1}T_0=T_dT_1,\qquad zA^3=(1-2z)DA^2-D^2A+zD^3.
$$

The modified boundary makes the recurrence uniform,
$T_{d+1}=T_d+z(2T_{d+1}+T_{d+2}-z^2T_{d+3})$.
The differences $T_{d+1}T_0-T_dT_1$ satisfy the same recurrence and vanish at $d=0$. Induction first on coefficient degree, then on gap, makes every difference zero. Multiply the gap-zero equation by $zT_0^2$ and eliminate $T_2,T_3$ by these identities, using $zT_1=D$. This proves the cubic without analytic assumptions.

## What is already known

The following comparison is an elementary deduction alongside the formal proofs. Put $h(k)=k+(k\bmod3)$ and $U_i(k)=W_i(h(k))$. Summing the increments above gives

$$
U_0(k)=1,\qquad U_{i+1}(k)=XU_i(0)+\sum_{j=1}^{h(k)+1} U_i(j).
$$

At $X=1$ this is **exactly** Mikhail Kurkov’s [OEIS A369518](https://oeis.org/A369518). Its column zero is the shifted [A301897](https://oeis.org/A301897). Indeed $B(i,0)=U_i(0)$ and $B(i,d)=U_i(3d-2)$ for $d\ge1$. The array here weights column zero, retains only selected columns and eliminates the others. The fixed-neighbour rule on the smaller triangle and its proof against the specific in-place loop are the contribution.

This also explains the degree of novelty of the cubic. Write $H=F|_{X=1}$. The change in the transition from $X=1$ adds $(X-1)U_i(0)$ times the constant initial row at each step. Propagating each such addition by the unweighted transition gives
$F=H+(X-1)zFH$, so $F=H/(1-(X-1)zH)$. The denominator has constant term one. Substituting this into the companion cubic and clearing the denominator cubed gives exactly

$$
z^3H^3+(4z^2-3z+1)H^2+(5z-3)H+2=0,
$$

the shifted equation in [Terence Tao’s answer to MO 449361](https://mathoverflow.net/a/449471). The companion supplies a direct formal proof via the gap identities. The parameter alone adds no independent open-problem claim.

| Prior source | Scope found |
|---|---|
| [MO 479037](https://mathoverflow.net/questions/479037) | The API returned no answers on 30 December 2026 NZDT. The four comments concern costs, symmetry, boundaries and notation. |
| [Left to Solve statement, lines 53–55](https://github.com/lefttosolve2/open-math-agents/blob/main/statements/mo-479037.lean#L53-L55) and [proof](https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/mo-479037.lean) | The statement explicitly omits the second question. The earlier proof also uses scaled entries, for modulus two. Checked the relevant changes and discussion in PRs 77764, 77874, 99888, 126375 and 386427. |
| [Formal Conjectures PR 12477](https://github.com/google-deepmind/formal-conjectures/pull/12477) | Closed unmerged. Its proposed declaration concerns modulus two. This result answers the separate question in the source post. |
| [MO 449361](https://mathoverflow.net/questions/449361), [Alexander Woo](https://arxiv.org/abs/2201.12949) and [Zixuan He, WRS-P003592](https://worldresearchstate.com/research/papers/WRS-P003592/v/1/) | The unweighted count and cubic have substantial prior work. Will Sawin described the words, Martin Rubey discussed counting zeros and He treats the decomposition into blocks starting at zeros. The factor $X$ above marks returns to zero after the starting zero. No new permutation enumeration or bijection is claimed. |
| Wider searches | Searched problem and sequence identifiers, title, coefficient prefixes and related terms across the web, arXiv, OEIS, the WRS text index, PALOMAR and public GitHub material. No earlier solution giving this compressed rule for the source algorithm was located. |

## Formal scope and checks

In the namespace `D30X3`, `initial`, `diagonal` and `off_diagonal` give the three rules in gap coordinates. The Lean construction first defines the polynomials by scaled cells. These theorems show the independent filling order computes them. The theorem `scaled` relates every active cell to the one-based sequential algorithm, and `mod_three_diagonal` identifies the recorded outputs. In `D30X3.Series`, `geometric` is the cross-product identity for every modified gap and `diagonal_cubic` is the displayed equation. The comparison to prior work is a mathematical explanation outside these theorems.

Both modules compiled without warnings under Lean 4.37.0-rc1 with Mathlib. All seven axiom lists contained only `propext`, `Classical.choice` and `Quot.sound`. Independent kernel replay passed for both freshly compiled objects. For reproduction, compile `Dec26Conjectures.D30X3` first, make its object available to `Series`, then compile the latter. Use `leanchecker -v` on each module with those objects first on the search path.

An independent check used Laurent polynomials to run every length from 1 through 27 exactly. All outputs and retained triangular entries agreed with the direct table above. The first four diagonal polynomials and the unweighted OEIS prefix served as positive controls. Changing the modulus, reading the stale left entry, dropping the lag correction or changing the coefficient next to the diagonal all produced discrepancies. Exact convolution through $z^{20}$ checked the cubic, the weighted transformation and the cross-product identities for gaps zero through five. Altered equations failed. Symbolic expansion independently checked the reduction to Tao’s equation.

The checks establish the stated identities. They do not determine historical priority, exhaust the literature, audit every repository branch or certify the external permutation results.
