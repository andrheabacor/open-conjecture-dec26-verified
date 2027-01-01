# Hardin’s recurrence for OEIS A200662 and its minimal order

**Result.** The empirical formula in [OEIS A200662](https://oeis.org/A200662) holds at every index where it uses only terms of that entry. Order 27 is minimal even if a homogeneous linear recurrence with constant integer coefficients need only hold eventually.

## What is counted

R. H. Hardin’s entry, dated 20 November 2011, describes the sequence as

> Number of 0..2 arrays x(0..n-1) of n elements with each no smaller than the sum of its three previous neighbors modulo 3.

[Revision 9](https://oeis.org/A200662/internal) is dated 3 October 2025. The formula is labelled “Empirical” with no separate date, attribution or explicit starting inequality. The entry gives a formula to verify, with no explicit question or minimality claim. The order lower bound is an additional result.

For each ternary word of length n, at position i starting from 0 require

    x[i] ≥ (sum of x[j] for max(0,i−3) ≤ j < i) mod 3.

Take the residue in {0,1,2}. The first digit is free. The second is at least the first. The third is at least the residue of the first two digits’ sum. This uses all available predecessors, equivalently padding on the left with zeros. It gives 3, 6 and 12 possibilities, respectively. This reading agrees with the entry’s examples, [column 2 of A200668](https://oeis.org/A200668) and the [jOEIS implementation](https://github.com/archmageirvine/joeis/blob/master/src/irvine/oeis/a200/A200662.java).

## Exact recurrence

Write a(n) for the count. For every n ≥ 28,

    a(n) = ∑_{j=1}^{27} c[j] a(n−j)
    c = [3,−3,4,−6,7,−9,8,−6,5,−4,5,−5,0,2,−3,2,1,−2,5,−3,1,−1,0,−1,1,−1,1].

The coefficients are in increasing lag order. Lags 13 and 23 are absent in the printed formula. The OEIS offset is 1,1. Counting the empty word once extends the identity to n = 27.

## Proof

For each triple h = (x,y,z), let V_m(h) count length-m continuations with those preceding letters in chronological order. The empty prefix supplies the history (0,0,0). The proof allows any of the 27 triples as initial data. It needs no assumption about reachability.

Start with V_0 identically one. Splitting every word uniquely into its first letter d and its tail gives V_{m+1} = T V_m, where

    (T v)(x,y,z) = ∑ v(y,z,d) over d ∈ {0,1,2} with d ≥ (x+y+z) mod 3.

The Lean definition sums a recursively checked indicator over all functions from the positions to the alphabet. The transfer rule follows by a bijection. Lean verifies the continuation counts in the finite tables successively from that rule. For all 27 coordinates it verifies V_27 = ∑ c[j] V_{27−j}. Applying the additive operator T repeatedly proves the identity at every later length (**N1P5.all_histories**). Taking the zero history gives **N1P5.hardin**.

To test order, form H[i,j] = a(i+1+j) for 0 ≤ i,j ≤ 26. From the same verified counts through length 53, Lean checks an integer row combination of H yielding 26 zeros followed by 15921272258684357. Any integer vector b with H b = 0 must therefore have b[26] = 0. In particular this applies to a relation ∑ b[j] a(m+j) = 0 valid at every positive start m (**N1P5.minimal**).

The residual sequence R(m) = ∑ b[j] a(m+j) itself satisfies the order-27 recurrence by linearity. Because c[27] = 1, if all R(m) vanish from some cutoff on, the preceding value vanishes too. Inducting down to zero proves the same last-coefficient obstruction for every cutoff (**N1P5.minimal_eventually**). An order-r relation for r ≤ 26 can be shifted by 26−r places and padded on the left with zero coefficients. Its nonzero coefficient on the latest term would then occupy position 26, a contradiction. This explains the scope of minimality. The formal statements use integers and homogeneous constant-coefficient relations.

## Verification and context

The proof was independently compiled and replayed with Lean 4.37.0-rc1. The four named theorems use only propext, Classical.choice and Quot.sound. No external computation is assumed by the proof. Independent word enumeration and forward counting agreed with all 16 example columns, all 32 displayed terms and the entire [210-term table](https://oeis.org/A200662/b200662.txt).

The moving-window algorithm already appears in Gregory Morse’s [ModularWindowArray](https://github.com/archmageirvine/joeis/blob/master/src/irvine/oeis/ModularWindowArray.java). The jOEIS selector credits Georg Fischer and Gregory Morse. Related formal enumeration work includes [other Hardin array sequences](https://github.com/lefttosolve2/open-math-agents/pull/73527) and a [different transfer recurrence](https://github.com/blakestone-x/math/blob/HEAD/A250582/hardin-transfer-recurrence-1038/proof.md). Searches on 1 January 2027 found no prior proof for this particular formula. Priority remains uncertain.

This is a short computational enumeration result using standard methods. Its contribution is a checked proof of the specific empirical formula and the exact order, including arbitrary cutoffs. It is suitable for an OEIS proof note or formal proof collection. It supplies no new general transfer method.
