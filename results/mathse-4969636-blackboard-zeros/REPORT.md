# Maximum number of zeros on a blackboard

**Full answer.** Start with one copy of each integer from 1 through n. In a move erase two occurrences a and b, then write their sum and twice their absolute difference. The largest number of simultaneous zeros after finitely many moves is

- 0 for n = 0 or 1,
- n − 1 for n ≥ 2 with n ≡ 0 or 3 modulo 4,
- n − 2 for n ≥ 2 with n ≡ 1 or 2 modulo 4.

[Sheep, Math.SE 4969636, 10 September 2024](https://math.stackexchange.com/questions/4969636/sum-and-difference-of-integers-on-a-blackboard) asks for “the biggest natural number $N$, such that $N$ zeroes are written on the blackboard after a finite amount of operations.” The question allows zero as the answer for n = 2. The empty board is included here by convention.

For example, with n = 7 the following successive input pairs leave six zeros and 64. This improves on the five zeros described in the comments.

```text
(4,5) (7,9) (3,6) (1,9) (6,10) (2,2) (4,4) (8,8) (16,16) (16,16) (32,32)
```

## Proof

**Upper bound.** The total increases by 2|a−b|. Thus a nonempty starting board always has positive total and keeps the parity of n(n+1)/2. For n ≥ 2, consider the first time just one positive entry remains. The last two positive entries must have been equal, because only a pair of equal positives reduces their number. Their sum is even. So an odd starting total forces at least two positive entries forever. The odd cases are exactly the residues 1 and 2 modulo 4. This argument generalises the [64th German Mathematics Olympiad solution to problem 641214, pp. 54–55](https://www.fvstein.de/fileadmin/redaktion/Lernen/Mathematisch-naturwissenschaftlich/Mathematik/0_Dateien/MO641_Loesungen_und_Aufgaben_5-12.pdf#page=54), which gives the exact answer for n = 6.

**Construction.** Call a board good if it can be reduced to two equal powers of two and at least one zero, with all other entries zero. From x,x,0 play x with 0 and then x with x. The result is 2x,2x,0. Thus two pairs of powers of two can be raised to the same level using one spare zero and then merged twice to give one pair. A good board can absorb any number of such pairs and any other good board. Scaling a good board by four preserves goodness because both outputs scale by four.

Write S(n) for the initial board. We prove that S(n) is good for n ≥ 3 in residues 0 and 3. For positive multiples of four we also allow an extra 2. The explicit starting plays in `base3`, `base4`, `base7` and `base8` give survivor pairs of value 8, 16, 32 and 64 respectively. With the extra 2, `base4extra` and `base8extra` give pairs of value 8 and 32.

For n ≥ 11 choose the power of two p with p < n ≤ 2p. Set aside the last entry if n = 2p. Let m = min(n−p,p−1). Play the pairs p−i and p+i for i = 1 through m. Each yields 2p and 4i. This leaves the centre p, the prefix S(p−m−1) and the scaled board 4S(m), besides the copies of 2p. Both smaller lengths are 0 or 3 modulo 4, and m ≥ 3. By strong induction the scaled board and any nonempty prefix are good.

The following order of play puts every surplus positive entry into a pair.

1. After the first two symmetric pairs, merge the two sums 2p to make 4p and a zero. Play this zero with p/2 to make a second p while retaining p/2. Since p ≥ 8, neither of the first two pairs used p/2.
2. If m ≥ 4, use the next two symmetric pairs and merge their sums to get a second 4p and another zero. If there is an extra 2, play the zero with the still available 1 to get a matching 2 while retaining the 1. Complete the remaining symmetric pairs. If the number of remaining copies of 2p, counting the set-aside entry, is odd, merge the two centres p to make one more 2p and a zero. Otherwise retain both centres as a pair.
3. If m = 3, there is no extra 2 or set-aside entry. Play the third symmetric pair, then merge the centres to obtain another 2p and a zero. Play that zero with a 2p to make a second 4p while retaining both copies of 2p.

Absorb these pairs into the good smaller boards. A final merge leaves one positive. For residue 1 with n ≥ 5, leave n untouched and apply the construction to S(n−1). For residue 2 with n ≥ 6, first play n−1 with n, leave their sum untouched and use S(n−2) with the extra 2. Both cases end with two positives. For n ≤ 2 no moves are needed.

## Formal statement

In [N1P2.lean](../../Dec26Conjectures/N1P2.lean), `N1P2.upper` bounds the number of zeros on every reachable board. `N1P2.lower` constructs a reachable board attaining the bound for every natural n. `N1P2.maximum_zeros` proves both statements together, without a move bound or additional assumptions. `N1P2.allGood` and `N1P2.plusTwo` prove the ordinary and extra-2 constructions under the conditions above.

The source discussion credits Exodd and abacaba with small cases, and Srini and Sheep report five zeros for n = 7. The all-size construction is the substantive step beyond the sources located. No claim of priority is made.
