# Open Conjecture Proofs (Lean 4 — 4-Gate Verified)

Machine-checked Lean 4 proofs of previously open mathematical problems. Every result in this repository has passed a four-gate audit before publication:

1. **Lean 4 kernel verification** — compiles cleanly with `lake env lean` (exit 0, zero warnings, zero linter suppressions, no `sorry`, `admit`, `native_decide`, or custom axioms). Every headline theorem depends only on standard axioms (`propext`, `Classical.choice`, `Quot.sound`).
2. **Semantic fidelity** — formal definitions and theorem statements match the source paper's exact definitions and scope, with no hidden weakening or missing edge cases.
3. **Independent computational verification** — separate verification scripts (not the prover's generator or solver) independently check witnesses, certificates, and edge cases.
4. **Global prior-art audit** — unscoped public GitHub, arXiv, PALOMAR, and web searches run prior to publication, plus OpenAlex when it was available (it was not for some results; each report lists its search gaps). Results with valid proofs where earlier public solutions are found are excluded from this repository.

**Where Lean stops:** some results also need a written step outside Lean, and their entries say so. The two largest cases are `D30X8` and `D30X9`: Lean checks key parts of each, but the full answers rest on written proofs that have only been reviewed by AI. No result here has been reviewed by a human expert unless its entry says otherwise.

## Verified Results

| Problem | Source | Verdict | Lean Module | Key Theorem |
|---|---|---|---|---|
| LinkStones on the ordinary 8×8 board | [arXiv:2612.31793v1](https://arxiv.org/abs/2612.31793) (p. 2) | First player wins (opening `(1,1)`, 0-indexed) | [`Dec26Conjectures/C7LinkStones.lean`](Dec26Conjectures/C7LinkStones.lean) | `C7LinkStones.first_player_wins_8x8` |
| Acyclic edge coloring (`Δ ≤ 5` and `Δ ≤ 6`) | Fiamčík 1978 / Alon–Sudakov–Zaks 2001 ([`formal-conjectures`](https://github.com/google-deepmind/formal-conjectures/blob/d3dbc6f0a6e87ee69238d653b045db30ca5a6c63/FormalConjectures/Paper/AcyclicEdgeColoringConjecture.lean)) | `Δ ≤ 5 ⇒ a'(G) ≤ 10`; `Δ ≤ 6 ⇒ a'(G) ≤ 13` (qualified novelty*; now improved to 9 and 12 by `D30A5`) | [`Dec26Conjectures/F2AcyclicEdgeClaude.lean`](Dec26Conjectures/F2AcyclicEdgeClaude.lean) | `F2AcyclicEdgeClaude.acyclicEdgeColourable_ten_of_maxDegree_le_five`, `acyclicEdgeColourable_thirteen_of_maxDegree_le_six` |
| Kashima's conjecture on 2-connected subgraphs | [arXiv:2612.39670](https://arxiv.org/abs/2612.39670) (Conj. 1.3) / [arXiv:2608.17478](https://arxiv.org/abs/2608.17478) | **Proved in full:** every 2-connected `n`-vertex finite simple graph `G` with `δ(G) ≥ √(3n)` has 2-connected subgraphs of every order `4..n` (a stronger result by Gao and Cui was deposited on 28 December, see below) | [`Dec26Conjectures/W6Kashima2ConnClaude.lean`](Dec26Conjectures/W6Kashima2ConnClaude.lean) | `W6Kashima.kashima_conjecture`, `W6Kashima.kashima_nat` |
| Tuza's conjecture partial bound (`3τ ≤ t + 2ν`) | Tuza 1981 / CDHT 2016 ([arXiv:1605.01816](https://arxiv.org/abs/1605.01816)) / [`formal-conjectures`](https://github.com/google-deepmind/formal-conjectures/blob/d3dbc6f0a6e87ee69238d653b045db30ca5a6c63/FormalConjectures/Wikipedia/TuzaConjecture.lean) | `3τ(G) ≤ t(G) + 2ν(G)` and `t ≤ 4ν ⇒ τ ≤ 2ν` (full conjecture remains open; qualified novelty†) | [`Dec26Conjectures/F5TuzaClaude.lean`](Dec26Conjectures/F5TuzaClaude.lean) | `F5TuzaClaude.three_mul_cover_le`, `tuza_of_triangleCount_le`, `tuza_of_edge_threshold_lt_two` |
| Star edge coloring (`st'(G) ≤ Δ² − Δ + 1`, `Δ ≥ 3`) | Liu–Deng 2008 / Dvořák–Mohar–Šámal 2013 / Melinder 2020 | Universal bound `Δ² − Δ + 1` for all finite simple graphs & loopless multigraphs of maximum degree at most `Δ`, where `Δ ≥ 3` (`Δ = 4, 5, 6 ⇒ 13, 21, 31`; beats stated explicit bounds for `4 ≤ Δ ≤ 13`; qualified novelty‡) | [`Dec26Conjectures/F8StarEdgeClaude.lean`](Dec26Conjectures/F8StarEdgeClaude.lean) | `F8StarEdgeClaude.starEdgeColourable_of_maxDegree_le`, `starChromaticIndex_le`, `multi` |
| Heron beanstalks: is the closure always finite? | [MathOverflow 515749](https://mathoverflow.net/questions/515749) (Question 1) | **Disproved:** infinite for every `n ≥ 3,649`, and for every `n ≥ 7,897` with three distinct sides (neither start shown minimal) | [`Dec26Conjectures/M6Mo515749Codex.lean`](Dec26Conjectures/M6Mo515749Codex.lean) | `M6Mo515749Codex.mathoverflow_515749_disproved`, `infinite_for_all_ge_3649`, `scalene_infinite_for_all_ge_7897` |
| Acyclic edge coloring (`Δ ≤ 7` and `Δ ≤ 8`) | Fiamčík 1978 / Alon–Sudakov–Zaks 2001 | `Δ ≤ 7 ⇒ a'(G) ≤ 15`; `Δ ≤ 8 ⇒ a'(G) ≤ 18` (full conjecture remains open; two withdrawn papers claimed less, see report) | [`Dec26Conjectures/F2cAcyclicD7Codex.lean`](Dec26Conjectures/F2cAcyclicD7Codex.lean) | `F2cAcyclicD7Codex.acyclicEdgeColourable_fifteen_of_maxDegree_le_seven`, `acyclicEdgeColourable_eighteen_of_maxDegree_le_eight` |
| Oriented diameter with large minimum degree | [arXiv:2612.40225](https://arxiv.org/abs/2612.40225) (Section 6) | **Partial:** `od(G) ≤ ⌊3n/(δ+1)⌋` for Hamiltonian graphs when `(δ+1)² ≥ 20n(⌊log₂ n⌋+1)`, and for connected bridgeless graphs when `(δ+1)² ≥ 100n(⌊log₂ n⌋+1)` (full conjecture remains open) | [`Dec26Conjectures/NightN02a.lean`](Dec26Conjectures/NightN02a.lean) | `NightN02a.conjecture_of_large_minDegree`, `bridgeless_of_large_minDegree`, `max_orientedDiameter_eq` |
| Hexagonal packing coverage: largest `N` such that any `N` points can be covered | [MathOverflow 520017](https://mathoverflow.net/questions/520017) | **Partial:** `N ≤ 35`, improving Benbennick's `N ≤ 36` by one (the exact value remains open, between 14 and 35) | [`Dec26Conjectures/NightN10.lean`](Dec26Conjectures/NightN10.lean) | `NightN10.hexagonal_cover_le`, `witness_not_coverable` |
| Connected 5-edge partitions (Jünger–Reinelt–Pulleyblank, `s = 5`) | [arXiv:2612.40746](https://arxiv.org/abs/2612.40746) (Conj. 1.1) | **Partial:** `s = 5` holds for finite simple 3-edge-connected graphs whose 3-edge cuts each isolate one vertex, and for cyclically 4-edge-connected cubic graphs (general `s = 5` remains open; others disproved the conjecture for very large `s`) | [`Dec26Conjectures/NightN04a.lean`](Dec26Conjectures/NightN04a.lean) | `three_edge_connected_has_five_partition`, `cyclically_four_edge_connected_cubic_has_five_partition` |
| Which polynomials divide their convolution square? | [MathOverflow 515697](https://mathoverflow.net/questions/515697) | **Partial:** for every even `g ≥ 0`, all but finitely many primes `q` settle every degree `d` with `2d+1 = q^a + g` for some `a ≥ 1`; so settled degrees occur in arbitrarily long runs and in every arithmetic progression (the full question remains open) | [`Dec26Conjectures/PmM5.lean`](Dec26Conjectures/PmM5.lean) | `PmM5.rigid_even_gap`, `rigid_run`, `exists_long_rigid_run`, `infinite_rigid_modEq` |
| Perfect self-tiling tile sets: which orders exist? | [Math.SE 5159194](https://math.stackexchange.com/questions/5159194); Sallows 2012, 2014 | **Partial, now replaced by the every-order result (`PmP08`):** one exists for every order `n ≥ 345`, including primes, plus a formal proof of the order-3 set posted by Grz (orders 12 and 14 were left open here and are covered by `PmP08`) | [`Dec26Conjectures/PmN08Fix.lean`](Dec26Conjectures/PmN08Fix.lean) | `exists_perfect_large`, `trio_perfect` |
| Reverse-and-add: is the 26-step gap between trailing zeros sharp? | [MathOverflow 519961](https://mathoverflow.net/questions/519961) (Question 3) | **Question 3 solved, yes:** sharp for every `k ≥ 5`, with explicit numbers; for `k ≥ 28`, after a reverse-and-add value `m + rev(m)` ending in exactly `k` zeros, a trailing zero always returns within 144 steps (Questions 1 and 4 not answered, Question 2 only in part) | [`Dec26Conjectures/PmN03Fix.lean`](Dec26Conjectures/PmN03Fix.lean) | `question_three`, `family`, `eight_waiting_times`, `zero_returns` |
| When is the isolated-vertex product a true upper bound for network reliability? | Van Mieghem–Liu 2025 and its corrigendum ([arXiv:2510.06247](https://arxiv.org/abs/2510.06247)); found while working on [MathOverflow 516850](https://mathoverflow.net/questions/516850) | **Side result:** true for every finite simple graph with minimum degree at least 2 and `n ≥ 7/p − 4` vertices (`0 < p < 1`), and in general a size condition of order `1/p` is necessary (MathOverflow 516850 itself remains open) | [`Dec26Conjectures/PmM4.lean`](Dec26Conjectures/PmM4.lean) | `PmM4.reliability_lt_prod_linear`, `product_bound_threshold`, `star_fails` |
| Locally irregular edge colouring of snarks | [arXiv:2612.37965](https://arxiv.org/abs/2612.37965) (Conj. 2) | **Partial:** if a cubic graph has index 2, so does its dot product with the Petersen graph along any two disjoint edges of that cubic graph, which gives an infinite class of snarks satisfying the conjecture (the conjecture remains open) | [`Dec26Conjectures/PmS01Fix.lean`](Dec26Conjectures/PmS01Fix.lean) | `chiIrr_dotPetersen`, `GoodSnark.dotPetersen`, `PetersenDot.good` |
| Written on the Wall II, Conjecture 199 (Hamiltonian paths) | DeLaViña 2006 ([`formal-conjectures`](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/WrittenOnTheWallII/GraphConjecture199.lean)) | **Partial:** holds for every connected graph with `4n ≤ 9κ + 8`, where `κ` is the connectivity (the conjecture remains open; range now widened by `D30W1`) | [`Dec26Conjectures/PmM8.lean`](Dec26Conjectures/PmM8.lean) | `PmM8.conjecture199_of_four_mul_card_le`, `hamiltonianPath_of_star_free` |
| Connected `s`-partitions of 3-edge-connected graphs (Jünger–Reinelt–Pulleyblank) | [arXiv:2612.40746](https://arxiv.org/abs/2612.40746) (Conj. 1.1) | **Partial:** the conjecture fails for every `s ≥ 46`; others first disproved it on 27 December 2026 for `s ≥ 53868` (sizes `5 ≤ s ≤ 45` remain open, as far as we know) | [`Dec26Conjectures/NightN04b.lean`](Dec26Conjectures/NightN04b.lean) | `exists_counterexample`, `conjecture_false`, `exists_cubic_counterexample` |
| Black spectra of non-cubic subcubic graphs | A follow-up question to [arXiv:2612.10042](https://arxiv.org/abs/2612.10042) (the question is ours) | **Partial:** the black spectrum has no gaps for every graph of maximum degree at most 3 without a `K₄` minor (the same question for all connected non-cubic subcubic graphs remains open) | [`Dec26Conjectures/PmP05.lean`](Dec26Conjectures/PmP05.lean) | `PmP05.k4MinorFree_interval`, `k4MinorFree_balanced`, `forest_interval` |
| Gallai's path decomposition conjecture (Erdős 583) | [`formal-conjectures`](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/583.lean) | **Partial:** `⌊n/2⌋` paths suffice for every sign-alternating bipartite graph, including biconvex and laminar graphs and blow-ups of forests with unequal parts (the full conjecture remains open) | [`Dec26Conjectures/PmL1.lean`](Dec26Conjectures/PmL1.lean) | `pathDecomp_signAlternating`, `pathDecomp_forestBlowup`, `erdos_583_signAlternating` |
| Ramsey numbers of the four-cycle versus a star (Erdős 552) | [`formal-conjectures`](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/552.lean) | **Partial:** `R(C₄, K_{1,q²−q−t}) = q² − t` for `q = s²`, `s` an odd prime power, and even `t` with `2 ≤ t ≤ s + (q+1)/2`; also `R(C₄, K_{1,199}) = 214` (Erdős's $100 question and the general formula remain open) | [`Dec26Conjectures/PmE2Fix2.lean`](Dec26Conjectures/PmE2Fix2.lean) | `PmE2Fix.odd_square_exact`, `ramsey_199`, `ramsey_582`, `ramsey_2320` |
| Two-colour Rado numbers of shifted Schur equations sharing one addend | Extends Vestal–Glackin Conjecture 4.2 and [arXiv:2612.38934](https://arxiv.org/abs/2612.38934) (the extension is our own question) | **Extension proved:** the number is `4k+5` for any set of equal-parity shifts from `−k−2` to `k` that contains `k`, and exact values for every pair `c ≤ k` of equal parity with `k ≥ −1` | [`Dec26Conjectures/PmA1.lean`](Dec26Conjectures/PmA1.lean) | `PmA1.isRado_of_subset`, `isRado_iff`, `isRado_pair` |
| Do any `k` longest paths of a connected graph share a vertex? | [arXiv:2612.39454](https://arxiv.org/abs/2612.39454) and de Rezende et al. 2013 | **Partial, small:** if every nontrivial block is Hamiltonian, more than `2k/3` of any `k` longest paths share a vertex (for general graphs `k = 3, 4, 5` remain open) | [`Dec26Conjectures/PmP07Fix.lean`](Dec26Conjectures/PmP07Fix.lean) | `PmP07Fix.more_than_two_thirds`, `four_of_five`, `five_of_six` |
| Connected `s`-partitions of cubic graphs (Jünger–Reinelt–Pulleyblank) | [arXiv:2612.40746](https://arxiv.org/abs/2612.40746) (Conj. 1.1) | **Partial, small:** for every `s ≥ 3`, a finite simple cubic graph in which every edge cut separating two cycles has at least `3s − 3` edges has an `s`-partition (a short application of a known orientation theorem; `s = 6` remains open in general) | [`Dec26Conjectures/PmD6.lean`](Dec26Conjectures/PmD6.lean) | `PmD6.cubic_has_s_partition`, `cubic_decomposition` |
| Average set size at least one half (Hachimori–Kashiwabara, related to Frankl's union-closed conjecture) | [arXiv:2511.19833](https://arxiv.org/abs/2511.19833) (Conj. 6.1) | **Equality case and gap only, not a new proof of the conjecture:** Conjecture 6.1 is the inequality, and it appears to follow already from the proof of Theorem 4 of Lozin and Zamaraev (2024). Added here: for self-supporting vertex sets of a finite loopless digraph in which every vertex has an outgoing arc, the average is exactly half only for disjoint directed cycles, and every other weakly connected case has excess (twice the total size minus `n` times the number of sets) at least `n − 2`, which is best possible. Frankl's conjecture is not proved | [`Dec26Conjectures/PmL3.lean`](Dec26Conjectures/PmL3.lean) | `digraph_equality_iff`, `digraph_gap`, `gap_sharp` |
| Connected 5-edge partitions, larger class (Jünger–Reinelt–Pulleyblank, `s = 5`) | [arXiv:2612.40746](https://arxiv.org/abs/2612.40746) (Conj. 1.1) | **Partial:** `s = 5` holds for every finite simple 3-edge-connected graph without five pairwise disjoint "hard" sets, which extends the `NightN04a` result (general `s = 5` remains open) | [`Dec26Conjectures/PmD5.lean`](Dec26Conjectures/PmD5.lean) | `five_partition_of_no_five_hard`, `five_partition_of_easy_three_cuts`, `three_edge_connected_has_five_partition` |
| Perfect self-tiling tile sets of every order | Sallows, Math. Mag. [2012](https://doi.org/10.4169/math.mag.85.5.323) and [2014](https://doi.org/10.4169/math.mag.87.2.100) | **Existence proved for every order `n ≥ 1`**, including 12 and 14, which Sallows reported as lacking, and all primes (orders 1, 2, 3, 4, 9, 10 and 16 were already known). Replaces the `PmN08Fix` partial result | [`Dec26Conjectures/PmP08.lean`](Dec26Conjectures/PmP08.lean) | `PmP08.exists_perfect` |
| Connected `s`-partitions of cubic graphs, counterexamples (add-on to `NightN04b`) | [arXiv:2612.40746](https://arxiv.org/abs/2612.40746) (Conj. 1.1) | **Small add-on:** 3-edge-connected cubic counterexamples for six more sizes, `s = 46, 49, 52, 55, 58, 61`, so the conjecture fails even for cubic graphs for every `s ≥ 46` that is not a multiple of 3 and every `s ≥ 82` (for 3-edge-connected graphs `5 ≤ s ≤ 45` remains open, and for cubic ones also the multiples of 3 from 48 to 81, as far as we know) | [`Dec26Conjectures/PmP04bFix.lean`](Dec26Conjectures/PmP04bFix.lean) | `exists_cubic_counterexample_one`, `exists_cubic_counterexample` |
| Two-colour Rado numbers of `x1 + x2 + c = z`, `y1 + y2 + k = z` | Vestal–Glackin 2025 (Conj. 4.1, already proved by others) and their future-work remark; [arXiv:2612.38934](https://arxiv.org/abs/2612.38934) | **Extension, not a posed open problem:** for shifts that are all even or all odd, with `k` the largest, the known value `4k + 5` also holds for `-k ≤ c ≤ -2`; it is exactly `4k + 6` at `c = -k - 2` when `k ≥ 0`; and it stays `4k + 5` with a third equation when no shift is below `-1` (any number of equations with no shift below `-1` remains unproved) | [`Dec26Conjectures/PmA2.lean`](Dec26Conjectures/PmA2.lean) | `rado_common_sum`, `rado_common_sum_endpoint`, `rado_common_sum_three` |
| Oriented diameter of Hamiltonian graphs without the logarithm | [arXiv:2612.40225](https://arxiv.org/abs/2612.40225) (Section 6) | **Partial:** for every finite simple Hamiltonian graph with `n ≥ 3` vertices and minimum degree `δ`, `od(G) ≤ ⌊3n/(δ+1)⌋` whenever `(δ+1)² ≥ 512n`. This drops the logarithm from `NightN02a` and is better than it from about `n = 2^25` up (a 2026 proof by Ai, Chen and Feng already implies the same scale with a much larger constant; the full conjecture remains open) | [`Dec26Conjectures/D30OD.lean`](Dec26Conjectures/D30OD.lean) | `hamiltonian_log_free`, `restriction_criterion` |
| A smaller minimally 1-tough graph of minimum degree three | [arXiv:2612.38255](https://arxiv.org/abs/2612.38255) (Section 6, first question) | **First question answered, yes:** there is a finite simple graph on 37,916,509,290 vertices with toughness exactly 1, minimum degree 3 and connectivity 3 in which deleting any edge lowers the toughness. The original examples need more than `10^36` vertices (the smallest possible size and the second question, how large the minimum degree can be, remain open) | [`Dec26Conjectures/D30X1.lean`](Dec26Conjectures/D30X1.lean) | `smaller_example`, `kriesell_counterexample_three_connected` |
| Connected 6-edge partitions of cubic graphs (Jünger–Reinelt–Pulleyblank, `s = 6`) | [arXiv:2612.40746](https://arxiv.org/abs/2612.40746) (Conj. 1.1) | **Partial, modest:** every finite simple 3-edge-connected cubic graph has a connected 6-edge partition with at most one smaller final part, with no extra condition on cuts (also follows from a short application of a path-factor theorem of Akiyama and Kano; `s = 6` for general graphs and `s = 5` for cubic graphs remain open) | [`Dec26Conjectures/D30J2.lean`](Dec26Conjectures/D30J2.lean) | `cubic_has_six_partition`, `cubic_six_decomposition` |
| An integer table for the modulo-three Schröder-type algorithm | [MathOverflow 479037](https://mathoverflow.net/questions/479037) (second question) | **Second question answered, yes:** for every field, every nonzero `q` in it and all `1 ≤ n ≤ m`, output `n` of the length-`3m` algorithm is the diagonal entry `R(n−1, n−1)`, evaluated at `q`, of a table of integer polynomials with a fixed short recurrence (the first question was already answered by others; at `q = 1` the underlying array is OEIS A369518) | [`Dec26Conjectures/D30X3.lean`](Dec26Conjectures/D30X3.lean) | `mod_three_diagonal`, `diagonal`, `off_diagonal` |
| Locally irregular edge colouring of treelike snarks | [arXiv:2612.37965](https://arxiv.org/abs/2612.37965) (Conj. 2) | **Partial:** every treelike snark has locally irregular chromatic index exactly 2, and so does every graph built the same way from a finite connected bipartite core with at least one Petersen fragment (the conjecture for all snarks of girth at least 4 remains open) | [`Dec26Conjectures/D30SN.lean`](Dec26Conjectures/D30SN.lean) | `treelike_index_two`, `assembly_index_two`, `index_two` |
| Can interleaving improve the product bound for increasing paths? | [arXiv:2612.43876](https://arxiv.org/abs/2612.43876) (Section 6, item 4, first part) | **First part answered, yes (small):** on the product of a triangle and a pentagon, interleaving the two complete edge lists cuts the longest increasing path from five edges to four (one example settles the question asked; when equality holds in general remains open) | [`Dec26Conjectures/D30X6.lean`](Dec26Conjectures/D30X6.lean) | `interleaving_improves`, `improved_length` |
| Acyclic edge coloring, improved bounds (`Δ ≤ 5` and `Δ ≤ 6`) | Fiamčík 1978 / [Alon–Sudakov–Zaks 2001](https://doi.org/10.1002/jgt.1010) (Conj. 1) | **Partial:** for every finite simple graph, `Δ ≤ 5 ⇒ a'(G) ≤ 9` and `Δ ≤ 6 ⇒ a'(G) ≤ 12`, one colour better in each case than `F2AcyclicEdgeClaude` (the conjecture asks for 7 and 8 and remains open; earlier claims of 9 and 11 were withdrawn by their authors) | [`Dec26Conjectures/D30A5.lean`](Dec26Conjectures/D30A5.lean) | `acyclicEdgeColourable_nine_of_maxDegree_le_five`, `acyclicEdgeColourable_twelve_of_maxDegree_le_six` |
| 3-connected subgraphs of every order from 5 | [Yin and Wu 2026](https://www.sciencedirect.com/science/article/abs/pii/S0166218X26001447) (Problem 1) | **Partial:** for `k = 3` and orders from 5, the exact minimum degree that guarantees them is `⌊n/2⌋ + 2` when `n ≡ 0, 3 (mod 4)` and `⌊n/2⌋ + 1` otherwise, for every `n ≥ 31` (known results already imply this for all sufficiently large `n`; other `k` and starting orders remain open) | [`Dec26Conjectures/D30KAPlus.lean`](Dec26Conjectures/D30KAPlus.lean) | `yin_wu_three_five`, `edge_chain` |
| Who wins the three-field doubling game? | [arXiv:2612.34504](https://arxiv.org/abs/2612.34504) (Section 6, two players) | **Answered for three fields, strict rules:** every starting position is classified as a first-player win, a second-player win or a draw, with a table of at most 29 losing positions per level (moves use two unequal counts, all three equal wins, endless play is a draw; four or more fields were already settled by others) | [`Dec26Conjectures/D30X2.lean`](Dec26Conjectures/D30X2.lean) | `losing_iff`, `winning_iff`, `drawing_iff` |
| Gallai's path decomposition conjecture (Erdős 583), doubled set systems | [`formal-conjectures`](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/583.lean) | **Partial, modest:** `⌊N/2⌋` paths suffice for every graph made by subdividing each edge of a tree once and then adding any number of twin pairs of vertices, each pair joined to the same set of tree points (a forest version is also proved; the full conjecture remains open) | [`Dec26Conjectures/D30GA.lean`](Dec26Conjectures/D30GA.lean) | `Doubled.pathDecomp_tree`, `Doubled.pathDecomp`, `erdos_583_forestPairs` |
| Written on the Wall II, Conjecture 199, wider range | DeLaViña 2006 ([`formal-conjectures`](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/WrittenOnTheWallII/GraphConjecture199.lean)) | **Partial:** holds for every connected graph with more than one vertex and `8n ≤ 19κ + 16`, where `κ` is the connectivity, which improves the `4n ≤ 9κ + 8` of `PmM8` (the conjecture remains open) | [`Dec26Conjectures/D30W1.lean`](Dec26Conjectures/D30W1.lean) | `conjecture199_of_eight_mul_card_le`, `counterexample_card_lower_bound` |
| Reverse-and-add: which numbers get the earliest returning zero? | [MathOverflow 519961](https://mathoverflow.net/questions/519961) (towards Question 2) | **Partial, modest:** when a reverse-and-add value has at least 12 digits and ends in at least five zeros, no zero returns in the next 26 steps, and one returns at step 27 exactly when the value at step 4 starts with 87 and ends with 78 (a finite computation, so the request for a conceptual proof remains open) | [`Dec26Conjectures/D30R1Diagnostic.lean`](Dec26Conjectures/D30R1Diagnostic.lean) | `diagnostic`, `diagnostic_source` |
| Polynomials dividing their convolution square: two further classes | [MathOverflow 515697](https://mathoverflow.net/questions/515697) | **Partial:** no nonconstant polynomial whose roots all have the form `a·tⁿ` (`a, t ≠ 0` complex, `n ≥ 0` whole numbers, repeats allowed) divides its convolution square. If `binom(d, k)` is odd for every nonzero coefficient `a_k` of a degree-`d` polynomial, divisibility forces a monomial (the full question remains open) | [`Dec26Conjectures/D30C1.lean`](Dec26Conjectures/D30C1.lean) | `geometric_roots`, `extremal_roots`, `odd_binomial_support`, `binomial_support` |
| Four-cycle versus star Ramsey numbers at powers of infinitely many primes | [Erdős 552](https://github.com/google-deepmind/formal-conjectures/blob/ed9267601c714126399ec1e47a25d76eaabe1681/FormalConjectures/ErdosProblems/552.lean), part (i) | **Partial:** `R(C₄, K_{1,q²−q−t}) = q²−t` with `t = (q+7)/2`, for every power `q = p^m` of every prime `p ≡ 1 (mod 4)` that divides `2a⁴+1` for some whole number `a`. Such primes are arbitrarily large (part (i) in general and all of part (ii) remain open) | [`Dec26Conjectures/D30E5.lean`](Dec26Conjectures/D30E5.lean) | `prime_powers`, `arbitrarily_large_bases`, `unbounded_prime_families`, `field_exact`, `powers_233` |
| An explicit inverse for the Angelini–Hasler digit-sum sequence | [OEIS A167152](https://oeis.org/A167152), question (4) | **Full answer to question (4):** a finite sum, using only the target number, gives the unique position `n` with `a(n) = m·10^k − 1`, or zero when that number never appears | [`Dec26Conjectures/D30X4.lean`](Dec26Conjectures/D30X4.lean) | `exists_sequence`, `inverse_formula`, `question_four`, `all_indices` |
| Packing connected `s`-edge pieces leaves a fixed fraction uncovered (strengthens `NightN04b`) | [arXiv:2612.40746](https://arxiv.org/abs/2612.40746) (Conj. 1.1) | **Partial strengthening:** for every `s ≥ 46` and every `m ≥ 2(36s)²`, some finite simple 3-edge-connected graph with exactly `m` edges leaves at least `m/3312` edges uncovered however connected `s`-edge pieces are packed into it (the conjecture was already disproved, and `5 ≤ s ≤ 45` is untouched) | [`Dec26Conjectures/D30J1Packing.lean`](Dec26Conjectures/D30J1Packing.lean) | `packing_gap`, `examples`, `packing_bound` |
| The all-rebel fashion game with three players in every part | [arXiv:2612.25267](https://arxiv.org/abs/2612.25267) (§4, second case) | **Partial:** for `m` parts of three rebels each and `k` actions, an assignment where nobody has more than `h` same-action neighbours exists exactly when `m ≤ C(k, h)`, with `C` an explicit formula (unequal parts, other part sizes and games mixing rebels and conformists remain open; some of these values were already known) | [`Dec26Conjectures/D30X7.lean`](Dec26Conjectures/D30X7.lean) | `size_three_threshold`, `capacity_bound` |
| Acyclic edge coloring from lists: one bound for every maximum degree | Fiamčík 1978 / [Alon–Sudakov–Zaks 2001](https://doi.org/10.1002/jgt.1010) (Conj. 1) | **Partial:** with `D = Δ ≥ 2` and `d = D − 1`, every finite simple graph has an acyclic edge colouring from any lists of `K = D + ⌊d(2d + ⌊(d+1)/2⌋)/D⌋` colours per edge, which is at most `3.5(D − 1)`. This beats the best undisputed bound we found for all graphs, `4(D − 1)`, at every degree (the conjecture asks for `D + 2` and remains open; disputed papers and preprints claim less for larger degrees; now improved to about `3.2(D − 1)` by `N1P27`) | [`Dec26Conjectures/D30A7List.lean`](Dec26Conjectures/D30A7List.lean) | `acyclicListEdgeColourable_uniform`, `extend_lists` |
| Connected `s`-partitions of cubic graphs from matched pairs of cycles (Jünger–Reinelt–Pulleyblank) | [arXiv:2612.40746](https://arxiv.org/abs/2612.40746) (Conj. 1.1) | **Partial, modest:** for every `s ≥ 3`, a finite simple cubic graph has a connected `s`-partition with at most one smaller final part, if some perfect matching leaves cycles that can be grouped singly or in matched pairs so that every division of the groups is crossed by at least `3s − 3` edges, or has a pair of groups on opposite sides joined by at least `s − 1` edges (no size is settled for all cubic graphs) | [`Dec26Conjectures/J5Bundles.lean`](Dec26Conjectures/J5Bundles.lean) | `cubic_paired_bundles` |
| Increasing paths in the six-dimensional cube: `f(Q₆) = 5` | [arXiv:2612.43876](https://arxiv.org/abs/2612.43876) (Section 6, item 2) | **One of the two values asked for (`D30Q7H` has the other):** however the 192 edges of the six-dimensional cube are numbered, some path without repeated points has five increasing edges, and one numbering has no such path of six | [`Dec26Conjectures/D30X6HypercubeSix.lean`](Dec26Conjectures/D30X6HypercubeSix.lean) | `altitude_six`, `lower`, `upper`, `witness_total` |
| Which starting numbers give the largest total of remainders in Euclid’s algorithm? | [Math.SE 2067831](https://math.stackexchange.com/questions/2067831) | **Full answer, a search method rather than a formula:** for whole numbers `0 ≤ b ≤ a ≤ c`, every best pair lies in an explicit region with about `√c` candidates; for the reversed formula printed in the post, the maximum is `max(0, c − 1)` | [`Dec26Conjectures/D30X13.lean`](Dec26Conjectures/D30X13.lean) | `search_exact`, `row_width`, `printed_recurrence`, `printed_best` |
| Largest 0/1 matrix of given rank whose large square submatrices are all different | [MathOverflow 227246](https://mathoverflow.net/questions/227246) | **Answered by a written proof, only partly checked in Lean:** with `k = ⌈n^γ⌉`, the largest side is `(2 + o(1))·n^γ` for each fixed `γ ≥ 1`, and no such matrix exists for `0 < γ < 1` once `n` is large. Lean proves the upper limit `m < 2k` and the rank steps, and the matching construction is a written probability argument | [`Dec26Conjectures/D30X8.lean`](Dec26Conjectures/D30X8.lean) | `side_lt_twice` |
| Trees of least remoteness with three or four longer segments | [Jandhyala, Remark 3.5](https://github.com/jvvk/mathematics/blob/6aff56ea23df4d76b20e2dc6cb994f557c0b9a2e/remoteness-three-branch-trees/paper/remoteness.tex#L298-L303), following [arXiv:2611.27685](https://arxiv.org/abs/2611.27685) (Conj. 4.4) | **Full answer for three and four, by a written proof whose key inequalities are checked in Lean:** when exactly three or four segments are longer than the shortest, every tree of least remoteness has at most two branching points. The step from trees to the inequalities is not in Lean (others had already disproved the general conjecture and found failures with five) | [`Dec26Conjectures/D30X9.lean`](Dec26Conjectures/D30X9.lean) | `three_long`, `strict_replacement`, `pendant_longest` |
| Acyclic vertex coloring at maximum degree 8 and 9 | Improves [Kostochka–Stocker 2011](https://doi.org/10.26493/1855-3974.198.541), Theorem 4.2 | **Improved bounds:** every finite simple graph with `Δ ≤ 8` has an acyclic vertex colouring with 20 colours, and with `Δ ≤ 9` with 25, one fewer than the best published bounds we found (21 and 26). This also works when each vertex has its own list. The general formula is `⌊(D+1)²/4⌋` for every `D ≥ 5`, but published results are better at `D ≤ 7` and `D ≥ 24` and tie at 23 (the smallest possible numbers are not known) | [`Dec26Conjectures/D30S2Even.lean`](Dec26Conjectures/D30S2Even.lean) | `acyclic_list_even`, `acyclic_twenty`; `acyclic_list` in the companion file |
| The 256 ten-bit words that never appear in a nested-recursion parity sequence | [OEIS A379184](https://oeis.org/A379184) (Bradley Klee, 2024) | **Full answer to the question asked:** the 256 missing ten-bit words never appear. They are exactly the words `w` with `w[0] = w[7]` and `w[2] = w[9]`, the pattern Klee had already found by experiment | [`Dec26Conjectures/D30X15Klee.lean`](Dec26Conjectures/D30X15Klee.lean) | `absent`, `count`, `seven`, `recurrence` |
| Increasing paths in the seven-dimensional cube: `f(Q₇) = 6` | [arXiv:2612.43876](https://arxiv.org/abs/2612.43876) (Section 6, item 2) | **Full answer to item 2, together with `D30X6HypercubeSix`:** `f(Q₇) = 6`, so `f(Q_d) = d − 1` holds in both dimensions the paper asks about | [`Dec26Conjectures/D30Q7H.lean`](Dec26Conjectures/D30Q7H.lean) | `altitude_seven`, `lower`, `upper`, `coloured`; `rigidity`, `reduction` in [`D30Q7.lean`](Dec26Conjectures/D30Q7.lean) |
| Jafari's compensation conjecture for union-closed families | [arXiv:2609.11358v1](https://arxiv.org/abs/2609.11358) (Conj. 7.2) | **Disproved:** the seven complements of Fano plane lines give 2 where the conjecture needs at least 4, for every pair of points | [`Dec26Conjectures/N1P13.lean`](Dec26Conjectures/N1P13.lean) | `N1P13.jafari_conjecture_7_2_false` |
| Hardin's empirical formula for ternary words with a mod 3 lower bound | [OEIS A200662](https://oeis.org/A200662) (2011, labelled "Empirical") | **Proved for every length:** the 27-term recurrence holds, and no shorter one of the same kind works (modest result) | [`Dec26Conjectures/N1P5.lean`](Dec26Conjectures/N1P5.lean) | `N1P5.hardin`, `N1P5.minimal_eventually` |
| Karttunen's multiples-of-3 conjecture | [OEIS A388277](https://oeis.org/A388277) (30 November 2026) | **Disproved:** `k = 13251004376149173877215157354043875` is on the list and is not a multiple of 3 | [`Dec26Conjectures/N1P4.lean`](Dec26Conjectures/N1P4.lean) | `N1P4.conjecture_false` |
| Who wins the number game Zahlenschlacht | [arXiv:2508.00246v1](https://arxiv.org/abs/2508.00246) (Section 4, questions (i) and (ii)) | **Answered in full:** the player who wants a sum divisible by `d` wins exactly when `2M ≤ n + 1`, with an explicit `M`, and every winning move is described | [`Dec26Conjectures/N1P18.lean`](Dec26Conjectures/N1P18.lean) | `N1P18.zahlenschlacht`, `N1P18.winning_deletion`, `N1P18.avoiding_deletion` |
| Acyclic edge coloring from lists: a better bound for every maximum degree | [Lai–Lih](https://jupiter.math.nycu.edu.tw/~weng/powerpoint/2011_coimbatore.pdf#page=21) (Conj. 1) / Fiamčík 1978 / [Alon–Sudakov–Zaks 2001](https://doi.org/10.1002/jgt.1010) | **Partial:** every finite simple graph with largest degree `D ≥ 2` has an acyclic edge colouring from any lists of `⌊16(D − 1)/5⌋` colours per edge, improving the `3.5(D − 1)` of `D30A7List` (the conjecture asks for `D + 2` and remains open) | [`Dec26Conjectures/N1P27.lean`](Dec26Conjectures/N1P27.lean) | `N1P27.acyclicListEdgeColourable_uniform`, `N1P27.extend_lists` |
| Most zeros on a blackboard with the move `(a, b) → (a + b, 2|a − b|)` | [Math.SE 4969636](https://math.stackexchange.com/questions/4969636) (September 2024) | **Answered for every `n`:** `n − 1` zeros when `n ≡ 0, 3 (mod 4)`, `n − 2` when `n ≡ 1, 2 (mod 4)`, for `n ≥ 2` | [`Dec26Conjectures/N1P2.lean`](Dec26Conjectures/N1P2.lean) | `N1P2.maximum_zeros` |
| Groups with a subset whose four subindices all differ | [arXiv:2604.08724v1](https://arxiv.org/abs/2604.08724) (Section 1.4, Problem III(c)) | **Examples found:** a six-element set in a group of order 32, and an infinite version, each with the four different values 2, 5, 3, 4 | [`Dec26Conjectures/N1P19.lean`](Dec26Conjectures/N1P19.lean) | `N1P19.finite_example`, `N1P19.infinite_example` |
| Can a finite tree automaton always recognise tree bricks? | [arXiv:2609.22406v1](https://arxiv.org/abs/2609.22406) (Question 6.1) | **No:** it fails for the quiver with two points and three parallel arrows, over every field (the translation from the paper's wording to matrices is a short written step outside Lean) | [`Dec26Conjectures/N1P20.lean`](Dec26Conjectures/N1P20.lean) | `N1P20.sengupta_question_6_1`, `N1P20.matrix_brick_iff` |
| Number grids with no sums in any row or column | [Math.SE 5154655](https://math.stackexchange.com/questions/5154655) (the Update of November 2026) | **Yes, for every `n`:** `1..n²` fits in an `n × n` grid with no three different entries `a + b = c` in a row or column (the original question about all straight lines remains open) | [`Dec26Conjectures/N1P24.lean`](Dec26Conjectures/N1P24.lean) | `N1P24.horizontal_vertical` |

---

## LinkStones on the Ordinary 8×8 Board (`arXiv:2612.31793v1`)

- **Question:** Oginuma and Shinoda, *A New Combinatorial Game, LinkStones: Definition and Properties*, `arXiv:2612.31793v1` (p. 2, before Theorem 1): *"The outcome on an 8×8 board has not yet been determined."*
- **Answer:** The first player has a winning strategy on the ordinary initially empty 8×8 board by opening at `(1,1)` (0-indexed; `(2,2)` in 1-indexed coordinates).
- **Main Lean theorems** (namespace `C7LinkStones`):
  - `first_player_wins_8x8 : FirstPlayerWins 8 8` (also aliased as `main`)
  - `opening_8x8` — after opening `(1,1)`, the player to move loses
  - `first_player_reply_set_8x8` — explicit reply-set formulation without recursive `Wins`
  - `stuck_iff_full` — on a nonempty board, no legal move exists iff the board is full
  - `paper_theorem1_upto_8`, `win_4x4`–`win_7x7` — strip and smaller square confirmations
- **Verification summary** (Lean `v4.37.0-rc1`, 27 December 2026):
  - Exit 0, zero warnings, zero `sorry`/`admit`/`native_decide`/custom axioms, finite checks evaluated by the Lean kernel via `decide +kernel`.
  - All 58 audited theorems use only `[propext, Classical.choice, Quot.sound]` (`T8x8_0_ok` uses `[propext, Classical.choice]`).
  - Targeted `lake env leanchecker -v Dec26Conjectures.C7LinkStones` module replay passed.
  - Independent Python audit checked all 15 first replies, 3,976 losing-state table entries, 20,265,192 legal opponent moves (zero gaps or duplicates), and 1,196 full playouts to completion (1,196/1,196 first-player wins).
- **Honest prior-art caveat:** Oginuma's January 2025 master's thesis full text could not be obtained directly during the audit. Both authors' later GPW 2025 Japanese conference paper (§3, §7) and December 2026 arXiv preprint explicitly leave the 8×8 board open. As with any negative literature search, unpublished or unindexed work cannot be ruled out.
- **Documentation:**
  - [`results/arxiv-2612.31793-linkstones-8x8/REPORT.md`](results/arxiv-2612.31793-linkstones-8x8/REPORT.md)
  - [`results/arxiv-2612.31793-linkstones-8x8/REVIEW.md`](results/arxiv-2612.31793-linkstones-8x8/REVIEW.md)

## Reproduction

```bash
lake exe cache get
lake env lean Dec26Conjectures/C7LinkStones.lean
```

`C7LinkStones.lean` checks in roughly 8–11 minutes on 2–4 threads with ~3.5 GB peak resident RAM (9.9 MB source containing the checked certificate table). `Dec26Conjectures/C7LinkStones.lean` SHA-256:

```text
44d0fb5ecc04760dbe301ccfdc171d341f0d7c289574de2241e33885a72b7eab
```

---

## Acyclic Edge Coloring Bounds for `Δ ≤ 5` and `Δ ≤ 6` (Fiamčík 1978)

- **Context:** The Acyclic Edge Coloring Conjecture asserts `a'(G) ≤ Δ(G) + 2` for every finite simple graph `G` (giving 7 and 8 colours at `Δ = 5, 6`). The full conjecture remains open. These two theorems prove improved universal bounds at `Δ ≤ 5` and `Δ ≤ 6` by deleting a vertex and colouring its incident star simultaneously via a kernel-checked finite certificate (`StarExt`).
- **Main Lean theorems** (namespace `F2AcyclicEdgeClaude`):
  - `acyclicEdgeColourable_ten_of_maxDegree_le_five` — every finite simple graph with `Δ(G) ≤ 5` satisfies `a'(G) ≤ 10`
  - `acyclicEdgeColourable_thirteen_of_maxDegree_le_six` — every finite simple graph with `Δ(G) ≤ 6` satisfies `a'(G) ≤ 13`
  - Also includes `acyclicEdgeColourable_two_mul_maxDegree` (`Δ ≤ 5`), `acyclicEdgeColourable_eight_of_maxDegree_le_four`, `conjecture_of_maxDegree_le_three`, and `complete_four_not_four` (reproofs/sanity results, not new records).
- **Comparison against general bounds found:**

| Maximum degree | Theorem here | Best undisputed general bound found | Disputed / unrefereed claims | Conjectured |
|---|---|---|---|---|
| `Δ ≤ 5` | **10** | 16 (`4(Δ−1)`, Esperet–Parreau) | 14 with rounding up, 13 if the first claim is read literally ([arXiv:2602.14859](https://arxiv.org/abs/2602.14859), [Tao 55a](https://teorth.github.io/optimizationproblems/constants/55a.html)) | 7 |
| `Δ ≤ 6` | **13** | 20 (`4(Δ−1)`, Esperet–Parreau) | 17 with rounding up, 16 if the first claim is read literally ([arXiv:2602.14859](https://arxiv.org/abs/2602.14859), [Tao 55a](https://teorth.github.io/optimizationproblems/constants/55a.html)) | 8 |

- **\*Qualified novelty statement (from independent audit):** Earlier `2Δ − 1` claims would have given 9 and 11 colours, but their proofs were withdrawn in [January 2022 (`arXiv:1901.07856`)](https://arxiv.org/abs/1901.07856) and [October 2024 (`arXiv:2202.13846`)](https://arxiv.org/abs/2202.13846). No earlier valid general bound of 10 or fewer (`Δ ≤ 5`) or 13 or fewer (`Δ ≤ 6`) was found in the sources searched. Because OpenAlex returned HTTP 429, DBLP challenged bulk requests, and GitHub indexing is incomplete, **absolute worldwide priority remains unproven**.
- **Verification summary** (Lean `v4.37.0-rc1`, 27 December 2026):
  - Exact SHA-256 match, exit 0, zero warnings, zero `sorry`/`admit`/`native_decide`/custom axioms/linter suppressions. File uses `module` and `set_option Elab.async false` only (neither bypasses soundness).
  - Targeted `lake env leanchecker -v Dec26Conjectures.F2AcyclicEdgeClaude` module replay passed in 1,132.97 s (1.04 GB peak sampled working set).
  - All 514 named proofs (including private lemmas and segment certificates) depend strictly on subsets of `[propext, Classical.choice, Quot.sound]`.
  - All five upstream `google-deepmind/formal-conjectures` definitions (`EdgeColouring.lean` & `AcyclicEdgeColoringConjecture.lean` at `d3dbc6f0a6e87ee69238d653b045db30ca5a6c63`) were proved equivalent by `Iff.rfl`.
  - Independent Python audit verified 268,759 certificate operations across 449 segments (full symbolic multiset coverage `C(41,10)` and `C(76,13)`), 3,018 full graph colouring runs (78,624 edges), and rejected all 12 deliberately corrupted certificates.
- **Documentation:**
  - [`results/acyclic-edge-coloring-d5-d6/REPORT.md`](results/acyclic-edge-coloring-d5-d6/REPORT.md)
  - [`results/acyclic-edge-coloring-d5-d6/REVIEW.md`](results/acyclic-edge-coloring-d5-d6/REVIEW.md)
- **Reproduction:**

```bash
LEAN_NUM_THREADS=1 lake env lean Dec26Conjectures/F2AcyclicEdgeClaude.lean
```

Checks in roughly 10 minutes on 1 thread with ~1.3 GB peak physical RAM (1.57 MB source). `Dec26Conjectures/F2AcyclicEdgeClaude.lean` SHA-256:

```text
32e774747e02ce3e3d2eac632a375ea7b564afc640ca6504a674ed1f9a2ae35d
```

---

## Kashima's Conjecture on 2-Connected Subgraphs (`arXiv:2612.39670`, Conjecture 1.3)

- **Statement:** Every 2-connected `n`-vertex finite simple graph `G` with minimum degree `δ(G) ≥ √(3n)` contains a 2-connected subgraph of order `ℓ` for every `ℓ ∈ {4, 5, …, n}` (Conjecture 1.3 of Tian & Ye, [arXiv:2612.39670](https://arxiv.org/abs/2612.39670); first recorded as Conjecture 2 in Ozeki & Ueoro, [arXiv:2608.17478](https://arxiv.org/abs/2608.17478)).
- **Summary (defensible priority wording from independent audit):** A Lean 4–verified proof of Kashima's conjecture with no lower limit on `n` and no additive error. This improves the best published bound we knew of on 27 December 2026, `(1 + √7)√n ≈ 3.646√n` (Tian & Ye, 23 December 2026). The *leading constant* `√3` is best possible by Kashima's ring construction (`n = t(3t − 2)`, `δ = √(3n + 1) − 2`, leaving a gap of just under `2` in `δ`; sharpness is checked numerically and argued in `arXiv:2608.17478`, not formalized in Lean). We found no earlier proof, disproof, or improvement on `(1 + √7)√n` in the sources searched on 27 December 2026. The proof has not been reviewed by a human expert.
- **Later stronger work (added 30 December 2026):** Limin Gao and Qing Cui, *Proof of a conjecture on 2-connected subgraphs of all orders* ([Hexagon 2612.10269v1](https://hexagonmath.org/2612.10269v1), deposited 28 December 2026), claim a proof of Kashima's conjecture in a stronger form: their abstract says a minimum degree above `√(3n+1) − 2` suffices, which is best possible for infinitely many `n`, and that they determine the exact smallest counterexample order for each minimum degree `d ≥ 2`. The Lean proof here was committed on 27 December 2026 and covers only the original `√(3n)` statement, so their result is stronger than ours. We read their abstract only and have not checked their proof.
- **Main Lean theorems** (namespace `W6Kashima`):
  - `kashima_conjecture` — real square-root form: `√(3 * (Fintype.card V : ℝ)) ≤ (G.minDegree : ℝ)`
  - `kashima_nat` — integer form: `3 * Fintype.card V ≤ G.minDegree ^ 2`
  - `Is2Connected.connected` — the 2-connectivity predicate implies connectivity
- **Verification summary** (Lean `v4.37.0-rc1`, 27 December 2026):
  - Exact SHA-256 match (`82,114` bytes, `1,664` lines), exit 0, zero warnings, zero `sorry`/`admit`/`native_decide`/custom axioms/`set_option`/linter suppressions, four narrow Mathlib imports.
  - Targeted `lake env leanchecker -v Dec26Conjectures.W6Kashima2ConnClaude` module replay passed in 44.3 s (781 MB peak sampled job working set; negative control with `debug.skipKernelTC` was rejected by `leanchecker`).
  - All 443 constants (411 theorems) depend strictly on subsets of `[propext, Classical.choice, Quot.sound]` (395 use all three, 11 use `propext`, 5 use none; only `Rch._unsafe_rec` is compiler-generated and unused).
  - Separate Lean semantic check proved `Is2Connected` equivalent to standard 2-vertex-connectivity (`≥ 3` vertices, connected, no cut vertex) and Diestel's form, confirmed `√(3n) ≤ d ↔ 3n ≤ d²`, and confirmed the witness is an induced 2-connected subgraph of exact order `ℓ`.
  - Independent Python audit tested 5,028 graphs meeting `δ² ≥ 3n` (including *every* such graph with `n ≤ 10`, edge-minimal augmented Kashima rings, circulants, clustered graphs, and random graphs), 0 failures. Negative controls confirmed Kashima's rings miss exactly order `5` (`t = 2, n = 8, δ = 3`), `8` (`t = 3, n = 21, δ = 6`), and `11` (`t = 4, n = 40, δ = 9`).
- **Search disclosures & caveats:** `AccelerateHumanity/open-math-swarm` branch `cloud/p02` holds a scouting note (`work/p02/scout/c001.json`) marking this conjecture `"open"` with no attempt or result on any branch; `Javiops/open-lemma` marks it open; `chy4pro/automath` has only mining notes; direct check of `FlareZ123/sniper` found only Kashima–Ozeki Conjecture 6 (unrelated odd coloring of `k`-trees). GitHub code search is incomplete, arXiv API was rate-limited, and the `L ≥ ℓ + 1` branch was not exercised by the 230 algorithmic test runs (resting on the Lean kernel proof and line-by-line audit). Mathlib `.olean` files were trusted without rebuilding.
- **Documentation:**
  - [`results/arxiv-2612.39670-kashima-2conn/REPORT.md`](results/arxiv-2612.39670-kashima-2conn/REPORT.md)
  - [`results/arxiv-2612.39670-kashima-2conn/REVIEW.md`](results/arxiv-2612.39670-kashima-2conn/REVIEW.md)
- **Reproduction:**

```bash
LEAN_NUM_THREADS=1 lake env lean Dec26Conjectures/W6Kashima2ConnClaude.lean
```

Checks in ~25–30 s on 1 thread with ~1.3 GB peak physical RAM (82 KB source). `Dec26Conjectures/W6Kashima2ConnClaude.lean` SHA-256:

```text
368628404dda89060389ea0b6e318a4e0e230070831fceeabee959f962ef8687
```

---

## Tuza's Conjecture Partial Bound: `3τ(G) ≤ t(G) + 2ν(G)`

- **Context:** Tuza's conjecture (1981) asks whether every finite simple graph satisfies `τ(G) ≤ 2ν(G)`, where `ν(G)` is the maximum number of edge-disjoint triangles and `τ(G)` is the minimum number of edges meeting every triangle. **The full conjecture remains open.** This module proves a sharp universal inequality relating `τ`, `ν`, and the triangle count `t(G)`, closing the `ν/t ∈ [1/4, 1/3]` gap left open by Chen, Diao, Hu and Tang (2016, [arXiv:1605.01816](https://arxiv.org/abs/1605.01816)).
- **Main Lean theorems** (namespace `F5TuzaClaude`):
  - `three_mul_cover_le` — `3τ(G) ≤ t(G) + 2ν(G)` for every finite simple graph
  - `tuza_of_triangleCount_le` — `t(G) ≤ 4ν(G) ⇒ τ(G) ≤ 2ν(G)` (`4` cannot be raised without proving the full conjecture; conditional on the conjecture being open)
  - `four_mul_packing_le_of_extremal` — `τ(G) ≥ 2ν(G) ⇒ t(G) ≥ 4ν(G)` (improves the `ν/t ≤ 1/3` observation credited to Puleo)
  - `three_mul_cover_eq_k4` — equality `3τ = t + 2ν` holds at `K₄`
  - `tuza_of_threshold_gt_four` — for any real `c > 4`, proving Tuza when `t ≤ cν` (every edge in a triangle) proves the full conjecture *(known mathematical reduction — Chen, Diao, Hu and Tang 2016, Theorem 3.3; only the Lean formalization is new)*
  - `triangle_threshold` — combines the new `t ≤ 4ν` half with the known `c > 4` half
  - `tuza_of_edge_threshold_lt_two` — for any real `c < 2`, proving Tuza when `c·t ≤ |E|` (every edge in a triangle) implies the full conjecture *(the sufficient half `|E| ≥ 2t` is Theorem 3.6 of Chen et al. 2016 and is not re-formalized here)*
  - `core`, `exchange` — the matching/independent-set lemma (a finite graph `H` of maximum degree at most 3 in which every triangle lies in a `K₄` has a matching `M` and an independent set `I` with `2|H| ≤ 3|M| + 2|I|`; both hypotheses are needed) and the Gallai-style exchange lemma behind the main inequality
- **Related literature & unverified remarks:** The hard cubic case of `core` also follows from Biedl et al. (matching size `≥ (4n − 1)/9` in connected cubic graphs, as quoted in Munaro's thesis) together with Brooks' theorem (`α ≥ n/3`). See also Aharoni and Zerbib ([arXiv:1611.07497](https://arxiv.org/abs/1611.07497)), Henning, Löwenstein and Rautenbach (2012), Munaro (*Graphs and Combinatorics*, 2018), and Haxell, Kostochka and Thomassé. The `ν/|E|` heuristic paper argument and the conditional `4τ ≤ t + 4ν` remark included in `REPORT.md` are **not in Lean and not independently verified**.
- **Verification summary** (Lean `v4.37.0-rc1`, 27 December 2026):
  - Exact SHA-256 match (`64,773` bytes, `1,359` lines), exit 0 in 8.62 s (1.334 GB peak RSS on 1 thread), zero warnings, zero `sorry`/`admit`/`native_decide`/custom axioms/`set_option`/linter suppressions, no `import Mathlib`.
  - Targeted `lake env leanchecker -v Dec26Conjectures.F5TuzaClaude` module replay passed in 46.17 s (0.734 GB peak RSS).
  - All 9 `#print axioms` lines and all 56 `theorem` declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
  - All four definitions (`IsTriangleCover`, `IsTrianglePacking`, `triangleCoverNumber`, `trianglePackingNumber`) match upstream `google-deepmind/formal-conjectures` (`d3dbc6f0a6e87ee69238d653b045db30ca5a6c63`) by `rfl`/`Iff.rfl` (`Bridge.lean`), and finite `sInf`/`sSup` attainment is confirmed.
  - Independent Python audit (`verify_f5.py`, 485.3 s) tested 170,085 graph checks (including every graph type on ≤ 7 vertices and all 133,632 one-vertex extensions covering all 8-vertex graphs), 0 violations, and 4/4 negative controls failed as expected.
- **†Qualified novelty & prior-art disclosures:** No earlier statement of `3τ ≤ t + 2ν`, `t ≤ 4ν ⇒ τ ≤ 2ν`, `τ ≥ 2ν ⇒ t ≥ 4ν`, or the `c < 2` edge-ratio reduction was found in the sources searched on 27 December 2026 (including a direct check of `FlareZ123/sniper`, where all 26 Tuza hits concern Caro–Tuza supersaturation with zero overlap). This is **not** a priority guarantee and no human expert has refereed this work: Chen, Diao, Hu and Tang's 2018 follow-up (*Covering Triangles in Edge-Weighted Graphs*, [doi:10.1007/s00224-018-9860-7](https://doi.org/10.1007/s00224-018-9860-7), Springer 503 / ResearchGate 403), Chapter 2 of Tang's 2020 CityU PhD thesis, and restricted Zenodo deposit `10.5281/zenodo.19771943` could not be read directly.
- **Documentation:**
  - [`results/tuza-3tau-le-t-plus-2nu/REPORT.md`](results/tuza-3tau-le-t-plus-2nu/REPORT.md)
  - [`results/tuza-3tau-le-t-plus-2nu/REVIEW.md`](results/tuza-3tau-le-t-plus-2nu/REVIEW.md)
- **Reproduction:**

```bash
LEAN_NUM_THREADS=1 lake env lean Dec26Conjectures/F5TuzaClaude.lean
```

Checks in ~9 s on 1 thread with ~1.33 GB peak physical RAM (64.8 KB source). `Dec26Conjectures/F5TuzaClaude.lean` SHA-256:

```text
a16097d996ee45a838555982f76152c312893ff84b09d6282f047d44c00f006b
```

---

## Star Edge Coloring Bound: `st'(G) ≤ Δ² − Δ + 1` (`Δ ≥ 3`)

- **Summary:** Every finite graph, and every finite loopless multigraph, of maximum degree at most `Δ`, where `Δ ≥ 3`, has a star edge colouring with `Δ² − Δ + 1` colours. The bound was known for bipartite graphs (Melinder 2020), whose recursion, following Wang, Wang and Wang, we build on (see also [Sparrman 2022](https://liu.diva-portal.org/smash/get/diva2:1694555/FULLTEXT01.pdf), who remarks on splitting graphs into bipartite pieces without stating a general maximum-degree bound). The substantive new content is class 2 graphs, the exceptional `K_{2Δ−1}` case, and loopless multigraphs. In the sources searched up to 27 December 2026 we found no earlier statement for all graphs. For `4 ≤ Δ ≤ 13` it is smaller than every explicit bound found (`13` instead of `14` at `Δ = 4`, `21` instead of `37` at `Δ = 5`, `31` instead of `56` at `Δ = 6`; combining published tools gives about `29` and `34` in the last two cases). The case `Δ = 3` reproves the `7` colours of Dvořák, Mohar and Šámal (2013); the `Δ = 3` six-colour conjecture is neither proved nor disproved here (a 2025 paper by Fernando and Athapattu, [doi:10.4038/jnsfsr.v53i4.12645](https://doi.org/10.4038/jnsfsr.v53i4.12645), claims a proof that we have not verified, so we treat it as open). For `Δ ≥ 14`, Cai, Yang and Yu (2019) is smaller (`179` vs `183` at `Δ = 14`).
- **Comparison against explicit universal bounds found:**

| `Δ` | This work | Cai–Yang–Yu 2019 (`⌈2Δ√(2Δ+1)+2Δ⌉`) | Best stated explicit bound | Optimistic combined tools |
|---:|---:|---:|---:|---:|
| 3 | 7 (reproof) | 22 | 7 (DMS 2013) | 7 |
| 4 | **13** | 32 | 14 (WWW 2019) | 14 |
| 5 | **21** | 44 | 37 (strong index) | ~29 |
| 6 | **31** | 56 | 56 (strong index / CYY) | ~34 |
| 13 | **157** | 162 | 162 (CYY) | 162 |
| 14 | 183 | **179** | **179** (CYY) | **179** |

- **Main Lean theorems** (namespace `F8StarEdgeClaude`):
  - `starEdgeColourable_of_maxDegree_le`, `starChromaticIndex_le` — universal `Δ² − Δ + 1` bound for finite simple graphs (`Δ ≥ 3`)
  - `starEdgeColourable_seven_of_maxDegree_le_three` — `Δ ≤ 3 ⇒ 7` (reproof of DMS 2013)
  - `starEdgeColourable_thirteen_of_maxDegree_le_four` — `Δ ≤ 4 ⇒ 13`
  - `starEdgeColourable_twentyOne_of_maxDegree_le_five` — `Δ ≤ 5 ⇒ 21`
  - `starEdgeColourable_thirtyOne_of_maxDegree_le_six` — `Δ ≤ 6 ⇒ 31`
  - `multi` — the same bound for finite loopless multigraphs
  - `cycleGraph_five_not_three` — `C₅` is not star 3-edge-colourable (`Δ ≥ 3` needed)
  - `three_edge_version_fails` — refutes the 3-edge path variant on `K₃,₃` (8 colours fail; independently confirmed that open `formal-conjectures` PR #11643 at head `cdfffc34` accidentally wrote `p.length = 3`, turning its statement into strong edge colouring)
- **Verification summary** (Lean `v4.37.0-rc1`, 27 December 2026):
  - Exact SHA-256 match (`165,722` bytes, `3,399` lines), exit 0, zero warnings, zero `sorry`/`admit`/`native_decide`/custom axioms/`set_option`/linter suppressions, no wholesale `import Mathlib`.
  - Checked on `LEAN_NUM_THREADS=1` in 33.2 s (1,881 MB whole-process-tree peak with a 1,550 MB hard working-set limit on `lean.exe`; an uncapped tree total exceeded 2,003 MB, a resource note that does not affect correctness). The prover's 1,747 figure is 1,747 MiB (~1,832 MB) for a single process.
  - Targeted `lake env leanchecker -v Dec26Conjectures.F8StarEdgeClaude` module replay passed in 60.9 s (824 MB tree RSS).
  - All 63 named theorems depend strictly on standard axioms (`61` `[propext, Classical.choice, Quot.sound]`, `1` `[propext, Quot.sound]`, `1` none).
  - Separate Lean check (`Fidelity.lean`) proved equivalence with textbook vertex-by-vertex definitions for both simple graphs (forbidding bicoloured 4-edge paths and 4-edge cycles) and loopless multigraphs, and verified `starChromaticIndex` is attained.
  - Independent Python verifier tested **825 simple graphs** (Δ ≤ 7) and **1,022 loopless multigraphs** (Δ ≤ 6), 0 failures, and rejected all fixed and planted negative controls (`6` fixed, `1,344` P₅, `60` C₄, `216` improper).
- **‡Qualified novelty & search disclosures:** No "first ever" claim is made, and no human expert has refereed this work. OpenAlex was rate-limited; Wang et al., Cai et al. and Dębski were read as abstracts or via the survey (Liu–Deng via the survey); `blakestone-x/math` and `dsj1984/whatssettled-data` contents were only partly read due to broken downloads. `teorth/optimizationproblems` (all 197 files) and a direct check of `FlareZ123/sniper` (`problems/` and `"star edge"` / `"star chromatic"` issues) found zero star-edge-colouring overlap. Default branches only; private, unindexed and most non-English work could be missed.
- **Documentation:**
  - [`results/star-edge-coloring-d2-minus-d-plus-1/REPORT.md`](results/star-edge-coloring-d2-minus-d-plus-1/REPORT.md)
  - [`results/star-edge-coloring-d2-minus-d-plus-1/REVIEW.md`](results/star-edge-coloring-d2-minus-d-plus-1/REVIEW.md)
- **Reproduction:**

```bash
LEAN_NUM_THREADS=1 lake env lean Dec26Conjectures/F8StarEdgeClaude.lean
```

Checks in ~33 s on 1 thread (~1.8 GB process-tree RSS, 165.7 KB source). `Dec26Conjectures/F8StarEdgeClaude.lean` SHA-256:

```text
cf6816bacc9b314bc4facacc95267614631d14efae38842feb30f91e8e1bd084
```

---

## Heron Beanstalks Are Not Always Finite (MathOverflow 515749)

- **Question:** start with `{1,…,n}` and repeatedly add every integer area of a triangle whose sides are already present (sides may repeat). Is the largest value always finite?
- **Answer:** no. The set is infinite for every `n ≥ 3,649`, and for every `n ≥ 7,897` even if all three sides must be distinct. Neither number is shown to be the smallest possible.
- **Idea:** an explicit set `S` of 250 integers in which every `840·s` is the area of a triangle with sides in `S`. Scaling sides by `d` scales areas by `d²`, so the pattern repeats at ever larger sizes.
- **Verification:** exit 0 with zero warnings, `leanchecker` replay passed, all 133 named theorems on standard axioms only. A separate Lean file proved the match with the question's wording. An independent Python check confirmed all 7,850 certificate triangles, matched the question's table for `n = 1..64`, and rejected all 4,654 corrupted certificates.
- **Prior art:** we found no earlier public proof or disproof in the sources searched on 27 December 2026. The search had gaps and no human expert has reviewed this.
- **Documentation:** [`REPORT.md`](results/mo-515749-heron-beanstalks/REPORT.md) · [`REVIEW.md`](results/mo-515749-heron-beanstalks/REVIEW.md)
- **Reproduction:**

```bash
LEAN_NUM_THREADS=1 lake env lean Dec26Conjectures/M6Mo515749Codex.lean
```

Checks in ~54 s on 1 thread (~1.76 GB peak). `Dec26Conjectures/M6Mo515749Codex.lean` SHA-256:

```text
491bbdd8e1bb0703f9b1354dd2a0262d44c8b325fd37c4cac20671944ab678ba
```

---

## Acyclic Edge Coloring at Maximum Degree 7 and 8

- **Result:** We give Lean-checked proofs that every finite simple graph of maximum degree at most 7 has an acyclic edge colouring with 15 colours, and at most 8 with 18 colours. The best undisputed general bound we found, 4(Δ−1) by Esperet and Parreau, gives 24 and 28. Later smaller coefficients, whose proofs have been questioned, would give 20 and 23. Two papers claiming 2Δ−1 were withdrawn. In a documented search to 27 December 2026 we found no earlier bound this small for all graphs at either degree. 15 and 18 are the exact limits of this star-extension method. They are not lower bounds for graphs, and the Δ+2 conjecture stays open.
- **Verification:** the exact 36 MB file checks with exit 0 and zero warnings, and its `leanchecker` replay passed. An independent Python verifier replayed all 687,560 certificate cases and rejected all 12,474 targeted corruptions. 1,145 graph colourings had no failures.
- **Limits:** the prior-art search had gaps, and no human expert has reviewed this.
- **Documentation:** [`REPORT.md`](results/acyclic-edge-coloring-d7-d8/REPORT.md) · [`REVIEW.md`](results/acyclic-edge-coloring-d7-d8/REVIEW.md)
- **Reproduction** (slow, about 82 minutes on 1 thread, 1.87 GB peak with a memory limit; not imported by `Dec26Conjectures.lean`):

```bash
LEAN_NUM_THREADS=1 lake env lean Dec26Conjectures/F2cAcyclicD7Codex.lean
```

`Dec26Conjectures/F2cAcyclicD7Codex.lean` SHA-256:

```text
5b30d01ca9f3995acc31396d6987838d6588da1312c171ef1d1321fa86c14bd5
```

---

## Oriented Diameter with Large Minimum Degree (`arXiv:2612.40225`)

- **Conjecture:** every Hamiltonian graph with `n` vertices and minimum degree `δ` can have its edges directed so that every directed distance is at most `⌊3n/(δ+1)⌋`. **The full conjecture remains open.**
- **Proved here:** the conjecture when `(δ+1)² ≥ 20·n·(⌊log₂ n⌋+1)`, and the same bound for every connected bridgeless graph when `(δ+1)² ≥ 100·n·(⌊log₂ n⌋+1)`. For `n = k(δ+1)` with `k ≥ 2` and `δ` large compared with `k·log n` (precisely, `δ+1 ≥ (k+1)(3⌊log₂ n⌋+5)`), the exact maximum over Hamiltonian graphs is `3k − 1`.
- **Strength:** modest. Random orientation is a standard method. The closest earlier result ([arXiv:2611.03169](https://arxiv.org/abs/2611.03169)) covers all bridgeless graphs but adds a very large constant. No human expert has reviewed this, and it is not a claim to be first.
- **Documentation:** [`REPORT.md`](results/arxiv-2612.40225-oriented-diameter/REPORT.md) and [`REVIEW.md`](results/arxiv-2612.40225-oriented-diameter/REVIEW.md)
- **Reproduction:**

```bash
LEAN_NUM_THREADS=1 lake env lean Dec26Conjectures/NightN02a.lean
```

`Dec26Conjectures/NightN02a.lean` SHA-256:

```text
4fd6f44df6a9bf2e96bdc658485f37dcf8604f6cf796d454aee65fa08e28e416
```

---

## Points That No Hexagonal Packing Can Cover (MathOverflow 520017)

- **Question:** what is the largest `N` such that every set of `N` points in the plane can be covered by a hexagonal packing of unit disks, moved and turned freely? **The exact value remains open.**
- **Proved here:** `N ≤ 35`, using one explicit set of 36 points that no placement covers.
- **Strength:** small. It improves the best bound we found by one point. [Benbennick](https://github.com/dbenbenn/dots-and-coins) had already shown `14 ≤ N ≤ 36` on 25 December 2026, with Lean proofs and a similar method. The rescaling part of the question is not addressed. No human expert has reviewed this, and it is not a claim to be first.
- **Documentation:** [`REPORT.md`](results/mo-520017-hexagonal-packing/REPORT.md) and [`REVIEW.md`](results/mo-520017-hexagonal-packing/REVIEW.md)
- **Reproduction** (about 6 minutes on 1 thread, 1.8 GB peak):

```bash
LEAN_NUM_THREADS=1 lake env lean Dec26Conjectures/NightN10.lean
```

`Dec26Conjectures/NightN10.lean` SHA-256:

```text
045d5b41e5f521e48a5a3d8b206d8fec5bfca151ed1266496931fc217bf2c729
```

---

## Cutting Graphs into Connected Five-Edge Pieces (`arXiv:2612.40746`)

- **Question:** can the edges of every 3-edge-connected graph be divided into connected pieces of exactly `s` edges, with at most one smaller piece? This was already disproved by others for every `s ≥ 53868`. **The general case `s = 5` remains open.**
- **Proved here:** `s = 5` works for every finite simple 3-edge-connected graph whose 3-edge cuts each isolate one vertex, and for every cyclically 4-edge-connected cubic graph.
- **Strength:** modest. Well-known open conjectures (Thomassen, dominating cycles) already predict the cubic case. This proof does not use them.
- **Not checked:** the full text of the original 1985 paper was not available. The 2026 paper describes `s ≥ 5` as open for 3-edge-connected graphs. No human expert has reviewed this, and it is not a claim to be first.
- **Documentation:** [`REPORT.md`](results/arxiv-2612.40746-five-edge-partitions/REPORT.md) and [`REVIEW.md`](results/arxiv-2612.40746-five-edge-partitions/REVIEW.md)
- **Reproduction** (about 13 seconds on 1 thread, 1.6 GB peak):

```bash
LEAN_NUM_THREADS=1 lake env lean Dec26Conjectures/NightN04a.lean
```

`Dec26Conjectures/NightN04a.lean` SHA-256:

```text
62a2f334bdd03e1a2711477f8fce0f0395969ef3f3441f41ac2ee95426c5c15a
```

---

## Polynomials Dividing Their Convolution Square (MathOverflow 515697)

- **Question:** every single-term polynomial `c·x^d` divides its convolution square. Are those the only ones? **The full question remains open.** Call a degree *rigid* if the answer is yes in that degree.
- **Proved here:** for every even `g ≥ 0`, all but finitely many primes `q` make every degree `d` with `2d+1 = q^a + g`, `a ≥ 1`, rigid. So there are arbitrarily long runs of rigid degrees, and infinitely many in every arithmetic progression.
- **Credit:** the main reduction is [Migita's](https://github.com/migita/binomial-count-meromorphic-waves), who had the finite exceptional sets for `g = 2, 4, 6`. The step to every even `g` is what we did not find elsewhere.
- **Strength:** modest. The added argument is about a page long and does not say which primes are exceptional. No human expert has reviewed this, and it is not a claim to be first.
- **Documentation:** [`REPORT.md`](results/mo-515697-convolution-square/REPORT.md) and [`REVIEW.md`](results/mo-515697-convolution-square/REVIEW.md)
- **Reproduction** (about 10 seconds on 1 thread, 1.6 GB peak):

```bash
LEAN_NUM_THREADS=1 lake env lean Dec26Conjectures/PmM5.lean
```

`Dec26Conjectures/PmM5.lean` SHA-256:

```text
0fb40c283fcb2e01b75f6c89f4124e95adbf479b1271404b71522f276e58aa65
```

---

## Perfect Self-Tiling Sets of Every Large Order (Sallows 2012, 2014)

- **Object:** a perfect self-tiling set of order `n` is a set of `n` connected flat shapes, no two alike, where each shape, enlarged by the same factor (`√n`), can be tiled using every shape in the set exactly once.
- **Proved here:** such a set exists for every `n ≥ 345`. The known dissection method does not work for prime `n`; mixing groups of 4 and 3 pieces gets past that. We also prove that the order-3 set posted by Grz really works. **That discovery is Grz's, not ours.**
- **Not answered:** whether the order-3 set was already known, which is what the question asks. Apart from order 3, the orders below 345 were not settled here.
- **Replaced:** the [every-order result](results/sallows-self-tiling-sets-every-order/REPORT.md) now covers all orders. This version is kept for the record.
- **Strength:** modest and elementary. The kernel replay was done in three parts because of a memory limit. No human expert has reviewed this, and it is not a claim to be first.
- **Documentation:** [`REPORT.md`](results/mse-5159194-self-tiling-sets/REPORT.md) and [`REVIEW.md`](results/mse-5159194-self-tiling-sets/REVIEW.md)
- **Reproduction** (about 50 seconds on 1 thread, 1.9 GB peak):

```bash
LEAN_NUM_THREADS=1 lake env lean Dec26Conjectures/PmN08Fix.lean
```

`Dec26Conjectures/PmN08Fix.lean` SHA-256:

```text
110028a444c2e09b863d16b65697f2790e1a89ed0e7fac8f00ce8669cd7ee02a
```

---

## Sharp Gaps between Trailing Zeros in Reverse-and-Add (MathOverflow 519961)

- **Setting:** take a number, add its digit reversal, and repeat. Write `T(m)` for `m` plus its reversal. Dimitrov proved that if a number of the form `T(m)` ends in exactly `k ≥ 5` zeros and has at least `2k + 2` digits, then the next 26 steps never end in 0. (This can fail for numbers not of that form: 500000500000 has 12 digits and ends in exactly 5 zeros, but gives 500005500005, then 1000011000010.) He asked whether 26 is the best possible for every such `k`.
- **Answer:** yes. Take `m = 10^(2k+a) + 8·10^k − 1`. Then `T(m)` ends in exactly `k` zeros, and counting from `T(m)` the next trailing zero comes at exactly the 27th step, for every `k ≥ 5` and `a ≥ 1`.
- **Also proved:** for `k ≥ 28`, after any number of the form `T(m)` ending in exactly `k` zeros a trailing zero always returns, and the possible waits are exactly 27, 36, 39, 45, 47, 61, 85 and 144 steps.
- **Credit:** the gap theorem is Dimitar Petkov Dimitrov's. This file formalises it and drops one hypothesis.
- **Strength:** a small recreational result, and a modest extension of Dimitrov's method. It says nothing new about the 196 problem. No human expert has reviewed this, and it is not a claim to be first.
- **Documentation:** [`REPORT.md`](results/mo-519961-reverse-and-add-gaps/REPORT.md) and [`REVIEW.md`](results/mo-519961-reverse-and-add-gaps/REVIEW.md)
- **Reproduction** (about 1 minute on 1 thread, 1.8 GB peak):

```bash
LEAN_NUM_THREADS=1 lake env lean Dec26Conjectures/PmN03Fix.lean
```

`Dec26Conjectures/PmN03Fix.lean` SHA-256:

```text
c295db4b8c9b0dfb47be2f7a62b95e07c9ab7d13752df2f7ba174dcd6bd94398
```

---

## When the Isolated-Vertex Product Bounds Network Reliability

- **Setting:** every link of a network survives independently with probability `p`. Multiplying each node's chance of keeping a link is a known shortcut for the chance that the network stays connected. A 2025 paper called it an upper bound, then its authors withdrew that because it fails for a triangle.
- **Proved here:** it is a true upper bound when no two nodes share more than one link, every node has at least 2 links, and there are at least `7/p − 4` nodes. For a guarantee covering all such networks, a size condition of order `1/p` is necessary, and nodes with one link cannot be allowed in general.
- **Does not answer:** MathOverflow 516850, which asks about graphs with exactly half of their spanning subgraphs connected. That remains open.
- **Credit:** the case `p = 1/2` was already public on 27 December 2026 ([Magicalliuning](https://github.com/Magicalliuning/half-connected-spanning-subgraphs-lean)), with some of the same proof steps.
- **Strength:** modest. The constant 7 is not optimal. No human expert has reviewed this, and it is not a claim to be first.
- **Documentation:** [`REPORT.md`](results/network-reliability-product-bound/REPORT.md) and [`REVIEW.md`](results/network-reliability-product-bound/REVIEW.md)
- **Reproduction** (about 16 seconds on 1 thread, 1.6 GB peak):

```bash
LEAN_NUM_THREADS=1 lake env lean Dec26Conjectures/PmM4.lean
```

`Dec26Conjectures/PmM4.lean` SHA-256:

```text
0663e75ec7cb6f5ea3b7db769471accd82dd8ef8ebe0ba0721bfc1b1c4b3f123
```

---

## Petersen Dot Products and Locally Irregular Colouring of Snarks (`arXiv:2612.37965`)

- **Conjecture:** the edges of every connected snark of girth at least 4 can be split into two colours so that, within each colour, neighbouring vertices always have different degrees. **This remains open.**
- **Proved here:** take any cubic graph that already works with two colours, remove any two disjoint edges from it, and join it by the standard dot product to the Petersen graph with two adjacent vertices removed. The result also works with two colours. (The other direction, removing edges from the Petersen graph and vertices from the other graph, is not covered and can fail for general cubic graphs.) Repeating this from the Petersen graph gives infinitely many snarks that satisfy the conjecture.
- **Overlap:** the source paper already covers fixed families built from the same piece, and theorems in the averwyn repositories would cover 68 of the 105 graphs of order 26 in this class. See the report for full credit.
- **Strength:** small. The method is a finite check of one gadget, which a strict referee may call routine. No human expert has reviewed this, and it is not a claim to be first.
- **Documentation:** [`REPORT.md`](results/arxiv-2612.37965-petersen-dot-products/REPORT.md) and [`REVIEW.md`](results/arxiv-2612.37965-petersen-dot-products/REVIEW.md)
- **Reproduction** (about 15 seconds on 1 thread, 1.7 GB peak):

```bash
LEAN_NUM_THREADS=1 lake env lean Dec26Conjectures/PmS01Fix.lean
```

`Dec26Conjectures/PmS01Fix.lean` SHA-256:

```text
3bcc92108d08fb6fdad55c7a3536e3fcba839e313270597c43530d2eb827679c
```

---

## Written on the Wall II, Conjecture 199, for Highly Connected Graphs

- **Conjecture:** if the largest induced tree of a connected graph has at most `κ + 2` vertices, where `κ` is the vertex connectivity, then the graph has a path through every vertex. **This remains open.**
- **Proved here:** the conjecture for every connected graph with `4n ≤ 9κ + 8` vertices, so any counterexample needs `4n ≥ 9κ + 9`.
- **Strength:** modest and technical. The classical Chvátal–Erdős theorem already covers `n ≤ 2κ + 2`, and the gain matters only for highly connected graphs.
- **Not checked:** the full text of Chen and Schelp (1995), the closest classical paper, was not available. No human expert has reviewed this, and it is not a claim to be first.
- **Documentation:** [`REPORT.md`](results/wowii-199-connectivity-range/REPORT.md) and [`REVIEW.md`](results/wowii-199-connectivity-range/REVIEW.md)
- **Reproduction** (about 16 seconds on 1 thread, 1.5 GB peak):

```bash
LEAN_NUM_THREADS=1 lake env lean Dec26Conjectures/PmM8.lean
```

`Dec26Conjectures/PmM8.lean` SHA-256:

```text
75f6d4bfd7cadeb67fe46ec03bc19453e4d5b115c46649e1adcc6c5e41582cff
```

---

## Connected Edge Partitions Fail for Every Part Size from 46 (`arXiv:2612.40746`)

- **Conjecture:** the edges of every 3-edge-connected graph can be divided into connected pieces of exactly `s` edges, with at most one smaller piece, for every `s`.
- **Credit:** Claude and Cinna Davis [disproved it first](https://github.com/1337isnot1337/solved-conjectures/tree/main/results/connected-edge-partitions), for every `s ≥ 53868`, with a Lean version by Farzan Ahmed Hossain. The gadget used here is theirs.
- **Proved here:** it already fails for every `s ≥ 46`. There are also counterexamples in which every vertex has degree 3, for every `s ≥ 82` and some smaller sizes.
- **Still open, as far as we know:** `5 ≤ s ≤ 45`. For one class of graphs we show separately that `s = 5` does work ([report](results/arxiv-2612.40746-five-edge-partitions/REPORT.md)).
- **Strength:** a solid incremental improvement of a known disproof. No human expert has reviewed this, and it is not a claim to be first.
- **Documentation:** [`REPORT.md`](results/arxiv-2612.40746-partition-counterexamples/REPORT.md) and [`REVIEW.md`](results/arxiv-2612.40746-partition-counterexamples/REVIEW.md)
- **Reproduction** (up to about 1 minute on 1 thread, 1.6 GB peak):

```bash
LEAN_NUM_THREADS=1 lake env lean Dec26Conjectures/NightN04b.lean
```

`Dec26Conjectures/NightN04b.lean` SHA-256:

```text
21e69cf9292ffb4cae5d08cdfc119c14eec3d63041543e73bf763e29ca65da40
```

---

## Black Spectra of Subcubic Graphs without a K4 Minor

- **Setting:** colour the vertices black and white so that every connected one-coloured piece has at most two vertices. The *black spectrum* is the set of possible numbers of black vertices.
- **Proved here:** if every vertex has at most three neighbours and the graph has no `K₄` minor, the black spectrum has no gaps. This includes forests, cacti, outerplanar and series-parallel graphs of maximum degree at most 3.
- **Still open:** the same question for all connected non-cubic graphs of maximum degree at most 3. That question is ours, not one posed in the source paper.
- **Credit:** the closest earlier work is [arXiv:2611.41176](https://arxiv.org/abs/2611.41176), which bounds the gaps by 2 for forests and cacti in a more general setting. The counterexamples for cubic graphs belong to others, listed in the report.
- **Strength:** modest. No human expert has reviewed this, and it is not a claim to be first.
- **Documentation:** [`REPORT.md`](results/k4-minor-free-black-spectrum/REPORT.md) and [`REVIEW.md`](results/k4-minor-free-black-spectrum/REVIEW.md)
- **Reproduction** (about 15 seconds on 1 thread, 1.3 GB peak):

```bash
LEAN_NUM_THREADS=1 lake env lean Dec26Conjectures/PmP05.lean
```

`Dec26Conjectures/PmP05.lean` SHA-256:

```text
f6ea4185f8973e0461fe0dc4feda34226726f513d0c5ca21851840acb9f93b8c
```

---

## Gallai's Path Decomposition Bound for Sign-Alternating Bipartite Graphs

- **Conjecture:** the edges of every connected graph on `n` vertices can be split into at most `⌈n/2⌉` paths. **This remains open.**
- **Proved here:** `⌊n/2⌋` paths are enough for every *sign-alternating* bipartite graph. These are the bipartite graphs whose 0/1 table can be ordered and signed so that plus and minus alternate along every row and column.
- **What it includes:** biconvex and laminar bipartite graphs, and forests in which each vertex is replaced by an independent set of any size.
- **Overlap:** many small members were already covered by known theorems, and blow-ups with equal parts were already public. See the report for full credit.
- **Strength:** modest. The core proof is about half a page, so parts may be folklore. No human expert has reviewed this, and it is not a claim to be first.
- **Documentation:** [`REPORT.md`](results/gallai-path-sign-alternating/REPORT.md) and [`REVIEW.md`](results/gallai-path-sign-alternating/REVIEW.md)
- **Reproduction** (about 1.1 GB peak on 1 thread):

```bash
LEAN_NUM_THREADS=1 lake env lean Dec26Conjectures/PmL1.lean
```

`Dec26Conjectures/PmL1.lean` SHA-256:

```text
e1cddaa24f7437f0e90d24592ea263bf4fdc371c3db75c839c94a863685e4910
```

---

## Four-Cycle versus Star Ramsey Numbers (Erdős 552)

- **Question:** how large must a graph be before it must contain a four-cycle, or its complement a star with `n` leaves? **There is no general formula, and Erdős's $100 question about it remains open.** Nothing here bears on that question.
- **Proved here:** exact answers for an infinite family of star sizes, and the single value `R(C₄, K_{1,199}) = 214`, which a note of 26 December 2026 called open.
- **Mostly known pieces:** the upper bounds and many members of the family were already known. For the family, the new part is a lower bound that joins two known ways of deleting points from a projective plane. For 199, it is an explicit graph on 213 vertices that gives the lower bound.
- **Unread source:** Tligui announced five exact values on 25 December 2026 that we could not read. They could include 199.
- **Strength:** modest, about a page of proof. No human expert has reviewed this, and it is not a claim to be first.
- **Documentation:** [`REPORT.md`](results/erdos-552-four-cycle-versus-star/REPORT.md) and [`REVIEW.md`](results/erdos-552-four-cycle-versus-star/REVIEW.md)
- **Reproduction** (7 to 80 seconds on 1 thread, up to 1.7 GB peak):

```bash
LEAN_NUM_THREADS=1 lake env lean Dec26Conjectures/PmE2Fix2.lean
```

`Dec26Conjectures/PmE2Fix2.lean` SHA-256:

```text
2ae9fcdc2be52783b1a4935ecb1ee514303299393aef213cceb65138ecdb06d8
```

---

## Shifted Schur Equations with One Common Addend (extends `arXiv:2612.38934`)

- **Setting:** colour `1, …, N` with two colours. How large must `N` be before several equations `x + z + c = y`, one for each shift `c`, all have solutions in one colour with the same `z`?
- **Already known:** the case of two shifts `−1 ≤ c ≤ k`: the answer is `4k+5` when `c` and `k` are both even or both odd, and otherwise no `N` works. It was proved in Lean by [LuminaBench](https://github.com/LuminaBench/solved-conjectures) on 2 December 2026, and again in arXiv:2612.38934. We do not claim it.
- **Proved here:** if all shifts are even or all are odd, and `k ≥ −1` is the largest shift, the answer is `4k+5` for any number of equations and for shifts down to `−k−2`, where that lower end is exact. If two shifts have opposite parity, no `N` works. Also exact values for any two shifts `c ≤ k` of equal parity with `k ≥ −1`.
- **Strength:** modest and elementary. No paper we read asks for this extension. No human expert has reviewed this, and it is not a claim to be first.
- **Documentation:** [`REPORT.md`](results/arxiv-2612.38934-shifted-schur-common-addend/REPORT.md) and [`REVIEW.md`](results/arxiv-2612.38934-shifted-schur-common-addend/REVIEW.md)
- **Reproduction** (a few seconds on 1 thread, 1 GB peak):

```bash
LEAN_NUM_THREADS=1 lake env lean Dec26Conjectures/PmA1.lean
```

`Dec26Conjectures/PmA1.lean` SHA-256:

```text
6df9a3c9e2617348828eedc4d5c1e2b160247e84bd4e1faeffc4f0aadaf3a042
```

---

## Longest Paths in Graphs with Hamiltonian Blocks

- **Question:** do any `k` longest paths of a connected graph share a vertex? Any two do, and some sets of six do not. **For general graphs, `k = 3, 4, 5` remain open.**
- **Proved here:** in connected graphs whose nontrivial blocks are all Hamiltonian, more than two thirds of any `k` longest paths pass through one common vertex. So 4 of any 5 do, and 5 of any 6.
- **Credit:** this is a short averaging extension of the three-path theorem of de Rezende, Fernandes, Martin and Wakabayashi. The two example graphs in the file are also known.
- **Not checked:** the full texts of their 2013 paper and a 2014 thesis were not available. A remark there on more paths would make this not new.
- **Strength:** small. A specialist may call the extension routine. No human expert has reviewed this, and it is not a claim to be first.
- **Documentation:** [`REPORT.md`](results/longest-paths-hamiltonian-blocks/REPORT.md) and [`REVIEW.md`](results/longest-paths-hamiltonian-blocks/REVIEW.md)
- **Reproduction** (see the report for details):

```bash
LEAN_NUM_THREADS=1 lake env lean Dec26Conjectures/PmP07Fix.lean
```

`Dec26Conjectures/PmP07Fix.lean` SHA-256:

```text
ba0027f8f1702f79bb1d2b6fe3f5e6be74ea5b64b81f9c0da0f4a96cbdd7de39
```

---

## Connected Edge Partitions of Highly Connected Cubic Graphs, for Every Part Size

- **Question:** can the edges of a highly connected graph be divided into connected pieces of exactly `s` edges, with at most one smaller piece? The 1985 conjecture for all 3-edge-connected graphs is false for large `s`, already for cubic graphs.
- **Proved here:** it does work for every `s ≥ 3` in finite simple cubic graphs where every edge cut separating two cycles has at least `3s − 3` edges.
- **Credit:** the proof is about a page once the modulo orientation theorem of Lovász, Thomassen, Wu and Zhang (extended by Hasanvand) is known. That theorem had already been proved in Lean by others in `google-deepmind/formal-papers`.
- **Still open:** part size 6 for cubic graphs whose 3-edge cuts each isolate one vertex.
- **Strength:** small. A specialist may call it a short corollary. No human expert has reviewed this, and it is not a claim to be first.
- **Documentation:** [`REPORT.md`](results/arxiv-2612.40746-cubic-cyclic-connectivity/REPORT.md) and [`REVIEW.md`](results/arxiv-2612.40746-cubic-cyclic-connectivity/REVIEW.md)
- **Reproduction** (about 12 seconds, 1.6 GB):

```bash
LEAN_NUM_THREADS=1 lake env lean Dec26Conjectures/PmD6.lean
```

`Dec26Conjectures/PmD6.lean` SHA-256:

```text
718951625184e5883a8cb92ff81af181905177744dc3f2f34b840cd37f1742ef
```

---

## When Is the Average Exactly One Half? (`arXiv:2511.19833`, special case)

- **Setting:** take a finite digraph with no loops where every vertex has an outgoing arc. A vertex set is self-supporting if each of its vertices has an out-neighbour inside it. It was already known that these sets contain at least half of the vertices on average (Imrich, Sauer and Woess 1993 for graphs; the proof of Theorem 4 of Lozin and Zamaraev 2024 for digraphs).
- **Proved here:** the average is exactly one half only when the digraph is a disjoint union of directed cycles. For every other weakly connected digraph on `n` vertices, twice the total size of the sets is at least `n` times the number of sets plus `n − 2`, and this is attained for every `n ≥ 3`. The average itself can still be very close to one half when there are many sets.
- **Not claimed:** Frankl's union-closed conjecture is not proved. The inequality is not new, and the version for undirected graphs is not claimed as new.
- **Not checked:** two older papers (1993 and 1999) could not be read in full.
- **Strength:** modest, about a special class. No human expert has reviewed this, and it is not a claim to be first.
- **Documentation:** [`REPORT.md`](results/arxiv-2511.19833-average-half-equality/REPORT.md) and [`REVIEW.md`](results/arxiv-2511.19833-average-half-equality/REVIEW.md)
- **Reproduction** (see the report for details):

```bash
LEAN_NUM_THREADS=1 lake env lean Dec26Conjectures/PmL3.lean
```

`Dec26Conjectures/PmL3.lean` SHA-256:

```text
7bb6cbeee205fb537f7520073b0a2b598e30746683994a2b376fc01b3a08ad50
```

---

## Connected Five-Edge Pieces with Nested Three-Edge Cuts (`arXiv:2612.40746`, extends the earlier result)

- **Question:** can the edges of every 3-edge-connected graph be divided into connected pieces of exactly five edges, with at most one smaller piece?
- **Proved here:** yes, for finite simple graphs, unless the graph contains five separate "hard" parts. A hard part has at least two vertices, is attached by exactly three edges, and has 1, 2 or 3 inner edges modulo 5.
- **Relation to our earlier result:** it extends [the first five-edge result](results/arxiv-2612.40746-five-edge-partitions/REPORT.md), which only allowed 3-edge cuts that isolate a single vertex. This one also allows any number of larger 3-edge cuts, nested in any way, if both sides have 0 or 4 inner edges modulo 5.
- **Still open:** graphs with five or more disjoint hard parts, so part size 5 is not settled in general.
- **Not checked:** the full text of the 1985 paper and two surveys. One other 1985 paper has a sentence that could be read as saying some 3-edge-connected graph has no such division. The report explains why we think it is a loose summary; the theorem here is true either way.
- **Strength:** modest and technical. No human expert has reviewed this, and it is not a claim to be first.
- **Documentation:** [`REPORT.md`](results/arxiv-2612.40746-five-edge-partitions-nested/REPORT.md) and [`REVIEW.md`](results/arxiv-2612.40746-five-edge-partitions-nested/REVIEW.md)
- **Reproduction** (about 20 seconds, 1.6 GB):

```bash
LEAN_NUM_THREADS=1 lake env lean Dec26Conjectures/PmD5.lean
```

`Dec26Conjectures/PmD5.lean` SHA-256:

```text
18163a12063e461c4b9b8fb7d699b1d2227de9c72604d5ccf17bab8cd8f0e2ea
```

---

## Perfect Self-Tiling Sets of Every Order (Sallows 2012, 2014)

- **Object:** a perfect self-tiling set of order `n` is a set of `n` connected flat shapes, no two alike, where each shape, enlarged by the same factor (`√n`), can be tiled using every shape in the set exactly once.
- **Proved here:** such a set exists for every `n ≥ 1`. In 2014 Sallows wrote that orders 12 and 14 were "lacking completely", had orders 6 and 8 only with some disconnected pieces (at least one of the six, and four of the eight), and noted that his method does not work for primes. He did not ask the every-order question himself; that wording is ours, built from the gaps he reports.
- **Already known:** orders 1, 2, 3, 4, 9, 10 and 16. The order-3 set was posted by Grz in [Math.SE 5159194](https://math.stackexchange.com/questions/5159194), and that discovery is Grz's. Sallows also says his method covers almost any non-prime number of pieces, so some larger non-prime orders may be within its reach.
- **Limits:** this is about existence only, and for large `n` the shapes are long and thin. Reflected pieces are allowed, as in the source.
- **Not checked:** Sallows's and Gardner's books and paywalled journals, including the full text of Paul Stephenson's related notes on "rep-multiple tile sets" (Math. Gazette [2003](https://doi.org/10.1017/S0025557200172389) and [2014](https://doi.org/10.1017/S0025557200008354)).
- **Strength:** elementary recreational geometry, but it settles existence for all orders. No human expert has reviewed this, and it is not a claim to be first.
- **Documentation:** [`REPORT.md`](results/sallows-self-tiling-sets-every-order/REPORT.md) and [`REVIEW.md`](results/sallows-self-tiling-sets-every-order/REVIEW.md)
- **Reproduction** (about 60 seconds, 1.9 GB peak):

```bash
LEAN_NUM_THREADS=1 lake env lean Dec26Conjectures/PmP08.lean
```

`Dec26Conjectures/PmP08.lean` SHA-256:

```text
741d843d3ab407e6e4be70fd3d1aa21e38125481099fc6feb0448f14085ddac2
```

---

## More Cubic Counterexamples to Connected Edge Partitions (add-on, `arXiv:2612.40746`)

- **What this adds:** the [earlier result](results/arxiv-2612.40746-partition-counterexamples/REPORT.md) already showed that the conjecture (every 3-edge-connected graph can be divided into connected pieces of exactly `s` edges, with at most one smaller piece) fails for every `s ≥ 46`. This gives 3-edge-connected counterexamples in which every vertex has degree 3 for six more sizes: 46, 49, 52, 55, 58 and 61.
- **Credit:** Claude and Cinna Davis [disproved the conjecture first](https://github.com/1337isnot1337/solved-conjectures/tree/main/results/connected-edge-partitions), for every `s ≥ 53868`. The gadget is theirs.
- **Still open, as far as we know:** `5 ≤ s ≤ 45` for 3-edge-connected graphs, and for 3-edge-connected cubic graphs also the multiples of 3 from 48 to 81.
- **Strength:** small, best read as part of the earlier entry. No human expert has reviewed this, and it is not a claim to be first.
- **Documentation:** [`REPORT.md`](results/arxiv-2612.40746-partition-counterexamples-cubic/REPORT.md) and [`REVIEW.md`](results/arxiv-2612.40746-partition-counterexamples-cubic/REVIEW.md)
- **Reproduction** (see the report for details):

```bash
LEAN_NUM_THREADS=1 lake env lean Dec26Conjectures/PmP04bFix.lean
```

`Dec26Conjectures/PmP04bFix.lean` SHA-256:

```text
efc5e8800f1908cd454ad878c19fcc5c71225ba5eccf94c209d2482876969d70
```

---

## Shifted Schur Equations with One Common Sum (extension)

- **Object:** the least `N` such that, however 1 to `N` are coloured with two colours, both equations can be solved at once with the same `z` and all five numbers of one colour.
- **Already known:** the value is `4k + 5` for `-1 ≤ c ≤ k` when `c` and `k` are both even or both odd. That is Conjecture 4.1 of Vestal and Glackin, first proved by others. **We do not claim that case.**
- **Added here**, always for shifts that are all even or all odd: the same value for `-k ≤ c ≤ -2`, the exact value `4k + 6` at `c = -k - 2` when `k ≥ 0`, and the value `4k + 5` for three equations with one common `z` when `k` is the largest shift and no shift is below `-1`. If two shifts have opposite parity, no `N` works.
- **Still unproved:** the value `4k + 5` for every number of equations whose shifts are all even or all odd, with none below `-1` and `k` the largest. With shifts down to `-k` it can fail: for `k = 4` the five shifts `-4, -2, 0, 2, 4` need 22, not 21.
- **Strength:** small. The paper named negative shifts as future work, but this was not a posed problem, and a strict referee may call the case check routine. No human expert has reviewed this, and it is not a claim to be first.
- **Documentation:** [`REPORT.md`](results/shifted-schur-common-sum/REPORT.md) and [`REVIEW.md`](results/shifted-schur-common-sum/REVIEW.md)
- **Reproduction** (about 25 seconds, 2 GB peak):

```bash
LEAN_NUM_THREADS=1 lake env lean Dec26Conjectures/PmA2.lean
```

`Dec26Conjectures/PmA2.lean` SHA-256:

```text
45383b52d8a15196e75e0e50c78027888c9d97cafdb29d66eef4ffe04ae1ea83
```

---

## Oriented Diameter of Hamiltonian Graphs Without the Logarithm (`arXiv:2612.40225`, Section 6)

- **Question:** can the edges of a Hamiltonian graph with `n` vertices and minimum degree `δ` always be made one-way so that every vertex reaches every other within `⌊3n/(δ+1)⌋` steps?
- **Proved here:** yes, whenever `n ≥ 3` and `(δ+1)² ≥ 512n`. A second theorem gives a separate condition for any chosen diameter.
- **Compared with `NightN02a`:** that earlier result needed an extra `log n` factor. It is still the better one for smaller `n` (below about `2^25`).
- **Already known:** an intermediate step in [Ai, Chen and Feng](https://arxiv.org/abs/2611.03169) already implies the same square-root scale for large `n`, with a constant above 14,436. The new part is the explicit constant 512 and the second criterion.
- **Limits:** the full conjecture remains open, 512 is not shown to be best possible, and no human expert has reviewed this.
- **Documentation:** [`REPORT.md`](results/arxiv-2612.40225-oriented-diameter-log-free/REPORT.md) and [`REVIEW.md`](results/arxiv-2612.40225-oriented-diameter-log-free/REVIEW.md)
- **Reproduction** (single file, see the review):

```bash
LEAN_NUM_THREADS=1 lake env lean Dec26Conjectures/D30OD.lean
```

`Dec26Conjectures/D30OD.lean` SHA-256:

```text
2445738118709ede18c7e3a424f85f19af606cfd6de81eba0034071856c5e72c
```

---

## A Smaller Minimally 1-Tough Graph of Minimum Degree Three (`arXiv:2612.38255`, Section 6)

- **Background:** Luo and Wu (23 December 2026) disproved Kriesell's conjecture that every minimally 1-tough graph has a vertex of degree 2. Their examples have more than `10^36` vertices, and they ask "can one find a smaller construction, and how large can the minimum degree be?"
- **Proved here:** yes to the first part. A graph with 37,916,509,290 vertices (about 38 billion) has toughness exactly 1, minimum degree exactly 3 and connectivity exactly 3, and deleting any edge lowers its toughness.
- **Credit:** the disproof of the conjecture and the hub-and-path method are Luo and Wu's. The toughness definitions follow Formal Conjectures (Apache 2.0).
- **Limits:** the graph is proved to exist, not listed edge by edge. The smallest possible size and the largest possible minimum degree remain open. No human expert has reviewed this, and it is not a claim to be first.
- **Documentation:** [`REPORT.md`](results/arxiv-2612.38255-smaller-minimally-1-tough/REPORT.md) and [`REVIEW.md`](results/arxiv-2612.38255-smaller-minimally-1-tough/REVIEW.md)
- **Reproduction** (single file, see the review):

```bash
LEAN_NUM_THREADS=1 lake env lean Dec26Conjectures/D30X1.lean
```

`Dec26Conjectures/D30X1.lean` SHA-256:

```text
6305d6fd74273a5986fb1d34f017412d1c3725231735bea89de14bf6d8227c94
```

---

## Connected 6-Edge Partitions of Cubic Graphs (`arXiv:2612.40746`, Conjecture 1.1)

- **Proved here:** the edges of every finite simple 3-edge-connected cubic graph can be split into connected pieces of six edges, with at most one smaller piece left over (it then has three edges). This removes the extra cut condition that `PmD6` needed at `s = 6`.
- **Credit:** both cases also follow from a known theorem of Akiyama and Kano on covering cubic graphs with four-vertex paths, after a short conversion. We found no earlier statement of the six-edge result itself.
- **Limits:** this says nothing about size 5 or about graphs that are not cubic. The general conjecture is false for large sizes. The original Akiyama–Kano paper was not read, only a later account of it.
- **Strength:** modest. No human expert has reviewed this, and it is not a claim to be first.
- **Documentation:** [`REPORT.md`](results/arxiv-2612.40746-six-edge-partitions-cubic/REPORT.md) and [`REVIEW.md`](results/arxiv-2612.40746-six-edge-partitions-cubic/REVIEW.md)
- **Reproduction** (single file, see the review):

```bash
LEAN_NUM_THREADS=1 lake env lean Dec26Conjectures/D30J2.lean
```

`Dec26Conjectures/D30J2.lean` SHA-256:

```text
d0a5238261e423edb90fa68d19ebc6317e2bc25d92cdaacc365d7eec72e45af1
```

---

## An Integer Table for the Modulo-Three Algorithm (MathOverflow 479037, Second Question)

- **Question:** the post gives an algorithm on a list of length `2m` whose outputs come from a table of integer coefficients, then asks whether a similar table exists for the length-`3m` version that works modulo three.
- **Proved here:** yes. The table `R` has integer polynomial entries and a recurrence using a fixed number of neighbouring entries. For every field, every nonzero `q` and `1 ≤ n ≤ m`, the algorithm outputs `R(n−1, n−1)` at `q`.
- **Companion:** [`Series.lean`](results/mathoverflow-479037-mod-three-triangle/Series.lean) (SHA-256 `f0b5f590fe4478e256ce221c9782130090d187603cfa58b5900095a289cab726`) proves a cubic equation for the generating function. It follows from an earlier equation by Tao, so it is not counted as a separate result.
- **Already known:** the first question (length `2m`) was answered by others. At `q = 1` the unreduced array is [OEIS A369518](https://oeis.org/A369518) by Mikhail Kurkov.
- **Limits:** the question did not ask for a closed formula and none is given. No human expert has reviewed this, and it is not a claim to be first.
- **Documentation:** [`REPORT.md`](results/mathoverflow-479037-mod-three-triangle/REPORT.md) and [`REVIEW.md`](results/mathoverflow-479037-mod-three-triangle/REVIEW.md)
- **Reproduction** (under a minute):

```bash
LEAN_NUM_THREADS=1 lake env lean Dec26Conjectures/D30X3.lean
```

`Dec26Conjectures/D30X3.lean` SHA-256:

```text
ec0796b478f119c59e0cd65edbafc04ab9ad8a6e9e3ca95f441b1d2a8d834ac0
```

---

## Locally Irregular Edge Colouring of Treelike Snarks (`arXiv:2612.37965`, Conjecture 2)

- **Question:** Botler and Lomenha conjecture that every snark of girth at least 4 can have its edges coloured with two colours so that, within each colour, the two ends of every edge have different degrees.
- **Proved here:** this holds for every treelike snark, an infinite family defined by Abreu, Kaiser, Labbate and Mazzuoccolo. The proof also covers graphs built the same way from any finite connected bipartite core, with at least one fragment and arbitrary permutations for the two sets of joining edges.
- **Compared with `PmS01Fix`:** that result covers repeated products with the Petersen graph. The report describes a 46-vertex treelike example that is outside the source paper's explicit families and products repeated from the Petersen graph.
- **Limits:** Lean proves the colouring. That these graphs are snarks of girth 5 comes from the published paper by Abreu et al. The full conjecture remains open. No human expert has reviewed this, and it is not a claim to be first.
- **Documentation:** [`REPORT.md`](results/arxiv-2612.37965-treelike-snarks/REPORT.md) and [`REVIEW.md`](results/arxiv-2612.37965-treelike-snarks/REVIEW.md)
- **Reproduction** (under a minute):

```bash
LEAN_NUM_THREADS=1 lake env lean Dec26Conjectures/D30SN.lean
```

`Dec26Conjectures/D30SN.lean` SHA-256:

```text
c57d22952ec1a2b545a991c09f4c2745436155ef07de22baf8b670526ee34775
```

---

## Interleaving Can Improve the Product Bound for Increasing Paths (`arXiv:2612.43876`, Section 6)

- **Question:** number the edges of a network and look for the longest path whose numbers keep rising. Kulamarva combines good numberings of two networks by putting one list after the other, and asks whether interleaving the two lists can do better.
- **Proved here:** yes. For the product of a triangle and a pentagon, one list after the other gives a longest rising path of five edges, and an interleaving that keeps the order within both lists gives four.
- **Companion:** [`Compact.lean`](results/arxiv-2612.43876-interleaving-edge-orders/Compact.lean) (SHA-256 `1f57a6ca7b64f4f6658e24dffbbba56650eff65956f1bc0da651ca25c9236a10`) proves that no numbering of this network does better than four. Clark, Falvai, Henderson and Mynhardt already predicted that value in [2004](https://doi.org/10.1080/09728600.2004.12088789).
- **Limits:** this is a single small example, which is all the question needs. It gives no better bound for hypercubes and does not say when equality holds.
- **Strength:** small and elementary. No human expert has reviewed this, and it is not a claim to be first.
- **Documentation:** [`REPORT.md`](results/arxiv-2612.43876-interleaving-edge-orders/REPORT.md) and [`REVIEW.md`](results/arxiv-2612.43876-interleaving-edge-orders/REVIEW.md)
- **Reproduction** (single file, see the review):

```bash
LEAN_NUM_THREADS=1 lake env lean Dec26Conjectures/D30X6.lean
```

`Dec26Conjectures/D30X6.lean` SHA-256:

```text
5f51f86e8c28cbdb9f19b1a759687201f12265e961820433bb86266c7b3d1b64
```

---

## Improved Acyclic Edge Coloring Bounds for `Δ ≤ 5` and `Δ ≤ 6`

- **Question:** colour the edges of a graph so that edges sharing a vertex differ and no cycle uses only two colours. The conjecture says `Δ + 2` colours are always enough, where `Δ` is the largest number of edges at a vertex.
- **Proved here:** 9 colours are enough when `Δ ≤ 5` and 12 when `Δ ≤ 6`, for every finite simple graph. This improves our earlier 10 and 13.
- **How:** vertices are added one at a time. The new idea is to choose the earlier colouring so that the colours at the new vertex's neighbours are as evenly spread as possible. A finite check by the Lean kernel then shows the new edges can always be coloured.
- **Earlier work:** the general bound `4(Δ − 1)` by Esperet and Parreau gives 16 and 20. Two papers claiming `2Δ − 1` (9 and 11 colours) were withdrawn because of errors ([1901.07856](https://arxiv.org/abs/1901.07856), [2202.13846](https://arxiv.org/abs/2202.13846)).
- **Limits:** the conjectured 7 and 8 colours remain open, and 9 and 12 are not shown to be best possible. No human expert has reviewed this, and it is not a claim to be first.
- **Documentation:** [`REPORT.md`](results/acyclic-edge-coloring-d5-d6-improved/REPORT.md) and [`REVIEW.md`](results/acyclic-edge-coloring-d5-d6-improved/REVIEW.md)
- **Reproduction** (about 20 seconds):

```bash
LEAN_NUM_THREADS=1 lake env lean Dec26Conjectures/D30A5.lean
```

`Dec26Conjectures/D30A5.lean` SHA-256:

```text
e115dfffbf508ff1a8cf9ca3899f048b03ec95631ce7388b9c548e802f7ccb4a
```

---

## 3-Connected Subgraphs of Every Order From 5 (Yin and Wu 2026, Problem 1)

- **Question:** how large must the minimum degree of a `k`-connected graph on `n` vertices be to guarantee `k`-connected subgraphs of every order from a given start up to `n`?
- **Proved here:** the exact answer for `k = 3`, starting at order 5, for every `n ≥ 31`: `⌊n/2⌋ + 2` when `n` leaves remainder 0 or 3 on division by 4, and `⌊n/2⌋ + 1` otherwise. In addition, when twice the minimum degree is at least `n + 3`, any chosen edge lies in a nested chain of 3-connected induced subgraphs of every order from 5 to `n`.
- **Already known:** a Ramsey theorem of Surahmat and Baskoro together with [Yang](https://arxiv.org/abs/2607.18964) already gives the formula for all sufficiently large `n`. The new parts are the explicit starting point 31 and the chain through a chosen edge. Gao and Cui ([Hexagon 2612.10269v1](https://hexagonmath.org/2612.10269v1)) treat the related 2-connected problem.
- **Limits:** other values of `k`, other starting orders and some small `n` remain open. The full text of the source article was not available, only its published problem statement and excerpts. No human expert has reviewed this, and it is not a claim to be first.
- **Documentation:** [`REPORT.md`](results/yin-wu-three-connected-subgraphs-every-order/REPORT.md) and [`REVIEW.md`](results/yin-wu-three-connected-subgraphs-every-order/REVIEW.md)
- **Reproduction** (single file, see the review):

```bash
LEAN_NUM_THREADS=1 lake env lean Dec26Conjectures/D30KAPlus.lean
```

`Dec26Conjectures/D30KAPlus.lean` SHA-256:

```text
320c7242a3379db3a491fc2ec3b56f449c6d48bd8775260714e2bd5960494dea
```

---

## Who Wins the Three-Field Doubling Game? (`arXiv:2612.34504`, Section 6)

- **Game:** there are three piles of counters. On each turn a player picks two unequal piles and moves counters from the larger to the smaller so that the smaller one doubles. Whoever makes all three equal wins, and endless play is a draw. Freudenberg and Schürenberg ask who wins from a given start.
- **Proved here:** a complete answer for three piles under these rules. After dividing out common factors, a position loses for the player to move exactly when it is in a listed table. It wins when some move reaches the table or makes all piles equal, and otherwise it is a draw. The table has 29 losing positions at every level from 6 up, with one set of formulas from level 9.
- **Already known:** four or more piles under the same rules ([Infinilux](https://github.com/Infinilux/xiaoti-kuangzuo), which leaves general three-pile play open), and the different version where a pile may be emptied ([blakestone-x](https://github.com/blakestone-x/math)).
- **Limits:** Lean proves the classification for reduced positions. The step from an ordinary board to a reduced one is a written argument in the report, checked by an independent program on 334,218 boards. The draw rule for endless play is our reading, since the paper does not state one. No human expert has reviewed this, and it is not a claim to be first.
- **Documentation:** [`REPORT.md`](results/arxiv-2612.34504-three-field-doubling-game/REPORT.md) and [`REVIEW.md`](results/arxiv-2612.34504-three-field-doubling-game/REVIEW.md)
- **Reproduction** (single file, see the review):

```bash
LEAN_NUM_THREADS=1 lake env lean Dec26Conjectures/D30X2.lean
```

`Dec26Conjectures/D30X2.lean` SHA-256:

```text
a6ba8dc93bc809f949a522a4355f5306c6188fcad5997bf35dc0513c2419b913
```

---

## Gallai's Path Decomposition Conjecture (Erdős 583): Doubled Set Systems

- **Conjecture:** the edges of every connected graph on `N` vertices can be split into at most `⌈N/2⌉` paths.
- **Proved here:** the stronger bound `⌊N/2⌋` for one natural family. Take any tree, put a new vertex in the middle of each edge, then add any number of twin pairs, where both twins are joined to exactly the same original tree points. A version for forests has an extra condition, given in the report.
- **Compared with `PmL1`:** the family includes connected graphs outside the sign-alternating class covered there. That comparison is a written argument, not a Lean proof. The method extends the same counting idea.
- **Limits:** the full conjecture remains open.
- **Strength:** modest. No human expert has reviewed this, and it is not a claim to be first.
- **Documentation:** [`REPORT.md`](results/gallai-path-decomposition-doubled-sets/REPORT.md) and [`REVIEW.md`](results/gallai-path-decomposition-doubled-sets/REVIEW.md)
- **Reproduction** (single file, see the review):

```bash
LEAN_NUM_THREADS=1 lake env lean Dec26Conjectures/D30GA.lean
```

`Dec26Conjectures/D30GA.lean` SHA-256:

```text
9209a5513693235528830d807b909ea27beb006bb4bbcaff6db1074965b3ac26
```

---

## Written on the Wall II, Conjecture 199: Wider Range

- **Conjecture:** if the largest induced tree in a connected graph has at most `κ + 2` vertices, where `κ` is the connectivity, then some path visits every vertex exactly once.
- **Proved here:** this holds whenever `n > 1` and `8n ≤ 19κ + 16`, where `n` is the number of vertices. Any counterexample must therefore have `8n ≥ 19κ + 17`.
- **Compared with `PmM8`:** the earlier range was `4n ≤ 9κ + 8`. For connectivity 16, for example, the limit rises from 38 to 40 vertices.
- **Limits:** the full conjecture remains open and 19/8 is not shown to be best possible. No human expert has reviewed this, and it is not a claim to be first.
- **Documentation:** [`REPORT.md`](results/written-on-the-wall-ii-199-wider-range/REPORT.md) and [`REVIEW.md`](results/written-on-the-wall-ii-199-wider-range/REVIEW.md)
- **Reproduction** (about 8 seconds):

```bash
LEAN_NUM_THREADS=1 lake env lean Dec26Conjectures/D30W1.lean
```

`Dec26Conjectures/D30W1.lean` SHA-256:

```text
5ee5b6ff5f55c9bfe9ee115c57431d537073f4b321c0ee2330bc1a9b0e00f734
```

---

## Reverse-and-Add: a Fourth-Step Test for the Earliest Returning Zero (MathOverflow 519961)

- **Setting:** add a number to its own reversal and repeat. After a result ending in five or more zeros, Dimitrov proved that no result ends in zero for the next 26 steps. `PmN03Fix` showed that this gap can be attained.
- **Proved here:** exactly which starts attain it. If the value has at least 12 digits, a zero returns at step 27 exactly when the value at step 4 starts with 87 and ends with 78.
- **Limits:** Question 2 asks for a conceptual reason for the number 26. This proof still relies on a finite computation, so that question is not fully answered. Nothing here says whether 196 ever reaches a palindrome.
- **Credit:** the gap and the method are [Dimitrov's](https://github.com/dimitarpetkovdimitrov/196-palindrome-reverse-and-add-trailing-zeros).
- **Strength:** a modest refinement in recreational number theory. No human expert has reviewed this, and it is not a claim to be first.
- **Documentation:** [`REPORT.md`](results/mathoverflow-519961-fourth-step-test/REPORT.md) and [`REVIEW.md`](results/mathoverflow-519961-fourth-step-test/REVIEW.md)
- **Reproduction** (single file, see the review):

```bash
LEAN_NUM_THREADS=1 lake env lean Dec26Conjectures/D30R1Diagnostic.lean
```

`Dec26Conjectures/D30R1Diagnostic.lean` SHA-256:

```text
ad485b619eadfcc0577f47b0f1770735f726ad06aa6a15f57795cd27c8b29ab8
```

---

## Polynomials Dividing Their Convolution Square: Two Further Classes (MathOverflow 515697)

- **Question:** if a nonzero complex polynomial divides its own convolution square, must it have just one term, such as `5x³`?
- **Proved here, in every degree:** (1) a nonconstant polynomial never divides its convolution square when all its roots have the form `a·tⁿ` for fixed nonzero `a` and `t` and whole numbers `n ≥ 0`. (2) If the polynomial has degree `d` and `binom(d, k)` is odd for every `k` with a nonzero coefficient, then dividing its convolution square forces it to have one term.
- **Compared with `PmM5`:** that result settles all polynomials of certain degrees. This one settles certain shapes of polynomial in all degrees.
- **Limits:** the full question remains open. The Lean definition uses the explicit sum given in the post, and the matching integral formula is not proved in Lean.
- **Strength:** the first class is the more substantial one, and the second is a modest extension of known methods. No human expert has reviewed this, and it is not a claim to be first.
- **Documentation:** [`REPORT.md`](results/mathoverflow-515697-geometric-roots-binary-support/REPORT.md) and [`REVIEW.md`](results/mathoverflow-515697-geometric-roots-binary-support/REVIEW.md)
- **Reproduction** (single file, see the review):

```bash
LEAN_NUM_THREADS=1 lake env lean Dec26Conjectures/D30C1.lean
```

`Dec26Conjectures/D30C1.lean` SHA-256:

```text
71afba248211166e525612bde31024f7f9b383e66af2fce4bd0932978d1d43cb
```

---

## Four-Cycle Versus Star Ramsey Numbers at Powers of Infinitely Many Primes (Erdős 552, Part (i))

- **Question:** `R(C₄, K_{1,n})` is the smallest number of points at which every network either contains a loop of four or has a point that is not joined to `n` others. Part (i) asks for its value for every `n`.
- **Proved here:** the exact value for the infinite family in the table. For example, `R(C₄, K_{1,53936}) = 54169`.
- **Compared with earlier work:** it extends computed cases by [Juan Beltran](https://github.com/Mandrilsquad1441/erdos-resultados/blob/fa62407e8e3ffa6207ce82a077298bf42223e1fc/erdos552/cuerpo_envio.md) and our own `PmE2Fix2`, which covered square `q`. Many individual values were already known.
- **Limits:** this is not a general formula, and it says nothing about part (ii), the prize question. No human expert has reviewed this, and it is not a claim to be first.
- **Documentation:** [`REPORT.md`](results/erdos-552-star-ramsey-prime-powers/REPORT.md) and [`REVIEW.md`](results/erdos-552-star-ramsey-prime-powers/REVIEW.md)
- **Reproduction** (single file, see the review):

```bash
LEAN_NUM_THREADS=1 lake env lean Dec26Conjectures/D30E5.lean
```

`Dec26Conjectures/D30E5.lean` SHA-256:

```text
1e462a036eb0ac2db6f81d77768c9c4b034ea2980a740ebca0b7c0b634f4b979
```

---

## An Explicit Inverse for the Angelini–Hasler Digit-Sum Sequence (OEIS A167152, Question 4)

- **Question:** Angelini and Hasler asked in 2009 for an explicit formula for the positions `n` where `a(n) = m·10^k − 1`. The sequence never repeats a value, each term is the digit sum of `a(a(n))`, and each term is as small as possible.
- **Proved here:** a finite formula that takes any target number and returns its position, or zero if the number never appears. It uses no earlier terms of the sequence and no searching. It relies on repeated decimal-digit operations, so it is explicit but not a short closed formula.
- **Supplement:** [`Extension.lean`](results/oeis-a167152-explicit-inverse/Extension.lean) (SHA-256 `d3ad50e368c77ecf01e67b49ca26058867649f7f12c163f4c8b96d69c93378c7`) proves that the positions of all terms ending in 9 have no natural density. It is not counted as a separate result.
- **Already known:** the rule for generating the sequence forwards. The definitions and construction are adapted from a proof by `retiredrats` in [Left to Solve](https://lefttosolve.com/p/oeis-a167152), used under Apache-2.0. See [`LICENSE.txt`](results/oeis-a167152-explicit-inverse/LICENSE.txt) and [`NOTICE.txt`](results/oeis-a167152-explicit-inverse/NOTICE.txt).
- **Limits:** this answers question (4) only. No human expert has reviewed this, and it is not a claim to be first.
- **Documentation:** [`REPORT.md`](results/oeis-a167152-explicit-inverse/REPORT.md) and [`REVIEW.md`](results/oeis-a167152-explicit-inverse/REVIEW.md)
- **Reproduction** (single file, see the review):

```bash
LEAN_NUM_THREADS=1 lake env lean Dec26Conjectures/D30X4.lean
```

`Dec26Conjectures/D30X4.lean` SHA-256:

```text
4b74f299a5dd867a1d359357fc4cfd032719a70ef94689f9ea48c6d05879e3d3
```

---

## Packing Connected Pieces Always Leaves a Fixed Fraction Uncovered (`arXiv:2612.40746`, Strengthens the Earlier Result)

- **Background:** the conjecture said every 3-edge-connected graph can be cut into connected pieces of exactly `s` edges, with at most one smaller piece left over. Others first disproved it for very large `s`, and our [earlier result](results/arxiv-2612.40746-partition-counterexamples/REPORT.md) showed that it fails for every `s ≥ 46`.
- **Proved here:** how badly it fails. For every `s ≥ 46` and every large enough number of edges `m`, there is a graph where any choice of non-overlapping `s`-edge pieces misses at least one edge in every 3,312.
- **Companion:** [`D30J1.lean`](results/arxiv-2612.40746-packing-gap/D30J1.lean) (SHA-256 `8295dcdbb8c2293a45ed57918060899e74c3f9e35e7912bd356135c7d7ec3f15`) gives a counterexample for `s = 81` in which every vertex has degree 3. With earlier results, such counterexamples now exist for every `s ≥ 79`. This is a small add-on and is not counted as a separate result.
- **Limits:** we found no published question asking for this bound, so it answers no posed question in full. The number 3,312 is not claimed to be the best possible, and the graphs in the main result need not have degree 3 throughout. No human expert has reviewed this, and it is not a claim to be first.
- **Documentation:** [`REPORT.md`](results/arxiv-2612.40746-packing-gap/REPORT.md) and [`REVIEW.md`](results/arxiv-2612.40746-packing-gap/REVIEW.md)
- **Reproduction** (single file, see the review):

```bash
LEAN_NUM_THREADS=1 lake env lean Dec26Conjectures/D30J1Packing.lean
```

`Dec26Conjectures/D30J1Packing.lean` SHA-256:

```text
19a41cc1b980e3ba30da3ee25c4a71f7d71d2e624654a44cf7455fa5993c1575
```

---

## The All-Rebel Fashion Game with Three Players in Every Part (`arXiv:2612.25267`, Section 4)

- **Question:** in this game everyone picks an action, and a "rebel" wants to match as few neighbours as possible. Goto and Sano list the cases where they have no explicit value for the best result everyone can be guaranteed.
- **Proved here:** an exact rule when the players are split into groups of three, everyone is a rebel, and each player is a neighbour of everyone outside their own group. It covers every number of groups and actions. For example, with 19 actions a limit of eight matching neighbours works for 62 groups and fails for 63.
- **Already known:** Kasugai, Hoogendijk, alvinhhh and others had settled several overlapping families, and an earlier equation already turns every equal-size case into an exact optimisation problem. This result works out the answer explicitly for size three. The report has the full comparison.
- **Limits:** Lean proves the rule for tables that count how many players in each group choose each action. The steps from those tables to individual players, and to the scores used in the paper, are short written arguments outside Lean. No human expert has reviewed this, and it is not a claim to be first.
- **Documentation:** [`REPORT.md`](results/arxiv-2612.25267-fashion-size-three/REPORT.md) and [`REVIEW.md`](results/arxiv-2612.25267-fashion-size-three/REVIEW.md)
- **Reproduction** (single file, see the review):

```bash
LEAN_NUM_THREADS=1 lake env lean Dec26Conjectures/D30X7.lean
```

`Dec26Conjectures/D30X7.lean` SHA-256:

```text
2fa21fbc41ea3c74be8163ae112d516b08def97de8d3dedfd4e180114582b991
```

---

## Acyclic Edge Coloring from Lists: One Bound for Every Maximum Degree

- **Question:** colour the connections of a network so that connections sharing a point differ and every loop uses at least three colours. The conjecture says `Δ + 2` colours are always enough, where `Δ` is the largest number of connections at any point.
- **Proved here:** at most `3.5(Δ − 1)` colours are enough for every finite simple graph with `Δ ≥ 2`. This holds even when every edge has its own list of allowed colours. If one point is removed and the rest is already coloured from its lists, the point can be put back without changing any existing colour.
- **Compared with earlier work:** the best undisputed bound we found for all graphs is `4(Δ − 1)`, by Esperet and Parreau (2013). Later papers print smaller factors (3.74, 3.569 and 3.142), but others have questioned steps in their proofs. If the 3.142 result is right, it beats this one from `Δ = 12`. Recent unreviewed preprints claim much smaller bounds for very large `Δ`. We did not check any of these outside proofs ourselves. The report has the full table.
- **Compared with our own results:** for ordinary colouring, our separate results for `Δ ≤ 4` to `Δ ≤ 8` still use fewer colours. This one adds every larger degree, lists, and keeping the old colours.
- **Limits:** the conjecture remains open. This is not a claim to the best known bound at every degree or for large degrees. No human expert has reviewed this, and it is not a claim to be first.
- **Documentation:** [`REPORT.md`](results/acyclic-edge-coloring-uniform-list-bound/REPORT.md) and [`REVIEW.md`](results/acyclic-edge-coloring-uniform-list-bound/REVIEW.md)
- **Reproduction** (single file, see the review):

```bash
LEAN_NUM_THREADS=1 lake env lean Dec26Conjectures/D30A7List.lean
```

`Dec26Conjectures/D30A7List.lean` SHA-256:

```text
b41a89297ac5fe59b307874d27cc166a971afa3b992d548cd4f61aeb97629be6
```

---

## Connected Edge Partitions from Matched Pairs of Cycles (`arXiv:2612.40746`, Conjecture 1.1)

- **Question:** can every 3-edge-connected graph be cut into connected pieces of exactly `s` edges, with at most one smaller piece left over? This is false in general for large `s`, so the interest is in which graphs do work.
- **Proved here:** a new sufficient condition for graphs in which every vertex has degree 3. It extends our [earlier condition](results/arxiv-2612.40746-cubic-cyclic-connectivity/REPORT.md) by letting cycles be paired up and by accepting many parallel links between two groups in place of a large cut.
- **Why it is more than the earlier one:** for every `s ≥ 8` there are graphs that pass this condition but fail both simpler versions, whichever perfect matching is chosen. That comparison is a written argument with computer tests on examples, and it is not proved in Lean.
- **Limits:** the main orientation tool is already known, and the condition does not settle any size `s` for all cubic graphs. No human expert has reviewed this, and it is not a claim to be first.
- **Documentation:** [`REPORT.md`](results/arxiv-2612.40746-matched-cycle-pairs/REPORT.md) and [`REVIEW.md`](results/arxiv-2612.40746-matched-cycle-pairs/REVIEW.md)
- **Reproduction** (single file, see the review):

```bash
LEAN_NUM_THREADS=1 lake env lean Dec26Conjectures/J5Bundles.lean
```

`Dec26Conjectures/J5Bundles.lean` SHA-256:

```text
a35d46b4ef24ae6cb72ac6dd7426116e4d716792353f5124dcd1838e03dfdb6b
```

---

## Increasing Paths in the Six-Dimensional Cube (`arXiv:2612.43876`, Section 6, Item 2)

- **Question:** number the edges of a cube in `d` dimensions in any order, then look for the longest path whose numbers keep going up without visiting a point twice. `f(Q_d)` is the length that every numbering must allow. Kulamarva asks for the exact values in dimensions 6 and 7.
- **Proved here:** `f(Q₆) = 5`. Every numbering has an increasing path of five edges, and one explicit numbering has none of six.
- **Already known:** the paper itself shows that `f(Q₆)` is 4 or 5, and the numbering used here comes from it. The new part is ruling out 4, with a short counting argument.
- **Dimension 7:** settled separately in [`D30Q7H`](results/arxiv-2612.43876-seven-cube-altitude/REPORT.md).
- **Limits:** a [2026 conference abstract](https://calum-buchanan.github.io/talks/MonotonePaths-abstract.pdf) by Buchanan and coauthors announces results on cubes without giving any values, so their work may overlap with this. No human expert has reviewed this, and it is not a claim to be first.
- **Documentation:** [`REPORT.md`](results/arxiv-2612.43876-six-cube-altitude/REPORT.md) and [`REVIEW.md`](results/arxiv-2612.43876-six-cube-altitude/REVIEW.md)
- **Reproduction** (single file, see the review):

```bash
LEAN_NUM_THREADS=1 lake env lean Dec26Conjectures/D30X6HypercubeSix.lean
```

`Dec26Conjectures/D30X6HypercubeSix.lean` SHA-256:

```text
14ae3d2a5181b4619cd9b6955f9827dda5b8652fe45a2c317f1a597ed1b2eda0
```

---

## The Largest Total of Remainders in Euclid’s Algorithm (Math.SE 2067831)

- **Question:** start with two numbers up to a cap `c`, repeatedly take remainders until reaching zero, and add the remainders up. Is there a way to find the best starting pair without trying everything?
- **Proved here:** yes. With `t = max(1, ⌈√c⌉)`, every best pair has `a ≥ c − 4t` and `|a² − ab − b²| ≤ 80t²`, so only about `√c` candidates need checking. It is still a short search and not a formula.
- **Companion:** [`Row.lean`](results/mathse-2067831-euclid-remainder-sums/Row.lean) (SHA-256 `1bad62ece4f4c4c3a8a9130a8141bcef8b2ce793f68b50eecb89f4e85d148756`) proves that for a fixed first number `n ≥ 1`, every best second number is within 19 of `n/φ`, where `φ` is the golden ratio. This concerns [OEIS A261133](https://oeis.org/A261133) and is not counted as a separate result.
- **Already known:** Robert Leshner [proved](https://github.com/lefttosolve2/open-math-agents/pull/47297) that the best second number divided by `n` tends to `1/φ`. The fixed error of 19 is the new part.
- **Limits:** the post does not say whether negative starting numbers are allowed, and this answer takes them to be zero or more. The number of steps is a written consequence, and Lean proves the region and its width. No human expert has reviewed this, and it is not a claim to be first.
- **Documentation:** [`REPORT.md`](results/mathse-2067831-euclid-remainder-sums/REPORT.md) and [`REVIEW.md`](results/mathse-2067831-euclid-remainder-sums/REVIEW.md)
- **Reproduction** (single file, see the review):

```bash
LEAN_NUM_THREADS=1 lake env lean Dec26Conjectures/D30X13.lean
```

`Dec26Conjectures/D30X13.lean` SHA-256:

```text
e53997d89655cfc095c62ecb47b5ad29b5299f3f65a3c229b21fe803cfcb7fd1
```

---

## Matrices Whose Large Square Submatrices Are All Different (MathOverflow 227246, Written Proof with Partial Lean Check)

- **Question:** take a square grid of 0s and 1s with real rank `n`. How large can it be if all its square submatrices of side at least `n^γ` are different from each other?
- **Answer:** for each fixed `γ ≥ 1`, the largest side is about `2·n^γ`, and the ratio to `2·n^γ` tends to 1 as `n` grows. For `0 < γ < 1` there is no such grid once `n` is large.
- **What Lean checks:** with `k = ⌈n^γ⌉`, the side is always less than `2k`. [`RankStep.lean`](results/mathoverflow-227246-distinct-submatrices/RankStep.lean) (SHA-256 `a1fd168b4a5522964f09e59bd16bf84d0371af10b85bf97ec613df635003f4a8`) checks the steps that make the rank exactly `n`.
- **What Lean does not check:** that grids nearly this large exist. That is a written probability argument in the [report](results/mathoverflow-227246-distinct-submatrices/REPORT.md), checked by independent AI review only. So the full answer is not computer-verified.
- **Already known:** [Cameron-Lyons](https://github.com/lefttosolve2/open-math-agents/issues/346920#issuecomment-8177686822) proved `m ≤ 2k` on 29 December 2026, and earlier work in the same project settled `0 < γ < 1` and ruled out exponential growth. The new parts here are excluding `m = 2k` and the matching construction.
- **Limits:** no exact largest side is given for any particular `n`. No human expert has reviewed this, and it is not a claim to be first.
- **Documentation:** [`REPORT.md`](results/mathoverflow-227246-distinct-submatrices/REPORT.md) and [`REVIEW.md`](results/mathoverflow-227246-distinct-submatrices/REVIEW.md)
- **Reproduction** (single file, see the review):

```bash
LEAN_NUM_THREADS=1 lake env lean Dec26Conjectures/D30X8.lean
```

`Dec26Conjectures/D30X8.lean` SHA-256:

```text
ace95b71717d22c19c299d1043c8872e5db94d052dbf6dc85f54c888fa82722f
```

---

## Trees of Least Remoteness with Three or Four Longer Segments (Jandhyala, Remark 3.5)

- **Question:** build a tree-shaped network from unbranched stretches of given lengths, so that its farthest-out point is as close as possible, on average, to all the others. Does the best tree ever need more than two branching points? The general conjecture said no and was already disproved. Jandhyala asks whether it can still fail when only three, four or five stretches are longer than the shortest one.
- **Answer for three and four:** no. Any tree with three or more branching points can be replaced by a strictly better one with at most two, using the same lengths.
- **Why this is sharp:** [others](https://aixiv.online/abs/2611.02875) had already found failures with five longer stretches, so five is the smallest number where it can go wrong.
- **What Lean checks:** the inequalities that drive the proof, for three in `D30X9.lean` and for four in [`Four.lean`](results/remoteness-three-four-long-segments/Four.lean) (SHA-256 `c1ec00446918f684639bf84fd8c32818957abe709ac928156d681a871fe460fe`).
- **What Lean does not check:** the translation from actual trees to those inequalities and back. That is a written argument in the [report](results/remoteness-three-four-long-segments/REPORT.md). The first version had an error, which the review found and corrected (step 6). The comments in the Lean files come from before that correction, so follow the report. A second AI review found no gap in the corrected argument, and separate exact tests of over 900,000 length lists found no counterexample.
- **Limits:** the full answer is not computer-verified from start to finish. No human expert has reviewed this, and it is not a claim to be first.
- **Documentation:** [`REPORT.md`](results/remoteness-three-four-long-segments/REPORT.md) and [`REVIEW.md`](results/remoteness-three-four-long-segments/REVIEW.md)
- **Reproduction** (single file, see the review):

```bash
LEAN_NUM_THREADS=1 lake env lean Dec26Conjectures/D30X9.lean
```

`Dec26Conjectures/D30X9.lean` SHA-256:

```text
90c8803a6b29ebe15e165b0fc3a44eba29b316ff957df8be8ae236cb697260f8
```

---

## Acyclic Vertex Coloring at Maximum Degree 8 and 9

- **Question:** colour the points of a network so that joined points differ and every loop uses at least three colours. If no point has more than `D` connections, how many colours are always enough?
- **Proved here:** 20 colours are enough for `D = 8` and 25 for `D = 9`, even when every point has its own list of allowed colours. The best published bounds we found are 21 and 26, by Kostochka and Stocker.
- **Companion:** `D30S2Even.lean` covers even `D`. [`D30S2.lean`](results/acyclic-vertex-coloring-degree-8-9/D30S2.lean) (SHA-256 `0ed38be07273a25933caa1306a6bf868e1aaa8e9707e02a971dfdbcf136fb7d4`) covers odd `D`, including the bound of 25.
- **Where it is not an improvement:** published results are already better for `D = 5, 6, 7`. A method from 2020 matches this bound at `D = 23` and beats it from `D = 24`. We claim an improvement only at 8 and 9, because we did not settle what is known between 10 and 22.
- **Limits:** no published question asks for these exact numbers, and 20 and 25 are not claimed to be the smallest possible. The step from the Lean wording of "no two-coloured loop" to the usual one is a short written argument. No human expert has reviewed this, and it is not a claim to be first.
- **Documentation:** [`REPORT.md`](results/acyclic-vertex-coloring-degree-8-9/REPORT.md) and [`REVIEW.md`](results/acyclic-vertex-coloring-degree-8-9/REVIEW.md)
- **Reproduction** (single file, see the review):

```bash
LEAN_NUM_THREADS=1 lake env lean Dec26Conjectures/D30S2Even.lean
```

`Dec26Conjectures/D30S2Even.lean` SHA-256:

```text
e1e76472b4627dc388ca1679bc5c14b69c3506f963d21ae9fa9a799218e1d762
```

---

## The Missing Ten-Bit Words of a Nested Recursion (OEIS A379184)

- **Question:** let `b(1) = 0`, `b(2) = b(3) = 1` and `b(n) = n − b(b(n−2))`, and write down whether each term is odd or even as a string of 1s and 0s. In 2024 Bradley Klee noticed that 256 of the 1,024 possible ten-digit patterns never seem to appear, and asked: "Can anyone prove the 256 missing words at L=10 are never found in unbounded searching?"
- **Proved here:** they never appear, however far you go. The key step is that `b(n+7) − b(n)` is always 0 or 7.
- **Already known:** Klee had identified the pattern of the missing words by experiment. The new part is the proof that they stay missing forever.
- **What Lean checks:** that no word of this kind ever appears, and that there are exactly 256 of them. That the other 768 words do appear is a computer search outside Lean, and all of them turn up within the first 15,366 terms.
- **Limits:** this covers ten-digit patterns in this one sequence. No human expert has reviewed this, and it is not a claim to be first.
- **Documentation:** [`REPORT.md`](results/oeis-a379184-missing-words/REPORT.md) and [`REVIEW.md`](results/oeis-a379184-missing-words/REVIEW.md)
- **Reproduction** (single file, see the review):

```bash
LEAN_NUM_THREADS=1 lake env lean Dec26Conjectures/D30X15Klee.lean
```

`Dec26Conjectures/D30X15Klee.lean` SHA-256:

```text
0d4d01aa4b528f7542bdc2f73e0850de48eb0bfb79b02cb66dc95ae8f34738d0
```

---

## Increasing Paths in the Seven-Dimensional Cube (`arXiv:2612.43876`, Section 6, Item 2)

- **Question:** number the edges of a `d`-dimensional cube in any order, then look for the longest path whose numbers keep going up without visiting a point twice. `f(Q_d)` is the length that every numbering must allow. Kulamarva asks for the exact values in dimensions 6 and 7.
- **Proved here:** `f(Q₇) = 6`. Every numbering of the 448 edges has an increasing path of six edges, and one explicit numbering has none of seven. With [`f(Q₆) = 5`](results/arxiv-2612.43876-six-cube-altitude/REPORT.md), this answers the whole of item 2.
- **How:** counting arguments show that a numbering with no such path would amount to colouring the edges with seven colours, one of each at every point. Those colourings are then ruled out by a short argument and a small finite check. All of it is checked in Lean, with no outside solver.
- **Two files:** [`D30Q7.lean`](Dec26Conjectures/D30Q7.lean) (SHA-256 `55f623b06b5a2ed2d831577ac294aa6795c1202aebbfa0b53b50ffc245df466c`) holds the reduction to colourings, and `D30Q7H.lean` imports it and finishes the proof.
- **Already known:** the upper bound of 6 and its numbering come from the paper. The new part is that six edges are always forced.
- **Limits:** a [2026 conference abstract](https://calum-buchanan.github.io/talks/MonotonePaths-abstract.pdf) by Buchanan and coauthors announces results on cubes without giving any values, so their work may overlap with this. No human expert has reviewed this, and it is not a claim to be first.
- **Documentation:** [`REPORT.md`](results/arxiv-2612.43876-seven-cube-altitude/REPORT.md) and [`REVIEW.md`](results/arxiv-2612.43876-seven-cube-altitude/REVIEW.md)
- **Reproduction** (two files, see the review):

```bash
LEAN_NUM_THREADS=1 lake build Dec26Conjectures.D30Q7H
```

`Dec26Conjectures/D30Q7H.lean` SHA-256:

```text
9ec906b55d449dca2ce9882bf5d9b36661e1ccfdb5d4120e9ce6d49155cc47a4
```

---

## A Fano Plane Counterexample to Jafari's Compensation Conjecture (`arXiv:2609.11358`, Conjecture 7.2)

- **Question:** take a collection of equal-sized sets and every set you can make by joining some of them together. In September 2026 Jafari proposed a step for comparing such collections: whenever the collection is spread over more points than necessary, some two points can be merged so that the loss of large unions is at least matched by a fixed comparison amount (Conjecture 7.2, inequality 7.4).
- **Answer:** no. Take the seven complements of the lines of the Fano plane, the classical arrangement of seven points and seven lines. With `k = 4`, `n = 5` and `N = 7`, every one of the 42 ways to merge two points gives 2 where the conjecture needs at least 4.
- **What Lean checks:** the whole disproof, including the two comparison collections, every union and every merge. Describing the sets as coming from the Fano plane is only an explanation and is not needed for the proof.
- **Limits:** this refutes only the local step in Conjecture 7.2. It says nothing against the paper's main bound, which holds for this example. An earlier public discussion of the conjecture left it open, and no earlier answer was found, but the searches were not exhaustive. No human expert has reviewed this, and it is not a claim to be first.
- **Documentation:** [`REPORT.md`](results/arxiv-2609.11358-jafari-compensation/REPORT.md) and [`REVIEW.md`](results/arxiv-2609.11358-jafari-compensation/REVIEW.md)
- **Reproduction** (single file, a few minutes at most):

```bash
LEAN_NUM_THREADS=1 lake env lean Dec26Conjectures/N1P13.lean
```

`Dec26Conjectures/N1P13.lean` SHA-256:

```text
a2bbaec521d973fe085cb0393bcdb088d9473254a8dffcd10dc41c8280a05008
```

---

## Hardin's Empirical Recurrence for OEIS A200662

- **Question:** count the strings of `0`, `1` and `2` in which every digit is at least the remainder, on division by 3, of the sum of the (up to) three digits before it. In 2011 R. H. Hardin listed a formula giving each count from the previous 27, labelled "Empirical": it fitted the computed values, with no proof given.
- **Proved here:** the formula holds at every length, without end. Also, 27 is the least possible: no shorter formula of this kind (linear, with fixed integer coefficients and no extra constant term) works, even if it only has to hold from some point on.
- **What Lean checks:** all of the recurrence, and the fact that the last coefficient of any such relation of length 27 must be zero. The report explains the short step from that fact to "no shorter formula".
- **Weight:** this is a modest result. It settles a formula someone listed without proof, by standard methods, and it is not a famous open problem. The entry itself did not ask whether 27 is the least possible.
- **Limits:** no earlier proof was found, but the searches were not exhaustive. No human expert has reviewed this, and it is not a claim to be first.
- **Documentation:** [`REPORT.md`](results/oeis-a200662-hardin-recurrence/REPORT.md) and [`REVIEW.md`](results/oeis-a200662-hardin-recurrence/REVIEW.md)
- **Reproduction** (single file, a few minutes at most):

```bash
LEAN_NUM_THREADS=1 lake env lean Dec26Conjectures/N1P5.lean
```

`Dec26Conjectures/N1P5.lean` SHA-256:

```text
54bf49b0400bd8a600ff9c19e9ebe24d93c65e4e2728772e89d71fe2fa12a355
```

---

## A Counterexample to Karttunen's Divisibility Conjecture (OEIS A388277)

- **Question:** for a whole number `n`, add up its divisors, divide by `n`, and write the result as a fraction in lowest terms. OEIS A388277 lists the odd numbers `k` for which, at `n = 2k`, the top of that fraction is no bigger than the number of divisors of `n`. On 30 November 2026 Antti Karttunen conjectured: "All terms are multiples of 3."
- **Answer:** no. `k = 13251004376149173877215157354043875` is odd, leaves remainder 1 on division by 3, and belongs to the list: the top of the fraction is 165,888 and `2k` has 580,608 divisors.
- **What Lean checks:** the whole disproof, including the sum and the count of the divisors of `2k`.
- **Limits:** this may not be the smallest exception. The entry's separate question about A388269 is not settled here. The same conjecture is listed as open in Google DeepMind's [formal-conjectures](https://github.com/google-deepmind/formal-conjectures/issues/13247) project, and no earlier disproof was found, but the searches were not exhaustive. No human expert has reviewed this, and it is not a claim to be first.
- **Documentation:** [`REPORT.md`](results/oeis-a388277-multiples-of-three/REPORT.md) and [`REVIEW.md`](results/oeis-a388277-multiples-of-three/REVIEW.md)
- **Reproduction** (single file, a few minutes at most):

```bash
LEAN_NUM_THREADS=1 lake env lean Dec26Conjectures/N1P4.lean
```

`Dec26Conjectures/N1P4.lean` SHA-256:

```text
9c8f2cfb86623aaa652513d2cafccdfe361bd24890b3ca04a8141c215823c3bd
```

---

## Who Wins the Number Game Zahlenschlacht (`arXiv:2508.00246`, Section 4)

- **Question:** write down `1` to `n`. Two players take turns crossing out one number until two are left. One player wants the sum of those two to be a multiple of `d`, the other wants to prevent it. Rammenstein asks who wins in two cases: (i) the original game with `n` odd, and (ii) the reversed game with `n` even. In both, the player who wants a multiple of `d` makes the last move.
- **Answer:** one inequality decides every case with `n ≥ 4` and `d ≥ 2`. Let `r = ⌊(d−1)/2⌋` and `M = ⌊n/d⌋·r + min(n mod d, r)`, plus 1 if `d ≤ n`, plus 1 if `d` is even and `d ≤ 2n`. The player who wants a multiple of `d` wins exactly when `2M ≤ n + 1`. There is also an exact test for which moves win at every point of the game.
- **Meaning of `M`:** it is the size of the largest group of the starting numbers in which no two add up to a multiple of `d`.
- **What Lean checks:** the formula, the winning moves, and that exactly one player can always force a win.
- **Already known:** the paper settles several families of cases. Google DeepMind's [earlier formalisation](https://github.com/google-deepmind/formal-papers-2025/tree/6ef2753ce1aa0af97ab518e696ca3cd9f6a75421/arxiv/2508.00246) already contains one direction (when the other player wins) and a version for even boards with an extra restriction. The common-element step is a classical lemma of Hajnal. The new part is the opposite direction without restrictions, the exact winning moves and the formula.
- **Limits:** the original game with `n` even is a different case and is not covered here. No earlier complete answer was found, but the searches were not exhaustive. No human expert has reviewed this, and it is not a claim to be first.
- **Documentation:** [`REPORT.md`](results/arxiv-2508.00246-zahlenschlacht-winner/REPORT.md) and [`REVIEW.md`](results/arxiv-2508.00246-zahlenschlacht-winner/REVIEW.md)
- **Reproduction** (single file, a few minutes at most):

```bash
LEAN_NUM_THREADS=1 lake env lean Dec26Conjectures/N1P18.lean
```

`Dec26Conjectures/N1P18.lean` SHA-256:

```text
8fb286854665483aec093f84ed98f21047ef0754ccfddad5e6bc9b980af00fda
```

---

## A Better Bound for Acyclic Edge Colouring from Lists: 3.2 Instead of 3.5

- **Status:** partial progress on an open conjecture, not a solution of it. The conjecture says `Δ + 2` colours are always enough, where `Δ` is the largest number of edges meeting at one point. That is still open.
- **Question:** colour the edges of a network so that edges meeting at a point differ and every closed loop uses at least three colours. How many colours are always enough?
- **Proved here:** `⌊16(Δ − 1)/5⌋` colours, about `3.2(Δ − 1)`, are enough for every finite simple graph with `Δ ≥ 2`. This holds even when every edge has its own list of allowed colours. If one point is removed and the rest is already coloured from its lists, the point can be put back without changing any existing colour.
- **Compared with our earlier entry:** `D30A7List` gave about `3.5(Δ − 1)`. The new bound is never worse, and it is equal only at `Δ = 2, 3, 6, 7`. The proof builds on the same method, with a new way of weighing the choices.
- **Compared with other work:** the best undisputed bound we found for all graphs is `4(Δ − 1)`, by Esperet and Parreau (2013). Papers printing 3.74, 3.569 and 3.142, and calculations near 3.05, have disputed proof steps or rely on them. If the last two hold up, they beat this bound for larger `Δ` when all edges share one set of colours. Recent unreviewed preprints claim much smaller bounds for very large `Δ`. For small `Δ` better bounds are known. We did not check any of these outside proofs ourselves. The report has the full table.
- **What Lean checks:** the bound, the version with lists, the statement about putting a point back, and the comparison with `D30A7List`.
- **Limits:** the searches were not exhaustive. No human expert has reviewed this, and it is not a claim to be first or best.
- **Documentation:** [`REPORT.md`](results/acyclic-list-edge-colouring-16-fifths/REPORT.md) and [`REVIEW.md`](results/acyclic-list-edge-colouring-16-fifths/REVIEW.md)
- **Reproduction** (single file, several minutes):

```bash
LEAN_NUM_THREADS=1 lake env lean Dec26Conjectures/N1P27.lean
```

`Dec26Conjectures/N1P27.lean` SHA-256:

```text
11a75f634cea0bbee80bcc5cd4052c1a994a7a53b49e272011b7bbeebbd5e65b
```

---

## The Most Zeros on a Blackboard (Math.SE 4969636)

- **Question:** write `1` to `n` on a blackboard. In one move, rub out two numbers `a` and `b` and write their sum and twice their difference instead. What is the largest number of zeros you can have on the board after finitely many moves? Asked on Mathematics Stack Exchange in September 2024.
- **Answer:** none for `n = 0` or `1`. For `n ≥ 2` it is `n − 1` when `n` leaves remainder 0 or 3 on division by 4, and `n − 2` otherwise. For example, `1` to `7` can be turned into six zeros and one 64, where the discussion had found five zeros.
- **How:** the board's total never goes down and never changes between odd and even, which gives the upper limit. The construction pairs up numbers around a power of two, which leaves smaller copies of the same puzzle.
- **What Lean checks:** the whole answer for every `n`, both that the number can be reached and that nothing better is possible.
- **Already known:** the case `n = 6` and the odd/even argument are in the published solution of a [German Mathematics Olympiad problem](https://www.fvstein.de/fileadmin/redaktion/Lernen/Mathematisch-naturwissenschaftlich/Mathematik/0_Dateien/MO641_Loesungen_und_Aufgaben_5-12.pdf#page=54). The new part is the construction for every `n`.
- **Limits:** no earlier general solution was found, but the searches were not exhaustive. No human expert has reviewed this, and it is not a claim to be first.
- **Documentation:** [`REPORT.md`](results/mathse-4969636-blackboard-zeros/REPORT.md) and [`REVIEW.md`](results/mathse-4969636-blackboard-zeros/REVIEW.md)
- **Reproduction** (single file, a few minutes at most):

```bash
LEAN_NUM_THREADS=1 lake env lean Dec26Conjectures/N1P2.lean
```

`Dec26Conjectures/N1P2.lean` SHA-256:

```text
d509afcbca71da908f51192bc5302b21e4da16f8db63fe7c687f97e82e323592
```

---

## A Subset with Four Different Subindices (`arXiv:2604.08724`, Problem III(c))

- **Question:** take a set `A` inside a group. Look at the sets `B` for which every product `ab` is different, and which cannot be made any bigger. The smallest and largest sizes of such a `B` are two of the "subindices" of `A`, and multiplying on the other side gives two more. Hooshmand asks for examples, in finite and in infinite groups, where all four numbers are different.
- **Answer:** both kinds exist. In the group `C₁₆ ⋊ C₂` of order 32, where the second factor acts by multiplication by 9, the six-element set `{0, 5, 6, 20, 30, 31}` (writing the pair `(i, e)` as `i + 16e`) has the numbers 2 and 5 on one side and 3 and 4 on the other. Combining that group with the integers gives an infinite example with the same four numbers.
- **What Lean checks:** everything in the answer, including that the group is a group, that the four sizes occur, and that no such `B` is smaller or larger than that, even among infinite sets in the infinite example.
- **Already known:** an earlier paper by Hooshmand and Yousefian Arani reports finding no example in groups of order up to 27. We did not repeat that search. Going from the finite example to the infinite one is an easy step.
- **Limits:** this does not show that 32 is the smallest possible order, and it does not describe all examples. No earlier example was found, but the searches were not exhaustive. No human expert has reviewed this, and it is not a claim to be first.
- **Documentation:** [`REPORT.md`](results/arxiv-2604.08724-four-distinct-subindices/REPORT.md) and [`REVIEW.md`](results/arxiv-2604.08724-four-distinct-subindices/REVIEW.md)
- **Reproduction** (single file, a few minutes at most):

```bash
LEAN_NUM_THREADS=1 lake env lean Dec26Conjectures/N1P19.lean
```

`Dec26Conjectures/N1P19.lean` SHA-256:

```text
6ab0ecc373c732cd451c257190540a8e1127d542c3b6ea63711a54554bb45bf3
```

---

## Tree Bricks Are Not Always a Regular Language (`arXiv:2609.22406`, Question 6.1)

- **Question:** some building blocks of an algebra can be drawn as trees. A "brick" is one whose only symmetries, in a broad algebraic sense, are multiplications by a number. Sengupta showed how to write these trees as input for a finite tree automaton, a simple machine with a fixed amount of memory. Question 6.1 asks: can such a machine always pick out exactly the bricks, for every finite-dimensional zero-relation algebra?
- **Answer:** no. It already fails for one small algebra, given by two points with three arrows from the first to the second and no relations, over any field.
- **How:** join two zigzag chains by one arrow. The result is a brick exactly when the first chain is longer than the second. A machine with fixed memory cannot compare two lengths that are free to grow, so it must get some tree wrong.
- **What Lean checks:** the trees are valid inputs, the brick test on their matrices is exactly this length comparison, and every finite automaton gives a wrong answer on some valid tree.
- **Outside Lean:** the short dictionary between the paper's wording and the matrices and symbols used in the proof. It is written out in the report and is elementary, but only AI has reviewed it.
- **Limits:** this gives one algebra where the answer is no. It does not say for which algebras the answer is yes. No earlier answer was found, but the searches were not exhaustive. No human expert has reviewed this, and it is not a claim to be first.
- **Documentation:** [`REPORT.md`](results/arxiv-2609.22406-tree-bricks-not-regular/REPORT.md) and [`REVIEW.md`](results/arxiv-2609.22406-tree-bricks-not-regular/REVIEW.md)
- **Reproduction** (single file, a few minutes at most):

```bash
LEAN_NUM_THREADS=1 lake env lean Dec26Conjectures/N1P20.lean
```

`Dec26Conjectures/N1P20.lean` SHA-256:

```text
7218d75e08968a7e1056fbf110f894fd1e6312b9d853fd4c4f63dfdfa6f36927
```

---

## Number Grids with No Sums in Any Row or Column (Math.SE 5154655, Update)

- **Question:** put the numbers `1` to `n²` into an `n` by `n` grid. Can it be done so that no row and no column contains three different numbers with `a + b = c`? This is the Update to a Mathematics Stack Exchange question of November 2026, asked there as "a stepping stone to the full problem".
- **Answer:** yes, for every `n`.
- **Still open:** the original question forbids such triples along every straight line through the grid, slanted ones included. That is not answered here. Our grid for `n = 3`, for example, has `7 + 1 = 8` on a diagonal.
- **How:** for `n` from 64 up, start with the numbers in order and make a few swaps, chosen by the binary digits of the row and column numbers. For `n` from 1 to 63 the file contains a grid for each size.
- **What Lean checks:** the whole answer, including all 63 small grids. A number and its double may share a line, because the question asks only about three different numbers.
- **Already known:** the asker reports computer searches up to `n = 31`, and a related puzzle answer handles `n = 22`.
- **Limits:** no earlier general solution was found, but the searches were not exhaustive. No human expert has reviewed this, and it is not a claim to be first.
- **Documentation:** [`REPORT.md`](results/mathse-5154655-grid-without-sums/REPORT.md) and [`REVIEW.md`](results/mathse-5154655-grid-without-sums/REVIEW.md)
- **Reproduction** (single file, several minutes at most):

```bash
LEAN_NUM_THREADS=1 lake env lean Dec26Conjectures/N1P24.lean
```

`Dec26Conjectures/N1P24.lean` SHA-256:

```text
ebef3ea17fbf5f8f721fd5dde712c0c16cdbe9bfd04a6c83ea75908b9c240104
```
