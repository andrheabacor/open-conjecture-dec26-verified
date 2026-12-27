# LinkStones on the ordinary 8×8 board · Independent review

**VERIFIED — the first player can force a win by opening at (1,1), counting from zero.**

Reviewed 27 December 2026 NZDT. The verdict concerns the outcome from the empty board under §2 of arXiv:2612.31793v1. It does not claim a strong solution of all positions, uniqueness of the opening, a general square-board theorem or definite world priority.

| Gate | Result | Decisive evidence |
|---|---|---|
| 1 · Lean kernel | Pass | Clean direct check, standard axioms only and successful module replay |
| 2 · Fidelity | Pass | Same legal moves and terminal player, explicit reduction to the literal board |
| 3 · Independent check | Pass | All 15 first replies, 3,976 entries, 20,265,192 moves and 1,196 complete wins |
| 4 · Prior art | Pass within stated search | No earlier public solution found. The 2025 Japanese conference paper also leaves it open. The thesis was unavailable. |

**Resource incident.** Before checking the proof I invoked `leanchecker --help` to inspect its syntax. In this toolchain that flag does not display help. With no module argument the process began broad replay, exceeded the four-thread and 4 GB request and peaked at 10,181,177,344 resident bytes. I stopped that process. It provided no proof evidence. This was a breach of the execution constraint and is separate from the mathematical verdict. No concurrent Lean checks of this file were launched.

## Gate 1 · Kernel and trust boundary

**Pass.** The read-only proof has 9,940,676 bytes and 9,218 lines. Its SHA-256 was unchanged from the initial check. The original report and output were read only. No project build was run. The work here consists of temporary audit scripts and evidence, with no repository initialisation or publication.

| Input | SHA-256 |
|---|---|
| C7LinkStones.lean | 44d0fb5ecc04760dbe301ccfdc171d341f0d7c289574de2241e33885a72b7eab |
| REPORT.md | e95063ee9c7bbb2f274e9c6aa6467b111283e9bf9ff376f764eee6f3ccbae56c |
| lean_check_output.txt | 95823f7d5ccd05aa0f2388b456e6b0c71a3c4db1278f6226c9108776a0d9f1a2 |

Toolchain and requested command, run from `<repo-root>`

~~~text
Lean (version 4.37.0-rc1, x86_64-w64-windows-gnu, commit 0b77e12952ad39077d80d8bd6b66d601f225c321, Release)
cmd /c "lake env lean Dec26Conjectures\C7LinkStones.lean 2>&1"
~~~

The successful direct check's combined output matched the supplied log **byte for byte**. No diagnostics were suppressed. Its eight lines follow.

~~~text
'C7LinkStones.paper_theorem1_upto_8' depends on axioms: [propext, Classical.choice, Quot.sound]
'C7LinkStones.win_4x4' depends on axioms: [propext, Classical.choice, Quot.sound]
'C7LinkStones.win_7x7' depends on axioms: [propext, Classical.choice, Quot.sound]
'C7LinkStones.stuck_iff_full' depends on axioms: [propext, Classical.choice, Quot.sound]
'C7LinkStones.opening_8x8' depends on axioms: [propext, Classical.choice, Quot.sound]
'C7LinkStones.first_player_wins_8x8' depends on axioms: [propext, Classical.choice, Quot.sound]
'C7LinkStones.main' depends on axioms: [propext, Classical.choice, Quot.sound]
'C7LinkStones.first_player_reply_set_8x8' depends on axioms: [propext, Classical.choice, Quot.sound]
~~~

I then produced a fresh object from the same unmodified source under the review directory, imported it for the extended axiom check and ran the installed checker explicitly on the one module. The object-producing check printed the same eight lines. The resulting 22,905,880-byte object had SHA-256 cc4cc19d0f5168bf20dca4a6cc72d18d44543e075854f705423dbdc69f9212c4. Module replay checks declarations against imported dependencies using Lean's own kernel. It does not independently rebuild Mathlib or use a different kernel. The local object directory was added to `LEAN_PATH` for the import and replay.

Exact commands and timing lines from the successful runs follow. The timestamp preceding each command is the start time. Resident sums are bytes sampled across the Windows job about every 40 ms. Windows commit accounting differs from physical resident RAM. The monitor used a three-CPU affinity mask, two Lean worker threads, working-set trimming and an aggregate resident cutoff. The measured peaks are samples, not a proof of instantaneous bounds. A preliminary attempt to cap *commit* failed on a Mathlib import before proof checking, and Windows rejected a hard working-set privilege request. The successful runs used the resident monitor.

~~~text
2026-12-27T13:42:26.933762+13:00 cmd /c "lake env lean Dec26Conjectures\C7LinkStones.lean 2>&1"
exit 0 seconds 635.31 peak_job_commit 12217450496 sampled_peak_sum_rss 3591147520
2026-12-27T13:53:03.034062+13:00 lake env lean -o work\review-c7\Dec26Conjectures\C7LinkStones.olean Dec26Conjectures\C7LinkStones.lean
exit 0 seconds 437.22 peak_job_commit 12292333568 sampled_peak_sum_rss 3570921472
2026-12-27T14:00:20.573838+13:00 lake env lean work\review-c7\extra.lean
exit 0 seconds 17.28 peak_job_commit 9780879360 sampled_peak_sum_rss 2083074048
2026-12-27T14:00:38.028923+13:00 lake env leanchecker -v Dec26Conjectures.C7LinkStones
exit 0 seconds 425.91 peak_job_commit 10121228288 sampled_peak_sum_rss 1896935424
~~~

Preliminary allocation error, reproduced verbatim from that failed attempt.

~~~text
Dec26Conjectures\C7LinkStones.lean:1:0: error: failed to allocate 1756168 bytes for file '.lake/packages/mathlib/.lake/build/lib/lean/Mathlib\Tactic\Linarith\Frontend.olean.private'
~~~

Targeted replay output.

~~~text
replaying Dec26Conjectures.C7LinkStones
~~~

I scanned the complete UTF-8 source, including comments and all large numeric literals. Each prohibited token was absent except the single word `partial` in the documentation comment on line 531 about partial information. There is no partial definition. `#print axioms` uses the plural command name. There were no Unicode format-control characters. The only option, `maxRecDepth 100000` at line 14, raises a recursion bound. No linter or soundness option was disabled. The sole import is Mathlib. The reducible helper `force` is proved equal to ordinary application. No native evaluation, custom axiom or trust override is used.

The additional file `extra.lean` issued 58 fully qualified `#print axioms` commands. Of these, 57 listed all three standard axioms and the table check T8x8_0_ok listed only propext and Classical.choice. Appendix A gives the complete output, including the intermediate checker, all size-specific outcome and opening theorems, both smaller squares absent from the original printout, and the final theorems.

## Gate 2 · Statement and bridge audit

**Pass.** The source is [Oginuma and Shinoda, arXiv:2612.31793v1](https://arxiv.org/pdf/2612.31793v1#page=2), §2, followed by §3 and the conclusion on p. 12. The unversioned [history](https://arxiv.org/abs/2612.31793) shows only v1, Sat, 19 Dec 2026 00:33:51 UTC. The downloaded [e-print](https://arxiv.org/e-print/2612.31793v1) and PDF match the two local files byte for byte. The archived TeX member matches the expanded local TeX. I inspected the live PDF text and the local TeX, including the two illustrated move counts, Theorems 1 and 4, the circular-board distinction, and the open question.

| Material | SHA-256 |
|---|---|
| v1 PDF | `87b0ce5f1f71cc44f8bd6b31f287e15bd11f4b2cf2c9c65c1f850b01da14a301` |
| e-print | `3a26ac36cde00b7b91027b0b52c09c5364a0d039eeca6a20f2c07b06e3c5c305` |

The authors ask about the **outcome**. They do not propose this opening or these proof lemmas. I matched each rule clause to the formal statement, then checked the new mathematical implications on their own terms. Line numbers below refer to the exact reviewed source.

| Paper clause | Lean meaning and check |
|---|---|
| Ordinary rectangle, §2 | `Cell h w` (23) is a pair of finite coordinates. `Adj` (26–30) keeps one coordinate equal and changes the other by exactly one, in either direction. Addition is on natural values. This is equivalent to Manhattan distance one. In particular (0,7) and (1,0) are not neighbours. Circular and toroidal variants in §3 are separate. |
| First move, §2 item 1 | In `Move` (39–41), equality to the empty set forces the singleton branch with any cell. The alternative requires a nonempty old position. No pass or multiple opening. |
| Subsequent moves, item 2 | `frontier S` (33–34) filters every cell for emptiness and a witness in the old S. Any nonempty subset X is allowed, including the whole frontier. The successor equals the union, with no removals or extra cells. Newly placed stones cannot support each other. This agrees with the authors' black/white legality test. The colours record order within a turn, with no player-specific ownership. |
| Terminal and player, item 3 | `Move.ssubset`, `Move.card_lt` (43–54) force strict progress. `Wins`, `wins_iff` (58–66) say there exists a move leaving the **next** player without a winning strategy. Recursion decreases the count of empty squares. `FirstPlayerWins` (69) starts on the empty set. `stuck_iff_full` (75–120) uses positive dimensions, gives the empty board a move, and propagates membership by rows and columns on a stuck nonempty board. Full boards cannot strictly grow. Thus last mover wins and no draw is possible. |
| Theorem 1 | Lines 1018–1408 check 1 ≤ N ≤ 8. Odd N, N modulo 3 unequal to 1, and all N are exactly the three first-player conditions. The equivalences include the losing cases. The proof has a finite upper bound. The paper's theorem is general. |
| New square claims | `win_4x4` through `win_7x7` use singleton openings (0,0), (0,0), (0,0), (1,1). Lines 9185–9207 use (1,1) on 8×8. In one-based coordinates it is (2,2). `opening_8x8` negates Wins **after** that move. `first_player_wins_8x8` and `main` assert the unconditional empty-board win. `first_player_reply_set_8x8` witnesses P by all sets with ¬Wins. For each S in P and each legal successor, a winning successor must have a move back into P. It neither assumes the opponent follows a script nor asserts the table literally lists all of P. |

### Proof chain checked for missing cases

1. **Literal options (127–158).** `Adj.symm` reverses the unit step. `mem_frontier` expands both conjuncts and `frontier_mono` retains the old neighbour while requiring the cell to remain empty. `wins_of_move`, `move_of_wins` and `not_wins_of` introduce, extract and universally exclude winning moves from nonempty positions. The singleton opening branch is handled separately.
2. **Isolation and sums (160–293).** `wins_of_isolated` takes b alone if this loses for the next player. Otherwise it takes b together with a winning choice from the hypothetical later position. Every square supported by b was already available, by the no-unreached-neighbour hypothesis. This is a legal single turn. `sum_not_wins` projects arbitrary X onto each complement, skips untouched parts, replies in every touched part, proves their union nonempty, and checks cross-edges were already available. The updated intersection is exactly the combined position. Induction strictly reduces empties. Only the losing-summands direction of selective sum is used, proved here without assuming Theorem 4.
3. **Index and masks (302–439, 1003–1014).** `IsBoard` requires both bounds and every bit with column below 8. `isBoard_of` checks the finite window and rules out higher rows using F < 2⁶⁴. The mask for 8×8 is 18446744073709551615. `bit` uses 8r+c, injective for c < 8. `bit_or`, `bit_and`, `bit_dif`, `bit_zero`, `bit_F`, `on_board` transfer set operations. XOR with the intersection removes exactly shared bits. `maskH` and `maskA` exclude horizontal spill including the possible test at bit 64. `bit_nb` proves **both** directions via the four shifts, clamping input and output to F. `exists_bit` decodes a nonzero on-board intersection by quotient and remainder.
4. **Representation (441–529).** For W let C(W) be W together with its neighbours, and O(W) the complement. `occ` and `mem_occ` give O(W). `FP` requires every external boundary cell to have an occupied neighbour. `Good` is conditional on nonempty occupancy **and** FP. `frontier_occ` proves the exact frontier with FP. `good_term` handles independent W, including the empty W. A move exposes an isolated neighbour in W. `good_sum` uses disjoint closed neighbourhoods, transfers FP and nonemptiness to the parts, derives the cross-edge condition and invokes the proven sum lemma. No assumption that every possible board is representable is required.
5. **Exhaustive branches (531–594).** `Node` universally quantifies nonempty legal X containing i and avoiding e. `node_split` partitions by one indexed cell, with uniqueness proved from width. `node_prune` either excludes the entire frontier or finds an available, unconsumed cell with no neighbour left unreached. The forced-in set alone suffices for newly reached cells. Adding more squares cannot invalidate that witness. In the exclusion case nonemptiness rules out the last candidate.
6. **Real responses (595–648).** In `node_resp`, Q ⊆ W preserves the old stones. Required exclusions prevent X from entering C(Q). Every newly filled interior square has a neighbour in i ⊆ X, and any remaining old frontier cell stays available. An on-board witness ensures O(Q) strictly extends O(W) ∪ X, so the reply is nonempty. The new boundary condition supplies FP. The reply is precisely the difference to O(Q), taken simultaneously from the post-X frontier. Strictly fewer empty cells justify the loss lookup.
7. **Boolean checker (653–788).** `force_eq` reduces `force` to ordinary application. `BT.mem_sound` requires only that a successful Boolean lookup gives real membership. A bad ordering cannot invent a key. `entry` starts the `Stk` with no forced or forbidden squares. `run_cons` unfolds the token interpreter. `ok`, `cond_ff` and `ok_node` require the entry and both children. `isZ_dif`, `isZ_and`, `not_isZ` turn bit tests into inclusion, disjointness or a nonzero witness.
8. **Boolean-to-semantic transfer (789–875).** `pruneOK_sound` supplies exactly the alternatives of `node_prune`. `Sm` permits `Good` only after a strict decrease. `occ_lor_card` bounds each component's empty count by that of the union. `pieceOK_sound` obtains an independent piece or a real table member, checks disjoint closed neighbourhoods, and preserves the accumulated neighbour equality. `respOK_sound` translates all five tests into the five hypotheses of `node_resp`, including an on-board nonempty witness and FP for the target.
9. **No self-certifying loop (876–959).** `Stk.Holds` conjoins all pending nodes. `run_sound` inducts on fuel. Zero fuel fails. A nonempty stack must split into both children, prune soundly, finish a checked response, or continue a checked accumulation. Tokens other than 0, 1 and 2 are continuation tokens in the definition. Actual streams used only 0–3. `ok_mem` retrieves a checked entry. `table_sound` separately inducts on remaining empty cells. The zero case has no moves, and only strictly smaller component positions can use the induction hypothesis. Zero i and e at the root leave **every** legal opponent X in scope.
10. **Instantiation (961–1001, 1018–9218).** `opening_wins` checks actual membership, exact singleton equality and FP. `second_wins` checks every possible first cell, using either isolation or a nonempty legal table reply. `first_wins_of_opening` supplies the empty-board move. The 8×8 data start at line 2308. The 829 table proofs from 7113 onward consist of 415 directly kernel-decided subtrees and 414 joins with a kernel-decided entry and both child proofs. `T8x8_0_ok` checks the same root for data and lookup. The opening mask 18446744073709418749 decodes to O(W) = {bit 9}. The four options are bits 1, 8, 10, 17. These premises are discharged, not quantified assumptions of the final result.

I found no rule weakening, missing legal branch, role reversal, wraparound or unproved mathematical premise. The proof establishes one winning opening. The report's classifications of other opening orbits, solver timings and general rectangular computations are outside that theorem.

## Gate 3 · Independent reconstruction and play

**Pass.** I wrote `audit_linkstones.py` here using Python 3.10.6 and the standard library. No original solver, generator, script, or external certificate was run or imported. The witness data came from the Lean source itself. The graph is generated by comparing all coordinate pairs for Manhattan distance one. A second legality test checks each new stone against four offsets in the old coordinate set. In particular, it never lets one new stone justify another.

### Controls

- Full recursion over the literal game graph, memoising occupied sets, checked 28 boards. These are 1×1–14, 2×1–8, 3×1–5 and 4×4. It counted 26,034 states and 1,211,260 legal transitions summed across boards, including empty starts. All outcomes agreed. Winning opening counts on squares of side 1, 2, 3 and 4 were respectively 1, 4, 5 and 16.
- Literal minimax with early exit on the first losing successor checked 3×6, 3×7 and 3×8 as well. Each was a first-player win. Thus all 24 of the paper's strip instances instantiated by Lean and six further strips were covered, plus 4×4. Across the 31 boards the two literal passes visited 217,082 states and examined 7,431,609 moves, counting each board separately. This finite test says nothing beyond the tested bounds.
- `small_tables.py` independently read all 29 concrete board masks, all 22 winning singleton witnesses and the seven losing-board response arrays. It checked every opening in the latter, the table proof statement shapes and all smaller-board certificate intervals, including 5×5 through 7×7. It counted 4,758 keys and 899 table check theorems across all sizes. The smaller certificates are a separate check from literal brute force.

### Table and replies

I followed named subtrees starting at `T8x8_0`, consumed all references, checked strict in-order sorting and obtained 3,976 distinct keys. Every key produced nonempty O(W), actual unreached set W, and no isolated available cell. Hence the two guards of `Good` are genuinely satisfied here. The stream parser reads low nibbles, interprets inclusion before exclusion, tracks both branches, validates component separation and strict progress, and checks the fuel. It rejects an unknown opcode or a repeated decision along a path.

| Type of leaf | Leaves | Nonempty opponent moves |
|---|---:|---:|
| Isolation | 285,202 | 19,807,983 |
| Concrete reply | 245,804 | 457,209 |
| Empty choice only | 3,976 | 0 |
| Total | 534,982 | 20,265,192 |

The first check used literal lower and upper endpoints of the possible move sets. An isolated frontier witness at the smallest endpoint that survives the largest stays isolated throughout. For an explicit reply, the target strictly contains even the largest successor, and all missing cells are already playable from the smallest successor. Intersecting the component occupancies yields this target. Each component is independent or present in the table and has fewer empty cells. The endpoints cover all 20,265,192 legal moves, counted **per table entry**, including positions that may be unreachable in an actual game. `enumerate_replies.py` then expanded the intervals explicitly. It marked each subset once and independently checked the actual move's isolated witness or the exact difference to the target. There were no gaps or duplicates.

**Accounting note.** The 8×8 heading counts 1,255,632 steps, the report counts 1,235,752 decoded operations, and the stored sum of fuel is 1,239,728. The arithmetic reconciles across all 29 headings. The headings equal the sum of fuel plus four per entry. Fuel equals decoded operations plus one per entry. The additional five counts per entry do not correspond to extra decision tokens.

**Opening.** From (1,1), call (0,1), (1,0), (1,2), (2,1) north, west, east, south. For east only, answer with south and (2,2). For south only, answer with east and (2,2). For east plus south, answer with (2,2). These all give the sum of components 18446744073607901432 and 1. Every one of the other 12 moves includes north or west, which exposes (0,0) as an isolated available cell. Neither of its neighbours is then unreached. This is a proven win, **not** a stored concrete move. Merely taking (0,0) without further analysis is not guaranteed by the lemma.

### Playing through isolation

I supplied the missing concrete continuations for the tests. The independent helper `tail.c` uses the Python graph, explores the different sets D of previously unreached cells newly exposed by a choice, and memoises the outcome. It discards choices that expose a cell with no remaining unreached neighbour. To leave a losing position all old frontier cells that would become isolated must be taken, so D determines the only candidate. Splitting by overlap of closed neighbourhoods uses the same mathematical selective-sum property. This is an additional computational test, not an additional assumption in Lean.

For game generation the helper can use previously validated losing keys. It stores the extra moves in `continuations.json` for a fully reproducible Python-only replay. For a separate check `crosscheck.py` ran the helper with **no table seeds**, evaluated the opening before reading any Lean data, then classified every table key as losing. It also compared 500 late positions and the chosen winning replies against literal minimax. The unseeded test shares the mathematical reductions, so it is independent of the data but does not replace the literal controls.

| Opponent | Completed games | First-player wins |
|---|---:|---:|
| Each opening reply once, then avoid isolation | 15 | 15 |
| Uniform over all nonempty legal subsets | 1,000 | 1,000 |
| Random single-cell moves | 60 | 60 |
| Take all available cells | 1 | 1 |
| Avoid isolation and restrict the reply frontier | 60 | 60 |
| Avoid isolation and delay progress | 60 | 60 |
| Total | 1,196 | 1,196 |

The last two policies prioritise any immediate win and consider all choices on frontiers of at most eight cells, otherwise all singletons, the entire frontier and 96 sampled moves before deduplication. These are heuristic adversaries. Seed 261231793 produced 21,898 plies, including 3,159 table/component replies and 7,192 supplemental replies after isolation, besides the openings and the opponent's moves. All 1,196 games ended on a full board, none stopped at a strategic shortcut, and the longest lasted 43 plies. The sampled games support the implementation. The universal conclusion comes from the proof.

### Reproduction in work/review-c7

`python audit_linkstones.py` reads the saved supplemental moves and checks all moves afresh. `python enumerate_replies.py` and `python small_tables.py` are also standard-library-only. The optional commands below rebuild the independent continuation helper in this directory and regenerate the extra moves. They use the installed Lean toolchain's compiler binaries. Run one at a time.

```powershell
$bin="$HOME\.elan\toolchains\leanprover--lean4---v4.37.0-rc1\bin"
& "$bin\clang.exe" --target=x86_64-pc-windows-msvc -O3 -ffreestanding -fno-stack-protector -c tail.c -o tail.obj
& "$bin\lld.exe" -flavor link /nodefaultlib /dll /noentry /out:tail.dll tail.obj
python audit_linkstones.py --generate
python crosscheck.py
```

The working directory retains the harnesses, replay data and local logs. Only the three requested documents belong in the promotion directory.

## Gate 4 · Public prior art · 27 December 2026 NZDT

**Pass for a dated search.** I found no earlier public solution of the **ordinary initially empty 8×8** game. This is a negative search result. It cannot establish priority over private, unindexed, removed or differently named work.

### GitHub, without owner or repository restrictions

I ran `gh api 'search/<kind>?q=%22<term>%22&per_page=100&page=1'` for all twelve combinations. Totals below are page-one API counts, including noisy surname matches and any nonpublic results visible to the signed-in account. I excluded private records from the public evidence. Pages sometimes changed while querying. The URL ledger records the total and retained count on each successful page.

| Quoted term | Code | Repositories | Issues and PRs |
|---|---:|---:|---:|
| 2612.31793 | 18 | 0 | 0 |
| LinkStones | 281 initially, 289 on repeat | 2 | 3 |
| Oginuma | 441 initially, 515 during paging | 2 | 0 |
| Shinoda | 41,536 | 107 | 5,004 |

The first LinkStones sweep retained 289 distinct public code URLs across 186 repositories over three pages. I also repeated the search with text-match snippets. The ID sweep retained 13 public files. The unrestricted Shinoda sweep reached 1,000 code rows (952 distinct URLs), 1,000 distinct issue/PR URLs and all 107 repository hits. No game or identifier match surfaced in their paths or titles. Combined queries included both author surnames together, each surname with the game, and 8x8, 8×8 and board variants. A supplemental `is:public` **code** query returned zero even for LinkStones, contrary to the unrestricted positive control. I discarded those zeroes as unreliable. The unrestricted queries are the ones used for the conclusions. One GitHub rate-limit response and a connection reset were retried successfully. Surname-only searches have many unrelated results, and GitHub exposes at most 1,000 hits per query. I screened paths, titles and relevant snippets, then read plausible primary material. This is not a claim to have read every file matching a surname.

- [Matthew-Eucaristo/math-problems, question 35](https://github.com/Matthew-Eucaristo/math-problems/blob/7e857715ddeccc1ab2c9dd26cc60c40eb8c38d8a/docs/questions.json#L1268-L1278) lists the exact empty 8×8 question as **Open**. The related results concern split graphs, block graphs and Grundy values. The board entry suggests a strategy-certificate approach but supplies no outcome. This is relevant methodological overlap.
- [blakestone-x/math](https://github.com/blakestone-x/math/tree/145dced82e48a3e38469c57db139a10f4507e29a/LinkStones/strong-modular-split-block-1739) treats modular substitution, split and block graphs. The manuscript and review PDF explicitly separate the open 8×8 question. I checked the papers and accompanying checker files. The repository-wide recursive tree was truncated, so I used the indexed paths and direct file downloads as well.
- [Infinilux/xiaoti-kuangzuo](https://github.com/Infinilux/xiaoti-kuangzuo/blob/52500b0684671db5846c80de430eddbc638ecc9c/adjacent-math/linkstones/paper/BlockAndCactusGraphs.md) covers block and cactus graphs. It expressly excludes the ordinary board. Overlapping cycles of a square grid are outside those special cases.
- [tapir442/Combinatorial_Game_Theory](https://github.com/tapir442/Combinatorial_Game_Theory/commit/c480cd159481837ba601063458505b8bfda7835b) surfaced via a global commit search. Its literature log summarises the paper. [pragyaangaur/paperlane](https://github.com/pragyaangaur/paperlane/blob/8c57b4bb6889ab3fa5bbec62aedbbe455ccdbe80/data/days/2026-12-22.json) contains the arXiv identifier in a feed. Neither yields an 8×8 solution.
- The two repository-name results were a CraftBukkit utility and a link-profile site. The three issue/PR hits were Myst and a Go rendering setting. Other apparent matches included Advent of Code, dictionaries, variable names, a font and gemstone photos. Both-surname matches in other mathematical repositories were checked for a LinkStones connection and did not supply a result.

### Primary literature, Japanese sources and registries

- The [2025 Japanese GPW paper](https://ipsj.ixsq.nii.ac.jp/record/2005502/files/IPSJ-GPWS2025006.pdf) is particularly informative. On printed p. 39, §3, the authors say they have no conclusion yet for 8×8. On p. 45, §7, they reiterate that the intended board still lacks a weak solution. I read these passages directly. PDF SHA-256 `1ac754229d5f68721064f6e85135d535c78812f788813757fff3f652ecccdf86`.
- The Japanese bibliography identifies Oginuma's January 2025 master's thesis, *石を用いた組合せゲームの勝敗判定条件について*, cited for the narrow-board theorem. I searched the exact title, the author and game in Japanese, CiNii and the Nara Women's University repository. CiNii's API returned zero exact-title matches, four author results and one game match, the conference paper. The university's API returned zero title and author hits and 13 unrelated keyword hits. The 2024 Hiroshima seminar abstract and Shinoda's publication list gave no 8×8 result. **I could not obtain the thesis full text.** The later publications of both authors explicitly leaving 8×8 open are strong indirect evidence. I cannot independently exclude an unpublished thesis result.
- The arXiv title/keyword search identified only the source paper. [OpenAlex W7253928208](https://openalex.org/W7253928208) reported zero citations and the reverse-citation query returned zero. I inspected the ten related titles and the five works returned for Oginuma's author ID. None provided an earlier solution. DataCite returned only the source, Crossref title search returned zero, and both Zenodo searches returned zero. Semantic Scholar returned 429, so I drew no inference from it.
- [PALOMAR](https://palomar-registry.org/) global results API revision 4680 listed 4,677 results across 3,496 projects. Each of LinkStones, Link Stones, the arXiv ID and both individual surnames returned zero entries. The recent 200 and 865 math.CO archive entries dated 18–25 December, through the last available date, provided no match either.
- [Left to Solve](https://lefttosolve.com/) yielded zero game or surname results. The identifier produced 148 broad matches. I inspected the complete returned set for exact identifiers and the game name, with no match. I also searched its 94,636-record solved export, including pending classifications, with no match.
- English and Japanese web searches found the source, mirrors, conference references and presentations. I found no public 8×8 determination among them. Index lag matters here, since v1 was posted only eight days before this review.

## Appendix A · Extended axiom output

~~~text
'C7LinkStones.stuck_iff_full' depends on axioms: [propext, Classical.choice, Quot.sound]
'C7LinkStones.run_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
'C7LinkStones.table_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
'C7LinkStones.opening_1x1' depends on axioms: [propext, Classical.choice, Quot.sound]
'C7LinkStones.win_1x1' depends on axioms: [propext, Classical.choice, Quot.sound]
'C7LinkStones.lose_1x2' depends on axioms: [propext, Classical.choice, Quot.sound]
'C7LinkStones.opening_1x3' depends on axioms: [propext, Classical.choice, Quot.sound]
'C7LinkStones.win_1x3' depends on axioms: [propext, Classical.choice, Quot.sound]
'C7LinkStones.lose_1x4' depends on axioms: [propext, Classical.choice, Quot.sound]
'C7LinkStones.opening_1x5' depends on axioms: [propext, Classical.choice, Quot.sound]
'C7LinkStones.win_1x5' depends on axioms: [propext, Classical.choice, Quot.sound]
'C7LinkStones.lose_1x6' depends on axioms: [propext, Classical.choice, Quot.sound]
'C7LinkStones.opening_1x7' depends on axioms: [propext, Classical.choice, Quot.sound]
'C7LinkStones.win_1x7' depends on axioms: [propext, Classical.choice, Quot.sound]
'C7LinkStones.lose_1x8' depends on axioms: [propext, Classical.choice, Quot.sound]
'C7LinkStones.lose_2x1' depends on axioms: [propext, Classical.choice, Quot.sound]
'C7LinkStones.opening_2x2' depends on axioms: [propext, Classical.choice, Quot.sound]
'C7LinkStones.win_2x2' depends on axioms: [propext, Classical.choice, Quot.sound]
'C7LinkStones.opening_2x3' depends on axioms: [propext, Classical.choice, Quot.sound]
'C7LinkStones.win_2x3' depends on axioms: [propext, Classical.choice, Quot.sound]
'C7LinkStones.lose_2x4' depends on axioms: [propext, Classical.choice, Quot.sound]
'C7LinkStones.opening_2x5' depends on axioms: [propext, Classical.choice, Quot.sound]
'C7LinkStones.win_2x5' depends on axioms: [propext, Classical.choice, Quot.sound]
'C7LinkStones.opening_2x6' depends on axioms: [propext, Classical.choice, Quot.sound]
'C7LinkStones.win_2x6' depends on axioms: [propext, Classical.choice, Quot.sound]
'C7LinkStones.lose_2x7' depends on axioms: [propext, Classical.choice, Quot.sound]
'C7LinkStones.opening_2x8' depends on axioms: [propext, Classical.choice, Quot.sound]
'C7LinkStones.win_2x8' depends on axioms: [propext, Classical.choice, Quot.sound]
'C7LinkStones.opening_3x1' depends on axioms: [propext, Classical.choice, Quot.sound]
'C7LinkStones.win_3x1' depends on axioms: [propext, Classical.choice, Quot.sound]
'C7LinkStones.opening_3x2' depends on axioms: [propext, Classical.choice, Quot.sound]
'C7LinkStones.win_3x2' depends on axioms: [propext, Classical.choice, Quot.sound]
'C7LinkStones.opening_3x3' depends on axioms: [propext, Classical.choice, Quot.sound]
'C7LinkStones.win_3x3' depends on axioms: [propext, Classical.choice, Quot.sound]
'C7LinkStones.opening_3x4' depends on axioms: [propext, Classical.choice, Quot.sound]
'C7LinkStones.win_3x4' depends on axioms: [propext, Classical.choice, Quot.sound]
'C7LinkStones.opening_3x5' depends on axioms: [propext, Classical.choice, Quot.sound]
'C7LinkStones.win_3x5' depends on axioms: [propext, Classical.choice, Quot.sound]
'C7LinkStones.opening_3x6' depends on axioms: [propext, Classical.choice, Quot.sound]
'C7LinkStones.win_3x6' depends on axioms: [propext, Classical.choice, Quot.sound]
'C7LinkStones.opening_3x7' depends on axioms: [propext, Classical.choice, Quot.sound]
'C7LinkStones.win_3x7' depends on axioms: [propext, Classical.choice, Quot.sound]
'C7LinkStones.opening_3x8' depends on axioms: [propext, Classical.choice, Quot.sound]
'C7LinkStones.win_3x8' depends on axioms: [propext, Classical.choice, Quot.sound]
'C7LinkStones.paper_theorem1_upto_8' depends on axioms: [propext, Classical.choice, Quot.sound]
'C7LinkStones.opening_4x4' depends on axioms: [propext, Classical.choice, Quot.sound]
'C7LinkStones.win_4x4' depends on axioms: [propext, Classical.choice, Quot.sound]
'C7LinkStones.opening_5x5' depends on axioms: [propext, Classical.choice, Quot.sound]
'C7LinkStones.win_5x5' depends on axioms: [propext, Classical.choice, Quot.sound]
'C7LinkStones.opening_6x6' depends on axioms: [propext, Classical.choice, Quot.sound]
'C7LinkStones.win_6x6' depends on axioms: [propext, Classical.choice, Quot.sound]
'C7LinkStones.opening_7x7' depends on axioms: [propext, Classical.choice, Quot.sound]
'C7LinkStones.win_7x7' depends on axioms: [propext, Classical.choice, Quot.sound]
'C7LinkStones.T8x8_0_ok' depends on axioms: [propext, Classical.choice]
'C7LinkStones.opening_8x8' depends on axioms: [propext, Classical.choice, Quot.sound]
'C7LinkStones.first_player_wins_8x8' depends on axioms: [propext, Classical.choice, Quot.sound]
'C7LinkStones.main' depends on axioms: [propext, Classical.choice, Quot.sound]
'C7LinkStones.first_player_reply_set_8x8' depends on axioms: [propext, Classical.choice, Quot.sound]
~~~

## Appendix B · Exact audit output

The output from python audit_linkstones.py follows. Coordinates use two digits rc. Full enumeration prints board size, winner, winning opening count, states and moves. In the forced games the entry before the arrow is the opponent's second ply and the entry after it is the first player's third ply.

~~~text
SHA-256 44d0fb5ecc04760dbe301ccfdc171d341f0d7c289574de2241e33885a72b7eab bytes 9940676
sorry 0
admit 0
native_decide 0
axiom 0
unsafe 0
implemented_by 0
extern 0
partial 1
opaque 0
Lean.ofReduceBool 0
Lean.trustCompiler 0
set_option ['set_option maxRecDepth 100000']
format control count 0
singleton statements 22
01 10 12 21 isolated 00
10 12 21 isolated 00 01
01 12 21 isolated 00 10
12 21 reply 22 -> 18446744073607901432 1
01 10 21 isolated 00
10 21 isolated 00
01 21 isolated 00 10
21 reply 12 22 -> 18446744073607901432 1
01 10 12 isolated 00
10 12 isolated 00 01
01 12 isolated 00
12 reply 21 22 -> 18446744073607901432 1
01 10 isolated 00
10 isolated 00
01 isolated 00
certificate {'isolated intervals': 285202, 'isolated moves': 19807983, 'answer intervals': 245804, 'answer moves': 457209, 'pieces': 415568, 'vacuous': 3976, 'literal opponent moves': 20265192, 'tokens': 1235752, 'fuel': 1239728, 'entries': 3976}
1x1 first 1 2 1
1x2 second 0 4 4
1x3 first 2 7 10
1x4 second 0 11 19
1x5 first 3 16 31
1x6 second 0 22 46
1x7 first 4 29 64
1x8 second 0 37 85
1x9 first 5 46 109
1x10 second 0 56 136
1x11 first 6 67 166
1x12 second 0 79 199
1x13 first 7 92 235
1x14 second 0 106 274
2x1 second 0 4 4
2x2 first 4 14 32
2x3 first 2 41 171
2x4 second 0 109 717
2x5 first 8 276 2764
2x6 first 4 682 10268
2x7 second 0 1665 37483
2x8 first 12 4041 135561
3x1 first 2 7 10
3x2 first 2 41 171
3x3 first 5 219 2306
3x4 first 2 1127 25479
3x5 first 8 5727 272276
4x4 first 16 11507 722639
literal totals: boards, states, edges 28 26034 1211260
short-circuit 3x6 6 states 9088 moves 119809
short-circuit 3x7 11 states 35593 moves 813405
short-circuit 3x8 6 states 146367 moves 5287135
  01 10 12 21 => 00 22 (isolation, 29 plies)
  10 12 21 => 00 01 22 (isolation, 33 plies)
  01 12 21 => 00 10 22 (isolation, 31 plies)
  12 21 => 22 (explicit, 31 plies)
  01 10 21 => 00 02 20 22 31 (isolation, 29 plies)
  10 21 => 00 01 12 22 (isolation, 31 plies)
  01 21 => 00 02 10 20 22 31 (isolation, 33 plies)
  21 => 12 22 (explicit, 35 plies)
  01 10 12 => 00 02 13 20 22 (isolation, 31 plies)
  10 12 => 00 01 02 13 20 22 (isolation, 29 plies)
  01 12 => 00 10 21 22 (isolation, 31 plies)
  12 => 21 22 (explicit, 33 plies)
  01 10 => 00 02 20 (isolation, 33 plies)
  10 => 00 (isolation, 37 plies)
  01 => 00 (isolation, 37 plies)
forced {'supplement': 117, 'direct': 117, 'full first wins': 15, 'plies': 483, 'longest': 37}
uniform {'supplement': 5810, 'direct': 1654, 'full first wins': 1000, 'plies': 15928, 'longest': 23}
stall {'supplement': 579, 'direct': 293, 'full first wins': 60, 'plies': 1804, 'longest': 37}
sweep {'supplement': 4, 'direct': 2, 'full first wins': 1, 'plies': 13, 'longest': 13}
squeeze {'direct': 508, 'supplement': 277, 'full first wins': 60, 'plies': 1630, 'longest': 35}
avoid-idle {'direct': 585, 'supplement': 405, 'full first wins': 60, 'plies': 2040, 'longest': 43}
supplemental states 4583 replay book SHA256 01cbf19d2eb1a44e1c6d8301f8d63212bde739a8c174fb1475e6aaf9a00717f3
~~~

`python enumerate_replies.py`

~~~text
SHA-256 44d0fb5ecc04760dbe301ccfdc171d341f0d7c289574de2241e33885a72b7eab bytes 9940676
sorry 0
admit 0
native_decide 0
axiom 0
unsafe 0
implemented_by 0
extern 0
partial 1
opaque 0
Lean.ofReduceBool 0
Lean.trustCompiler 0
set_option ['set_option maxRecDepth 100000']
format control count 0
singleton statements 22
Expanded 3976 entries 534982 leaves 19807983 isolation 457209 responses 20265192 moves, no duplicates or gaps
~~~

`python small_tables.py`

~~~text
[('1x1', 1, 1), ('1x2', 0, 1), ('1x3', 1, 1), ('1x4', 2, 1), ('1x5', 1, 1), ('1x6', 3, 1), ('1x7', 2, 1), ('1x8', 6, 1), ('2x1', 0, 1), ('2x2', 1, 1), ('2x3', 1, 1), ('2x4', 4, 1), ('2x5', 2, 1), ('2x6', 2, 1), ('2x7', 13, 1), ('2x8', 5, 1), ('3x1', 1, 1), ('3x2', 1, 1), ('3x3', 1, 1), ('3x4', 3, 1), ('3x5', 5, 1), ('3x6', 8, 1), ('3x7', 11, 1), ('3x8', 13, 1), ('4x4', 4, 1), ('5x5', 28, 1), ('6x6', 152, 5), ('7x7', 511, 39), ('8x8', 3976, 829)]
Boards, keys, proofs 29 4758 899
~~~

`python crosscheck.py`

~~~text
Unseeded root solved as loss for next player 3036624 memo misses 235329412 visits 4.72 s
SHA-256 44d0fb5ecc04760dbe301ccfdc171d341f0d7c289574de2241e33885a72b7eab bytes 9940676
sorry 0
admit 0
native_decide 0
axiom 0
unsafe 0
implemented_by 0
extern 0
partial 1
opaque 0
Lean.ofReduceBool 0
Lean.trustCompiler 0
set_option ['set_option maxRecDepth 100000']
format control count 0
singleton statements 22
Individually classified all 3976 as losses without seeding 3176415 misses total
Late states 482 wins 18 losses CacheInfo(hits=217591, misses=126386, maxsize=70000, currsize=70000)
~~~

Harness and data hashes at handover

- `audit_linkstones.py` — `be32541bb804604ab75876938d96c6e5e2a28502e3a7a0f01918f8a2b68dc39f`
- `small_tables.py` — `7e75c3bb7ea31ad440d0a2246a39b7751f78583e6bdb51fcf69c0fa0e2b3edf6`
- `enumerate_replies.py` — `54037df29f80686c7533d1de6df93f56e121d34ee04384285609608c29e7f479`
- `crosscheck.py` — `a3b222ff33475f7ad9a688b4216da41b3ca1d6c07c48cb361061a4d27526cda4`
- `tail.c` — `3b57e9cdcc7144e7b5ba7ba1aee2e15bd3683b7643cf2dd3b237736599e9a8ba`
- `offtable.py` — `bf107c7d873c98da4ad1d83ea73a5df2d0a606b8b674e1be6d501beca769f611`
- `continuations.json` — `01cbf19d2eb1a44e1c6d8301f8d63212bde739a8c174fb1475e6aaf9a00717f3`
- `sample_games.txt` — `5cb0e4c8190340f308aa3bdf9b247d06793717b15cb5b9e86d2ddb5554dda4e3`
- `extra.lean` — `dfc602596dd515adc0f25a068f11db5733eb765a315f8e928cc051e6e4e3dea0`
- `limit.py` — `a0e8b0c60d107a8cad640346b3f60e90128b5b0a3acf1837652c58fdf087523d`

## Appendix C · Search evidence

Every direct prior-art request is listed below with the stable URL. One temporary signed download redirect is omitted in favour of the permanent IPSJ PDF URL. The queries used the existing GitHub CLI session. The ledger records totals and retained public rows, without private URLs or account information. Repeated requests to the same endpoint are grouped. Results can change.

### GitHub search API

Each link is the precise endpoint passed to gh api after removing the API host prefix. Snippet queries also set Accept to application/vnd.github.text-match+json. The is:public code probes are included for transparency and disregarded as explained above.

| Search URL | API total | Retained | Incomplete |
|---|---:|---:|---|
| <https://api.github.com/search/code?q=%222612.31793%22&per_page=100&page=1> | 18 | 13 | False |
| <https://api.github.com/search/code?q=%22LinkStones%22&per_page=100&page=1> | 281 | 100 | False |
| <https://api.github.com/search/code?q=%22LinkStones%22&per_page=100&page=2> | 281 | 100 | False |
| <https://api.github.com/search/code?q=%22LinkStones%22&per_page=100&page=3> | 289 | 89 | False |
| <https://api.github.com/search/code?q=%22Oginuma%22&per_page=100&page=1> | 441 | 100 | False |
| <https://api.github.com/search/code?q=%22Oginuma%22&per_page=100&page=2> | 441 | 100 | False |
| <https://api.github.com/search/code?q=%22Oginuma%22&per_page=100&page=3> | 441 | 100 | False |
| <https://api.github.com/search/code?q=%22Oginuma%22&per_page=100&page=4> | 471 | 100 | False |
| <https://api.github.com/search/code?q=%22Oginuma%22&per_page=100&page=5> | 515 | 100 | False |
| <https://api.github.com/search/code?q=%22Oginuma%22&per_page=100&page=6> | 515 | 15 | False |
| <https://api.github.com/search/code?q=%22Oginuma%22%20%22Shinoda%22&per_page=100&page=1> | 26 | 26 | False |
| <https://api.github.com/search/code?q=%22Shinoda%22&per_page=100&page=1> | 41536 | 100 | False |
| <https://api.github.com/search/code?q=%22Shinoda%22&per_page=100&page=10> | 41536 | 100 | False |
| <https://api.github.com/search/code?q=%22Shinoda%22&per_page=100&page=2> | 41536 | 100 | False |
| <https://api.github.com/search/code?q=%22Shinoda%22&per_page=100&page=3> | 41536 | 100 | False |
| <https://api.github.com/search/code?q=%22Shinoda%22&per_page=100&page=4> | 41536 | 100 | False |
| <https://api.github.com/search/code?q=%22Shinoda%22&per_page=100&page=5> | 41536 | 100 | False |
| <https://api.github.com/search/code?q=%22Shinoda%22&per_page=100&page=6> | 41536 | 100 | False |
| <https://api.github.com/search/code?q=%22Shinoda%22&per_page=100&page=7> | 41536 | 100 | False |
| <https://api.github.com/search/code?q=%22Shinoda%22&per_page=100&page=8> | 41536 | 100 | False |
| <https://api.github.com/search/code?q=%22Shinoda%22&per_page=100&page=9> | 41536 | 100 | False |
| <https://api.github.com/search/code?q=%22Shinoda%22%20%22LinkStones%22&per_page=100&page=1> | 11 | 11 | False |
| <https://api.github.com/search/issues?q=%222612.31793%22&per_page=100&page=1> | 0 | 0 | False |
| <https://api.github.com/search/issues?q=%22LinkStones%22&per_page=100&page=1> | 3 | 3 | False |
| <https://api.github.com/search/issues?q=%22Oginuma%22&per_page=100&page=1> | 0 | 0 | False |
| <https://api.github.com/search/issues?q=%22Oginuma%22%20%22Shinoda%22&per_page=100&page=1> | 0 | 0 | False |
| <https://api.github.com/search/issues?q=%22Shinoda%22&per_page=100&page=1> | 5004 | 100 | False |
| <https://api.github.com/search/issues?q=%22Shinoda%22&per_page=100&page=10> | 5004 | 100 | False |
| <https://api.github.com/search/issues?q=%22Shinoda%22&per_page=100&page=2> | 5004 | 100 | False |
| <https://api.github.com/search/issues?q=%22Shinoda%22&per_page=100&page=3> | 5004 | 100 | False |
| <https://api.github.com/search/issues?q=%22Shinoda%22&per_page=100&page=4> | 5004 | 100 | False |
| <https://api.github.com/search/issues?q=%22Shinoda%22&per_page=100&page=5> | 5004 | 100 | False |
| <https://api.github.com/search/issues?q=%22Shinoda%22&per_page=100&page=6> | 5004 | 100 | False |
| <https://api.github.com/search/issues?q=%22Shinoda%22&per_page=100&page=7> | 5004 | 100 | False |
| <https://api.github.com/search/issues?q=%22Shinoda%22&per_page=100&page=8> | 5004 | 100 | False |
| <https://api.github.com/search/issues?q=%22Shinoda%22&per_page=100&page=9> | 5004 | 100 | False |
| <https://api.github.com/search/issues?q=%22Shinoda%22%20%22LinkStones%22&per_page=100&page=1> | 0 | 0 | False |
| <https://api.github.com/search/repositories?q=%222612.31793%22&per_page=100&page=1> | 0 | 0 | False |
| <https://api.github.com/search/repositories?q=%22LinkStones%22&per_page=100&page=1> | 2 | 2 | False |
| <https://api.github.com/search/repositories?q=%22Oginuma%22&per_page=100&page=1> | 2 | 2 | False |
| <https://api.github.com/search/repositories?q=%22Oginuma%22%20%22Shinoda%22&per_page=100&page=1> | 0 | 0 | False |
| <https://api.github.com/search/repositories?q=%22Shinoda%22&per_page=100&page=1> | 107 | 100 | False |
| <https://api.github.com/search/repositories?q=%22Shinoda%22&per_page=100&page=2> | 107 | 7 | False |
| <https://api.github.com/search/repositories?q=%22Shinoda%22%20%22LinkStones%22&per_page=100&page=1> | 0 | 0 | False |
| <https://api.github.com/search/code?q=%222612.31793%22&per_page=100&page=1> | 18 | 13 | False |
| <https://api.github.com/search/code?q=%22LinkStones%22%20%228%22%20%22board%22&per_page=100&page=1> | 42 | 42 | False |
| <https://api.github.com/search/code?q=%22LinkStones%22%20%228x8%22&per_page=100&page=1> | 3 | 3 | False |
| <https://api.github.com/search/code?q=%22LinkStones%22%20%228%C3%978%22&per_page=100&page=1> | 1 | 1 | False |
| <https://api.github.com/search/code?q=%22LinkStones%22&per_page=100&page=1> | 289 | 99 | False |
| <https://api.github.com/search/code?q=%22LinkStones%22&per_page=100&page=2> | 289 | 100 | False |
| <https://api.github.com/search/code?q=%22LinkStones%22&per_page=100&page=3> | 289 | 89 | False |
| <https://api.github.com/search/code?q=%22Oginuma%22%20%22LinkStones%22&per_page=100&page=1> | 11 | 11 | False |
| <https://api.github.com/search/code?q=%222612.31793%22%20is%3Apublic&per_page=100&page=1> | 0 | 0 | False |
| <https://api.github.com/search/code?q=%22LinkStones%22%20%228%22%20%22board%22%20is%3Apublic&per_page=100&page=1> | 0 | 0 | False |
| <https://api.github.com/search/code?q=%22LinkStones%22%20%228x8%22%20is%3Apublic&per_page=100&page=1> | 0 | 0 | False |
| <https://api.github.com/search/code?q=%22LinkStones%22%20%228%C3%978%22%20is%3Apublic&per_page=100&page=1> | 0 | 0 | False |
| <https://api.github.com/search/code?q=%22LinkStones%22%20is%3Apublic&per_page=100&page=1> | 0 | 0 | False |
| <https://api.github.com/search/code?q=%22Oginuma%22%20%22LinkStones%22%20is%3Apublic&per_page=100&page=1> | 0 | 0 | False |
| <https://api.github.com/search/commits?q=%222612.31793%22%20is%3Apublic&per_page=100&page=1> | 0 | 0 | False |
| <https://api.github.com/search/commits?q=%22LinkStones%22%20is%3Apublic&per_page=100&page=1> | 51 | 51 | False |
| <https://api.github.com/search/issues?q=%222612.31793%22%20is%3Apublic&per_page=100&page=1> | 0 | 0 | False |
| <https://api.github.com/search/issues?q=%22LinkStones%22%20is%3Apublic&per_page=100&page=1> | 3 | 3 | False |
| <https://api.github.com/search/repositories?q=%222612.31793%22%20is%3Apublic&per_page=100&page=1> | 0 | 0 | False |
| <https://api.github.com/search/repositories?q=%22LinkStones%22%20is%3Apublic&per_page=100&page=1> | 2 | 2 | False |
| <https://api.github.com/search/repositories?q=%22Shinoda%22%20is%3Apublic&per_page=100&page=2> | 107 | 7 | False |

### Direct source requests

HTTP status is shown. 000 indicates a connection failure. The CiNii HTML 202 responses were empty, so I used the separate OpenSearch JSON endpoints. The GitHub tree failure was followed up at an explicit revision. The first guessed registry domain was not used as evidence.

- 200 <https://arxiv.org/abs/2612.31793>
- 200 <https://arxiv.org/pdf/2612.31793v1>
- 200 <https://arxiv.org/e-print/2612.31793v1>
  - Redirected to <https://arxiv.org/src/2612.31793v1>
- 200 <https://ipsj.ixsq.nii.ac.jp/records/2005502>
- 200 <https://api.openalex.org/works/https://doi.org/10.48550/arXiv.2612.31793>
- 200 <https://api.openalex.org/works?search=LinkStones>
- 200 <https://zenodo.org/api/records?q=%22LinkStones%22>
- 200 <https://zenodo.org/api/records?q=%222612.31793%22>
- 200 <https://lefttosolve.com/>
- 200 <https://ipsj.ixsq.nii.ac.jp/record/2005502/files/IPSJ-GPWS2025006.pdf>
- 200 <https://api.openalex.org/works?filter=openalex_id:W2075127686%7CW2915002238%7CW4289323505%7CW2672555277%7CW7252350316%7CW4289323436%7CW2015591621%7CW2083218920%7CW7143847819%7CW2062067868&select=id,title>
- 200 <https://api.openalex.org/works?filter=cites:W7253928208>
- 000 <https://palomar.ai/>
- 200 <https://palomar-registry.org/>
- 200 <https://lefttosolve.com/join>
- 200 <https://lefttosolve.com/llms.txt>
- 200 <https://arxiv.org/search/?query=LinkStones&searchtype=all>
- 200 <https://api.github.com/repos/Matthew-Eucaristo/math-problems/git/trees/HEAD?recursive=1>
- 200 <https://raw.githubusercontent.com/Matthew-Eucaristo/math-problems/7e857715ddeccc1ab2c9dd26cc60c40eb8c38d8a/README.md>
- 429 <https://api.semanticscholar.org/graph/v1/paper/ARXIV:2612.31793?fields=title,citations>
- 200 <https://raw.githubusercontent.com/Matthew-Eucaristo/math-problems/7e857715ddeccc1ab2c9dd26cc60c40eb8c38d8a/problems/linkstones-blocks/Blocks.lean>
- 200 <https://raw.githubusercontent.com/Matthew-Eucaristo/math-problems/7e857715ddeccc1ab2c9dd26cc60c40eb8c38d8a/problems/linkstones-blocks/README.md>
- 200 <https://raw.githubusercontent.com/Matthew-Eucaristo/math-problems/7e857715ddeccc1ab2c9dd26cc60c40eb8c38d8a/problems/linkstones-blocks/verify.py>
- 200 <https://raw.githubusercontent.com/Matthew-Eucaristo/math-problems/7e857715ddeccc1ab2c9dd26cc60c40eb8c38d8a/problems/linkstones-common-grundy/Grundy.lean>
- 200 <https://raw.githubusercontent.com/Matthew-Eucaristo/math-problems/7e857715ddeccc1ab2c9dd26cc60c40eb8c38d8a/problems/linkstones-common-grundy/README.md>
- 200 <https://raw.githubusercontent.com/Matthew-Eucaristo/math-problems/7e857715ddeccc1ab2c9dd26cc60c40eb8c38d8a/problems/linkstones-common-grundy/verify.py>
- 200 <https://raw.githubusercontent.com/Matthew-Eucaristo/math-problems/7e857715ddeccc1ab2c9dd26cc60c40eb8c38d8a/problems/linkstones-split/LinkStones.lean>
- 200 <https://raw.githubusercontent.com/Matthew-Eucaristo/math-problems/7e857715ddeccc1ab2c9dd26cc60c40eb8c38d8a/problems/linkstones-split/README.md>
- 200 <https://raw.githubusercontent.com/Matthew-Eucaristo/math-problems/7e857715ddeccc1ab2c9dd26cc60c40eb8c38d8a/problems/linkstones-split/verify.py>
- 200 <https://raw.githubusercontent.com/Matthew-Eucaristo/math-problems/7e857715ddeccc1ab2c9dd26cc60c40eb8c38d8a/scripts/checks/games.py>
- 200 <https://raw.githubusercontent.com/Matthew-Eucaristo/math-problems/7e857715ddeccc1ab2c9dd26cc60c40eb8c38d8a/scripts/checks/games3.py>
- 000 <https://api.github.com/repos/blakestone-x/math/git/trees/HEAD?recursive=1>
- 200 <https://palomar-registry.org/assets/app.js>
- 200 <https://data.palomar-registry.org/recent.json>
- 200 <https://api.github.com/repos/Infinilux/xiaoti-kuangzuo/git/trees/HEAD?recursive=1>
- 200 <https://raw.githubusercontent.com/Infinilux/xiaoti-kuangzuo/52500b0684671db5846c80de430eddbc638ecc9c/README.md>
- 200 <https://raw.githubusercontent.com/Infinilux/xiaoti-kuangzuo/52500b0684671db5846c80de430eddbc638ecc9c/adjacent-math/linkstones/paper/BlockAndCactusGraphs.md>
- 200 <https://lefttosolve.com/api/problems?q=LinkStones>
- 200 <https://raw.githubusercontent.com/pragyaangaur/paperlane/8c57b4bb6889ab3fa5bbec62aedbbe455ccdbe80/data/days/2026-12-22.json>
- 200 <https://lefttosolve.com/api/problems?q=2612.31793>
- 200 <https://lefttosolve.com/api/problems?q=Oginuma>
- 200 <https://lefttosolve.com/api/problems?q=Shinoda>
- 202 <https://cir.nii.ac.jp/all?q=%E7%9F%B3%E3%82%92%E7%94%A8%E3%81%84%E3%81%9F%E7%B5%84%E5%90%88%E3%81%9B%E3%82%B2%E3%83%BC%E3%83%A0%E3%81%AE%E5%8B%9D%E6%95%97%E5%88%A4%E5%AE%9A%E6%9D%A1%E4%BB%B6%E3%81%AB%E3%81%A4%E3%81%84%E3%81%A6>
- 200 <https://nara-wu.repo.nii.ac.jp/search?q=%E7%9F%B3%E3%82%92%E7%94%A8%E3%81%84%E3%81%9F%E7%B5%84%E5%90%88%E3%81%9B%E3%82%B2%E3%83%BC%E3%83%A0%E3%81%AE%E5%8B%9D%E6%95%97%E5%88%A4%E5%AE%9A%E6%9D%A1%E4%BB%B6%E3%81%AB%E3%81%A4%E3%81%84%E3%81%A6>
- 202 <https://cir.nii.ac.jp/all?q=%E8%8D%BB%E6%B2%BC%E5%BC%98%E5%AE%9F>
- 200 <https://nara-wu.repo.nii.ac.jp/search?q=%E8%8D%BB%E6%B2%BC%E5%BC%98%E5%AE%9F>
- 202 <https://cir.nii.ac.jp/all?q=LinkStones>
- 200 <https://nara-wu.repo.nii.ac.jp/search?q=LinkStones>
- 200 <https://palomar-registry.org/assets/registry-loading.mjs>
- 200 <https://data.palomar-registry.org/subjects/arxiv/math.CO.json>
- 200 <https://lefttosolve.com/api/problems?q=2612.31793&limit=200>
- 200 <https://lefttosolve.com/api/solved>
- 200 <https://lefttosolve.com/api/problems?q=%222612.31793%22>
- 200 <https://api.github.com/repos/blakestone-x/math/git/trees/145dced82e48a3e38469c57db139a10f4507e29a?recursive=1>
- 200 <https://raw.githubusercontent.com/Infinilux/xiaoti-kuangzuo/0d82f94910cccab712589caded1dc5e52501a74a/ResearchBacklog.zh.md>
- 200 <https://raw.githubusercontent.com/Infinilux/xiaoti-kuangzuo/0d82f94910cccab712589caded1dc5e52501a74a/adjacent-math/linkstones/paper/BlockAndCactusGraphs.md>
- 200 <https://raw.githubusercontent.com/Infinilux/xiaoti-kuangzuo/8740521e9436b79ff2b3f45af2a833d46115ee20/ResearchBacklog.zh.md>
- 200 <https://raw.githubusercontent.com/Infinilux/xiaoti-kuangzuo/8740521e9436b79ff2b3f45af2a833d46115ee20/adjacent-math/linkstones/paper/BlockAndCactusGraphs.md>
- 200 <https://raw.githubusercontent.com/Matthew-Eucaristo/math-problems/7e857715ddeccc1ab2c9dd26cc60c40eb8c38d8a/docs/questions.json>
- 200 <https://raw.githubusercontent.com/Matthew-Eucaristo/math-problems/7e857715ddeccc1ab2c9dd26cc60c40eb8c38d8a/docs/records.json>
- 200 <https://raw.githubusercontent.com/Matthew-Eucaristo/math-problems/7e857715ddeccc1ab2c9dd26cc60c40eb8c38d8a/docs/research-audit.md>
- 200 <https://raw.githubusercontent.com/blakestone-x/math/145dced82e48a3e38469c57db139a10f4507e29a/LinkStones/strong-modular-split-block-1739/LinkStones-Strong-Solutions.tex>
- 200 <https://raw.githubusercontent.com/blakestone-x/math/145dced82e48a3e38469c57db139a10f4507e29a/LinkStones/strong-modular-split-block-1739/README.md>
- 200 <https://raw.githubusercontent.com/blakestone-x/math/145dced82e48a3e38469c57db139a10f4507e29a/LinkStones/strong-modular-split-block-1739/linkstones-split-block-strong-solution-1702.md>
- 200 <https://raw.githubusercontent.com/blakestone-x/math/145dced82e48a3e38469c57db139a10f4507e29a/LinkStones/strong-modular-split-block-1739/linkstones-universal-modular-composition-strong-1708.md>
- 200 <https://raw.githubusercontent.com/blakestone-x/math/145dced82e48a3e38469c57db139a10f4507e29a/research-review/2026-12-22/README.md>
- 200 <https://raw.githubusercontent.com/blakestone-x/math/d931f29bbdeac8eb6be8812620a77d0ae4a5de1d/LinkStones/strong-modular-split-block-1739/LinkStones-Strong-Solutions.tex>
- 200 <https://raw.githubusercontent.com/blakestone-x/math/d931f29bbdeac8eb6be8812620a77d0ae4a5de1d/LinkStones/strong-modular-split-block-1739/linkstones-split-block-strong-solution-1702.md>
- 200 <https://raw.githubusercontent.com/blakestone-x/math/d931f29bbdeac8eb6be8812620a77d0ae4a5de1d/LinkStones/strong-modular-split-block-1739/linkstones-universal-modular-composition-strong-1708.md>
- 200 <https://raw.githubusercontent.com/caro2357/myAIJ/8e578a35249e8612885f80f7d6d7cec8f6397a44/AIJ-2025%20%28ver%203.3%29.aux>
- 200 <https://raw.githubusercontent.com/caro2357/myAIJ/8e578a35249e8612885f80f7d6d7cec8f6397a44/AIJ-2025%20%28ver%203.3%29.bbl>
- 200 <https://raw.githubusercontent.com/caro2357/myAIJ/8e578a35249e8612885f80f7d6d7cec8f6397a44/AIJ-2025.bib>
- 200 <https://raw.githubusercontent.com/caro2357/myAIJ/8e578a35249e8612885f80f7d6d7cec8f6397a44/old%20version/AIJ-2025.bib>
- 200 <https://raw.githubusercontent.com/caro2357/myAIJ/8e578a35249e8612885f80f7d6d7cec8f6397a44/old%20version/%E4%BA%94%E7%AF%87Losing-Winning-states%E5%88%86%E6%9E%90%E8%AE%BA%E6%96%87.md>
- 200 <https://raw.githubusercontent.com/chy4pro/automath/5542184180d014b68637851941109dd5e584e920/engine/briefs/mining_r1/label/label_002.md>
- 200 <https://raw.githubusercontent.com/kolinhuang0427/open-math-results/d00b968fdd189692a35fce5204af1ad15f34c250/targets/reading-ejc1443-nim-basis-duoc/notes/novelty-gate2-watch-2.md>
- 200 <https://raw.githubusercontent.com/kolinhuang0427/open-math-results/d00b968fdd189692a35fce5204af1ad15f34c250/targets/reading-ejc1443-nim-basis-duoc/notes/novelty-gate3-watch-4.md>
- 200 <https://data.palomar-registry.org/subjects/arxiv/math.CO/2026.json>
- 404 <https://data.palomar-registry.org/availability.json>
- 200 <https://nara-wu.repo.nii.ac.jp/api/records/?q=%E7%9F%B3%E3%82%92%E7%94%A8%E3%81%84%E3%81%9F%E7%B5%84%E5%90%88%E3%81%9B%E3%82%B2%E3%83%BC%E3%83%A0%E3%81%AE%E5%8B%9D%E6%95%97%E5%88%A4%E5%AE%9A%E6%9D%A1%E4%BB%B6%E3%81%AB%E3%81%A4%E3%81%84%E3%81%A6&search_type=0&size=20>
- 200 <https://cir.nii.ac.jp/opensearch/all?format=json&q=%E7%9F%B3%E3%82%92%E7%94%A8%E3%81%84%E3%81%9F%E7%B5%84%E5%90%88%E3%81%9B%E3%82%B2%E3%83%BC%E3%83%A0%E3%81%AE%E5%8B%9D%E6%95%97%E5%88%A4%E5%AE%9A%E6%9D%A1%E4%BB%B6%E3%81%AB%E3%81%A4%E3%81%84%E3%81%A6>
- 200 <https://nara-wu.repo.nii.ac.jp/api/records/?q=%E8%8D%BB%E6%B2%BC%E5%BC%98%E5%AE%9F&search_type=0&size=20>
- 200 <https://cir.nii.ac.jp/opensearch/all?format=json&q=%E8%8D%BB%E6%B2%BC%E5%BC%98%E5%AE%9F>
- 200 <https://nara-wu.repo.nii.ac.jp/api/records/?q=LinkStones&search_type=0&size=20>
- 200 <https://cir.nii.ac.jp/opensearch/all?format=json&q=LinkStones>
- 200 <https://raw.githubusercontent.com/blakestone-x/math/145dced82e48a3e38469c57db139a10f4507e29a/LinkStones/strong-modular-split-block-1739/linkstones-split-block-strong-checker-1702.js>
- 200 <https://raw.githubusercontent.com/blakestone-x/math/145dced82e48a3e38469c57db139a10f4507e29a/LinkStones/strong-modular-split-block-1739/linkstones-universal-modular-composition-checker-1708.js>
- 200 <https://raw.githubusercontent.com/blakestone-x/math/145dced82e48a3e38469c57db139a10f4507e29a/LinkStones/strong-modular-split-block-1739/review.pdf>
- 200 <https://data.palomar-registry.org/subjects/arxiv/math.CO/2026-12-25/1.json>
- 200 <https://data.palomar-registry.org/subjects/arxiv/math.CO/2026-12-25/2.json>
- 200 <https://data.palomar-registry.org/subjects/arxiv/math.CO/2026-12-24/1.json>
- 200 <https://data.palomar-registry.org/subjects/arxiv/math.CO/2026-12-24/2.json>
- 200 <https://data.palomar-registry.org/subjects/arxiv/math.CO/2026-12-23/1.json>
- 200 <https://data.palomar-registry.org/subjects/arxiv/math.CO/2026-12-22/1.json>
- 200 <https://data.palomar-registry.org/subjects/arxiv/math.CO/2026-12-22/2.json>
- 200 <https://data.palomar-registry.org/subjects/arxiv/math.CO/2026-12-21/1.json>
- 200 <https://data.palomar-registry.org/subjects/arxiv/math.CO/2026-12-20/1.json>
- 200 <https://data.palomar-registry.org/subjects/arxiv/math.CO/2026-12-19/1.json>
- 200 <https://data.palomar-registry.org/subjects/arxiv/math.CO/2026-12-19/2.json>
- 200 <https://data.palomar-registry.org/subjects/arxiv/math.CO/2026-12-18/1.json>
- 200 <https://api.github.com/repos/tapir442/Combinatorial_Game_Theory/commits/c480cd159481837ba601063458505b8bfda7835b>
- 200 <https://api.github.com/repos/tapir442/Combinatorial_Game_Theory/git/trees/HEAD?recursive=1>
- 200 <https://palomar-registry.org/assets/registry-page.mjs>
- 200 <https://palomar-registry.org/assets/security.mjs>
- 200 <https://data.palomar-registry.org/api/v1/results?q=LinkStones>
- 200 <https://data.palomar-registry.org/api/v1/results?q=2612.31793>
- 200 <https://data.palomar-registry.org/api/v1/results?q=Oginuma>
- 200 <https://data.palomar-registry.org/api/v1/results?q=Shinoda>
- 200 <https://data.palomar-registry.org/api/v1/results?q=Link%20Stones>
- 200 <https://api.datacite.org/dois?query=LinkStones>
- 200 <https://api.crossref.org/works?query.title=LinkStones&rows=20>
- 200 <https://www.nara-wu.ac.jp/math/personal/shinoda/shinoda.html>
- 200 <https://www.math.sci.hiroshima-u.ac.jp/algebra/seminars/a2024.html>
- 200 <https://api.openalex.org/works?filter=authorships.author.id:A5114658277&select=id,title,publication_date>
- 200 <https://raw.githubusercontent.com/tapir442/Combinatorial_Game_Theory/HEAD/literature/daily-log.md>

### General web searches

Search strings and relevant result URLs screened through the web search service. Some results were snippets only. An appearance in this list does not mean that a paper or thesis was available in full.

- `"石を用いた組合せゲームの勝敗判定条件について" 荻沼弘実 修士論文`
- `"LinkStones" 先手必勝 8×8 盤面 計算 解決`
- `"LinkStones" "Oginuma" 8x8 solution grid github 2026`
- `"2612.31793" game solver "8" arxiv grid game conjecture`
- `"LinkStones" site:zenodo.org OR site:palomar-registry.org OR site:lefttosolve.com`
- `"LinkStones" "first player" 8x8 proof OR solved OR strategy`
- `"LinkStones" "8" Oginuma game 8x8 solved strategy 2612.31793`
- `"LinkStones" 荻沼 篠田 ゲーム 8×8 GPW 2025`
- `PALOMAR open math problems registry arxiv open conjectures Palomar math AI solved registry`
- `"LinkStones" "2612.31793" solved Github Zenodo 8x8`
- `"LinkStones" 荻沼 修士論文 奈良女子大学 石を用いた 組合せゲーム 勝敗判定条件`

- <https://arxiv-troller.com/?q=paper%3A+2610.11017>
- <https://arxiv-troller.com/?q=paper%3A+2610.21878>
- <https://arxiv-troller.com/?q=paper%3A+2611.22830>
- <https://arxiv-troller.com/paper/3440198/>
- <https://arxiv.symmetricfunctions.com/?page=34>
- <https://arxiv.symmetricfunctions.com/keyword/connected%20graph?page=2>
- <https://arxiv.symmetricfunctions.com/keyword/perfect%20matching>
- <https://arxiv.symmetricfunctions.com/paper/2612.31793v1>
- <https://jglobal.jst.go.jp/detail?JGLOBAL_ID=200901020852011067>
- <https://jglobal.jst.go.jp/detail?JGLOBAL_ID=202501017969329240>
- <https://koto10.nara-wu.ac.jp/search/detail.html?lang=en&systemId=6b452c89c810cd21520e17560c007669>
- <https://koto10.nara-wu.ac.jp/search/detail.html?lang=ja&systemId=6b452c89c810cd21520e17560c007669>
- <https://palomar-registry.org/>
- <https://scirate.com/?page=106&range=56>
- <https://scirate.com/?page=178&range=31>
- <https://sites.google.com/view/jcgtw/%E7%A0%94%E7%A9%B6%E9%9B%86%E4%BC%9A>
- <https://www.arxiv.symmetricfunctions.com/keyword/perfect%20matching>
- <https://www.arxiv.symmetricfunctions.com/paper/2612.31793v1>
- <https://www.hiroshima-u.ac.jp/system/files/280800/%E2%85%A0_R6%E6%95%99%E8%82%B2%E7%A0%94%E7%A9%B6%E6%88%90%E6%9E%9C%E5%A0%B1%E5%91%8A%EF%BC%88%E6%95%B0%E5%AD%A6P%EF%BC%89.pdf#page=9>
- <https://www.hiroshima-u.ac.jp/system/files/280807/%E5%85%A8%E4%BD%93%E7%89%88%EF%BC%91%E3%83%BB%E3%83%BB%E3%83%BB%EF%BC%88%E8%A1%A8%E7%B4%99%EF%BD%9E%EF%BC%89.pdf#page=13>
- <https://www.math.sci.hiroshima-u.ac.jp/algebra/seminars/a2024.html>
- <https://www.nara-wu.ac.jp/math/personal/shinoda/shinoda.html>
- <https://zga-arxiv.unionpdf.com/list/math.CO/2026-12?show=100&skip=900>
- <https://zga-arxiv.unionpdf.com/list/math.CO/recent?show=100&skip=100>
- <https://zga-arxiv.unionpdf.com/list/math.CO/recent?show=250&skip=250>
