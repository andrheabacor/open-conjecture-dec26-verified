# LinkStones on the ordinary 8 × 8 board (`arxiv-2612.31793-08`)

**Verdict: PROVED. The first player wins on the 8 × 8 board.** One winning opening is the square diagonally in from a corner, `(1,1)` counting rows and columns from 0.

Question: Oginuma and Shinoda, *A New Combinatorial Game, LinkStones: Definition and Properties*, arXiv:2612.31793v1, p. 2 before Theorem 1: "The outcome on an $8\times8$ board has not yet been determined." It is repeated in the concluding remarks.

## Rules formalised (checked against the TeX, Section 2)

- The first move puts one stone on any square.
- Each later move puts stones on any nonempty set of empty squares, each orthogonally adjacent to a square *already* occupied. There is no chaining within a turn and no wraparound.
- Whoever places the last stone(s) wins.

In Lean these are `Adj`, `frontier`, `Move`, `Wins` and `FirstPlayerWins`, on `Finset (Fin h × Fin w)`. `Wins` says that a player with no move loses. `stuck_iff_full` proves that on a nonempty board no move exists exactly when the board is full, so this is the paper's winning condition.

## Main Lean results (namespace `C7LinkStones`)

| Theorem | Content |
|---|---|
| `main`, `first_player_wins_8x8` | `FirstPlayerWins 8 8` |
| `opening_8x8` | After the opening `(1,1)`, the player to move loses |
| `first_player_reply_set_8x8` | Same result without `Wins`: a set `P` of positions containing the opening, where every legal move out of `P` has a legal reply back into `P` |
| `paper_theorem1_upto_8` | The paper's Theorem 1 for 1×N, 2×N and 3×N, all N ≤ 8 (both winning and losing cases) |
| `win_4x4`, `win_5x5`, `win_6x6`, `win_7x7` | First player wins these squares |
| `stuck_iff_full` | No legal move iff the board is full |

```
'C7LinkStones.first_player_wins_8x8' depends on axioms: [propext, Classical.choice, Quot.sound]
'C7LinkStones.main' depends on axioms: [propext, Classical.choice, Quot.sound]
'C7LinkStones.first_player_reply_set_8x8' depends on axioms: [propext, Classical.choice, Quot.sound]
```

Command: `lake env lean Dec26Conjectures\C7LinkStones.lean`, run from `LeanLab` with 4 threads. Exit code 0, 484 s, peak memory 3,488 MB, no warnings or errors. There is no `sorry`, `admit`, `native_decide` or added `axiom`, and `lake build` was not run. The finite checks use `decide +kernel`, which is evaluated by the Lean kernel and adds no axiom.

## Why it works

1. **An isolated available square wins** (`wins_of_isolated`). If an available square has no unreached neighbour, the player to move wins by strategy stealing: taking that square can always be added to another move.
2. **The position collapses to one set.** So the only moves that can win leave no isolated available square. Such a position is determined by its set `W` of unreached squares: the available squares are the outer neighbours of `W`, and everything else is occupied. On 4×4 this cuts 5,345 literal states to 33 searched ones.
3. **Selective sums** (`sum_not_wins`). Regions of `W` with disjoint closed neighbourhoods can be answered separately. This is the needed direction of the paper's Theorem 4, proved directly on literal positions.
4. **One reply covers many moves.** An answer `Q` works for every opponent move that avoids the neighbours of `Q` and reaches the squares that have to be filled.

The solver settles all ten openings in 67.5 s. The strategy for `(1,1)` is a table of 3,976 lost positions with decision trees totalling 1,235,752 steps. The Lean file contains the table, a checker, a proof that the checker is sound for the literal rules (`table_sound`), and the kernel run of the checker on every entry.

The solver and certificate generator are not trusted. Only the Lean kernel's check matters.

No mirror or pairing strategy was found or needed. The proof is computer-assisted, not a short human argument.

## Checks

- Literal brute force (Python, no reductions) matches Theorem 1 on every strip tried: 1×N to N = 14, 2×N to 7, 3×N to 5.
- Winning openings from literal brute force and from the reduced solver agree on all 26 boards compared (1×1–8, 2×1–8, 3×1–5, 4×1–5).
- A Python mirror of the checker accepts all 3,976 entries.
- Playouts: 6,000 games of the certificate strategy against random opponents, 10,542 replies, all legal under the literal rules. 30 games were played to a full board and the first player won each. The other 5,970 were stopped once the opponent left an isolated square, which is a proved win.

### Computed only, not proved in Lean

Winning openings on 8 × 8, up to symmetry: `(0,0) (1,1) (1,2) (1,3) (2,2) (3,3)`. Losing: `(0,1) (0,2) (0,3) (2,3)`. Only `(1,1)` is proved in Lean.

The solver also gives a first-player win on every h × w board with 4 ≤ h ≤ w ≤ 8. The paper reports no results for square boards beyond 3 × 3, so there was nothing to compare against there.

## Prior art (27 Dec 2026, NZDT)

- arXiv shows only v1 (19 Dec 2026). An arXiv search for "LinkStones" returns only this paper.
- OpenAlex lists no citing works. Semantic Scholar was rate-limited and not checked.
- Two web searches found no 8 × 8 result.
- Three public GitHub repositories work on this paper: `Matthew-Eucaristo/math-problems`, `blakestone-x/math` and `Infinilux/xiaoti-kuangzuo`. They treat split graphs, block graphs, modular substitution and Grundy values. The first lists the 8 × 8 question as "Open", the second calls it a separate open problem, and the third says its results do not determine the 8 × 8 board.
- The Japanese conference version (GPW 2025) was read during the later review ([REVIEW.md](REVIEW.md)) and also leaves the 8 × 8 board open (§3, §7). The first author's 2025 thesis could not be obtained. The December 2026 paper, which revises the conference version, still states the question as open.

This is a targeted search, not proof that nobody has solved it.

## Limits

- Only the outcome and one winning opening are proved. Grundy values, general `m × n` boards and the other nine opening classes are not.
- No outside expert has reviewed this work.

## Reproduce

From `code/`: run `.\build.bat solve` and `.\build.bat cert4`; then `cert4.exe 8 8 24 9 1 60 0 1 ../out/ctl/c8_8.txt 3 0.5`; then `python assemble.py all <output.lean>` (with `PYTHONUTF8=1`); then `verify.ps1`. Certificates are in `out/ctl/`.
