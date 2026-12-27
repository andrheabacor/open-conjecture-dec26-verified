# Open Conjecture Proofs (Lean 4 — 4-Gate Verified)

Machine-checked Lean 4 proofs of previously open mathematical problems. Every result in this repository has passed a four-gate audit before publication:

1. **Lean 4 kernel verification** — compiles cleanly with `lake env lean` (exit 0, zero warnings, zero linter suppressions, no `sorry`, `admit`, `native_decide`, or custom axioms). Every headline theorem depends only on standard axioms (`propext`, `Classical.choice`, `Quot.sound`).
2. **Semantic fidelity** — formal definitions and theorem statements match the source paper's exact definitions and scope, with no hidden weakening or missing edge cases.
3. **Independent computational verification** — separate verification scripts (not the prover's generator or solver) independently check witnesses, certificates, and edge cases.
4. **Global prior-art audit** — unscoped public GitHub, arXiv, OpenAlex, PALOMAR, and web searches run prior to publication. Results with valid proofs where earlier public solutions are found are excluded from this repository.

## Verified Results

| Problem | Source | Verdict | Lean Module | Key Theorem |
|---|---|---|---|---|
| LinkStones on the ordinary 8×8 board | [arXiv:2612.31793v1](https://arxiv.org/abs/2612.31793) (p. 2) | First player wins (opening `(1,1)`, 0-indexed) | [`Dec26Conjectures/C7LinkStones.lean`](Dec26Conjectures/C7LinkStones.lean) | `C7LinkStones.first_player_wins_8x8` |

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
