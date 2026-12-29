# Independent review of WOWII 199 in the range 8n ≤ 19κ + 16

**Partial result. The version published here is the corrected revision (SHA-256 `5ee5b6ff…`).** The first submission was held only because some helper comments said more than the helpers prove. The mathematical result passes. The source conjecture for unrestricted order remains open in the material checked.

Submitted SHA-256 `8f577b02d0f8df623c5dd0aef56542b9b0e4cd10e9fc94c4f2c06bcfc020c81a`

| Gate | Finding |
|---|---|
| 1. Kernel | **Pass.** Fresh compilation and replay exited 0. No warnings, prohibited constructs or option overrides. Five axiom reports each contained exactly propext, Classical.choice and Quot.sound. The hash was unchanged. Replay without the fresh module failed to find it. |
| 2. Fidelity | **Hold on helper comments.** [UHD 199, p. 118](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/files/wowiiaii.pdf#page=118) and [Formal Conjectures](https://github.com/google-deepmind/formal-conjectures/blob/da446a3765f9750a958671ba4df4a0f2499ae8a2/FormalConjectures/WrittenOnTheWallII/GraphConjecture199.lean) agree. Both parameters matched by reflexivity. The headline proved the source implication with precisely the additional order bound. Removing it gave the expected type error. |
| 3. Independent computation | **Pass.** Two algorithms agreed on the atlas counts. All 197 qualifying graphs had a path. Three equality examples exceeded the old bound. Bipartite and damaged-path controls correctly distinguished valid and invalid inputs. |
| 4. Prior art | **Pass with limits.** Compared the published PmM8 statement and proof, the catalogue and comments, Formal Conjectures issues and PRs, Sniper, Open Math Agents, the other specified repositories and accounts, PALOMAR, arXiv, web, OEIS and Stack Exchange API results. No matching general bound found. No priority claim. |

## What needs correcting

Lean accepted the following checks against the submitted module. The discrepancies affect the standalone descriptions of helpers. The main argument supplies the missing facts.

- **Lines 340, 397–398 and 466.** Describe `Piece`, `assemble` and `Run` as chains. In K₂, [0,1,0] satisfies `Run` and can satisfy `Piece`. Distinctness comes separately from the partition or a no-repetitions condition.
- **Lines 631–632.** `cherries` selects distinct centres and distinct leaves. In K₅ take L = {0,1}, I = V, k = 4, μ = 3 and x = 2. The small-set hypotheses hold, yet two vertex-disjoint three-vertex stars need six vertices. State the disjointness of L and I used in `dense_list` when calling the stars vertex-disjoint.
- **Lines 1348, 1382 and 1407–1408.** `Link` requires an internal repetition-free chain outside R, and may have equal outer endpoints. `surg_cross` constructs a longer cyclic list when successors are adjacent. Nonadjacency follows for a longest list. `Setup` allows H empty, with a witness supplied separately in the application.

No theorem, definition body or proof needs altering. The formal checks and finite controls were run afresh. No earlier audit result was inherited.

## Checked correction

The comments-only revision has SHA-256 `5ee5b6ff5f55c9bfe9ee115c57431d537073f4b321c0ee2330bc1a9b0e00f734`. Removing the documentation comments leaves identical source bytes. Fresh compilation and replay of the revised module both exited 0, with no warnings and the same five axiom lists. The definition, restricted-statement and helper tests passed again, and dropping the order condition again failed as expected. This resolves the documentation hold for that revision. The submitted hash is unchanged.

## Limits

Some repository trees were truncated. Targeted subtrees and PRs supplemented them. Other groups' proofs and the original Chen–Schelp and Markus full texts were not verified. No independent kernel implementation or rebuild of Mathlib was used. Finite graph testing above seven vertices was selective. The scope is solely the five named theorems and their dependencies.