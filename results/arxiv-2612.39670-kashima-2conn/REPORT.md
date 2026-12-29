# Kashima's Conjecture on 2-Connected Subgraphs of All Orders

**Verdict: PROVED.** The full conjecture holds for every finite simple graph, and the proof is checked in Lean 4.

> Every 2-connected graph G on n vertices with δ(G) ≥ √(3n) contains a 2-connected subgraph of order ℓ for every ℓ ∈ {4, 5, …, n}.

This is Conjecture 1.3 of [arXiv:2612.39670](https://arxiv.org/abs/2612.39670) (Tian and Ye, December 2026). It was first recorded as Conjecture 2 in [arXiv:2608.17478](https://arxiv.org/abs/2608.17478) (Ozeki and Ueoro). The best published bound we knew of on 27 December 2026 was δ(G) ≥ (1 + √7)√n ≈ 3.646√n. This proof establishes the bound δ(G) ≥ √(3n) ≈ 1.732√n with no additive error and no lower limit on n. The *leading constant* √3 is best possible by Kashima's ring construction (δ = √(3n + 1) − 2, leaving a gap of just under 2 in δ; sharpness is checked numerically and argued in arXiv:2608.17478, not formalized in Lean).

**Later stronger work (added 30 December 2026):** Limin Gao and Qing Cui, *Proof of a conjecture on 2-connected subgraphs of all orders* ([Hexagon 2612.10269v1](https://hexagonmath.org/2612.10269v1), deposited 28 December 2026), claim a proof of Kashima's conjecture in a stronger form: their abstract says a minimum degree above `√(3n+1) − 2` suffices, which is best possible for infinitely many `n`, and that they determine the exact smallest counterexample order for each minimum degree `d ≥ 2`. The Lean proof here was committed on 27 December 2026 and covers only the original `√(3n)` statement, so their result is stronger than ours. We read their abstract only and have not checked their proof.

No human expert has reviewed the written proof below. The Lean kernel check and independent audit certify the formal statement and proof.

## Lean

File: [`Dec26Conjectures/W6Kashima2ConnClaude.lean`](../../Dec26Conjectures/W6Kashima2ConnClaude.lean) (1,664 lines, SHA-256 `368628404dda89060389ea0b6e318a4e0e230070831fceeabee959f962ef8687`).

```lean
def Is2Connected {V : Type*} (G : SimpleGraph V) : Prop :=
  3 ≤ Nat.card V ∧ ∀ v, (G.induce {v}ᶜ).Connected

theorem kashima_conjecture {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : Is2Connected G) (hdeg : √(3 * (Fintype.card V : ℝ)) ≤ (G.minDegree : ℝ)) :
    ∀ l, 4 ≤ l → l ≤ Fintype.card V →
      ∃ H : G.Subgraph, H.verts.ncard = l ∧ Is2Connected H.coe
```

| Theorem (namespace `W6Kashima`) | Content |
|---|---|
| `kashima_conjecture` | the conjecture, with the real square root |
| `kashima_nat` | the same under `3n ≤ δ(G)²` |
| `Is2Connected.connected` | the definition implies that `G` itself is connected |

- All three depend only on `propext`, `Classical.choice`, and `Quot.sound` (and an independent full-module audit verified all 443 constants use only subsets of those three standard axioms).
- `lake env lean Dec26Conjectures/W6Kashima2ConnClaude.lean` exits 0 with no warnings, no `sorry`, `admit`, `native_decide`, added axioms, `unsafe`, `implemented_by`, or `set_option`.
- Verified in ~25–30 s on 1 thread (~1.3 GB peak physical RAM). Targeted `lake env leanchecker -v Dec26Conjectures.W6Kashima2ConnClaude` replay passed.

## Where the published proof loses its constant

Tian and Ye join a 2-connected set `X` to a flexible set `Y` by two disjoint paths. Three steps cost them:

1. Each path is bounded by `3n/δ` separately, so the pair costs `6n/δ`.
2. `Y` is grown from a 2-connected core of order `√n`, chosen without regard to `X`.
3. Vertices that attach to `Y` in only one place are a pure loss.

Balancing these gives `c² − 2c − 6 = 0`, so `c = 1 + √7`.

The proof here removes all three. The flexible part is a single edge `uv`, with `u` adjacent to the big set, so one connection has length 1. The other connection and the return route through the big set are geodesics, and one volume count covers both. The one-place vertices are charged to the same volume.

## Proof

Write `d = δ(G)`, so `3n ≤ d²` and `d ≥ 4`. Call a vertex set *good* if it has at least two vertices and its induced graph has no cut vertex (an edge counts). `N[z]` is the closed neighbourhood of `z`.

**Two moves.** Adding a vertex with two neighbours in a good set keeps it good. So does adding any ear.

**Flexible edge.** For an edge `uv`, let `Γ` be the set of `x ≠ u` adjacent to `v` that are adjacent to `u` or share a neighbour other than `v` with `u`. Each `x ∈ Γ` joins a good set containing `u, v` by adding one or two vertices.

- Suppose `Γ` has a *parity vertex* outside the good set `S`: one adjacent to `u`, or sharing two such neighbours with `u`.
- Then all orders from `|S| + 2` to `|S ∪ Γ|` occur. When a step would add two vertices, first drop the last single vertex added.

**Averaging.** Let every vertex of `Q` have at most one neighbour outside `Q`, and let `u ∈ Q`. Weight each vertex at distance 2 from `u` by 2 if it has one common neighbour with `u`, and by 1 if it has two. Averaging over `v ∈ N(u) ∩ Q` gives `v` and `b` such that:

- at most `b` neighbours of `v` in `Q` lie outside `Γ ∪ {u}`;
- `|Q| ≥ d + b(d − 1)`;
- there are at least two parity vertices in `Q`.

With `Q = V` this gives order 4.

**Induction.** Suppose orders `4, …, ℓ − 1` occur and `ℓ` does not, with `ℓ ≤ n`. Take a good set `Z` of order `ℓ − 1` and let `Q = V \ Z`. Every vertex of `Q` has at most one neighbour in `Z`, or `ℓ` would occur. The averaging bounds give `d ≥ 6` and `d ≥ 3b + 3`.

**The cycle.** Pick `x ∈ Z` with a neighbour in `Q`. Among the neighbours of `x` in `Q`, let `u` be one farthest from `Z \ x` in `G − x`.

- Then every neighbour `v ∈ Q` of `u` reaches `Z \ x` while avoiding `u` and `x`. Otherwise the part of the graph reached from `v` would contain a neighbour of `x` farther away than `u`.
- Take `v` from the averaging step. Let `R` be a shortest route `v = r₀, …, r_m` from `v` to `Z \ x` avoiding `u` and `x`, and let `P` be a shortest path in `G[Z]` from `r_m` to `x`, of length `k`.
- With `u`, these form a cycle `C` of order `L = m + k + 2`.

**Volume.** Every `z ∉ {u, x}` has at most 3 closed neighbours on `C \ {u, x}`, because `R` and `P` are geodesic and `Q`-vertices have at most one neighbour in `Z`. The vertex `u` contributes at most `m` and `x` at most `m + 1`. Hence `(m + k)(d + 1) + 6 ≤ 3n + 2m + 1`, which gives `m + k ≤ d` and `L ≤ d + 2`.

**Room.** If `S` is good, contains `u` and `v`, and lies in `Z ∪ {u} ∪ R`, then `|Γ \ S| ≥ d − 3 − b`. So order `ℓ` occurs whenever `|S| ≤ ℓ − 2` and `ℓ ≤ |S| + d − 3 − b`. The edge `uv` alone gives `ℓ ≥ d + 1 − b`, and `ℓ ≥ d + 2 − b` when `m ≥ 2`.

**Cases.**

1. *`L = ℓ`.* Done.
2. *`L = ℓ − 1`.* Then every vertex outside `C` has at most one neighbour on `C`, and the volume count gives `(m + k)(d − 3) ≤ n − 2`. This contradicts `ℓ ≥ d + 1 − b`.
3. *`L ≤ ℓ − 2`.* Take a largest good `S` with `C ⊆ S ⊆ Z ∪ C` and `|S| ≤ ℓ − 2`, and let `T = S ∩ Z`.
   - If `|S| = ℓ − 2`, the room bound finishes, since `d ≥ b + 5`.
   - Otherwise take a shortest ear of `T` inside `Z`, with `e` inner vertices. By maximality `ℓ ≤ |S| + e + 1`.
   - Vertices of `Q` now count at most once each, so `e(d + 1) + 3|T| ≤ 3|Z| + |Q| + 2`. With `|Q| ≥ d + b(d − 1)` this gives `e + 1 ≤ d − 3 − b`, and the room bound finishes.
4. *`L ≥ ℓ + 1`.* Then `ℓ ≤ d + 1`. Let `I` be the set of `i < m` with `r_i` adjacent to `u` or `x`.
   - Drop `r_{m−2}` and `r_{m−1}` from the count. Each neighbour in `Q` of `Z \ x` then counts at most once, and there are at least `(ℓ − 2)(d − ℓ + 2)` of these.
   - The volume count now forces `|I| ≥ b + 3`, or a contradiction outright when `m = 1`.
   - Hence some `i ∈ I` has `ℓ + b + 1 − d ≤ i ≤ ℓ − 3`. The cycle `u, r₀, …, r_i`, with `x` added if the chord goes to `x`, has order between `ℓ − d + 3 + b` and `ℓ`. Finish as in case 1 or 2, or by the room bound. ∎

## Sanity checks

All author checks enumerate vertex subsets exactly (and the independent audit separately verified 5,028 graphs including *all* qualifying graphs with `n ≤ 10`, with 0 failures; see [`REVIEW.md`](REVIEW.md)).

| Family | Graphs | Failures |
|---|---:|---:|
| all 2-connected graphs, `4 ≤ n ≤ 7`, `δ² ≥ 3n` | 6 | 0 |
| random, `n = 8–14`, `δ = ⌈√(3n)⌉` | 420 | 0 |
| circulants, `n = 5–14`, `δ = ⌈√(3n)⌉` | 53 | 0 |
| clustered (2 or 3 blobs), `n = 12, 14, 16`, degrees raised only to `⌈√(3n)⌉` | 346 | 0 |

**Leading-constant sharpness.** Kashima's family is a ring of `t` copies of `K_{3t−2}` minus an edge, with `n = t(3t − 2)` and `δ = √(3n + 1) − 2`. It misses order `3t − 1`:

- `t = 2` (`n = 8`, `δ = 3`) misses exactly `{5}`;
- `t = 3` (`n = 21`, `δ = 6`) misses exactly `{8}`;
- `t = 4` (`n = 40`, `δ = 9`) misses exactly `{11}` (checked in the independent audit).

This shows the *leading constant* `√3` cannot be lowered; a gap of just under `2` in `δ` remains open. Sharpness is checked numerically and argued in `arXiv:2608.17478`, not formalized in Lean.

## Prior art (searched 27 December 2026)

No proof, disproof, or improvement on `(1 + √7)√n` was found in the sources searched.

- **GitHub (global and per-repo).** Code search for both arXiv IDs and for the statement returns arXiv mirrors and problem catalogues. Three catalogues list the problem without a solution: `Javiops/open-lemma` (marked open), `AccelerateHumanity/open-math-swarm` (queued in `cloud/batches/c001.json`; branch `cloud/p02` holds a scouting note `work/p02/scout/c001.json` marked `"open"` with no attempt or result on any branch), and `chy4pro/automath` (mining notes only). Direct check of `FlareZ123/sniper` found only Kashima–Ozeki Conjecture 6 (an unrelated odd coloring conjecture on `k`-trees).
- **`dsj1984/whatssettled-data`.** The arXiv ID gives 0 hits; `"Kashima"` matches only tsunami records.
- **`google-deepmind/formal-conjectures`.** Its one `"Kashima"` match is a different conjecture (`arXiv:2602.19669`).
- **PALOMAR, revision 4680.** `"Kashima"` and both arXiv IDs give 0 hits. Broader queries (first page of 25 results each) show nothing relevant.
- **Web and arXiv.** Four author searches (plus six independent audit searches) found only the known papers. Note that Liu & Ning (`arXiv:2603.11662`) refuted Yin & Wu's earlier `√n` conjecture, not Kashima's `√(3n)` conjecture.

GitHub code search does not index every file, and the arXiv API was rate-limited, so very recent or unindexed work could be missed.

## Reproduce

```bash
LEAN_NUM_THREADS=1 lake env lean Dec26Conjectures/W6Kashima2ConnClaude.lean
```
