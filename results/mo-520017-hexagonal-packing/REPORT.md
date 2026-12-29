# Points that no hexagonal packing can cover: N <= 35 (MathOverflow 520017)

## Verdict: PARTIAL
The question is not solved. The exact value of N is still unknown. This note improves the best upper bound I could find by one,
from N <= 36 to **N <= 35**, with a complete proof checked by Lean 4.

## The question
[MathOverflow 520017](https://mathoverflow.net/questions/520017) asks for the largest N such that *every* set of N points in the plane
can be covered by a hexagonal packing of unit disks (moved and turned freely). The question itself quotes 10 <= N <= 50.
It also asks what happens if the disks may be rescaled. **That second part is not addressed here.**
On 29 December 2026 the question had no answers and no comments.

## What is proved
Namespace `Dec26.NightN10`, file `NightN10.lean`.

| Theorem | Plain meaning |
|---|---|
| `witness_not_coverable` | One explicit set of 36 points is not covered by any moved and turned hexagonal packing of closed unit disks. A cover by open disks would also be a cover by closed disks, so open disks fail too. |
| `witness_card` | The set has exactly 36 different points. |
| `hexagonal_cover_le` | If every set of N points can be covered, then N <= 35. |
| `centre_dist` | Check of the definition: two different disk centres are at least 2 apart, so the disks do not overlap. |

**The points.** (a, b) stands for (a + b w)/65536 with w = (1 + i sqrt 3)/2:

(0,0) (-23542,-19213) (26752,-42341) (40075,-6955) (-1984,38043) (-41301,30466) (30919,15868) (-24849,47571) (-46276,13533)
(-3752,-39207) (43958,-37764) (12357,-22696) (21958,-5906) (1214,19046) (-21208,17677) (-14321,-8121) (40212,52788) (-67625,89458)
(-82006,2500) (16942,-87913) (92477,-56833) (20412,9073) (-14865,30203) (-29599,9593) (-3429,-24274) (27480,-24595) (56610,51935)
(-70625,106735) (-100259,14030) (8662,-98063) (105612,-74637) (36084,71472) (-87152,100958) (-89947,-9076) (31562,-106567) (109454,-56786)

**How the proof works.** Up to the symmetries of the packing, a placement is a direction in a 60 degree sector and an offset in a small
parallelogram. A certificate cuts this three-dimensional region into 610,502 boxes (273 direction slices). For each box it names one of the
36 points that lies in a gap between the disks for every placement in the box. Lean proves that this box test is sound, and its kernel
evaluates the certificate (`decide +kernel`; no `native_decide`).

## Known bounds and credit (checked 29 December 2026)

| Source | What it gives for this question |
|---|---|
| CCCG 2011 (Okayama, Kiyomi, Uehara) and CCCG 2012 (Aloupis, Hearn, Iwasawa, Uehara), quoted in the question | N >= 10; 53 and later 50 points that no disjoint unit disks cover, so N <= 49. The 2012 paper also reports a 45-point set found by computer. |
| [arXiv 2612.13642](https://arxiv.org/abs/2612.13642) (Bundo, Nakai) | N >= 12 (moving the packing is enough) and N <= 42. If the packing may move but not turn, 18 points are enough to fail. |
| [arXiv 2612.16399](https://arxiv.org/abs/2612.16399) (Perrault) | N >= 12 |
| [erikmalk/unit-disk-cover](https://github.com/erikmalk/unit-disk-cover) (Malkemus) | 38 points that no disjoint unit disks cover, so N <= 37 |
| [dbenbenn/dots-and-coins](https://github.com/dbenbenn/dots-and-coins) (Benbennick, 25 December 2026) | **Exactly this question**, under the name sigma_rotlat: **14 <= N <= 36**, both with Lean proofs ([14 points](https://prove2.me/theorems/09ae408a-5753-5392-9cd6-81614c23b1ad), [37 points](https://prove2.me/theorems/8469c9b1-764a-5f55-8fdf-a64989c35fbb)) |

With the present result the range becomes **14 <= N <= 35**. The lower bound is Benbennick's, not mine; I did not recheck its proof.
The method (numerical search for a point set, then boxes over all placements) is not new either: Benbennick's 37 points were found and
proved in a similar way. The new content is the 36-point set and its proof. I found no earlier N <= 35, but "not found" does not mean "first".

Do not confuse N with the number for *arbitrary* disjoint unit disks. [Radioheading/unit-disk-cover](https://github.com/Radioheading/unit-disk-cover)
claims that any 17 points can be covered in that wider sense. That claim does not give N >= 17.

## Limits
- Only the upper bound moved, and only by one.
- 36 is not claimed to be the smallest possible size. A smaller set may well exist.
- The margin is thin: at the best placement the worst point is at distance about 1.00027 from the nearest centre (squared 1.00053).
- The set was found by numerical search. The proof does not depend on that search, only on the integer coordinates above.
- The theorem is about the rigid hexagonal packing only. It says nothing about arbitrary disjoint disks.

## Checks
- Lean (v4.37.0-rc1 with Mathlib): exit 0, no warnings, 327 seconds, 1.77 GB. All four theorems use only `propext`, `Classical.choice`, `Quot.sound`.
- Kernel replay: `leanchecker` replayed the freshly compiled module and exited 0 (imported Mathlib modules were trusted).
- Independent Python, written from the definition and using none of the certificate: branch and bound over all placements excludes the
  36 points (4,085,228 boxes, floating point with a safety margin of 1e-9). A separate random-start minimiser gives the same smallest worst distance, 1.000267.
- Positive control: the same program excludes Benbennick's 37 points (384,806 boxes).
- Negative controls: it finds covering placements for the 36 points scaled by 0.999 and by 1.02. For each of the 36 ways to leave out one point it
  also finds a covering placement (numerically), so no point of this set can simply be dropped.

## Not checked
- The proofs behind the other bounds in the table.
- Whether a set of 35 or fewer points works, and the rescaling part of the question.
- Social media, private notes and sites that do not allow automated reading. No mathematician has reviewed this note.

## Reproduce
`lake env lean NightN10.lean` inside a Lean v4.37.0-rc1 project with Mathlib (about 2 GB of memory and 6 minutes).
Options used in the file: `maxRecDepth 100000` (deep certificate trees) and `Elab.async false` (lower memory).
