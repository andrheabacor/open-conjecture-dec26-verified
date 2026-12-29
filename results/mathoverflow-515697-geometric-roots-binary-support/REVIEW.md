# Independent review of the two convolution criteria

**30 December 2026 NZDT · Pass as a partial result.** The unrestricted question in [MathOverflow 515697](https://mathoverflow.net/questions/515697) remains unresolved here. The [report](REPORT.md) gives the precise hypotheses. The independent AI reviewer used fresh checks throughout.

**1. Kernel — pass.** SHA-256 of `D30C1.lean` before and after was `71afba248211166e525612bde31024f7f9b383e66af2fce4bd0932978d1d43cb`. Lean 4.37.0-rc1 returned zero with no warnings. Each of `D30C1.geometric_roots`, `D30C1.extremal_roots`, `D30C1.binomial_support` and `D30C1.odd_binomial_support` printed exactly `[propext, Classical.choice, Quot.sound]`. The source scan found no prohibited constructs, option changes or suppressions. Replay of the fresh module passed. A deliberately absent module failed as expected.

**2. Fidelity — pass.** The double sum matches the [post](https://api.stackexchange.com/2.3/questions/515697?site=mathoverflow&filter=withbody), including the factorial denominator and exponent $i+j+1$. The geometric family excludes zero roots and the empty product. Different indices can have the same exponent. The valuation conclusion distinguishes root values, even with multiplicities. The support theorem includes constants and allows zero roots. For odd primes its second condition applies only below the leading term.

**3. Independent arithmetic — pass.** Exact Python and SymPy checks expanded $(1-u)^j$ and integrated powers of $u$ after $t=ux$, then compared with the factorial formula and performed polynomial division over the Gaussian rationals. All 150 geometric inputs and 345 nonmonomial support cases through degree 10 had nonzero remainder. Cases can repeat across parameters. Constants and monomials divided as expected. The source's linear remainder distinguished the actual formula from a corrupted kernel with every weight equal to one. Further tests distinguished ties between different roots from repeated equal roots and checked the modular cutoff, repeated-root evaluation and support cancellations through degree 32. These finite tests are diagnostics.

**4. Prior art and significance — pass, with limited novelty.** The strongest contribution is the restriction on distinct maximal roots after reduction, which works even for a repeated maximum. [Migita's reduction](https://github.com/migita/binomial-count-meromorphic-waves/blob/5d8cd5dcfcd1c22e3df82091bf826669cfc89957/certificates/rigidity_572/proof.md) gives the degree bound. [PmM5](../../Dec26Conjectures/PmM5.lean) addresses families of degrees. The [single-root identity](https://github.com/the-omega-institute/trureturing/issues/25566) is prior work. The support theorem is a modest extension of the known binary case. Neither exact all-degree restriction appeared in the material checked.

Searches covered the question, answers and comment, Migita's paper, code and version metadata, GitHub issues, pull requests and Lean code, PALOMAR, OpenAlex, arXiv, OEIS and web indexes. Queries used the number, title, author, continuous convolution, rigidity, geometric progression and support terms. GitHub checks included the sniper problem list, the named formal-conjectures proposal and public research repository trees and account listings. The [related paper](https://doi.org/10.5281/zenodo.23091191) was checked at abstract level. It concerns waves for a fixed equation.

The trees for `lefttosolve2/open-math-agents` and `blakestone-x/math` were partially truncated. The `lean4human` listing covered the first ten pages sorted by most recent update. File names, indexes and selected texts cannot establish priority. No exhaustive full-text or private literature search, rerun of Migita's certificates, independent formalisation of the integral identity or human review was performed.

## Reproduce the kernel checks

In a POSIX shell with the repository toolchain and Mathlib available, run

```sh
out=$(mktemp -d)
mkdir -p "$out/Dec26Conjectures"
sha256sum Dec26Conjectures/D30C1.lean
LEAN_NUM_THREADS=1 lake env lean -o "$out/Dec26Conjectures/D30C1.olean" Dec26Conjectures/D30C1.lean
LEAN_NUM_THREADS=1 lake env sh -c 'export LEAN_PATH="$1:$LEAN_PATH" && leanchecker -v Dec26Conjectures.D30C1' sh "$out"
sha256sum Dec26Conjectures/D30C1.lean
```
