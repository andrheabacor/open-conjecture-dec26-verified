# Independent review of the modulo-three diagonal

**Publish both checked modules together as one answer to the second question of [MO 479037](https://mathoverflow.net/questions/479037).** Neither needs a Lean change. The length-$2m$ conjecture already has a separate proof.

| Gate | Result |
|---|---|
| Kernel | Pass. Both sources matched the requested SHA-256 values before and after fresh compilation and replay. No warnings, forbidden constructs or option overrides. All seven axiom reports were within the allowed set. Both missing-module replay controls failed as intended. |
| Fidelity | Pass. The question asks for analogous integer coefficients. The fill order computes the scalar table independently. The sequential loop, endpoints, scaling, initial output, $m=1$ case and $1\le n\le m$ agree with the source for every nonzero field parameter. At $m=0$ no index qualifies. The companion works formally over $\mathbb Z[X]$. |
| Independent checks | Pass. Literal Laurent-polynomial updates agree with the scalar table for lengths 1 through 27. A stale left entry, a wrong edge multiplier, modulus two and a missing lag first break the diagonal at positions 3, 3, 4 and 5 respectively. Product and cubic checks through $z^{20}$ detect an unchanged boundary and a wrong coefficient. |
| Prior work and substance | Pass for the answer and its companion. The [prior statement](https://github.com/lefttosolve2/open-math-agents/blob/main/statements/mo-479037.lean#L53-L55) explicitly leaves out length $3m$. The reduced recurrence eliminates intermediate columns. It is a substantive but short answer. Count the companion as a related formal result only. |

The report gives the exact reindexing into [A369518](https://oeis.org/A369518) at $X=1$. The weighted diagonal is a fractional-linear transform of the unweighted one. The general cubic therefore follows algebraically from [Tao’s equation](https://mathoverflow.net/a/449471). Credit that dependence even though the companion proves the result independently with a modified-gap identity.

The public search included the problem, comments and answers, the linked OEIS records, arXiv, WRS, PALOMAR, Formal Conjectures, Left to Solve, FlareZ123/sniper problem folders and issues, alvinhhh, meta1529-dev, anaxia-research, blakestone-x, 1337isnot1337, Matthew-Eucaristo, rainwangphy and dsj1984. Also screened the 100 most recently updated public repositories each for lean4human and Ranbaixin. Some large GitHub tree listings were truncated. The relevant Left to Solve statement, proof and five matching pull requests were checked directly. No exhaustive priority determination, new bijection, analytic root selection or independent audit of the external permutation theorems is claimed.

| Module | SHA-256 |
|---|---|
| `Dec26Conjectures.D30X3` | `ec0796b478f119c59e0cd65edbafc04ab9ad8a6e9e3ca95f441b1d2a8d834ac0` |
| `Series` | `f0b5f590fe4478e256ce221c9782130090d187603cfa58b5900095a289cab726` |
