# Independent review of the uniform acyclic list edge colouring bound

**All four gates passed. Publish as a partial result.** Use `D30A7List.lean` alone. It allows a separate list per edge and gives the common-palette result by taking every list to be the entire palette. The ordinary proof is independently verified but redundant. No Lean change is required.

1. **Kernel passed.** On byte-identical copies under their intended module names I compiled both modules and replayed each newly generated object with leanchecker. All four commands exited zero. No compiler warnings, forbidden constructs or nonstandard axioms appeared. The only option sets `Elab.async` to false. Both hashes matched before and after. No earlier compiler or audit logs were used as verification.
2. **Fidelity passed.** The five reference definitions match the pinned Formal Conjectures source, with the public copies equivalent by reflexivity. For a finite simple graph with maximum degree at most $d+1$, $d\ge1$, the list minimum is $d+1+\lfloor d(2d+\lfloor(d+1)/2\rfloor)/(d+1)\rfloor$. The extension theorem requires a sufficiently large finite palette and symmetric lists, with the size minimum only on new edges. It preserves every old colour. [Conjecture 1](https://people.math.ethz.ch/~sudakovb/acyclic.pdf#page=2) remains beyond this result.
3. **Independent checks passed.** Exact arithmetic and graph-extension tests, including rejection controls, passed. The graph checker enumerates old colourings, searches new assignments and removes leaves in each two-colour graph. The report gives the sample limits. The finite tests do not prove the universal theorem.
4. **Substance and prior art passed.** The second-edge capacity estimate strengthens the topological transversal argument and works for lists with fixed old colours. The result improves the [established four-times bound](https://doi.org/10.1016/j.ejc.2013.02.007). No established all-degree improvement dominating this result was identified. The report separates publication, disputed proof steps, withdrawals and asymptotic claims. Avoid any claim of a best asymptotic constant or an improvement at every individual degree.

The search included Sniper's problem tree and issues, Formal Conjectures, Open Math Agents, alvinhhh, meta1529-dev, anaxia-research, blakestone-x, 1337isnot1337, Matthew-Eucaristo, rainwangphy, dsj1984, lean4human and Ranbaixin. The Open Math Agents and blakestone-x trees were truncated. Search coverage is incomplete. I did not referee external proofs, replay third-party counterexamples, establish priority, verify separate recolouring experiments, or test optimality.

| Audited module | SHA-256 |
|---|---|
| D30A7List | `b41a89297ac5fe59b307874d27cc166a971afa3b992d548cd4f61aeb97629be6` |
| D30A7 | `2b13899a9c3b91f0826cfac9cc150e85d137050b0572a3b8f4b20a236b099e39` |

