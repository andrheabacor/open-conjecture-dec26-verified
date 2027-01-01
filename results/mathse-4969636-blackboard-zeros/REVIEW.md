# Independent audit of the blackboard maximum

**All four checks passed on 1 January 2027.** The theorem gives the exact maximum for every starting size in [Math.SE 4969636](https://math.stackexchange.com/questions/4969636). The empty board is covered as well.

**Kernel.** SHA-256 of the source before compilation and after replay was `d509afcbca71da908f51192bc5302b21e4da16f8db63fe7c687f97e82e323592`. Lean 4.37.0-rc1 compiled the file without warnings. The printed axioms for `N1P2.upper`, `N1P2.lower` and `N1P2.maximum_zeros` were exactly propext, Classical.choice and Quot.sound. No forbidden declarations or option changes were found. With the fresh object directory first on LEAN_PATH, leanchecker rejected a missing control module and successfully replayed Dec26Conjectures.N1P2. No previous verification result was reused.

**Meaning.** The start is the multiset range 0 through n−1 shifted up by one. Two occurrences are consumed even if their values agree. Ordering a ≤ b makes 2(b−a) exactly 2|a−b|. Nonnegativity is preserved. Each reachability constructor describes finite play, and adjoining the untouched entries permits every move on a larger board. Concatenation gives arbitrary finite plays and reflexivity allows no moves. Counting zeros in the resulting multiset tests simultaneous presence. Both attainment and the bound over all reachable boards are explicit.

**Independent computation.** Breadth-first search exhausted sorted boards of total at most 64 reachable from each start n = 0 through 7. The maxima were 0, 0, 0, 2, 3, 3, 4, 6. The total never decreases, so paths cannot leave and re-enter the search region. The parity and last-merge argument in the report rules out improvement even above 64. For n = 3 a cap of 15 prevented two zeros and 16 allowed them.

A separate move generator used the six base plays from the proof, the reflection construction and a smallest-pairs-first merge order. An occurrence counter consumed both inputs before adding the outputs. It confirmed the formula for 0–256, 511–514, 1023–1026 and 4095–4098. Invalid plays using a missing occurrence or a missing zero were rejected. Omitting the last merge at n = 7 left only five zeros. These checks supplement the unrestricted theorem.

**Prior art.** The public Stack Exchange API returned the question, 16 comments, no answers and no linked questions. Its revisions and timeline show closure and reopening. None of six related posts posed this move. Search terms included 4969636, the title, 641214, blackboard, chalkboard, zeroes, twice the absolute difference, and variants in German, Russian and Spanish. Searches covered olympiad collections, indexed AoPS results, arXiv, OEIS names, PALOMAR, GitHub project trees, code, issues and pull requests. The [German Olympiad solution, pp. 54–55](https://www.fvstein.de/fileadmin/redaktion/Lernen/Mathematisch-naturwissenschaftlich/Mathematik/0_Dateien/MO641_Loesungen_und_Aufgaben_5-12.pdf#page=54) gives n = 6 and the parity obstruction. The recursive construction for every n requires additional work. No general solution or immediate standard theorem was located.

Public API access cannot exclude deleted content. Two large GitHub trees were truncated, the lean4human listing covered the 500 most recently updated repositories, and the searches cannot exclude unindexed or differently worded work. No priority claim follows.

To reproduce the Lean check from the project root, use a fresh directory for the object and put it first on the search path for replay. For example, in a POSIX shell with Lean and the project dependencies installed, run

```sh
out=$(mktemp -d)
mkdir -p "$out/Dec26Conjectures"
lake env lean -o "$out/Dec26Conjectures/N1P2.olean" Dec26Conjectures/N1P2.lean
lake env sh -c 'LEAN_PATH="$1:$LEAN_PATH" leanchecker -v Dec26Conjectures.N1P2' sh "$out"
```
