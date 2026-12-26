# Written on the Wall II — Conjecture 28 Disproof in Lean 4

Formalization of the disproof of **Written on the Wall II, Conjecture 28** (`WrittenOnTheWallII.GraphConjecture28.conjecture28`) from [google-deepmind/formal-conjectures](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/WrittenOnTheWallII/GraphConjecture28.lean) in Lean 4 (`v4.36.0`).

## Statement

WOWII Conjecture 28 claimed that for every finite connected simple graph $G$,

$$b(G) \ge \mathrm{dist}_{\min}(A) + \mathrm{dist}_{\min}(M)^{1/4},$$

where $b(G)$ is the order of a largest induced bipartite subgraph, $A$ and $M$ are the sets of vertices of minimum and maximum degree, and $\mathrm{dist}_{\min}(X)$ is the minimum distance between two distinct vertices of $X$.

The theorem `WrittenOnTheWallII.GraphConjecture28.conjecture28` proves the negation of this claim.

## Counterexample & Proof Overview

Take the $8$-vertex graph on `Fin 8` whose edges consist of two vertex-disjoint $K_4$ cliques $\{0, 2, 4, 6\}$ and $\{1, 3, 5, 7\}$ together with cross edges between $\{0, 1, 2, 3\}$ and $\{6, 7\}$:

- **Connectivity**: Every vertex reaches $6$ in at most $2$ steps.
- **Minimum and maximum degree sets**: Vertices $4, 5$ have degree $3$ ($\delta(G) = 3$, $A = \{4, 5\}$), vertices $0, 1, 2, 3$ have degree $4$, and vertices $6, 7$ have degree $5$ ($\Delta(G) = 5$, $M = \{6, 7\}$).
- **Distances**: $4$ and $5$ are non-adjacent and share no common neighbor, so $\mathrm{dist}(4, 5) \ge 3$ and $\mathrm{dist}_{\min}(A) \ge 3$. Vertices $6$ and $7$ are non-adjacent, so $\mathrm{dist}(6, 7) \ge 2$ and $\mathrm{dist}_{\min}(M) \ge 2$. Thus $\mathrm{dist}_{\min}(A) + \mathrm{dist}_{\min}(M)^{1/4} \ge 3 + 2^{1/4} > 4$.
- **Largest induced bipartite subgraph**: Any $2$-coloring of an induced subgraph is injective on each $K_4$ clique, so an induced bipartite subgraph has at most $2 + 2 = 4$ vertices, giving $b(G) \le 4 < 3 + 2^{1/4}$.

## Verification

- **Toolchain**: `leanprover/lean4:v4.36.0`, Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`
- **Build**: `lake build` compiles `Solution` with 0 errors, 0 warnings, and 0 `sorry`
- **Axioms**: `propext`, `Classical.choice`, `Quot.sound` only
- **Statement fidelity**: `set_option pp.all true` output for `SimpleGraph.largestInducedBipartiteSubgraphSize`, `SimpleGraph.b`, and `WrittenOnTheWallII.GraphConjecture28.conjecture28` matches `Challenge.lean` identically

## References

- E. DeLaViña, *Written on the Wall II: Conjectures of Graffiti.pc*, Conjecture 28: https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/index.html
- `google-deepmind/formal-conjectures`: https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/WrittenOnTheWallII/GraphConjecture28.lean

## Contributions and license

- Project lead: 洪浩淼 (Hong Haomiao)
- License: Apache-2.0

Hong Haomiao directed the project and maintains the repository. Gemini Neon generated and debugged the Lean proofs. Codex reviewed the metadata, recompiled the Lean files and checked the target signatures and axioms. The intentional placeholders in `Challenge.lean` specify the comparison targets.
