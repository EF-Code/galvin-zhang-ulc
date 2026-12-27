# Ultra-log-concavity of domination polynomials of powers of paths and cycles

A complete Lean formalization of the statement of Conjecture 1.8 from
David Galvin and Yufei Zhang, arXiv:2408.12731v1 (22 August 2024).

**Status:** kernel-verified, not independently reviewed. We make no claim
of literature priority, and this does not settle the arbitrary-tree
domination unimodality conjecture.

## Reproduce

Use Lean 4.19.0 with mathlib commit c44e0c8ee63ca166450922a373c7409c5d26b00b:
```sh
lake update
lake exe cache get
lake build
```

The final declarations are `PathCycleULC.galvin_zhang_path` and
`PathCycleULC.galvin_zhang_cycle`, in PathCycleULC/Normalized.lean.
They quantify over every finite graph order n and every power ell,
including ell=0 under the adjacency conventions of the formalization.
The statement uses the actual `SimpleGraph (Fin n)` dominating-subset
count and binomial-normalized coefficients at every interior rank.
The graph distance predicates, equivalent indicator-word counts,
bounded compositions, weighted deletion identities, endpoint injection,
cycle rotation bijection, and binomial identities have all been proved.

The clean build receipt in VERIFIED_FULL_BUILD.txt records a fresh
compilation of all 18 modules against the pinned Lean/mathlib environment.
Both final theorems depend only on `propext`, `Classical.choice`,
and `Quot.sound` (standard mathematical Lean axioms). Neither uses
`sorryAx`, `admit`, a custom axiom, a finite enumeration assumption,
or an assumed graph-to-composition identity.

## Attribution and disclosure

**Human author / research director:** Emmanuel Francis. Proof discovery,
technical derivations, exact audits, manuscript drafting, and Lean
formalization were performed with OpenAI ChatGPT (Dot). The work has
not been independently reviewed. No AI model identity beyond the
service name is asserted. Human mathematical review and literature
priority checks are still encouraged.

## Module map

Core, Endpoint: TP2, bounded composition monotonicity, shifted swap.
Gap, Moment, WeightedEndpoint: exact weighted pair-deletion and
moment identities.
Cycle, Path, Sequence: abstract gap coefficient ULC, including endpoints.
Composition, Word: bounded vector counts, reversible binary-word runs.
GraphPath, PathCount: actual path domination and exact subset count.
GraphCycle, CycleCount, Rotation, MarkedCycle: cyclic distance,
marked-word gap bijection and rotation counting.
SimpleGraphs, Normalized: actual finite graph subset counts and the
binomial-normalized conjecture statements.

Manuscript: [LaTeX source](paper/galvin-zhang-ulc.tex). The named human author directed the project; ChatGPT (Dot) discovered the mathematical argument and prepared the formalization and draft. No claim of independent human mathematical discovery or review is made.

[Read the PDF manuscript](paper/galvin-zhang-ulc.pdf) · [Download the complete Lean source archive](galvin-zhang-lean-source.zip).

## Preprint and citation

Emmanuel Francis, *Ultra-Log-Concavity of Domination Polynomials of Powers of Paths and Cycles*, Diderot OA:7985133c, v1 (26 December 2026), [preprint](https://projectdiderot.com/papers/7985133c-dc0a-46f5-93c7-dead34601020). The manuscript is licensed CC BY 4.0; AI provenance and review status are explicitly disclosed. The preprint is not peer reviewed. The repository manuscript includes a later infrastructure acknowledgment; the archived Diderot v1 deposit is unchanged.
