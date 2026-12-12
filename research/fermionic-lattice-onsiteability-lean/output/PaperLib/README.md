# PaperLib provenance

Google DeepMind, [formal-papers at 6fbdced1be1cb1154052f19f5ca64052e32dc819](https://github.com/google-deepmind/formal-papers/tree/6fbdced1be1cb1154052f19f5ca64052e32dc819/PaperLib/Analysis/CStarAlgebra), [Apache License 2.0](LICENSE). The original package used Lean 4.36.0 and Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. The selected modules import Mathlib and the local excerpts listed below. The upstream tree lists no package-level NOTICE.

* [FermionicFock](Analysis/CStarAlgebra/FermionicFock.lean) supplies CAR, occupation bases, the vacuum and the parity gauge. Three proof terms are specialized at explicit arguments.
* [FermionicLocalBlock](Analysis/CStarAlgebra/FermionicLocalBlock.lean) supplies Koszul block embeddings. This port also exposes `registerAmplify` and its evaluation on a configuration. Two uses of a self-adjointness identity are factored out.
* [Exact diff](port.patch) records the changes to those two C* modules. To restore their upstream files separately, download the two files at the linked commit or reverse the patch on a copy.
* [SubsetInclusion](Order/MobiusInversion/SubsetInclusion.lean) reuses [lines 57–219](https://github.com/google-deepmind/formal-papers/blob/6fbdced1be1cb1154052f19f5ca64052e32dc819/PaperLib/Order/MobiusInversion/SubsetInclusion.lean#L57-L219) unchanged with a new header and reduced imports. The [entire original](../../draft/upstream/SubsetInclusion.lean) has SHA-256 `58d636e2b8748ec6580d4a922ca50dd9f568bc6760c58a06a237c3c42143abdb`. We use `Finset.sum_powerset_mobius_iff` with integer coefficients.
* [SHA256](SHA256) is relative to the package root and covers both licenses and all eight compiled modules.
* `Onsiteability/Locality.lean` adapts the twisted centralizer argument of [CARAlgebra](https://github.com/google-deepmind/formal-papers/blob/6fbdced1be1cb1154052f19f5ca64052e32dc819/PaperLib/Analysis/CStarAlgebra/CARAlgebra.lean#L544-L679) to a mixed algebra. That file is not in this library's import graph.

## Finite matrix decomposition

[FiniteDimensional.lean](https://github.com/google-deepmind/formal-papers/blob/6fbdced1be1cb1154052f19f5ca64052e32dc819/PaperLib/Analysis/CStarAlgebra/FiniteDimensional.lean) is from the same Google DeepMind revision. We kept the [unaltered source](../../draft/upstream/FiniteDimensional.lean) for review. The unit uses the following split to limit repeated elaboration, retain the original proofs, and expose the corner constructions to later modules.

* [FiniteProjection](Analysis/CStarAlgebra/FiniteProjection.lean) contains lines 52–346 on idempotents, semisimplicity and minimal projections.
* [FiniteUnits](Analysis/CStarAlgebra/FiniteUnits.lean) contains lines 348–591 on orthogonal partitions and the construction of matrix units.
* [FiniteSimple](Analysis/CStarAlgebra/FiniteSimple.lean) contains lines 593–698 on simple matrix blocks.
* [FiniteCorner](Analysis/CStarAlgebra/FiniteCorner.lean) contains lines 700–878 on minimal central corners. The general product theorem and the examples after it are unnecessary here.

The original import of TauCeti uses [the revision recorded in the upstream manifest](https://github.com/google-deepmind/formal-papers/blob/6fbdced1be1cb1154052f19f5ca64052e32dc819/lake-manifest.json#L6-L14). [TauCeti/Projection](TauCeti/Projection.lean) retains the two required proofs from [Projection.lean lines 48–75](https://github.com/TauCetiProject/TauCeti/blob/d91980bdc255e6e50506be147ad9bcb88eb9fcc0/TauCeti/Analysis/CStarAlgebra/ContinuousFunctionalCalculus/Projection.lean#L48-L75), including the source copyright header. See the [complete original](../../draft/upstream/Projection.lean) and its [Apache 2.0 license](TauCeti/LICENSE). TauCeti at this revision used the same Mathlib commit as PaperLib.

[port-finite.py](../../draft/upstream/port-finite.py) verifies the two source hashes and recreates the five files. It adjusts imports, section boundaries and helper visibility. The [audit](../../work/check/classification.log) includes the actual imported lemmas and the new classification in the pinned environment.
