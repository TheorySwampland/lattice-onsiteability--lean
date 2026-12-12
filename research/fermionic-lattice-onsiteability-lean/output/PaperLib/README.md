# PaperLib provenance

Google DeepMind, [formal-papers at 6fbdced1be1cb1154052f19f5ca64052e32dc819](https://github.com/google-deepmind/formal-papers/tree/6fbdced1be1cb1154052f19f5ca64052e32dc819/PaperLib/Analysis/CStarAlgebra), [Apache License 2.0](LICENSE). The original package used Lean 4.36.0 and Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. The selected sources import only Mathlib and each other. The upstream tree lists no package-level NOTICE.

* [FermionicFock](Analysis/CStarAlgebra/FermionicFock.lean) supplies CAR, occupation bases, the vacuum and the parity gauge. Three proof terms are specialized at explicit arguments.
* [FermionicLocalBlock](Analysis/CStarAlgebra/FermionicLocalBlock.lean) supplies Koszul block embeddings. This port also exposes `registerAmplify` and its evaluation on a configuration. Two uses of a self-adjointness identity are factored out.
* [Exact diff](port.patch) records the changes to those two C* modules. To restore their upstream files separately, download the two files at the linked commit or reverse the patch on a copy.
* [SubsetInclusion](Order/MobiusInversion/SubsetInclusion.lean) reuses [lines 57–219](https://github.com/google-deepmind/formal-papers/blob/6fbdced1be1cb1154052f19f5ca64052e32dc819/PaperLib/Order/MobiusInversion/SubsetInclusion.lean#L57-L219) unchanged with a new header and reduced imports. The [entire original](../../draft/upstream/SubsetInclusion.lean) has SHA-256 `58d636e2b8748ec6580d4a922ca50dd9f568bc6760c58a06a237c3c42143abdb`. We use `Finset.sum_powerset_mobius_iff` with integer coefficients.
* [SHA256](SHA256) is relative to the package root and covers the license and all three compiled modules.
* `Onsiteability/Locality.lean` adapts the twisted centralizer argument of [CARAlgebra](https://github.com/google-deepmind/formal-papers/blob/6fbdced1be1cb1154052f19f5ca64052e32dc819/PaperLib/Analysis/CStarAlgebra/CARAlgebra.lean#L544-L679) to a mixed algebra. That file is not in this library's import graph.
