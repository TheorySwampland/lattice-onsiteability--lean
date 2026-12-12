# PaperLib provenance

Google DeepMind, [formal-papers at 6fbdced1be1cb1154052f19f5ca64052e32dc819](https://github.com/google-deepmind/formal-papers/tree/6fbdced1be1cb1154052f19f5ca64052e32dc819/PaperLib/Analysis/CStarAlgebra), [Apache License 2.0](LICENSE). The original package used Lean 4.36.0 and Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. The selected sources import only Mathlib and each other. The upstream tree lists no package-level NOTICE.

* [FermionicFock](Analysis/CStarAlgebra/FermionicFock.lean) supplies CAR, occupation bases, the vacuum and the parity gauge. Three proof terms are specialized at explicit arguments.
* [FermionicLocalBlock](Analysis/CStarAlgebra/FermionicLocalBlock.lean) supplies Koszul block embeddings. This port also exposes `registerAmplify` and its evaluation on a configuration. Two uses of a self-adjointness identity are factored out.
* [Exact diff](port.patch) records all changes. [SHA256](SHA256) is relative to the package root. To restore upstream files separately, download the two files at the linked commit or reverse the patch on a copy.
* `Onsiteability/Locality.lean` adapts the twisted centralizer argument of [CARAlgebra](https://github.com/google-deepmind/formal-papers/blob/6fbdced1be1cb1154052f19f5ca64052e32dc819/PaperLib/Analysis/CStarAlgebra/CARAlgebra.lean#L544-L679) to a mixed algebra. That file is not in this library's import graph.
