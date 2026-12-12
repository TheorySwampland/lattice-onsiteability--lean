# Atlas 96 · Fermionic lattice onsiteability

[Statement review](Statement.md) · [Proof map](Mapping.md) · [Dependency provenance](PaperLib/README.md) · [Lean entry](Onsiteability.lean)

This package contains an independent **statement candidate** and reusable proofs. `Onsiteability.Atlas96` is a proposition. A type check or an axiom report for that proposition does not constitute a proof of the equivalence.

[The equivalence for all finite odd-order quotients](Onsiteability/OddOrderResult.lean) and [necessity for all finite quotients](Onsiteability/Necessity.lean) have been proved. [The actual scalar disk construction](Onsiteability/ScalarResult.lean) reduces the remaining general direction to the [graded disk comparison](Matching.md). The named module `Onsiteability.OddOrderResult` is the latest independent entry point.

## Build

The toolchain is `leanprover/lean4:v4.37.0-rc1`. The [manifest](lake-manifest.json) pins Mathlib to `31ce06eaadf4a200c0e1407c5f10953cf606b8f8` and records each inherited dependency. The only bundled third-party Lean modules are the [PaperLib and TauCeti excerpts](PaperLib/README.md). No challenge, solution placeholder, private comparator package, or manuscript source is imported.

With elan installed, enter this directory. For an independent checkout without a shared cache, use the checked-in manifest to fetch dependencies, obtain the Mathlib cache and build the package.

```sh
export LEAN_NUM_THREADS=1
lake exe cache get
lake build Onsiteability
lake env lean AuditStatement.lean
lake env lean AuditFoundation.lean
lake env lean AuditNecessity.lean
lake env lean AuditScalar.lean
lake env lean AuditRegular.lean
lake env lean AuditDescent.lean
lake env lean AuditConvention.lean
lake env lean AuditTiming.lean
lake env lean AuditSection.lean
lake env lean AuditSplitSpectator.lean
lake env lean AuditFixedScalar.lean
lake env lean AuditFullScalar.lean
lake env lean AuditSpatial.lean
lake env lean AuditDegree.lean
lake env lean AuditCyclic.lean
lake env lean AuditIndex.lean
lake env lean AuditTensor.lean
lake env lean AuditCollar.lean
lake env lean AuditOdd.lean
lake env lean AuditRegularChoice.lean
lake env lean AuditTexture.lean
lake env lean AuditGradient.lean
lake env lean AuditImage.lean
lake env lean AuditPack.lean
lake env lean AuditFixedImage.lean
lake env lean AuditImageChange.lean
lake env lean AuditIncrement.lean
lake env lean AuditCut.lean
lake env lean AuditSingleCut.lean
lake env lean AuditSegment.lean
lake env lean AuditCutOverlap.lean
lake env lean AuditClassification.lean
lake env lean AuditAlignment.lean
lake env lean AuditBlock.lean
lake env lean AuditFourLayers.lean
lake env lean AuditBelt.lean
lake env lean AuditBoundary.lean
lake env lean AuditIntervalGeometry.lean
lake env lean AuditCorrectionCriterion.lean
lake env lean AuditEndpointGeometry.lean
lake env lean AuditPentagon.lean
lake env lean AuditThirdLayer.lean
lake env lean AuditThirdCriterion.lean
lake env lean AuditCommonDisk.lean
lake env lean AuditLiftIndex.lean
lake env lean AuditCutoffFour.lean
lake env lean AuditEvenLift.lean
lake env lean AuditCommonCut.lean
lake env lean AuditLiftDegree.lean
lake env lean AuditCompleteCut.lean
lake env lean AuditDiskComparison.lean
lake env lean AuditDiskTable.lean
lake env lean AuditSquareTable.lean
lake env lean AuditRimShift.lean
lake env lean AuditShiftTable.lean
lake env lean AuditFaceTable.lean
lake env lean AuditTorusMove.lean
lake env lean AuditTiledTable.lean
lake env lean AuditGridTable.lean
lake env lean AuditGridCircuit.lean
lake env lean AuditAmbientFlow.lean
lake env lean AuditEdgeTable.lean
lake env lean AuditVertexTable.lean
lake env lean AuditVertexFactor.lean
lake env lean AuditGradedTable.lean
lake env lean AuditFourLabels.lean
lake env lean AuditUniformEdge.lean
lake env lean AuditUniformVertex.lean
lake env lean AuditVertexClass.lean
lake env lean AuditBlockExtraction.lean
lake env lean AuditParityReduction.lean
lake env lean AuditExplicitControl.lean
lake env lean AuditControlAssembly.lean
lake env lean AuditQuantumReduction.lean
lake env lean AuditProgramTail.lean
lake env lean AuditScalarImage.lean
lake env lean AuditResetDensity.lean
lake env lean AuditResetWindow.lean
lake env lean AuditControlVariation.lean
lake env lean AuditOddCyclic.lean
lake env lean AuditMeasuredGrade.lean
lake env lean AuditMeasuredScalar.lean
lake env lean AuditLiftedReduction.lean
lake env lean AuditCalculatedDisk.lean
lake env lean AuditSectorReading.lean
lake env lean AuditScalarSectors.lean
lake env lean AuditScalarLayout.lean
lake env lean AuditPlaneRegisters.lean
lake env lean AuditScalarCore.lean
lake env lean AuditDensityTrial.lean
lake env lean AuditOddOrderResult.lean
lake env lean AuditResult.lean
shasum -a 256 -c PaperLib/SHA256
```

On the shared host the existing matching Mathlib and dependency checkouts can be selected with a local `.lake/package-overrides.json`. This file is deliberately absent from Git. The checked-in lock is authoritative. Do not regenerate it to select the cache. The unit's incremental tool `../draft/serial` writes only local Lean build products and requires the inputs in import order. It checks ordinary local imports with Python 3 before loading the cache and passes `-M 2048` to each Lean process. Use a fresh basename for each new module. Each audit imports the compiled declarations from a fresh process.

## Scope

The bundled sources retain the upstream Apache-2.0 license and change history. For external dependencies see the exact revisions in the manifest and their licenses, including [Mathlib](https://github.com/leanprover-community/mathlib4/blob/31ce06eaadf4a200c0e1407c5f10953cf606b8f8/LICENSE). No release license for the Owner's work or the input manuscripts is granted here.
