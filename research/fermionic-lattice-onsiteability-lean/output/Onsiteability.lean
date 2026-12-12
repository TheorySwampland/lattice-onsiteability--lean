import Onsiteability.Definition
import Onsiteability.Plane
import Onsiteability.Necessity
import Onsiteability.FixedScalar
import Onsiteability.Reference
import Onsiteability.Padding
import Onsiteability.Majorana
import Onsiteability.Late
import Onsiteability.WallCoefficient
import Onsiteability.CyclicScalar
import Onsiteability.DegreePrimitive
import Onsiteability.CompatiblePadding
import Onsiteability.OddCocycle
import Onsiteability.RegularNet
import Onsiteability.RegularChoice
import Onsiteability.AfterSection
import Onsiteability.SplitSpectator
import Onsiteability.TextureCancel
import Onsiteability.ImageOnsite
import Onsiteability.ImageChange
import Onsiteability.ImageSection
import Onsiteability.FixedPoint
import Onsiteability.SingleCut
import Onsiteability.CutWiden
import Onsiteability.CutOverlap
import Onsiteability.IndexClass
import Onsiteability.CutAlign
import Onsiteability.FourLayers
import Onsiteability.BeltIndex
import Onsiteability.BoundaryAssembly
import Onsiteability.SelectedInterval
import Onsiteability.CorrectionCriterion
import Onsiteability.ComputedCriterion
import Onsiteability.PhaseAmbiguity
import Onsiteability.EvenDegree
import Onsiteability.ThirdCriterion
import Onsiteability.PhaseTransfer
import Onsiteability.CommonComparison
import Onsiteability.CommonCutCriterion
import Onsiteability.ArcCorrection
import Onsiteability.IndependentArc
import Onsiteability.UniversalMeasurement
import Onsiteability.SquareTable
import Onsiteability.ShiftTable
import Onsiteability.FaceTable
import Onsiteability.TiledTable
import Onsiteability.GridTable
import Onsiteability.EdgeTable
import Onsiteability.VertexTable
import Onsiteability.GradedTable
import Onsiteability.UniformEdge
import Onsiteability.VertexClass
import Onsiteability.ParityReduction
import Onsiteability.QuantumReduction
import Onsiteability.ProgramTail
import Onsiteability.ImageLift
import Onsiteability.TwoLifts
import Onsiteability.ColumnReduction
import Onsiteability.CalculatedDisk

/-!
# Atlas 96, periodic fermionic onsiteability

The main target uses collar matrices at disk level. Necessity holds for all
finite quotients. Both implications hold for odd cyclic quotients. For general
finite quotients the physical descent leaves two disk comparisons. The
post-defect, spectator and bare circuit readings have distinct declarations.
-/

namespace Onsiteability

/-- Precisely the outstanding implication for the disk-level candidate. -/
theorem atlas96_iff_sufficiency : Atlas96 ↔ Sufficiency :=
  split_target.trans ⟨And.left,fun h ↦ ⟨h,necessity⟩⟩

end Onsiteability
