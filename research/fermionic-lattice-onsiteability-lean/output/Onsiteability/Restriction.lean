import Onsiteability.Disk
import Onsiteability.Propagation
import Onsiteability.Stable
import Onsiteability.Index
import Onsiteability.Phase

/-!
# One compatible restriction witness

Atlas 96, "One compatible vanishing condition", and Chavda–Kobayashi §5.1–5.3.
There is one disk family per disk, one actual circuit for each of its multiplication
defects, and an interval choice *relative to those circuits*. The interval cochain
is computed by cutoff and endpoint multiplication. The half-interval circuit used
in Δ must factor that same cochain. No index, Γ, Δ or four-phase is a free input
to a symmetry. All tests below are independent of the stable onsiteability predicate.
-/

noncomputable section
namespace Onsiteability

variable {G B : Type} [Group G] [Group B]

/-- An odd operator in the full mixed algebra. -/
def IsOdd (X : Op) : Prop := grade X = -X

/-- Endpoint changes can have odd factors, with even total parity. -/
def EndpointPair (R S : Region) (a b : U) : Prop :=
  a.val ∈ localAlg R ∧ b.val ∈ localAlg S ∧
    ((IsEven a.val ∧ IsEven b.val) ∨ (IsOdd a.val ∧ IsOdd b.val))

/-- Physical disk and optional ordinary finite matrix factors in its collar.
No ancillary symmetry action is specified in this data. -/
structure Cut where
  /-- Actual lattice cutoff, allowed to vary within a bounded collar. -/
  inside : Finset Site
  /-- Optional additional fermion and boson factors at each collar site. -/
  pad : Site → Option Device

namespace Cut
variable (d : Cut) (D : Disk) (r : ℕ)

/-- Active collar sites on the inside of the chosen cutoff. -/
def belt : Finset Site := d.inside ∩ D.collar r

/-- Only the finite matrix factors in the collar are passed to the disk calculus. -/
def net (c : Cell) (x : Site) : Region :=
  c.net x ⊔ if x ∈ d.belt D r then
    (d.pad x).elim ⊥ (fun a ↦ a.region x 1) else ⊥

/-- Geometric and dimension conditions on an ordinary stabilized cutoff. -/
def Valid : Prop :=
  D.core r ⊆ d.inside ∧ d.inside ⊆ D.outer r ∧
    ∀ x ∈ d.belt D r, ∀ a, d.pad x = some a → a.dim ≤ r

/-- Full parity of the actual disk, including any active extra modes. -/
def P (c : Cell) : U := regionParity (d.inside.sup (d.net D r c))

/-- Sites of a half-open interval in this collar. -/
def strip (s len : ℝ) : Finset Site := d.inside ∩ D.band r s len

/-- Bounded thickening for a half-interval circuit. -/
def expanded (s len : ℝ) : Finset Site := d.inside ∩ D.thick r s len

/-- Actual local algebra region at an endpoint. -/
def endRegion (c : Cell) (t : ℝ) : Region :=
  (d.inside ∩ D.cap r t).sup (d.net D r c)

/-- Full finite-ring information-flow test at every cut. The windows are longer
than the propagation radius, with the distant ends separated on the other arc. -/
def IndexOne (c : Cell) (u : U) : Prop :=
  ∀ t : ℝ, IndexOneAt ((d.belt D r).sup (d.net D r c))
    ((d.strip D r (t - buffer r) (buffer r)).sup (d.net D r c))
    ((d.strip D r t (buffer r)).sup (d.net D r c)) u

end Cut

/-- A common candidate for the disk and all its boundary representatives. -/
structure Restriction (B : Type) where
  /-- Chosen physical cutoff and collar matrix factors. -/
  cut : Cut
  /-- Restricted section lifts, on that very disk. -/
  disk : B → U
  /-- Proposed circuit representatives of their defects. -/
  boundary : B → B → Circuit

namespace Restriction
variable (a : Restriction B) (D : Disk) (r : ℕ) (F : Family G)
  {e : Extension G B} (s : Section e)

/-- Uniform disk restrictions. Equality is tested on every local operator in
the core, including odd ones, against the original periodic family. -/
def Agrees : Prop :=
  a.cut.Valid D r ∧ ∀ g,
    DiskQCA (a.cut.net D r F.cell) a.cut.inside r (a.disk g) ∧
    ∀ X ∈ localAlg ((D.core r).sup F.cell.net),
      PlaneValue F (lift s g) X (conjugate (a.disk g) X)

/-- The actual boundary defect, with the extension parity factor on the prescribed side. -/
def omegaBoundary (g h : B) : U :=
  defect s (a.cut.P D r F.cell) a.disk g h

/-- Both index layers are tested on the same defects. The same stabilized
representatives are then used in every interval restriction. -/
def BoundaryValid : Prop :=
  ∀ g h, a.cut.IndexOne D r F.cell (a.omegaBoundary D r F s g h) ∧
    ValidCircuit (a.cut.net D r F.cell) (a.cut.belt D r : Set Site) 0 r (a.boundary g h) ∧
    value (a.boundary g h) = a.omegaBoundary D r F s g h

end Restriction

/-- Choices made only after a particular disk system has been fixed. -/
structure IntervalChoice (B : Type) where
  /-- Allowed left endpoint redefinition of the circuit cutoff. -/
  adjustL : B → B → U
  /-- Allowed right endpoint redefinition of the same cutoff. -/
  adjustR : B → B → U
  /-- Distance from the left endpoint to the interior factorization point. -/
  split : ℝ
  /-- Left factor in (59). -/
  first : B → B → Circuit
  /-- Right factor in (59). -/
  last : B → B → Circuit
  /-- Left factor of the associator (45). -/
  gammaL : B → B → B → U
  /-- Right factor of the same associator. -/
  gammaR : B → B → B → U
  /-- The scalar three-cochain in the coboundary test. -/
  cochain : B → B → B → Phase

namespace IntervalChoice
variable (i : IntervalChoice B) (a : Restriction B) (D : Disk) (r : ℕ) (I : Arc) (c : Cell)

/-- The interval restriction obtained from the selected boundary circuit. -/
def interval (g h : B) : U :=
  i.adjustL g h * i.adjustR g h *
    value (cutoff (a.cut.strip D r I.start I.length) (a.boundary g h))

/-- The *computed* left half in (60). -/
def leftPart (g h : B) : U := value (i.first g h)

/-- Equation (60), with no independent phase or operator choice. -/
def deltaL : B → B → B → B → U :=
  delta a.disk (i.interval a D r I) i.leftPart

/-- Equation (57) as a product in the full unitary group. -/
def four : B → B → B → B → U :=
  nu a.disk (i.interval a D r I) i.leftPart i.gammaL

/-- Truncation and endpoint ambiguity from §5.2 and the actual interval
factorization from §5.3. Both factors have uniformly bounded circuits. -/
def Factors : Prop :=
  buffer r ≤ i.split ∧ i.split + buffer r ≤ I.length ∧ ∀ g h,
    EndpointPair (a.cut.endRegion D r c I.start) (a.cut.endRegion D r c (I.start + I.length))
      (i.adjustL g h) (i.adjustR g h) ∧
    ValidCircuit (a.cut.net D r c) (a.cut.expanded D r I.start i.split : Set Site)
      0 r (i.first g h) ∧
    ValidCircuit (a.cut.net D r c)
      (a.cut.expanded D r (I.start + i.split) (I.length - i.split) : Set Site)
      0 r (i.last g h) ∧
    i.interval a D r I g h = i.leftPart g h * value (i.last g h)

/-- The third layer vanishes on the actual factors of (45). -/
def EvenAssociators : Prop :=
  ∀ g h k, gamma a.disk (i.interval a D r I) g h k = i.gammaL g h k * i.gammaR g h k ∧
    LocalEven (a.cut.endRegion D r c I.start) (i.gammaL g h k) ∧
    LocalEven (a.cut.endRegion D r c (I.start + I.length)) (i.gammaR g h k)

/-- The prescribed Δ has the required endpoint supports. The right discrepancy
is the remaining factor of the *total* interval discrepancy. -/
def EndpointSupport : Prop :=
  ∀ g h k l, LocalEven (a.cut.endRegion D r c I.start) (i.deltaL a D r I g h k l) ∧
    LocalEven (a.cut.endRegion D r c (I.start + I.length))
      ((i.deltaL a D r I g h k l)⁻¹ *
        delta a.disk (i.interval a D r I) (i.interval a D r I) g h k l)

/-- The last layer is a coboundary as an equality of actual unitaries. -/
def Coboundary : Prop :=
  ∀ g h k l, i.four a D r I g h k l = phase (d3 i.cochain g h k l)

/-- One and the same interval choice passes every successive test. -/
def Valid : Prop :=
  i.Factors a D r I c ∧ i.EvenAssociators a D r I c ∧
    i.EndpointSupport a D r I c ∧ i.Coboundary a D r I

end IntervalChoice

/-- Vanishing for a particular normalized section. Uniform constants precede
all disks. The boundary choices precede all intervals of that disk. -/
def Vanishing {e : Extension G B} (s : Section e) (F : Family G) : Prop :=
  ∃ r : ℕ, 0 < r ∧ ∀ D : Disk, D.Large r → ∃ a : Restriction B,
    a.Agrees D r F s ∧ a.BoundaryValid D r F s ∧
    ∀ I : Arc, D.Long r I → ∃ i : IntervalChoice B, i.Valid a D r I F.cell

end Onsiteability
