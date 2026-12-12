import Onsiteability.Parity

/-!
# The full finite-ring fermionic overlap test

Fidkowski–Po–Potter–Vishwanath, arXiv:1703.07360, equations (26) and (28),
and Shirley–Zhang–Ji–Levin, arXiv:2507.21267v1, supplement §I.
For adjacent windows we use all matrix units, including odd ones. Ordered products
of one-mode units are matrix units up to signs in the occupation basis.
We keep unnormalized traces and units: both squared overlaps acquire the same
factor. This tests equality of the two overlaps, not rationality of the index.
-/

noncomputable section
namespace Onsiteability

open CStarAlgebra
open scoped Classical InnerProductSpace

/-- All local occupations and all independent qudit labels in a region. -/
abbrev Label (R : Region) : Type :=
  (R.1 → Bool) × ((x : R.2) → Fin (level x.val + 1))

/-- Extend a local boson label with zeroes outside the finite patch. -/
def extendLabel (R : Region) (a : Label R) (x : Address) : Fin (level x + 1) :=
  if hx : x ∈ R.2 then a.2 ⟨x, hx⟩ else 0

/-- Occupied modes with their unique internal index. -/
def occupations (R : Region) (a : Label R) : Finset (Address × Fin 1) :=
  (R.1.attach.filter (fun x ↦ a.1 x)).image (fun x ↦ (x.val, 0))

/-- A basis vector of the finite physical factor with the spectator vacuum. -/
def basisVector (R : Region) (a : Label R) : Hilbert :=
  lp.single (E := fun _ : Configuration ↦ Fock) 2 (extendLabel R a)
    (fockHilbertBasis Address 1 (occupations R a))

/-- Finite trace on a physical factor. Only operators localized there are tested. -/
def patchTrace (R : Region) (X : Op) : ℂ :=
  ∑ a : Label R, inner ℂ (basisVector R a) (X (basisVector R a))

/-- The four matrix units of a single CAR mode in the occupation basis. -/
def modeUnit (x : Address) : Bool → Bool → Op
  | false, false => 1 - occupied x
  | false, true => star (create x)
  | true, false => create x
  | true, true => occupied x

/-- Ordered product basis of the full finite graded algebra. -/
def operatorUnit (R : Region) (a b : Label R) : Op :=
  (R.1.attach.toList.map (fun x ↦ modeUnit x.val (a.1 x) (b.1 x))).prod *
    (R.2.attach.toList.map (fun x ↦ spin x.val (a.2 x) (b.2 x))).prod

/-- Squared algebra overlap with a common trace convention. The two arguments
implement the inverse conjugations of the two algebras in the index ratio. -/
def overlapSq (R A B : Region) (u v : U) : ℝ :=
  ∑ a : Label A, ∑ b : Label A, ∑ c : Label B, ∑ d : Label B,
    ‖patchTrace R (star (conjugate u⁻¹ (operatorUnit A a b)) *
      conjugate v⁻¹ (operatorUnit B c d))‖ ^ 2

/-- The two sides of the cut carry equal information flow, including odd modes.
The geometry and cut separation are imposed by the disk witness. -/
def IndexOneAt (R A B : Region) (u : U) : Prop :=
  overlapSq R A B u 1 = overlapSq R A B 1 u

theorem indexOneAt_identity (R A B : Region) : IndexOneAt R A B 1 := rfl

theorem modeUnit_mem {R : Region} {x : Address} (hx : x ∈ R.1) (a b : Bool) :
    modeUnit x a b ∈ localAlg R := by
  have hc := create_mem hx
  have hn : occupied x ∈ localAlg R := mul_mem hc (star_mem hc)
  cases a <;> cases b
  · exact sub_mem (one_mem _) hn
  · exact star_mem hc
  · exact hc
  · exact hn

theorem operatorUnit_mem (R : Region) (a b : Label R) : operatorUnit R a b ∈ localAlg R := by
  refine mul_mem ?_ ?_
  · apply list_prod_mem
    intro X h
    obtain ⟨x, _, rfl⟩ := List.mem_map.mp h
    exact modeUnit_mem x.property _ _
  · apply list_prod_mem
    intro X h
    obtain ⟨x, _, rfl⟩ := List.mem_map.mp h
    exact spin_mem x.property _ _

end Onsiteability
