import Onsiteability.CapScore
import Onsiteability.UniversalMeasurement

/-!
# Comparing the digitized boundary with the measured third obstruction

Only the degree of each interval unitary is prescribed on a column.
The disk degree on the cap is allowed to depend on the input. It cancels.
-/

noncomputable section
namespace Onsiteability.Plaquette
open Density Density.Texture

variable {B L I : Type} [Group B] [MulAction B L] [Fintype I]
  {F : Mask} {l h : ℤ} {S : Finset Point} {R T : Region}
  {e a b : B → Bits L} {c : B → B → Bits L}

theorem degree_of_columns {D : B → U} {C : B → B → U}
    (p : Resolution T I) (x : I → Config L)
    (u : Degree.Lifts e a b c) (o : L) (q : Column F l h) (m : l ≤ h)
    (left : lower l ∈ S) (right : upper h ∉ S) (d : ℕ)
    (disk : ∀ g i, ∃ j z, x j = g⁻¹ • x i ∧ conjugate (D g) (p.P j) = p.P i ∧
      ColumnGrade R (p.P j) (D g) z)
    (arc : ∀ g k i, conjugate (C g k) (p.P i) = p.P i ∧
      ColumnGrade R (p.P i) (C g k) (score F d S c g k (x i)))
    (g j k : B) :
    EndDegree R (gamma D C g j k) (Multiplicative.ofAdd (Degree.strong o c g j k)) := by
  apply ColumnGrade.full p
  intro i
  obtain ⟨w,z,e,t,v⟩ := disk g i
  have y := ColumnGrade.associator t v (arc (g*j) k i).1 (arc j k w).1
    (arc g (j*k) i).1 (arc g j i).2 (arc (g*j) k i).2 (arc j k w).2 (arc g (j*k) i).2
  rw [e,score_gamma u o q m left right,neg_bit] at y
  exact y

theorem binary_additive (ρ : B → B → Bit) (g j k : B) :
    (binaryBoundary ρ g j k).toAdd =
      d₂ Density.trivial (fun i j ↦ -(ρ i j).toAdd) g j k := by
  simp only [binaryBoundary,toAdd_mul,toAdd_inv,d₂,Density.trivial,end_id]
  abel

theorem third_zero {D : B → U} {C : B → B → U} (u : Degree.Lifts e a b c) (o : L)
    (v : ∃ ρ, ∀ g j k, EndDegree R (gamma D C g j k) (binaryBoundary ρ g j k))
    (r : ∀ g j k, EndDegree R (gamma D C g j k) (Multiplicative.ofAdd (Degree.strong o c g j k))) :
    Degree.StrongZero c := by
  obtain ⟨ρ,z⟩ := v
  apply (u.test o).mpr
  refine ⟨fun i j ↦ -(ρ i j).toAdd,fun g j k ↦ ?_⟩
  rw [← binary_additive]
  exact congrArg Multiplicative.toAdd ((r g j k).unique (z g j k))

end Onsiteability.Plaquette
