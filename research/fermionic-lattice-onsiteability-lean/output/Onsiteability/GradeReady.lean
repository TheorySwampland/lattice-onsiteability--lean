import Onsiteability.GradeVolume

/-! # Uniform room for cropping, the measured cap and the recoded frame -/

noncomputable section
namespace Onsiteability.Face
open Plaquette.Round
variable {G : Type} [Group G] {f : Family G} {D : Disk} {n a d i j p b k r m q l : ℕ}

structure GradeReady (s : GradeScale) (B : Type) (D n a d m k r : ℕ) : Prop where
  sized : s.Sized (diskCost n a d (relativeCost n m)) (wordCost n a d) (2*n*d) (gradeWidth n a d)
  allows : s.Allows (diskCost n a d (relativeCost n m)) (wordCost n a d) (2*n*d) r
  frame : GradeRoom B D r (initialCost n) k (diskCost n a d (relativeCost n m))
    s.endWidth (rimPrice n a d (relativeCost n m)) (margin s.crop)
  cap : wide s.slack+8*(initialCost n*initialCost n)+8*(2*(2*n*d)) ≤ margin r
  pitch : 2*(2*n*d) ≤ r

theorem grade_ready (B : Type) (D n a d m k : ℕ) :
    ∃ (s : GradeScale) (R : ℕ), ∀ r ≥ R, GradeReady s B D n a d m k r := by
  let j := diskCost n a d (relativeCost n m)
  let h := wordCost n a d
  let p := 2*n*d
  obtain ⟨s,h₀⟩ := GradeScale.exists_size j h p (gradeWidth n a d)
  obtain ⟨l,t⟩ := grade_room B D (initialCost n) k j s.endWidth (rimPrice n a d (relativeCost n m))
    (margin s.crop)
  refine ⟨s,l + (s.crop + j*j + h + rimRoom j h p + rimDepth j h p + s.endWidth) +
    (wide s.slack+8*(initialCost n*initialCost n)+8*(2*p)) + 2*p,fun r hr ↦ ?_⟩
  have : r ≤ margin r := by unfold margin; omega
  have e : s.Allows j h p r := by constructor <;> omega
  refine ⟨h₀,e,t _ (by omega),?_,?_⟩
  · change wide s.slack+8*(initialCost n*initialCost n)+8*(2*p) ≤ margin r
    omega
  change 2*p ≤ r
  omega

end Onsiteability.Face
