import Onsiteability.GradedAngles

/-! # Choose every grading and belt width before the macroscopic radius -/

noncomputable section
namespace Onsiteability.Face

open Plaquette.Round

structure GradeScale where
  inset : ℕ
  slack : ℕ
  crop : ℕ
  depth : ℕ
  belt : ℕ
  endWidth : ℕ

namespace GradeScale
variable {j k p b r : ℕ} {s : GradeScale} {D : Disk} {d : Cut} {l : ℕ}

structure Sized (s : GradeScale) (j k p b : ℕ) : Prop where
  width : p+b+s.inset ≤ s.slack
  crop_room : j ≤ s.crop
  pad_room : pad s.slack ≤ 2*s.crop
  inset_le : s.inset ≤ pad s.slack
  inner : 2*rimRoom j k p ≤ s.inset
  depth_eq : s.depth = defectReach (margin s.crop) (j*j)
  sector_le : wide s.slack ≤ s.depth
  belt_le : s.depth + 2*rimRoom j k p ≤ s.belt
  split : 8*rimDepth j k p*rimDepth j k p ≤ s.belt
  grow : s.belt + 8*((k+k)*(k+k)) ≤ s.endWidth

structure Allows (s : GradeScale) (j k p r : ℕ) : Prop where
  crop : s.crop ≤ r
  square : j*j ≤ r
  edge : k ≤ r
  aperture : rimRoom j k p ≤ r
  depth : rimDepth j k p ≤ r
  endWidth : s.endWidth ≤ margin r

theorem exists_size (j k p b : ℕ) : ∃ s : GradeScale, s.Sized j k p b := by
  let ζ := 2*rimRoom j k p
  let w := p+b+ζ
  let a := j + pad w + wide w
  let β := defectReach (margin a) (j*j)
  let m := β + 2*rimRoom j k p + 8*rimDepth j k p*rimDepth j k p
  let i := m+8*((k+k)*(k+k))
  have hi : ζ ≤ pad w := by unfold pad w; omega
  have hx : wide w ≤ β := by unfold β defectReach margin a; omega
  exact ⟨⟨ζ,w,a,β,m,i⟩,le_rfl,show j ≤ a by unfold a; omega,
    show pad w ≤ 2*a by unfold a; omega,hi,le_rfl,rfl,hx,Nat.le_add_right ..,
    Nat.le_add_left ..,le_rfl⟩

theorem Sized.rooms (a : s.Sized j k p b) (h : s.Allows j k p r)
    (e : D = disk p l s.slack) (same : d.inside = D.sites 0) (large : D.Large (margin r)) :
    BeltRoom d D (eastArc D) (quarter D) r j k p s.inset s.depth s.belt s.endWidth := by
  have y := split_room large
  have v := east_long large
  have t : wide s.slack ≤ s.belt := a.sector_le.trans ((Nat.le_add_right ..).trans a.belt_le)
  refine ⟨same,large.lower h.endWidth,by linarith [y.1,buffer_pos (margin r)],
    by linarith [y.2,buffer_pos (margin r)],by linarith [v.2,buffer_pos (margin r)],?_,
    h.square,h.edge,h.aperture,a.inner,a.belt_le,h.depth,a.split,a.grow⟩
  subst D
  exact belt_nonempty same t

end GradeScale

end Onsiteability.Face
