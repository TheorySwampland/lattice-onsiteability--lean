import Onsiteability.CutRatio

/-! # Intersections and dimension transport for comparing cut bands -/

noncomputable section
namespace Onsiteability.Cut

variable {C D : Algebra} {I J K M : Region} {u : U}

theorem intersect_disjoint (ij : Disjoint I J) (c : C ≤ localAlg I) (d : D ≤ localAlg J)
    (hc : Graded C) : (C ⊔ D) ⊓ localAlg I = C := by
  refine le_antisymm ?_ (le_inf le_sup_left c)
  exact (inf_le_inf (sup_le_sup_left d C) le_rfl).trans
    (intersection (local_sup I J) (graded_local I) (graded_local J) (local_pair ij) c hc).le

theorem intersect_last (ij : Disjoint I J) (m : Disjoint (I ⊔ J) M)
    (c : C ≤ localAlg I) (d : D ≤ localAlg J) (hd : Graded D) :
    (C ⊔ D ⊔ localAlg M) ⊓ localAlg J = D := by
  have h : Disjoint J (I ⊔ M) := disjoint_sup_right.mpr ⟨ij.symm,m.mono_left le_sup_right⟩
  have e : C ⊔ localAlg M ≤ localAlg (I ⊔ M) :=
    (sup_le_sup c le_rfl).trans (local_sup I M).le
  rw [sup_comm C D,sup_assoc]
  exact intersect_disjoint h d e hd

theorem image_dimension (u : U) (C : Algebra) :
    Module.finrank ℂ (image u C) = Module.finrank ℂ C :=
  (equivImage u C).finrank_eq.symm

theorem projected_dimension (hu : Preserves u) (kj : Disjoint K J)
    (c : C ≤ image u (localAlg K)) (d : D ≤ localAlg J) (hc : Graded C) (hd : Graded D) :
    Module.finrank ℂ (C ⊔ image u D : Algebra) = Module.finrank ℂ C * Module.finrank ℂ D := by
  have a : image u⁻¹ C ≤ localAlg K := (image_mono u⁻¹ c).trans (image_inverse u _).le
  rw [← image_dimension u⁻¹ (C ⊔ image u D),image_sup,image_inverse,
    dimension_disjoint kj a d (hu.inv.graded hc) hd,image_dimension]

namespace Segment
variable {L A O P R B Q T : Region} (h : Segment u K M L A I O P R B J Q T)
include h

theorem last_factor :
    image u (localAlg K) ⊓ localAlg J = edge u B J T := by
  rw [h.interval]
  exact intersect_last h.endpoints h.middle (edge_le ..) (edge_le ..)
    (edge_graded h.first.preserves B J T)

theorem last_le : edge u B J T ≤ image u (localAlg K) :=
  h.last_factor.ge.trans inf_le_left

end Segment
end Onsiteability.Cut
