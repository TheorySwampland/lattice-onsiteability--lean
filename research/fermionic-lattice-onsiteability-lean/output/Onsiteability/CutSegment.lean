import Onsiteability.Exterior
import Onsiteability.Subproduct

/-!
# The interval formula between two finite cuts

Both bands are written exterior-first. A and B name the inward input
neighborhoods. The input interval K maps into the two bands and a middle
region M. No output factor or image equality occurs in the hypotheses.
-/

noncomputable section
namespace Onsiteability.Cut

structure Segment (u : U) (K M L A I O P R B J Q T : Region) : Prop where
  first : Band u L A I O P
  last : Band u R B J Q T
  endpoints : Disjoint I J
  middle : Disjoint (I ⊔ J) M
  input : Disjoint K (L ⊔ R)
  output : Disjoint (I ⊔ J ⊔ M) (O ⊔ Q)
  front : Carries u K (I ⊔ J ⊔ M)
  back : Carries u⁻¹ (I ⊔ J ⊔ M) (K ⊔ (L ⊔ R))

namespace Segment
variable {u : U} {K M L A I O P R B J Q T : Region}
  (h : Segment u K M L A I O P R B J Q T)
include h

theorem exterior_join :
    edge u L I O ⊔ edge u R J Q ⊔ localAlg (O ⊔ Q) =
      image u (localAlg (L ⊔ R)) ⊔ localAlg (O ⊔ Q) := by
  have e := support_join h.first.io (h.first.preserves.graded (graded_local L)) (image_le h.first.left)
  have f := support_join h.last.io (h.last.preserves.graded (graded_local R)) (image_le h.last.left)
  rw [← local_sup O Q,← local_sup L R,image_sup,sup_sup_sup_comm]
  unfold edge
  rw [e,f,sup_sup_sup_comm]

theorem via_exterior :
    image u (localAlg K) = relative (I ⊔ J ⊔ M) (edge u L I O ⊔ edge u R J Q) := by
  have up := h.first.preserves
  have e : edge u L I O ⊔ edge u R J Q ≤ localAlg (I ⊔ J) :=
    (sup_le_sup (edge_le ..) (edge_le ..)).trans (local_sup I J).le
  exact exterior up h.input h.output h.front h.back (e.trans (localAlg_mono le_sup_left))
    ((edge_graded up L I O).sup (edge_graded up R J Q)) h.exterior_join

theorem outward_pair :
    Supercommute (edge u A I P ⊔ edge u B J T ⊔ localAlg M) (edge u L I O ⊔ edge u R J Q) := by
  have up := h.first.preserves
  have p := combine_pair h.endpoints h.first.symm.generate h.last.symm.generate
    (edge_graded up A I P) (edge_graded up L I O) (edge_graded up B J T) (edge_graded up R J Q)
    h.first.symm.pair h.last.symm.pair
  have e : edge u L I O ⊔ edge u R J Q ≤ localAlg (I ⊔ J) :=
    (sup_le_sup (edge_le ..) (edge_le ..)).trans (local_sup I J).le
  exact p.sup ((local_pair h.middle.symm).mono le_rfl e)

/-- Equation (3) for the actual image, including the empty middle case. -/
theorem interval :
    image u (localAlg K) = edge u A I P ⊔ edge u B J T ⊔ localAlg M := by
  rw [h.via_exterior]
  have up := h.first.preserves
  have e : edge u A I P ⊔ edge u B J T ⊔ localAlg M ⊔ (edge u L I O ⊔ edge u R J Q) =
      localAlg (I ⊔ J ⊔ M) := by
    rw [sup_right_comm,sup_sup_sup_comm,h.first.symm.generate,h.last.symm.generate,
      local_sup,local_sup]
  exact relative_eq e (((edge_graded up A I P).sup (edge_graded up B J T)).sup (graded_local M))
    ((edge_graded up L I O).sup (edge_graded up R J Q)) h.outward_pair

theorem dimensions : states K ^ 2 =
    Module.finrank ℂ (edge u A I P) * Module.finrank ℂ (edge u B J T) * states M ^ 2 := by
  have up := h.first.preserves
  have a := edge_graded up A I P
  have b := edge_graded up B J T
  have e : edge u A I P ⊔ edge u B J T ≤ localAlg (I ⊔ J) :=
    (sup_le_sup (edge_le ..) (edge_le ..)).trans (local_sup I J).le
  rw [← local_finrank K,(equivImage u (localAlg K)).finrank_eq,h.interval,
    dimension_disjoint h.middle e le_rfl (a.sup b) (graded_local M),
    dimension_disjoint h.endpoints (edge_le ..) (edge_le ..) a b,local_finrank]

end Segment
end Onsiteability.Cut
