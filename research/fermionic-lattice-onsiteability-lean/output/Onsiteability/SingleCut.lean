import Onsiteability.CutImage

/-!
# A single finite band from the two light cones of one unitary

L and R are disjoint input neighborhoods. I is the output band. O and P
are disjoint exteriors, one on each side. No input-output disjointness or
tensor presentation of the images is assumed. All three inclusions test
the entire local algebras.
-/

noncomputable section
namespace Onsiteability.Cut
open scoped TensorProduct

/-- Transport of the cut band and its two input neighborhoods. -/
structure Band (u : U) (L R I O P : Region) : Prop where
  preserves : Preserves u
  lr : Disjoint L R
  io : Disjoint I O
  ip : Disjoint I P
  op : Disjoint O P
  left : Carries u L (I ⊔ O)
  right : Carries u R (I ⊔ P)
  back : Carries u⁻¹ I (L ⊔ R)

/-- Extract the band factor from a given input and its own exterior. -/
def edge (u : U) (L I O : Region) : Algebra := support I O (image u (localAlg L))

variable {u : U} {L R I O P : Region}

theorem edge_graded (hu : Preserves u) (L I O : Region) : Graded (edge u L I O) :=
  support_graded I O (hu.graded (graded_local L))

theorem edge_le (u : U) (L I O : Region) : edge u L I O ≤ localAlg I :=
  support_le ..

theorem edge_contains (hu : Preserves u) (io : Disjoint I O) (hl : Carries u L (I ⊔ O)) :
    image u (localAlg L) ≤ edge u L I O ⊔ localAlg O :=
  contained io (hu.graded (graded_local L)) (image_le hl)

namespace Band
variable (h : Band u L R I O P)
include h

theorem symm : Band u R L I P O := by
  refine ⟨h.preserves,h.lr.symm,h.ip,h.io,h.op.symm,h.right,h.left,?_⟩
  rw [sup_comm R L]
  exact h.back

theorem cover : localAlg I ≤ image u (localAlg L) ⊔ image u (localAlg R) := by
  rw [← image_sup,local_sup]
  exact le_image h.back

theorem pair : Supercommute (edge u L I O) (edge u R I P) :=
  support_pair h.io h.ip h.op (h.preserves.graded (graded_local L))
    (h.preserves.graded (graded_local R)) (image_le h.left) (image_le h.right)
    (h.preserves.pair (local_pair h.lr))

theorem generate : edge u L I O ⊔ edge u R I P = localAlg I :=
  support_generate h.io h.ip (h.preserves.graded (graded_local L))
    (h.preserves.graded (graded_local R)) (image_le h.left) (image_le h.right) h.cover

theorem commutant : relative I (edge u R I P) = edge u L I O :=
  relative_eq h.generate (edge_graded h.preserves L I O) (edge_graded h.preserves R I P) h.pair

/-- The vector-space isomorphism in (1). The two multiplication rules are
given by internal_even and internal_odd. -/
def decompose (h : Band u L R I O P) :
    edge u L I O ⊗[ℂ] edge u R I P ≃ₗ[ℂ] localAlg I :=
  internal h.generate (edge_graded h.preserves L I O) (edge_graded h.preserves R I P) h.pair

theorem pure (x : edge u L I O) (y : edge u R I P) :
    (h.decompose (x ⊗ₜ[ℂ] y)).val = x.val * y.val := rfl

theorem dimension :
    Module.finrank ℂ (edge u L I O) * Module.finrank ℂ (edge u R I P) = states I ^ 2 :=
  dimensions h.generate (edge_graded h.preserves L I O) (edge_graded h.preserves R I P) h.pair

end Band
end Onsiteability.Cut
