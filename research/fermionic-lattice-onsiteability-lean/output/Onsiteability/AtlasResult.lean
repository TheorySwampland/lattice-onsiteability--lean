import Onsiteability.GradeResult

/-! # The disk-level equivalence with complete parity for arbitrary finite quotient -/

noncomputable section
namespace Onsiteability

/-- Both obstruction tests are constructed on physical disks. Their measurements
use the same vanishing hypothesis, with the specified section and family. -/
theorem sufficiency : Sufficiency := by
  intro G B _ _ _ _ e he s f hf z
  let _ := Fintype.ofFinite B
  obtain ⟨q,D,j,r,k,m,b,n,pn,v,R,X,M,S,C,H,α,p⟩ := z.labelled_grid he hf
  exact p.stably_of_measurements hf he z

/-- Atlas #96 in the disk formulation of Definition.lean. -/
theorem atlas96 : Atlas96 :=
  split_target.mpr ⟨sufficiency,necessity⟩

theorem vanishing_iff_stablyOnsite {G B : Type} [Group G] [Group B] [Finite G] [Finite B]
    {e : Extension G B} (he : Central e) (s : Section e) {f : Family G} (hf : Admissible e f) :
    Vanishing s f ↔ StablyOnsite e f :=
  atlas96 G B e he s f hf

end Onsiteability
