import Onsiteability.RatioModel

/-!
# Fixed letters kill the strong obstruction

The input action need only have one invariant letter. In particular a
trivial label action works for any finite quotient, even noncyclic.
-/

noncomputable section
namespace Onsiteability
open Density

variable {G B L A : Type} [Group G] [Group B] [MulAction B L]
  {e : Extension G B} {F : Family G} {o : L} {f : B → Density.Rule L Angle}

theorem Density.strong_fixed [AddCommGroup A] (ho : ∀ g : B, g • o = o)
    (c : B → B → B → Density.Rule L A) :
    strong o c = d₃ Density.trivial (fun g h i ↦ evaluate (fun _ ↦ o) (c g h i)) := by
  funext g h i j
  have ht (b : B) : b • (fun _ : Point ↦ o) = (fun _ ↦ o) := funext fun _ ↦ ho b
  simp only [strong,d₃,map_add,map_sub,evaluate_pull,ht,Density.trivial,end_id]

variable [Finite B]

theorem fixed_point_full_onsite (he : Central e) (hF : Admissible e F)
    (h : FullScalar e F f) (ho : ∀ g : B, g • o = o) : StablyOnsite e F := by
  obtain ⟨s⟩ := section_exists e
  refine full_image_sufficient s he hF h o (fun _ _ _ c _ ↦ InImage.of_boundary s ?_)
  rw [strong_fixed ho c]
  exact ⟨_,fun _ _ _ _ ↦ rfl⟩

theorem fixed_point_ratio_onsite {a : L} (he : Central e) (hF : Admissible e F)
    (h : RatioModel e F a f) (ho : ∀ g : B, g • o = o) : StablyOnsite e F :=
  fixed_point_full_onsite he hF h.fullScalar ho

end Onsiteability
