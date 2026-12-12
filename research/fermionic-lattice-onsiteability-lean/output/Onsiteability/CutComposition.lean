import Onsiteability.BandIntersection

/-!
# Composition at an aligned pair of cuts

First v acts on K, with middle N. Then u acts on N, with middle M.
Only the geometric containments and the transport of the two old bands
are needed to identify the new right factor. The factors in the new band
can overlap. Their dimensions multiply by separation before applying u.
-/

noncomputable section
namespace Onsiteability.Cut.Segment

variable {u v : U} {K N M : Region}
  {L A I O P R B J Q T : Region}
  {L₁ A₁ I₁ O₁ P₁ R₁ B₁ J₁ Q₁ T₁ : Region}
  {L₂ A₂ I₂ O₂ P₂ R₂ B₂ J₂ Q₂ T₂ : Region}
  (hu : Segment u N M L₁ A₁ I₁ O₁ P₁ R₁ B₁ J₁ Q₁ T₁)
  (hv : Segment v K N L₂ A₂ I₂ O₂ P₂ R₂ B₂ J₂ Q₂ T₂)

include hu hv in
theorem composite_interval :
    image (u*v) (localAlg K) =
      (edge u A₁ I₁ P₁ ⊔ image u (edge v A₂ I₂ P₂)) ⊔
      (edge u B₁ J₁ T₁ ⊔ image u (edge v B₂ J₂ T₂)) ⊔ localAlg M := by
  rw [image_mul,hv.interval,image_sup,image_sup,hu.interval,← sup_assoc,
    sup_comm (image u _ ⊔ image u _) (edge u _ _ _ ⊔ edge u _ _ _),sup_sup_sup_comm]

variable (h : Segment (u*v) K M L A I O P R B J Q T)
  (i : I₁ ≤ I) (j : J₁ ≤ J) (l : Carries u I₂ I) (r : Carries u J₂ J)
include hu hv h i j l r

/-- Formula (4) at the common right endpoint. -/
theorem composite_factor :
    edge (u*v) B J T = edge u B₁ J₁ T₁ ⊔ image u (edge v B₂ J₂ T₂) := by
  rw [← h.last_factor,composite_interval hu hv]
  have hl := sup_le ((edge_le u A₁ I₁ P₁).trans (localAlg_mono i))
    ((image_mono u (edge_le v A₂ I₂ P₂)).trans (image_le l))
  have hr := sup_le ((edge_le u B₁ J₁ T₁).trans (localAlg_mono j))
    ((image_mono u (edge_le v B₂ J₂ T₂)).trans (image_le r))
  exact intersect_last h.endpoints h.middle hl hr
    ((edge_graded hu.first.preserves B₁ J₁ T₁).sup
      (hu.first.preserves.graded (edge_graded hv.first.preserves B₂ J₂ T₂)))

theorem composite_dimension :
    Module.finrank ℂ (edge (u*v) B J T) =
      Module.finrank ℂ (edge u B₁ J₁ T₁) * Module.finrank ℂ (edge v B₂ J₂ T₂) := by
  rw [composite_factor hu hv h i j l r]
  exact projected_dimension hu.first.preserves (hv.middle.symm.mono_right le_sup_right)
    hu.last_le (edge_le ..) (edge_graded hu.first.preserves B₁ J₁ T₁)
    (edge_graded hv.first.preserves B₂ J₂ T₂)

theorem composite_ratio {V V₁ V₂ : Region} (vv : Disjoint V₁ V₂) (eq : V = V₁ ⊔ V₂) :
    ratio (u*v) B J T V = ratio u B₁ J₁ T₁ V₁ * ratio v B₂ J₂ T₂ V₂ := by
  rw [ratio,ratio,ratio,composite_dimension hu hv h i j l r,eq,states_sup vv,Nat.cast_mul,
    Nat.cast_mul,mul_pow,div_mul_div_comm]

end Onsiteability.Cut.Segment
