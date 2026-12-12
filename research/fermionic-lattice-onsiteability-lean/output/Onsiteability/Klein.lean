import Onsiteability.SwitchAction

/-!
# Untwisting a spectator

Conjugation by the controlled sign of the two regional parities attaches
the parity of the other region to each odd observable. With the same
change on both sides of any old unitary, the new unitary fixes the
spectator algebra pointwise, even when the old one was inhomogeneous.
-/

noncomputable section
namespace Onsiteability.Cut

variable {R A : Region} {C D : Algebra} {X : Op} {u : U}

theorem ad_fixed {w : U} (h : Commute w.val X) : conjugate w X = X := by
  rw [conjugate_apply,h.eq,mul_assoc,w.property.2,mul_one]

theorem image_fixed {w : U} (h : ∀ X ∈ C, conjugate w X = X) : image w C = C := by
  ext X
  rw [mem_image]
  constructor
  · rintro ⟨Y,hy,rfl⟩
    rw [h Y hy]
    exact hy
  · intro hx
    exact ⟨X,hx,h X hx⟩

theorem image_inner {u : U} (hu : u.val ∈ C) : image u C = C := by
  ext X
  constructor
  · intro hx
    obtain ⟨Y,hy,rfl⟩ := mem_image.mp hx
    rw [conjugate_apply]
    exact mul_mem (mul_mem hu hy) (star_mem hu)
  · intro hx
    rw [mem_image_iff,conjugate_apply]
    have e : (u⁻¹).val ∈ C := star_mem hu
    exact mul_mem (mul_mem e hx) (star_mem e)

theorem external (h : Disjoint R A) {X Y : Op} (hx : X ∈ localAlg R)
    (he : IsEven X) (hy : Y ∈ localAlg A) : Commute X Y :=
  commute_external (Prod.disjoint_iff.mp h) hx he hy

theorem parity_external (h : Disjoint R A) (hx : X ∈ localAlg A) :
    Commute (regionParity R).val X :=
  external h (regionParity_local R).1 (regionParity_local R).2 hx

theorem parity_comm (hx : X ∈ localAlg R) (he : IsEven X) :
    Commute (regionParity R).val X := by rw [Commute,SemiconjBy,parity_pass hx,he]

theorem parity_anti (hx : X ∈ localAlg R) (ho : IsOdd X) :
    X * (regionParity R).val = -((regionParity R).val * X) := by
  rw [pass_parity hx,ho,mul_neg]

theorem klein (h : Disjoint R A) : Switch (regionParity R) (regionParity A) :=
  ⟨regionParity_square _,regionParity_square _,
    Subtype.ext (parity_external h (regionParity_local A).1).eq⟩

theorem klein_old (h : Disjoint R A) (hx : X ∈ localAlg R) (ho : IsOdd X) :
    conjugate (klein h).gate X = (regionParity A).val * X :=
  (klein h).toggle_left (parity_anti hx ho) (parity_external h.symm hx)

theorem klein_even (h : Disjoint R A) (hx : X ∈ localAlg R) (he : IsEven X) :
    conjugate (klein h).gate X = X :=
  (klein h).fixed (parity_comm hx he) (parity_external h.symm hx)

theorem klein_aux (h : Disjoint R A) (hx : X ∈ localAlg A) (Y : Op) (hy : Y ∈ localAlg R) :
    Commute Y (conjugate (klein h).gate X) := by
  obtain ⟨E,he,O,ho,hE,hO,rfl⟩ := split le_rfl (graded_local A) hx
  rw [map_add,(klein h).fixed (parity_external h he) (parity_comm he hE),
    (klein h).toggle (parity_external h ho) (parity_anti ho hO)]
  apply (external h.symm he hE hy).symm.add_right
  have e := ((local_pair h) O ho Y hy).2 hO
  rw [Commute,SemiconjBy,← mul_assoc,pass_parity hy,mul_assoc,← e,mul_assoc]

theorem klein_ad (h : Disjoint R A) (c : C ≤ localAlg R) (hc : Graded C) (hx : X ∈ C) :
    conjugate (klein h).gate X ∈ C ⊔ localAlg A := by
  have l : C ≤ C ⊔ localAlg A := le_sup_left
  have r : localAlg A ≤ C ⊔ localAlg A := le_sup_right
  obtain ⟨E,he,O,ho,hE,hO,rfl⟩ := split c hc hx
  rw [map_add,klein_even h (c he) hE,klein_old h (c ho) hO]
  exact add_mem (l he) (mul_mem (r (regionParity_local A).1) (l ho))

end Onsiteability.Cut
