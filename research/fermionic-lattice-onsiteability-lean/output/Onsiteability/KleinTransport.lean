import Onsiteability.Klein

/-! # Stabilizing an ordinary alignment by exact spectator transport -/

noncomputable section
namespace Onsiteability.Cut

variable {R A B : Region} {C D : Algebra} {u : U}

def carry (h : Disjoint R A) (u : U) := (klein h).gate * u * (klein h).gate

theorem carry_inv (h : Disjoint R A) (u : U) : (carry h u)⁻¹ = carry h u⁻¹ := by
  have e := inv_eq_of_mul_eq_one_right (klein h).square
  rw [carry,carry,mul_inv_rev,mul_inv_rev,e,mul_assoc]

theorem carry_mem (h : Disjoint R A) (hu : u.val ∈ localAlg R) :
    (carry h u).val ∈ localAlg (R ⊔ A) := by
  have e := (klein h).mem (localAlg_mono le_sup_left (regionParity_local R).1)
    (localAlg_mono le_sup_right (regionParity_local A).1)
  exact mul_mem (mul_mem e (localAlg_mono le_sup_left hu)) e

theorem carry_fixed (h : Disjoint R A) (hu : u.val ∈ localAlg R) :
    ∀ X ∈ localAlg A, conjugate (carry h u) X = X := by
  intro X hx
  rw [carry,conjugate_mul,conjugate_mul,ad_fixed (klein_aux h hx u.val hu),
    ← conjugate_mul,(klein h).square,conjugate_one]

theorem carry_inclusion (h : Disjoint R A) (hu : u.val ∈ localAlg R)
    (c : C ≤ localAlg R) (d : D ≤ localAlg R) (hc : Graded C) (hd : Graded D)
    (e : image u C = D) : image (carry h u) (C ⊔ localAlg A) ≤ D ⊔ localAlg A := by
  rw [image_sup,image_fixed (carry_fixed h hu)]
  refine sup_le ?_ le_sup_right
  have hv {X} (hx : X ∈ C) : conjugate u X ∈ D :=
    e.le (mem_image.mpr ⟨_,hx,rfl⟩)
  have ep := (regionParity_local A).1
  have ek := (klein h).fixed (parity_external h ep) (parity_comm ep (regionParity_local A).2)
  have eu := ad_fixed (w := u) (parity_external h.symm hu).symm
  intro X hx
  obtain ⟨Y,hy,rfl⟩ := mem_image.mp hx
  obtain ⟨E,he,O,ho,hE,hO,rfl⟩ := split c hc hy
  rw [carry,conjugate_mul,conjugate_mul,map_add,klein_even h (c he) hE,klein_old h (c ho) hO,
    map_add,map_mul,eu,map_add,map_mul,ek]
  exact add_mem (klein_ad h d hd (hv he))
    (mul_mem ((show localAlg A ≤ D ⊔ localAlg A from le_sup_right) ep) (klein_ad h d hd (hv ho)))

theorem carry_image (h : Disjoint R A) (hu : u.val ∈ localAlg R)
    (c : C ≤ localAlg R) (d : D ≤ localAlg R) (hc : Graded C) (hd : Graded D)
    (e : image u C = D) : image (carry h u) (C ⊔ localAlg A) = D ⊔ localAlg A := by
  have eu : image u⁻¹ D = C := by rw [← e,image_inverse]
  have back := carry_inclusion h (u := u⁻¹) (star_mem hu) d c hd hc eu
  refine le_antisymm (carry_inclusion h hu c d hc hd e) (fun X hx ↦ ?_)
  rw [mem_image_iff,carry_inv]
  exact back (mem_image.mpr ⟨_,hx,rfl⟩)

theorem carry_parities (h : Disjoint R A) (hb : Disjoint (R ⊔ A) B)
    (hu : u.val ∈ localAlg R) :
    conjugate (carry h u) ((regionParity A).val * (regionParity B).val) =
      (regionParity A).val * (regionParity B).val := by
  rw [map_mul,carry_fixed h hu _ (regionParity_local A).1,
    ad_fixed (parity_external hb.symm (carry_mem h hu)).symm]

end Onsiteability.Cut
