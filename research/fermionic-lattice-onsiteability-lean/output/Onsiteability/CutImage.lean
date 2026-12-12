import Onsiteability.CutPair
import Onsiteability.Recode

/-! # Transporting whole subalgebras through the same physical unitary -/

noncomputable section
namespace Onsiteability.Cut

variable {C D : Algebra} {R S : Region} {u : U} {X : Op}

def image (u : U) (C : Algebra) : Algebra := C.map (conjugate u).toStarAlgHom

theorem mem_image : X ∈ image u C ↔ ∃ Y ∈ C, conjugate u Y = X := Iff.rfl

theorem mem_image_iff : X ∈ image u C ↔ conjugate u⁻¹ X ∈ C := by
  rw [mem_image]
  constructor
  · rintro ⟨Y,hy,rfl⟩
    rw [← conjugate_mul,inv_mul_cancel,conjugate_one]
    exact hy
  · intro hx
    exact ⟨_,hx,by rw [← conjugate_mul,mul_inv_cancel,conjugate_one]⟩

theorem image_mono (u : U) (h : C ≤ D) : image u C ≤ image u D :=
  StarSubalgebra.map_mono h

theorem image_sup (u : U) (C D : Algebra) :
    image u (C ⊔ D) = image u C ⊔ image u D :=
  (StarSubalgebra.gc_map_comap (conjugate u).toStarAlgHom).l_sup

theorem image_mul (u v : U) (C : Algebra) : image (u*v) C = image u (image v C) := by
  ext X
  rw [mem_image_iff,mem_image_iff,mem_image_iff,mul_inv_rev,conjugate_mul]

theorem image_inverse (u : U) (C : Algebra) : image u⁻¹ (image u C) = C := by
  ext X
  rw [← image_mul,inv_mul_cancel,mem_image_iff,inv_one,conjugate_one]

theorem image_le (h : Carries u R S) : image u (localAlg R) ≤ localAlg S := by
  intro X hx
  obtain ⟨Y,hy,rfl⟩ := mem_image.mp hx
  exact h Y hy

theorem le_image (h : Carries u⁻¹ R S) : localAlg R ≤ image u (localAlg S) :=
  fun X hx ↦ mem_image_iff.mpr (h X hx)

def equivImage (u : U) (C : Algebra) : C ≃ₗ[ℂ] image u C where
  toFun x := ⟨conjugate u x.val,mem_image.mpr ⟨_,x.property,rfl⟩⟩
  invFun y := ⟨conjugate u⁻¹ y.val,mem_image_iff.mp y.property⟩
  left_inv x := Subtype.ext (show conjugate u⁻¹ (conjugate u x.val) = x.val from by
    rw [← conjugate_mul,inv_mul_cancel,conjugate_one])
  right_inv y := Subtype.ext (show conjugate u (conjugate u⁻¹ y.val) = y.val from by
    rw [← conjugate_mul,mul_inv_cancel,conjugate_one])
  map_add' x y := Subtype.ext (map_add (conjugate u) x.val y.val)
  map_smul' z x := Subtype.ext (map_smul (conjugate u) z x.val)

def Preserves (u : U) : Prop := ∀ X, grade (conjugate u X) = conjugate u (grade X)

theorem preserves_even (h : IsEven u.val) : Preserves u := by
  intro X
  rw [conjugate_apply,conjugate_apply,map_mul,map_mul,map_star,show grade u.val = u.val from h]

theorem Preserves.inv (h : Preserves u) : Preserves u⁻¹ := by
  intro X
  apply (conjugate u).injective
  change conjugate u (grade (conjugate u⁻¹ X)) = conjugate u (conjugate u⁻¹ (grade X))
  rw [← h,← conjugate_mul,mul_inv_cancel,conjugate_one,← conjugate_mul,mul_inv_cancel,conjugate_one]

theorem Preserves.graded (h : Preserves u) (hc : Graded C) : Graded (image u C) := by
  intro X hx
  obtain ⟨Y,hy,rfl⟩ := mem_image.mp hx
  exact mem_image.mpr ⟨_,hc Y hy,(h Y).symm⟩

theorem Preserves.pair (h : Preserves u) (hs : Supercommute C D) :
    Supercommute (image u C) (image u D) := by
  intro Y hy X hx
  obtain ⟨A,ha,rfl⟩ := mem_image.mp hx
  obtain ⟨B,hb,rfl⟩ := mem_image.mp hy
  constructor
  · intro he
    have e : IsEven B := (conjugate u).injective ((h _).symm.trans he)
    exact ((hs B hb A ha).1 e).map (conjugate u)
  · intro ho
    have o : IsOdd B := (conjugate u).injective
      (((h _).symm.trans ho).trans (map_neg (conjugate u) B).symm)
    rw [← map_mul,(hs B hb A ha).2 o,map_mul,h]

end Onsiteability.Cut
