import Onsiteability.CutContraction
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Internal tensor product at a finite cut

The underlying vector space is the ordinary tensor product. Multiplication
on its image obeys the graded rule, exhibited below on elementary tensors.
No ordinary commuting-subalgebra tensor product is used.
-/

noncomputable section
namespace Onsiteability.Cut
open scoped TensorProduct

variable {C D : Algebra} {R : Region}
  (h : C ⊔ D = localAlg R) (hc : Graded C) (hd : Graded D) (hs : Supercommute C D)

def internal : C ⊗[ℂ] D ≃ₗ[ℂ] localAlg R :=
  (LinearEquiv.ofInjective (multiplication C D) (multiplication_injective h hc hd hs)).trans
    (LinearEquiv.ofEq _ (space (localAlg R)) (multiplication_range h hc hd hs))

@[simp] theorem internal_pure (x : C) (y : D) :
    (internal h hc hd hs (x ⊗ₜ[ℂ] y)).val = x.val * y.val := rfl

theorem internal_even (x z : C) (y w : D) (hy : IsEven y.val) :
    (internal h hc hd hs (x ⊗ₜ[ℂ] y)).val * (internal h hc hd hs (z ⊗ₜ[ℂ] w)).val =
      (internal h hc hd hs ((x*z) ⊗ₜ[ℂ] (y*w))).val := by
  change x.val * y.val * (z.val * w.val) = x.val * z.val * (y.val * w.val)
  rw [mul_assoc,← mul_assoc y.val,((hs _ y.property _ z.property).1 hy).eq,mul_assoc,mul_assoc]

theorem internal_odd (x z : C) (y w : D) (hy : IsOdd y.val) :
    (internal h hc hd hs (x ⊗ₜ[ℂ] y)).val * (internal h hc hd hs (z ⊗ₜ[ℂ] w)).val =
      (internal h hc hd hs ((x*(⟨grade z.val,hc _ z.property⟩ : C)) ⊗ₜ[ℂ] (y*w))).val := by
  change x.val * y.val * (z.val * w.val) = x.val * grade z.val * (y.val * w.val)
  rw [mul_assoc,← mul_assoc y.val,(hs _ y.property _ z.property).2 hy,mul_assoc,mul_assoc]

include h hc hd hs in
theorem dimensions :
    Module.finrank ℂ C * Module.finrank ℂ D = states R ^ 2 := by
  have e := (internal h hc hd hs).finrank_eq
  rw [Module.finrank_tensorProduct,local_finrank] at e
  exact e

theorem positive (h : C ≤ localAlg R) : 0 < Module.finrank ℂ C := by
  let _ := finite h
  have ne : (0 : Op) ≠ 1 := by
    intro he
    have ht := normalizedTrace_one R
    rw [← he,normalizedTrace,patchTrace_zero,zero_div] at ht
    exact zero_ne_one ht
  let _ : Nontrivial C := ⟨⟨0,1,fun e ↦ ne (congrArg Subtype.val e)⟩⟩
  exact Module.finrank_pos

include h hc hd hs in
theorem maximal_left {A : Algebra} (ca : C ≤ A) (ar : A ≤ localAlg R)
    (ha : Graded A) (sa : Supercommute A D) : C = A := by
  have c : C ≤ localAlg R := le_sup_left.trans h.le
  have d : D ≤ localAlg R := le_sup_right.trans h.le
  have he : A ⊔ D = localAlg R :=
    le_antisymm (sup_le ar d) (h.ge.trans (sup_le_sup_right ca D))
  have dim : Module.finrank ℂ C = Module.finrank ℂ A :=
    Nat.eq_of_mul_eq_mul_right (positive d)
      ((dimensions h hc hd hs).trans (dimensions he ha hd sa).symm)
  have fa : FiniteDimensional ℂ (space A) := finite ar
  have hs' : space C = space A := Submodule.eq_of_le_of_finrank_eq ca dim
  exact SetLike.ext fun _ ↦ SetLike.ext_iff.mp hs' _

end Onsiteability.Cut
