import Onsiteability.OrdinaryAlign
import Onsiteability.CyclicScalar

/-! # Exact order two for an inner involution -/

noncomputable section
namespace Onsiteability.Cut

theorem scalar_center_unitary {R : Region} {w : U} (hw : w.val ∈ localAlg R)
    (hf : ∀ X ∈ localAlg R, conjugate w X = X) : ∃ z : Phase, w = phase z := by
  obtain ⟨a,ha⟩ := local_center hw (fun X hx ↦ fixed_commute (hf X hx))
  have he : w.val = algebraMap ℂ Op a := ha.trans (Algebra.algebraMap_eq_smul_one a).symm
  have hm : w.val ∈ localAlg ⊥ := he.symm ▸ (localAlg ⊥).algebraMap_mem a
  have ho : IsEven w.val := by rw [IsEven,he]; exact grade.toAlgEquiv.commutes _
  exact scalar_unitary_of_empty ⟨hm,ho⟩

theorem phase_root (z : Phase) : ∃ a : Phase, a*a = z := by
  obtain ⟨t,ht⟩ := angle_divisible 2 (by decide) (Additive.ofMul z)
  rw [two_smul] at ht
  exact ⟨t.toMul,congrArg Additive.toMul ht⟩

theorem inner_involution {R : Region} (f : localAlg R ≃⋆ₐ[ℂ] localAlg R)
    (hf : Function.Involutive f) :
    ∃ u : U, u.val ∈ localAlg R ∧ u*u = 1 ∧ ∀ X : localAlg R, conjugate u X.val = (f X).val := by
  obtain ⟨w,hw,h⟩ := inner f
  have ha (X : Op) (hx : X ∈ localAlg R) : conjugate (w*w) X = X := by
    rw [conjugate_mul,show conjugate w X = (f ⟨X,hx⟩).val from h ⟨X,hx⟩,h,hf]
  obtain ⟨z,hz⟩ := scalar_center_unitary (w := w*w) (mul_mem hw hw) ha
  obtain ⟨a,h₁⟩ := phase_root z⁻¹
  refine ⟨phase a * w,mul_mem (phase_local R a).1 hw,?_,fun X ↦ ?_⟩
  · rw [mul_assoc,← mul_assoc w,(phase_central a w).symm.eq,mul_assoc (phase a) w w,
      ← mul_assoc,← map_mul,h₁,hz,map_inv,inv_mul_cancel]
  · rw [conjugate_mul,h]
    exact conjugate_scalar (Additive.ofMul a) _

end Onsiteability.Cut
