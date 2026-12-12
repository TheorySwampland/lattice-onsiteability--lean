import Onsiteability.OrderedProduct
import Mathlib.LinearAlgebra.TensorProduct.Basis

/-!
# Recovering the right tensor coefficient by an ordinary trace pairing

The right test is multiplied on the right, the left test on the left.
Consequently no extra graded sign occurs even for odd test elements.
-/

noncomputable section
namespace Onsiteability.Cut

open scoped TensorProduct
variable {C D : Algebra} {R : Region}

def contract (f : Module.Dual ℂ C) (D : Algebra) : C ⊗[ℂ] D →ₗ[ℂ] D :=
  (TensorProduct.lid ℂ D).toLinearMap.comp (f.rTensor D)

@[simp] theorem contract_pure (f : Module.Dual ℂ C) (x : C) (y : D) :
    contract f D (x ⊗ₜ[ℂ] y) = f x • y := by
  rw [contract,LinearMap.comp_apply,LinearMap.rTensor_tmul,LinearEquiv.coe_coe,TensorProduct.lid_tmul]

theorem contract_ext {u v : C ⊗[ℂ] D} (h : ∀ f : Module.Dual ℂ C,
    contract f D u = contract f D v) : u = v := by
  classical
  let b := Module.Basis.ofVectorSpace ℂ C
  apply (TensorProduct.equivFinsuppOfBasisLeft b).injective
  apply Finsupp.ext
  intro i
  rw [TensorProduct.equivFinsuppOfBasisLeft_apply,TensorProduct.equivFinsuppOfBasisLeft_apply]
  exact h (b.coord i)

theorem contraction (h : C ⊔ D = localAlg R) (hc : Graded C) (hd : Graded D)
    (hs : Supercommute C D) (a : C) (b : D) (u : C ⊗[ℂ] D) :
    normalizedTrace R (a.val * multiplication C D u * b.val) =
    normalizedTrace R ((contract (pairing R C a) D u).val * b.val) := by
  have c : C ≤ localAlg R := le_sup_left.trans h.le
  induction u with
  | tmul x y =>
    rw [multiplication_pure,← mul_assoc,mul_assoc (a.val * x.val),
      factor h hc hd hs (mul_mem a.property x.property) (mul_mem y.property b.property),
      contract_pure]
    change _ = normalizedTrace R ((normalizedTrace R (x.val * a.val) • y.val) * b.val)
    rw [smul_mul_assoc,normalizedTrace_smul,normalizedTrace_mul_comm (c a.property) (c x.property)]
  | add u v hu hv =>
    rw [map_add,mul_add,add_mul,normalizedTrace_add,hu,hv,map_add]
    change _ = normalizedTrace R (((contract (pairing R C a) D u).val + (contract (pairing R C a) D v).val) * b.val)
    rw [add_mul,normalizedTrace_add]

theorem contract_recovered (h : C ⊔ D = localAlg R) (hc : Graded C) (hd : Graded D)
    (hs : Supercommute C D) {u v : C ⊗[ℂ] D} (he : multiplication C D u = multiplication C D v)
    (f : Module.Dual ℂ C) : contract f D u = contract f D v := by
  have c : C ≤ localAlg R := le_sup_left.trans h.le
  have d : D ≤ localAlg R := le_sup_right.trans h.le
  obtain ⟨a,rfl⟩ := (perfect c).2 f
  apply Subtype.ext
  apply separate d (contract (pairing R C a) D u).property (contract (pairing R C a) D v).property
  intro b hb
  rw [normalizedTrace_mul_comm (d hb) (d (contract (pairing R C a) D u).property),
    normalizedTrace_mul_comm (d hb) (d (contract (pairing R C a) D v).property),
    ← contraction h hc hd hs a ⟨b,hb⟩ u,← contraction h hc hd hs a ⟨b,hb⟩ v,he]

theorem multiplication_injective (h : C ⊔ D = localAlg R) (hc : Graded C) (hd : Graded D)
    (hs : Supercommute C D) : Function.Injective (multiplication C D) :=
  fun _ _ he ↦ contract_ext (contract_recovered h hc hd hs he)

end Onsiteability.Cut
