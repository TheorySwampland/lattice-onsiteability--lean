import Onsiteability.Trace
import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.LinearAlgebra.Dimension.Finite

/-!
# A basis of the full finite graded operator algebra

The coordinates are extracted by the unnormalized patch trace. There are
exactly d² independent entries for d joint physical labels, including the
zero-mode and empty-region cases.
-/

noncomputable section
namespace Onsiteability
open scoped Classical

/-- Number of local states, with no ambient multiplicity. -/
def states (R : Region) := Fintype.card (Label R)

theorem states_pos (R : Region) : 0 < states R := by
  let _ : Nonempty (Label R) := ⟨(fun _ ↦ false,fun _ ↦ 0)⟩
  exact Fintype.card_pos

/-- Entries of the occupation basis as elements of the actual subalgebra. -/
def entryVector (R : Region) (i : Label R × Label R) : localAlg R :=
  ⟨operatorUnit R i.1 i.2,operatorUnit_mem _ _ _⟩

theorem project_entry (R : Region) (z : Label R × Label R → ℂ) (i : Label R × Label R) :
    patchTrace R (star (operatorUnit R i.1 i.2) *
      (∑ j : Label R × Label R, z j • operatorUnit R j.1 j.2)) = z i := by
  rw [Finset.mul_sum,patchTrace_sum,Finset.sum_eq_single i]
  · rw [mul_smul_comm,patchTrace_smul,operatorUnit_hs,ite_eq_left ⟨rfl,rfl⟩,mul_one]
  · intro j _ hj
    rw [mul_smul_comm,patchTrace_smul,operatorUnit_hs,
      ite_eq_right (fun h ↦ hj (Prod.ext h.1 h.2).symm),mul_zero]
  · simp

theorem entry_independent (R : Region) : LinearIndependent ℂ (entryVector R) := by
  refine Fintype.linearIndependent_iff.mpr fun z hz i ↦ ?_
  have he := congrArg (localAlg R).subtype hz
  rw [map_sum,map_zero] at he
  simp only [map_smul] at he
  change ∑ j : Label R × Label R, z j • operatorUnit R j.1 j.2 = 0 at he
  rw [← project_entry R z i,he,mul_zero,patchTrace_zero]

theorem entry_span (R : Region) :
    ⊤ ≤ Submodule.span ℂ (Set.range (entryVector R)) := by
  intro X _
  obtain ⟨z,hz⟩ := operatorUnit_span R X.property
  have he : X = ∑ i : Label R × Label R, z i.1 i.2 • entryVector R i := by
    apply (show Function.Injective (localAlg R).subtype from fun _ _ h ↦ Subtype.ext h)
    rw [map_sum,Fintype.sum_prod_type]
    simp only [map_smul]
    exact hz
  rw [he]
  exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i,rfl⟩)

/-- The same ordered entries used in overlapSq form a basis, without
compressing the local algebra to the even sector. -/
def localBasis (R : Region) : Module.Basis (Label R × Label R) ℂ (localAlg R) :=
  Module.Basis.mk (entry_independent R) (entry_span R)

@[simp] theorem localBasis_apply (R : Region) (a b : Label R) :
    (localBasis R (a,b)).val = operatorUnit R a b := by
  rw [localBasis,Module.Basis.mk_apply]
  rfl

theorem finite_local (R : Region) : FiniteDimensional ℂ (localAlg R) :=
  Module.Finite.of_basis (localBasis R)

theorem local_finrank (R : Region) :
    Module.finrank ℂ (localAlg R) = (states R)^2 := by
  rw [Module.finrank_eq_card_basis (localBasis R),Fintype.card_prod,states,pow_two]

end Onsiteability
