import Onsiteability.Net
import Onsiteability.Rephasing

/-!
# Unitary phases and honest characters

Atlas 96, finite-volume convention and the last clause of the obstruction.
A phase acts as the scalar operator in the very same Hilbert representation.
-/

noncomputable section
namespace Onsiteability

/-- The multiplicative circle of phases. -/
abbrev Phase : Type := unitary ℂ

/-- Inclusion of a scalar phase into the unitary group of the full algebra. -/
def phase : Phase →* U where
  toFun z := ⟨algebraMap ℂ Op z.val, Unitary.map_mem (StarAlgHom.ofId ℂ Op) z.property⟩
  map_one' := Subtype.ext (map_one (algebraMap ℂ Op))
  map_mul' z w := Subtype.ext (map_mul (algebraMap ℂ Op) z.val w.val)

@[simp] theorem phase_val (z : Phase) : (phase z).val = algebraMap ℂ Op z.val := rfl

theorem phase_central : ScalarMap phase :=
  fun z u ↦ Subtype.ext (Algebra.commutes z.val u.val)

theorem phase_local (R : Region) (z : Phase) : LocalEven R (phase z) :=
  ⟨(localAlg R).algebraMap_mem z.val, grade.toAlgEquiv.commutes z.val⟩

theorem hilbert_nontrivial : Nontrivial Hilbert := by
  classical
  let ψ : Hilbert := lp.single (E := fun _ : Configuration ↦ Fock) 2 (fun _ ↦ 0)
    (CStarAlgebra.fockVacuum Address 1)
  have hn : ‖ψ‖ = 1 := by
    unfold ψ
    rw [lp.norm_single (by norm_num), CStarAlgebra.norm_fockVacuum]
  exact ⟨ψ, 0, by intro h; rw [h, norm_zero] at hn; exact zero_ne_one hn⟩

theorem phase_injective : Function.Injective phase := by
  intro z w h
  apply Subtype.ext
  have he : algebraMap ℂ Op z.val = algebraMap ℂ Op w.val := congrArg Subtype.val h
  let _ := hilbert_nontrivial
  exact (algebraMap ℂ Op).injective he

end Onsiteability
