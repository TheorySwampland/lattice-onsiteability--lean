import Onsiteability.TraceFaithful
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Trace duality on an arbitrary star subalgebra of a finite patch

We need the trace projection only as a universal property. No positivity,
factor assumption or tensor product presentation of the subalgebra is required.
-/

noncomputable section
namespace Onsiteability.Cut

abbrev Algebra := StarSubalgebra ℂ Op
variable {R : Region} {C : Algebra} {X Y : Op}

theorem finite (h : C ≤ localAlg R) : FiniteDimensional ℂ C := by
  let _ := finite_local R
  exact FiniteDimensional.of_injective (StarSubalgebra.inclusion h).toAlgHom.toLinearMap
    (StarSubalgebra.inclusion_injective h)

theorem separate (h : C ≤ localAlg R) (hx : X ∈ C) (hy : Y ∈ C)
    (he : ∀ Z ∈ C, normalizedTrace R (Z * X) = normalizedTrace R (Z * Y)) : X = Y := by
  apply sub_eq_zero.mp
  apply normalizedTrace_faithful (h (sub_mem hx hy))
  rw [mul_sub,← show ∀ A, traceLinear R A = normalizedTrace R A from fun _ ↦ rfl,
    map_sub]
  exact sub_eq_zero.mpr (he _ (star_mem (sub_mem hx hy)))

def pair (R : Region) (C : Algebra) (Y : Op) : Module.Dual ℂ C where
  toFun x := normalizedTrace R (x.val * Y)
  map_add' x y := by
    change normalizedTrace R ((x.val + y.val) * Y) = _
    rw [add_mul,normalizedTrace_add]
  map_smul' z x := by
    change normalizedTrace R ((z • x.val) * Y) = z * normalizedTrace R _
    rw [smul_mul_assoc,normalizedTrace_smul]

def pairing (R : Region) (C : Algebra) : C →ₗ[ℂ] Module.Dual ℂ C where
  toFun y := pair R C y.val
  map_add' y z := by
    apply LinearMap.ext
    intro x
    change normalizedTrace R (x.val * (y.val + z.val)) =
      normalizedTrace R (x.val * y.val) + normalizedTrace R (x.val * z.val)
    rw [mul_add,normalizedTrace_add]
  map_smul' a y := by
    apply LinearMap.ext
    intro x
    change normalizedTrace R (x.val * (a • y.val)) = a * normalizedTrace R (x.val * y.val)
    rw [mul_smul_comm,normalizedTrace_smul]

private theorem onto {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (f : V →ₗ[ℂ] Module.Dual ℂ V) (hi : Function.Injective f) :
    Function.Bijective f :=
  ⟨hi,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := f)
    (Subspace.dual_finrank_eq (K := ℂ) (V := V)).symm).mp hi⟩

theorem injective (h : C ≤ localAlg R) : Function.Injective (pairing R C) := by
  intro x y he
  apply Subtype.ext
  apply separate h x.property y.property
  intro z hz
  exact LinearMap.congr_fun he ⟨z,hz⟩

theorem perfect (h : C ≤ localAlg R) : Function.Bijective (pairing R C) := by
  let _ := finite h
  exact onto (V := C) (pairing R C) (injective h)

theorem project (h : C ≤ localAlg R) (Y : Op) :
    ∃ P ∈ C, ∀ X ∈ C, normalizedTrace R (X * P) = normalizedTrace R (X * Y) := by
  obtain ⟨p,hp⟩ := (perfect h).2 (pair R C Y)
  exact ⟨p.val,p.property,fun x hx ↦ LinearMap.congr_fun hp ⟨x,hx⟩⟩

end Onsiteability.Cut
