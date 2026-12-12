import Onsiteability.GradedTrace
import Mathlib.LinearAlgebra.TensorProduct.Submodule

/-!
# Ordered products span the generated algebra

The underlying vector-space tensor product maps by multiplication into
the physical algebra. Products in the opposite order are converted by
splitting off the odd summand, including when taking adjoints.
-/

noncomputable section
namespace Onsiteability.Cut

open scoped TensorProduct
variable {C D : Algebra} {R : Region} {X Y : Op}

abbrev space (C : Algebra) : Submodule ℂ Op := C.toSubalgebra.toSubmodule

theorem ordered (h : D ≤ localAlg R) (hc : Graded C) (hd : Graded D)
    (hs : Supercommute C D) : space D * space C ≤ space C * space D := by
  refine Submodule.mul_le.mpr (fun Y hy X hx ↦ ?_)
  obtain ⟨E,he,O,ho,hE,hO,rfl⟩ := split h hd hy
  rw [add_mul,((hs E he X hx).1 hE).eq,(hs O ho X hx).2 hO]
  exact add_mem (Submodule.mul_mem_mul hx he) (Submodule.mul_mem_mul (hc X hx) ho)

theorem product_mul (hs : space D * space C ≤ space C * space D) :
    space C * space D * (space C * space D) ≤ space C * space D := by
  have cc (A : Algebra) : space A * space A ≤ space A :=
    Submodule.mul_le.mpr fun _ hx _ hy ↦ A.mul_mem hx hy
  calc
    _ = space C * (space D * space C) * space D := by simp only [mul_assoc]
    _ ≤ space C * (space C * space D) * space D :=
      Submodule.smul_mono (Submodule.smul_mono le_rfl hs) le_rfl
    _ = space C * space C * (space D * space D) := by simp only [mul_assoc]
    _ ≤ _ := Submodule.smul_mono (cc C) (cc D)

theorem product_star (hs : space D * space C ≤ space C * space D)
    (hx : X ∈ space C * space D) : star X ∈ space C * space D := by
  refine Submodule.mul_induction_on hx (fun x hx y hy ↦ ?_) (fun x y hx hy ↦ ?_)
  · rw [star_mul]
    have hx' : star x ∈ C := star_mem (show x ∈ C from hx)
    have hy' : star y ∈ D := star_mem (show y ∈ D from hy)
    exact hs (Submodule.mul_mem_mul hy' hx')
  · rw [star_add]
    exact add_mem hx hy

theorem product_eq_sup (hs : space D * space C ≤ space C * space D) :
    space C * space D = space (C ⊔ D) := by
  refine le_antisymm (Submodule.mul_le.mpr fun _ hx _ hy ↦
    (C ⊔ D).mul_mem ((show C ≤ C ⊔ D from le_sup_left) hx)
      ((show D ≤ C ⊔ D from le_sup_right) hy)) ?_
  have hl {Z : Op} (hz : Z ∈ C) : Z ∈ space C * space D := by
    rw [← mul_one Z]
    exact Submodule.mul_mem_mul hz (one_mem D)
  intro Z hz
  have he := le_adjoin C D hz
  clear hz
  induction he using StarAlgebra.adjoin_induction with
  | mem z hz =>
    rcases hz with hz | hz
    · exact hl hz
    · rw [← one_mul z]
      exact Submodule.mul_mem_mul (one_mem C) hz
  | algebraMap z => exact hl (C.algebraMap_mem z)
  | add x y _ _ hx hy => exact add_mem hx hy
  | mul x y _ _ hx hy => exact product_mul hs (Submodule.mul_mem_mul hx hy)
  | star x _ hx => exact product_star hs hx

def multiplication (C D : Algebra) : C ⊗[ℂ] D →ₗ[ℂ] Op :=
  Submodule.mulMap (space C) (space D)

@[simp] theorem multiplication_pure (x : C) (y : D) :
    multiplication C D (x ⊗ₜ[ℂ] y) = x.val * y.val := rfl

theorem multiplication_range (h : C ⊔ D = localAlg R) (hc : Graded C) (hd : Graded D)
    (hs : Supercommute C D) :
    LinearMap.range (multiplication C D) = space (localAlg R) := by
  have he := ordered (le_sup_right.trans h.le) hc hd hs
  exact (Submodule.mulMap_range (space C) (space D)).trans ((product_eq_sup he).trans (congrArg space h))

end Onsiteability.Cut
