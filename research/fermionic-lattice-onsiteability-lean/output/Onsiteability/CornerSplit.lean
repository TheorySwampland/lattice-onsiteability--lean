import PaperLib.Analysis.CStarAlgebra.FiniteSimple
import PaperLib.Analysis.CStarAlgebra.FiniteCorner
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# A central corner and its graded partner

For an involution without nontrivial invariant central idempotents, any
nonzero central projection is either one or has complementary image.
The latter case has two identical corners exchanged by the involution.
-/

noncomputable section
namespace Onsiteability.Corner
open CStarAlgebra

variable {A : Type} [CStarAlgebra A] (g : A ≃⋆ₐ[ℂ] A) {z : A}

def Indecomposable : Prop :=
  ∀ p ∈ Subsemigroup.center A, IsIdempotentElem p → g p = p → p = 0 ∨ p = 1

theorem orbit (hg : Function.Involutive g) (hi : Indecomposable g)
    (hz : IsMinCentralStarProj z) :
    z = 1 ∨ (z * g z = 0 ∧ z + g z = 1) := by
  have a := Subsemigroup.mem_center_iff.mp hz.2.1
  have b : ∀ y, y * g z = g z * y := by
    intro y
    obtain ⟨x,rfl⟩ := g.surjective y
    change g x * g z = g z * g x
    rw [← map_mul,← map_mul,a x]
  have c : z * g z ∈ Subsemigroup.center A := by
    refine Subsemigroup.mem_center_iff.mpr (fun x ↦ ?_)
    rw [← mul_assoc,a x,mul_assoc,b x,mul_assoc]
  have zz := hz.1.isIdempotentElem.eq
  have gg : g z * g z = g z := by rw [← map_mul,zz]
  have e : IsIdempotentElem (z * g z) := by
    change z * g z * (z * g z) = z * g z
    rw [mul_assoc,← mul_assoc (g z),a (g z),mul_assoc z (g z),gg,← mul_assoc,zz]
  have t : g (z * g z) = z * g z := by rw [map_mul,hg,a (g z)]
  rcases hi _ c e t with h | h
  · have hc : z + g z ∈ Subsemigroup.center A := by
      refine Subsemigroup.mem_center_iff.mpr (fun x ↦ ?_)
      rw [mul_add,a x,b x,add_mul]
    have he : IsIdempotentElem (z + g z) := by
      change (z + g z) * (z + g z) = _
      rw [add_mul,mul_add,mul_add,zz,a (g z),h,gg,add_zero,zero_add]
    have ht : g (z + g z) = z + g z := by rw [map_add,hg,add_comm]
    rcases hi _ hc he ht with h₀ | h₁
    · have eq := congrArg (z * ·) h₀
      rw [mul_add,zz,h,add_zero,mul_zero] at eq
      exact False.elim (hz.2.2.1 eq)
    · exact Or.inr ⟨h,h₁⟩
  · have eq := congrArg (z * ·) h
    rw [← mul_assoc,zz,h,mul_one] at eq
    exact Or.inl eq.symm

abbrev Block (hz : IsMinCentralStarProj z) := centralCorner hz.1 hz.2.1

def whole (hz : IsMinCentralStarProj z) (h : z = 1) : A ≃⋆ₐ[ℂ] Block hz where
  toFun x := ⟨x,show z * x = x by rw [h,one_mul]⟩
  invFun x := x.val
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  map_mul' _ _ := rfl
  map_star' _ := rfl

def project (hz : IsMinCentralStarProj z) (x : A) : Block hz :=
  ⟨z*x,show z * (z*x) = z*x by rw [← mul_assoc,hz.1.isIdempotentElem.eq]⟩

theorem project_mul (hz : IsMinCentralStarProj z) (x y : A) :
    project hz (x*y) = project hz x * project hz y := by
  apply Subtype.ext
  change z * (x*y) = z * x * (z * y)
  rw [mul_assoc z x (z*y),← mul_assoc x z,Subsemigroup.mem_center_iff.mp hz.2.1 x,
    mul_assoc z x y,← mul_assoc z z,hz.1.isIdempotentElem.eq]

theorem project_star (hz : IsMinCentralStarProj z) (x : A) :
    project hz (star x) = star (project hz x) := by
  apply Subtype.ext
  change z * star x = star (z*x)
  rw [star_mul,hz.1.isSelfAdjoint.star_eq,Subsemigroup.mem_center_iff.mp hz.2.1]

end Onsiteability.Corner
