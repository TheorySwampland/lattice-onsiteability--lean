import Onsiteability.CornerDimension
import Onsiteability.CutOverlap
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap

/-! # Classification applied to actual finite support algebras -/

noncomputable section
namespace Onsiteability.Cut

variable {C D : Algebra} {R : Region}

theorem closed (c : C ≤ localAlg R) : IsClosed (C : Set Op) := by
  let _ : FiniteDimensional ℂ (space C) := finite c
  exact (space C).isClosed_of_finiteDimensional

theorem nontrivial (c : C ≤ localAlg R) : Nontrivial C := by
  let _ := finite c
  exact Module.finrank_pos_iff.mp (positive c)

def grading (c : C ≤ localAlg R) (hc : Graded C) : C ≃⋆ₐ[ℂ] C where
  toFun x := ⟨grade x.val,hc _ x.property⟩
  invFun x := ⟨grade x.val,hc _ x.property⟩
  left_inv x := Subtype.ext (twice (c x.property))
  right_inv x := Subtype.ext (twice (c x.property))
  map_mul' x y := Subtype.ext (map_mul grade x.val y.val)
  map_add' x y := Subtype.ext (map_add grade x.val y.val)
  map_smul' a x := Subtype.ext (map_smul grade a x.val)
  map_star' x := Subtype.ext (map_star grade x.val)

theorem grading_involutive (c : C ≤ localAlg R) (hc : Graded C) :
    Function.Involutive (grading c hc) := fun x ↦ Subtype.ext (twice (c x.property))

theorem invariant_idempotent (c : C ≤ localAlg R) (hc : Graded C) (he : ScalarEvenCenter R C)
    (p : C) (hz : p ∈ Subsemigroup.center C) (hi : IsIdempotentElem p)
    (hp : grading c hc p = p) : p = 0 ∨ p = 1 := by
  have h : IsEven p.val := congrArg Subtype.val hp
  have ht : ∀ Y ∈ C, Commute p.val Y := by
    intro Y hy
    exact congrArg Subtype.val (Subsemigroup.mem_center_iff.mp hz ⟨Y,hy⟩).symm
  have s := he _ p.property h ht
  by_cases h₀ : p.val = 0
  · exact Or.inl (Subtype.ext h₀)
  have sq : p.val * p.val = p.val := congrArg Subtype.val hi.eq
  have e : (normalizedTrace R p.val - 1) • p.val = 0 := by
    rw [sub_smul,one_smul,sub_eq_zero]
    calc
      _ = (normalizedTrace R p.val • (1 : Op)) * p.val := by rw [smul_mul_assoc,one_mul]
      _ = _ := by rw [← s,sq]
  have h₁ := sub_eq_zero.mp ((smul_eq_zero.mp e).resolve_right h₀)
  rw [h₁,one_smul] at s
  exact Or.inr (Subtype.ext s)

theorem graded_dimension (c : C ≤ localAlg R) (hc : Graded C) (he : ScalarEvenCenter R C) :
    ∃ n : ℕ, 0 < n ∧ (Module.finrank ℂ C = n ^ 2 ∨ Module.finrank ℂ C = 2 * n ^ 2) := by
  let _ := finite c
  let _ := closed c
  let _ := nontrivial c
  exact Corner.dimension (grading c hc) (grading_involutive c hc) (invariant_idempotent c hc he)

theorem graded_full (c : C ≤ localAlg R) (hc : Graded C) (he : ScalarEvenCenter R C)
    {d : ℕ} (hd : Module.finrank ℂ C = d ^ 2) : Nonempty (C ≃⋆ₐ[ℂ] Corner.Mat d) := by
  let _ := finite c
  let _ := closed c
  let _ := nontrivial c
  exact Corner.full (grading c hc) (grading_involutive c hc) (invariant_idempotent c hc he) hd

theorem full_local (R : Region) : Nonempty (localAlg R ≃⋆ₐ[ℂ] Corner.Mat (states R)) :=
  graded_full le_rfl (graded_local R) (scalar_even_full R) (local_finrank R)

end Onsiteability.Cut
