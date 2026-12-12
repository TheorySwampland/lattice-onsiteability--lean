import Onsiteability.Occupation

/-!
# The patch trace is the ordinary trace of the finite factor

We prove cyclicity on the actual local algebra and compute all the
Hilbert-Schmidt inner products of the ordered basis. Neither assertion
is made on the ambient algebra of operators on the infinite representation.
-/

noncomputable section
namespace Onsiteability
open scoped Classical InnerProductSpace

def patchFunctional (R : Region) : Op →ₗ[ℂ] ℂ where
  toFun := patchTrace R
  map_add' _ _ := by simp [patchTrace,inner_add_right,Finset.sum_add_distrib]
  map_smul' _ _ := by
    simp only [patchTrace, RingHom.id_apply, smul_apply, inner_smul_right,
      smul_eq_mul, Finset.mul_sum]

theorem patchTrace_sum {ι : Type} (R : Region) (s : Finset ι) (F : ι → Op) :
    patchTrace R (∑ i ∈ s, F i) = ∑ i ∈ s, patchTrace R (F i) :=
  map_sum (patchFunctional R) _ _

theorem patchTrace_smul (R : Region) (z : ℂ) (X : Op) :
    patchTrace R (z • X) = z * patchTrace R X :=
  map_smul (patchFunctional R) _ _

@[simp] theorem patchTrace_zero (R : Region) : patchTrace R 0 = 0 :=
  map_zero (patchFunctional R)

@[simp] theorem patchTrace_one (R : Region) :
    patchTrace R 1 = Fintype.card (Label R) := by
  calc
    _ = patchTrace R (∑ a, operatorUnit R a a) := by rw [operatorUnit_total]
    _ = _ := by simp [patchTrace_sum,patchTrace_diagonal]

theorem patchTrace_diag_mul (R : Region) (a : Label R) (X : Op) :
    patchTrace R (operatorUnit R a a * X) = patchTrace R (X * operatorUnit R a a) := by
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [op_mul_apply,op_mul_apply,← ContinuousLinearMap.adjoint_inner_left,
    ← ContinuousLinearMap.star_eq_adjoint,operatorUnit_star,diagonal_acts]
  split <;> simp

theorem patchTrace_unit_mul (R : Region) (a b : Label R) {X : Op} (hX : X ∈ localAlg R) :
    patchTrace R (operatorUnit R a b * X) = patchTrace R (X * operatorUnit R a b) := by
  let V := operatorUnit R a b
  let P := operatorUnit R a a
  let Q := operatorUnit R b b
  have hp : P * V = V := operatorUnit_row R a b
  have hq : V * Q = V := operatorUnit_col R a b
  have hs : star V * V = Q := operatorUnit_source R a b
  obtain ⟨z,hz⟩ := (operatorUnit_minimal R a).sandwich (V*X)
    (mul_mem (operatorUnit_mem R a b) hX)
  change P * (V*X) * P = z • P at hz
  rw [← mul_assoc P, hp] at hz
  have he : Q * (X*V) = z • Q := by
    calc
      _ = star V * (V*X*P) * V := by rw [mul_assoc _ (V*X*P), mul_assoc (V*X), hp, mul_assoc V, ← mul_assoc (star V) V, hs]
      _ = _ := by rw [hz,mul_smul_comm,smul_mul_assoc,mul_assoc,hp,hs]
  calc
    _ = patchTrace R (P*(V*X)) := by rw [← mul_assoc P,hp]
    _ = patchTrace R (V*X*P) := patchTrace_diag_mul _ _ _
    _ = z := by rw [hz,patchTrace_smul,show patchTrace R P = 1 from patchTrace_diagonal _ _,mul_one]
    _ = patchTrace R (Q*(X*V)) := by rw [he,patchTrace_smul,show patchTrace R Q = 1 from patchTrace_diagonal _ _,mul_one]
    _ = _ := by rw [show patchTrace R (Q*(X*V)) = patchTrace R (X*V*Q) from patchTrace_diag_mul _ _ _,
      mul_assoc,hq]

theorem patchTrace_mul_comm {R : Region} {X Y : Op}
    (hX : X ∈ localAlg R) (hY : Y ∈ localAlg R) : patchTrace R (X*Y) = patchTrace R (Y*X) := by
  obtain ⟨z,hz⟩ := operatorUnit_span R hX
  rw [hz]
  simp only [Finset.sum_mul, Finset.mul_sum, patchTrace_sum, smul_mul_assoc,
    mul_smul_comm,patchTrace_smul,patchTrace_unit_mul _ _ _ hY]

theorem patchTrace_conjugate {R : Region} {X : Op} {u : U} (hu : u.val ∈ localAlg R)
    (hx : X ∈ localAlg R) : patchTrace R (conjugate u X) = patchTrace R X := by
  rw [conjugate_apply,patchTrace_mul_comm (mul_mem hu hx) (star_mem hu),
    ← mul_assoc,u.property.1,one_mul]

/-- Disjoint ranges imply a zero product of the adjoint and the other word. -/
theorem star_unit_mul_of_ne {R : Region} {a c : Label R} (h : a ≠ c) (b d : Label R) :
    star (operatorUnit R a b) * operatorUnit R c d = 0 := by
  have he := congrArg star (operatorUnit_row R a b)
  rw [star_mul,operatorUnit_star] at he
  calc
    _ = star (operatorUnit R a b) * operatorUnit R a a *
        (operatorUnit R c c * operatorUnit R c d) := by rw [he,operatorUnit_row]
    _ = 0 := by rw [mul_assoc,← mul_assoc (operatorUnit R a a),operatorUnit_orth h,zero_mul,mul_zero]

theorem unit_mul_star_of_ne {R : Region} {b d : Label R} (h : b ≠ d) (a c : Label R) :
    operatorUnit R a b * star (operatorUnit R c d) = 0 := by
  have he := congrArg star (operatorUnit_col R c d)
  rw [star_mul,operatorUnit_star] at he
  calc
    _ = operatorUnit R a b * operatorUnit R b b *
        (operatorUnit R d d * star (operatorUnit R c d)) := by rw [he,operatorUnit_col]
    _ = 0 := by rw [mul_assoc,← mul_assoc (operatorUnit R b b),operatorUnit_orth h,zero_mul,mul_zero]

/-- Orthogonality and the common normalization of every ordered matrix entry.
This includes all odd entries. -/
theorem operatorUnit_hs (R : Region) (a b c d : Label R) :
    patchTrace R (star (operatorUnit R a b) * operatorUnit R c d) =
      if a = c ∧ b = d then 1 else 0 := by
  by_cases ha : a = c
  · subst c
    by_cases hb : b = d
    · subst d
      rw [operatorUnit_source,patchTrace_diagonal,ite_eq_left ⟨rfl,rfl⟩]
    · rw [patchTrace_mul_comm (star_mem (operatorUnit_mem R a b)) (operatorUnit_mem R a d),
        unit_mul_star_of_ne (Ne.symm hb),patchTrace_zero,ite_eq_right (fun h ↦ hb h.2)]
  · rw [star_unit_mul_of_ne ha,patchTrace_zero,ite_eq_right (fun h ↦ ha h.1)]

end Onsiteability
