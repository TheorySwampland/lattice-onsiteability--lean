import Onsiteability.Minimal

/-!
# Matrix units from one common column of the ordered CAR basis

The raw matrix entries need not multiply with a positive sign on the
graded tensor product. Taking a fixed source column first gives honest
matrix units on every finite region, with the same diagonal projections.
-/

noncomputable section
namespace Onsiteability
open scoped Classical

namespace FullUnits

def entry (R : Region) (o i j : Label R) := operatorUnit R i o * star (operatorUnit R j o)

theorem corner (R : Region) (o i j : Label R) :
    star (operatorUnit R i o) * operatorUnit R j o =
      if i = j then operatorUnit R o o else 0 := by
  by_cases h : i = j
  · subst j
    rw [ite_eq_left rfl,operatorUnit_source]
  rw [ite_eq_right h]
  have he := congrArg star (operatorUnit_row R i o)
  rw [star_mul,operatorUnit_star] at he
  conv_lhs =>
    lhs
    rw [← he]
  conv_lhs =>
    rhs
    rw [← operatorUnit_row R j o]
  rw [mul_assoc,← mul_assoc (operatorUnit R i i),operatorUnit_orth h,zero_mul,mul_zero]

theorem entry_mul (R : Region) (o i j k l : Label R) :
    entry R o i j * entry R o k l = if j = k then entry R o i l else 0 := by
  unfold entry
  rw [mul_assoc,← mul_assoc (star _),corner]
  by_cases h : j = k
  · rw [ite_eq_left h,ite_eq_left h,← mul_assoc,operatorUnit_col]
  · rw [ite_eq_right h,ite_eq_right h,zero_mul,mul_zero]

theorem entry_star (R : Region) (o i j : Label R) :
    star (entry R o i j) = entry R o j i := by rw [entry,star_mul,star_star,entry]

theorem entry_mem (R : Region) (o i j : Label R) :
    entry R o i j ∈ localAlg R := mul_mem (operatorUnit_mem _ _ _) (star_mem (operatorUnit_mem _ _ _))

theorem entry_diag (R : Region) (o i : Label R) : entry R o i i = operatorUnit R i i :=
  operatorUnit_target _ _ _

theorem entry_expand (R : Region) (o : Label R) {X : Op} (hx : X ∈ localAlg R) :
    ∃ z : Label R → Label R → ℂ, X = ∑ i, ∑ j, z i j • entry R o i j := by
  have aux (i j : Label R) :
      ∃ z : ℂ, operatorUnit R i i * X * operatorUnit R j j = z • entry R o i j := by
    let Y := star (operatorUnit R i o) * X * operatorUnit R j o
    obtain ⟨z,hz⟩ := (operatorUnit_minimal R o).sandwich Y
      (mul_mem (mul_mem (star_mem (operatorUnit_mem R i o)) hx) (operatorUnit_mem R j o))
    have ht := congrArg (fun W ↦ operatorUnit R i o * W * star (operatorUnit R j o)) hz
    rw [← mul_assoc (operatorUnit R i o),← mul_assoc (operatorUnit R i o),operatorUnit_col,
      mul_smul_comm,smul_mul_assoc,operatorUnit_col] at ht
    refine ⟨z,?_⟩
    unfold Y at ht
    rw [← mul_assoc (operatorUnit R i o),← mul_assoc (operatorUnit R i o),operatorUnit_target,
      mul_assoc _ (operatorUnit R j o),operatorUnit_col,
      mul_assoc _ (operatorUnit R j o),operatorUnit_target] at ht
    exact ht
  choose z hz using aux
  refine ⟨z,?_⟩
  simp_rw [← hz,← Finset.mul_sum,operatorUnit_total,mul_one]
  rw [← Finset.sum_mul,operatorUnit_total,one_mul]

end FullUnits
end Onsiteability
