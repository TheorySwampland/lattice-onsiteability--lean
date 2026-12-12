import Onsiteability.TraceTensor

/-!
# The finite normalized trace is faithful and the patch has scalar center

Both statements refer to elements of the physical local algebra in its
ambient representation, where a patch projection need not have rank one.
-/

noncomputable section
namespace Onsiteability
open scoped Classical

variable {R : Region} {X : Op}

theorem TraceBasis.square {I : Type} [Fintype I] (m : TraceBasis R I) (z : I → ℂ) :
    normalizedTrace R (star (∑ i, z i • m.E i) * ∑ i, z i • m.E i) =
      ((∑ i, ‖z i‖ ^ 2 : ℝ) : ℂ) := by
  rw [star_sum,Finset.sum_mul,normalizedTrace_sum,Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [star_smul,smul_mul_assoc,normalizedTrace_smul,m.coefficient,mul_comm,Complex.star_def,
    Complex.mul_conj,Complex.normSq_eq_norm_sq]

theorem normalizedTrace_faithful (hx : X ∈ localAlg R)
    (hz : normalizedTrace R (star X * X) = 0) : X = 0 := by
  let m := TraceBasis.standard R
  obtain ⟨z,rfl⟩ := m.expansion hx
  rw [m.square,Complex.ofReal_eq_zero] at hz
  have h (i) : ‖z i‖ ^ 2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)).mp hz i (Finset.mem_univ i)
  have he (i) : z i = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp (h i))
  simp [he]

theorem local_center (hx : X ∈ localAlg R) (hc : ∀ Y ∈ localAlg R, Commute X Y) :
    ∃ z : ℂ, X = z • (1 : Op) := by
  let o : Label R := (fun _ ↦ false,fun _ ↦ 0)
  let P := operatorUnit R o o
  obtain ⟨z,hz⟩ := (operatorUnit_minimal R o).sandwich X hx
  have hp : X * P = z • P := by
    rw [← hz,(hc _ (operatorUnit_mem R o o)).symm.eq,mul_assoc,operatorUnit_row]
  have hi (i : Label R) : X * operatorUnit R i i = z • operatorUnit R i i := by
    have hv : X * operatorUnit R i o = z • operatorUnit R i o := by
      rw [(hc _ (operatorUnit_mem R i o)).eq]
      calc
        _ = operatorUnit R i o * (X * P) := by
          rw [← mul_assoc,(hc _ (operatorUnit_mem R i o)).symm.eq,mul_assoc,
            show operatorUnit R i o * P = _ from operatorUnit_col R i o,
            (hc _ (operatorUnit_mem R i o)).eq]
        _ = _ := by rw [hp,mul_smul_comm,show operatorUnit R i o * P = _ from operatorUnit_col R i o]
    rw [← operatorUnit_target R i o,← mul_assoc,hv,smul_mul_assoc]
  refine ⟨z,?_⟩
  have h := congrArg (fun f : Label R → Op ↦ ∑ i, f i) (funext hi)
  simpa only [← Finset.mul_sum,← Finset.smul_sum,operatorUnit_total,mul_one] using h

theorem local_center_trace (hx : X ∈ localAlg R) (hc : ∀ Y ∈ localAlg R, Commute X Y) :
    X = normalizedTrace R X • (1 : Op) := by
  obtain ⟨z,rfl⟩ := local_center hx hc
  rw [normalizedTrace_smul,normalizedTrace_one,mul_one]

end Onsiteability
