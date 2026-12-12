import Onsiteability.Casimir

/-!
# The commutant average for a graded factor

A scalar even center suffices to normalize the Casimir operator.
This also covers a pair of ordinary blocks exchanged by the grading.
-/

noncomputable section
namespace Onsiteability.Cut

variable {R : Region} {C D : Algebra} {I : Type} [Fintype I] {X Z : Op}

def ScalarEvenCenter (R : Region) (C : Algebra) : Prop :=
  ∀ P ∈ C, IsEven P → (∀ Y ∈ C, Commute P Y) → P = normalizedTrace R P • (1 : Op)

theorem scalar_even_center (h : C ⊔ D = localAlg R) (hd : Graded D) (hs : Supercommute C D) :
    ScalarEvenCenter R C := by
  intro P hp he hc
  have c : C ≤ localAlg R := le_sup_left.trans h.le
  have d : D ≤ localAlg R := le_sup_right.trans h.le
  exact local_center_trace (c hp) (central h hc (fun Y hy ↦ ((hs.symm d hd) P hp Y hy).1 he))

theorem scalar_even_full (R : Region) : ScalarEvenCenter R (localAlg R) :=
  fun _ hp _ ↦ local_center_trace hp

namespace DualBasis
variable (p : DualBasis R C I)

theorem avg_one (hc : Graded C) (he : ScalarEvenCenter R C) :
    p.avg 1 = (Module.finrank ℂ C : ℂ) • (1 : Op) := by
  have ht : p.avg 1 ∈ C := sum_mem fun i _ ↦
    mul_mem (mul_mem (p.left i) (one_mem C)) (p.right i)
  exact (he _ ht (p.avg_even hc) (fun _ hy ↦ p.avg_central hy 1)).trans
    (congrArg (fun z : ℂ ↦ z • (1 : Op)) p.avg_one_trace)

theorem avg_pair (hc : Graded C) (he : ScalarEvenCenter R C) (hz : Z ∈ localAlg R)
    (hz' : ∀ Y ∈ C, Commute Z Y) (hx : X ∈ localAlg R) :
    normalizedTrace R (Z * p.avg X) = (Module.finrank ℂ C : ℂ) * normalizedTrace R (Z * X) := by
  have e (i : I) :
      normalizedTrace R (Z * (p.E i * X * p.F i)) =
        normalizedTrace R ((p.F i * 1 * p.E i) * (Z * X)) := by
    rw [← mul_assoc,normalizedTrace_mul_comm (mul_mem hz (mul_mem (p.l i) hx)) (p.r i),
      ← mul_assoc Z,(hz' _ (p.left i)).eq,mul_one,mul_assoc,mul_assoc]
  have s : normalizedTrace R (Z * p.avg X) =
      normalizedTrace R (p.flip.avg 1 * (Z * X)) := by
    rw [avg,avg,Finset.mul_sum,Finset.sum_mul,normalizedTrace_sum,normalizedTrace_sum]
    exact Finset.sum_congr rfl fun i _ ↦ e i
  rw [s,p.flip.avg_one hc he,smul_mul_assoc,one_mul,normalizedTrace_smul]

theorem avg_trace (hc : Graded C) (he : ScalarEvenCenter R C) (hx : X ∈ localAlg R) :
    normalizedTrace R (p.avg X) = (Module.finrank ℂ C : ℂ) * normalizedTrace R X := by
  simpa only [one_mul] using p.avg_pair hc he (one_mem (localAlg R)) (fun _ _ ↦ Commute.one_left _) hx

theorem avg_full (p : DualBasis R (localAlg R) I) (hx : X ∈ localAlg R) :
    p.avg X = ((states R : ℂ) ^ 2 * normalizedTrace R X) • (1 : Op) := by
  rw [local_center_trace (p.avg_mem hx) (fun _ hy ↦ p.avg_central hy _),
    p.avg_trace (graded_local R) (scalar_even_full R) hx,local_finrank,Nat.cast_pow]

theorem trace_sandwich (p : DualBasis R (localAlg R) I) (hx : X ∈ localAlg R) (Y : Op) :
    (∑ i, normalizedTrace R (p.F i * (X * p.E i * Y))) =
      (states R : ℂ) ^ 2 * normalizedTrace R X * normalizedTrace R Y := by
  have e : (∑ i, normalizedTrace R (p.F i * (X * p.E i * Y))) =
      normalizedTrace R (p.flip.avg X * Y) := by
    simp only [avg,flip,Finset.sum_mul,normalizedTrace_sum,mul_assoc]
  rw [e,p.flip.avg_full hx,smul_mul_assoc,one_mul,normalizedTrace_smul]

end DualBasis
end Onsiteability.Cut
