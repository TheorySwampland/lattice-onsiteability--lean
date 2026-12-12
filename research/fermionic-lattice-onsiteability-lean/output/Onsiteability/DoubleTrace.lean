import Onsiteability.TwistTrace

/-! # The dimension identity for complementary graded factors -/

noncomputable section
namespace Onsiteability.Cut.DualBasis

variable {R : Region} {C D A B : Algebra} {I J S T K : Type}
  [Fintype I] [Fintype J] [Fintype S] [Fintype T] [Fintype K]
  (p : DualBasis R C I) (q : DualBasis R D J)
  (s : DualBasis R A S) (t : DualBasis R B T) (r : DualBasis R (localAlg R) K)

theorem trace_average :
    (∑ i, normalizedTrace R (r.F i * p.avg (s.avg (r.E i)))) =
      (states R : ℂ)^2 * p.overlap s := by
  have e (i : K) : normalizedTrace R (r.F i * p.avg (s.avg (r.E i))) =
      ∑ j, ∑ k, normalizedTrace R
        (r.F i * (p.E j * s.E k * r.E i * (s.F k * p.F j))) := by
    simp only [avg,Finset.mul_sum,Finset.sum_mul,normalizedTrace_sum,mul_assoc]
  simp_rw [e]
  rw [Finset.sum_comm,p.change_right s s.flip,overlap_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl (fun j _ ↦ ?_)
  rw [Finset.sum_comm,Finset.mul_sum]
  refine Finset.sum_congr rfl (fun k _ ↦ ?_)
  rw [r.trace_sandwich (mul_mem (p.l j) (s.l k)),
    normalizedTrace_mul_comm (p.l j) (s.l k),
    normalizedTrace_mul_comm (s.r k) (p.r j),mul_assoc]
  rfl

/-- Squared overlaps are related by exactly the dimension quotient, with
no restriction on the parity of the basis vectors. -/
theorem complement (h : C ⊔ D = localAlg R) (hc : Graded C) (hd : Graded D)
    (hs : Supercommute C D) (h' : A ⊔ B = localAlg R) (ha : Graded A) (hb : Graded B)
    (hs' : Supercommute A B) :
    (Module.finrank ℂ C : ℂ) * (Module.finrank ℂ A : ℂ) * q.overlap t =
      (states R : ℂ)^2 * p.overlap s := by
  let b := standard (le_refl (localAlg R))
  exact (p.trace_graded q b s t h hc hd hs h' ha hb hs').symm.trans (p.trace_average s b)

end Onsiteability.Cut.DualBasis
