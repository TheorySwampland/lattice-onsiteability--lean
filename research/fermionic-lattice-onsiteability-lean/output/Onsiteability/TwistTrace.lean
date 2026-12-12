import Onsiteability.BilinearOverlap

/-! # Tracing two graded projections through the same parity twist -/

noncomputable section
namespace Onsiteability.Cut.DualBasis

variable {R : Region} {C D : Algebra} {I J T : Type} [Fintype I] [Fintype J] [Fintype T]
  (p : DualBasis R C I) (q : DualBasis R D J) (r : DualBasis R (localAlg R) T)

theorem contract_twists {X Y : Op} (hx : X ∈ localAlg R) (hy : Y ∈ localAlg R) :
    (∑ i, normalizedTrace R (Y * twist R (r.E i)) * normalizedTrace R (r.F i * twist R X)) =
      normalizedTrace R (Y * X) := by
  calc
    _ = normalizedTrace R
        (transposeTwist R Y * ∑ i, normalizedTrace R (r.F i * twist R X) • r.E i) := by
      rw [Finset.mul_sum,normalizedTrace_sum]
      refine Finset.sum_congr rfl (fun i _ ↦ ?_)
      rw [trace_twist (r.l i) hy,mul_smul_comm,normalizedTrace_smul,mul_comm]
    _ = _ := by rw [r.expand (twist_mem hx),← trace_twist (twist_mem hx) hy,twist_twice hx]

theorem trace_projections :
    (∑ i, normalizedTrace R (r.F i * twist R (p.proj (q.proj (twist R (r.E i)))))) =
      p.overlap q := by
  have e (i : T) :
      normalizedTrace R (r.F i * twist R (p.proj (q.proj (twist R (r.E i))))) =
        ∑ j, normalizedTrace R (q.proj (p.F j) * twist R (r.E i)) *
          normalizedTrace R (r.F i * twist R (p.E j)) := by
    rw [trace_twist (p.proj_mem _) (r.r i),proj,Finset.mul_sum,normalizedTrace_sum]
    refine Finset.sum_congr rfl (fun j _ ↦ ?_)
    rw [mul_smul_comm,normalizedTrace_smul,q.proj_swap (p.r j),trace_twist (p.l j) (r.r i)]
  simp_rw [e]
  rw [Finset.sum_comm,overlap]
  exact Finset.sum_congr rfl fun j _ ↦
    (r.contract_twists (p.l j) (q.proj_mem (p.F j))).trans (q.proj_swap (p.r j)).symm

variable {A B : Algebra} {S U₀ : Type} [Fintype S] [Fintype U₀]
  (s : DualBasis R A S) (t : DualBasis R B U₀)

theorem trace_graded (h : C ⊔ D = localAlg R) (hc : Graded C) (hd : Graded D)
    (hs : Supercommute C D) (h' : A ⊔ B = localAlg R) (ha : Graded A) (hb : Graded B)
    (hs' : Supercommute A B) :
    (∑ i, normalizedTrace R (r.F i * p.avg (s.avg (r.E i)))) =
      (Module.finrank ℂ C : ℂ) * (Module.finrank ℂ A : ℂ) * q.overlap t := by
  rw [← q.trace_projections t r,Finset.mul_sum]
  refine Finset.sum_congr rfl (fun i _ ↦ ?_)
  rw [p.avg_eq q h hc hd hs (s.avg_mem (r.l i)),s.twisted_projection t h' ha hb hs' (r.l i),
    q.proj_smul,twist_smul,mul_smul_comm,mul_smul_comm,normalizedTrace_smul,
    normalizedTrace_smul,mul_assoc]

end Onsiteability.Cut.DualBasis
