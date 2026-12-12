import Onsiteability.DualBasis

/-!
# The finite trace Casimir sum

The formula uses a basis with its trace dual. It commutes with the whole
subalgebra and is independent of the choice of basis.
-/

noncomputable section
namespace Onsiteability.Cut.DualBasis

variable {R : Region} {C : Algebra} {I J : Type} [Fintype I] [Fintype J]
  (p : DualBasis R C I) {X Y : Op}

def avg (X : Op) : Op := ∑ i, p.E i * X * p.F i

theorem avg_mem (hx : X ∈ localAlg R) : p.avg X ∈ localAlg R :=
  sum_mem fun _ _ ↦ mul_mem (mul_mem (p.l _) hx) (p.r _)

theorem avg_smul (a : ℂ) (X : Op) : p.avg (a • X) = a • p.avg X := by
  simp only [avg,mul_smul_comm,smul_mul_assoc,Finset.smul_sum]

theorem avg_sum {T : Type} [Fintype T] (f : T → Op) :
    p.avg (∑ i, f i) = ∑ i, p.avg (f i) := by
  simp only [avg,Finset.mul_sum,Finset.sum_mul]
  exact Finset.sum_comm

theorem avg_independent (q : DualBasis R C J) (X : Op) : p.avg X = q.avg X := by
  calc
    _ = ∑ i, ∑ j, normalizedTrace R (q.F j * p.E i) • (q.E j * X * p.F i) := by
      refine Finset.sum_congr rfl (fun i _ ↦ ?_)
      simp only [← smul_mul_assoc,← Finset.sum_mul,q.expand (p.left i)]
    _ = _ := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun j _ ↦ ?_)
      simp only [← mul_smul_comm,← Finset.mul_sum,p.expand_right (q.right j)]

theorem avg_central (hy : Y ∈ C) (X : Op) : Commute (p.avg X) Y := by
  apply Commute.symm
  change Y * p.avg X = p.avg X * Y
  rw [avg,Finset.mul_sum,Finset.sum_mul]
  calc
    _ = ∑ i, ∑ j, normalizedTrace R (p.F j * (Y * p.E i)) • (p.E j * X * p.F i) := by
      refine Finset.sum_congr rfl (fun i _ ↦ ?_)
      simp only [← smul_mul_assoc,← Finset.sum_mul,p.expand (mul_mem hy (p.left i)),mul_assoc]
    _ = _ := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun j _ ↦ ?_)
      simp only [← mul_assoc (p.F j) Y,← mul_smul_comm,← Finset.mul_sum,
        p.expand_right (mul_mem (p.right j) hy),mul_assoc (p.E j * X)]

def graded (hc : Graded C) : DualBasis R C I where
  E i := grade (p.E i)
  F i := grade (p.F i)
  left i := hc _ (p.left i)
  right i := hc _ (p.right i)
  dual i j := by rw [← map_mul,trace_grade (mul_mem (p.r i) (p.l j)),p.dual]
  size := p.size
  ambient := p.ambient

theorem avg_even (hc : Graded C) : IsEven (p.avg 1) := by
  have e : grade (p.avg 1) = (p.graded hc).avg 1 := by
    simp only [avg,map_sum,map_mul,map_one,graded]
  exact e.trans ((p.graded hc).avg_independent p 1)

theorem avg_one_trace :
    normalizedTrace R (p.avg 1) = (Module.finrank ℂ C : ℂ) := by
  have e (i : I) : normalizedTrace R (p.E i * 1 * p.F i) = 1 := by
    rw [mul_one,normalizedTrace_mul_comm (p.l i) (p.r i),p.dual,ite_eq_left rfl]
  rw [avg,normalizedTrace_sum]
  simp_rw [e]
  simp [p.size]

end Onsiteability.Cut.DualBasis
