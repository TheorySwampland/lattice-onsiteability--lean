import Onsiteability.MatrixTable

/-! # A nonzero intertwiner between two systems of the same size -/

noncomputable section
namespace Onsiteability.Cut.Table
open scoped Classical

variable {I : Type} [Fintype I] {R : Region} {p q : Table R I} {X : Op}

/-- X sends the first matrix system to the second. -/
def Intertwines (p q : Table R I) (X : Op) :=
  ∀ a b, X * p.E a b = q.E a b * X

theorem Intertwines.adjoint (h : p.Intertwines q X) : q.Intertwines p (star X) := by
  intro a b
  have e := congrArg star (h b a)
  rw [star_mul,star_mul,p.adj,q.adj] at e
  exact e.symm

theorem Intertwines.square (h : p.Intertwines q X) (sz : Fintype.card I = states R)
    (hx : X ∈ localAlg R) :
    star X * X = normalizedTrace R (star X * X) • (1 : Op) := by
  apply p.central sz (mul_mem (star_mem hx) hx)
  intro a b
  rw [Commute,SemiconjBy,mul_assoc,h a b,← mul_assoc,h.adjoint a b,mul_assoc]

theorem Intertwines.smul (h : p.Intertwines q X) (c : ℂ) : p.Intertwines q (c • X) :=
  fun i j ↦ by rw [smul_mul_assoc,h i j,mul_smul_comm]

theorem Intertwines.unitary {w : U} (h : p.Intertwines q w.val) (i j : I) :
    conjugate w (p.E i j) = q.E i j := by
  rw [conjugate_apply,h i j,mul_assoc,w.property.2,mul_one]

variable (p q)

def bridge (i j : I) := ∑ k, q.E k i * p.E j k

theorem bridge_mem (i j : I) : p.bridge q i j ∈ localAlg R :=
  sum_mem (fun _ _ ↦ mul_mem (q.mem _ _) (p.mem _ _))

theorem bridge_right (i j a b : I) :
    p.bridge q i j * p.E a b = q.E a i * p.E j b := by
  rw [bridge,Finset.sum_mul,Finset.sum_eq_single a]
  · rw [mul_assoc,p.mul,ite_eq_left rfl]
  · intro k _ hk
    rw [mul_assoc,p.mul,ite_eq_right hk,mul_zero]
  · simp

theorem bridge_intertwines (i j : I) : p.Intertwines q (p.bridge q i j) := by
  intro a b
  rw [bridge_right,bridge,Finset.mul_sum,Finset.sum_eq_single b]
  · rw [← mul_assoc,q.mul,ite_eq_left rfl]
  · intro k _ hk
    rw [← mul_assoc,q.mul,ite_eq_right hk.symm,zero_mul]
  · simp

theorem exists_intertwiner : ∃ X ∈ localAlg R, X ≠ 0 ∧ p.Intertwines q X := by
  have e : ∃ i j, q.E i i * p.E j j ≠ 0 := by
    by_contra! h
    have eq : (1 : Op) * 1 = 0 := by
      calc
        _ = (∑ i, q.E i i) * ∑ j, p.E j j := by rw [q.total,p.total]
        _ = _ := by simp only [Finset.sum_mul,Finset.mul_sum,h,Finset.sum_const_zero]
    have ht := normalizedTrace_one R
    rw [one_mul] at eq
    rw [eq,normalizedTrace,patchTrace_zero,zero_div] at ht
    exact zero_ne_one ht
  obtain ⟨i,j,hij⟩ := e
  refine ⟨_,p.bridge_mem q i j,fun h ↦ hij ?_,p.bridge_intertwines q i j⟩
  rw [← p.bridge_right q i j i j,h,zero_mul]

end Onsiteability.Cut.Table
