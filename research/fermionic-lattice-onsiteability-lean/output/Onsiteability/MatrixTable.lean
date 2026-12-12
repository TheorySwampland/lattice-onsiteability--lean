import Onsiteability.IndexClass
import Onsiteability.BosonChart

/-! # Complete systems of matrix units in the physical patch -/

noncomputable section
namespace Onsiteability.Cut

open scoped Classical

/-- A unital system. Its size is kept separate to allow proper subalgebras. -/
structure Table (R : Region) (I : Type) [Fintype I] where
  E : I → I → Op
  mem : ∀ i j, E i j ∈ localAlg R
  adj : ∀ i j, star (E i j) = E j i
  mul : ∀ i j k l, E i j * E k l = if j = k then E i l else 0
  total : ∑ i, E i i = 1

namespace Table
variable {I J : Type} [Fintype I] [Fintype J] {R : Region} (p : Table R I)

theorem diag_weight (i : I) :
    (Fintype.card I : ℂ) * normalizedTrace R (p.E i i) = 1 := by
  have eq (k : I) : normalizedTrace R (p.E k k) = normalizedTrace R (p.E i i) := by
    have e := normalizedTrace_mul_comm (p.mem k i) (p.mem i k)
    rw [p.mul,p.mul,ite_eq_left rfl,ite_eq_left rfl] at e
    exact e
  have h := normalizedTrace_one R
  rw [← p.total,normalizedTrace_sum] at h
  simp_rw [eq] at h
  simpa using h

theorem off_diag {i j : I} (h : i ≠ j) : normalizedTrace R (p.E i j) = 0 := by
  have e := normalizedTrace_mul_comm (p.mem i i) (p.mem i j)
  rw [p.mul,p.mul,ite_eq_left rfl,ite_eq_right h.symm] at e
  simpa [normalizedTrace] using e

def basis (sz : Fintype.card I = states R) : DualBasis R (localAlg R) (I × I) where
  E i := p.E i.1 i.2
  F i := (Fintype.card I : ℂ) • p.E i.2 i.1
  left i := p.mem _ _
  right i := (localAlg R).smul_mem (p.mem _ _) _
  dual i j := by
    rw [smul_mul_assoc,normalizedTrace_smul,p.mul,Prod.ext_iff]
    by_cases h : i.1 = j.1
    · rw [ite_eq_left h]
      by_cases k : i.2 = j.2
      · rw [ite_eq_left ⟨h,k⟩,k,p.diag_weight]
      · rw [ite_eq_right (fun a ↦ k a.2),p.off_diag k,mul_zero]
    · rw [ite_eq_right h,ite_eq_right (fun a ↦ h a.1)]
      simp [normalizedTrace]
  size := by rw [Fintype.card_prod,sz,local_finrank,pow_two]
  ambient := le_rfl

theorem central (sz : Fintype.card I = states R) {X : Op} (hx : X ∈ localAlg R)
    (hc : ∀ i j, Commute X (p.E i j)) : X = normalizedTrace R X • (1 : Op) := by
  apply local_center_trace hx
  intro Y hy
  rw [← (p.basis sz).expand hy,Commute,SemiconjBy,Finset.mul_sum,Finset.sum_mul]
  refine Finset.sum_congr rfl (fun i _ ↦ ?_)
  rw [mul_smul_comm,smul_mul_assoc]
  exact congrArg (_ • ·) (hc i.1 i.2).eq

end Table
end Onsiteability.Cut
