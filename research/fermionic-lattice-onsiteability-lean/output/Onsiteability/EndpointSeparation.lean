import Onsiteability.DeltaSupport
import Onsiteability.IntervalTensor
import Onsiteability.ScalarLift

/-! # Two disjoint endpoint algebras for the operator pentagon -/

noncomputable section
namespace Onsiteability
open scoped Classical

variable {D : Disk} {r : ℕ} {I : Arc} {d : Cut}

theorem Disk.Long.caps (h : D.Long r I) :
    Disjoint (D.cap (2*bufferNat r) I.start)
      (D.cap (2*bufferNat r) (I.start+I.length)) := by
  apply Finset.disjoint_left.mpr
  intro x hx hy
  rw [Disk.cap,Disk.band,Finset.mem_filter] at hx hy
  obtain ⟨_,i,li,ui⟩ := hx
  obtain ⟨_,j,lj,uj⟩ := hy
  simp only [Nat.cast_mul,Nat.cast_ofNat,bufferNat_cast] at li ui lj uj
  have e : 0 ≤ D.circumference := by linarith [h.1,h.2,buffer_pos r]
  by_cases p : j ≤ i
  · have k := mul_le_mul_of_nonneg_right (show (j:ℝ) ≤ i by exact_mod_cast p) e
    linarith [h.1]
  · have q : i+1 ≤ j := by omega
    have k := mul_le_mul_of_nonneg_right (show (i:ℝ)+1 ≤ j by exact_mod_cast q) e
    linarith [h.2]

/-- Keep the original net, and include the disk sites reached by the discrepancy. -/
def Cut.endpoint (d : Cut) (D : Disk) (r : ℕ) (c : Cell) (t : ℝ) :=
  (d.capSites D (2*bufferNat r) t).sup (d.net D r c)

theorem Cut.separate_endpoints (d : Cut) (c : Cell) (h : D.Long r I) :
    Disjoint (d.endpoint D r c I.start) (d.endpoint D r c (I.start+I.length)) :=
  Prod.disjoint_iff.mpr ((d.geometric c D r).separated.on_sets
    (h.caps.mono Finset.inter_subset_right Finset.inter_subset_right))

theorem SeparatedProduct.scalar_of_identity {R S : Region} {a b z : U}
    (v : SeparatedProduct R S z a b) (h : z = 1) (s : Disjoint R S) :
    ∃ u : Phase, a = phase u := by
  have e : a = b⁻¹ := eq_inv_of_mul_eq_one_left (v.2.2.symm.trans h)
  have t : LocalEven S a := e.symm ▸ v.2.1.inv
  have k := v.1.inf t
  rw [disjoint_iff.mp s] at k
  exact scalar_unitary_of_empty k

end Onsiteability
