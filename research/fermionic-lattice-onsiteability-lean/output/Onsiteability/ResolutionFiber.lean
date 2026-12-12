import Onsiteability.ScalarTrial

/-! # Collect all columns with one label, allowing zero projections -/

noncomputable section
namespace Onsiteability.Resolution

variable {R : Region} {I J : Type} [Fintype I] [Fintype J]
  (p : Resolution R I) (f : I → J)

open scoped Classical

def fiberP (j : J) : Op := ∑ i with f i = j, p.P i

omit [Fintype J] in
theorem fiber_right (j : J) (i : I) :
    p.fiberP f j * p.P i = if f i = j then p.P i else 0 := by
  rw [fiberP,Finset.sum_mul,Finset.sum_filter,Finset.sum_eq_single i]
  · rw [p.idem]
  · intro k _ t
    rw [p.orthogonal _ _ t,ite_self]
  simp

def fibers : Resolution R J where
  P := p.fiberP f
  mem _ := sum_mem fun i _ ↦ p.mem i
  even j := by
    rw [IsEven,fiberP,map_sum]
    exact Finset.sum_congr rfl (fun i _ ↦ p.even i)
  adj j := by
    rw [fiberP,star_sum]
    exact Finset.sum_congr rfl (fun i _ ↦ p.adj i)
  idem j := by
    apply p.ext_right
    intro i
    rw [mul_assoc,p.fiber_right]
    split_ifs with h
    · rw [p.fiber_right,ite_eq_left h]
    rw [mul_zero]
  orthogonal j l ne := by
    apply p.ext_right
    intro i
    rw [mul_assoc,p.fiber_right,zero_mul]
    split_ifs with h
    · rw [p.fiber_right,ite_eq_right (fun t ↦ ne (t.symm.trans h))]
    rw [mul_zero]
  total := by
    have a : ∑ j, p.fiberP f j = ∑ i, p.P i :=
      Finset.sum_fiberwise_of_maps_to (g := f) (fun i _ ↦ Finset.mem_univ _) _
    exact a.trans p.total

theorem fiber_fix (i : I) : (p.fibers f).P (f i) * p.P i = p.P i := by
  change p.fiberP f (f i) * p.P i = p.P i
  rw [p.fiber_right,ite_eq_left rfl]

theorem fiber_absorb {j : J} {X : Op} (h : ∀ i, f i = j → X * p.P i = p.P i) :
    X * (p.fibers f).P j = (p.fibers f).P j := by
  change X * p.fiberP f j = p.fiberP f j
  rw [fiberP,Finset.mul_sum]
  exact Finset.sum_congr rfl (fun i hi ↦ h i (Finset.mem_filter.mp hi).2)

theorem fiber_select {j : J} {X : Op} (i : I) (hf : f i = j) (hx : p.P i * X = X) :
    (p.fibers f).P j * X = X := by
  subst j
  conv_lhs => rhs; rw [← hx]
  rw [← mul_assoc,p.fiber_fix,hx]

end Onsiteability.Resolution
