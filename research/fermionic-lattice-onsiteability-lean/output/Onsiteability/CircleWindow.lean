import Onsiteability.CircleSegment

/-! # Reading either side of a measured arc cut from two-sided propagation -/

namespace Onsiteability.CircleNet

variable {s : CircleNet} {u : U} {w a t b : ℝ}

theorem Range.inv (h : s.Range u w) : s.Range u⁻¹ w :=
  ⟨h.preserves.inv,h.backward,by rw [inv_inv]; exact h.forward⟩

theorem Range.window_left (h : s.Range u w) (hw : 0 ≤ w) (at' : a+2*w ≤ t)
    (tb : t+2*w ≤ b) (ba : b+6*w ≤ a+s.period) :
    Cut.Window u s.whole (s.arc a t) (s.arc t b) (s.band w t) (s.halfR w t)
      (s.left w t) (s.right w t) (s.outsideL w t) (s.outsideR w t) := by
  have f := h.segment hw at' (by linarith)
  refine ⟨s.sub _ _,s.sub _ _,s.mono (by linarith : t-w ≤ t) le_rfl,_,_,_,_,_,_,
    s.arc (t+w) b,f,(s.split (by linarith) (by linarith)).symm,
    s.disjoint le_rfl (by linarith),?_,s.sub _ _,sup_le (s.sub _ _) (s.sub _ _)⟩
  rw [s.middle_union hw at',band,s.split (by linarith) (by linarith)]
  exact (s.disjoint le_rfl (by linarith : b ≤ a-w+s.period)).symm

theorem Range.window_right (h : s.Range u w) (hw : 0 ≤ w) (at' : a+2*w ≤ t)
    (tb : t+2*w ≤ b) (ba : b+6*w ≤ a+s.period) :
    Cut.Window u s.whole (s.arc t b) (s.arc a t) (s.band w t) (s.halfL w t)
      (s.right w t) (s.left w t) (s.outsideR w t) (s.outsideL w t) := by
  have f := (h.segment hw tb (by linarith)).reverse
  refine ⟨s.sub _ _,s.sub _ _,s.mono le_rfl (by linarith : t ≤ t+w),_,_,_,_,_,_,
    s.arc a (t-w),f,?_,(s.disjoint le_rfl (by linarith : t+w ≤ a+s.period)).symm,
    ?_,s.sub _ _,sup_le (s.sub _ _) (s.sub _ _)⟩
  · rw [sup_comm,halfL,s.split (by linarith) (by linarith)]
  · rw [band,band,sup_comm (s.arc (t-w) _) _,sup_comm (s.arc (b-w) _) _,
      s.split (by linarith) (by linarith),s.split (by linarith) (by linarith)]
    exact s.disjoint le_rfl (by linarith)

theorem Range.test (h : s.Range u w) (hu : u.val ∈ localAlg s.whole)
    (hw : 0 ≤ w) (at' : a+2*w ≤ t) (tb : t+2*w ≤ b) (ba : b+6*w ≤ a+s.period) :
    IndexOneAt s.whole (s.arc a t) (s.arc t b) u ↔
      Cut.ratio u (s.left w t) (s.band w t) (s.outsideL w t) (s.halfL w t) = 1 := by
  have v : (states (s.halfL w t) : ℚ) ≠ 0 := by exact_mod_cast (states_pos _).ne'
  have x := h.window_left hw at' tb ba
  have y := h.window_right hw at' tb ba
  have i := s.halves hw t
  have d := half_disjoint (by linarith : 2*w ≤ s.period) t
  rw [Cut.reverse_test hu x.1 y.1,Cut.ratio,div_eq_one_iff_eq (pow_ne_zero 2 v)]
  have h' := Cut.index_one_iff (u := u⁻¹) (star_mem hu) (by rw [inv_inv]; exact x)
    (by rw [inv_inv]; exact y) i d
  rw [inv_inv] at h'
  rw [h']
  norm_cast

end Onsiteability.CircleNet
