import Onsiteability.CircleNet

/-! # A cut of half-width w in the lifted arc coordinate -/

namespace Onsiteability.CircleNet

variable (s : CircleNet) (w t : ℝ)

noncomputable def left := s.arc (t-2*w) t
noncomputable def right := s.arc t (t+2*w)
noncomputable def band := s.arc (t-w) (t+w)
noncomputable def outsideL := s.arc (t-3*w) (t-w)
noncomputable def outsideR := s.arc (t+w) (t+3*w)
noncomputable def halfL := s.arc (t-w) t
noncomputable def halfR := s.arc t (t+w)

variable {s w} {u : U}

theorem halves (s : CircleNet) (hw : 0 ≤ w) (t : ℝ) :
    s.band w t = s.halfL w t ⊔ s.halfR w t :=
  (s.split (by linarith : t-w ≤ t) (by linarith : t ≤ t+w)).symm

theorem half_disjoint (hw : 2*w ≤ s.period) (t : ℝ) :
    Disjoint (s.halfL w t) (s.halfR w t) := s.disjoint le_rfl (by linarith)

theorem Range.band_at (h : s.Range u w) (hw : 0 ≤ w) (hsize : 6*w ≤ s.period) (t : ℝ) :
    Cut.Band u (s.left w t) (s.right w t) (s.band w t) (s.outsideL w t) (s.outsideR w t) := by
  refine ⟨h.preserves,s.disjoint le_rfl (by linarith),
    (s.disjoint le_rfl (by linarith : t+w ≤ t-3*w+s.period)).symm,
    s.disjoint le_rfl (by linarith),
    s.disjoint (by linarith : t-w ≤ t+w) (by linarith),?_,?_,?_⟩
  · rw [band,outsideL,sup_comm,s.split (by linarith) (by linarith)]
    have a := h.forward (t-2*w) t (by linarith)
    rw [show t-2*w-w = t-3*w by ring] at a
    exact a
  · rw [band,outsideR,s.split (by linarith) (by linarith)]
    have a := h.forward t (t+2*w) (by linarith)
    rw [show t+2*w+w = t+3*w by ring] at a
    exact a
  · rw [left,right,s.split (by linarith) (by linarith)]
    have a := h.backward (t-w) (t+w) (by linarith)
    rw [show t-w-w = t-2*w by ring,show t+w+w = t+2*w by ring] at a
    exact a

variable {a b : ℝ}

theorem middle_union (s : CircleNet) (hw : 0 ≤ w) (ab : a+2*w ≤ b) :
    s.band w a ⊔ s.arc (a+w) (b-w) = s.arc (a-w) (b-w) :=
  s.split (by linarith) (by linarith)

theorem covered (s : CircleNet) (hw : 0 ≤ w) (ab : a+2*w ≤ b) :
    s.band w a ⊔ s.band w b ⊔ s.arc (a+w) (b-w) = s.arc (a-w) (b+w) := by
  rw [sup_right_comm,s.middle_union hw ab,band,s.split (by linarith) (by linarith)]

theorem middle_split (s : CircleNet) (hw : 0 ≤ w) (ab : a+2*w ≤ b) :
    s.arc a b = s.halfR w a ⊔ s.halfL w b ⊔ s.arc (a+w) (b-w) := by
  rw [halfR,halfL,sup_right_comm,s.split (by linarith) (by linarith),
    s.split (by linarith) (by linarith)]

end Onsiteability.CircleNet
