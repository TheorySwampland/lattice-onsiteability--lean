import Onsiteability.CircleBand

/-!
# The cut factorization on the circle

An interval of length at least 2w with a complementary arc of length at
least 6w meets the two segment tests. Both inputs and outputs use the
same half-open convention, including across a period.
-/

namespace Onsiteability

theorem Cut.Segment.reverse {u : U} {K M L A I O P R B J Q T : Region}
    (h : Cut.Segment u K M L A I O P R B J Q T) :
    Cut.Segment u K M R B J Q T L A I O P := by
  refine ⟨h.last,h.first,h.endpoints.symm,?_,?_,?_,?_,?_⟩
  · rw [sup_comm J I]; exact h.middle
  · rw [sup_comm R L]; exact h.input
  · rw [sup_comm J I,sup_comm Q O]; exact h.output
  · rw [sup_comm J I]; exact h.front
  · rw [sup_comm J I,sup_comm R L]; exact h.back

namespace CircleNet
variable {s : CircleNet} {u : U} {w a b : ℝ}

theorem Range.segment (h : s.Range u w) (hw : 0 ≤ w) (ab : a+2*w ≤ b)
    (ba : b+6*w ≤ a+s.period) :
    Cut.Segment u (s.arc a b) (s.arc (a+w) (b-w))
      (s.left w a) (s.right w a) (s.band w a) (s.outsideL w a) (s.outsideR w a)
      (s.right w b) (s.left w b) (s.band w b) (s.outsideR w b) (s.outsideL w b) := by
  have p : 6*w ≤ s.period := by linarith
  refine ⟨h.band_at hw p a,(h.band_at hw p b).symm,
    s.disjoint (by linarith : a+w ≤ b-w) (by linarith),?_,?_,?_,?_,?_⟩
  · exact disjoint_sup_left.mpr ⟨s.disjoint le_rfl (by linarith),
      (s.disjoint le_rfl (by linarith : b+w ≤ a+w+s.period)).symm⟩
  · exact disjoint_sup_right.mpr ⟨(s.disjoint le_rfl (by linarith : b ≤ a-2*w+s.period)).symm,
      s.disjoint le_rfl (by linarith)⟩
  · rw [s.covered hw ab]
    exact disjoint_sup_right.mpr
      ⟨(s.disjoint le_rfl (by linarith : b+w ≤ a-3*w+s.period)).symm,
        s.disjoint le_rfl (by linarith)⟩
  · rw [s.covered hw ab]
    exact h.forward a b (by linarith)
  · rw [s.covered hw ab,left,right,← sup_assoc,sup_comm (s.arc a b) (s.arc _ a),
      s.split (by linarith) (by linarith),s.split (by linarith) (by linarith)]
    have e := h.backward (a-w) (b+w) (by linarith)
    rw [show a-w-w = a-2*w by ring,show b+w+w = b+2*w by ring] at e
    exact e

theorem Range.constant (h : s.Range u w) (hw : 0 ≤ w) (ab : a+2*w ≤ b)
    (ba : b+6*w ≤ a+s.period) :
    Cut.ratio u (s.left w a) (s.band w a) (s.outsideL w a) (s.halfL w a) =
      Cut.ratio u (s.left w b) (s.band w b) (s.outsideL w b) (s.halfL w b) :=
  (h.segment hw ab ba).ratio_eq (s.halves hw a) (half_disjoint (by linarith : 2*w ≤ s.period) a)
    (s.mono le_rfl (by linarith : b ≤ b+w)) (s.middle_split hw ab)

end CircleNet
end Onsiteability
