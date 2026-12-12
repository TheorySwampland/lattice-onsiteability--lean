import Onsiteability.ArcCone
import Onsiteability.CutWiden

/-!
# Even strip circuits have exactly unit overlap index

Keep just the gates in the light cone of the left input of the measured
cut. Its support algebra is unchanged. The same truncated circuit is the
identity at a remote cut, so constancy gives one.
-/

namespace Onsiteability.CircleNet
variable {s : CircleNet} {L r : ℕ} {w e a b t : ℝ} {C : Circuit}

theorem untouched {u : U} (hw : 0 ≤ w) (p : 6*w ≤ s.period)
    (fix : ∀ X ∈ localAlg (s.left w a), conjugate u X = X) :
    Cut.ratio u (s.left w a) (s.band w a) (s.outsideL w a) (s.halfL w a) = 1 := by
  refine Cut.ratio_fixed (W := s.arc (a-2*w) (a-w)) fix
    (s.disjoint le_rfl (by linarith : a+w ≤ a-3*w+s.period)).symm
    (s.mono le_rfl (by linarith : a ≤ a+w))
    (s.mono (by linarith : a-3*w ≤ a-2*w) le_rfl) ?_
  rw [left,halfL,sup_comm,s.split (by linarith) (by linarith)]

theorem Step.ratio_one (h : s.Step L r e) (he : 0 ≤ e) (hw : (r:ℝ)*e ≤ w)
    (hc : ValidCircuit s.n s.active L r C) (at' : a+3*w ≤ t) (ta : t+6*w ≤ a+s.period) :
    Cut.ratio (value C) (s.left w t) (s.band w t) (s.outsideL w t) (s.halfL w t) = 1 := by
  have p : 0 ≤ w := le_trans (by positivity) hw
  let D := s.slice (t-2*w-w) (t+w)
  let v := value (cutoff D C)
  have hv := cutoff_valid hc D
  have range : s.Range v w := h.range he hw (enlarge_circuit (s.slice_sub _ _) hv)
  have sep : Disjoint (s.slice (a-2*w) a) D :=
    s.slice_disjoint (by linarith : a ≤ t-2*w-w) (by linarith)
  have fix (X : Op) (hx : X ∈ localAlg (s.left w a)) : conjugate v X = X :=
    hv.local_value.fixes (s.separated.on_sets sep.symm) hx
  have h₁ := untouched p (by linarith : 6*w ≤ s.period) fix
  rw [range.constant p (by linarith : a+2*w ≤ t) ta] at h₁
  have eq : Cut.image (value C) (localAlg (s.left w t)) =
      Cut.image v (localAlg (s.left w t)) := by
    have eq' (X : Op) (hx : X ∈ localAlg (s.left w t)) : conjugate (value C) X = conjugate v X :=
      (h.localize (t-2*w) t he hw hc hx).2
    ext X
    rw [Cut.mem_image,Cut.mem_image]
    exact exists_congr fun Y ↦ and_congr_right fun hy ↦ by rw [eq' Y hy]
  unfold Cut.ratio Cut.edge
  rw [eq]
  exact h₁

theorem Step.index_one (h : s.Step L r e) (he : 0 ≤ e) (hw : (r:ℝ)*e ≤ w)
    (hc : ValidCircuit s.n s.active L r C) (at' : a+3*w ≤ t) (tb : t+2*w ≤ b)
    (ba : b+6*w ≤ a+s.period) :
    IndexOneAt s.whole (s.arc a t) (s.arc t b) (value C) := by
  have p : 0 ≤ w := le_trans (by positivity) hw
  exact ((h.range he hw hc).test hc.local_value.1 p (by linarith : a+2*w ≤ t) tb ba).mpr
    (h.ratio_one he hw hc at' (by linarith))

end Onsiteability.CircleNet
