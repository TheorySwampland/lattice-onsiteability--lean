import Onsiteability.ConeSplit
import Onsiteability.BeltNet
import Onsiteability.WiderCut

/-!
# Exact factors of the selected interval cutoff

Only the left arc needs to be enlarged by the propagation bound.
No change of representatives is made at either endpoint.
-/

noncomputable section
namespace Onsiteability.CircleNet

variable {s : CircleNet} {L r : ℕ} {C : Circuit} {a t b e w : ℝ}

theorem Step.split (h : s.Step L r e) (he : 0 ≤ e) (hw : (r:ℝ)*e ≤ w)
    (at' : a ≤ t) (tb : t ≤ b) (hc : ValidCircuit s.n (s.slice a b) L r C) :
    ∃ P Q : Circuit, P.length = C.length ∧ Q.length = C.length ∧
      ValidCircuit s.n (s.slice (a-w) (t+w)) L r P ∧
      ValidCircuit s.n (s.slice t b) L r Q ∧ value C = value P * value Q := by
  have H := h.cone a t he hw (C := C) hc.1
  have H' : LightCone L r (s.slice a b) (s.slice (a-w) (t+w)) C.length (s.grow a t e) :=
    ⟨H.1,fun i hi ↦ ⟨(H.2 i hi).1,fun x hx y hy ↦
      (H.2 i hi).2 x hx y (s.slice_sub a b hy)⟩⟩
  obtain ⟨P,Q,ep,eq,hp,hq,v⟩ := hc.split_cone s.separated H'
  refine ⟨P,Q,ep,eq,hp.enlarge (Finset.coe_subset.mpr (H.1 _ le_rfl)),
    hq.enlarge (Finset.coe_subset.mpr ?_),v⟩
  intro x hx
  obtain ⟨m,n⟩ := Finset.mem_sdiff.mp hx
  rw [← s.slice_split at' tb,Finset.mem_union] at m
  exact m.resolve_left (by simpa [grow] using n)

end Onsiteability.CircleNet

namespace Onsiteability.Cut

variable {d : Cut} {c : Cell} {D : Disk} {r R : ℕ} {C : Circuit} {a t b : ℝ}

theorem circle_expanded (d : Cut) (c : Cell) (h : D.Large R) (a t : ℝ) :
    (d.circle c h).slice (a-R) (a+t+R) = d.expanded D R a t := by
  rw [show a+t+R = a-R + (t+2*(R:ℝ)) by ring,d.circle_strip]
  rfl

theorem split_cutoff (hd : D.Large R) (hr : r ≤ R) (hw : 8*r*r ≤ R)
    (ht : 0 ≤ t) (tb : t ≤ b)
    (hc : ValidCircuit (d.net D R c) (d.belt D R) 0 r C) :
    ∃ P Q : Circuit, P.length = C.length ∧ Q.length = C.length ∧
      ValidCircuit (d.net D R c) (d.expanded D R a t) 0 R P ∧
      ValidCircuit (d.net D R c) (d.expanded D R (a+t) (b-t)) 0 R Q ∧
      value (cutoff (d.strip D R a b) C) = value P * value Q := by
  let s := d.circle c hd
  have hw' : (r:ℝ) * (8*r) ≤ (R:ℝ) := by
    rw [mul_comm (r:ℝ)]
    exact_mod_cast hw
  have hs : ValidCircuit s.n (s.slice a (a+b)) 0 r (cutoff (d.strip D R a b) C) := by
    rw [show s.slice a (a+b) = _ from d.circle_strip c hd a b]
    exact cutoff_valid hc _
  obtain ⟨P,Q,ep,eq,hp,hq,v⟩ := (d.circle_step c hd r).split (by positivity) hw'
    (le_add_of_nonneg_right ht) (add_le_add_right tb a) hs
  rw [d.circle_expanded c hd a t] at hp
  refine ⟨P,Q,by simpa [cutoff] using ep,by simpa [cutoff] using eq,hp.widen hr,
    (hq.widen hr).enlarge (Finset.coe_subset.mpr ?_),v⟩
  rw [← d.circle_expanded c hd]
  exact s.slice_mono (by linarith) (by linarith)

end Onsiteability.Cut
