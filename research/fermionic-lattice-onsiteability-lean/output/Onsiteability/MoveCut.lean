import Onsiteability.IntervalRetain

/-!
# Move the dividing point of an arbitrary supplied factorization

The input is the concatenation of the two old circuits, including
any adjustments implicit in that product. The new factors have depth
at most twice the old bound, and are localized in the old and new nets
simultaneously.
-/

noncomputable section
namespace Onsiteability

theorem split_clearance (r : ℕ) :
    (2*(r:ℝ)) * (8*(2*r)) ≤ buffer r / 2 - r := by
  unfold buffer
  nlinarith [sq_nonneg (r:ℝ),show 0 ≤ (r:ℝ) by positivity]

namespace Cut
variable {D : Disk} {r R : ℕ} {I : Arc} {d : Cut} {c : Cell} {t : ℝ} {C : Circuit}

theorem split_again (hd : D.Large R) (hr : r ≤ R) (hw : buffer r ≤ (R:ℝ))
    (ht : buffer r ≤ t) (te : t + buffer r ≤ I.length)
    (hc : ValidCircuit (d.net D r c) (d.expanded D r I.start I.length) 0 (2*r) C) :
    ∃ P Q : Circuit, value C = value P * value Q ∧
      ValidCircuit (d.net D r c) (d.leftArena c (hd.lower hr) I) 0 (2*r) P ∧
      ValidCircuit (d.net D r c) (d.rightArena c (hd.lower hr) I) 0 (2*r) Q ∧
      ValidCircuit (d.net D r c) ((d.retain D r).expanded D R I.start t) 0 (2*r) P ∧
      ValidCircuit (d.net D r c) ((d.retain D r).expanded D R (I.start+t) (I.length-t)) 0 (2*r) Q := by
  let s := d.circle c (hd.lower hr)
  have cl : (↑(2*r:ℕ):ℝ)*(8*(↑(2*r:ℕ):ℝ)) ≤ buffer r/2-r := by
    push_cast
    exact split_clearance r
  have p := buffer_pos r
  have b : (r:ℝ) ≤ R := by exact_mod_cast hr
  have a : (r:ℝ) ≤ buffer r/2 := by nlinarith [buffer_estimate r]
  rw [← d.circle_expanded c (hd.lower hr)] at hc
  obtain ⟨P,Q,_,_,hp,hq,v⟩ := (d.circle_step c (hd.lower hr) (2*r)).split
    (by positivity) cl (by linarith : I.start-r ≤ I.start+t)
    (by linarith : I.start+t ≤ I.start+I.length+r) hc
  refine ⟨P,Q,v,hp.enlarge (Finset.coe_subset.mpr ?_),
    hq.enlarge (Finset.coe_subset.mpr ?_),hp.enlarge (Finset.coe_subset.mpr ?_),
    hq.enlarge (Finset.coe_subset.mpr ?_)⟩
  · exact s.slice_mono (by linarith) (by linarith)
  · exact s.slice_mono (by linarith) (by linarith)
  · rw [← (d.retain D r).circle_expanded c hd]
    exact d.slice_widen c hd hr (by linarith) (by linarith)
  · rw [← (d.retain D r).circle_expanded c hd]
    exact d.slice_widen c hd hr (by linarith) (by linarith)

end Cut
end Onsiteability
