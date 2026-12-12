import Onsiteability.IntervalRange

/-!
# Left and right factorizations selected for the two support estimates

These internal cuts are used to estimate the supplied discrepancy.
They do not have to be stored as a replacement interval choice.
-/

noncomputable section
namespace Onsiteability.IntervalChoice

variable {B : Type} {D : Disk} {I : Arc} {r : ℕ} {i : IntervalChoice B}
  {a : Restriction B} {c : Cell} {t : ℝ}

theorem Factors.split_caps (hf : i.Factors a D r I c) (hd : D.Large r)
    (l : buffer r/2 ≤ t) (q : t + buffer r ≤ I.length) (g k : B) :
    let n := a.cut.net D r c
    ∃ u v : U, i.interval a D r I g k = u*v ∧
      LocalEven ((a.cut.leftArena c hd I).sup n) u ∧
      LocalEven ((a.cut.rightArena c hd I).sup n) v ∧
      Bidirectional n a.cut.inside (4*(r*r)) u ∧
      (t = buffer r/2 → LocalEven ((a.cut.capSites D (bufferNat r) I.start).sup n) u) ∧
      (t = I.length-buffer r →
        LocalEven ((a.cut.capSites D (bufferNat r) (I.start+I.length)).sup n) v) := by
  let s := a.cut.circle c hd
  have cl : (↑(2*r:ℕ):ℝ)*(8*(↑(2*r:ℕ):ℝ)) ≤ buffer r/2-r := by
    push_cast
    exact split_clearance r
  have p := buffer_pos r
  have b : (r:ℝ) ≤ buffer r/2 := by nlinarith [buffer_estimate r]
  have hc := hf.concat hd g k
  rw [← a.cut.circle_expanded c hd] at hc
  obtain ⟨P,Q,_,_,hp,hq,v⟩ := (a.cut.circle_step c hd (2*r)).split
    (by positivity) cl (by linarith : I.start-r ≤ I.start+t)
    (by linarith : I.start+t ≤ I.start+I.length+r) hc
  have e : i.interval a D r I g k = value P * value Q := by
    rw [(hf.2.2 g k).2.2.2,leftPart,← value_append]
    exact v
  have hv := hp.enlarge (T := a.cut.inside) (Finset.coe_subset.mpr
    (Finset.Subset.trans (s.slice_sub _ _) (show a.cut.belt D r ⊆ a.cut.inside from
      Finset.inter_subset_left)))
  refine ⟨value P,value Q,e,hp.local_value.mono (Finset.sup_mono ?_),
    hq.local_value.mono (Finset.sup_mono ?_),?_,fun m ↦ ?_,fun m ↦ ?_⟩
  · exact s.slice_mono (by linarith) (by linarith)
  · exact s.slice_mono (by linarith) (by linarith)
  · rw [show 4*(r*r) = 2*r*(2*r) by ring]
    exact (diskQCA_of_circuit (a.cut.geometric c D r) hv).both
  · apply hp.local_value.mono
    exact Finset.sup_mono (a.cut.to_cap c hd (bufferNat_le r)
      (by rw [bufferNat_cast]; linarith) (by rw [bufferNat_cast]; linarith))
  · apply hq.local_value.mono
    exact Finset.sup_mono (a.cut.to_cap c hd (bufferNat_le r)
      (by rw [bufferNat_cast]; linarith) (by rw [bufferNat_cast]; linarith))

end Onsiteability.IntervalChoice
