import Onsiteability.ArcRoute

/-!
# Physical paths through the new slots at all admissible splits

There is no density assumption. Every site of a route has its own
regular device in the same newly opened strip.
-/

noncomputable section
namespace Onsiteability
open scoped Classical

variable {D : Disk} {d : Cut} {r R : ℕ} {I : Arc} {a t : ℝ} {i j : Site}

theorem buffer_min (r : ℕ) : 100 ≤ buffer r := by
  have h := width_min r
  unfold beltWidth at h
  linarith

theorem Disk.Anchor.cap (u : D.Anchor r a i) (hR : beltBound r ≤ R)
    (s : innerBand D r ⊆ d.belt D R) : i ∈ D.cap R a := by
  obtain ⟨m,k,hk⟩ := u
  have gt := (buffer_min r).trans (beltBound_clearance hR).1
  obtain ⟨e,f⟩ := abs_le.mp hk
  rw [Disk.cap,band,Finset.mem_filter]
  exact ⟨(Finset.mem_inter.mp (s m)).2,k,by dsimp; constructor <;> linarith⟩

theorem Disk.Anchor.route (u : D.Anchor r a i) (v : D.Anchor r (a+t) j)
    (h : D.Large r) (hR : beltBound r ≤ R) (s : innerBand D r ⊆ d.belt D R) (p : 0 ≤ t) :
    Route 0 R ((innerBand D r : Set Site) ∩ (d.expanded D R a t : Set Site)) i j := by
  apply Route.of_interval (D.Anchor r) (le_add_of_nonneg_right p) u v h.anchors
  · rintro x ⟨ax,xb⟩ m ⟨hm,k,hk⟩
    obtain ⟨e,f⟩ := abs_le.mp hk
    have gt := (buffer_min r).trans (beltBound_clearance hR).1
    obtain ⟨b,c⟩ := Finset.mem_inter.mp (s hm)
    refine ⟨hm,Finset.mem_inter.mpr ⟨b,?_⟩⟩
    rw [thick,band,Finset.mem_filter]
    exact ⟨c,k,by dsimp; constructor <;> linarith⟩
  · exact fun _ _ _ _ x y b c ↦ b.step c h d hR x y

theorem slot_path (h : D.Large r) (hR : beltBound r ≤ R)
    (s : innerBand D r ⊆ d.belt D R) (hi : D.Long R I)
    (l : buffer R ≤ t) (q : t + buffer R ≤ I.length) :
    Nonempty (SlotPath d D R I (innerBand D r) t) := by
  obtain ⟨i,u⟩ := h.anchors I.start
  obtain ⟨j,v⟩ := h.anchors (I.start+t)
  obtain ⟨k,w⟩ := h.anchors (I.start+I.length)
  have m := buffer_min R
  have g := hi.2
  refine ⟨⟨i,j,k,u.ne v h d (by linarith) (by linarith),
    v.ne w h d (by linarith) (by linarith),u.ne w h d (by linarith) (by linarith),
    ⟨u.1,u.cap hR s⟩,⟨w.1,w.cap hR s⟩,u.route v h hR s (by linarith),?_⟩⟩
  have w' : D.Anchor r (I.start+t+(I.length-t)) k := by
    rw [show I.start+t+(I.length-t) = I.start+I.length by ring]
    exact w
  exact v.route w' h hR s (by linarith)

end Onsiteability
