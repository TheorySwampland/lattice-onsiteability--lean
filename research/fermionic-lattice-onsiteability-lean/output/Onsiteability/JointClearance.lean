import Onsiteability.JointCap

/-!
# Middle clearance after the disk and boundary operations

The site before the disk map may be outside the old belt. Only the
intersection of the resulting patch with the belt enters the cutoff.
-/

noncomputable section
namespace Onsiteability.Cut
open scoped Classical
variable (d : Cut) (c : Cell) {D : Disk} {r k : ℕ} {I : Arc} {t : ℝ}

theorem cap_belt (hd : D.Large r) {x : Site} (b : x ∈ d.belt D r)
    (m : x ∈ d.capSites D k t) :
    x ∈ (d.circle c hd).slice (t-k) (t+k) := by
  obtain ⟨_,w⟩ := Finset.mem_inter.mp m
  rw [Disk.cap,Disk.band,Finset.mem_filter] at w
  obtain ⟨_,j,a,f⟩ := w
  refine (d.circle c hd).mem.mpr ⟨b,j,a,?_⟩
  change D.radius * (position x-D.center).arg + (j:ℝ) * D.circumference < t+k
  linarith

include c in
theorem joint_clearance (hd : D.Large r) (hI : D.Long r I) (l : buffer r ≤ t)
    (q : t+buffer r ≤ I.length) :
    let E := patch d.inside (d.capSites D (jointRadius r) (I.start+t)) (r*r+r*r)
    (∀ x ∈ E, x ∈ d.belt D r → x ∈ d.strip D r I.start I.length) ∧
    Disjoint (d.ends D r I) E := by
  let s := d.circle c hd
  let a := I.start+t-(jointOuter r:ℝ)
  let b := I.start+t+(jointOuter r:ℝ)
  let E := patch d.inside (d.capSites D (jointRadius r) (I.start+t)) (r*r+r*r)
  have bound : E ⊆ d.capSites D (jointOuter r) (I.start+t) :=
    patch_cap (by unfold jointRadius jointOuter; omega) hd.joint_room
  have e : I.start+r ≤ a := by unfold a; linarith [joint_space r]
  have f : b ≤ I.start+I.length-r := by unfold b; linarith [joint_space r]
  have sub : s.slice a b ⊆ d.strip D r I.start I.length := by
    rw [← d.circle_strip c hd]
    exact s.slice_mono (by linarith) (by linarith)
  have sep : Disjoint (d.ends D r I) (s.slice a b) := by
    rw [ends,← d.circle_cap c hd,← d.circle_cap c hd,Finset.disjoint_union_left]
    have p : I.length + 4*buffer r ≤ s.period := hI.2
    exact ⟨s.slice_disjoint e (by linarith [buffer_pos r]),
      (s.slice_disjoint f (by linarith [buffer_pos r])).symm⟩
  refine ⟨fun x hx hb ↦ sub (d.cap_belt c hd hb (bound hx)),
    Finset.disjoint_left.mpr fun x hx hy ↦ ?_⟩
  have m : x ∈ d.belt D r := by
    rw [ends,← d.circle_cap c hd,← d.circle_cap c hd] at hx
    exact (Finset.mem_union.mp hx).elim (fun a ↦ s.slice_sub _ _ a) (fun a ↦ s.slice_sub _ _ a)
  exact Finset.disjoint_left.mp sep hx (d.cap_belt c hd m (bound hy))

end Onsiteability.Cut
