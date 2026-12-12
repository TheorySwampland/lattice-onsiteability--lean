import Onsiteability.DoublePatch

/-! # Arclength clearance of half circuits from the opposite endpoint -/

noncomputable section
namespace Onsiteability

theorem pentagon_space (r : ℕ) : 2*(r:ℝ) + 8*(11*(r:ℝ)*r) ≤ buffer r := by
  unfold buffer
  nlinarith [sq_nonneg (r:ℝ),show 0 ≤ (r:ℝ) by positivity]

namespace Cut

abbrev firstSites (d : Cut) (D : Disk) (r : ℕ) (I : Arc) (t : ℝ) :=
  d.expanded D r I.start t

abbrev lastSites (d : Cut) (D : Disk) (r : ℕ) (I : Arc) (t : ℝ) :=
  d.expanded D r (I.start+t) (I.length-t)

variable (d : Cut) (c : Cell) {D : Disk} {r j k : ℕ} {I : Arc} {t : ℝ}

theorem circle_last (hd : D.Large r) (I : Arc) (t : ℝ) :
    (d.circle c hd).slice (I.start+t-r) (I.start+I.length+r) = d.lastSites D r I t := by
  rw [show I.start+I.length+(r:ℝ) = I.start+t+(I.length-t)+r by ring,d.circle_expanded]

include c in
theorem cap_first (hd : D.Large r) (I : Arc) (l : buffer r ≤ t) :
    d.capSites D r I.start ⊆ d.firstSites D r I t := by
  rw [← d.circle_cap c hd,firstSites,← d.circle_expanded c hd]
  exact (d.circle c hd).slice_mono le_rfl (by linarith [buffer_pos r])

include c in
theorem cap_last (hd : D.Large r) (q : t + buffer r ≤ I.length) :
    d.capSites D r (I.start+I.length) ⊆ d.lastSites D r I t := by
  rw [← d.circle_cap c hd,← d.circle_last c hd]
  exact (d.circle c hd).slice_mono (by linarith [buffer_pos r]) le_rfl

include c in
theorem far_first (hd : D.Large r) (hI : D.Long r I)
    (q : t + buffer r ≤ I.length) (m : j+k ≤ 11*(r*r)) :
    Disjoint (patch d.inside (d.firstSites D r I t) j)
      (patch d.inside (d.capSites D r (I.start+I.length)) k) := by
  rw [firstSites,← d.circle_expanded c hd,← d.circle_cap c hd]
  have p : (↑(j+k:ℕ):ℝ) ≤ 11*r*r := by
    rw [mul_assoc]
    exact_mod_cast m
  apply patch_separate
  apply (d.circle_step c hd (j+k)).not_close
  · linarith [pentagon_space r]
  · change _ ≤ _ + D.circumference
    linarith [hI.2,pentagon_space r,buffer_pos r]

include c in
theorem far_last (hd : D.Large r) (hI : D.Long r I)
    (l : buffer r ≤ t) (m : j+k ≤ 11*(r*r)) :
    Disjoint (patch d.inside (d.capSites D r I.start) j)
      (patch d.inside (d.lastSites D r I t) k) := by
  rw [← d.circle_last c hd,← d.circle_cap c hd]
  have p : (↑(j+k:ℕ):ℝ) ≤ 11*r*r := by
    rw [mul_assoc]
    exact_mod_cast m
  apply patch_separate
  apply (d.circle_step c hd (j+k)).not_close
  · linarith [pentagon_space r]
  · change _ ≤ _ + D.circumference
    linarith [hI.2,pentagon_space r,buffer_pos r]

end Cut
end Onsiteability
