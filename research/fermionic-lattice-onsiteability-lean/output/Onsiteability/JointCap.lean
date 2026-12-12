import Onsiteability.HalfSites

/-!
# Intersection of the two physical half neighborhoods

The original half circuits may already fill the allowed thickening.
A common site of the two propagated regions still lies in a controlled
cap centered at the original split.
-/

noncomputable section
namespace Onsiteability

def jointRadius (r : ℕ) := r + 72*(r*r)
def jointOuter (r : ℕ) := r + 88*(r*r)

theorem joint_space (r : ℕ) : (jointOuter r : ℝ) + r ≤ buffer r := by
  unfold jointOuter buffer
  push_cast
  nlinarith [sq_nonneg (r:ℝ),show 0 ≤ (r:ℝ) by positivity]

theorem Disk.Large.joint_room {D : Disk} {r : ℕ} (h : D.Large r) :
    2*(jointOuter r : ℝ) ≤ D.radius := by
  unfold Large at h
  linarith [joint_space r,buffer_pos r]

namespace Cut
variable (d : Cut) (c : Cell) {D : Disk} {r : ℕ} {I : Arc} {t : ℝ}

include c in
theorem near_split (hd : D.Large r) (hI : D.Long r I) (l : buffer r ≤ t)
    {x y : Site} (hx : x ∈ d.firstSites D r I t) (hy : y ∈ d.lastSites D r I t)
    (m : close (6*(r*r)) y x) : x ∈ d.capSites D (r+48*(r*r)) (I.start+t) := by
  rw [firstSites,← d.circle_expanded c hd] at hx
  rw [← d.circle_last c hd] at hy
  let s := d.circle c hd
  have f := (d.circle_step c hd (6*(r*r))).moved le_rfl hy (s.slice_sub _ _ hx) m
  have e : 2*(r:ℝ) + 8*(↑(6*(r*r):ℕ):ℝ) ≤ buffer r := by
    push_cast
    nlinarith [pentagon_space r,sq_nonneg (r:ℝ)]
  have sub := s.overlapping
    (by linarith : I.start-r ≤ I.start+t-r-8*(↑(6*(r*r):ℕ):ℝ))
    (by linarith : I.start+t-r-8*(↑(6*(r*r):ℕ):ℝ) ≤ I.start+t+r)
    (by change _ ≤ _+D.circumference; linarith [hI.2,buffer_pos r] :
      I.start+I.length+r+8*(↑(6*(r*r):ℕ):ℝ) ≤ I.start-r+s.period)
  have p := sub (Finset.mem_inter.mpr ⟨hx,f⟩)
  exact d.to_cap c hd (by omega : r ≤ r+48*(r*r))
    (by push_cast; nlinarith : I.start+t-(↑(r+48*(r*r):ℕ):ℝ) ≤
      I.start+t-r-8*(↑(6*(r*r):ℕ):ℝ))
    (by push_cast; nlinarith : I.start+t+r ≤ I.start+t+(↑(r+48*(r*r):ℕ):ℝ)) p

include c in
theorem joint_cap (hd : D.Large r) (hI : D.Long r I) (l : buffer r ≤ t) :
    patch d.inside (d.firstSites D r I t) (3*(r*r)) ∩
      patch d.inside (d.lastSites D r I t) (3*(r*r)) ⊆
      d.capSites D (jointRadius r) (I.start+t) := by
  intro z hz
  obtain ⟨a,b⟩ := Finset.mem_inter.mp hz
  obtain ⟨m,x,hx,u⟩ := mem_patch.mp a
  obtain ⟨_,y,hy,v⟩ := mem_patch.mp b
  have w := close_add v (close_rev u)
  rw [show 3*(r*r)+3*(r*r) = 6*(r*r) by omega] at w
  have f := d.near_split c hd hI l hx hy w
  have k : (jointRadius r:ℝ) ≤ jointOuter r := by
    exact_mod_cast (show jointRadius r ≤ jointOuter r by unfold jointRadius jointOuter; omega)
  exact Finset.mem_inter.mpr ⟨m,Disk.cap_close (Finset.mem_inter.mp f).2 u
    (by unfold jointRadius; omega) (by linarith [hd.joint_room])⟩

end Cut
end Onsiteability
