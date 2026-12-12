import Onsiteability.ArcDistance

/-! # The original padded collar in the real arc coordinate -/

noncomputable section
namespace Onsiteability

variable {D : Disk} {r : ℕ}

theorem buffer_pos (r : ℕ) : 0 < buffer r := by unfold buffer; positivity

theorem Disk.Large.radius_pos (h : D.Large r) : 0 < D.radius :=
  lt_of_lt_of_le (mul_pos (by norm_num) (buffer_pos r)) h

theorem Disk.Large.long (h : D.Large r) : 80 * buffer r ≤ D.circumference := by
  have e := mul_le_mul_of_nonneg_right Real.two_le_pi h.radius_pos.le
  unfold Disk.circumference
  unfold Large at h
  linarith

theorem Disk.Large.half (h : D.Large r) {x : Site} (hx : x ∈ D.collar r) :
    D.radius ≤ 2 * ‖position x - D.center‖ := by
  have e := (Finset.mem_sdiff.mp hx).2
  rw [core,mem_sites,not_le] at e
  have v : 2*(r:ℝ) ≤ D.radius := by
    unfold Large buffer at h
    nlinarith [sq_nonneg (r:ℝ)]
  linarith

namespace Cut

variable (d : Cut) (c : Cell)

theorem geometric (D : Disk) (r : ℕ) : Geometric (d.net D r c) := by
  intro x
  apply Located.sup (c.geometric x)
  split
  · cases d.pad x with
    | none => exact located_bot _
    | some a => exact a.located _ _
  · exact located_bot _

def circle (h : D.Large r) : CircleNet where
  n := d.net D r c
  separated := (d.geometric c D r).separated
  active := d.belt D r
  coord x := D.radius * (position x - D.center).arg
  period := D.circumference
  pos := lt_of_lt_of_le (mul_pos (by norm_num) (buffer_pos r)) h.long

theorem circle_strip (h : D.Large r) (t len : ℝ) :
    (d.circle c h).slice t (t+len) = d.strip D r t len := by
  classical
  ext x
  rw [CircleNet.mem,strip,Finset.mem_inter,Disk.band,Finset.mem_filter,
    show (d.circle c h).active = d.inside ∩ D.collar r from rfl,Finset.mem_inter,and_assoc]
  rfl

theorem circle_arc (h : D.Large r) (t len : ℝ) :
    (d.circle c h).arc t (t+len) = (d.strip D r t len).sup (d.net D r c) := by
  rw [CircleNet.arc,d.circle_strip c h]
  rfl

theorem circle_step (h : D.Large r) (m : ℕ) :
    (d.circle c h).Step 0 m (8 * (m:ℝ)) := by
  intro x hx y hy near k
  have ax : x ∈ D.collar r := (Finset.mem_inter.mp hx).2
  have ay : y ∈ D.collar r := (Finset.mem_inter.mp hy).2
  obtain ⟨z,hz⟩ := near
  rw [show shift 0 z = 0 from by simp [shift],add_zero] at hz
  obtain ⟨i,hi⟩ := angular_near _ _ h.radius_pos.le (h.half ax) (h.half ay)
  rw [sub_sub_sub_cancel_right] at hi
  refine ⟨k+i,?_⟩
  have eq : (d.circle c h).lift x k - (d.circle c h).lift y (k+i) =
      D.radius * ((position x - D.center).arg - (position y - D.center).arg - i*(2*Real.pi)) := by
    simp only [CircleNet.lift,circle,Disk.circumference,Int.cast_add]
    ring
  rw [eq]
  linarith [close_norm hz]

end Cut
end Onsiteability
