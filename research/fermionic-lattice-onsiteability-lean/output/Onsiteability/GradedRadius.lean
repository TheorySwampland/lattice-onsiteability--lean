import Onsiteability.BeltWords

/-! # The retained edge windows lie strictly inside the true physical disk -/

noncomputable section
namespace Onsiteability.Plaquette.Round
open Density Real
open scoped Classical
variable {p N w b m r j : ℕ} {z x y i : Site} {D : Disk} {A : Arc} {u : Cut}
open Face
variable {ζ β : ℕ}

theorem forward_norm (hp : 0 < p) (hi : i ∈ [ex,ey])
    (h : edge (round N) i z = true) :
    ‖position (shift p z)‖ ≤ (p:ℝ)*N+2*p := by
  have t := scale_step (z+i) hi p
  rw [add_sub_cancel_right] at t
  rcases hits_edge h with a|a
  · exact ((scaled_mem hp).mp a).trans (by simp)
  linarith [(abs_le.mp (norm_close t)).1,(scaled_mem hp).mp a]

theorem forward_cross (hp : 0 < p) (hi : i ∈ [ex,ey])
    (h : round N z ≠ round N (z+i)) :
    |‖position (shift p z)‖-(p:ℝ)*N| ≤ 2*p := by
  have t := scale_step (z+i) hi p
  rw [add_sub_cancel_right] at t
  have a : (z ∈ cells N ∧ z+i ∉ cells N) ∨ (z ∉ cells N ∧ z+i ∈ cells N) := by
    rw [cells_iff,cells_iff]
    cases e : round N z <;> cases k : round N (z+i) <;> simp [e,k] at h ⊢
  rw [scaled_mem hp,scaled_mem hp] at a
  have y := abs_le.mp (norm_close t)
  rw [abs_le]
  rcases a with a|a <;> constructor <;> linarith

theorem forward_inside (s : p+b+ζ ≤ w)
    (a : ‖position (shift p z)‖ ≤ (p:ℝ)*N+2*p) :
    window 0 b (shift p z) ⊆ (disk p N w).core ζ := by
  intro y hy
  have h : (p:ℝ)+b+ζ ≤ w := by exact_mod_cast s
  rw [Disk.core,Disk.mem_sites,center,sub_zero,radius,pad]
  push_cast
  linarith [(abs_le.mp (norm_close (window_close hy))).1,Nat.cast_nonneg (α := ℝ) ζ]

theorem forward_belt (s : p+b+ζ ≤ w) (d : wide w ≤ β)
    (a : |‖position (shift p z)‖-(p:ℝ)*N| ≤ 2*p) :
    window 0 b (shift p z) ⊆ rimSet (disk p N w) ζ β := by
  intro y hy
  have hd : 2*(p:ℝ)+2*b+pad w < β := by
    exact_mod_cast (show 2*p+2*b+pad w < β by unfold wide thin at d; omega)
  refine Finset.mem_sdiff.mpr ⟨forward_inside s (by linarith [(abs_le.mp a).2]) hy,?_⟩
  rw [Disk.core,Disk.mem_sites,center,sub_zero,radius,not_le]
  linarith [(abs_le.mp a).1,(abs_le.mp (norm_close (window_close hy))).2]

theorem belt_nonempty
    (same : u.inside = (disk p N w).sites 0) (d : wide w ≤ m) :
    (u.belt (disk p N w) m).Nonempty := by
  have e := pole_norm (z := south N) (Or.inl rfl) p
  have y := in_thin (p := p) (N := N) (w := w) (x := shift p (south N))
    (by rw [e,sub_self,abs_zero]; positivity)
  refine ⟨_,Finset.mem_inter.mpr ⟨?_,Disk.collar_mono
    (show thin w ≤ m by unfold wide at d; omega) y⟩⟩
  rw [same,sites,e]
  exact le_add_of_nonneg_right (Nat.cast_nonneg _)

end Onsiteability.Plaquette.Round
