import Onsiteability.InnerBelt

/-! # The actual diameter and placement bounds in the widened belt -/

namespace Onsiteability

theorem belt_estimate (r : ℕ) :
    2 * ((r:ℝ) + 6) + 2 * (16 * beltWidth r) ≤ (beltBound r : ℝ) := by
  unfold beltWidth buffer beltBound
  push_cast
  nlinarith [sq_nonneg (r:ℝ),show 0 ≤ (r:ℝ) by positivity]

theorem belt_bound_ge (r : ℕ) : 4 ≤ beltBound r := by
  unfold beltBound
  have h : 0 < (r+1)^2 := by positivity
  omega

namespace Cut
variable {D : Disk} {r : ℕ} (d : Cut) (B : Type)

theorem interior_small (h : D.Large r) (a b : ℝ) (ab : b ≤ a + 16*beltWidth r) :
    Small 0 (beltBound r) ((d.interior B h).slice a b) := by
  intro x hx y hy
  let s := d.interior B h
  obtain ⟨ax,k,px,qx⟩ := s.mem.mp hx
  obtain ⟨ay,j,py,qy⟩ := s.mem.mp hy
  have x₀ := Disk.in_collar (d.wide_sub D r ax)
  have y₀ := Disk.in_collar (d.wide_sub D r ay)
  rw [Nat.cast_add,Nat.cast_ofNat] at x₀ y₀
  have f := arc_diameter _ _ (by positivity)
    (show (r:ℝ)+6 ≤ D.radius by linarith [h.margin]) x₀ y₀ (j-k)
  rw [sub_sub_sub_cancel_right] at f
  have e : D.radius * ((position x-D.center).arg - (position y-D.center).arg -
      ((j-k:ℤ):ℝ)*(2*Real.pi)) = s.lift x k - s.lift y j := by
    simp only [s,CircleNet.lift,interior,Disk.circumference,Int.cast_sub]
    ring
  rw [e] at f
  have g : |s.lift x k - s.lift y j| ≤ 16 * beltWidth r := abs_le.mpr
    ⟨by linarith only [ab,px,qy],by linarith only [ab,py,qx]⟩
  refine ⟨0,?_⟩
  rw [show shift 0 0 = 0 by simp [shift],add_zero]
  exact close_of_norm (f.trans ((add_le_add le_rfl
    (mul_le_mul_of_nonneg_left g (by norm_num : (0:ℝ) ≤ 2))).trans (belt_estimate r)))

theorem interior_padding (c : Cell) (h : D.Large r) :
    (d.circle c h).Padding (d.interior B h) (beltWidth r) (beltBound r) :=
  ⟨Finset.subset_union_left,rfl,rfl,d.interior_fresh B c h,
    (CircleNet.geometric_joined _ _ (d.geometric c D r)
      (RegularNet.partial_geometric B _)).separated,
    d.interior_mode B h,d.interior_small B h⟩

end Cut
end Onsiteability
