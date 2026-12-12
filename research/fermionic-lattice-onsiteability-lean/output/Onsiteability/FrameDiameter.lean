import Onsiteability.FrameAnchor

/-!
# Uniform physical diameter of a lifted square arc

First shorten the longer radius to match the shorter one. The max norm
bounds the cost of that shortening, since both endpoints lie on a thin
square frame. All estimates are on the actual half-open lattice.
-/

noncomputable section
namespace Onsiteability.Tangent
open Real

theorem radial_bound {x y : ℂ} {n r : ℝ} (p : 0 < ‖x‖) (h : ‖x‖ ≤ ‖y‖)
    (l : n-r ≤ radial x) (b : radial y ≤ n) (j : ℤ) :
    ‖x-y‖ ≤ 2*r + 12*|n * (x.arg-y.arg-j*(2*π))| := by
  have yn := p.trans_le h
  have u := (norm_radial y).trans (mul_le_mul_of_nonneg_left b (by norm_num))
  have hn : 0 ≤ n := by linarith
  let a := ‖x‖ / ‖y‖
  have ha := div_pos p yn
  have maxa : a ≤ 1 := (div_le_one yn).mpr h
  let z := (a:ℂ)*y
  have hz : ‖z‖ = ‖x‖ := by
    rw [show z = (a:ℂ)*y from rfl,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ha]
    exact div_mul_cancel₀ _ yn.ne'
  have ang : z.arg = y.arg := Complex.arg_ofReal_mul ha _
  let d := |n * (x.arg-y.arg-j*(2*π))|
  have near : ‖x-z‖ ≤ 4*d := by
    have gap := arc_diameter x z (by norm_num : (0:ℝ) ≤ 0) p.le
      (by simp) (by rw [hz]; simp) j
    rw [ang,abs_mul,abs_of_pos p] at gap
    unfold d
    rw [abs_mul,abs_of_nonneg hn]
    linarith [mul_le_mul_of_nonneg_right (h.trans u) (abs_nonneg (x.arg-y.arg-j*(2*π)))]
  have small : (1-a)*n ≤ r+4*d := by
    have e := (abs_le.mp ((radial_near x z).trans near)).2
    have v : radial z ≤ a*n :=
      (radial_mul y ha.le).trans_le (mul_le_mul_of_nonneg_left b ha.le)
    linarith
  have cost : ‖z-y‖ ≤ 2*(r+4*d) := by
    rw [norm_sub_rev,show y-z = ((↑(1-a):ℂ))*y by push_cast; rw [sub_mul,one_mul],
      norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr maxa)]
    linarith [mul_le_mul_of_nonneg_left u (sub_nonneg.mpr maxa)]
  have t := dist_triangle x z y
  simp only [dist_eq_norm] at t
  change _ ≤ 2*r + 12*d
  linarith

variable {n r : ℕ} {x y : Site}

theorem frame_diameter (b : x ∈ frame n r) (c : y ∈ frame n r) (p : r < n)
    (j : ℤ) : ‖position x - position y‖ ≤
      2*(r:ℝ) + 12*|n * ((vector n x).arg-(vector n y).arg-j*(2*π))| := by
  have e : 0 < (n:ℝ)-r := sub_pos.mpr (by exact_mod_cast p)
  rw [show position x - position y = vector n x - vector n y by
    rw [vector,vector,sub_sub_sub_cancel_right]]
  rcases le_total ‖vector n x‖ ‖vector n y‖ with t|t
  · exact radial_bound (e.trans_le (frame_lower b)) t (radial_lower b)
      (radial_upper (Finset.mem_sdiff.mp c).1) j
  have a := radial_bound (e.trans_le (frame_lower c)) t (radial_lower c)
    (radial_upper (Finset.mem_sdiff.mp b).1) (-j)
  rw [norm_sub_rev,show (n:ℝ)*((vector n y).arg-(vector n x).arg-((-j:ℤ):ℝ)*(2*π)) =
    -((n:ℝ)*((vector n x).arg-(vector n y).arg-j*(2*π))) by push_cast; ring,abs_neg] at a
  exact a

end Onsiteability.Tangent
