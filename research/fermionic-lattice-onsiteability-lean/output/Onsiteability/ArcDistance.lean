import Onsiteability.CircleCircuit
import Onsiteability.DiskCone
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! # Uniform arclength propagation on the actual annulus -/

namespace Onsiteability
open Real

theorem wrapped_angle (x : ℝ) :
    ∃ k : ℤ, |x - k*(2*π)| ≤ 4 * |Real.sin (x/2)| := by
  obtain ⟨k,⟨a,b⟩,_⟩ := existsUnique_sub_zsmul_mem_Ioc Real.two_pi_pos x (-π)
  rw [zsmul_eq_mul] at a b
  let t := x - k*(2*π)
  have ha : |t| ≤ π := abs_le.mpr ⟨a.le,by unfold t; linarith⟩
  have ht : |t/2| ≤ π/2 := by rw [abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)]; gcongr
  have e : |Real.sin (t/2)| = |Real.sin (x/2)| := by
    rw [show t/2 = x/2 - k*π by unfold t; ring,Real.sin_sub_int_mul_pi,abs_mul,abs_zpow]
    simp
  have h := Real.mul_abs_le_abs_sin ht
  rw [e,abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2),div_mul_eq_mul_div,
    div_le_iff₀ Real.pi_pos] at h
  refine ⟨k,?_⟩
  have q := mul_le_mul_of_nonneg_left Real.pi_le_four (abs_nonneg (Real.sin (x/2)))
  change |t| ≤ _
  linarith

theorem chord (x y : ℂ) {ρ : ℝ} (p : 0 ≤ ρ) (hx : ρ ≤ 2*‖x‖) (hy : ρ ≤ 2*‖y‖) :
    ρ * |Real.sin ((x.arg - y.arg)/2)| ≤ ‖x-y‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  have a : ρ^2 ≤ 4 * ‖x‖ * ‖y‖ := by
    nlinarith only [mul_le_mul hx hy p (by positivity)]
  rw [mul_pow,sq_abs,Complex.norm_sub_sq_eq_norm_sub_norm_sq_add]
  exact le_add_of_nonneg_of_le (sq_nonneg _) (mul_le_mul_of_nonneg_right a (sq_nonneg _))

theorem angular_near (x y : ℂ) {ρ : ℝ} (p : 0 ≤ ρ) (hx : ρ ≤ 2*‖x‖) (hy : ρ ≤ 2*‖y‖) :
    ∃ k : ℤ, |ρ * (x.arg - y.arg - k*(2*π))| ≤ 4 * ‖x-y‖ := by
  obtain ⟨k,h⟩ := wrapped_angle (x.arg-y.arg)
  refine ⟨k,?_⟩
  rw [abs_mul,abs_of_nonneg p]
  exact (mul_le_mul_of_nonneg_left h p).trans (by
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (chord x y p hx hy) (by norm_num))

end Onsiteability
