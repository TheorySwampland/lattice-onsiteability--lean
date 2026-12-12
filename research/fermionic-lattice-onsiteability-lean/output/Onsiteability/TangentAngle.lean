import Onsiteability.ArcDiameter

/-!
# Angular coordinates near a horizontal tangent

The arclength is signed relative to the upper tangent ray. An error
strictly below half a lattice unit suffices for exact selection between
integer columns.
-/

noncomputable section
namespace Onsiteability.Tangent
open Real

theorem small_angle {ρ θ K : ℝ} (hk : 1 ≤ K) (hρ : 8*K^2 ≤ ρ)
    (h : |ρ*θ| ≤ K) : |θ| < 1 ∧ K * |θ| ≤ 1/8 := by
  have p : 0 < ρ := by nlinarith
  have k : 0 < K := by linarith
  rw [abs_mul,abs_of_pos p] at h
  constructor
  · exact (mul_lt_mul_iff_right₀ p).mp (by nlinarith [h])
  · have f := (mul_le_mul_of_nonneg_right hρ (abs_nonneg θ)).trans h
    apply (mul_le_mul_iff_right₀ k).mp
    nlinarith only [f]

theorem linear_error {ρ l θ K : ℝ} (hk : 1 ≤ K) (hρ : 8*K^2 ≤ ρ)
    (h : |ρ*θ| ≤ K) (e : |l-ρ| ≤ K) : |ρ*θ - l*sin θ| < 1/2 := by
  obtain ⟨a,b⟩ := small_angle hk hρ h
  have p : 0 < ρ := by nlinarith
  have t : |θ-sin θ| ≤ |θ|^2 := by
    refine (abs_sub_sin_le θ).trans ?_
    rw [pow_succ]
    nlinarith [mul_le_mul_of_nonneg_left a.le (sq_nonneg |θ|)]
  rw [abs_mul,abs_of_pos p] at h
  rw [show ρ*θ-l*sin θ = ρ*(θ-sin θ)-(l-ρ)*sin θ by ring]
  refine (abs_sub _ _).trans_lt ?_
  rw [abs_mul,abs_mul,abs_of_pos p]
  have x := mul_le_mul_of_nonneg_left t p.le
  have y := (mul_le_mul_of_nonneg_right h (abs_nonneg θ)).trans b
  have z := (mul_le_mul e (abs_sin_le_abs (x := θ)) (abs_nonneg _) (by linarith)).trans b
  nlinarith only [x,y,z]

def angle (z : ℂ) (j : ℤ) : ℝ := z.arg - π/2 + j*(2*π)

theorem horizontal (z : ℂ) (j : ℤ) : ‖z‖ * sin (angle z j) = -z.re := by
  rw [angle,sin_add_int_mul_two_pi,sin_sub_pi_div_two]
  by_cases e : z = 0
  · simp [e]
  rw [Complex.cos_arg e,mul_neg,mul_div_cancel₀ _ (norm_ne_zero_iff.mpr e)]

theorem vertical (z : ℂ) (j : ℤ) : ‖z‖ * cos (angle z j) = z.im := by
  rw [angle,cos_add_int_mul_two_pi,cos_sub_pi_div_two,Complex.sin_arg]
  by_cases e : z = 0
  · simp [e]
  rw [mul_div_cancel₀ _ (norm_ne_zero_iff.mpr e)]

theorem positive_im {ρ K : ℝ} {z : ℂ} {j : ℤ} (hk : 1 ≤ K) (hρ : 8*K^2 ≤ ρ)
    (h : |ρ * angle z j| ≤ K) : 0 ≤ z.im := by
  have q := abs_lt.mp (small_angle hk hρ h).1
  rw [← vertical z j]
  exact mul_nonneg (norm_nonneg _) (cos_pos_of_mem_Ioo
    ⟨by linarith [two_le_pi],by linarith [two_le_pi]⟩).le

end Onsiteability.Tangent
