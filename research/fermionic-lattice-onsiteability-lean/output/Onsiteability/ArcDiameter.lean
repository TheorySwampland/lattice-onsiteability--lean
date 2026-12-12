import Onsiteability.CircleNormal

/-! # A physical diameter bound for short lifted arcs -/

namespace Onsiteability
open Real

theorem angle_sine_upper (x : ℝ) (k : ℤ) :
    |Real.sin (x/2)| ≤ |x - k*(2*π)| / 2 := by
  have h := Real.abs_sin_le_abs (x := (x - k*(2*π))/2)
  rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2),
    show (x-k*(2*π))/2 = x/2-k*π by ring,Real.sin_sub_int_mul_pi,abs_mul,abs_zpow] at h
  simpa using h

theorem arc_diameter (x y : ℂ) {ρ m : ℝ} (p : 0 ≤ m) (q : m ≤ ρ)
    (hx : |‖x‖-ρ| ≤ m) (hy : |‖y‖-ρ| ≤ m) (k : ℤ) :
    ‖x-y‖ ≤ 2*m + 2*|ρ * (x.arg-y.arg-k*(2*π))| := by
  have r := p.trans q
  obtain ⟨a,b⟩ := abs_le.mp hx
  obtain ⟨c,d⟩ := abs_le.mp hy
  have e : (‖x‖-‖y‖)^2 ≤ (2*m)^2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr ⟨by linarith,by linarith⟩) 2
  have f : 4*‖x‖*‖y‖ ≤ 4*(2*ρ)*(2*ρ) := by
    have t : ‖x‖ ≤ 2*ρ := by linarith
    have v : ‖y‖ ≤ 2*ρ := by linarith
    gcongr
  have g := pow_le_pow_left₀ (abs_nonneg _) (angle_sine_upper (x.arg-y.arg) k) 2
  rw [sq_abs] at g
  apply le_of_sq_le_sq _ (by positivity)
  rw [Complex.norm_sub_sq_eq_norm_sub_norm_sq_add,abs_mul,abs_of_nonneg r]
  refine (add_le_add e (mul_le_mul f g (sq_nonneg _) (by positivity))).trans ?_
  nlinarith only [mul_nonneg (mul_nonneg p r) (abs_nonneg (x.arg-y.arg-k*(2*π)))]

theorem close_of_norm {x y : Site} {m : ℕ} (h : ‖position x - position y‖ ≤ m) :
    close m x y := by
  have a := (Complex.abs_re_le_norm _).trans h
  have b := (Complex.abs_im_le_norm _).trans h
  rw [Complex.sub_re,position_re,position_re,← Int.cast_sub] at a
  rw [Complex.sub_im,position_im,position_im,← Int.cast_sub] at b
  constructor
  · have e : |x.1-y.1| ≤ (m:ℤ) := by exact_mod_cast a
    rw [abs_le] at e
    omega
  · have e : |x.2-y.2| ≤ (m:ℤ) := by exact_mod_cast b
    rw [abs_le] at e
    omega

theorem Disk.in_collar {D : Disk} {m : ℕ} {x : Site} (h : x ∈ D.collar m) :
    |‖position x - D.center‖ - D.radius| ≤ m := by
  obtain ⟨a,b⟩ := Finset.mem_sdiff.mp h
  rw [Disk.outer,Disk.mem_sites] at a
  rw [Disk.core,Disk.mem_sites,not_le] at b
  exact abs_le.mpr ⟨by linarith,by linarith⟩

end Onsiteability
