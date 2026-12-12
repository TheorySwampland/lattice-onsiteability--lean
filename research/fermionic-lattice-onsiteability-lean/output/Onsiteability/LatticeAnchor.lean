import Onsiteability.ArcDiameter
import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-! # A lattice point in every short arc of the interior margin -/

noncomputable section
namespace Onsiteability
open Real

theorem floor_close (z : ℂ) : ∃ x : Site, ‖position x-z‖ ≤ 2 := by
  let x : Site := (⌊z.re⌋,⌊z.im⌋)
  refine ⟨x,(Complex.norm_le_abs_re_add_abs_im _).trans ?_⟩
  rw [Complex.sub_re,Complex.sub_im,position_re,position_im]
  have e (t : ℝ) : |(⌊t⌋ : ℤ) - t| ≤ (1:ℝ) :=
    abs_le.mpr ⟨by linarith [Int.lt_floor_add_one t],by linarith [Int.floor_le t]⟩
  change |((⌊z.re⌋ : ℤ):ℝ)-z.re| + |((⌊z.im⌋ : ℤ):ℝ)-z.im| ≤ _
  linarith [e z.re,e z.im]

theorem polar_lift (θ : ℝ) {a : ℝ} (ha : 0 < a) :
    ∃ z : ℂ, ‖z‖ = a ∧ ∃ j : ℤ, θ = z.arg + j*(2*π) := by
  let z := (a : ℂ) * Complex.exp (θ * Complex.I)
  have e : ‖z‖ = a := by
    unfold z
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos ha,Complex.norm_exp_ofReal_mul_I,mul_one]
  have h := Complex.norm_mul_exp_arg_mul_I z
  rw [e] at h
  have ne : (a:ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  have g : Complex.exp (θ * Complex.I) = Complex.exp (z.arg * Complex.I) :=
    mul_left_cancel₀ ne h.symm
  obtain ⟨j,hj⟩ := Complex.exp_eq_exp_iff_exists_int.mp g
  refine ⟨z,e,j,?_⟩
  have k : (θ:ℂ) * Complex.I = (↑(z.arg + j*(2*π)) : ℂ) * Complex.I := by
    rw [hj]
    push_cast
    ring
  exact Complex.ofReal_injective (mul_right_cancel₀ Complex.I_ne_zero k)

namespace Disk
variable {D : Disk} {r : ℕ}

theorem Large.margin (h : D.Large r) : 2*((r:ℝ)+6) < D.radius := by
  unfold Large buffer at h
  nlinarith [sq_nonneg (r:ℝ)]

theorem Large.anchor (h : D.Large r) (t : ℝ) :
    ∃ x ∈ D.core r, x ∉ D.core (r+6) ∧ ∃ j : ℤ,
      |D.radius * (position x - D.center).arg + j*D.circumference - t| ≤ 8 := by
  have hρ := h.radius_pos
  have hm := h.margin
  obtain ⟨z,hz,j,hj⟩ := polar_lift (t/D.radius)
    (show 0 < D.radius - r - 3 by linarith)
  obtain ⟨x,hx⟩ := floor_close (D.center+z)
  rw [← sub_sub] at hx
  have q := (abs_le.mp ((abs_norm_sub_norm_le (position x-D.center) z).trans hx))
  have a : D.radius - r - 5 ≤ ‖position x-D.center‖ := by linarith
  refine ⟨x,?_,?_,?_⟩
  · rw [core,mem_sites]
    linarith
  · rw [core,mem_sites,Nat.cast_add,Nat.cast_ofNat]
    linarith
  · obtain ⟨k,hk⟩ := angular_near (position x-D.center) z hρ.le (by linarith) (by linarith)
    have te := (div_eq_iff hρ.ne').mp hj
    refine ⟨j-k,?_⟩
    have e : D.radius * (position x-D.center).arg + ((j-k:ℤ):ℝ) * D.circumference - t =
        D.radius * ((position x-D.center).arg-z.arg-k*(2*π)) := by
      rw [te,circumference,Int.cast_sub]
      ring
    rw [e]
    linarith

end Disk
end Onsiteability
