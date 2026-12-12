import Onsiteability.SquareNorm

/-! # A physical mode can be placed in every lifted angular window of the square -/

noncomputable section
namespace Onsiteability.Tangent
open Real

variable {n : ℕ}

theorem square_sample {z : ℂ} (h : radial z = (n:ℝ)-1/2) :
    ∃ x ∈ rim n, ‖vector n x - z‖ ≤ 2 := by
  let x : Site := (⌊z.re⌋,⌊z.im⌋-(n:ℤ))
  obtain ⟨l,u,e⟩ := sample_side ((le_max_left ..).trans h.le)
  obtain ⟨a,b,d⟩ := sample_side ((le_max_right ..).trans h.le)
  refine ⟨x,?_,(Complex.norm_le_abs_re_add_abs_im _).trans ?_⟩
  · have v : |z.re| = (n:ℝ)-1/2 ∨ |z.im| = (n:ℝ)-1/2 := by
      unfold radial at h
      rcases le_total |z.re| |z.im| with m|m
      · exact Or.inr ((max_eq_right m).symm.trans h)
      exact Or.inl ((max_eq_left m).symm.trans h)
    rw [mem_rim]
    simp only [x]
    rcases v.imp e d with y|y <;> omega
  rw [Complex.sub_re,Complex.sub_im,horizontal_site,vertical_site]
  simp only [x,Int.cast_sub,Int.cast_natCast]
  have a₁ := Int.floor_le z.re
  have a₂ := Int.lt_floor_add_one z.re
  have a₃ := Int.floor_le z.im
  have a₄ := Int.lt_floor_add_one z.im
  rw [show (2:ℝ) = 1+1 by norm_num]
  exact add_le_add (abs_le.mpr ⟨by linarith,by linarith⟩)
    (abs_le.mpr ⟨by linarith,by linarith⟩)

theorem square_ray (pn : 0 < n) (θ : ℝ) :
    ∃ z : ℂ, radial z = (n:ℝ)-1/2 ∧ ∃ j : ℤ, θ = z.arg + j*(2*π) := by
  obtain ⟨z,h,j,e⟩ := polar_lift θ (by norm_num : (0:ℝ) < 1)
  have k : 0 < radial z := by linarith [norm_radial z]
  let a := ((n:ℝ)-1/2) / radial z
  have w : (1:ℝ) ≤ n := by exact_mod_cast pn
  have p : 0 < a := div_pos (by linarith) k
  exact ⟨a*z,(radial_mul z p.le).trans (div_mul_cancel₀ _ k.ne'),
    j,by rw [Complex.arg_ofReal_mul p,e]⟩

theorem frame_anchor (hn : 2 ≤ n) (t : ℝ) :
    ∃ x ∈ rim n, ∃ j : ℤ, |coord n x + j * (disk n).circumference - t| ≤ 8 := by
  have pn : 0 < n := by omega
  have p : (2:ℝ) ≤ n := by exact_mod_cast hn
  have b : 0 < (n:ℝ) := by linarith
  obtain ⟨z,h,j,e⟩ := square_ray pn (t/n)
  obtain ⟨x,hx,k⟩ := square_sample h
  have a := frame_lower hx
  rw [Nat.cast_one] at a
  obtain ⟨l,v⟩ := angular_near (vector n x) z b.le (by linarith) (by linarith [radial_norm z])
  have te := (div_eq_iff b.ne').mp e
  refine ⟨x,hx,j-l,?_⟩
  have eq : coord n x + ((j-l:ℤ):ℝ) * (disk n).circumference - t =
      n * ((vector n x).arg-z.arg-l*(2*π)) := by
    rw [te,coord,Disk.circumference,Int.cast_sub]
    simp only [disk]
    ring
  rw [eq]
  linarith

end Onsiteability.Tangent
