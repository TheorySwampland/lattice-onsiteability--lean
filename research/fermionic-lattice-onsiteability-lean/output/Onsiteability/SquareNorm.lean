import Onsiteability.GridTable

/-! # The radial coordinate of a square and bounded error of the outer-row sample -/

noncomputable section
namespace Onsiteability.Tangent

def radial (z : ℂ) := max |z.re| |z.im|

theorem radial_mul (z : ℂ) {a : ℝ} (p : 0 ≤ a) : radial (a*z) = a*radial z := by
  simp [radial,Complex.mul_re,Complex.mul_im,abs_mul,abs_of_nonneg p,mul_max_of_nonneg _ _ p]

theorem radial_norm (z : ℂ) : radial z ≤ ‖z‖ :=
  max_le (Complex.abs_re_le_norm z) (Complex.abs_im_le_norm z)

theorem norm_radial (z : ℂ) : ‖z‖ ≤ 2*radial z := by
  rw [two_mul]
  exact (Complex.norm_le_abs_re_add_abs_im z).trans
    (add_le_add (le_max_left ..) (le_max_right ..))

theorem radial_near (z y : ℂ) : |radial z-radial y| ≤ ‖z-y‖ := by
  refine (abs_max_sub_max_le_max ..).trans (max_le ?_ ?_)
  · exact (abs_abs_sub_abs_le _ _).trans (Complex.abs_re_le_norm (z-y))
  · exact (abs_abs_sub_abs_le _ _).trans (Complex.abs_im_le_norm (z-y))

variable {n r : ℕ} {x : Site}

theorem radial_upper (h : x ∈ square n) : radial (vector n x) ≤ n := by
  obtain ⟨⟨l,u⟩,a,b⟩ := mem_square.mp h
  have t : -2*(n:ℝ) ≤ x.2 := by exact_mod_cast a
  have v : (x.2:ℝ) ≤ -1 := by exact_mod_cast (show x.2 ≤ -1 by omega)
  rw [radial,horizontal_site,vertical_site]
  exact max_le (by exact_mod_cast (show |x.1| ≤ (n:ℤ) by rw [abs_le]; omega))
    (abs_le.mpr ⟨by linarith,by linarith⟩)

theorem radial_lower (h : x ∈ frame n r) : (n:ℝ)-r ≤ radial (vector n x) := by
  obtain ⟨_,b⟩ := Finset.mem_sdiff.mp h
  by_contra! e
  rw [radial,horizontal_site,vertical_site] at e
  obtain ⟨u,v⟩ := max_lt_iff.mp e
  obtain ⟨u₁,u₂⟩ := abs_lt.mp u
  obtain ⟨v₁,v₂⟩ := abs_lt.mp v
  have a : -(n:ℝ)+r ≤ x.1 := by linarith
  have t : -2*(n:ℝ)+r-1 < x.2 := by linarith
  have y : -2*(n:ℤ)+r-1 < x.2 := by exact_mod_cast t
  have z : (x.2:ℝ) < -(r:ℝ) := by linarith
  exact b (mem_inset.mpr ⟨⟨by exact_mod_cast a,by exact_mod_cast u₂⟩,by omega,by exact_mod_cast z⟩)

theorem sample_side {z : ℝ} (p : |z| ≤ (n:ℝ)-1/2) :
    -(n:ℤ) ≤ ⌊z⌋ ∧ ⌊z⌋ < (n:ℤ) ∧
      (|z| = (n:ℝ)-1/2 → ⌊z⌋ = -(n:ℤ) ∨ ⌊z⌋ = (n:ℤ)-1) := by
  obtain ⟨a,b⟩ := abs_le.mp p
  have e := Int.floor_le z
  have f := Int.lt_floor_add_one z
  have l : -(n:ℤ)-1 < ⌊z⌋ := by exact_mod_cast (show -(n:ℝ)-1 < (⌊z⌋:ℝ) by linarith)
  have u : ⌊z⌋ < (n:ℤ) := by exact_mod_cast (show (⌊z⌋:ℝ) < n by linarith)
  refine ⟨by omega,u,fun t ↦ ?_⟩
  rcases le_or_gt 0 z with h|h
  · rw [abs_of_nonneg h] at t
    have y : (n:ℤ)-2 < ⌊z⌋ := by exact_mod_cast (show (n:ℝ)-2 < (⌊z⌋:ℝ) by linarith)
    omega
  rw [abs_of_neg h] at t
  have y : ⌊z⌋ < -(n:ℤ)+1 := by exact_mod_cast (show (⌊z⌋:ℝ) < -(n:ℝ)+1 by linarith)
  omega

end Onsiteability.Tangent
