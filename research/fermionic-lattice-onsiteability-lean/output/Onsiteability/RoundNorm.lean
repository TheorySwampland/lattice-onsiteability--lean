import Onsiteability.DensityTrial

/-! # The integer mask is exactly the Euclidean lattice disk -/

noncomputable section
namespace Onsiteability.Plaquette.Round
open Density Real
variable {p N w b m r j : ℕ} {z x y i : Site} {D : Disk} {A : Arc} {u : Cut}

theorem cells_norm : z ∈ cells N ↔ ‖position z‖ ≤ (N:ℝ) := by
  have a : ‖position z‖ ≤ (N:ℝ) ↔ z.1^2 + z.2^2 ≤ (N:ℤ)^2 := by
    rw [← sq_le_sq₀ (norm_nonneg _) (Nat.cast_nonneg N),
      ← Complex.normSq_eq_norm_sq,Complex.normSq_apply,position_re,position_im,← sq,← sq]
    exact_mod_cast Iff.rfl
  rw [cells,Finset.mem_filter,round,decide_eq_true_eq,a]
  refine and_iff_right_of_imp fun h ↦ ?_
  rw [mem_box]
  have low (a b : ℤ) (t : a^2 + b^2 ≤ (N:ℤ)^2) : a.natAbs ≤ N := by
    have x : -(N:ℤ) ≤ a ∧ a ≤ N := by
      constructor
      · by_contra! m
        nlinarith [sq_nonneg b]
      by_contra! m
      nlinarith [sq_nonneg b]
    omega
  exact ⟨low _ _ h,low _ _ (by rwa [add_comm])⟩

theorem norm_shift (p : ℕ) (z : Site) : ‖position (shift p z)‖ = (p:ℝ)*‖position z‖ := by
  have e : position (shift p z) = (p:ℂ) * position z := by
    simp [position,shift,mul_add,mul_assoc]
  rw [e,norm_mul,Complex.norm_natCast]

theorem scaled_mem (hp : 0 < p) :
    z ∈ cells N ↔ ‖position (shift p z)‖ ≤ (p:ℝ)*N := by
  rw [norm_shift,cells_norm,mul_le_mul_iff_right₀ (by exact_mod_cast hp : 0 < (p:ℝ))]

theorem window_close (a : y ∈ window 0 b x) : close b x y := by
  obtain ⟨v,h,rfl⟩ := Finset.mem_image.mp a
  rw [wrap_zero]
  rw [mem_box] at h
  simp only [close,Prod.fst_add,Prod.snd_add]
  constructor <;> omega

theorem norm_close (a : close b x y) : |‖position x‖ - ‖position y‖| ≤ 2*(b:ℝ) :=
  (abs_norm_sub_norm_le _ _).trans (close_norm a)

theorem scale_step (z : Site) (hi : i ∈ [ex,ey]) (p : ℕ) :
    close p (shift p z) (shift p (z-i)) := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
  rcases hi with rfl|rfl <;> simp [close,ex,ey,shift,mul_sub]

theorem crossing_norm (hp : 0 < p) (hi : i ∈ [ex,ey]) (h : crossing (cells N) i z) :
    |‖position (shift p z)‖ - (p:ℝ)*N| ≤ 2*p := by
  have m := abs_le.mp (norm_close (scale_step z hi p))
  rw [crossing,scaled_mem hp,scaled_mem hp] at h
  rw [abs_le]
  rcases h with a|a <;> constructor <;> linarith

end Onsiteability.Plaquette.Round
