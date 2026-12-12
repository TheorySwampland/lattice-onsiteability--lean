import Onsiteability.RoundArc

/-! # Three sectors of the actual circle, including the western argument cut -/

noncomputable section
namespace Onsiteability.Plaquette.Round
open Density Real
open scoped Classical
variable {p N w b m r j : ℕ} {z x y i : Site} {D : Disk} {A : Arc} {u : Cut}

theorem east_bounds (z : ℂ) (hr : 0 ≤ z.re) (D : Disk) (h : 0 ≤ D.radius) :
    -quarter D ≤ D.radius * z.arg ∧ D.radius * z.arg ≤ quarter D := by
  obtain ⟨a,b⟩ := abs_le.mp (Complex.abs_arg_le_pi_div_two_iff.mpr hr)
  unfold quarter Disk.circumference
  constructor <;> linarith [mul_le_mul_of_nonneg_left a h,mul_le_mul_of_nonneg_left b h]

theorem first_mark (h : 0 ≤ D.radius) (a : 0 ≤ (position x-D.center).re)
    (b : (position x-D.center).im ≤ 0) :
    Marked D ((eastArc D).first (quarter D)) x := by
  have t : (position x-D.center).arg ≤ 0 := by
    rw [Complex.arg_of_re_nonneg a]
    exact Real.arcsin_nonpos.mpr (div_nonpos_of_nonpos_of_nonneg b (norm_nonneg _))
  refine ⟨0,?_⟩
  simp only [Int.cast_zero,zero_mul,add_zero,eastArc,Arc.first,neg_add_cancel]
  exact ⟨(east_bounds _ a _ h).1,mul_nonpos_of_nonneg_of_nonpos h t⟩

theorem last_mark (h : 0 ≤ D.radius) (a : 0 ≤ (position x-D.center).re)
    (b : 0 ≤ (position x-D.center).im) :
    Marked D ((eastArc D).last (quarter D)) x := by
  refine ⟨0,?_⟩
  simp only [Int.cast_zero,zero_mul,add_zero,eastArc,Arc.last,neg_add_cancel,add_sub_cancel_right,
    zero_add]
  exact ⟨mul_nonneg h (Complex.arg_nonneg_iff.mpr b),(east_bounds _ a _ h).2⟩

theorem other_mark (h : 0 ≤ D.radius) (a : (position x-D.center).re ≤ 0)
    (b : position x-D.center ≠ 0) :
    Marked D ((eastArc D).outside D) x := by
  let z := position x-D.center
  have s : π/2 ≤ |z.arg| := le_of_not_gt fun t ↦
    (Complex.abs_arg_lt_pi_div_two_iff.mp t).elim (not_lt.mpr a) b
  have u := abs_le.mp (Complex.abs_arg_le_pi z)
  rcases le_abs.mp s with l|r
  · refine ⟨0,?_⟩
    simp only [Int.cast_zero,zero_mul,add_zero,eastArc,Arc.outside,quarter,Disk.circumference]
    unfold z at l u
    constructor <;> linarith [mul_le_mul_of_nonneg_left l h,mul_le_mul_of_nonneg_left u.2 h]
  · refine ⟨1,?_⟩
    simp only [Int.cast_one,one_mul,eastArc,Arc.outside,quarter,Disk.circumference]
    unfold z at r u
    constructor <;> linarith [mul_le_mul_of_nonneg_left r h,mul_le_mul_of_nonneg_left u.1 h]

theorem direction {q : ℕ} (D : Disk) (e : D.center = 0) (z : Site) :
    (position (shift q z) - D.center).re = (q:ℝ)*z.1 ∧
    (position (shift q z) - D.center).im = (q:ℝ)*z.2 := by
  simp [e,shift]

end Onsiteability.Plaquette.Round
