import Onsiteability.TangentAngle

/-! # Tangency half a lattice spacing below the line of height zero -/

noncomputable section
namespace Onsiteability.Tangent
open Real

def threshold (k : ℕ) := 8*(100*k)^2

def disk (n : ℕ) : Disk := ⟨-((n:ℂ)+1/2) * Complex.I,n⟩
def vector (n : ℕ) (x : Site) := position x - (disk n).center
def apex (n : ℕ) := (n:ℂ) * Complex.I
def coord (n : ℕ) (x : Site) := n * (vector n x).arg
def offset (n : ℕ) (x : Site) (j : ℤ) := n * angle (vector n x) j
def origin (n : ℕ) := (n:ℝ) * (π/2)

@[simp] theorem horizontal_site (n : ℕ) (x : Site) : (vector n x).re = x.1 := by
  simp [vector,disk]

@[simp] theorem vertical_site (n : ℕ) (x : Site) :
    (vector n x).im = n + (x.2:ℝ) + 1/2 := by
  simp [vector,disk]
  ring

@[simp] theorem norm_apex (n : ℕ) : ‖apex n‖ = (n:ℝ) := by simp [apex]

theorem arg_apex {n : ℕ} (p : 0 < n) : (apex n).arg = π/2 := by
  have hn : (0:ℝ) < n := by exact_mod_cast p
  change Complex.arg (((n:ℝ):ℂ)*Complex.I) = π/2
  rw [Complex.arg_ofReal_mul hn,Complex.arg_I]

theorem offset_eq (n : ℕ) (x : Site) (j : ℤ) :
    coord n x + j * (disk n).circumference = origin n + offset n x j := by
  unfold coord origin offset angle Disk.circumference
  change (n:ℝ) * _ + j * (2 * π * n) = _
  ring

theorem box_real {x : Site} {k : ℕ} :
    x ∈ box k ↔ |(x.1:ℝ)| ≤ k ∧ |(x.2:ℝ)| ≤ k := by
  rw [mem_box]
  have v (i : ℤ) : i.natAbs ≤ k ↔ |(i:ℝ)| ≤ k := by
    have m : i.natAbs ≤ k ↔ |i| ≤ (k:ℤ) := by rw [abs_le]; omega
    rw [m]
    norm_cast
  rw [v,v]

variable {k n : ℕ} {x : Site}

theorem size (h : threshold k ≤ n) : 8*(100*(k:ℝ))^2 ≤ n := by
  unfold threshold at h
  exact_mod_cast h

theorem room (p : 1 ≤ k) (h : threshold k ≤ n) : 100*k ≤ n := by
  have z : 1 ≤ (k:ℝ) := by exact_mod_cast p
  have t : 100*(k:ℝ) ≤ n := by nlinarith [size h]
  exact_mod_cast t

theorem near_apex (p : 1 ≤ k) (b : x ∈ box (12*k)) :
    ‖vector n x - apex n‖ ≤ 25*(k:ℝ) := by
  have z : 1 ≤ (k:ℝ) := by exact_mod_cast p
  obtain ⟨l,r⟩ := box_real.mp b
  push_cast at l r
  apply (Complex.norm_le_abs_re_add_abs_im _).trans
  simp only [Complex.sub_re,Complex.sub_im,horizontal_site,vertical_site,apex,
    Complex.mul_re,Complex.mul_im,Complex.I_re,Complex.I_im,Complex.natCast_re,
    Complex.natCast_im,mul_zero,mul_one,add_zero,sub_zero]
  obtain ⟨u,v⟩ := abs_le.mp r
  exact add_le_of_le_sub_left (by
    rw [abs_le]
    constructor <;> linarith)

end Onsiteability.Tangent
