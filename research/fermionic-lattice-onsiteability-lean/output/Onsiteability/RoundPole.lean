import Onsiteability.RoundSector

/-! # The true polar directions and cap windows for sites near a pole -/

noncomputable section
namespace Onsiteability.Plaquette.Round
open Density Real
open scoped Classical
variable {p N w b m r j : ℕ} {z x y i : Site} {D : Disk} {A : Arc} {u : Cut}

def south (N : ℕ) : Site := (0,-(N:ℤ))
def north (N : ℕ) : Site := (0,N)

theorem pole_norm (t : z = south N ∨ z = north N) (p : ℕ) :
    ‖position (shift p z)‖ = (p:ℝ)*N := by
  rw [norm_shift]
  rcases t with rfl|rfl <;> simp [south,north,position]

theorem south_mark (e : D.center = 0) (hp : 0 < p) (hn : 0 < N) :
    Marked D ⟨(eastArc D).start,0⟩ (shift p (south N)) := by
  have a : (position (shift p (south N)) - D.center).arg = -(π/2) := by
    rw [Complex.arg_eq_neg_pi_div_two_iff,(direction D e _).1,(direction D e _).2]
    simp only [south,Int.cast_zero,mul_zero,Int.cast_neg,Int.cast_natCast,mul_neg]
    exact ⟨trivial,neg_neg_of_pos (by positivity)⟩
  refine ⟨0,?_⟩
  simp only [a,Int.cast_zero,zero_mul,add_zero,eastArc,quarter,Disk.circumference]
  constructor <;> linarith

theorem north_mark (e : D.center = 0) (hp : 0 < p) (hn : 0 < N) :
    Marked D ⟨(eastArc D).start+(eastArc D).length,0⟩ (shift p (north N)) := by
  have a : (position (shift p (north N)) - D.center).arg = π/2 := by
    rw [Complex.arg_eq_pi_div_two_iff,(direction D e _).1,(direction D e _).2]
    simp only [north,Int.cast_zero,mul_zero,Int.cast_natCast]
    exact ⟨trivial,by positivity⟩
  refine ⟨0,?_⟩
  simp only [a,Int.cast_zero,zero_mul,add_zero,eastArc,quarter,Disk.circumference]
  constructor <;> linarith

theorem pole_cap {t : ℝ} (h : (disk p N w).Large (wide w))
    (same : u.inside = (disk p N w).sites 0)
    (m : Marked (disk p N w) ⟨t,0⟩ x) (a : ‖position x‖ = (p:ℝ)*N) (c : close w x y) :
    y ∈ u.capSites (disk p N w) (wide w) t := by
  have z : |‖position x‖ - (p:ℝ)*N| ≤ 2*w := by rw [a,sub_self,abs_zero]; positivity
  have v := thick_of_mark h m (in_thin z) c
  rw [Disk.thick,zero_add] at v
  refine Finset.mem_inter.mpr ⟨?_,v⟩
  rw [same]
  exact inside_of_near le_rfl (by linarith [(abs_le.mp z).2]) c

theorem south_offset (p N : ℕ) :
    close p (shift p (south N)) (shift p (pole (-(N:ℤ)))) := by
  simp [south,close,shift,pole]

theorem north_offset (p N : ℕ) :
    close p (shift p (north N)) (shift p (pole ((N:ℤ)+1))) := by
  simp [north,close,shift,pole,mul_add]

end Onsiteability.Plaquette.Round
