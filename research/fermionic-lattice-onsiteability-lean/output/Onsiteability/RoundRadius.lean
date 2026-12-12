import Onsiteability.RoundNorm

/-! # A fixed radial buffer for all gate windows and a covered inner patch -/

noncomputable section
namespace Onsiteability.Plaquette.Round
open Density Real
variable {p N w b m r j : ℕ} {z x y i : Site} {D : Disk} {A : Arc} {u : Cut}

def pad (w : ℕ) := 4*w + 1
def thin (w : ℕ) := pad w + 2*w + 1
def wide (w : ℕ) := thin w + 8*w + 1

def disk (p N w : ℕ) : Disk := ⟨0,(p:ℝ)*N + pad w⟩

theorem center : (disk p N w).center = 0 := rfl
theorem radius : (disk p N w).radius = (p:ℝ)*N + pad w := rfl

theorem disk_size (hp : 0 < p) (r w : ℕ) :
    ∃ N : ℕ, 0 < N ∧ (disk p N w).Large r := by
  obtain ⟨N,h⟩ := exists_nat_gt (20*buffer r)
  have l : 0 < (N:ℝ) := lt_trans (by linarith [buffer_pos r]) h
  refine ⟨N,by exact_mod_cast l,?_⟩
  rw [Disk.Large,radius]
  have t : (1:ℝ) ≤ p := by exact_mod_cast hp
  nlinarith [Nat.cast_nonneg (α := ℝ) (pad w)]

theorem sites (p N w : ℕ) (y : Site) :
    y ∈ (disk p N w).sites 0 ↔ ‖position y‖ ≤ (p:ℝ)*N + pad w := by
  rw [Disk.mem_sites,center,radius,sub_zero,add_zero]

theorem sites_nonempty (p N w : ℕ) : ((disk p N w).sites 0).Nonempty := by
  refine ⟨0,(sites ..).mpr ?_⟩
  simp [position]
  positivity

theorem inside_of_near (hb : b ≤ w) (h : ‖position x‖ ≤ (p:ℝ)*N + 2*w) (a : close b x y) :
    y ∈ (disk p N w).sites 0 := by
  rw [sites,pad]
  push_cast
  linarith [(abs_le.mp (norm_close a)).1,show (b:ℝ) ≤ w by exact_mod_cast hb]

theorem bulk (hp : 0 < p) (hb : b ≤ w) (hz : z ∈ cells N) :
    window 0 b (shift p z) ⊆ (disk p N w).sites 0 := by
  intro y hy
  exact inside_of_near hb ((scaled_mem hp |>.mp hz).trans (by simp)) (window_close hy)

theorem in_thin (a : |‖position x‖ - (p:ℝ)*N| ≤ 2*w) :
    x ∈ (disk p N w).collar (thin w) := by
  obtain ⟨l,u⟩ := abs_le.mp a
  rw [Disk.collar,Finset.mem_sdiff,Disk.outer,Disk.core,Disk.mem_sites,Disk.mem_sites,not_le,
    radius,center,sub_zero,thin]
  push_cast
  constructor <;> linarith [Nat.cast_nonneg (α := ℝ) (pad w)]

theorem covers (hp : 0 < p) (hb : b ≤ w) (room : pad w + 2*(j*j) + 2*w ≤ r) :
    Covers (patch ((disk p N w).sites 0) ((disk p N w).core r) (j*j)) (cells N) p b := by
  intro z y hy h
  obtain ⟨_,x,hx,d⟩ := mem_patch.mp h
  rw [scaled_mem hp]
  rw [Disk.core,Disk.mem_sites,radius,center,sub_zero] at hx
  have s : (pad w:ℝ) + 2*(↑(j*j:ℕ):ℝ) + 2*w ≤ r := by exact_mod_cast room
  linarith [(abs_le.mp (norm_close (window_close hy))).2,(abs_le.mp (norm_close d)).1,
    show (b:ℝ) ≤ w by exact_mod_cast hb]

end Onsiteability.Plaquette.Round
