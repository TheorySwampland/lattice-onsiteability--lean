import Onsiteability.CircleLayout
import Mathlib.Data.List.Range

/-! # A cyclic partition with real widths in [4w,8w] -/

noncomputable section
namespace Onsiteability.CircleNet
open Cut

structure Mesh (p : CircleNet) (w : ℝ) where
  count : ℕ
  width : ℝ
  positive : 0 < count
  lower : 4*w ≤ width
  upper : width ≤ 8*w
  end_eq : (count:ℝ)*width = p.period
  wide : 16*w ≤ p.period
  step : 0 < w

variable {p : CircleNet} {w : ℝ}

theorem mesh_exists (hw : 0 < w) (hp : 16*w ≤ p.period) : Nonempty (Mesh p w) := by
  let N := ⌊p.period / (4*w)⌋₊
  have pos : 0 < 4*w := by positivity
  have n : 0 < N := Nat.floor_pos.mpr ((le_div_iff₀ pos).mpr (by linarith))
  have h : 0 < (N:ℝ) := by exact_mod_cast n
  have a : (N:ℝ)*(4*w) ≤ p.period :=
    (le_div_iff₀ pos).mp (Nat.floor_le (div_nonneg p.pos.le pos.le))
  have b : p.period < ((N:ℝ)+1)*(4*w) := (div_lt_iff₀ pos).mp (Nat.lt_floor_add_one _)
  refine ⟨⟨N,p.period/N,n,(le_div_iff₀ h).mpr ?_,(div_le_iff₀ h).mpr ?_,
    mul_div_cancel₀ _ h.ne',hp,hw⟩⟩
  · rw [mul_comm]
    exact a
  · have h₁ : (1:ℝ) ≤ N := by exact_mod_cast n
    nlinarith

theorem sites_append (a b : List Block) : sites (a++b) = sites a ∪ sites b := by
  induction a with
  | nil => simp [sites]
  | cons x l ih => rw [List.cons_append,sites,ih,sites,Finset.union_assoc]

namespace Mesh
variable (m : Mesh p w)

def point (i : ℕ) := (i:ℝ)*m.width

def piece (i : ℕ) := p.slice (m.point i) (m.point (i+1))

def pieces := (List.range m.count).map m.piece

theorem width_pos : 0 < m.width := lt_of_lt_of_le (by have := m.step; positivity) m.lower

@[simp] theorem zero : m.point 0 = 0 := by simp [point]

@[simp] theorem last : m.point m.count = p.period := m.end_eq

theorem next (i : ℕ) : m.point (i+1) = m.point i + m.width := by
  simp [point,add_mul]

theorem mono {i j : ℕ} (h : i ≤ j) : m.point i ≤ m.point j :=
  mul_le_mul_of_nonneg_right (by exact_mod_cast h) m.width_pos.le

theorem nonneg (i : ℕ) : 0 ≤ m.point i := m.zero ▸ m.mono (Nat.zero_le i)

theorem bound {i : ℕ} (hi : i < m.count) : m.point i + m.width ≤ p.period :=
  (m.next i).symm.le.trans ((m.mono hi).trans m.last.le)

theorem gap {i j : ℕ} (h : i < j) : m.point i + m.width ≤ m.point j :=
  (m.next i).symm.le.trans (m.mono h)

theorem partial_union (k : ℕ) : sites ((List.range k).map m.piece) = p.slice 0 (m.point k) := by
  induction k with
  | zero =>
    rw [m.zero,List.range_zero,List.map_nil,sites]
    exact (Finset.eq_empty_iff_forall_notMem.mpr fun x hx ↦ by
      obtain ⟨_,_,a,b⟩ := p.mem.mp hx
      exact b.not_ge a).symm
  | succ k ih =>
    rw [List.range_succ,List.map_append,sites_append,ih,List.map_singleton,sites,sites,
      Finset.union_empty,piece,p.slice_split (m.nonneg k) (m.mono (Nat.le_succ k))]

theorem cover : sites m.pieces = p.active := by
  rw [pieces,m.partial_union,m.last,p.slice_period]

theorem nonempty : m.pieces ≠ [] := by
  have h := m.positive
  intro e
  have t := congrArg List.length e
  simp [pieces] at t
  omega

end Mesh
end Onsiteability.CircleNet
