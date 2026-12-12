import Onsiteability.SlotAction

/-! # An alphabet retaining every face label in a blocked cell -/

noncomputable section
namespace Onsiteability.Face
open Density Texture

variable {B : Type} {n d N : ℕ}

def coarse (d : ℕ) (x : Config B) : Config (Grid d → B) :=
  fun z i ↦ x (shift d z + gridPoint i)

theorem coarse_smul [Group B] (d : ℕ) (g : B) (x : Config B) :
    coarse d (g • x) = g • coarse d x := rfl

theorem coarse_at (d : ℕ) (z : Site) (x : Config B) :
    translate z (coarse d x) = coarse d (translate (shift d z) x) := by
  funext i j
  rw [translate,coarse,shift_add,add_assoc]
  rfl

theorem coarse_periodic {x : Config B} (h : Periodic (d*N) x) :
    Periodic N (coarse d x) := by
  have u (z : Site) : translate (N • z) (coarse d x) = coarse d x := by
    have e : N • z = shift N z := by ext <;> simp [shift]
    rw [coarse_at,e,← shift_mul]
    apply congrArg
    funext i
    rw [translate,add_comm,period_shift h z]
  exact ⟨u ex,u ey⟩

variable [NeZero N]

theorem coarse_grid (x : Config B) (i : Square N) (l : Grid d) :
    coarse d x (rep i) l = onGrid (d*N) x (blockEquiv d N (i,l)) := by
  rw [onGrid,block_location]
  rfl

theorem coarse_full {x : Config (Grid d → B)} (h : Periodic N x) [NeZero d] :
    ∃ y, Periodic (d*N) y ∧ coarse d y = x := by
  let _ : NeZero (d*N) := ⟨Nat.ne_of_gt (Nat.mul_pos (NeZero.pos d) (NeZero.pos N))⟩
  let z : Grid (d*N) → B := fun i ↦ x (rep ((blockEquiv d N).symm i).1) ((blockEquiv d N).symm i).2
  have u := extendGrid_periodic z
  refine ⟨extendGrid z,u,?_⟩
  funext i j
  rw [← Interaction.field_at (coarse_periodic u) i,← Interaction.field_at h i,coarse_grid,
    onGrid_extended]
  simp [z]

omit [NeZero N] in
theorem origin_window (n d N : ℕ) (z : Site) (l : Grid d) :
    wrap (2*n*(d*N)) (shift (2*n) (shift d z + gridPoint l)) ∈
      window (2*n*(d*N)) (2*n*d) (shift (2*n*d) z) := by
  refine Finset.mem_image.mpr ⟨_,block_offset (n := n) l
    (show (0 : Site) ∈ box (2*n) by simp [mem_box]),?_⟩
  rw [zero_add,shift_add,shift_mul]

theorem slot_window (n d N : ℕ) [NeZero N] (pd : 0 < d) (z : Site) :
    blockSite n d (reduce N z) ∈ window (2*n*(d*N)) (2*n*d) (shift (2*n*d) z) := by
  rw [← Nat.mul_assoc (2*n) d N,← Pack.window_rep (n := N)]
  have k := Nat.le_mul_of_pos_right (2*n) pd
  exact Finset.mem_image.mpr ⟨((n:ℤ),(0:ℤ)),by rw [mem_box]; dsimp; omega,rfl⟩

end Onsiteability.Face
