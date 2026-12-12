import Onsiteability.ControlSchedule

/-! # One color period for fine faces, coarse blocks and signed pair gates -/

noncomputable section
namespace Onsiteability.Face
open Density.Texture
open Texture

def reach (a d : ℕ) := a + 3*d

variable {d N a n l : ℕ} [NeZero d] [NeZero N] {B : Type}

theorem reach_pos (a : ℕ) : 0 < reach a d := by
  have := NeZero.pos d
  unfold reach
  omega

theorem reach_bound (a l n : ℕ) :
    n+(2*n*d)*2 ≤ l+2*n*reach a d := by
  have e := Nat.le_mul_of_pos_right n (NeZero.pos d)
  unfold reach
  nlinarith

def cellCenter (d : ℕ) (i : Square N) := shift d (rep i)

theorem cell_injective (pn : 0 < n) :
    Function.Injective (fun i : Square N ↦ wrap (2*n*(d*N)) (shift (2*n) (cellCenter d i))) := by
  simp only [cellCenter,← shift_mul,← mul_assoc]
  have := NeZero.pos d
  exact anchor_injective (by positivity)

theorem cell_sep (pn : 0 < n) :
    SeparateCenters (2*n*(d*N)) (2*n) (cellCenter d (N := N)) (fun _ ↦ false) :=
  fun _ _ e _ ↦ (cell_injective pn).ne e

theorem pair_sep (pn : 0 < n) :
    SeparateCenters (2*n*(d*N)) (2*n) (fun i : Edge (Square N) ↦ cellCenter d i.2) Prod.fst :=
  fun _ _ e h q ↦ e (Prod.ext h (cell_injective pn q))

def cellWindow (n d l a : ℕ) (i : Square N) :=
  window (2*n*(d*N)) (l+2*n*reach a d) (shift (2*n) (cellCenter d i))

theorem zones_cell {c : Cell} {D r j m b : ℕ}
    (size : vertexSize b r j m ≤ n) (i : Square N) :
    zones c D n b r j m d B i ≤ (cellWindow n d l a i).sup (balanced c D B) := by
  have e : 2*n*d ≤ l+2*n*reach a d := (by omega : 2*n*d ≤ n+(2*n*d)*2).trans (reach_bound ..)
  rw [cellWindow,cellCenter,← shift_mul]
  exact (zones_window size d i).trans (Finset.sup_mono (window_mono e _ _))

theorem pair_cell {c : Cell} {D : ℕ} (pn : 0 < n) (i : Edge (Square N)) :
    LocalEven ((cellWindow n d l a i.2).sup (balanced c D B))
      (gate (X N) (Y N) (blockMode n d) i) := by
  have := NeZero.pos d
  have p := placed_gate (by positivity : 0 < 2*n*d) (mode_placed c D n d N B) i
  have e : Texture.patch (2*n*d) n i ⊆ cellWindow n d l a i.2 := by
    rw [Texture.patch,cellWindow,cellCenter,← shift_mul,← mul_assoc (2*n) d N]
    exact window_mono (reach_bound ..) _ _
  exact p.2.2.2.mono (Finset.sup_mono e)

omit [NeZero d] in
theorem SameAt.shrink {x y : Density.Config B} {p : Site} (h : SameAt (reach a d) p x y) :
    SameAt (a+d) p x y := fun _ hz ↦ h _ (box_mono (by unfold reach; omega) hz)

end Onsiteability.Face
