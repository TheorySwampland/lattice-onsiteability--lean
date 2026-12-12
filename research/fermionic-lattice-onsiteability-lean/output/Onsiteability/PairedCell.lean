import Onsiteability.PairedTile

/-! # Uniform comparison of cells around the origin and any target anchor -/

noncomputable section
namespace Onsiteability.Face.Reset
open Tangent Relabel Texture

variable {n d M N r t D : ℕ} [NeZero d] [NeZero M] [NeZero N] {i : Square M} {j : Square N}
  {w : U} {B : Type} {c : Cell}

def center (d : ℕ) [NeZero d] (j : Square N) :=
  blockEquiv d N (j,(⟨0,NeZero.pos d⟩,⟨0,NeZero.pos d⟩))

theorem center_coord (d : ℕ) [NeZero d] (j : Square N) :
    gridPoint (center d j) = shift d (rep j) := by
  rw [center,block_location]
  simp [gridPoint,Prod.mk_zero_zero]

theorem center_place (n d : ℕ) [NeZero d] (j : Square N) (x : Site) :
    placeAt n (center d j) x = wrap (2*n*(d*N)) (x + shift (2*n*d) (rep j)) := by
  rw [placeAt,move,center_coord,← shift_mul]

theorem mode_place (n d : ℕ) [NeZero d] (j : Square N) :
    blockSite n d j = placeAt n (center d j) ((n:ℤ),0) := by
  rw [blockSite,center_place,Nat.mul_assoc (2*n),add_comm]

omit [NeZero d] in
theorem offset_place (n : ℕ) (j : Square N) (z : Site) (l : Grid d) (x : Site) :
    placeAt n (blockEquiv d N (j+reduce N z,l)) x =
      wrap (2*n*(d*N)) (x + shift (2*n) (gridPoint l) + shift (2*n*d) z +
        shift (2*n*d) (rep j)) := by
  obtain ⟨k,h⟩ := rep_offset j z
  rw [placeAt,move,block_location,h,shift_add (2*n),← shift_mul (2*n) d,
    shift_add (2*n*d),← shift_mul (2*n*d) N,shift_add (2*n*d),Nat.mul_assoc (2*n) d N]
  conv_rhs => rw [← wrap_add_period (2*n*(d*N)) _ k]
  apply congrArg
  ac_rfl

omit [NeZero d] [NeZero N] in
theorem room (p : 2*(r+1) < N) (k : 0 < n) (q : 0 < d) :
    box (2*n*d*(r+1)) ⊆ torus (2*n*(d*N)) := by
  apply box_subset
  rw [← Nat.mul_assoc (2*n) d N,← Nat.mul_assoc,Nat.mul_comm 2 (2*n*d),Nat.mul_assoc]
  exact Nat.mul_lt_mul_of_pos_left p (by positivity)

def Cells (c : Cell) (D : ℕ) (B : Type) (n d : ℕ) (i : Square M) (j : Square N)
    (r : ℕ) (w : U) : Prop :=
  ∀ z ∈ box r, ∀ l : Grid d, Paired c D B n
    (blockEquiv d M (i+reduce M z,l)) (blockEquiv d N (j+reduce N z,l)) w

omit [NeZero d] in
theorem Cells.shrink (h : Cells c D B n d i j r w) (p : t ≤ r) :
    Cells c D B n d i j t w := fun z hz ↦ h z (box_mono p hz)

theorem cells (pn : 0 < n) (period : c.q ∣ 2*n) (p : 2*(r+1) < M) (q : 2*(r+1) < N)
    (h : FullShift c D B n (center d j) w) :
    Cells c D B n d (0 : Square M) j r w := by
  intro z hz l x hx
  let y := x + shift (2*n) (gridPoint l) + shift (2*n*d) z
  have t : y ∈ box (2*n*d*(r+1)) := by
    rw [Nat.mul_succ,Nat.add_comm]
    exact translated_mem_box (block_offset l hx) hz
  have e : placeAt n (blockEquiv d M ((0 : Square M)+reduce M z,l)) x = y := by
    rw [offset_place,show rep (0 : Square M) = 0 by ext <;> simp [rep],
      show shift (2*n*d) 0 = 0 by simp [shift],add_zero,wrap_of_mem (room p pn (NeZero.pos d) t)]
  have f : placeAt n (blockEquiv d N (j+reduce N z,l)) x = placeAt n (center d j) y := by
    rw [offset_place,center_place]
  have m := room q pn (NeZero.pos d) t
  have a : c.device y = c.device x := by rw [← e,place_device period]
  rw [e,f,← a]
  exact ⟨(h.1.2 _ m).1,(h.1.2 _ m).2,h.2 _ m⟩

end Onsiteability.Face.Reset
