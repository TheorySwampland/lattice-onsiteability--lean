import Onsiteability.AnchorCover

/-! # The whole fine label address of a coarse sample, including period seams -/

noncomputable section
namespace Onsiteability.Plaquette
open Density
open Onsiteability.Texture (Square rep reduce reprEquiv reduce_rep rep_offset)
variable {L q d r k N : ℕ} {A S M : Finset Site} {z : Site}
open Interaction
open Face
variable {B : Type} {n : ℕ} {u : Density.Rule (Grid d → B) Angle}
  {vol : 0 < L} {x y : torus L → B}

def offset (n d : ℕ) (i : Site) (j : Grid d) : Site :=
  shift (2*n) (gridPoint j) + shift (2*n*d) i

theorem offset_box (n : ℕ) {i : Site} (h : i ∈ box k) (j : Grid d) :
    offset n d i j ∈ box (2*n*d+2*n*d*k) := by
  have w := Face.block_offset (n := n) j (show (0 : Site) ∈ box (2*n) by simp [mem_box])
  rw [zero_add] at w
  exact translated_mem_box (q := 2*n*d) w h

theorem offset_eq (n d : ℕ) (z i : Site) (j : Grid d) :
    shift (2*n) (shift d (shift d z + i) + gridPoint j) =
      shift (2*n*d*d) z + offset n d i j := by
  simp only [offset,shift_add,shift_mul]
  abel

def coarseTorus (v : 0 < L) (n d : ℕ) (x : torus L → B) :=
  coarse d (torusField v (2*n) x)

theorem sample_agree [NeZero N] (eq : L = 2*n*d*d*N) (m : A ⊆ torus L) (o : A)
    (dep : Depends k u) {z : Site} (fit : FitsAnchor A (2*n*d) (2*n*d) k (shift d z))
    (x : torus L → B) :
    sample d (coarseTorus vol n d x) u (rep (reduce N z)) =
      sample d (coarse d (fine o (2*n) (restrict m x))) u z := by
  apply dep
  intro i hi
  funext j
  let p := shift (2*n*d*d) z + offset n d i j
  have hp : p ∈ A := by
    apply fit
    refine Finset.mem_image.mpr ⟨_,offset_box n hi j,?_⟩
    rw [wrap_zero,← shift_mul]
  have a : wrap L (shift (2*n) (shift d (shift d (rep (reduce N z)) + i) + gridPoint j)) = p := by
    rw [offset_eq,anchor_wrap eq]
    exact wrap_of_mem (m hp)
  change x ⟨_,_⟩ = restrict m x (pin o (shift (2*n) (shift d (shift d z + i) + gridPoint j)))
  rw [offset_eq n d z i j,pin_mem o hp]
  exact congrArg x (Subtype.ext a)

theorem sample_out (vol : 0 < L) (dep : Depends k u) (v : Square N)
    (dis : Disjoint (window L (2*n*d+2*n*d*k) (shift (2*n*d*d) (rep v))) S)
    (a : ∀ i : torus L, (i : Site) ∉ S → x i = y i) :
    sample d (coarseTorus vol n d x) u (rep v) =
      sample d (coarseTorus vol n d y) u (rep v) := by
  apply dep
  intro i hi
  funext j
  let p := shift (2*n) (shift d (shift d (rep v) + i) + gridPoint j)
  apply a ⟨wrap L p,wrap_mem vol p⟩
  exact Finset.disjoint_left.mp dis (Finset.mem_image.mpr
    ⟨_,offset_box n hi j,congrArg (wrap L) (offset_eq n d (rep v) i j).symm⟩)

end Onsiteability.Plaquette
