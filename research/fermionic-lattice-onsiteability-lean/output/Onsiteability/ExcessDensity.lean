import Onsiteability.CoarseSample

/-! # The exact leftover of the periodic density depends only on labels outside the core -/

noncomputable section
namespace Onsiteability.Plaquette
open Density
open Onsiteability.Texture (Square rep reduce reprEquiv reduce_rep rep_offset)
variable {L q d r k N : ℕ} {A S M : Finset Site} {z : Site}
open Interaction
open Face
variable {B : Type} {n : ℕ} {u : Density.Rule (Grid d → B) Angle}
  {vol : 0 < L} {x y : torus L → B}

theorem total_tiled [NeZero N] {C : Type} (x : Config C) (u : Density.Rule C Angle) (d : ℕ) :
    total (d*N) x u =
      ∑ i : Square N, sample d x (square (move ex) (move ey) d u) (rep i) := by
  rw [total,← tile_square (move_comm ex ey),end_mul]
  change blocked d N x _ = _
  rw [blocked_grid]
  exact ((reprEquiv N).sum_comp (fun i ↦ sample d x (square (move ex) (move ey) d u)
    (gridPoint i))).symm

theorem retained_sum [NeZero N] (eq : L = 2*n*d*d*N) (m : A ⊆ torus L) (o : A)
    (dep : Depends k u) (fit : ∀ z ∈ M, FitsAnchor A (2*n*d) (2*n*d) k (shift d z))
    (x : torus L → B) :
    ∑ i ∈ M.image (reduce N), sample d (coarseTorus vol n d x) u (rep i) =
      faceSum M d (coarse d (fine o (2*n) (restrict m x))) u := by
  have pos : 0 < 2*n*d*d := Nat.pos_of_ne_zero (by
    intro e
    rw [e,zero_mul] at eq
    exact (Nat.ne_of_gt vol) eq)
  have place (z) (hz : z ∈ M) : shift (2*n*d*d) z ∈ torus L := by
    rw [shift_mul]
    exact m (fit z hz (anchor_center _ _ _))
  rw [Finset.sum_image (anchor_inj eq pos place)]
  exact Finset.sum_congr rfl fun z hz ↦ sample_agree eq m o dep (fit z hz) x

theorem outer_total [NeZero N] (vol : 0 < L) (eq : L = 2*n*d*d*N)
    (m : A ⊆ torus L) (o : A) (f : Density.Rule (Grid d → B) Angle)
    (dep : Depends k (square (move ex) (move ey) d f))
    (fit : ∀ z ∈ M, FitsAnchor A (2*n*d) (2*n*d) k (shift d z))
    (cover : Covers S M (2*n*d*d) (2*n*d+2*n*d*k)) (t : Angle) :
    Outer S (fun x ↦ t + total (d*N) (coarseTorus vol n d x) f)
      (fun x ↦ faceSum M d (coarse d (fine o (2*n) (restrict m x))) (square (move ex) (move ey) d f)) := by
  intro x y a
  dsimp only
  have h := retained_sum (vol := vol) eq m o dep fit
  rw [← h x,← h y,total_tiled,total_tiled,add_sub_assoc,add_sub_assoc]
  have sub := Finset.subset_univ (M.image (reduce N))
  rw [← Finset.sum_sdiff_eq_sub sub,← Finset.sum_sdiff_eq_sub sub]
  exact congrArg (t + ·) (Finset.sum_congr rfl fun i hi ↦
    sample_out vol dep i (cover.away eq (Finset.mem_sdiff.mp hi).2) a)

end Onsiteability.Plaquette
