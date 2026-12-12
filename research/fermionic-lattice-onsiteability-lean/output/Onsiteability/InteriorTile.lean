import Onsiteability.BalancedWindow

/-! # Identifying the face containing an arbitrary site of the central patch -/

noncomputable section
namespace Onsiteability.Face.Reset
open Tangent Relabel Texture Interaction

variable {n d M N r t D : ℕ} [NeZero d] [NeZero M] [NeZero N] {j : Square N}
  {w : U} {B : Type} {c : Cell}

omit [NeZero M] in
theorem origin_sub (pn : 0 < n) (p : 2*(r+1) < M) :
    view (2*n*d) r (0 : Square M) ⊆ box (2*n*d*r) := by
  intro x hx
  obtain ⟨u,h,rfl⟩ := Finset.mem_image.mp hx
  have e : shift (2*n*d) (rep (0 : Square M)) = 0 := by ext <;> simp [shift,rep]
  have a := room p pn (NeZero.pos d) (box_mono (Nat.mul_le_mul_left (2*n*d) (Nat.le_succ r)) h)
  rw [e,zero_add,Nat.mul_assoc (2*n) d M,wrap_of_mem a]
  exact h

theorem central_tile (pn : 0 < n) (p : 2*(r+4) < M) (j : Square N) {x : Site}
    (h : x ∈ view (2*n*d) r (0 : Square M)) :
    ∃ z ∈ box (r+3), ∃ l : Grid d, ∃ y ∈ square n,
      placeAt n (blockEquiv d M ((0 : Square M)+reduce M z,l)) y = x ∧
      placeAt n (blockEquiv d N (j+reduce N z,l)) y = placeAt n (center d j) x := by
  have hd := NeZero.pos d
  have u := Nat.mul_pos hd (NeZero.pos M)
  have m : x ∈ torus (2*n*(d*M)) := by
    rw [← Nat.mul_assoc (2*n) d M]
    exact window_subset (Nat.mul_pos (by positivity) (NeZero.pos M)) _ _ h
  obtain ⟨a,y,hy,e⟩ := tile_cases pn u m
  obtain ⟨⟨i,l⟩,rfl⟩ := (blockEquiv d M).surjective a
  have b := fine_window n (blockEquiv d M (i,l))
  rw [Equiv.symm_apply_apply] at b
  have k : x ∈ view (2*n*d) 3 i :=
    b (tile_window n _ (Finset.mem_image.mpr ⟨y,hy,e⟩))
  have e' : i ∈ near M (r+3) (0 : Square M) := by
    by_contra ne
    exact Finset.disjoint_left.mp (outside (by positivity : 0 < 2*n*d) ne) h k
  obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp e'
  refine ⟨z,hz,l,y,hy,e,?_⟩
  have t : y + shift (2*n) (gridPoint l) + shift (2*n*d) z ∈ box (2*n*d*((r+3)+1)) := by
    rw [Nat.mul_succ,Nat.add_comm]
    exact translated_mem_box (block_offset l (square_box n hy)) hz
  rw [offset_place,show rep (0 : Square M) = 0 by ext <;> simp [rep],
    show shift (2*n*d) 0 = 0 by simp [shift],add_zero,wrap_of_mem (room p pn hd t)] at e
  rw [offset_place,center_place,e]

end Onsiteability.Face.Reset
