import Onsiteability.BlockWindow

/-! # Physical windows for the three types of even controlled products -/

namespace Onsiteability.Face
open Tangent Relabel Texture

variable {n N a b d : ℕ} {x : Site}

theorem image_window {A : Finset Site} (i : Grid N) (p : A ⊆ box a) :
    A.image (placeAt n i) ⊆ window (2*n*N) a (shift (2*n) (gridPoint i)) := by
  intro x hx
  obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hx
  exact Finset.mem_image.mpr ⟨_,p hy,by rw [placeAt,move,add_comm]⟩

theorem tile_window (n : ℕ) (i : Grid N) :
    tile n i ⊆ window (2*n*N) (2*n) (shift (2*n) (gridPoint i)) :=
  image_window i (square_box n)

theorem arena_window (hb : b ≤ n) (a : ℕ) (l : Bond N) :
    arena n b a l ⊆ window (2*n*N) (2*n) (shift (2*n) (gridPoint l.2)) :=
  image_window _ (rect_box _ hb _)

theorem block_offset (l : Grid d) (h : x ∈ box (2*n)) :
    x + shift (2*n) (gridPoint l) ∈ box (2*n*d) := by
  have p := Nat.mul_le_mul_left (2*n) l.1.isLt
  have q := Nat.mul_le_mul_left (2*n) l.2.isLt
  rw [Nat.mul_succ] at p q
  rw [mem_box] at h ⊢
  simp only [shift,gridPoint,Prod.fst_add,Prod.snd_add,← Nat.cast_mul]
  omega

variable [NeZero N]

theorem constituent_window (ha : a ≤ n) (i : Square N) (l : Grid d) :
    corner n a (blockEquiv d N (i,l)) ⊆
      window (2*n*(d*N)) (2*n*d) (shift (2*n*d) (rep i)) := by
  intro x hx
  obtain ⟨z,t,u,v,w,rfl⟩ := corner_offset hx
  have m : z ∈ box (2*n) := by rw [mem_box]; omega
  refine Finset.mem_image.mpr ⟨_,block_offset l m,?_⟩
  rw [placeAt,move,block_location,shift_add,← shift_mul]
  apply congrArg
  abel

theorem zones_window {c : Cell} {D r j m : ℕ} {B : Type}
    (size : vertexSize b r j m ≤ n) (d : ℕ) (i : Square N) :
    zones c D n b r j m d B i ≤
      (window (2*n*(d*N)) (2*n*d) (shift (2*n*d) (rep i))).sup (balanced c D B) :=
  Finset.sup_le fun l _ ↦ Finset.sup_mono (constituent_window (vertex_lengths size).2.2.1 i l)

end Onsiteability.Face
