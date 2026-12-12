import Onsiteability.EdgeLabel

/-!
# The two incident tiles of both straight edge rectangles

Use the upper and right edges of each face. The outgoing neighbor
is taken modulo the number of faces, including the last row or column.
-/

noncomputable section
namespace Onsiteability.Face
open Tangent Relabel

inductive Side
  | top
  | right

namespace Side

variable {n N w a : ℕ} {x y : Site}

def axis : Side → Site
  | top => (0,1)
  | right => (1,0)

def inc (i : Fin N) : Fin N :=
  if h : i.val+1 < N then ⟨i.val+1,h⟩ else ⟨0,by omega⟩

theorem inc_eq (i : Fin N) : ∃ k : ℤ, (i.val:ℤ)+1 = (inc i).val + (N:ℤ)*k := by
  unfold inc
  split
  · exact ⟨0,by simp⟩
  · exact ⟨1,by simp; omega⟩

theorem inc_ne (p : 2 ≤ N) (i : Fin N) : i ≠ inc i := by
  intro h
  have e := congrArg Fin.val h
  unfold inc at e
  split at e <;> simp only at e <;> omega

def next (i : Grid N) : Side → Grid N
  | top => (i.1,inc i.2)
  | right => (inc i.1,i.2)

theorem distinct (d : Side) (p : 2 ≤ N) (i : Grid N) : i ≠ d.next i := by
  intro h
  cases d
  · exact inc_ne p i.2 (congrArg Prod.snd h)
  · exact inc_ne p i.1 (congrArg Prod.fst h)

theorem next_eq (d : Side) (i : Grid N) :
    ∃ k : Site, gridPoint i + d.axis = gridPoint (d.next i) + shift N k := by
  cases d
  · obtain ⟨k,h⟩ := inc_eq i.2
    exact ⟨(0,k),Prod.ext (by simp [gridPoint,axis,next,shift]) h⟩
  · obtain ⟨k,h⟩ := inc_eq i.1
    exact ⟨(k,0),Prod.ext h (by simp [gridPoint,axis,next,shift])⟩

theorem next_place (d : Side) (i : Grid N) (n : ℕ) (x : Site) :
    placeAt n i (x + shift (2*n) d.axis) = placeAt n (d.next i) x := by
  obtain ⟨k,h⟩ := d.next_eq i
  unfold placeAt move
  rw [add_right_comm,add_assoc,← shift_add,h,shift_add (2*n) (gridPoint _),← shift_mul,
    ← add_assoc,wrap_add_period]

def rect (n w a : ℕ) : Side → Finset Site
  | top => Finset.Ico (-(n:ℤ)+a) ((n:ℤ)-a) ×ˢ Finset.Ico (-(w:ℤ)) (w:ℤ)
  | right => Finset.Ico ((n:ℤ)-w) ((n:ℤ)+w) ×ˢ Finset.Ico (-2*(n:ℤ)+a) (-(a:ℤ))

def middle (n w a : ℕ) (i : Grid N) (d : Side) := (d.rect n w a).image (placeAt n i)

theorem two_squares {d : Side} (hw : w+a ≤ 2*n) (hx : x ∈ d.rect n w a) (c : close a x y) :
    y ∈ square n ∨ y - shift (2*n) d.axis ∈ square n := by
  cases d <;>
    simp only [rect,Finset.mem_product,Finset.mem_Ico,mem_square,axis,shift,Prod.fst_sub,Prod.snd_sub,
      Nat.cast_mul,Nat.cast_ofNat,mul_zero,mul_one,close] at hx c ⊢ <;> omega

theorem middle_sub (pn : 0 < n) (p : 0 < N) (i : Grid N) (d : Side) (w a : ℕ) :
    d.middle n w a i ⊆ torus (2*n*N) := by
  intro z hz
  obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hz
  exact member (by positivity) _ _

theorem faces (d : Side) (pn : 0 < n) (p : 0 < N) (hw : w+a ≤ 2*n)
    (i : Grid N) {x : Site} (hx : x ∈ d.middle n w a i) :
    TwoFaces n a i (d.next i) x := by
  intro t y hy h
  obtain ⟨x,xm,rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨l,hl⟩ := h
  let u := y + shift (2*n*N) l - placeAt n i x
  have small : close a x (x+u) := by
    have b : u.1.natAbs ≤ a ∧ u.2.natAbs ≤ a := close_rev hl
    simpa [close] using b
  have eq : placeAt n i (x+u) = y := by
    let z := shift (2*n) (gridPoint i)
    change wrap (2*n*N) (x+u+z) = _
    rw [add_right_comm,← wrap_add_wrap (2*n*N) (x+z) u]
    change wrap (2*n*N) (placeAt n i x + u) = _
    rw [show placeAt n i x + u = y + shift (2*n*N) l by unfold u; abel,
      wrap_add_period,wrap_of_mem (tile_sub pn p t hy)]
  have same {i' : Grid N} (h' : y ∈ tile n i') : t = i' := by
    by_contra e
    exact Finset.disjoint_left.mp (tiled_apart pn e) hy h'
  rcases two_squares hw xm small with b|b
  · exact Or.inl (same (Finset.mem_image.mpr ⟨_,b,eq⟩))
  refine Or.inr (same (Finset.mem_image.mpr ⟨_,b,?_⟩))
  rw [← d.next_place,sub_add_cancel,eq]

end Side
end Onsiteability.Face
