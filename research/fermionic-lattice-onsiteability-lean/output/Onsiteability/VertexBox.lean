import Onsiteability.MiddleCancellation

/-!
# Vertex boxes as translated face insets

The upper right vertex labels a face. Radius n gives a second tiling,
while a fixed smaller radius leaves room for a propagation cone.
-/

noncomputable section
namespace Onsiteability.Face
open Tangent Relabel

def cornerShift (n : ℕ) : Site := (n,n)

def corner (n a : ℕ) {N : ℕ} (i : Grid N) :=
  (inner n (n-a) i).image (move (2*n*N) (cornerShift n))

def vertices (n N a : ℕ) := (Finset.univ : Finset (Grid N)).biUnion (corner n a)

variable {N n a b j : ℕ} {i l : Grid N} {x y : Site}

theorem corner_sub (pn : 0 < n) (p : 0 < N) (a : ℕ) (i : Grid N) :
    corner n a i ⊆ torus (2*n*N) := by
  intro x hx
  obtain ⟨_,_,rfl⟩ := Finset.mem_image.mp hx
  exact member (by positivity) _ _

theorem corner_in (i : Grid N) : corner n a i ⊆ vertices n N a :=
  fun _ hx ↦ Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,hx⟩

theorem vertices_sub (pn : 0 < n) (p : 0 < N) (a : ℕ) :
    vertices n N a ⊆ torus (2*n*N) := by
  intro x hx
  obtain ⟨i,_,z⟩ := Finset.mem_biUnion.mp hx
  exact corner_sub pn p a i z

theorem corner_mono (h : a ≤ b) : corner n a i ⊆ corner n b i := by
  apply Finset.image_mono
  apply Finset.image_mono
  intro x hx
  rw [mem_inset] at hx ⊢
  omega

theorem corner_apart (pn : 0 < n) (p : 0 < N) (ne : i ≠ l) :
    Disjoint (corner n a i) (corner n b l) := by
  refine Finset.disjoint_left.mpr fun x hx hy ↦ ?_
  obtain ⟨y,t,rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨z,h,eq⟩ := Finset.mem_image.mp hy
  have yi := inner_sub n (n-a) i t
  have zl := inner_sub n (n-b) l h
  obtain rfl := Relabel.injective _ (tile_sub pn p l zl) (tile_sub pn p i yi) eq
  exact Finset.disjoint_left.mp (tiled_apart pn ne) yi zl

theorem full_vertices (pn : 0 < n) (p : 0 < N) :
    vertices n N n = torus (2*n*N) := by
  apply Finset.Subset.antisymm (vertices_sub pn p n)
  intro x hx
  have z := member (L := 2*n*N) (by positivity) (-cornerShift n) x
  rw [← tiled pn p] at z
  obtain ⟨i,_,h⟩ := Finset.mem_biUnion.mp z
  apply corner_in i
  rw [corner,Nat.sub_self]
  exact Finset.mem_image.mpr ⟨_,h,by simpa using undo (-cornerShift n) hx⟩

theorem corner_cone (pn : 0 < n) (p : 0 < N) (room : a+j ≤ n)
    (h : x ∈ corner n a i) (k : y ∈ torus (2*n*N)) (v : Near (2*n*N) j x y) :
    y ∈ corner n (a+j) i := by
  obtain ⟨z,t,rfl⟩ := Finset.mem_image.mp h
  have m := tile_sub pn p i (inner_sub n (n-a) i t)
  have q := v.move (-cornerShift n)
  rw [undo _ m] at q
  rw [show n-a = n-(a+j)+j by omega] at t
  have b := inner_cone t (member (by positivity) _ _) q
  exact Finset.mem_image.mpr ⟨_,b,by simpa using undo (-cornerShift n) k⟩

theorem corner_of_offset (h : a ≤ n)
    (hx : (n:ℤ)-a ≤ x.1 ∧ x.1 < (n:ℤ)+a ∧ -(a:ℤ) ≤ x.2 ∧ x.2 < a) :
    placeAt n i x ∈ corner n a i := by
  have z : x - cornerShift n ∈ inset n (n-a) := by
    rw [mem_inset]
    simp only [cornerShift,Prod.fst_sub,Prod.snd_sub]
    omega
  refine Finset.mem_image.mpr ⟨_,Finset.mem_image_of_mem (placeAt n i) z,?_⟩
  simp only [placeAt,move,wrap_add_wrap,add_right_comm (x-cornerShift n) _ (cornerShift n),
    sub_add_cancel]

end Onsiteability.Face
