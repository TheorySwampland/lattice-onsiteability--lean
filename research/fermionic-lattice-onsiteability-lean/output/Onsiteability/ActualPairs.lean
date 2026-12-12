import Onsiteability.PanelProfile

/-! # Actual coarse pair supports and tests in the recorded site net -/

noncomputable section
namespace Onsiteability.Face
open Density Density.Texture Plaquette
open Onsiteability.Texture (Square Edge Edges rep reduce)
open scoped Classical
variable {B : Type} [Group B] [Fintype B]
  {N n d D b r j m a : ℕ} [NeZero N] [NeZero d] {c : Cell}
  {net aux : Site → Region} {K : Square N → Region} {f : Square N → Address}
  {P : Resolution ((torus (2*n*(d*N))).sup aux) (torus (2*n*(d*N)) → B)}

abbrev PhysicalPanel (P : Resolution ((torus (2*n*(d*N))).sup aux) (torus (2*n*(d*N)) → B))
    (K : Square N → Region) (net : Site → Region) (a : ℕ) (f : Square N → Address) :=
  PairPanel P K net (2*n*(d*N)) (0+2*n*reach a d) (Texture.X N) (Texture.Y N) f

variable {P₀ : Resolution ((torus (2*n*(d*N))).sup (register B)) (torus (2*n*(d*N)) → B)}

def actualPairs (P₀ : Resolution ((torus (2*n*(d*N))).sup (register B)) (torus (2*n*(d*N)) → B))
    (c : Cell) (D : ℕ) (pn : 0 < n) (size : vertexSize b r j m ≤ n) (large : 2 ≤ N)
    (col : colorsPeriod n 0 (reach a d) ∣ 2*n*(d*N)) :
    PhysicalPanel P₀ (zones c D n b r j m d B) (recorded c D B) a (blockMode n d) where
  split := zone_register c D b r j m B pn
  disjoint := zone_disjoint pn (NeZero.pos d)
  mode := mode_in_zone (NeZero.pos d) size
  separate := mode_injective pn (NeZero.pos d)
  px := (Texture.axes large).1
  py := (Texture.axes large).2.1
  center i := shift (2*n) (cellCenter d i)
  inj := cell_injective pn
  pos := Nat.mul_pos (by positivity) (Nat.mul_pos (NeZero.pos d) (NeZero.pos N))
  colors := col
  placed i := (pair_cell (c := c) (D := D) (B := B) (l := 0) (a := a) pn i).mono
    (Finset.sup_mono_fun fun _ _ ↦ le_sup_left)

omit [Group B] [NeZero d] in
theorem pair_read {p : PhysicalPanel P K net a f}
    (shape : ∀ i, p.center i = shift (2*n) (cellCenter d i))
    (pos : 0 < 2*n*(d*N)) {W : (torus (2*n*(d*N)) → B) → Edges (Square N)}
    {l : ∀ i, Resolution (aux i) B} (pat : IsPattern l P)
    (sub : ∀ i ∈ torus (2*n*(d*N)), aux i ≤ net i)
    (h : ∀ (e : Edge (Square N)) x y, SameAt (reach a d) (cellCenter d e.2)
      (torusField pos (2*n) x) (torusField pos (2*n) y) → W x e = W y e) :
    p.Reads W := by
  intro i x y ne
  have d₀ : ∃ z ∈ box (reach a d), torusField pos (2*n) x (cellCenter d i.2+z) ≠
      torusField pos (2*n) y (cellCenter d i.2+z) := by
    by_contra! t
    exact ne (h i x y t)
  obtain ⟨z,hz,k⟩ := d₀
  let v := shift (2*n) (cellCenter d i.2 + z)
  have t : wrap (2*n*(d*N)) v ∈ p.supp i := by
    rw [PairPanel.supp,shape]
    have l := window_enlarge (a := 0) hz (2*n*(d*N)) (2*n) (shift (2*n) (cellCenter d i.2))
    apply l
    exact Finset.mem_image.mpr ⟨0,by simp [mem_box],by rw [add_zero,← shift_add]⟩
  obtain ⟨Z,w,y⟩ := pat.distinguish x y ⟨_,wrap_mem pos v⟩ k
  exact ⟨Z,localAlg_mono (Finset.le_sup_of_le t (sub _ (wrap_mem pos v))) w,y⟩

end Onsiteability.Face
