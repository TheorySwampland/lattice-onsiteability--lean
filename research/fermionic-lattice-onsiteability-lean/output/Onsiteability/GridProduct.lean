import Onsiteability.GridStrip

/-! # Multiply disjoint face operators without any factor of the grid size in the radius -/

noncomputable section
namespace Onsiteability.Face
open Tangent Parallel
open scoped Classical

variable {n N j : ℕ} {t : Site → Region} {u v : Grid N → U}

def across {N : ℕ} (u : Grid N → U) := Parallel.over Finset.univ u

def OnTiles (t : Site → Region) (n : ℕ) {N : ℕ} (u : Grid N → U) :=
  ∀ i, LocalEven ((tile n i).sup t) (u i)

theorem tile_disjoint (g : Separated t) (pn : 0 < n) :
    ∀ i ∈ (Finset.univ : Finset (Grid N)), ∀ j ∈ Finset.univ, i ≠ j →
      Disjoint ((tile n i).sup t) ((tile n j).sup t) :=
  fun _ _ _ _ h ↦ Prod.disjoint_iff.mpr (g.on_sets (tiled_apart pn h))

namespace OnTiles

theorem inv (h : OnTiles t n u) : OnTiles t n (fun i ↦ (u i)⁻¹) := fun i ↦ (h i).inv

theorem mul (h : OnTiles t n u) (b : OnTiles t n v) :
    OnTiles t n (fun i ↦ u i * v i) := fun i ↦ (h i).mul (b i)

theorem total (h : OnTiles t n u) (pn : 0 < n) (p : 0 < N) :
    LocalEven ((torus (2*n*N)).sup t) (across u) := by
  rw [← tiled_region pn p]
  exact Parallel.local_over (fun i _ ↦ h i)

theorem at_tile (h : OnTiles t n u) (g : Separated t) (pn : 0 < n) (i : Grid N) :
    Cut.AgreesOn (across u) (u i) ((tile n i).sup t) :=
  Parallel.on_one (tile_disjoint g pn) (fun k _ ↦ h k) (Finset.mem_univ i)

theorem across_mul (h : OnTiles t n u) (k : OnTiles t n v) (g : Separated t) (pn : 0 < n) :
    across (fun i ↦ u i * v i) = across u * across v :=
  Parallel.mul (tile_disjoint g pn) (fun i _ ↦ h i) (fun i _ ↦ k i)

theorem across_inv (h : OnTiles t n u) (g : Separated t) (pn : 0 < n) :
    across (fun i ↦ (u i)⁻¹) = (across u)⁻¹ :=
  Parallel.inv (tile_disjoint g pn) (fun i _ ↦ h i)

end OnTiles

theorem across_motion (g : Separated t) (pn : 0 < n) (p : 0 < N)
    (h : ∀ i, Mobile t (tile n i) (2*n*N) j (u i)) :
    Mobile t (torus (2*n*N)) (2*n*N) j (across u) := by
  have l : OnTiles t n u := fun i ↦ (h i).localEven
  have a {w : Grid N → U} (v : OnTiles t n w)
      (m : ∀ i, Travels t (tile n i) (2*n*N) j (w i)) :
      Travels t (torus (2*n*N)) (2*n*N) j (across w) := by
    intro x hx X hX
    obtain ⟨i,y,hy,rfl⟩ := tile_cases pn p hx
    have b : placeAt n i y ∈ tile n i := Finset.mem_image_of_mem _ hy
    rw [v.at_tile g pn i _ (localAlg_mono (Finset.le_sup b) hX)]
    exact localAlg_mono (Finset.sup_mono (Finset.filter_subset_filter _ (tile_sub pn p i)))
      (m i _ b X hX)
  refine ⟨l.total pn p,a l (fun i ↦ (h i).forward),?_⟩
  rw [← l.across_inv g pn]
  exact a l.inv (fun i ↦ (h i).backward)

theorem spread_strip (pn : 0 < n) (p : 0 < N) (g : Separated t)
    {k : ℕ} {w a : U} (m : Mobile t (torus (2*n*N)) (2*n*N) j w)
    (l : LocalEven ((strip n N k).sup t) a) :
    LocalEven ((strip n N (k+j)).sup t) (act w a) := by
  have s := m.localEven
  have b := l.mono (Finset.sup_mono (strip_sub pn p k))
  refine strip_support pn p ((s.mul b).mul s.inv) (fun i X hx ↦ ?_)
  have sub := (inner_sub n (k+j) i).trans (tile_sub pn p i)
  have z := m.inv_patch sub (C := inner n k i) (fun _ y _ a h ↦ inner_cone y a h)
  rw [conjugate_act,l.fixes (g.on_sets (inner_apart pn k i).symm) (z _ hx),
    ← conjugate_mul,mul_inv_cancel,conjugate_one]

end Onsiteability.Face
