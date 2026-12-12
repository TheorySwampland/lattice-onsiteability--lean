import Onsiteability.GridInput
import Onsiteability.TiledTable

/-! # The product defect and the actual error supported on the grid -/

noncomputable section
namespace Onsiteability.Face
open Tangent
open scoped Classical

variable {N : ℕ} {G B : Type} [Group G] [Group B] {e : Extension G B} {f : Family G}
  {v R : Site → G →* U} {A : G →* U} {Y : Grid N → G → U}
  {D j k m r n : ℕ} {pn : 0 < n}

def faces (Y : Grid N → G → U) (g : G) := across (fun i ↦ Y i g)
def error (A : G →* U) (Y : Grid N → G → U) (g : G) := A g * (faces Y g)⁻¹
def faults (Y : Grid N → G → U) (g : G) (b : Grid N → G) :=
  across (fun i ↦ fault (Y i) g (b i))

theorem error_law (A : G →* U) (Y : Grid N → G → U) (g l : G) :
    error A Y (g*l) = error A Y g * act (faces Y g) (error A Y l) * fault (faces Y) g l := by
  rw [error,error,error,fault,act,map_mul]
  group

namespace TileData
variable (h : TileData e f D j r k pn v R Y)
include h

theorem on_tiles (b : Grid N → G) : OnTiles (enlarged f.cell D) n (fun i ↦ Y i (b i)) :=
  fun i ↦ ((h.2.2 i).2.2.1 _).localEven

theorem faces_motion (p : 0 < N) (g : G) :
    Mobile (enlarged f.cell D) (torus (2*n*N)) (2*n*N) j (faces Y g) :=
  across_motion (geo f.cell D).separated pn p (u := fun i ↦ Y i g)
    (fun i ↦ (h.2.2 i).2.2.1 _)

theorem faults_local (g : G) (b : Grid N → G) :
    LocalEven ((strip n N (r+1)).sup (enlarged f.cell D)) (faults Y g b) := by
  rw [strip,Finset.sup_biUnion]
  apply Parallel.local_over (u := fun i ↦ fault (Y i) g (b i))
  intro i _
  have v := ((h.2.2 i).2.2.2.1 g (b i)).1
  unfold rimAt at v
  erw [CircleNet.relocated_whole] at v
  exact v

theorem faces_fault (g l : G) :
    fault (faces Y) g l = faults Y g (fun _ ↦ l) := by
  have b := h.on_tiles (fun _ ↦ g)
  have c := h.on_tiles (fun _ ↦ l)
  have d := h.on_tiles (fun _ ↦ g*l)
  have t := (geo f.cell D).separated
  unfold faults fault faces
  rw [(b.mul c).across_mul d.inv t pn,b.across_mul c t pn,d.across_inv t pn]

theorem defect_local (g l : G) :
    LocalEven ((strip n N (r+1)).sup (enlarged f.cell D)) (fault (faces Y) g l) := by
  rw [h.faces_fault]
  exact h.faults_local _ _

theorem error_local (p : 0 < N) (a : Onsite e ((torus (2*n*N)).sup (enlarged f.cell D)) A)
    (ea : ∀ g, A g = stabilized f (2*n*N) v g) (g : G) :
    LocalEven ((strip n N (k+1+j)).sup (enlarged f.cell D)) (error A Y g) := by
  have t := (geo f.cell D).separated
  have m := h.faces_motion p g
  refine strip_support pn p ((a.1 g).mul m.localEven.inv) (fun i X hx ↦ ?_)
  have s := (inner_sub n (k+1+j) i).trans (tile_sub pn p i)
  have l := m.inv_patch s (C := inner n (k+1) i) (fun _ y _ a h ↦ inner_cone y a h) _ hx
  have eq := (h.on_tiles (fun _ ↦ g)).at_tile t pn i _
    (localAlg_mono (Finset.sup_mono (inner_sub n (k+1) i)) l)
  change conjugate (faces Y g) _ = conjugate (Y i g) _ at eq
  rw [error,conjugate_mul,ea,← (h.2.2 i).2.2.2.2 g _ l,← eq,
    ← conjugate_mul,mul_inv_cancel,conjugate_one]

theorem error_motion (p : 0 < N)
    (q : ∀ g, Mobile (enlarged f.cell D) (torus (2*n*N)) (2*n*N) m (A g)) (g : G) :
    Mobile (enlarged f.cell D) (torus (2*n*N)) (2*n*N) (m+j) (error A Y g) :=
  (q g).mul (h.faces_motion p g).inv

end TileData
end Onsiteability.Face
