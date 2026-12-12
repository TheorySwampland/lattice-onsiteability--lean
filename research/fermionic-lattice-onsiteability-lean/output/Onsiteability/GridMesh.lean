import Onsiteability.HomeWindow

/-!
# The previously constructed finite grid with named entries

Two grids can have different volumes and coordinate changes. The
template entries v, R and X are the common ones from GridTable.
-/

noncomputable section
namespace Onsiteability.Face
open Tangent Relabel

variable {G B : Type} [Group G] [Group B] {e : Extension G B} {s : Section e}
  {f : Family G} {M N D j r k m n b a : ℕ} {pn : 0 < n}
  {v R : Site → G →* U} {X : G → U}

structure Mesh (s : Section e) (f : Family G) (D j r k m : ℕ) (pn : 0 < n)
    (v R : Site → G →* U) (X : G → U) (M : ℕ) where
  large : 6 ≤ M
  period : f.cell.q ∣ 2*n
  W : Grid M → U
  aux : Site → G →* U
  ref : Site → G →* U
  A : G →* U
  T : G →* U
  P : Grid M → G →* U
  tiling : Tiling f.cell (Carrier.device D) n W
  data : TileData e f D j r k pn aux ref (Face.copy W X)
  kernel : KernelLaw e (Face.copy W X)
  placement : ∀ i, ∀ y ∈ square n, aux (placeAt n i y) = (MulAut.conj (W i)).toMonoidHom.comp (v y) ∧
    ref (placeAt n i y) = (MulAut.conj (W i)).toMonoidHom.comp (R y)
  eqs : GridEquations s f n D j r k m (Face.copy W X) aux ref A T P

namespace Mesh
variable (S : Mesh s f D j r k m pn v R X M)

def Y := Face.copy S.W X

def Z := initial s S.A S.T S.Y S.P

def F := edge s S.A S.T S.Y S.P

def start := home S.large

include S

theorem positive : 0 < M := lt_of_lt_of_le (by decide) S.large

theorem sub : square n ⊆ torus (2*n*M) :=
  (square_box n).trans ((box_mono (show 2*n ≤ 4*n by omega)).trans (window_sub pn S.large))

theorem source (i : Grid M) :
    Reindexes (S.W i) ((square n).sup (enlarged f.cell D)) ((tile n i).sup (enlarged f.cell D)) :=
  S.tiling.regions S.period S.sub i (Finset.Subset.refl _)

theorem copied (i : Grid M) (g : G) : LocalEven ((tile n i).sup (enlarged f.cell D)) (S.Y i g) :=
  ((S.data.2.2 i).2.2.1 g).localEven

theorem template (g : G) : (X g).val ∈ localAlg ((square n).sup (enlarged f.cell D)) := by
  have h := (S.source S.start).2.2.1 _ (S.copied S.start g).1
  change conjugate (S.W S.start)⁻¹ (conjugate (S.W S.start) (X g).val) ∈ _ at h
  rwa [← conjugate_mul,inv_mul_cancel,conjugate_one] at h

theorem ref_tile (i : Grid M) :
    Onsite e ((tile n i).sup (enlarged f.cell D)) (S.P i) ∧
    (∀ g, S.P i g = onsiteProduct (tile n i).toList S.ref g) ∧
    ∀ g, Mobile (enlarged f.cell D) (tile n i) (2*n*M) 0 (S.P i g) := S.eqs.2.2.2.1 i

theorem ref_all (g : G) : S.T g = across (fun i ↦ S.P i g) ∧
    Mobile (enlarged f.cell D) (torus (2*n*M)) (2*n*M) 0 (S.T g) := by
  obtain ⟨_,_,_,_,_,t,u,_⟩ := S.eqs
  exact ⟨t g,u g⟩

theorem input (g : G) : S.A g = stabilized f (2*n*M) S.aux g ∧
    Mobile (enlarged f.cell D) (torus (2*n*M)) (2*n*M) m (S.A g) :=
  ⟨S.eqs.2.1 g,S.eqs.2.2.1 g⟩

theorem first (z : Grid M → B) :
    Mobile (enlarged f.cell D) (torus (2*n*M)) (2*n*M) j (control s S.Y S.P z) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,u,_⟩ := S.eqs
  exact u z

theorem initial_motion (g : B) (z : Grid M → B) :
    Mobile (enlarged f.cell D) (torus (2*n*M)) (2*n*M) (j+m+j) (S.Z g z) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,u,_⟩ := S.eqs
  exact (u g z).2

end Mesh
end Onsiteability.Face
