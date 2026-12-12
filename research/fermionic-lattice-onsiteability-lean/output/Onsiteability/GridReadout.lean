import Onsiteability.GridResidue

/-!
# Fixed-label locality of the initial residue on every site of the physical torus

The radius counts only the propagation before the last controlled gate.
The last step acts identically for both label extensions on the full image
of that light cone. Odd inputs are included throughout.
-/

noncomputable section
namespace Onsiteability
open scoped Classical

theorem Mobile.zero_at {u : U} {L : ℕ} {A : Finset Site} {t : Site → Region}
    (h : Mobile t A L 0 u) (a : A ⊆ torus L) {x : Site} (b : x ∈ A) :
    Carries u (t x) (t x) := by
  intro X hx
  refine localAlg_mono (Finset.sup_le fun y hy ↦ ?_) (h.forward _ b _ hx)
  obtain ⟨m,z,e⟩ := Finset.mem_filter.mp hy
  have g : x = y + shift L z := by unfold close at e; ext <;> omega
  have j := congrArg (wrap L) g
  rw [wrap_of_mem (a b),wrap_add_period,wrap_of_mem (a m)] at j
  rw [j]

namespace Face
open Tangent

variable {N n D j k r m : ℕ} {pn : 0 < n}
  {G B : Type} [Group G] [Group B] {e : Extension G B} (s : Section e)
  {f : Family G} {Y : Grid N → G → U} {v R : Site → G →* U} {P : Grid N → G →* U}
  {A T : G →* U} {x : Site} {z z' : Grid N → B}

def Nearby (n a : ℕ) (x : Site) (z z' : Grid N → B) :=
  ∀ i, ∀ y ∈ tile n i, Near (2*n*N) a x y → z i = z' i

namespace TileData
variable (h : TileData e f D j r k pn v R Y)
  (q : ∀ i g, Mobile (enlarged f.cell D) (tile n i) (2*n*N) 0 (P i g))

include h q

theorem control_at (i : Grid N) (eq : z i = z' i) :
    let U := (tile n i).sup (enlarged f.cell D)
    Cut.AgreesOn (control s Y P z) (control s Y P z') U ∧
    Cut.AgreesOn (control s Y P z)⁻¹ (control s Y P z')⁻¹ U := by
  have a (y : Grid N → B) : OnTiles (enlarged f.cell D) n (pick s Y P y) :=
    fun l ↦ ((h.2.2 l).2.2.1 _).localEven.mul (q l _).localEven.inv
  have gt := (geo f.cell D).separated
  have b : pick s Y P z i = pick s Y P z' i := by rw [pick,pick,eq]
  constructor
  · intro X hx
    rw [control,control,(a z).at_tile gt pn i _ hx,(a z').at_tile gt pn i _ hx,b]
  · intro X hx
    rw [control,control,← (a z).across_inv gt pn,← (a z').across_inv gt pn,
      (a z).inv.at_tile gt pn i _ hx,(a z').inv.at_tile gt pn i _ hx,b]

variable (p : 0 < N)
  (am : ∀ g, Mobile (enlarged f.cell D) (torus (2*n*N)) (2*n*N) m (A g))
  (tm : ∀ g, Mobile (enlarged f.cell D) (torus (2*n*N)) (2*n*N) 0 (T g))
include p am tm

theorem initial_nearby (g : B) (hx : x ∈ torus (2*n*N))
    (l : Nearby n (m+j) x z z') :
    Cut.AgreesOn (initial s A T Y P g z) (initial s A T Y P g z') (enlarged f.cell D x) := by
  let t := enlarged f.cell D
  let L := 2*n*N
  let F := (torus L).filter (Near L (m+j) x)
  have b : Cut.AgreesOn (control s Y P z)⁻¹ (control s Y P z')⁻¹ (F.sup t) := by
    refine Cut.AgreesOn.aggregate fun y hy X hX ↦ ?_
    obtain ⟨a,k'⟩ := Finset.mem_filter.mp hy
    obtain ⟨i,u,hu,rfl⟩ := tile_cases pn p a
    have w : placeAt n i u ∈ tile n i := Finset.mem_image_of_mem _ hu
    exact (h.control_at s q i (l i _ w k')).2 _ (localAlg_mono (Finset.le_sup w) hX)
  obtain ⟨i,u,hu,rfl⟩ := tile_cases pn p hx
  have w : placeAt n i u ∈ tile n i := Finset.mem_image_of_mem _ hu
  have d : (g⁻¹ • z) i = (g⁻¹ • z') i :=
    congrArg (fun v ↦ g⁻¹ * v) (l i _ w (Near.refl _ _ _))
  intro X hX
  have tr := (tm (lift s g)).inv.zero_at (Finset.Subset.refl _) hx X hX
  have e := (h.control_at s q i d).1 _ (localAlg_mono (Finset.le_sup w) tr)
  have im := ((am (lift s g)).mul (h.control_motion s p q (g⁻¹ • z'))).forward _ hx _ tr
  rw [conjugate_mul] at im
  simp only [initial,output,residue,proj_lift,smul_inv_smul,conjugate_mul,e]
  exact b _ im

end TileData
end Face
end Onsiteability
