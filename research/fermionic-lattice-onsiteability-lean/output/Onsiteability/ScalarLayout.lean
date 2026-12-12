import Onsiteability.ScalarWindow

/-! # Scalar sectors and endpoint operators from window inclusions -/

noncomputable section
namespace Onsiteability.Plaquette
open Density

variable {B L I : Type} [Group B] [MulAction B L] [Fintype I]
  {R : Region} {p : Resolution R I} {x : I → Config L} {M : Finset Point}
  {net : Site → Region} {S : Finset Site} {d m k q r : ℕ}
open Interaction
variable {a b : B → B → Density.Rule L Angle}
  {c : B → B → B → Density.Rule L Angle} {v : B → Density.Rule L Angle}
variable {D : Disk} {A : Arc} {t : ℝ} {u : Cut} {l : ℤ} {n : ℕ}

/-- Only geometric conditions. The cells and the three arcs use the same cut. -/
structure Layout (D : Disk) (u : Cut) (A : Arc) (t : ℝ) (M : Finset Point) (l : ℤ)
    (n q d r k m : ℕ) : Prop where
  span : Spans M l n
  bulk : ∀ z ∈ M, FitsAnchor u.inside q r k (shift d z)
  first : RimFits (u.sector D m (A.first t)) M southeast q d r k
  last : RimFits (u.sector D m (A.last t)) M northeast q d r k
  other : RimFits (u.sector D m (A.outside D)) M westHalf q d r k
  low : FitsAnchor (u.capSites D m A.start) q r k (shift d (pole l))
  high : FitsAnchor (u.capSites D m (A.start+A.length)) q r k (shift d (pole (l+n)))

namespace Layout
variable (h : Layout D u A t M l n q d r k m) (w : ScalarRange d k v a b c)
  (read : ReadsInside p x net u.inside q r)
include h w read

theorem sectors (hq : 0 < q) (hd : 0 < d) :
    u.Sectors D A t net m (arcCost q r k) (sectorGate p x M d a b southeast)
      (sectorGate p x M d a b northeast) (sectorGate p x M d a b westHalf) := by
  intro g i
  have run {J : Mask} {H : Arc} (a₀ : RimFits (u.sector D m H) M J q d r k) :=
    sector_circuit w.2.1 w.2.2.1 hq hd (read.rim a₀ Finset.inter_subset_left) g i
  exact ⟨run h.first,run h.last,run h.other⟩

theorem ends (g i j : B) :
    LocalEven ((u.capSites D m A.start).sup net) (lowGate p x d l c g i j) ∧
    LocalEven ((u.capSites D m (A.start+A.length)).sup net) (highGate p x d (l+n) c g i j) := by
  exact ⟨low_local w.2.2.2 (read.around (Finset.Subset.trans h.low Finset.inter_subset_left))
      h.low g i j,
    end_local w.2.2.2 (read.around (Finset.Subset.trans h.high Finset.inter_subset_left))
      h.high g i j⟩

theorem disk {G : Type} [Group G] {e : Extension G B} (s : Section e)
    {V : G →* U} {j : ℕ} (hq : 0 < q) (hd : 0 < d)
    (act : ∀ g, Implemented net u.inside 0 j (V g)) (g : B) :
    Implemented net u.inside 0 (coloringBound (r+q*k)+j) (scalarDisk p x s V M d v g) :=
  scalar_circuit s w.1 hq hd (fun z hz ↦ read.around (h.bulk z hz)) h.bulk act g

end Layout

end Onsiteability.Plaquette
