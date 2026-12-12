import Onsiteability.GridReadout

/-!
# A two-label primitive on every patch seeing only two adjacent faces

The operator is chosen once from an explicit extension by the identity.
Covariance is equality of the induced actions on the whole patch algebra.
-/

noncomputable section
namespace Onsiteability.Face
open Tangent
open scoped Classical

variable {N n D j k r m : ℕ} {pn : 0 < n}
  {G B : Type} [Group G] [Group B] {e : Extension G B} (s : Section e)
  {f : Family G} {Y : Grid N → G → U} {v R : Site → G →* U} {P : Grid N → G →* U}
  {A T : G →* U} {x : Site} {i l : Grid N}

def TwoFaces (n a : ℕ) (i l : Grid N) (x : Site) : Prop :=
  ∀ t, ∀ y ∈ tile n t, Near (2*n*N) a x y → t = i ∨ t = l

def pairLabel (i l : Grid N) (b c : B) (t : Grid N) :=
  if t = i then b else if t = l then c else 1

def edge (s : Section e) (A T : G →* U) (Y : Grid N → G → U) (P : Grid N → G →* U)
    (i l : Grid N) (b c : B) :=
  initial s A T Y P b (pairLabel i l b c)

theorem TwoFaces.nearby (w : TwoFaces n m i l x) (z : Grid N → B) :
    Nearby n m x (pairLabel i l (z i) (z l)) z := by
  intro t y hy h
  rcases w t y hy h with rfl|rfl
  · simp [pairLabel]
  · by_cases e : t = i
    · subst t
      simp [pairLabel]
    simp [pairLabel,e]

namespace TileData

variable (h : TileData e f D j r k pn v R Y) (p : 0 < N)
  (q : ∀ i g, Mobile (enlarged f.cell D) (tile n i) (2*n*N) 0 (P i g))
  (am : ∀ g, Mobile (enlarged f.cell D) (torus (2*n*N)) (2*n*N) m (A g))
  (tm : ∀ g, Mobile (enlarged f.cell D) (torus (2*n*N)) (2*n*N) 0 (T g))
include h p q am tm

theorem edge_at (z : Grid N → B) (hx : x ∈ torus (2*n*N)) (w : TwoFaces n (m+j) i l x) :
    Cut.AgreesOn (edge s A T Y P i l (z i) (z l)) (initial s A T Y P (z i) z)
      (enlarged f.cell D x) :=
  h.initial_nearby s q p am tm (z i) hx (w.nearby z)

theorem edge_law (a : Onsite e ((torus (2*n*N)).sup (enlarged f.cell D)) A)
    (t : Onsite e ((torus (2*n*N)).sup (enlarged f.cell D)) T)
    (b : ∀ i, Onsite e ((tile n i).sup (enlarged f.cell D)) (P i))
    (g : B) (z : Grid N → B) {H : Finset Site} (sub : H ⊆ torus (2*n*N))
    (w : ∀ x ∈ H, TwoFaces n (m+j) i l x) :
    Cut.AgreesOn
      (initial s A T Y P g z * act (T (lift s g)) (edge s A T Y P i l (g⁻¹*z i) (g⁻¹*z l)))
      (edge s A T Y P i l (z i) (z l)) (H.sup (enlarged f.cell D)) := by
  refine Cut.AgreesOn.aggregate fun x hx X hX ↦ ?_
  let y := g⁻¹ • z
  have h₀ := h.edge_at s p q am tm z (sub hx) (w x hx) X hX
  have h₁ := h.edge_at s p q am tm y (sub hx) (w x hx) _
    ((tm (lift s g)).inv.zero_at (Finset.Subset.refl _) (sub hx) X hX)
  change conjugate (_ * act _ (edge s A T Y P i l (y i) (y l))) X = _
  rw [h₀,← h.initial_primitive s p b a t i g z,conjugate_mul,conjugate_mul,conjugate_act,
    conjugate_act,h₁]

end TileData
end Onsiteability.Face
