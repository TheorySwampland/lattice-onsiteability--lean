import Onsiteability.FlowTransport

/-! # The same square coordinates on a translated frame, including across the seam -/

noncomputable section
namespace Onsiteability
open Tangent
open scoped Classical

namespace Relabel

variable {c : Cell} {L D : ℕ} {z : Site} {w : U} {A : Finset Site}

theorem Transports.auxiliary (h : Transports c (Carrier.device D) L z w)
    (a : A ⊆ torus L) :
    Reindexes w (A.sup (Carrier.net D)) ((A.image (move L z)).sup (Carrier.net D)) :=
  Reindexes.aggregate (fun i hi ↦ ((h.2 i (a hi)).2.reindexes h.1)) h.1
    (Carrier.geometric D).separated (Carrier.geometric D).separated
    (fun _ hi _ hj ↦ injective z (a hi) (a hj))

theorem Transports.combined (h : Transports c (Carrier.device D) L (shift c.q z) w)
    (dvd : c.q ∣ L) (a : A ⊆ torus L) :
    Reindexes w (A.sup (c.net ⊔ Carrier.net D))
      ((A.image (move L (shift c.q z))).sup (c.net ⊔ Carrier.net D)) := by
  rw [Finset.sup_sup,Finset.sup_sup]
  refine Reindexes.sup ?_ (h.auxiliary a) (Carrier.sep _ _ _ _) (Carrier.sep _ _ _ _)
  refine Reindexes.aggregate (fun i hi ↦ ?_) h.1 c.separated c.separated
    (fun _ hi _ hj ↦ injective _ (a hi) (a hj))
  rw [Cell.net,Cell.net,cell_at dvd]
  exact (h.2 _ (a hi)).1.reindexes h.1

end Relabel

namespace CircleNet
variable {t : Site → Region} {p : Site → Site} {s : CircleNet} {k : ℝ} {w u : U} {a : ℚ}

/-- Only the active frame is used. Other coordinates are given the empty algebra. -/
def relocated (s : CircleNet) {t : Site → Region} (g : Separated t) {p : Site → Site}
    (h : Set.InjOn p s.active) : CircleNet where
  n i := if i ∈ s.active then t (p i) else ⊥
  separated i j e := by
    dsimp only
    split
    · next hi =>
      split
      · next hj => exact g _ _ (fun b ↦ e (h hi hj b))
      · exact disjoint_bot_right
    · exact disjoint_bot_left
  active := s.active
  coord := s.coord
  period := s.period
  pos := s.pos

theorem relocated_region (g : Separated t) (h : Set.InjOn p s.active) {A : Finset Site}
    (m : A ⊆ s.active) : A.sup (s.relocated g h).n = (A.image p).sup t := by
  rw [Finset.sup_image]
  exact Finset.sup_congr rfl fun i hi ↦ ite_eq_left (m hi)

theorem relocated_whole (g : Separated t) (h : Set.InjOn p s.active) :
    (s.relocated g h).whole = (s.active.image p).sup t :=
  relocated_region g h (Finset.Subset.refl _)

theorem Reads.relocate (r : s.Reads u k a) (g : Separated t) (h : Set.InjOn p s.active)
    (e : ∀ A ⊆ s.active, Reindexes w (A.sup s.n) ((A.image p).sup t)) :
    (s.relocated g h).Reads (act w u) k a := by
  apply r.transport
  · rw [relocated_whole]
    exact e _ (Finset.Subset.refl _)
  intro x y
  change Reindexes w ((s.slice x y).sup s.n) ((s.slice x y).sup (s.relocated g h).n)
  rw [relocated_region g h (s.slice_sub x y)]
  exact e _ (s.slice_sub x y)

end CircleNet
end Onsiteability
