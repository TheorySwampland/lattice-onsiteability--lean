import Onsiteability.LiftedReduction

/-! # From one comparison on the enlarged core to the original section and its parity -/

noncomputable section
namespace Onsiteability.Blocking

variable {G B : Type} [Group G] [Group B] {e : Extension G B} {s : Section e}
  {L r j k : ℕ} {b : Blocking L} {f : Family G} {Y : B → U}
  {D : Disk} {v : Site → G →* U} {w : U} {C : B → B → Circuit}

theorem selected_valid (hb : b.Bounded r) (hc : D.core r ⊆ b.inside D) :
    (b.cut D).Valid D r := by
  refine ⟨hc,(b.inside_subset D).trans (D.mono (by simp)),?_⟩
  intro x _ d hd
  by_cases h : x ∈ b.anchor
  · simp [cut,h] at hd
    subst d
    exact (hb x h).2
  simp [cut,h] at hd

theorem bulk_section (hv : ∀ x ∈ b.anchor, Onsite e (b.auxiliary x) (v x))
    (phys : ∀ g, LocalEven ((torus L).sup f.cell.net) (f.op L g))
    (agree : ∀ g X, X ∈ localAlg ((D.core r).sup (b.net f.cell)) →
      conjugate (act w⁻¹ (Y g)) X = conjugate (f.op L (lift s g) * b.product v (lift s g)) X) :
    ∃ Z : G →* U, Onsite e (b.bulkReg D r) Z ∧
      ∀ g X, X ∈ localAlg (b.bulkReg D r) →
        conjugate (act w⁻¹ (Y g)) X = conjugate (Z (lift s g)) X := by
  obtain ⟨Z,hz,t⟩ := b.ancillary_restriction hv (show b.bulk D r ⊆ b.anchor from
    Finset.inter_subset_left)
  refine ⟨Z,hz,fun g X hx ↦ ?_⟩
  rw [agree g X (localAlg_mono (b.bulk_le_core f.cell D r) hx),
    b.ancillary_cancel hv _ (phys _) hx,t _ _ hx]

theorem physical_core (hv : ∀ x ∈ b.anchor, Onsite e (b.auxiliary x) (v x))
    (plane : ∀ g X, X ∈ localAlg ((D.core r).sup f.cell.net) →
      PlaneValue f g X (conjugate (f.op L g) X))
    (agree : ∀ g X, X ∈ localAlg ((D.core r).sup (b.net f.cell)) →
      conjugate (act w⁻¹ (Y g)) X = conjugate (f.op L (lift s g) * b.product v (lift s g)) X)
    (g : B) (X : Op) (hx : X ∈ localAlg ((D.core r).sup f.cell.net)) :
    PlaneValue f (lift s g) X (conjugate (act w⁻¹ (Y g)) X) := by
  rw [agree g X (localAlg_mono (b.core_le_enlarged f.cell D r) hx),conjugate_mul,
    b.product_on_physical hv _ hx]
  exact plane _ _ hx

end Onsiteability.Blocking
