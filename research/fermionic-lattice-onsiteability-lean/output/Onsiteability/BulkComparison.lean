import Onsiteability.BulkSection

/-! # The restriction on a blocked physical disk, with the calculated table recovered exactly -/

noncomputable section
namespace Onsiteability.Blocking

variable {G B : Type} [Group G] [Group B] {e : Extension G B} {s : Section e}
  {L r j k : ℕ} {b : Blocking L} {f : Family G} {Y : B → U}
  {D : Disk} {v : Site → G →* U} {w : U} {C : B → B → Circuit}

theorem comparison_disk (hd : D.Large r) (hb : b.Bounded r) (hc : D.core r ⊆ b.inside D)
    (hv : ∀ x ∈ b.anchor, Onsite e (b.auxiliary x) (v x))
    (phys : ∀ g, LocalEven ((torus L).sup f.cell.net) (f.op L g))
    (plane : ∀ g X, X ∈ localAlg ((D.core r).sup f.cell.net) →
      PlaneValue f g X (conjugate (f.op L g) X))
    (hw : Bidirectional (b.net f.cell) (b.inside D) j w)
    (a : ∀ g, Bidirectional (b.net f.cell) (b.inside D) k (Y g)) (room : j+k+j ≤ r*r)
    (agree : ∀ g X, X ∈ localAlg ((D.core r).sup (b.net f.cell)) →
      conjugate (act w⁻¹ (Y g)) X = conjugate (f.op L (lift s g) * b.product v (lift s g)) X)
    (boundary : ∀ g k, ValidCircuit ((b.cut D).net D r f.cell) ((b.cut D).belt D r) 0 r (C g k) ∧
      value (C g k) = act w⁻¹ (defect s (regionParity ((b.inside D).sup (b.net f.cell))) Y g k)) :
    ∃ (Z : G →* U) (u : Restriction B), Onsite e (b.bulkReg D r) Z ∧
      u.cut = b.cut D ∧ u.boundary = C ∧ u.Agrees D r f s ∧ u.BoundaryValid D r f s ∧
      raisedLift s w u.disk Z = Y := by
  obtain ⟨Z,q,p⟩ := bulk_section hv phys agree
  let u := (b.cut D).withoutBulk s w Y Z C
  have d := b.bulk_disjoint f.cell D r
  have m := b.region_split f.cell D r hc
  refine ⟨Z,u,q,rfl,rfl,?_,?_,raised_withoutBulk⟩
  · exact Cut.withoutBulk_agrees (selected_valid hb hc) q d (b.cut_net_le f.cell D) m
      (b.net_geometric f.cell) hw a room p (physical_core hv plane agree)
  exact Cut.withoutBulk_boundary hd q d m hw.localEven (fun g ↦ (a g).localEven) p boundary

theorem belt_same {c : Cell} {x : Site} (hx : x ∈ (b.cut D).belt D r) :
    (b.cut D).net D r c x = b.net c x := by
  rw [Cut.net,ite_eq_left hx]
  by_cases h : x ∈ b.anchor <;> simp [net,cut,h,auxiliary]

end Onsiteability.Blocking
