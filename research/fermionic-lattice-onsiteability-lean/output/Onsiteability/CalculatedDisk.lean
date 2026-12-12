import Onsiteability.CoreCircuit

/-!
# A computed disk on the enlarged lattice gives a physical test disk

Inputs include the actual circuit for the change of basis, its range,
the working action on one inner patch, and an exact implementation of the
conjugated boundary on the enlarged belt. All auxiliary choices, propagation
of the pulled disk and both physical index tests are handled here.
-/

noncomputable section
namespace Onsiteability.Blocking

variable {G B : Type} [Group G] [Group B] {e : Extension G B} {s : Section e}
  {L r j k : ℕ} {b : Blocking L} {f : Family G} {Y : B → U}
  {D : Disk} {v : Site → G →* U} {w : U} {C : B → B → Circuit}
variable {W : Circuit} {l : ℕ}

theorem square_room (hj : j ≤ r) (hl : l ≤ r) :
    j*j + l*l + j*j ≤ margin r * margin r := by
  have a := Nat.mul_le_mul hj hj
  have b := Nat.mul_le_mul hl hl
  have c : 2*r ≤ margin r := by unfold margin; omega
  exact le_trans (by nlinarith : j*j + l*l + j*j ≤ 2*r*(2*r)) (Nat.mul_le_mul c c)

theorem calculated_disk (hd : D.Large (margin r)) (fit : FitsDisk D L r)
    (hb : b.Bounded r) (hv : ∀ x ∈ b.anchor, Onsite e (b.auxiliary x) (v x))
    (phys : ∀ g, ValidCircuit f.cell.net (torus L) L k (f.volume L g))
    (plane : ∀ g X, X ∈ localAlg ((D.core (margin r)).sup f.cell.net) →
      PlaneValue f g X (conjugate (f.op L g) X))
    (hw : ValidCircuit (b.net f.cell) (torus L) L j W) (room : j+(k+1) ≤ r)
    (a : ∀ g, Implemented (b.net f.cell) (b.inside D) 0 l (Y g)) (hl : l ≤ r)
    (law : ∀ g X, X ∈ localAlg ((patch (b.inside D) (D.core (margin r)) (j*j)).sup
      (b.net f.cell)) → conjugate (Y g) X = conjugate (act (value W)
        (f.op L (lift s g) * b.product v (lift s g))) X)
    (boundary : ∀ g k, ValidCircuit (b.net f.cell) ((b.cut D).belt D (margin r))
        0 (margin r) (C g k) ∧ value (C g k) = act (value (cutoff (b.inside D) W))⁻¹
          (defect s (regionParity ((b.inside D).sup (b.net f.cell))) Y g k)) :
    ∃ (Z : G →* U) (u : Restriction B), Onsite e (b.bulkReg D (margin r)) Z ∧
      u.cut = b.cut D ∧ u.boundary = C ∧ u.Agrees D (margin r) f s ∧
      u.BoundaryValid D (margin r) f s ∧
      raisedLift s (value (cutoff (b.inside D) W)) u.disk Z = Y := by
  have h : b.SmallBlocks r := fun _ h ↦ (hb _ h).1
  have q := (FitsDisk.insideCore D r).trans (b.inside_contains fit h)
  have geo := b.net_geometric f.cell
  have hj : j ≤ r := by omega
  have w := (diskQCA_of_circuit geo (fit.cut (b.inside_subset D) hw hj)).both
  have y (g : B) : Bidirectional (b.net f.cell) (b.inside D) (l*l) (Y g) := by
    obtain ⟨P,m,e⟩ := a g
    rw [← e]
    exact (diskQCA_of_circuit geo m).both
  apply comparison_disk hd (hb.mono (by unfold margin; omega)) q hv
    (fun g ↦ (phys g).local_value) plane w y (square_room hj hl)
    (core_action fit h hv phys hw room law)
  exact fun g k ↦ ⟨(boundary g k).1.grow (fun _ hx ↦ le_of_eq (belt_same hx).symm),
    (boundary g k).2⟩

end Onsiteability.Blocking
