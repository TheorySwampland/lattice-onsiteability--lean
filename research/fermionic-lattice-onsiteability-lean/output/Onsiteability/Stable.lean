import Onsiteability.Periodic

/-!
# Honest onsite stabilization

Atlas 96, "Allowed stabilization and conclusion". Each block is named by one of its
sites. Its extra fermions and bosons are stored at this site with a fresh tag.
The tensor of disjoint even operators is their product in the graded algebra.
The target is the exact equality of unitaries for a single circuit at each size.
-/

noncomputable section
namespace Onsiteability

variable {G B : Type} [Group G] [Group B]

/-- An honest onsite representation on the full indicated graded factor. -/
def Onsite (e : Extension G B) (R : Region) (v : G →* U) : Prop :=
  (∀ g, LocalEven R (v g)) ∧ v (parity e) = regionParity R

/-- An even invariant ray, specified by its minimal projection in the local algebra.
Fixing the projection by left multiplication fixes the vector with phase one. -/
def Reference (e : Extension G B) (R : Region) (v : G →* U) : Prop :=
  ∃ P : Op, P ∈ localAlg R ∧ P ≠ 0 ∧ star P = P ∧ P * P = P ∧
    (∀ X ∈ localAlg R, ∃ z : ℂ, P * X * P = z • P) ∧
    (regionParity R).val * P = P ∧ (v (parity e)).val * P = P ∧
    ∀ g, (v g).val * P = P

/-- A disjoint partition of a torus, with an ancillary device per block. -/
structure Blocking (L : ℕ) where
  /-- Block names are representatives belonging to their blocks. -/
  anchor : Finset Site
  /-- The original sites of each block. -/
  block : Site → Finset Site
  /-- The sites cover the torus exactly. -/
  covers : anchor.biUnion block = torus L
  /-- Distinct blocks do not share sites. -/
  separate : ∀ x ∈ anchor, ∀ y ∈ anchor, x ≠ y → Disjoint (block x) (block y)
  /-- Every active block is nonempty. -/
  rooted : ∀ x ∈ anchor, x ∈ block x
  /-- One device can combine all the additional modes and qudits of a block. -/
  extra : Site → Device

namespace Blocking

variable {L : ℕ} (b : Blocking L)

/-- Ancillary registers at the representative of a block. -/
def auxiliary (x : Site) : Region := (b.extra x).region x 1

/-- Full enlarged block, including its auxiliary factor. -/
def enlarged (c : Cell) (x : Site) : Region :=
  (b.block x).sup c.net ⊔ b.auxiliary x

/-- Site coordinates for the conjugating circuit, with no extra factors elsewhere. -/
def net (c : Cell) (x : Site) : Region :=
  c.net x ⊔ if x ∈ b.anchor then b.auxiliary x else ⊥

/-- Both geometry and ancillary Hilbert dimensions are bounded. -/
def Bounded (r : ℕ) : Prop :=
  ∀ x ∈ b.anchor, Small L r (b.block x) ∧ (b.extra x).dim ≤ r

/-- Product of the disjoint even representations on a finite partition. -/
def product (v : Site → G →* U) (g : G) : U :=
  (b.anchor.toList.map (fun x ↦ v x g)).prod

end Blocking

/-- A torus witness uses one partition, one pair of onsite families and one circuit
for all group elements. Individual reference rays specify their product state. -/
def OnsiteAt (e : Extension G B) (F : Family G) (r L : ℕ) : Prop :=
  ∃ (b : Blocking L) (v u : Site → G →* U) (W : Circuit),
    b.Bounded r ∧
    (∀ x ∈ b.anchor, Onsite e (b.auxiliary x) (v x) ∧
      Reference e (b.auxiliary x) (v x) ∧ Onsite e (b.enlarged F.cell x) (u x)) ∧
    ValidCircuit (b.net F.cell) (torus L : Set Site) L r W ∧
    ∀ g, value W * (F.op L g * b.product v g) * (value W)⁻¹ = b.product u g

/-- Uniform stable onsiteability. No translation symmetry is imposed on the
conjugating circuits, the blocking or the new onsite representations. -/
def StablyOnsite (e : Extension G B) (F : Family G) : Prop :=
  ∃ q' N r : ℕ, 0 < q' ∧ F.cell.q ∣ q' ∧ ∀ L, Compatible q' N L → OnsiteAt e F r L

theorem Onsite.bosonic {e : Extension G B} {R : Region} {v : G →* U}
    (h : Onsite e R v) (hR : R.1 = ∅) : v (parity e) = 1 :=
  h.2.trans (parity_bosonic hR)

theorem Onsite.factors {e : Extension G B} {R : Region} {v : G →* U}
    (h : Onsite e R v) (hR : R.1 = ∅) {g k : G} (hg : e.rightHom g = e.rightHom k) :
    v g = v k := by
  have hm : g * k⁻¹ ∈ e.inl.range := by
    rw [e.range_inl_eq_ker_rightHom, MonoidHom.mem_ker, map_mul, map_inv, hg, mul_inv_cancel]
  obtain ⟨t, ht⟩ := hm
  apply mul_right_cancel (b := (v k)⁻¹)
  rw [mul_inv_cancel, ← map_inv, ← map_mul, ← ht]
  rcases bit_cases t with rfl | rfl
  · simp
  · exact h.bosonic hR

end Onsiteability
