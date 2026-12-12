import Onsiteability.QuantumColumn

/-! # The exact compiled scalar action on the extended system -/

noncomputable section
namespace Onsiteability.Face
open Density.Texture SignWord

variable {G B : Type} [Group G] [Group B] {e : Extension G B} {s : Section e}
  {f : Family G} {M N D j r k m n b a : ℕ} {pn : 0 < n}
  {v R : Site → G →* U} {X : G → U}
variable {S : Mesh s f D j r k m pn v R X M} {q : Site → G →* U} {C : EdgeRule B}
variable {d : ℕ} [NeZero N] {V : VertexRule B} {α : VertexPhase B}
  {L : Setup S q b C (d*N)}
variable [NeZero d] {u t : Bits B}
variable [Fintype B] {I : Type} [Fintype I]

def Setup.QuantumAt (L : Setup S q b C (d*N)) (V : VertexRule B) (u t : Bits B)
    (a : ℕ) (p : Letters e (2*n*(d*N)) I) (W : Circuit)
    (δ : B → (Grid (d*N) → B) → Phase) : Prop :=
  (p.readout pn L.mesh.positive f.cell D).Full ∧
  ValidCircuit (recorded f.cell D B) (torus (2*n*(d*N))) (2*n*(d*N)) (totalCost n 0 a d) W ∧
  (∀ i, OnColumn (p.joint.P i) (value W) (L.explicitControl V u t (onGrid (d*N) (p.field i)))) ∧
  ScalarLaw s L.A L.T (L.explicitControl V u t) δ ∧
  (∀ g h z, inputPhase δ (g*h) z = inputPhase δ h z * inputPhase δ g (h • z)) ∧
  ∀ g i, ∃ j, p.field j = e.rightHom g • p.field i ∧
    p.joint.P j * ((L.T g * p.action g).val * p.joint.P i) =
      (L.T g * p.action g).val * p.joint.P i ∧
    OnColumn (p.joint.P i) ((value W)⁻¹ * (L.A g * p.action g) * value W)
      (phase (inputPhase δ (e.rightHom g) (onGrid (d*N) (p.field i))) * (L.T g * p.action g))

theorem Setup.Uses.quantum (h : L.Uses V α) (hq : RegularCopy e q)
    (size : vertexSize b r j m ≤ n) (e' : Erases V d u t) (y : Bounds a u t)
    (color : colorsPeriod n 0 (reach a d) ∣ 2*n*(d*N)) (p2 : 2 ≤ N)
    (p : Letters e (2*n*(d*N)) I) : ∃ W δ, L.QuantumAt V u t a p W δ := by
  obtain ⟨W,v,c,δ,law,_⟩ :=
    h.scheduled_scalar hq size e' (p.reader pn L.mesh.positive f.cell D) y color p2
  exact ⟨W,δ,p.complete pn L.mesh.positive f.cell D s,v,c,law,law.input_law,
    law.column p pn L.mesh.positive (h.explicit_law hq size e').1 L.pad.ref c⟩

end Onsiteability.Face
