import Onsiteability.DeviceReturn

/-!
# A final correction after the four controls

Any remaining circuit here acts on the recorded lattice only. A
blocked potential is sufficient to construct one directly.
-/

noncomputable section
namespace Onsiteability.Face
open Density Density.Texture SignWord

variable {G B : Type} [Group G] [Group B] {e : Extension G B} {s : Section e}
  {f : Family G} {M N D j r k m n b a : ℕ} {pn : 0 < n}
  {v R : Site → G →* U} {X : G → U}
variable {S : Mesh s f D j r k m pn v R X M} {q : Site → G →* U} {C : EdgeRule B}
variable {d : ℕ} [NeZero N] {V : VertexRule B} {α : VertexPhase B}
  {L : Setup S q b C (d*N)}
variable [NeZero d] {u t : Bits B}
variable {I : Type} [Fintype I] [Fintype B] {p : Letters e (2*n*(d*N)) I}
  {W : Circuit} {δ : B → (Grid (d*N) → B) → Phase}

def price (B : Type) (D n a d t : ℕ) := max (t + totalCost n 0 a d) (Bundle.device D (Nat.card B)).dim

omit [Fintype B] [NeZero N] in
theorem potential_circuit {net : Site → Region} {A T : G → U}
    (P : Readout B I net (2*n*(d*N)) (2*n) (d*N) 0)
    (pn : 0 < n) (pN : 0 < d*N)
    (h : ∀ g i, ∃ j, P.label j = e.rightHom g • P.label i ∧
      P.P j * ((T g).val * P.P i) = (T g).val * P.P i ∧
      OnColumn (P.P i) (A g) (phase (inputPhase δ (e.rightHom g) (onGrid (d*N) (P.label i))) * T g))
    {F : Density.Rule B Angle} {l : ℕ}
    (hf : ∀ x y : Config B, (∀ z ∈ box l, x z = y z) → evaluate x F = evaluate y F)
    (period : 2*(2*n*l)+1 ∣ 2*n*(d*N))
    (c : ∀ g, ∃ y : Angle, ∀ x : Config B, Periodic (d*N) x →
      Additive.ofMul (inputPhase δ g (onGrid (d*N) x)) =
        y + (blocked d N (g • x) F - blocked d N x F)) :
    ∃ C : Circuit, ValidCircuit net (torus (2*n*(d*N))) (2*n*(d*N)) (coloringBound (2*n*l)) C ∧
      ∀ g, ∃ z : Angle, (value C)⁻¹ * A g * ((value C)⁻¹)⁻¹ = phase z.toMul * T g := by
  obtain ⟨C,hC,y⟩ := P.circuit F hf (Nat.mul_pos (by positivity) pN)
    (Nat.mul_assoc (2*n) d N).symm (Nat.mul_pos (by positivity) (NeZero.pos d))
    (by simpa only [zero_add] using period)
    (show coloringBound (0+2*n*l) ≤ coloringBound (2*n*l) by rw [zero_add])
  refine ⟨C,hC,fun g ↦ ?_⟩
  obtain ⟨z,hz⟩ := c (e.rightHom g)
  refine ⟨z,P.toResolution.conjugate_diagonal y (fun i ↦ ?_)⟩
  obtain ⟨j,b,k,u⟩ := h g i
  refine ⟨j,k,?_⟩
  rw [b,← hz _ (P.periodic i),← mul_assoc (scalar _)]
  exact u

namespace Setup.QuantumAt
variable (h : L.QuantumAt V u t a p W δ)
  (hq : RegularCopy e q) (hD : 0 < D)
  (phys : ∀ g, LocalEven ((torus (2*n*(d*N))).sup f.cell.net) (f.op (2*n*(d*N)) g))

include h hq hD phys in
theorem finish {C : Circuit} {r' : ℕ}
    (c : ValidCircuit (recorded f.cell D B) (torus (2*n*(d*N))) (2*n*(d*N)) r' C)
    (z : ∀ g, ∃ y : Angle, (value C)⁻¹ *
      ((value W)⁻¹ * (L.A g * p.action g) * value W) * ((value C)⁻¹)⁻¹ =
      phase y.toMul * (L.T g * p.action g)) :
    OnsiteAdAt e f (price B D n a d r') (2*n*(d*N)) := by
  apply (L.products hq p).return_ad hD phys (c.adj.compose h.2.1.adj)
  intro g
  obtain ⟨y,e⟩ := z g
  refine ⟨y,?_⟩
  rw [value_append,adjCircuit_value,adjCircuit_value,mul_inv_rev,inv_inv,
    mul_assoc (value C)⁻¹ (value W)⁻¹,← mul_assoc,mul_assoc (value C)⁻¹ _ (value W),e]

include h hq hD phys in
theorem potential {F : Density.Rule B Angle} {l : ℕ}
    (hf : ∀ x y : Config B, (∀ z ∈ box l, x z = y z) → evaluate x F = evaluate y F)
    (period : 2*(2*n*l)+1 ∣ 2*n*(d*N))
    (c : ∀ g, ∃ y : Angle, ∀ x : Config B, Periodic (d*N) x →
      Additive.ofMul (inputPhase δ g (onGrid (d*N) x)) =
        y + (blocked d N (g • x) F - blocked d N x F)) :
    OnsiteAdAt e f (price B D n a d (coloringBound (2*n*l))) (2*n*(d*N)) := by
  obtain ⟨C,hC,z⟩ := potential_circuit (e := e) (A := fun g ↦
    (value W)⁻¹ * (L.A g * p.action g) * value W) (T := fun g ↦ L.T g * p.action g)
    (p.readout pn L.mesh.positive f.cell D) pn L.mesh.positive h.2.2.2.2.2 hf period c
  exact h.finish hq hD phys hC z

end Setup.QuantumAt
end Onsiteability.Face
