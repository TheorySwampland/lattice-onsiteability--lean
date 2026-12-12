import Onsiteability.RegisterArray

/-! # The coherent face and open-edge controls before solving the degree obstruction -/

noncomputable section
namespace Onsiteability.Face
open Density Density.Texture Plaquette SignWord
open scoped Classical
variable {G B I : Type} [Group G] [Group B] [Fintype B] [Fintype I]
  {e : Extension G B} {s : Section e} {f : Family G} {M N D j r k m n b a d : ℕ}
  {pn : 0 < n} {v R : Site → G →* U} {X : G → U}
  {S : Mesh s f D j r k m pn v R X M} {q : Site → G →* U} {C : EdgeRule B}
  {V : VertexRule B} {α : VertexPhase B}
  {u t : B → Bits B} {c : B → B → Bits B}

def initialCost (n : ℕ) := cost n 0 1 + cost n 0 1

namespace Setup
variable (L : Setup S q b C N) (p : Letters e (2*n*N) I)
  {P : Resolution ((torus (2*n*N)).sup (register B)) (torus (2*n*N) → B)}

def firstPair (z : Grid N → B) := combined s L.mesh.Y L.mesh.P L.gates z

def target (g : G) := L.T g * p.action g

def extended (g : G) := L.A g * p.action g

def relative (W : Circuit) (g : B) :=
  (value W)⁻¹ * L.extended p (lift s g) * value W * (L.target p (lift s g))⁻¹

omit [Fintype B] in
theorem firstPair_local (size : vertexSize b r j m ≤ n) (z : Grid N → B) :
    LocalEven ((torus (2*n*N)).sup (balanced f.cell D B)) (L.firstPair z) :=
  (L.mesh.eqs.combined_motion L.open_gates pn L.mesh.positive (vertex_lengths size).2.1 z).localEven

theorem firstPair_schedule (size : vertexSize b r j m ≤ n)
    (color : colorsPeriod n 0 1 ∣ 2*n*N) (pat : IsPattern p.single P)
    (pos : 0 < 2*n*N) :
    ∃ W, ValidCircuit (recorded f.cell D B) (torus (2*n*N)) (2*n*N) (initialCost n) W ∧
      ∀ x, OnColumn (P.P x) (value W) (L.firstPair (onGrid N (torusField pos (2*n) x))) := by
  have y := p.reader pn L.mesh.positive f.cell D
  have first := L.first_schedule y (by decide : 0 < 1) color
  have second := L.second_schedule y (by decide : 0 < 1) color size
  obtain ⟨W,hW,f₀⟩ := first.mul second (fun i ↦ y.2 i _
    (L.open_gates.physical pn (vertex_lengths size).2.1 L.mesh.positive _).2.localEven)
  refine ⟨W,hW,fun x ↦ ?_⟩
  obtain ⟨i,t,b₀⟩ := Letters.exact_field pat pos x
  have l : OnColumn (p.joint.P i) (value W) (L.firstPair (onGrid N (p.field i))) := f₀ i
  rw [t] at l
  have u := Onsiteability.OnColumn.restrict l (P.P x)
  rwa [b₀] at u

end Setup

end Onsiteability.Face
