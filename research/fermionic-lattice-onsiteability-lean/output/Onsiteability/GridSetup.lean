import Onsiteability.RegularCopy

/-!
# A finite mesh with the installed gates and the common padding

These are the data already obtained before comparing two vertex
actions. No property of the residual vertex operators is a field.
-/

noncomputable section
namespace Onsiteability.Face

variable {G B : Type} [Group G] [Group B] {e : Extension G B} {s : Section e}
  {f : Family G} {M N D j r k m n b a : ℕ} {pn : 0 < n}
  {v R : Site → G →* U} {X : G → U}
variable {S : Mesh s f D j r k m pn v R X M} {q : Site → G →* U} {C : EdgeRule B}

structure Setup (S : Mesh s f D j r k m pn v R X M) (q : Site → G →* U)
    (b : ℕ) (C : EdgeRule B) (N : ℕ) where
  mesh : Mesh s f D j r k m pn v R X N
  W : Grid N → U
  installed : S.Installed b C mesh W
  Q : G →* U
  A : G →* U
  T : G →* U
  pad : CommonPad e f.cell D (2*n*N) m q mesh.A mesh.T Q A T

theorem Mesh.Installed.setup {T : Mesh s f D j r k m pn v R X N} {W : Grid N → U}
    (u : S.Installed b C T W) (h : RegularCopy e q) :
    Nonempty (Setup S q b C N) := by
  obtain ⟨Q,A,T',p⟩ := T.eqs.pad (fun x ↦ (h.1 x).1)
  exact ⟨⟨T,W,u,Q,A,T',p⟩⟩

namespace Setup
variable (L : Setup S q b C N)

def gates := install n L.W C
def secondGate := second L.gates
def residue := reduced s L.A L.T L.mesh.Y L.mesh.P L.gates

theorem window (i : Grid N) : Window f D B n M i (L.W i) := L.installed.1 i

theorem open_gates : OpenGates s f.cell D n b (radius r j m) L.mesh.A L.mesh.T
    L.mesh.Y L.mesh.P L.gates := L.installed.2.2

theorem equations (wide : gridWidth r k j ≤ b) (size : vertexSize b r j m ≤ n) :
    VertexEquations s f.cell D n b r j m L.mesh.A L.mesh.T L.A L.T L.mesh.Y L.mesh.P L.gates :=
  L.mesh.eqs.vertex_equations L.pad L.open_gates pn L.mesh.positive wide size

theorem four (wide : gridWidth r k j ≤ b) (size : vertexSize b r j m ≤ n) :
    FourLaw s (atVertex (balanced f.cell D B) n (edgeLoss b (radius r j m))) L.T L.residue :=
  L.mesh.data.four_law L.mesh.eqs L.pad L.open_gates
    (by have := L.mesh.large; omega) wide size

theorem factor (wide : gridWidth r k j ≤ b) (size : vertexSize b r j m ≤ n)
    (g : B) (z : Grid N → B) :
    Piece.Factors (atVertex (balanced f.cell D B) n (edgeLoss b (radius r j m)))
      (Finset.univ : Finset (Grid N)) (L.residue g z) :=
  (L.equations wide size).factors pn L.mesh.positive g z

end Setup
end Onsiteability.Face
