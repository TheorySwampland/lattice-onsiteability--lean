import Onsiteability.VertexMultiplier

/-!
# One translated vertex rule and multiplier on all sufficiently large grids

Every displayed product refers to the same physical setup. The global
phase may depend on the grid and its entire label configuration.
-/

noncomputable section
namespace Onsiteability
open Face

variable {G B : Type} [Group G] [Group B] {e : Extension G B} {s : Section e}
  {f : Family G} {M N D j r k m n b a : ℕ} {pn : 0 < n}
  {v R : Site → G →* U} {X : G → U}
variable {S : Mesh s f D j r k m pn v R X M} {q : Site → G →* U} {C : EdgeRule B}

def Face.Setup.Uses (L : Setup S q b C N) (V : VertexRule B) (α : VertexPhase B) : Prop :=
  let K := vertexNet f.cell D n b r j m B (N := N)
  let F := applyRule L.W V
  let ε := applyDegree V (N := N)
  VertexEquations s f.cell D n b r j m L.mesh.A L.mesh.T L.A L.T L.mesh.Y L.mesh.P L.gates ∧
  ApplicationLaw s K L.T L.W V α ∧
  ∀ g z, (∀ i, Piece (K i) (Piece.outside K Finset.univ i) (L.residue g z) (F g z i) (ε g z i)) ∧
    (∏ i, ε g z i) = 1 ∧ ∃! a : Phase, L.residue g z = phase a * across (F g z)

theorem Face.Setup.uses_rule (H : Setup S q b C M) (L : Setup S q b C N)
    (hq : RegularCopy e q) (wide : gridWidth r k j ≤ b) (size : vertexSize b r j m ≤ n)
    {α : VertexPhase B} (t : H.Law α) : L.Uses H.rule α :=
  ⟨L.equations wide size,H.applied_law L hq size t,fun g z ↦
    ⟨H.applied_piece L hq wide size g z,H.applied_product L hq wide size g z⟩⟩

def UniformVertex (s : Section e) (f : Family G) : Prop :=
  ∃ q, RegularCopy e q ∧
  ∃ D j r k m J : ℕ, 0 < D ∧ ∀ b ≥ gridWidth r k j,
    ∀ n ≥ max J (vertexSize b r j m), ∀ pn : 0 < n, f.cell.q ∣ 2*n →
    ∃ (v R : Site → G →* U) (X : G → U) (a : ℕ)
      (S : Mesh s f D j r k m pn v R X a) (C : EdgeRule B) (H : Setup S q b C a)
      (α : VertexPhase B), H.Law α ∧ ∀ N ≥ a, ∃ L : Setup S q b C N, L.Uses H.rule α

variable [Finite B]

theorem UniformEdge.uniform_vertex (h : UniformEdge s f) (he : Central e) :
    UniformVertex s f := by
  obtain ⟨q,hq⟩ := regular_copy s he
  obtain ⟨D,j,r,k,m,J,d,t⟩ := h
  refine ⟨q,hq,D,j,r,k,m,J,d,fun b hb n hn pn sub ↦ ?_⟩
  obtain ⟨v,R,X,a,S,C,_,_,i,y⟩ := t b hb n hn pn sub
  obtain ⟨H⟩ := i.setup hq
  have size := (max_le_iff.mp hn).2
  obtain ⟨α,z,_⟩ := H.multiplier hb size
  refine ⟨v,R,X,a,S,C,H,α,z,fun N hN ↦ ?_⟩
  obtain ⟨T,_,l⟩ := y N hN
  obtain ⟨L⟩ := l.setup hq
  exact ⟨L,H.uses_rule L hq hb size z⟩

variable [Finite G]

theorem Admissible.uniform_vertex (h : Admissible e f) (he : Central e)
    (input : ∃ r : ℕ, ∀ D : Disk, D.Large r → ∃ a : Restriction B,
      a.Agrees D r f s ∧ After.Initial a D r f s) : UniformVertex s f :=
  (h.uniform_edge he input).uniform_vertex he

theorem Vanishing.uniform_vertex (z : Vanishing s f) (he : Central e) (h : Admissible e f) :
    UniformVertex s f := (z.uniform_edge he h).uniform_vertex he

end Onsiteability
