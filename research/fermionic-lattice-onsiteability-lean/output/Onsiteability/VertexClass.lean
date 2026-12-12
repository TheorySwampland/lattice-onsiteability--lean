import Onsiteability.VertexDescent

/-!
# A degree-three class computed from the compatible disk test

The lifts are extracted for exactly the rule used by the installed
vertex operators on every sufficiently large torus.
-/

noncomputable section
namespace Onsiteability
open Face

variable {G B : Type} [Group G] [Group B] [Finite B] {e : Extension G B}
  {s : Section e} {f : Family G}

def VertexDescent (s : Section e) (f : Family G) : Prop :=
  ∃ q, RegularCopy e q ∧
  ∃ D j r k m J : ℕ, 0 < D ∧ ∀ b ≥ gridWidth r k j,
    ∀ n ≥ max J (vertexSize b r j m), ∀ pn : 0 < n, f.cell.q ∣ 2*n →
    ∃ (v R : Site → G →* U) (X : G → U) (a : ℕ)
      (S : Mesh s f D j r k m pn v R X a) (C : EdgeRule B) (H : Setup S q b C a)
      (α : VertexPhase B), H.Law α ∧ Face.Descent H.rule ∧ ∀ N ≥ a, ∃ L : Setup S q b C N, L.Uses H.rule α

theorem UniformVertex.descent (h : UniformVertex s f) : VertexDescent s f := by
  obtain ⟨q,hq,D,j,r,k,m,J,d,t⟩ := h
  refine ⟨q,hq,D,j,r,k,m,J,d,fun b hb n hn pn sub ↦ ?_⟩
  obtain ⟨v,R,X,a,S,C,H,α,l,y⟩ := t b hb n hn pn sub
  exact ⟨v,R,X,a,S,C,H,α,l,vertex_descent (H.degree_laws l y),y⟩

variable [Finite G]

theorem Admissible.vertex_descent (h : Admissible e f) (he : Central e)
    (input : ∃ r : ℕ, ∀ D : Disk, D.Large r → ∃ a : Restriction B,
      a.Agrees D r f s ∧ After.Initial a D r f s) : VertexDescent s f :=
  (h.uniform_vertex he input).descent

theorem Vanishing.vertex_descent (z : Vanishing s f) (he : Central e) (h : Admissible e f) :
    VertexDescent s f := (z.uniform_vertex he h).descent

end Onsiteability
