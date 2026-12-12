import Onsiteability.VertexLaw

/-!
# Equations (11) and (12) on the witness obtained from the initial disk test

The factors are computed by Piece.read. All the original face and
edge information, including the initial error identity, is retained.
-/

noncomputable section
namespace Onsiteability
open Face Tangent

variable {G B : Type} [Group G] [Group B] {e : Extension G B} {s : Section e} {f : Family G}

def GradedTable (s : Section e) (f : Family G) : Prop :=
  ∃ (q : Site → G →* U), (∀ x, Onsite e (RegularNet.slot B 2 x) (q x) ∧
    Reference e (RegularNet.slot B 2 x) (q x)) ∧
  ∃ D j r k m J : ℕ, 0 < D ∧ ∀ b ≥ gridWidth r k j,
    ∀ n ≥ max J (vertexSize b r j m), ∀ pn : 0 < n, f.cell.q ∣ 2*n →
    ∃ (v R : Site → G →* U) (X : G → U) (a : ℕ), ∀ N ≥ a, 3 ≤ N →
      ∃ (W : Grid N → U) (v' R' : Site → G →* U) (A T : G →* U) (P : Grid N → G →* U)
        (E : Side → Grid N → B → B → Circuit) (Q A' T' : G →* U),
        Tiling f.cell (Carrier.device D) n W ∧
        TileData e f D j r k pn v' R' (Face.copy W X) ∧ KernelLaw e (Face.copy W X) ∧
        (∀ i, ∀ y ∈ square n, v' (placeAt n i y) = (MulAut.conj (W i)).toMonoidHom.comp (v y) ∧
          R' (placeAt n i y) = (MulAut.conj (W i)).toMonoidHom.comp (R y)) ∧
        GridEquations s f n D j r k m (Face.copy W X) v' R' A T P ∧
        OpenGates s f.cell D n b (radius r j m) A T (Face.copy W X) P E ∧
        CommonPad e f.cell D (2*n*N) m q A T Q A' T' ∧
        VertexEquations s f.cell D n b r j m A T A' T' (Face.copy W X) P E ∧
        VertexLaw s (atVertex (balanced f.cell D B) n (edgeLoss b (radius r j m))) T'
          (reduced s A' T' (Face.copy W X) P E)

theorem VertexTable.graded_table (h : VertexTable s f) : GradedTable s f := by
  obtain ⟨q,hq,D,j,r,k,m,J,d,t⟩ := h
  refine ⟨q,hq,D,j,r,k,m,J,d,fun b hb n hn pn sub ↦ ?_⟩
  obtain ⟨v,R,X,a,y⟩ := t b hb n hn pn sub
  refine ⟨v,R,X,a,fun N hN p ↦ ?_⟩
  obtain ⟨W,V,S,A,T,P,E,Q,A',T',w,o,i,z,g,t',pad,b'⟩ := y N hN p
  exact ⟨W,V,S,A,T,P,E,Q,A',T',w,o,i,z,g,t',pad,b',b'.law pad pn (by omega)⟩

variable [Finite B]

theorem Admissible.graded_table (h : Admissible e f) (he : Central e)
    (input : ∃ r : ℕ, ∀ D : Disk, D.Large r → ∃ a : Restriction B,
      a.Agrees D r f s ∧ After.Initial a D r f s) : GradedTable s f :=
  (h.vertex_table he input).graded_table

theorem Vanishing.graded_table (z : Vanishing s f) (he : Central e) (h : Admissible e f) :
    GradedTable s f := (z.vertex_table he h).graded_table

end Onsiteability
