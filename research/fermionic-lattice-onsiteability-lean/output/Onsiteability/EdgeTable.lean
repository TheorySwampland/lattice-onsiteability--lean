import Onsiteability.OpenGates

/-!
# Uniform straight-edge implementations derived from the original disk data

The gate bound and endpoint loss precede the face size and number of
faces. The existence assertion for the circuit still allows local
choices at different edges and different ambient volumes.
-/

noncomputable section
namespace Onsiteability
open Face Tangent

variable {G B : Type} [Group G] [Group B] {e : Extension G B} {s : Section e} {f : Family G}

def EdgeTable (s : Section e) (f : Family G) : Prop :=
  ∃ D j r k m J : ℕ, 0 < D ∧ ∀ b ≥ gridWidth r k j,
    ∀ n ≥ max J (edgeSize r b (radius r j m)), ∀ pn : 0 < n, f.cell.q ∣ 2*n →
    ∃ (v R : Site → G →* U) (X : G → U) (a : ℕ), ∀ N ≥ a, 3 ≤ N →
      ∃ (W : Grid N → U) (v' R' : Site → G →* U) (A T : G →* U) (P : Grid N → G →* U)
        (E : Side → Grid N → B → B → Circuit),
        Tiling f.cell (Carrier.device D) n W ∧
        TileData e f D j r k pn v' R' (Face.copy W X) ∧ KernelLaw e (Face.copy W X) ∧
        (∀ i, ∀ y ∈ square n, v' (placeAt n i y) = (MulAut.conj (W i)).toMonoidHom.comp (v y) ∧
          R' (placeAt n i y) = (MulAut.conj (W i)).toMonoidHom.comp (R y)) ∧
        GridEquations s f n D j r k m (Face.copy W X) v' R' A T P ∧
        OpenGates s f.cell D n b (radius r j m) A T (Face.copy W X) P E

variable [Finite B]

theorem GridTable.edge_table (h : GridTable s f) : EdgeTable s f := by
  obtain ⟨D,j,r,k,m,J,d,t⟩ := h
  refine ⟨D,j,r,k,m,J,d,fun b hb n hn pn q ↦ ?_⟩
  obtain ⟨a,u⟩ := max_le_iff.mp hn
  obtain ⟨v,R,X,l,H⟩ := t n a pn q
  refine ⟨v,R,X,l,fun N hN p ↦ ?_⟩
  obtain ⟨W,v',R',A,T,P,c,y,o,eq,g⟩ := H N hN (by omega)
  obtain ⟨E,hE⟩ := y.open_gates g p hb u
  exact ⟨W,v',R',A,T,P,E,c,y,o,eq,g,hE⟩

theorem Admissible.edge_table (h : Admissible e f) (he : Central e)
    (input : ∃ r : ℕ, ∀ D : Disk, D.Large r → ∃ a : Restriction B,
      a.Agrees D r f s ∧ After.Initial a D r f s) : EdgeTable s f :=
  ((h.face_table he input).tiled_table h).grid_table s |>.edge_table

theorem Vanishing.edge_table (z : Vanishing s f) (he : Central e) (h : Admissible e f) :
    EdgeTable s f := (z.grid_table he h).edge_table

end Onsiteability
