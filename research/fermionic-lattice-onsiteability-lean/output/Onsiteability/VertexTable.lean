import Onsiteability.VertexSupport

/-! # Uniform vertex support and exact twisted multiplication from the disk test -/

noncomputable section
namespace Onsiteability
open Face Tangent

variable {G B : Type} [Group G] [Group B] {e : Extension G B} {s : Section e}
  {N n D j k r m b : ℕ} {f : Family G} {v R q : Site → G →* U}
  {A T Q A' T' : G →* U} {Y : Grid N → G → U} {P : Grid N → G →* U}
  {E : Side → Grid N → B → B → Circuit}

def Face.VertexEquations (s : Section e) (c : Cell) (D n b r j m : ℕ) (A T A' T' : G →* U)
    (Y : Grid N → G → U) (P : Grid N → G →* U) (E : Side → Grid N → B → B → Circuit) : Prop :=
  let t := balanced c D B
  let a := edgeLoss b (radius r j m)
  let L := 2*n*N
  let U := reduced s A' T' Y P E
  let C := combined s Y P E
  (∀ z, ∃ X : Circuit, X.length = 4 ∧
    ValidCircuit t (strip n N b) L (gateBound b (radius r j m)) X ∧ value X = second E z) ∧
  (∀ z, Mobile t (torus L) L (j + edgeRange b (radius r j m)) (C z)) ∧
  (∀ g z, U (e.rightHom g) z = (C z)⁻¹ * A' g * C ((e.rightHom g)⁻¹ • z) * (T' g)⁻¹) ∧
  (∀ g z, U g z = (second E z)⁻¹ * initial s A T Y P g z *
    act (T' (lift s g)) (second E (g⁻¹ • z))) ∧
  (∀ g h z, U (g*h) z = U g z * act (T' (lift s g)) (U h (g⁻¹ • z))) ∧
  (∀ g z d (i : Grid N), ∀ X ∈ localAlg ((Side.middle n b a i d).sup t), conjugate (U g z) X = X) ∧
  ∀ g z, LocalEven ((vertices n N a).sup t) (U g z) ∧
    Mobile t (torus L) L (residualRange b r j m) (U g z) ∧
    ∀ i : Grid N, Cut.Normalizes (U g z) ((corner n a i).sup t)

theorem Face.GridEquations.vertex_equations
    (eq : GridEquations s f n D j r k m Y v R A T P)
    (pad : CommonPad e f.cell D (2*n*N) m q A T Q A' T')
    (H : OpenGates s f.cell D n b (radius r j m) A T Y P E)
    (pn : 0 < n) (p : 0 < N) (wide : gridWidth r k j ≤ b) (size : vertexSize b r j m ≤ n) :
    VertexEquations s f.cell D n b r j m A T A' T' Y P E := by
  have a := (Nat.le_add_right ..).trans (max_le_iff.mp size).2
  have rm := (margin_le_loss ..).trans a
  exact ⟨H.parallel pn rm,eq.combined_motion H pn p rm,eq.reduced_value pad H pn p rm,
    eq.after_edge pad E,eq.reduced_mul pad H pn p rm,eq.middle_cancel pad H pn p a,
    eq.vertex_support pad H pn p wide size⟩

def VertexTable (s : Section e) (f : Family G) : Prop :=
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
        VertexEquations s f.cell D n b r j m A T A' T' (Face.copy W X) P E

variable [Finite B]

theorem EdgeTable.vertex_table (h : EdgeTable s f) (he : Central e) : VertexTable s f := by
  obtain ⟨D,j,r,k,m,J,d,t⟩ := h
  obtain ⟨q,hq⟩ := balanced_slots s he f.cell D
  refine ⟨q,fun x ↦ ⟨(hq x).1,(hq x).2.1⟩,D,j,r,k,m,J,d,fun b hb n hn pn sub ↦ ?_⟩
  obtain ⟨u,l⟩ := max_le_iff.mp hn
  obtain ⟨v,R,X,a,y⟩ := t b hb n (max_le u (max_le_iff.mp l).1) pn sub
  refine ⟨v,R,X,a,fun N hN p ↦ ?_⟩
  obtain ⟨W,V,S,A,T,P,E,w,o,i,z,g,t'⟩ := y N hN p
  obtain ⟨Q,A',T',pad⟩ := g.pad (fun x ↦ (hq x).1)
  exact ⟨W,V,S,A,T,P,E,Q,A',T',w,o,i,z,g,t',pad,
    g.vertex_equations pad t' pn (by omega) hb l⟩

theorem Admissible.vertex_table (h : Admissible e f) (he : Central e)
    (input : ∃ r : ℕ, ∀ D : Disk, D.Large r → ∃ a : Restriction B,
      a.Agrees D r f s ∧ After.Initial a D r f s) : VertexTable s f :=
  (h.edge_table he input).vertex_table he

theorem Vanishing.vertex_table (z : Vanishing s f) (he : Central e) (h : Admissible e f) :
    VertexTable s f := (z.edge_table he h).vertex_table he

end Onsiteability
