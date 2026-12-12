import Onsiteability.PieceProduct

/-!
# Equation (11) with the parity correction and a single global phase

For each actual vertex take the component defined by its restricted
action on the whole local matrix algebra.
-/

noncomputable section
namespace Onsiteability.Face
open Tangent

variable {a N n : ℕ} {t : Site → Region} {u : U}

def atVertex (t : Site → Region) (n a : ℕ) {N : ℕ} (i : Grid N) := (corner n a i).sup t

theorem vertex_disjoint (g : Separated t) (pn : 0 < n) (p : 0 < N) (a : ℕ) :
    ∀ i ∈ (Finset.univ : Finset (Grid N)), ∀ j ∈ Finset.univ, i ≠ j →
      Disjoint (atVertex t n a i) (atVertex t n a j) :=
  fun _ _ _ _ h ↦ Prod.disjoint_iff.mpr (g.on_sets (corner_apart pn p h))

theorem vertex_whole (t : Site → Region) (n N a : ℕ) :
    (Finset.univ : Finset (Grid N)).sup (atVertex t n a) = (vertices n N a).sup t :=
  (Finset.sup_biUnion ..).symm

theorem vertex_factor (g : Separated t) (pn : 0 < n) (p : 0 < N)
    (l : LocalEven ((vertices n N a).sup t) u)
    (h : ∀ i : Grid N, Cut.Normalizes u ((corner n a i).sup t)) :
    Piece.Factors (atVertex t n a) (Finset.univ : Finset (Grid N)) u := by
  rw [← vertex_whole] at l
  exact Piece.factor (vertex_disjoint g pn p a) l (fun i _ ↦ h i)

variable {G B : Type} [Group G] [Group B] {e : Extension G B} {s : Section e}
  {D j k r m b : ℕ} {f : Family G} {v R q : Site → G →* U}
  {A T Q A' T' : G →* U} {Y : Grid N → G → U} {P : Grid N → G →* U}
  {E : Side → Grid N → B → B → Circuit}
variable {c : Cell}

theorem VertexEquations.factors (eq : VertexEquations s c D n b r j m A T A' T' Y P E)
    (pn : 0 < n) (p : 0 < N) (g : B) (z : Grid N → B) :
    Piece.Factors (atVertex (balanced c D B) n (edgeLoss b (radius r j m)))
      (Finset.univ : Finset (Grid N)) (reduced s A' T' Y P E g z) := by
  obtain ⟨_,_,_,_,_,_,l⟩ := eq
  exact vertex_factor (balanced_geo _ _ _).separated pn p (l g z).1 (l g z).2.2

theorem VertexEquations.product (eq : VertexEquations s c D n b r j m A T A' T' Y P E)
    (pn : 0 < n) (p : 0 < N) (g : B) (z : Grid N → B) :
    let X := reduced s A' T' Y P E g z
    let K := atVertex (balanced c D B) n (edgeLoss b (radius r j m)) (N := N)
    let V := fun i ↦ Piece.unitary (K i) X
    let ε := fun i ↦ Piece.degreeAt (K i) X
    (∀ i, LocalDegree (K i) (V i) (ε i) ∧ EndDegree (K i) X (ε i) ∧
      Cut.AgreesOn X (V i * parityPower (regionParity (K i)) (ε i)) (K i)) ∧
    (∏ i, ε i) = 1 ∧ ∃! a : Phase, X = phase a * across V := by
  have h := eq.factors pn p g z
  exact ⟨fun i ↦ ⟨(h.1 i (Finset.mem_univ i)).1.1,(h.1 i (Finset.mem_univ i)).2⟩,h.2⟩

end Onsiteability.Face
