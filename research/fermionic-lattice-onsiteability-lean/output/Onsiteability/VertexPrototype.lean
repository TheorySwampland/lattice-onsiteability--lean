import Onsiteability.PieceTransfer

/-!
# One four-label vertex rule for the entire family

On each target use the translated operator itself. The proof compares
only the vertex algebras, with different complements allowed.
-/

noncomputable section
namespace Onsiteability.Face

abbrev VertexRule (B : Type) := B → Quad B → U × Bit

def vertexNet (c : Cell) (D n b r j m : ℕ) (B : Type) {N : ℕ} (i : Grid N) :=
  atVertex (balanced c D B) n (edgeLoss b (radius r j m)) i

variable {G B : Type} [Group G] [Group B] {e : Extension G B} {s : Section e}
  {f : Family G} {M N D j r k m n b a : ℕ} {pn : 0 < n}
  {v R : Site → G →* U} {X : G → U}
variable {S : Mesh s f D j r k m pn v R X M} {q : Site → G →* U} {C : EdgeRule B}

omit [Group B] in
def applyRule (W : Grid N → U) (V : VertexRule B) (g : B) (z : Grid N → B) (i : Grid N) :=
  act (W i) (V g (around i z)).1

omit [Group B] in
def applyDegree (V : VertexRule B) (g : B) (z : Grid N → B) (i : Grid N) :=
  (V g (around i z)).2

namespace Setup
variable (H : Setup S q b C M) (L : Setup S q b C N)

def rule : VertexRule B := readFour (vertexNet f.cell D n b r j m B) H.residue S.start

include L in
theorem disjoint :
    ∀ i ∈ (Finset.univ : Finset (Grid N)), ∀ k ∈ Finset.univ, i ≠ k →
      Disjoint (vertexNet f.cell D n b r j m B i) (vertexNet f.cell D n b r j m B k) :=
  vertex_disjoint (balanced_geo _ _ _).separated pn L.mesh.positive _

theorem local_residue (wide : gridWidth r k j ≤ b) (size : vertexSize b r j m ≤ n)
    (g : B) (z : Grid N → B) :
    LocalEven ((Finset.univ : Finset (Grid N)).sup (vertexNet f.cell D n b r j m B))
      (L.residue g z) := by
  obtain ⟨_,_,_,_,_,_,h⟩ := L.equations wide size
  unfold vertexNet
  rw [vertex_whole]
  exact (h g z).1

theorem source_piece (wide : gridWidth r k j ≤ b) (size : vertexSize b r j m ≤ n)
    (g : B) (x : Quad B) :
    let K := vertexNet f.cell D n b r j m B (N := M)
    Piece (K S.start) (Piece.outside K Finset.univ S.start) (H.residue g (paint S.start x))
      (H.rule g x).1 (H.rule g x).2 :=
  ((H.factor wide size g (paint S.start x)).1 S.start (Finset.mem_univ _)).1

theorem applied_piece (hq : RegularCopy e q) (wide : gridWidth r k j ≤ b)
    (size : vertexSize b r j m ≤ n) (g : B) (z : Grid N → B) (i : Grid N) :
    let K := vertexNet f.cell D n b r j m B (N := N)
    Piece (K i) (Piece.outside K Finset.univ i) (L.residue g z)
      (applyRule L.W H.rule g z i) (applyDegree H.rule g z i) := by
  let x := around i z
  have e : around i (paint i x) = around i z := around_paint (by have := L.mesh.large; omega) i x
  have t := L.mesh.data.reduced_vertex L.mesh.eqs L.pad L.open_gates L.mesh.positive size e g
  have a := H.moved_vertex L hq size i g x
  obtain ⟨_,_,_,_,_,_,l⟩ := L.equations wide size
  refine (H.source_piece wide size g x).transfer
    (Piece.disjoint H.disjoint (Finset.mem_univ _)) ?_
    (L.corner_index (vertex_lengths size).2.2.1 i) (fun X hX ↦ (a X hX).trans (t X hX))
    ((l g z).2.2 i) (Piece.disjoint L.disjoint (Finset.mem_univ _)) ?_
  · rw [Piece.split (Finset.mem_univ _)]
    exact H.local_residue wide size g _
  · rw [Piece.split (Finset.mem_univ _)]
    exact L.local_residue wide size g _

theorem applied_product (hq : RegularCopy e q) (wide : gridWidth r k j ≤ b)
    (size : vertexSize b r j m ≤ n) (g : B) (z : Grid N → B) :
    (∏ i, applyDegree H.rule g z i) = 1 ∧
      ∃! a : Phase, L.residue g z = phase a * across (applyRule L.W H.rule g z) :=
  Piece.product L.disjoint (L.local_residue wide size g z)
    (x := applyRule L.W H.rule g z) (a := applyDegree H.rule g z)
    (fun i _ ↦ H.applied_piece L hq wide size g z i)

end Setup
end Onsiteability.Face
