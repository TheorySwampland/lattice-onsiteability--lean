import Onsiteability.BlockSite

/-! # Read the actual blocked residual operator and reference on each coarse cell -/

noncomputable section
namespace Onsiteability.Face
open Density.Texture

variable {G B : Type} [Group G] [Group B] {e : Extension G B} {s : Section e}
  {f : Family G} {M N D j r k m n b a : ℕ} {pn : 0 < n}
  {v R : Site → G →* U} {X : G → U}
variable {S : Mesh s f D j r k m pn v R X M} {q : Site → G →* U} {C : EdgeRule B}
variable {d : ℕ} [NeZero N] {V : VertexRule B} {α : VertexPhase B}
  {L : Setup S q b C (d*N)}

omit [Group B] in
def word (n d : ℕ) (x : Density.Config B) (u v : Bits B) {N : ℕ} [NeZero N] :=
  Texture.unit (Texture.X N) (Texture.Y N) (blockMode n d) (edgeValues d x u v)

omit [Group B] in
theorem word_action {c : Cell} (pn : 0 < n) (pd : 0 < d)
    (size : vertexSize b r j m ≤ n) (x : Density.Config B) (u v : Bits B) :
    BlockAction (zones c D n b r j m d B (N := N)) (word n d x u v (N := N))
      (Texture.incidence (Texture.X N) (Texture.Y N) (edgeValues d x u v)) :=
  BlockAction.word (zone_disjoint pn pd) (mode_in_zone pd size) _ _ _

theorem Setup.zone_reference (L : Setup S q b C (d*N)) (g : G) (i : Texture.Square N) :
    Cut.Normalizes (L.T g) (zones f.cell D n b r j m d B i) := by
  refine block_normalizes ?_ i
  intro l
  apply le_antisymm (Cut.image_le (L.stationary _ l g))
  apply Cut.le_image
  rw [← map_inv]
  exact L.stationary _ l g⁻¹

theorem Setup.Uses.block_action (h : L.Uses V α) (g : B) (z : Grid (d*N) → B) :
    BlockAction (zones f.cell D n b r j m d B (N := N)) (L.residue g z)
      (fun i ↦ (degreeSum d (applyDegree V g z) i).toAdd) := by
  let K := vertexNet f.cell D n b r j m B (N := d*N)
  have p (i l) (e : i ≠ l) : Disjoint (K i) (K l) :=
    L.disjoint i (Finset.mem_univ _) l (Finset.mem_univ _) e
  obtain ⟨_,_,_,_,_,_,a⟩ := h.1
  have r (i) : EndDegree (K i) (L.residue g z) (applyDegree V g z i) :=
    ((h.2.2 g z).1 i).degree (Piece.disjoint L.disjoint (Finset.mem_univ _))
  refine ⟨?_,block_normalizes (t := K) (a g z).2.2,fun i ↦ block_degree p r i⟩
  unfold zones vertexNet
  rw [block_union,vertex_whole]
  exact (a g z).1

theorem Setup.Uses.edge_action (h : L.Uses V α)
    {u v : B → Bits B} {c : B → B → Bits B}
    (t : Density.Degree.BlockLift d (inputBits V) u v c)
    {x : Density.Config B} (p : Density.Periodic (d*N) x) (g : B) :
    BlockAction (zones f.cell D n b r j m d B (N := N)) (L.residue g (g • onGrid (d*N) x))
      (Texture.incidence (Texture.X N) (Texture.Y N) (edgeValues d x (u g) (v g))) := by
  have l := h.block_action g (g • onGrid (d*N) x)
  rwa [funext (edge_boundary t p g)] at l

theorem Setup.Uses.decompose_degrees (h : L.Uses V α)
    {u v : B → Bits B} {c : B → B → Bits B}
    (t : Density.Degree.BlockLift d (inputBits V) u v c)
    (pd : 0 < d) (size : vertexSize b r j m ≤ n)
    {x : Density.Config B} (p : Density.Periodic (d*N) x) (g : B) :
    BlockAction (zones f.cell D n b r j m d B (N := N))
      (L.residue g (g • onGrid (d*N) x) * (word n d x (u g) (v g) (N := N))⁻¹) 0 :=
  (h.edge_action t p g).paired (word_action pn pd size x (u g) (v g))

end Onsiteability.Face
