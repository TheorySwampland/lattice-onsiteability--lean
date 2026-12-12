import Onsiteability.BlockExtraction

/-! # Exact change of the output residue by a second controlled unitary -/

noncomputable section
namespace Onsiteability
open Density.Texture

theorem BlockAction.remove {ι : Type} [Fintype ι] {K : ι → Region}
    {u w z r : U} {a b c : ι → F₂} (h : BlockAction K u a)
    (left : BlockAction K w b) (right : BlockAction K z c)
    (p : IsEven r.val) (n : ∀ i, Cut.Normalizes r (K i))
    (e : ∀ i, a i = b i - c i) : BlockAction K (w⁻¹*u*act r z) 0 := by
  have t := (left.inv.mul h).mul (right.conjugated p n)
  have k : b+a+c = 0 := by
    funext i
    simp only [Pi.add_apply,Pi.zero_apply,e,← add_sub_assoc,bit_plus,zero_sub,neg_add_cancel]
  rwa [k] at t

namespace Face

variable {G B : Type} [Group G] [Group B] {e : Extension G B} {s : Section e}
  {f : Family G} {M N D j r k m n b a : ℕ} {pn : 0 < n}
  {v R : Site → G →* U} {X : G → U}
variable {S : Mesh s f D j r k m pn v R X M} {q : Site → G →* U} {C : EdgeRule B}
variable {d : ℕ} [NeZero N] {V : VertexRule B} {α : VertexPhase B}
  {L : Setup S q b C (d*N)}
variable [NeZero d] {u t : Bits B}

theorem output_append {Y : Type} [MulAction B Y] (s : Section e) (A T : G →* U)
    (J F : Y → U) (g : B) (z : Y) :
    output s A T (fun y ↦ J y * F y) g z = (F z)⁻¹ * output s A T J g z *
      act (T (lift s g)) (F (g⁻¹ • z)) := by
  simp only [output,residue,proj_lift,smul_inv_smul,act]
  group

def Erases (V : VertexRule B) (d : ℕ) (u t : Bits B) : Prop :=
  ∀ g, Density.square (Density.move Density.ex) (Density.move Density.ey) d (inputBits V g) =
    Density.d₀ Density.pull (Density.div (Density.move Density.ex ^ d)
      (Density.move Density.ey ^ d) u t) g

omit [Group B] in
def adjust (n d : ℕ) [NeZero d] (u t : Bits B) (z : Grid (d*N) → B) :=
  letI : NeZero (d*N) := ⟨Nat.ne_of_gt (Nat.mul_pos (NeZero.pos d) (NeZero.pos N))⟩
  word n d (extendGrid z) u t (N := N)

theorem zone_sub (pn : 0 < n) (c : Cell) (D b r j m : ℕ) (B : Type)
    (d N : ℕ) [NeZero d] [NeZero N] :
    Finset.univ.sup (zones c D n b r j m d B (N := N)) ≤
      (torus (2*n*(d*N))).sup (balanced c D B) := by
  unfold zones vertexNet
  rw [block_union,vertex_whole]
  exact Finset.sup_mono (vertices_sub pn (Nat.mul_pos (NeZero.pos d) (NeZero.pos N)) _)

namespace Setup
variable (L : Setup S q b C (d*N))

def throughEdges (u t : Bits B) (z : Grid (d*N) → B) :=
  combined s L.mesh.Y L.mesh.P L.gates z * adjust n d u t z

def afterEdges (u t : Bits B) := output s L.A L.T (L.throughEdges u t)

theorem after_edges (g : B) (z : Grid (d*N) → B) :
    L.afterEdges u t g z =
    (adjust n d u t z)⁻¹ * L.residue g z * act (L.T (lift s g)) (adjust n d u t (g⁻¹ • z)) :=
  output_append s L.A L.T (combined s L.mesh.Y L.mesh.P L.gates) (adjust n d u t) g z

namespace Uses
variable {L : Setup S q b C (d*N)} (h : L.Uses V α) (size : vertexSize b r j m ≤ n)
include h size

theorem through_local (u t : Bits B) (z : Grid (d*N) → B) :
    LocalEven ((torus (2*n*(d*N))).sup (balanced f.cell D B)) (L.throughEdges u t z) := by
  obtain ⟨_,p,_⟩ := h.1
  let _ : NeZero (d*N) := ⟨Nat.ne_of_gt (Nat.mul_pos (NeZero.pos d) (NeZero.pos N))⟩
  exact (p z).localEven.mul ((word_action (c := f.cell) (D := D) pn (NeZero.pos d)
    size (extendGrid z) u t (N := N)).localEven.mono (zone_sub pn f.cell D b r j m B d N))

theorem after_even (e : Erases V d u t) (g : B) (z : Grid (d*N) → B) :
    BlockAction (zones f.cell D n b r j m d B (N := N)) (L.afterEdges u t g z) 0 := by
  let _ : NeZero (d*N) := ⟨Nat.ne_of_gt (Nat.mul_pos (NeZero.pos d) (NeZero.pos N))⟩
  have p := extendGrid_periodic (g⁻¹ • z)
  have y (l : Grid (d*N) → B) := word_action (c := f.cell) (D := D)
    pn (NeZero.pos d) size (extendGrid l) u t (N := N)
  rw [after_edges]
  refine (h.block_action g z).remove (y z) (y _) (L.pad.ref.1 _).2 (L.zone_reference _) ?_
  intro i
  have a := removable_boundary u t g (e g) p i
  rw [onGrid_extended,smul_inv_smul,← extendGrid_smul,smul_inv_smul] at a
  exact a

end Uses
end Setup
end Face
end Onsiteability
