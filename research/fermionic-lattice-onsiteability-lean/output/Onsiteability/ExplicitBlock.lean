import Onsiteability.ZonePiece

/-!
# A phase-coherent formula for the final block gate

Use only the two local incidences, the ordered small vertex factors
and a reference action on a single specified site. No phase chosen
from a whole target torus occurs in the formula.
-/

noncomputable section
namespace Onsiteability

open scoped Classical in
theorem Carries.outside {ι : Type} [Fintype ι] {K : ι → Region} {u : U}
    (h : ∀ i, Carries u (K i) (K i)) (i : ι) :
    Carries u (Piece.outside K Finset.univ i) (Piece.outside K Finset.univ i) :=
  Carries.family fun j _ ↦ h j

namespace Face
open Density.Texture

variable {G B : Type} [Group G] [Group B] {e : Extension G B} {s : Section e}
  {f : Family G} {M N D j r k m n b a : ℕ} {pn : 0 < n}
  {v R : Site → G →* U} {X : G → U}
variable {S : Mesh s f D j r k m pn v R X M} {q : Site → G →* U} {C : EdgeRule B}
variable {d : ℕ} [NeZero N] {V : VertexRule B} {α : VertexPhase B}
  {L : Setup S q b C (d*N)}
variable [NeZero d] {u t : Bits B}

def blockUnit (s : Section e) (q : Site → G →* U) (n d : ℕ) [NeZero d]
    (W : Grid (d*N) → U) (V : VertexRule B) (u t : Bits B)
    (g : B) (z : Grid (d*N) → B) (i : Texture.Square N) :=
  (modeAt n d u t z i)⁻¹ * gathered d W V g z i *
    act (q (blockSite n d i) (lift s g)) (modeAt n d u t (g⁻¹ • z) i)

def blockGate (s : Section e) (q : Site → G →* U) (n d : ℕ) [NeZero d]
    (W : Grid (d*N) → U) (V : VertexRule B) (u t : Bits B)
    (z : Grid (d*N) → B) (i : Texture.Square N) :=
  blockUnit s q n d W V u t (blockLetter d i z) z i

namespace Setup.Uses
variable (h : L.Uses V α) (hq : RegularCopy e q)
  (size : vertexSize b r j m ≤ n) (e' : Erases V d u t)
include h hq size e'

theorem block_unit_piece (g : B) (z : Grid (d*N) → B) (i : Texture.Square N) :
    let K := zones f.cell D n b r j m d B (N := N)
    Piece (K i) (Piece.outside K Finset.univ i) (L.afterEdges u t g z)
      (blockUnit s q n d L.W V u t g z i) 1 := by
  let K := zones f.cell D n b r j m d B (N := N)
  have p (i j) (ne : i ≠ j) : Disjoint (K i) (K j) := zone_disjoint pn (NeZero.pos d) i j ne
  have r := Piece.disjoint (fun i _ j _ ↦ p i j) (Finset.mem_univ i)
  have m (y : Grid (d*N) → B) := adjust_piece (d := d) (c := f.cell) (D := D) pn size u t y i
  have a := ((m z).inv r).mul (h.gathered_piece g z i) r
  have k := L.zone_reference (lift s g)
  have f := (m (g⁻¹ • z)).transport (Cut.preserves_even (L.pad.ref.1 (lift s g)).2)
    (k i).carries (Carries.outside (K := K) (fun j ↦ (k j).carries) i)
  have y := a.mul f r
  rw [← L.after_edges,L.rotate_mode hq] at y
  have b := (y.degree r).unique ((h.after_even size e' g z).degree i)
  rw [b] at y
  exact y

theorem block_unit (g : B) (z : Grid (d*N) → B) (i : Texture.Square N) :
    let K := zones f.cell D n b r j m d B i
    let F := blockUnit s q n d L.W V u t g z i
    LocalEven K F ∧ Cut.AgreesOn (L.afterEdges u t g z) F K := by
  let K := zones f.cell D n b r j m d B (N := N)
  have p (i j) (ne : i ≠ j) : Disjoint (K i) (K j) := zone_disjoint pn (NeZero.pos d) i j ne
  have r := Piece.disjoint (fun i _ j _ ↦ p i j) (Finset.mem_univ i)
  have w := h.block_unit_piece hq size e' g z i
  refine ⟨w.1.isEven,?_⟩
  have f := w.corrected r (by rw [Piece.split (Finset.mem_univ _)]; exact (h.after_even size e' g z).localEven)
  rwa [parityPower_one,mul_one] at f

end Setup.Uses
end Face
end Onsiteability
