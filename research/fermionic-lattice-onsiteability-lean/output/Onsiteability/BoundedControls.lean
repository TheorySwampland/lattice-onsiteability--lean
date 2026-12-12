import Onsiteability.LayerShape

/-! # The retained layers of the actual four controls have bounded physical support -/

noncomputable section
namespace Onsiteability.Face.Reset
open Density Interaction Density.Texture
open Onsiteability.Texture

variable {G B : Type} [Group G] [Group B] {e : Extension G B} {s : Section e}
  {f : Family G} {M N D j r k m n b a : ℕ} {pn : 0 < n}
  {v R : Site → G →* U} {X : G → U}
variable {S : Mesh s f D j r k m pn v R X M} {q : Site → G →* U} {C : EdgeRule B}
variable {d : ℕ} [NeZero d] {V : VertexRule B} {α : VertexPhase B} {u t : Bits B}
variable {L : Setup S q b C (d*N)} [NeZero N] {z : Grid (d*N) → B}

def first (L : Setup S q b C (d*N)) (z : Grid (d*N) → B) :=
  pick s L.mesh.Y L.mesh.P z

def opened (L : Setup S q b C (d*N)) (z : Grid (d*N) → B) (i : Bond (d*N)) :=
  value (select L.gates z i)

def last (L : Setup S q b C (d*N)) (V : VertexRule B) (u t : Bits B) (z : Grid (d*N) → B) :=
  blockGate s q n d L.W V u t z

omit [NeZero d] in
theorem first_bound (L : Setup S q b C (d*N)) (z : Grid (d*N) → B) :
    BoundedLayer (balanced f.cell D B) (2*n*d) (blockEquiv d N) (first L z) := by
  refine BoundedLayer.of_support (t := fun i ↦ (tile n i).sup (enlarged f.cell D))
    (fun i ↦ L.mesh.choice_on z i) (fun k l h ↦
      Prod.disjoint_iff.mpr ((geo _ _).separated.on_sets (tiled_apart pn h))) (fun k ↦ ?_)
  exact (Finset.sup_mono ((tile_window n k).trans (fine_window n k))).trans
    (Finset.sup_mono_fun fun _ _ ↦ le_sup_left)

omit [NeZero d] in
theorem open_bound (L : Setup S q b C (d*N)) (size : vertexSize b r j m ≤ n) (z : Grid (d*N) → B) :
    BoundedLayer (balanced f.cell D B) (2*n*d) (atBond d N) (opened L z) := by
  let E := arena n b (edgeMargin b (radius r j m)) (N := d*N)
  have l := vertex_lengths size
  refine BoundedLayer.of_support (t := fun i ↦ (E i).sup (balanced f.cell D B))
    (fun i ↦ (L.open_gates i.1 i.2 (z i.2) (z (i.1.next i.2))).2.1.local_value)
    (fun k o e ↦ Prod.disjoint_iff.mpr ((balanced_geo _ _ _).separated.on_sets
      (arena_disjoint pn (Nat.le_add_right ..) l.2.1 e))) (fun i ↦ ?_)
  exact Finset.sup_mono ((arena_window l.1 _ i).trans (fine_window n i.2))

theorem last_bound (h : L.Uses V α) (hq : RegularCopy e q)
    (size : vertexSize b r j m ≤ n) (erase : Erases V d u t) (z : Grid (d*N) → B) :
    BoundedLayer (balanced f.cell D B) (2*n*d) (atBlock N) (last L V u t z) := by
  refine BoundedLayer.of_support (t := zones f.cell D n b r j m d B)
    (fun i ↦ (h.block_unit hq size erase (blockLetter d i z) z i).1)
    (zone_disjoint pn (NeZero.pos d)) (fun i ↦ ?_)
  exact (zones_window size d i).trans (Finset.sup_mono (block_window n i))

end Onsiteability.Face.Reset
