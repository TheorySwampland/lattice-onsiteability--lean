import Onsiteability.WordSchedule

/-!
# One coherent circuit through the last block correction

Each of its four parts works on every sector of the same readout.
The depth and diameter bound is independent of the coarse torus size.
-/

noncomputable section
namespace Onsiteability.Face
open Density.Texture Texture SignWord

variable {G B : Type} [Group G] [Group B] {e : Extension G B} {s : Section e}
  {f : Family G} {M N D j r k m n b a : ℕ} {pn : 0 < n}
  {v R : Site → G →* U} {X : G → U}
variable {S : Mesh s f D j r k m pn v R X M} {q : Site → G →* U} {C : EdgeRule B}
variable {d : ℕ} [NeZero N] {V : VertexRule B} {α : VertexPhase B}
  {L : Setup S q b C (d*N)}
variable [NeZero d] {u t : Bits B}
variable {I : Type} [Fintype I] {net : Site → Region} {l : ℕ}
  {P : Readout B I net (2*n*(d*N)) (2*n) (d*N) l}

def totalCost (n l a d : ℕ) := 4 * cost n l (reach a d)

namespace Setup.Uses
variable (h : L.Uses V α) (hq : RegularCopy e q)
  (size : vertexSize b r j m ≤ n) (e' : Erases V d u t)
  (read : Reader (balanced f.cell D B) P) (y : Bounds a u t)
  (color : colorsPeriod n l (reach a d) ∣ 2*n*(d*N))
include h hq size e' read y color

theorem last_schedule :
    Executes P (cost n l (reach a d))
      (fun j ↦ L.explicitLast V u t (onGrid (d*N) (P.label j))) := by
  let _ : NeZero (d*N) := ⟨Nat.ne_of_gt (Nat.mul_pos (NeZero.pos d) (NeZero.pos N))⟩
  let K := zones f.cell D n b r j m d B (N := N)
  let F := fun i j ↦ blockGate s q n d L.W V u t (onGrid (d*N) (P.label j)) i
  have p (i j) (e : i ≠ j) : Disjoint (K i) (K j) := zone_disjoint pn (NeZero.pos d) i j e
  have k (i j) : LocalEven (K i) (F i j) := (h.block_unit hq size e' _ _ _).1
  have pos := L.mesh.positive
  refine read.schedule (by positivity) color (cell_sep pn) p (fun i ↦ zones_cell (d := d) (l := l) (a := a) size i)
    F k ?_
  intro i j k v
  have m : ReadsAt a i (onGrid (d*N) (P.label j)) (onGrid (d*N) (P.label k)) := by
    unfold ReadsAt
    rw [extended_onGrid (P.periodic j),extended_onGrid (P.periodic k)]
    exact v.shrink
  exact m.block s q n L.W V y

theorem assembly (p : 2 ≤ N) :
    Executes P (totalCost n l a d)
      (fun j ↦ L.explicitControl V u t (onGrid (d*N) (P.label j))) := by
  let k := cost n l (reach a d)
  let z := fun i ↦ onGrid (d*N) (P.label i)
  have first := L.first_schedule read (reach_pos a) color
  have second := L.second_schedule read (reach_pos a) color size
  have pair := read.pair_schedule pn y p color
  have last := h.last_schedule hq size e' read y color
  have c (i) : Commute (L.secondGate (z i)).val (P.P i) :=
    read.2 _ _ (L.open_gates.physical pn (vertex_lengths size).2.1 L.mesh.positive _).2.localEven
  have m (i) : Commute (adjust n d u t (z i)).val (P.P i) := by
    let _ : NeZero (d*N) := ⟨Nat.ne_of_gt (Nat.mul_pos (NeZero.pos d) (NeZero.pos N))⟩
    exact read.2 _ _ ((word_action (c := f.cell) (D := D) pn (NeZero.pos d) size
      (extendGrid (z i)) u t (N := N)).localEven.mono (zone_sub pn _ _ _ _ _ _ _ _ _))
  have r (i) : Commute (L.explicitLast V u t (z i)).val (P.P i) :=
    read.2 _ _ ((h.explicit_at hq size e' (z i)).1.mono (zone_sub pn _ _ _ _ _ _ _ _ _))
  rw [show totalCost n l a d = k+k+k+k by change 4*k = _; omega]
  exact ((first.mul second c).mul pair m).mul last r

theorem scheduled_scalar (p : 2 ≤ N) :
    ∃ D' : Circuit, ValidCircuit net (torus (2*n*(d*N))) (2*n*(d*N)) (totalCost n l a d) D' ∧
      (∀ i, OnColumn (P.P i) (value D') (L.explicitControl V u t (onGrid (d*N) (P.label i)))) ∧
      ∃! δ, ScalarLaw s L.A L.T (L.explicitControl V u t) δ := by
  obtain ⟨C,c,w⟩ := h.assembly hq size e' read y color p
  exact ⟨C,c,w,(h.explicit_law hq size e').2⟩

end Setup.Uses
end Onsiteability.Face
