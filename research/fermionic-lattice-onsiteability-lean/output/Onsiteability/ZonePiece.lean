import Onsiteability.WordPiece

/-!
# Local components of the actual residue and of the parity-correcting control

Both decompositions use the same partition by physical coarse cells.
-/

noncomputable section
namespace Onsiteability.Face
open Density.Texture

variable {G B : Type} [Group G] [Group B] {e : Extension G B} {s : Section e}
  {f : Family G} {M N D j r k m n b a : ℕ} {pn : 0 < n}
  {v R : Site → G →* U} {X : G → U}
variable {S : Mesh s f D j r k m pn v R X M} {q : Site → G →* U} {C : EdgeRule B}
variable {d : ℕ} [NeZero N] {V : VertexRule B} {α : VertexPhase B}
  {L : Setup S q b C (d*N)}
variable [NeZero d] {u t : Bits B}

def gathered (d : ℕ) (W : Grid (d*N) → U) (V : VertexRule B) (g : B)
    (z : Grid (d*N) → B) (i : Texture.Square N) :=
  Parallel.over Finset.univ fun l : Grid d ↦ applyRule W V g z (blockEquiv d N (i,l))

omit [Group B] in
def incidenceAt (d : ℕ) [NeZero d] (u t : Bits B) (z : Grid (d*N) → B) :=
  letI : NeZero (d*N) := ⟨Nat.ne_of_gt (Nat.mul_pos (NeZero.pos d) (NeZero.pos N))⟩
  Texture.incidence (Texture.X N) (Texture.Y N) (edgeValues d (extendGrid z) u t)

omit [Group B] in
def modeAt (n d : ℕ) [NeZero d] (u t : Bits B) (z : Grid (d*N) → B) (i : Texture.Square N) :=
  parityPower (majorana (blockMode n d i)) (Multiplicative.ofAdd (incidenceAt d u t z i))

omit [NeZero d] in
theorem Setup.Uses.gathered_piece (h : L.Uses V α) (g : B) (z : Grid (d*N) → B)
    (i : Texture.Square N) :
    let K := zones f.cell D n b r j m d B (N := N)
    Piece (K i) (Piece.outside K Finset.univ i) (L.residue g z) (gathered d L.W V g z i)
      (degreeSum d (applyDegree V g z) i) := by
  let R := vertexNet f.cell D n b r j m B (N := d*N)
  refine Piece.group (blockEquiv d N) i (t := R) (x := applyRule L.W V g z)
    (a := applyDegree V g z) (fun i j ↦ L.disjoint i (Finset.mem_univ _) j (Finset.mem_univ _))
    (fun j ↦ ((h.2.2 g z).1 j).1) (fun l ↦ block_mono R i l) ?_ (h.2.2 g z).2.2.exists
  intro j l e
  exact (block_mono R j l).trans (Texture.outside_le _ e)

omit [Group B] in
theorem adjust_piece {c : Cell} (pn : 0 < n) (size : vertexSize b r j m ≤ n)
    (u t : Bits B) (z : Grid (d*N) → B) (i : Texture.Square N) :
    let K := zones c D n b r j m d B (N := N)
    Piece (K i) (Piece.outside K Finset.univ i) (adjust n d u t z) (modeAt n d u t z i)
      (Multiplicative.ofAdd (incidenceAt d u t z i)) := by
  let _ : NeZero (d*N) := ⟨Nat.ne_of_gt (Nat.mul_pos (NeZero.pos d) (NeZero.pos N))⟩
  exact Texture.unit_piece (zone_disjoint pn (NeZero.pos d)) (mode_in_zone (NeZero.pos d) size)
    (Texture.X N) (Texture.Y N) (edgeValues d (extendGrid z) u t) i

theorem Setup.rotate_mode (L : Setup S q b C (d*N)) (hq : RegularCopy e q)
    (u t : Bits B) (g : G) (z : Grid (d*N) → B) (i : Texture.Square N) :
    act (L.T g) (modeAt n d u t z i) = act (q (blockSite n d i) g) (modeAt n d u t z i) := by
  have m : blockSite n d i ∈ torus (2*n*(d*N)) := by
    rw [← mul_assoc]
    exact wrap_mem (by have := NeZero.pos d; have := NeZero.pos N; positivity) _
  apply Subtype.ext
  refine L.reference_new hq m g _ ?_
  rw [modeAt]
  rcases bit_cases (Multiplicative.ofAdd (incidenceAt d u t z i)) with e|e
  · rw [e,parityPower_one]
    exact one_mem _
  rw [e,parityPower_odd]
  exact majorana_mem (Finset.mem_singleton_self _)

end Onsiteability.Face
