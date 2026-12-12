import Onsiteability.ResetPatch

/-! # Propagation of two-sided equality through each actual layer -/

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
variable {K : ℕ} [NeZero K] {P : Setup S q b C (d*K)} {i : Square K} {o : Square N}
  {x : Square K → Grid d → B} {y : Square N → Grid d → B} {w : U}
  {H : Setup S q b C M} {l : ℕ}
variable {x' : Square K → Grid d → B} {y' : Square N → Grid d → B} {A T : U}

namespace PairAt
variable (u₀ : PairAt (balanced f.cell D B) (2*n*d) l i o w A T)
  (p : Patch f.cell D n a l i o w x x' y y')
  (P : Setup S q b C (d*K)) (L : Setup S q b C (d*N))
  (size : vertexSize b r j m ≤ n)
include u₀ p

theorem face :
    PairAt (balanced f.cell D B) (2*n*d) (l+6) i o w
      (control s P.mesh.Y P.mesh.P (board x) * A * (control s P.mesh.Y P.mesh.P (board x'))⁻¹)
      (control s L.mesh.Y L.mesh.P (board y) * T * (control s L.mesh.Y L.mesh.P (board y'))⁻¹) := by
  have hd := NeZero.pos d
  exact u₀.parallel (balanced_geo _ _ _) (by positivity) p.before p.after
    (fun k ↦ Finset.mem_univ k) (fun k ↦ Finset.mem_univ k)
    (first_bound P _) (first_bound P _) (first_bound L _) (first_bound L _)
    (first_same P p.here _) (first_same L p.there _)
    (p.tiles.first_move P L (p.same.shrink (by omega)))
    (p.tiles.first_move P L (p.other.shrink (by omega)))

open scoped Classical in
local instance : Fintype Side := ⟨{.top,.right},fun i ↦ by cases i <;> simp⟩

include size in
theorem edge :
    PairAt (balanced f.cell D B) (2*n*d) (l+6) i o w
      (P.secondGate (board x) * A * (P.secondGate (board x'))⁻¹)
      (L.secondGate (board y) * T * (L.secondGate (board y'))⁻¹) := by
  have hd := NeZero.pos d
  exact u₀.parallel (balanced_geo _ _ _) (by positivity) p.before p.after mem_bonds mem_bonds
    (open_bound P size _) (open_bound P size _) (open_bound L size _) (open_bound L size _)
    (open_same P p.here p.far) (open_same L p.there p.far)
    (p.tiles.open_move P L size p.input) (p.tiles.open_move P L size p.output)

include pn in
omit [Group G] [Group B] in
theorem word (bnd : Bounds a u t) :
    PairAt (balanced f.cell D B) (2*n*d) (l+6) i o w
      (adjust n d u t (board x) * A * (adjust n d u t (board x'))⁻¹)
      (adjust n d u t (board y) * T * (adjust n d u t (board y'))⁻¹) := by
  obtain ⟨x₁,y₁,_⟩ := axes (show 2 ≤ K by have := p.left; omega)
  obtain ⟨x₂,y₂,_⟩ := axes (show 2 ≤ N by have := p.right; omega)
  have hd := NeZero.pos d
  exact u₀.signed (balanced_geo _ _ _) (by positivity) p.left p.right
    (pair_support pn _ _ _) (pair_support pn _ _ _)
    (gate_relations (mode_injective pn hd) x₁ y₁)
    (gate_relations (mode_injective pn hd) x₂ y₂)
    (far_bits bnd p.here p.far) (far_bits bnd p.there p.far)
    p.pair.gates (same_bits bnd p.same) (same_bits bnd p.other)

include size in
theorem block (law : H.Law α) (hq : RegularCopy e q) (bnd : Bounds a u t)
    (erase : Erases H.rule d u t) (v : P.Uses H.rule α) (y₀ : L.Uses H.rule α) :
    PairAt (balanced f.cell D B) (2*n*d) (l+6) i o w
      (P.explicitLast H.rule u t (board x) * A * (P.explicitLast H.rule u t (board x'))⁻¹)
      (L.explicitLast H.rule u t (board y) * T * (L.explicitLast H.rule u t (board y'))⁻¹) := by
  have hd := NeZero.pos d
  exact u₀.parallel (balanced_geo _ _ _) (by positivity) p.before p.after
    (fun k ↦ Finset.mem_univ k) (fun k ↦ Finset.mem_univ k)
    (last_bound v hq size erase _) (last_bound v hq size erase _)
    (last_bound y₀ hq size erase _) (last_bound y₀ hq size erase _)
    (last_same P p.here p.far bnd _) (last_same L p.there p.far bnd _)
    (p.tiles.last_move P L size law hq bnd p.input) (p.tiles.last_move P L size law hq bnd p.output)

end PairAt
end Onsiteability.Face.Reset
