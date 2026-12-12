import Onsiteability.PairedControls

/-! # The last block gate, including the rotated input mode -/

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

omit [Group B] in
theorem BlockPair.mode_at {c : Cell} (h : BlockPair c D B n d i o w) (p : Fine (a+d) i x o y)
    (m : Bounds a u t) :
    act w (modeAt n d u t (board x) i) = modeAt n d u t (board y) o := by
  rw [modeAt,modeAt,OddEndpoint.power_act,h.mode,p.incident m]

omit [Group G] [NeZero d] in
theorem board_smul (g : B) (x : Square K → Grid d → B) : board (g • x) = g • board x := rfl

theorem act_nested (u v w : U) : act u (act v w) = act (act u v) (act u w) := by
  unfold act
  group

variable (P : Setup S q b C (d*K)) (L : Setup S q b C (d*N))

theorem BlockPair.block_unit (h : BlockPair f.cell D B n d i o w)
    (size : vertexSize b r j m ≤ n) (law : H.Law α) (hq : RegularCopy e q)
    (p : Fine (a+d) i x o y) (bnd : Bounds a u t) (g : B) :
    act w (blockUnit s q n d P.W H.rule u t g (board x) i) =
      blockUnit s q n d L.W H.rule u t g (board y) o := by
  have z := h.mode_at (p.smul g⁻¹) bnd
  rw [board_smul,board_smul] at z
  rw [blockUnit,blockUnit,act_mul,act_mul,Pentagon.act_inv,h.mode_at p bnd,
    h.gather P L size law p g,act_nested,hq.2 _ _ _ h.slot,z]

theorem Cells.last_move (h : Cells f.cell D B n d i o l w) (size : vertexSize b r j m ≤ n)
    (law : H.Law α) (hq : RegularCopy e q) (bnd : Bounds a u t)
    (p : MatchAt (l+(a+d+1)) i x o y) :
    Translated (atBlock K) (atBlock N) i o l w (last P H.rule u t (board x))
      (last L H.rule u t (board y)) := by
  intro z hz _
  let I := i+reduce K z
  let J := o+reduce N z
  have m := fine (p.slide hz)
  have y₁ : blockLetter d I (board x) = blockLetter d J (board y) :=
    congrArg Prod.fst (m.corner (⟨0,NeZero.pos d⟩,⟨0,NeZero.pos d⟩))
  change act w (blockGate s q n d P.W H.rule u t (board x) I) =
    blockGate s q n d L.W H.rule u t (board y) J
  rw [blockGate,blockGate,y₁]
  exact (h.block hz).block_unit P L size law hq m bnd _

end Onsiteability.Face.Reset
