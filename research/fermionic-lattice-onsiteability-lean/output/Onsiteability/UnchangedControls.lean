import Onsiteability.BoundedControls

/-! # A reset affects only the gates near its coarse cell -/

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

variable {i : Square N} {x y : Square N → Grid d → B} (L : Setup S q b C (d*N))

omit [NeZero d] in
theorem first_same (h : SingleChange i x y) (r : ℕ) :
    Unchanged (blockEquiv d N) i r (first L (board x)) (first L (board y)) := by
  intro k hk
  have e : ((blockEquiv d N).symm k).1 ≠ i := by
    intro e
    exact hk (Finset.mem_image.mpr ⟨0,by simp [mem_box],by simp [e]⟩)
  rw [first,first,pick,pick,board,board,h _ e]

theorem open_same {l : ℕ} (h : SingleChange i x y) (p : a+d+1 ≤ l) :
    Unchanged (atBond d N) i l (opened L (board x)) (opened L (board y)) := by
  intro k hk
  obtain ⟨⟨v,b,z⟩,rfl⟩ := (atBond d N).surjective k
  rw [Equiv.symm_apply_apply] at hk
  have c := fine ((h.far (k := v) hk).shrink p)
  have m := congrArg Prod.fst (c.corner z)
  have u := c.adjacent z b
  change value (L.gates b (blockEquiv d N (v,z)) (board x (blockEquiv d N (v,z)))
    (board x (b.next (blockEquiv d N (v,z))))) = _
  change board x (blockEquiv d N (v,z)) = board y (blockEquiv d N (v,z)) at m
  rw [m,u]
  rfl

theorem last_same {l : ℕ} (h : SingleChange i x y) (p : a+d+1 ≤ l)
    (w : Bounds a u t) (V : VertexRule B) :
    Unchanged (atBlock N) i l (last L V u t (board x)) (last L V u t (board y)) := by
  intro k hk
  have m : ReadsAt a k (board x) (board y) := fine ((h.far (k := k) hk).shrink p)
  exact m.block s q n L.W V w

end Onsiteability.Face.Reset
