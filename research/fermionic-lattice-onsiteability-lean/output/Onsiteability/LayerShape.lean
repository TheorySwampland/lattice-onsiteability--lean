import Onsiteability.FineEdges

/-! # Three kinds of disjoint blocks and the physical radius of each gate -/

noncomputable section
namespace Onsiteability.Face.Reset
open Density Texture Interaction

variable {N n d : ℕ} [NeZero N] [NeZero d]

def atBlock (N : ℕ) : Square N × Unit ≃ Square N where
  toFun := Prod.fst
  invFun i := (i,())
  left_inv _ := rfl
  right_inv _ := rfl

def atBond (d N : ℕ) [NeZero N] : Square N × (Side × Grid d) ≃ Bond (d*N) where
  toFun p := (p.2.1,blockEquiv d N (p.1,p.2.2))
  invFun p :=
    let l := (blockEquiv d N).symm p.2
    (l.1,p.1,l.2)
  left_inv p := by simp
  right_inv p := by simp

omit [NeZero d] in
theorem fine_window (n : ℕ) (i : Grid (d*N)) :
    window (2*n*(d*N)) (2*n) (shift (2*n) (gridPoint i)) ⊆
      view (2*n*d) 3 ((blockEquiv d N).symm i).1 := by
  obtain ⟨⟨i,l⟩,rfl⟩ := (blockEquiv d N).surjective i
  rw [Equiv.symm_apply_apply,view,Nat.mul_assoc (2*n) d N,block_location,shift_add,← shift_mul (2*n) d]
  intro x hx
  obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hx
  exact Finset.mem_image.mpr ⟨_,box_mono (show 2*n*d ≤ 2*n*d*3 by omega) (block_offset l hz),by
    dsimp only
    rw [add_assoc,add_comm (shift (2*n) (gridPoint l))]⟩

omit [NeZero N] [NeZero d] in
theorem block_window (n : ℕ) (i : Square N) :
    window (2*n*(d*N)) (2*n*d) (shift (2*n*d) (rep i)) ⊆ view (2*n*d) 3 i := by
  rw [view,Nat.mul_assoc (2*n) d N]
  exact window_mono (by omega) _ _

theorem pair_support (pn : 0 < n) (c : Cell) (D : ℕ) (B : Type) :
    EdgeSupport (balanced c D B) (2*n*d) (gate (X N) (Y N) (blockMode n d)) := by
  intro i
  have hd := NeZero.pos d
  have y := placed_gate (by positivity : 0 < 2*n*d) (mode_placed c D n d N B) i
  have k := Nat.le_mul_of_pos_right (2*n) hd
  exact y.2.2.2.mono (Finset.sup_mono (window_mono (by omega) _ _))

omit [NeZero N] in
theorem BoundedLayer.of_support {I α : Type} {s : ℕ} {net : Site → Region} {u : I → U}
    {e : Square N × α ≃ I} {t : I → Region}
    (a : ∀ k, LocalEven (t k) (u k)) (p : ∀ i j, i ≠ j → Disjoint (t i) (t j))
    (m : ∀ k, t k ≤ region net s 3 (e.symm k).1) : BoundedLayer net s e u := by
  refine ⟨fun k ↦ (a k).mono (m k),fun i j ↦ ?_⟩
  by_cases l : i = j
  · subst j; exact Commute.refl _
  exact (a i).commute (a j) (Prod.disjoint_iff.mp (p i j l))

end Onsiteability.Face.Reset
