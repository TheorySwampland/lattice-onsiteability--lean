import Onsiteability.LabelWindow

/-! # The explicit final gate uses at most one coarse cell beyond the rule radius -/

noncomputable section
namespace Onsiteability.Face
open Density Density.Texture

variable {G B : Type} [Group G] [Group B] {e : Extension G B} {N d a : ℕ} [NeZero N] [NeZero d]
  {u t : Bits B} {i : Texture.Square N} {z y : Grid (d*N) → B}

local instance (d N : ℕ) [NeZero d] [NeZero N] : NeZero (d*N) :=
  ⟨Nat.ne_of_gt (Nat.mul_pos (NeZero.pos d) (NeZero.pos N))⟩

def ReadsAt (a : ℕ) (i : Texture.Square N) (z y : Grid (d*N) → B) :=
  SameAt (a+d) (shift d (Texture.rep i)) (extendGrid z) (extendGrid y)

namespace ReadsAt

theorem smul (h : ReadsAt a i z y) (g : B) : ReadsAt a i (g • z) (g • y) :=
  SameAt.smul h g

omit [Group B] in
theorem at_offset (h : ReadsAt a i z y) (l : Grid d) {x : Site} (hx : x ∈ box 1) :
    extendGrid z (gridPoint (blockEquiv d N (i,l)) + x) =
      extendGrid y (gridPoint (blockEquiv d N (i,l)) + x) := by
  rw [block_location,add_assoc]
  apply h
  rw [mem_box] at hx ⊢
  simp only [gridPoint,Prod.fst_add,Prod.snd_add]
  omega

omit [Group B] in
theorem four (h : ReadsAt a i z y) (l : Grid d) :
    around (blockEquiv d N (i,l)) z = around (blockEquiv d N (i,l)) y := by
  have p (x : Grid (d*N) → B) := quartet_grid (extendGrid_periodic x) (blockEquiv d N (i,l))
  have m := p z
  have n := p y
  change _ = around _ (onGrid _ (extendGrid z)) at m
  change _ = around _ (onGrid _ (extendGrid y)) at n
  rw [onGrid_extended] at m n
  rw [← m,← n]
  simp only [quartet,translate]
  rw [h.at_offset l (x := 0) (by simp [mem_box]),
    h.at_offset l (x := ey) (by simp [ey,mem_box]),h.at_offset l (x := ex) (by simp [ex,mem_box]),
    h.at_offset l (x := ex+ey) (by simp [ex,ey,mem_box])]

omit [Group B] in
theorem letter (h : ReadsAt a i z y) : blockLetter d i z = blockLetter d i y :=
  congrArg Prod.fst (h.four (⟨0,NeZero.pos d⟩,⟨0,NeZero.pos d⟩))

omit [Group B] in
theorem mode (h : ReadsAt a i z y) (q : Bounds a u t) (n : ℕ) :
    modeAt n d u t z i = modeAt n d u t y i := by
  have b := incidence_window (i := i) (d := d) q (extendGrid_periodic z) (extendGrid_periodic y) h
  have r : incidenceAt d u t z i = incidenceAt d u t y i := b
  rw [modeAt,modeAt,r]

omit [Group B] in
theorem group (h : ReadsAt a i z y) (W : Grid (d*N) → U) (V : VertexRule B) (g : B) :
    gathered d W V g z i = gathered d W V g y i := by
  apply congrArg (Parallel.over Finset.univ)
  funext l
  rw [applyRule,applyRule,h.four l]

theorem block (h : ReadsAt a i z y) (s : Section e) (q : Site → G →* U) (n : ℕ)
    (W : Grid (d*N) → U) (V : VertexRule B) (p : Bounds a u t) :
    blockGate s q n d W V u t z i = blockGate s q n d W V u t y i := by
  rw [blockGate,blockGate,h.letter,blockUnit,blockUnit,h.mode p,h.group,
    (h.smul (blockLetter d i y)⁻¹).mode p]

end ReadsAt
end Onsiteability.Face
