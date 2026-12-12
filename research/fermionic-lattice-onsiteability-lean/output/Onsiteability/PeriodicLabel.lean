import Onsiteability.ZoneDegree

/-! # Every finite label vector gives exactly one periodic input configuration -/

noncomputable section
namespace Onsiteability.Face
open Texture Density

variable {L G : Type} [Group G] [MulAction G L] {n : ℕ} [NeZero n]

def extendGrid (z : Grid n → L) (x : Site) := z (reprEquiv n (reduce n x))

theorem extendGrid_smul (z : Grid n → L) (g : G) : extendGrid (g • z) = g • extendGrid z := rfl

theorem extendGrid_periodic (z : Grid n → L) : Periodic n (extendGrid z) := by
  have h (p : Site) : translate (n • p) (extendGrid z) = extendGrid z := by
    have u : n • p = shift n p := by ext <;> simp [shift]
    have e : reduce n (shift n p) = 0 := by simp [reduce,shift]
    funext i
    rw [translate,u,extendGrid,extendGrid,map_add,e,zero_add]
  exact ⟨h ex,h ey⟩

theorem onGrid_extended (z : Grid n → L) : onGrid n (extendGrid z) = z := by
  funext i
  have e : reduce n (gridPoint i) = (reprEquiv n).symm i := by
    change (((i.1.val : ℤ) : ZMod n),((i.2.val : ℤ) : ZMod n)) =
      ((i.1.val : ZMod n),(i.2.val : ZMod n))
    simp
  rw [onGrid,extendGrid,e,Equiv.apply_symm_apply]

theorem extended_onGrid {x : Config L} (p : Periodic n x) : extendGrid (onGrid n x) = x := by
  funext i
  change x (rep (reduce n i)) = x i
  have e := periodic_at p 0 i
  rwa [zero_add,show rep (0 : Square n) = 0 by ext <;> simp [rep],zero_add] at e

omit [NeZero n] in
theorem grid_smul (x : Config L) (g : G) : onGrid n (g • x) = g • onGrid n x := rfl

end Onsiteability.Face
