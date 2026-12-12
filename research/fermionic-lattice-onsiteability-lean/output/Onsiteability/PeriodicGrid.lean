import Onsiteability.Tile
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Ring.Periodic

/-!
# Exact finite grid for periodic configurations and gate supports

Use the additive group of residues for neighbor arithmetic. The existing
nonnegative grid and the centered physical representatives are related by
literal multiples of the two periods. In particular there is no twist
when a controlled edge crosses the seam.
-/

noncomputable section
namespace Onsiteability.Texture
open Density

abbrev Square (n : ℕ) := ZMod n × ZMod n

def reduce (n : ℕ) : Site →+ Square n where
  toFun i := (i.1,i.2)
  map_zero' := by simp
  map_add' a b := by simp

def rep {n : ℕ} (v : Square n) : Site := (v.1.val,v.2.val)

def X (n : ℕ) : Square n := reduce n ex
def Y (n : ℕ) : Square n := reduce n ey

theorem axes {n : ℕ} (h : 2 ≤ n) :
    X n ≠ 0 ∧ Y n ≠ 0 ∧ X n ≠ Y n ∧ Y n ≠ -X n := by
  have h1 : (1 : ZMod n) ≠ 0 := by
    have he : (1 : ZMod n).val = 1 := by
      rw [← Nat.cast_one (R := ZMod n)]
      exact ZMod.val_natCast_of_lt h
    intro h
    rw [h,ZMod.val_zero] at he
    exact Nat.zero_ne_one he
  simp [X,Y,reduce,ex,ey,h1]

variable {n : ℕ} [NeZero n]

def reprEquiv (n : ℕ) [NeZero n] : Square n ≃ Grid n where
  toFun v := (⟨v.1.val,ZMod.val_lt _⟩,⟨v.2.val,ZMod.val_lt _⟩)
  invFun i := (i.1.val,i.2.val)
  left_inv _v := Prod.ext (ZMod.natCast_zmod_val _) (ZMod.natCast_zmod_val _)
  right_inv i := Prod.ext (Fin.ext (ZMod.val_natCast_of_lt i.1.isLt))
    (Fin.ext (ZMod.val_natCast_of_lt i.2.isLt))

@[simp] theorem reduce_rep (v : Square n) : reduce n (rep v) = v := by
  simp [rep,reduce]

theorem anchor_injective {q : ℕ} (hq : 0 < q) :
    Function.Injective (fun v : Square n ↦ wrap (q*n) (shift q (rep v))) :=
  (grid_injective hq).comp (reprEquiv n).injective

theorem rep_offset (v : Square n) (z : Site) :
    ∃ k, rep (v + reduce n z) = (rep v + z) + shift n k := by
  let d := rep (v + reduce n z) - (rep v + z)
  have he : reduce n d = 0 := by simp [d]
  have h₁ : (d.1 : ZMod n) = 0 := congrArg Prod.fst he
  have h₂ : (d.2 : ZMod n) = 0 := congrArg Prod.snd he
  obtain ⟨a,ha⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h₁
  obtain ⟨b,hb⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h₂
  have hd : d = shift n (a,b) := Prod.ext ha hb
  exact ⟨(a,b),by rw [← hd]; unfold d; abel⟩

variable {L A : Type} [AddCommGroup A]

omit [NeZero n] in
theorem period_shift {w : Config L} (hw : Density.Periodic n w) (k : Site) :
    Function.Periodic w (shift n k) := by
  have hp {z : Site} (h : translate z w = w) : Function.Periodic w z :=
    fun i ↦ by rw [add_comm]; exact congrFun h i
  have he : shift n k = k.1 • (n • ex) + k.2 • (n • ey) := by
    ext <;> simp [shift,ex,ey,mul_comm]
  rw [he]
  exact ((hp hw.1).zsmul _).add_period ((hp hw.2).zsmul _)

theorem periodic_at {w : Config L} (hw : Density.Periodic n w) (v : Square n) (z : Site) :
    w (rep (v + reduce n z)) = w (rep v + z) := by
  obtain ⟨k,hk⟩ := rep_offset v z
  rw [hk,period_shift hw k]

theorem total_square (w : Config L) (f : Density.Rule L A) :
    total n w f = ∑ v : Square n, evaluate (translate (rep v) w) f := by
  have ht := blocked_grid 1 n w f
  have he (v : Point) : shift 1 v = v := by simp [shift]
  simp only [blocked,pow_one,he] at ht
  exact ht.trans ((reprEquiv n).sum_comp (fun v ↦ evaluate (translate (gridPoint v) w) f)).symm

theorem window_shift {q r : ℕ} (v : Square n) (z : Site) :
    window (q*n) r (shift q (rep (v + reduce n z))) =
    window (q*n) r (shift q (rep v + z)) := by
  obtain ⟨k,hk⟩ := rep_offset v z
  rw [hk,shift_add,← shift_mul,window,window]
  apply Finset.image_congr
  intro i _
  dsimp only
  rw [add_right_comm,wrap_add_period]

end Onsiteability.Texture
