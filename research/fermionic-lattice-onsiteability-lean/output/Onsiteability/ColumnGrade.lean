import Onsiteability.DegreeCurrent

/-! # Reading a regional parity on moving and stationary columns -/

noncomputable section
namespace Onsiteability
open Density.Texture SignWord

def ColumnGrade (R : Region) (P : Op) (u : U) (a : F₂) :=
  OnColumn P (act (regionParity R) u) (sg a * u)

namespace ColumnGrade
variable {R : Region} {P Q : Op} {u v : U} {a b : F₂}

theorem shift (m : conjugate v P = Q) : Q * v.val = v.val * P := by
  rw [← m,conjugate_apply,mul_assoc,v.property.1,mul_one]

theorem stay (m : conjugate v P = P) : Commute v.val P := (shift m).symm

theorem mul (h : ColumnGrade R Q u a) (k : ColumnGrade R P v b) (m : conjugate v P = Q) :
    ColumnGrade R P (u*v) (a+b) := by
  unfold ColumnGrade at *
  rw [act_mul,sg_add]
  have l : OnColumn P (act (regionParity R) u * v) (sg a * u * v) := by
    change (act (regionParity R) u).val * v.val * P = (sg a * u).val * v.val * P
    rw [mul_assoc,mul_assoc _ v.val,← shift m,← mul_assoc,← mul_assoc _ Q,h]
  have r := k.left (act (regionParity R) u)
  rw [sg_move] at r
  have y := r.trans (l.left (sg b))
  rw [mul_assoc (sg a),← mul_assoc (sg b),(sg_comm b (sg a)).eq] at y
  exact y

theorem inv (h : ColumnGrade R P u a) (m : conjugate u P = Q) :
    ColumnGrade R Q u⁻¹ (-a) := by
  have k : conjugate u⁻¹ Q = P := by rw [← m,← conjugate_mul,inv_mul_cancel,conjugate_one]
  have z := congrArg (fun X ↦ X * (u⁻¹).val) (show (act (regionParity R) u).val * P = (sg a * u).val * P from h)
  have y : OnColumn Q (act (regionParity R) u * u⁻¹) (sg a * u * u⁻¹) := by
    change (act (regionParity R) u).val * (u⁻¹).val * Q = (sg a * u).val * (u⁻¹).val * Q
    simpa only [mul_assoc,shift k] using z
  rw [mul_inv_cancel_right] at y
  have l := y.left (act (regionParity R) u)⁻¹
  rw [inv_mul_cancel_left,(sg_comm _ _).symm.eq] at l
  have p := l.left (sg (-a))
  rw [← mul_assoc,← sg_add,neg_add_cancel,sg_zero,one_mul] at p
  rw [ColumnGrade,Pentagon.act_inv]
  exact Eq.symm p

theorem conjugated (h : ColumnGrade R P u a) (k : ColumnGrade R P v b)
    (m : conjugate u P = Q) (t : conjugate v P = P) :
    ColumnGrade R Q (act u v) b := by
  have z : conjugate u⁻¹ Q = P := by rw [← m,← conjugate_mul,inv_mul_cancel,conjugate_one]
  have e := (h.mul k t).mul (h.inv m) z
  rw [add_right_comm,add_neg_cancel,zero_add] at e
  exact e

theorem full {I : Type} [Fintype I] {S : Region} (q : Resolution S I)
    (h : ∀ i, ColumnGrade R (q.P i) u a) :
    EndDegree R u (Multiplicative.ofAdd a) :=
  Subtype.ext (q.ext_right h)

end ColumnGrade
end Onsiteability
