import Onsiteability.Switch

/-! # Exact conjugation and commutation rules for a controlled sign -/

noncomputable section
namespace Onsiteability.Cut.Switch

variable {s t : U} (h : Switch s t) {X : Op}

theorem fixes (a : Commute s.val X) (b : Commute t.val X) :
    Commute h.gate.val X := by
  change ((2:ℂ)⁻¹ • raw s t) * X = X * ((2:ℂ)⁻¹ • raw s t)
  have e : Commute (raw s t) X :=
    (((Commute.one_left X).add_left a).add_left b).sub_left (a.mul_left b)
  rw [smul_mul_assoc,mul_smul_comm,e.eq]

theorem fixed (a : Commute s.val X) (b : Commute t.val X) :
    conjugate h.gate X = X := by
  rw [conjugate_apply,(h.fixes a b).eq,mul_assoc,h.gate.property.2,mul_one]

include h in
theorem sign (a : Commute s.val X) (b : X * t.val = -(t.val * X)) :
    X * raw s t = s.val * (raw s t * X) := by
  have e : X * (s.val*t.val) = -((s.val*t.val)*X) := by
    rw [← mul_assoc,a.symm.eq,mul_assoc,b,mul_neg,← mul_assoc]
  have v : s.val * raw s t = s.val+1+s.val*t.val-t.val := by
    rw [raw,mul_sub,mul_add,mul_add,mul_one,← mul_assoc,val_square h.first,one_mul]
  rw [← mul_assoc,v,raw,mul_sub,mul_add,mul_add,mul_one,a.symm.eq,b,e,
    sub_mul,add_mul,add_mul,one_mul]
  abel

theorem toggle (a : Commute s.val X) (b : X * t.val = -(t.val * X)) :
    conjugate h.gate X = s.val * X := by
  have e : s.val * X * h.gate.val = h.gate.val * X := by
    change s.val * X * ((2:ℂ)⁻¹ • raw s t) = ((2:ℂ)⁻¹ • raw s t) * X
    rw [mul_smul_comm,smul_mul_assoc,mul_assoc,h.sign a b,← mul_assoc,val_square h.first,one_mul]
  rw [conjugate_apply,← e,mul_assoc,h.gate.property.2,mul_one]

theorem toggle_left (a : X * s.val = -(s.val * X)) (b : Commute t.val X) :
    conjugate h.gate X = t.val * X := by
  rw [← h.flip_gate]
  exact h.flipped.toggle b a

end Onsiteability.Cut.Switch
