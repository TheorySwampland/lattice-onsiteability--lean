import Onsiteability.TableUnitary

/-!
# Converting a graded commuting partner into an ordinary one

The normalized unitary proportional to 1 + iP fixes even elements and
sends an odd element y to iPy. This conversion is used only for constructing
the ordinary intertwiner.
-/

noncomputable section
namespace Onsiteability.Cut

def turn (R : Region) : Op := 1 + Complex.I • (regionParity R).val

theorem parity_star (R : Region) : star (regionParity R).val = (regionParity R).val :=
  congrArg Subtype.val (show (regionParity R)⁻¹ = regionParity R from
    inv_eq_of_mul_eq_one_right (regionParity_square R))

theorem parity_sq (R : Region) : (regionParity R).val * (regionParity R).val = 1 :=
  congrArg Subtype.val (regionParity_square R)

theorem turn_half (R : Region) : star (turn R) * turn R = (2:ℂ) • (1 : Op) ∧
    turn R * star (turn R) = (2:ℂ) • (1 : Op) := by
  let a := Complex.I • (regionParity R).val
  have e : star (turn R) = 1 - a := by
    rw [turn,star_add,star_one,star_smul,Complex.star_def,Complex.conj_I,parity_star,
      neg_smul,sub_eq_add_neg]
  have t : a * a = -1 := by
    unfold a
    rw [smul_mul_assoc,mul_smul_comm,parity_sq,smul_smul,Complex.I_mul_I,neg_one_smul]
  rw [e,show turn R = 1 + a from rfl,two_smul]
  constructor
  · rw [sub_mul,one_mul,mul_add,mul_one,t]; abel
  · rw [add_mul,one_mul,mul_sub,mul_one,t]; abel

def turnUnitary (R : Region) : U :=
  ⟨(Real.sqrt 2 : ℂ)⁻¹ • turn R,by
    have h : (Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹ * 2 = 1 := by
      rw [← mul_inv,← Complex.ofReal_mul,← pow_two,Real.sq_sqrt (by norm_num)]
      norm_num
    have e : star ((Real.sqrt 2 : ℂ)⁻¹) = (Real.sqrt 2 : ℂ)⁻¹ := by simp
    rw [Unitary.mem_iff,star_smul,e,smul_mul_assoc,mul_smul_comm,smul_smul,
      (turn_half R).1,smul_smul,h,one_smul,smul_mul_assoc,mul_smul_comm,smul_smul,
      (turn_half R).2,smul_smul,h,one_smul]
    exact ⟨rfl,rfl⟩⟩

theorem turn_mem (R : Region) : (turnUnitary R).val ∈ localAlg R :=
  (localAlg R).smul_mem (add_mem (one_mem _) ((localAlg R).smul_mem (regionParity_local R).1 _)) _

variable {R : Region} {X Y : Op}

theorem turn_action (e : turn R * X = Y * turn R) : conjugate (turnUnitary R) X = Y := by
  have a : (turnUnitary R).val * X = Y * (turnUnitary R).val := by
    change ((Real.sqrt 2 : ℂ)⁻¹ • turn R) * X = Y * ((Real.sqrt 2 : ℂ)⁻¹ • turn R)
    rw [smul_mul_assoc,e,mul_smul_comm]
  rw [conjugate_apply,a,mul_assoc,(turnUnitary R).property.2,mul_one]

theorem turn_even (hx : X ∈ localAlg R) (he : IsEven X) : conjugate (turnUnitary R) X = X := by
  apply turn_action
  rw [turn,add_mul,one_mul,smul_mul_assoc,parity_pass hx,show grade X = X from he,
    mul_add,mul_one,mul_smul_comm]

theorem turn_odd (hx : X ∈ localAlg R) (ho : IsOdd X) :
    conjugate (turnUnitary R) X = Complex.I • ((regionParity R).val * X) := by
  apply turn_action
  have e : (regionParity R).val * X * (regionParity R).val = -X := by
    rw [parity_pass hx,show grade X = -X from ho,mul_assoc,parity_sq,mul_one]
  rw [turn,add_mul,one_mul,mul_add,mul_one,smul_mul_assoc,smul_mul_assoc,mul_smul_comm,
    e,smul_smul,Complex.I_mul_I,neg_one_smul,neg_neg,add_comm]

end Onsiteability.Cut
