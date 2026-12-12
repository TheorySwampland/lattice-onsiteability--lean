import Onsiteability.MajoranaAxes

/-! # A signed transposition of two first Majoranas by an even unitary -/

noncomputable section
namespace Onsiteability.Majorana
open Cut
variable {x y : Address}

def rotor (x y : Address) := 1 + first x * first y

theorem double (h : x ≠ y) :
    first x * first y * first x = -first y := by
  rw [first_anti h,neg_mul,mul_assoc,first_sq,mul_one]

theorem rotor_norm (h : x ≠ y) :
    star (rotor x y) * rotor x y = (2:ℂ) • (1 : Op) ∧
    rotor x y * star (rotor x y) = (2:ℂ) • (1 : Op) := by
  let m := first x * first y
  have e : star (rotor x y) = 1 - m := by
    rw [rotor,star_add,star_one,star_mul,first_star,first_star,first_anti h.symm]
    rfl
  have t : m * m = -1 := by
    unfold m
    rw [← mul_assoc,double h,neg_mul,first_sq]
  rw [e,show rotor x y = 1 + m from rfl,two_smul]
  constructor
  · rw [sub_mul,one_mul,mul_add,mul_one,t]; abel
  · rw [add_mul,one_mul,mul_sub,mul_one,t]; abel

def rotation (h : x ≠ y) : U :=
  ⟨(Real.sqrt 2 : ℂ)⁻¹ • rotor x y,by
    have t : (Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹ * 2 = 1 := by
      rw [← mul_inv,← Complex.ofReal_mul,← pow_two,Real.sq_sqrt (by norm_num)]
      norm_num
    have e : star ((Real.sqrt 2 : ℂ)⁻¹) = (Real.sqrt 2 : ℂ)⁻¹ := by simp
    rw [Unitary.mem_iff,star_smul,e,smul_mul_assoc,mul_smul_comm,smul_smul,
      (rotor_norm h).1,smul_smul,t,one_smul,smul_mul_assoc,mul_smul_comm,smul_smul,
      (rotor_norm h).2,smul_smul,t,one_smul]
    exact ⟨rfl,rfl⟩⟩

variable (h : x ≠ y)

theorem rotation_local : LocalEven (port x ⊔ port y) (rotation h) := by
  refine ⟨(localAlg _).smul_mem (add_mem (one_mem _) (mul_mem
    (localAlg_mono le_sup_left (first_mem x)) (localAlg_mono le_sup_right (first_mem y)))) _,?_⟩
  change grade ((Real.sqrt 2 : ℂ)⁻¹ • rotor x y) = _
  rw [rotor,map_smul,map_add,map_one,map_mul,first_odd,first_odd,neg_mul_neg]
  rfl

theorem rotate {X Y : Op} (e : rotor x y * X = Y * rotor x y) :
    conjugate (rotation h) X = Y := by
  have a : (rotation h).val * X = Y * (rotation h).val := by
    change ((Real.sqrt 2 : ℂ)⁻¹ • rotor x y) * X = Y * ((Real.sqrt 2 : ℂ)⁻¹ • rotor x y)
    rw [smul_mul_assoc,e,mul_smul_comm]
  rw [conjugate_apply,a,mul_assoc,(rotation h).property.2,mul_one]

theorem rotate_left : conjugate (rotation h) (first x) = -first y := by
  apply rotate
  rw [rotor,add_mul,one_mul,double h,mul_add,mul_one,neg_mul,← mul_assoc,double h.symm,neg_neg,add_comm]

theorem rotate_right : conjugate (rotation h) (first y) = first x := by
  apply rotate
  rw [rotor,add_mul,one_mul,mul_assoc,first_sq,mul_one,mul_add,mul_one,← mul_assoc,first_sq,
    one_mul,add_comm]

theorem rotate_second (z : Address) : conjugate (rotation h) (second z) = second z := by
  apply rotate
  rw [rotor,add_mul,one_mul,mul_add,mul_one,mul_assoc,cross y,mul_neg,
    ← mul_assoc,cross x,neg_mul,neg_neg,mul_assoc]

end Onsiteability.Majorana
