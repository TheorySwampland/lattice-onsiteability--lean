import Onsiteability.Majorana
import Onsiteability.QuarterTurn
import Onsiteability.Klein

/-!
# Both real axes of one complex mode

The second axis is i times local parity times the first. An onsite
quarter turn therefore exchanges the two, with one minus sign.
-/

noncomputable section
namespace Onsiteability.Majorana
open Cut

def port (x : Address) : Region := ({x},∅)
def first := majoranaOp
def second (x : Address) := Complex.I • ((regionParity (port x)).val * first x)
def turn (x : Address) := turnUnitary (port x)

variable (x : Address)
theorem first_mem : first x ∈ localAlg (port x) := majorana_mem (by simp [port])
theorem first_odd : IsOdd (first x) := majorana_odd _
theorem first_star : star (first x) = first x := majorana_star _
theorem first_sq : first x * first x = 1 := majorana_square _
theorem second_mem : second x ∈ localAlg (port x) :=
  (localAlg _).smul_mem (mul_mem (regionParity_local _).1 (first_mem x)) _

theorem second_odd : IsOdd (second x) := by
  rw [IsOdd,second,map_smul,map_mul,(regionParity_local _).2,first_odd,mul_neg,smul_neg]

theorem turn_local : LocalEven (port x) (turn x) := by
  refine ⟨turn_mem _,?_⟩
  change grade ((Real.sqrt 2 : ℂ)⁻¹ • Cut.turn (port x)) = _
  rw [Cut.turn,map_smul,map_add,map_one,map_smul,(regionParity_local _).2]
  rfl

theorem turn_first : conjugate (turn x) (first x) = second x :=
  turn_odd (first_mem x) (first_odd x)

theorem turn_second : conjugate (turn x) (second x) = -(first x) := by
  change conjugate (turnUnitary (port x)) _ = _
  rw [turn_odd (second_mem x) (second_odd x),second,mul_smul_comm,← mul_assoc,
    Cut.parity_sq,one_mul,smul_smul,Complex.I_mul_I,neg_one_smul]

theorem first_anti {x y : Address} (h : x ≠ y) :
    first x * first y = -(first y * first x) :=
  congrArg Subtype.val (majorana_anticomm h)

theorem cross (y : Address) : first x * second y = -(second y * first x) := by
  by_cases h : x = y
  · subst y
    rw [second,mul_smul_comm,smul_mul_assoc,← mul_assoc,parity_anti (first_mem x) (first_odd x),
      neg_mul,smul_neg]
  · have v := regionParity_local (port y)
    have t := commute_external (R := port y) (S := port x) (by simp [port,Separate,Ne.symm h])
      v.1 v.2 (first_mem x)
    rw [second,mul_smul_comm,smul_mul_assoc,← mul_assoc,t.symm.eq,mul_assoc,first_anti h,
      mul_neg,smul_neg,mul_assoc]

theorem generate : first x + Complex.I • second x = (2:ℂ) • create x := by
  have e : regionParity (port x) = modeParity x := by simp [regionParity,port]
  have a : (modeParity x).val * create x = -create x := by
    change (1 - occupied x - occupied x) * create x = _
    rw [sub_mul,sub_mul,one_mul,occupied_create,sub_self,zero_sub]
  have b : (modeParity x).val * star (create x) = star (create x) := by
    have m : occupied x * star (create x) = 0 := by
      rw [occupied,mul_assoc,← star_mul,create_sq_zero,star_zero,mul_zero]
    change (1 - occupied x - occupied x) * star (create x) = _
    rw [sub_mul,sub_mul,one_mul,m,sub_zero,sub_zero]
  rw [second,e,smul_smul,Complex.I_mul_I,neg_one_smul,first,majoranaOp,mul_add,a,b,two_smul]
  abel

end Onsiteability.Majorana
