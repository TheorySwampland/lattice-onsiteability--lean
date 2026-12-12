import Onsiteability.CasimirTrace

/-!
# Parity twist on the full space of operators

Twist multiplies the odd component on the right by the band parity.
For the ordinary bilinear trace, its transpose multiplies on the left.
-/

noncomputable section
namespace Onsiteability.Cut

variable {R : Region} {X Y E O : Op}

theorem parity_pass (hx : X ∈ localAlg R) :
    (regionParity R).val * X = grade X * (regionParity R).val := by
  rw [← regionParity_conjugate hx,conjugate_apply,mul_assoc _ (star _),
    (regionParity R).property.1,mul_one]

theorem pass_parity (hx : X ∈ localAlg R) :
    X * (regionParity R).val = (regionParity R).val * grade X := by
  rw [parity_pass (graded_local R X hx),twice hx]

def twist (R : Region) (X : Op) :=
  (2:ℂ)⁻¹ • ((X + grade X) + (X - grade X) * (regionParity R).val)

def transposeTwist (R : Region) (X : Op) :=
  (2:ℂ)⁻¹ • ((X + grade X) + (regionParity R).val * (X - grade X))

theorem twist_mem (hx : X ∈ localAlg R) : twist R X ∈ localAlg R :=
  (localAlg R).smul_mem (add_mem (add_mem hx (graded_local R X hx))
    (mul_mem (sub_mem hx (graded_local R X hx)) (regionParity_local R).1)) _

theorem transpose_mem (hx : X ∈ localAlg R) : transposeTwist R X ∈ localAlg R :=
  (localAlg R).smul_mem (add_mem (add_mem hx (graded_local R X hx))
    (mul_mem (regionParity_local R).1 (sub_mem hx (graded_local R X hx)))) _

theorem twist_smul (z : ℂ) (R : Region) (X : Op) : twist R (z • X) = z • twist R X := by
  rw [twist,twist,map_smul,← smul_add,← smul_sub,smul_mul_assoc,← smul_add,smul_comm]

theorem twist_parts (R : Region) (he : IsEven E) (ho : IsOdd O) :
    twist R (E+O) = E + O * (regionParity R).val := by
  rw [twist,map_add,show grade E = E from he,show grade O = -O from ho,
    show (E+O)+(E + -O) = E+E by abel,show (E+O)-(E + -O) = O+O by abel,
    add_mul,show E+E+(O*(regionParity R).val+O*(regionParity R).val) =
      (E+O*(regionParity R).val)+(E+O*(regionParity R).val) by abel,
    ← two_smul ℂ _,inv_smul_smul₀ (by norm_num : (2:ℂ) ≠ 0)]

theorem twist_twice (hx : X ∈ localAlg R) : twist R (twist R X) = X := by
  obtain ⟨E,_,O,_,he,ho,rfl⟩ := split le_rfl (graded_local R) hx
  have ht : IsOdd (O*(regionParity R).val) := by
    rw [IsOdd,map_mul,show grade O = -O from ho,
      show grade (regionParity R).val = _ from (regionParity_local R).2,neg_mul]
  have hp : (regionParity R).val * (regionParity R).val = 1 :=
    congrArg Subtype.val (regionParity_square R)
  rw [twist_parts R he ho,twist_parts R he ht,mul_assoc,hp,mul_one]

theorem trace_sub (R : Region) (X Y : Op) :
    normalizedTrace R (X-Y) = normalizedTrace R X - normalizedTrace R Y :=
  map_sub (traceLinear R) _ _

theorem trace_twist (hx : X ∈ localAlg R) (hy : Y ∈ localAlg R) :
    normalizedTrace R (Y * twist R X) = normalizedTrace R (transposeTwist R Y * X) := by
  have e (Z : Op) (hz : Z ∈ localAlg R) :
      normalizedTrace R (Y * (Z * (regionParity R).val)) =
        normalizedTrace R (((regionParity R).val * Y) * Z) := by
    rw [← mul_assoc,normalizedTrace_mul_comm (mul_mem hy hz) (regionParity_local R).1,mul_assoc]
  have hf := grade_move (mul_mem (regionParity_local R).1 hy) hx
  rw [map_mul,show grade (regionParity R).val = _ from (regionParity_local R).2] at hf
  simp only [twist,transposeTwist,mul_smul_comm,smul_mul_assoc,normalizedTrace_smul,
    mul_add,add_mul,sub_mul,mul_sub,normalizedTrace_add,trace_sub]
  rw [e _ hx,e _ (graded_local R X hx),grade_move hy hx,hf]

end Onsiteability.Cut
