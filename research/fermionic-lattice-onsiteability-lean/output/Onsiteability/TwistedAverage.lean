import Onsiteability.TraceTwist

/-! # From the commutant average to the graded commutant projection -/

noncomputable section
namespace Onsiteability.Cut

variable {C D : Algebra} {R : Region} {X Y : Op}

theorem transpose_commute (c : C ≤ localAlg R) (d : D ≤ localAlg R)
    (hd : Graded D) (hs : Supercommute C D) (hy : Y ∈ D) :
    ∀ X ∈ C, Commute (transposeTwist R Y) X := by
  intro X hx
  have he : IsEven (Y + grade Y) := by rw [IsEven,map_add,twice (d hy),add_comm]
  have ho : IsOdd (Y - grade Y) := by rw [IsOdd,map_sub,twice (d hy),neg_sub]
  have e := (hs _ (add_mem hy (hd Y hy)) X hx).1 he
  have o := (hs _ (sub_mem hy (hd Y hy)) X hx).2 ho
  rw [Commute,SemiconjBy,transposeTwist,smul_mul_assoc,mul_smul_comm,add_mul,mul_add,e.eq,
    mul_assoc (regionParity R).val,o,← mul_assoc (regionParity R).val,
    ← pass_parity (c hx),mul_assoc X]

theorem twist_test (c : C ≤ localAlg R) (hc : Graded C) (hx : X ∈ localAlg R)
    (h : ∀ Y ∈ C, Commute X Y) : Test C (twist R X) := by
  intro Y hy
  have a := (h Y hy).symm
  have b : Commute Y (grade X) := by
    have e := congrArg grade (h _ (hc Y hy)).symm.eq
    rw [map_mul,map_mul,twice (c hy)] at e
    exact e
  have hv := (a.add_right b).eq
  have hw := (a.sub_right b).eq
  constructor
  · intro he
    have hp := pass_parity (c hy)
    rw [show grade Y = Y from he] at hp
    rw [Commute,SemiconjBy,twist,mul_smul_comm,smul_mul_assoc,mul_add,add_mul,hv,
      ← mul_assoc Y,hw,mul_assoc,hp,mul_assoc]
  · intro ho
    have hp := pass_parity (c hy)
    rw [show grade Y = -Y from ho,mul_neg] at hp
    rw [twist,mul_smul_comm,map_smul,smul_mul_assoc,map_add,map_add,map_mul,map_sub,
      twice hx,show grade (regionParity R).val = _ from (regionParity_local R).2,
      add_comm (grade X) X,← neg_sub X (grade X),mul_add,add_mul,hv,← mul_assoc Y,hw,
      mul_assoc,hp,mul_neg,neg_mul,neg_mul,mul_assoc]

namespace DualBasis

variable {I : Type} [Fintype I] (p : DualBasis R C I)

theorem avg_projects (h : C ⊔ D = localAlg R) (hc : Graded C) (hd : Graded D)
    (hs : Supercommute C D) (hx : X ∈ localAlg R) :
    Projects R D ((Module.finrank ℂ C : ℂ) • twist R X) (twist R (p.avg X)) := by
  have d : D ≤ localAlg R := le_sup_right.trans h.le
  refine ⟨?_,fun Y hy ↦ ?_⟩
  · rw [← (mutual_relative h hc hd hs).2]
    exact mem_relative.mpr ⟨twist_mem (p.avg_mem hx),twist_test p.ambient hc (p.avg_mem hx)
      (fun _ hy ↦ p.avg_central hy _)⟩
  · rw [trace_twist (p.avg_mem hx) (d hy),mul_smul_comm,normalizedTrace_smul,
      trace_twist hx (d hy),p.avg_pair hc (scalar_even_center h hd hs)
        (transpose_mem (d hy)) (transpose_commute p.ambient d hd hs hy) hx]

end DualBasis
end Onsiteability.Cut
