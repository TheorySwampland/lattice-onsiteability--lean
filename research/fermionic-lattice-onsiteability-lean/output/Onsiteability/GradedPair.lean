import Onsiteability.TraceDual
import Onsiteability.Restriction

/-!
# Graded commutation on a finite patch

A homogeneous element Y of the right algebra can be passed through
every X in the left algebra. In the odd case X changes to its grade.
-/

noncomputable section
namespace Onsiteability.Cut

variable {C D : Algebra} {R : Region} {X Y : Op}

def Graded (C : Algebra) := ∀ X ∈ C, grade X ∈ C

def Supercommute (C D : Algebra) :=
  ∀ Y ∈ D, ∀ X ∈ C, (IsEven Y → Commute Y X) ∧ (IsOdd Y → Y * X = grade X * Y)

theorem graded_local (R : Region) : Graded (localAlg R) := by
  intro X hx
  rw [← regionParity_conjugate hx]
  exact (regionParity_local R).ad_mem hx

theorem twice (hx : X ∈ localAlg R) : grade (grade X) = X := by
  rw [← regionParity_conjugate (graded_local R X hx),← regionParity_conjugate hx,
    ← conjugate_mul,regionParity_square,conjugate_one]

theorem trace_grade (hx : X ∈ localAlg R) :
    normalizedTrace R (grade X) = normalizedTrace R X := by
  rw [← regionParity_conjugate hx,normalizedTrace,normalizedTrace,
    patchTrace_conjugate (regionParity_local R).1 hx]

theorem grade_move (hx : X ∈ localAlg R) (hy : Y ∈ localAlg R) :
    normalizedTrace R (grade X * Y) = normalizedTrace R (X * grade Y) := by
  rw [← trace_grade (mul_mem hx (graded_local R Y hy)),map_mul,twice hy]

theorem split (h : C ≤ localAlg R) (hg : Graded C) (hx : X ∈ C) :
    ∃ E ∈ C, ∃ O ∈ C, IsEven E ∧ IsOdd O ∧ X = E + O := by
  refine ⟨(2:ℂ)⁻¹ • (X + grade X),C.smul_mem (add_mem hx (hg X hx)) _,
    (2:ℂ)⁻¹ • (X - grade X),C.smul_mem (sub_mem hx (hg X hx)) _,?_,?_,?_⟩
  · rw [IsEven,map_smul,map_add,twice (h hx),add_comm]
  · rw [IsOdd,map_smul,map_sub,twice (h hx),← smul_neg,neg_sub]
  · rw [← smul_add,show X + grade X + (X - grade X) = X + X by abel,
      ← two_smul ℂ X, inv_smul_smul₀ (by norm_num : (2:ℂ) ≠ 0)]

theorem Supercommute.symm (hs : Supercommute C D) (h : D ≤ localAlg R)
    (hg : Graded D) : Supercommute D C := by
  intro X hx Y hy
  obtain ⟨E,he,O,ho,hE,hO,rfl⟩ := split h hg hy
  have e := (hs E he X hx).1 hE
  have o := (hs O ho X hx).2 hO
  constructor
  · intro heven
    rw [show grade X = X from heven] at o
    exact e.symm.add_right (Commute.symm o)
  · intro hodd
    rw [show grade X = -X from hodd,neg_mul] at o
    rw [mul_add,map_add,show grade E = E from hE,show grade O = -O from hO,
      add_mul,neg_mul,o,neg_neg,e.eq]

end Onsiteability.Cut
