import Onsiteability.GradedJoin

/-!
# Projecting onto an intermediate star subalgebra

Trace duality defines the projection uniquely. Its two-sided pairing
property shows that it preserves the graded commutation test against
every smaller subalgebra. There is no basis choice.
-/

noncomputable section
namespace Onsiteability.Cut

variable {R : Region} {C D : Algebra} {P Q X Y : Op}

def Projects (R : Region) (C : Algebra) (X P : Op) : Prop :=
  P ∈ C ∧ ∀ Z ∈ C, normalizedTrace R (Z * P) = normalizedTrace R (Z * X)

theorem projection (h : C ≤ localAlg R) (X : Op) : ∃ P, Projects R C X P :=
  project h X

namespace Projects

theorem unique (hp : Projects R C X P) (hq : Projects R C X Q)
    (c : C ≤ localAlg R) : P = Q :=
  separate c hp.1 hq.1 fun Z hz ↦ (hp.2 Z hz).trans (hq.2 Z hz).symm

theorem self (R : Region) (hx : X ∈ C) : Projects R C X X :=
  ⟨hx,fun _ _ ↦ rfl⟩

theorem add (hp : Projects R C X P) (hq : Projects R C Y Q) :
    Projects R C (X + Y) (P + Q) := by
  refine ⟨add_mem hp.1 hq.1,fun Z hz ↦ ?_⟩
  rw [mul_add,mul_add,normalizedTrace_add,normalizedTrace_add,hp.2 Z hz,hq.2 Z hz]

theorem grade_image (hp : Projects R C X P) (c : C ≤ localAlg R) (hc : Graded C)
    (hx : X ∈ localAlg R) : Projects R C (grade X) (grade P) := by
  refine ⟨hc P hp.1,fun Z hz ↦ ?_⟩
  rw [← grade_move (c hz) (c hp.1),hp.2 _ (hc Z hz),grade_move (c hz) hx]

theorem sandwich (hp : Projects R C X P) (c : C ≤ localAlg R) (hx : X ∈ localAlg R)
    {A B : Op} (ha : A ∈ C) (hb : B ∈ C) :
    normalizedTrace R (A * P * B) = normalizedTrace R (A * X * B) := by
  rw [normalizedTrace_mul_comm (c (mul_mem ha hp.1)) (c hb),
    normalizedTrace_mul_comm (mul_mem (c ha) hx) (c hb),← mul_assoc,← mul_assoc,hp.2 _ (mul_mem hb ha)]

theorem test (hp : Projects R C X P) (c : C ≤ localAlg R) (hc : Graded C)
    (hx : X ∈ localAlg R) (dc : D ≤ C) (ht : Test D X) : Test D P := by
  intro Y hy
  constructor
  · intro he
    apply separate c (mul_mem (dc hy) hp.1) (mul_mem hp.1 (dc hy))
    intro Z hz
    rw [← mul_assoc,hp.2 _ (mul_mem hz (dc hy)),mul_assoc,((ht Y hy).1 he).eq,
      ← mul_assoc Z X Y,← mul_assoc Z P Y,hp.sandwich c hx hz (dc hy)]
  · intro ho
    apply separate c (mul_mem (dc hy) hp.1) (mul_mem (hc _ hp.1) (dc hy))
    intro Z hz
    rw [← mul_assoc,hp.2 _ (mul_mem hz (dc hy)),mul_assoc,(ht Y hy).2 ho,
      ← mul_assoc Z (grade X) Y,← mul_assoc Z (grade P) Y,
      (hp.grade_image c hc hx).sandwich c (graded_local R X hx) hz (dc hy)]

theorem into_factor (hp : Projects R C X P) (c : C ≤ localAlg R) (hc : Graded C)
    {A B : Algebra} (h : A ⊔ B = localAlg R) (ha : Graded A) (hb : Graded B)
    (hs : Supercommute A B) (bc : B ≤ C) (hx : X ∈ A) : P ∈ C ⊓ A := by
  have a : A ≤ localAlg R := le_sup_left.trans h.le
  refine ⟨hp.1,?_⟩
  rw [← relative_eq h ha hb hs]
  exact mem_relative.mpr ⟨c hp.1,hp.test c hc (a hx) bc (fun Y hy ↦ hs Y hy X hx)⟩

end Projects
end Onsiteability.Cut
