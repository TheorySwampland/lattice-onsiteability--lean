import Onsiteability.GradedPair

/-!
# Trace factorization without classification of graded simple algebras

An even element of D projects into the ordinary center of C. Its
projection is even, hence central in the whole patch. For an odd element
a cyclic rotation and the grading alone force all pairings with C to vanish.
-/

noncomputable section
namespace Onsiteability.Cut

variable {C D : Algebra} {R : Region} {X Y P : Op}

theorem le_adjoin (C D : Algebra) :
    C ⊔ D ≤ StarAlgebra.adjoin ℂ ((C : Set Op) ∪ (D : Set Op)) :=
  sup_le (fun _ hx ↦ StarAlgebra.subset_adjoin ℂ _ (Or.inl hx))
    (fun _ hx ↦ StarAlgebra.subset_adjoin ℂ _ (Or.inr hx))

theorem central (h : C ⊔ D = localAlg R)
    (hc : ∀ X ∈ C, Commute P X) (hd : ∀ Y ∈ D, Commute P Y) :
    ∀ Z ∈ localAlg R, Commute P Z := by
  intro Z hz
  rw [← h] at hz
  suffices Crosses (StarAlgEquiv.refl ℂ Op) P Z from this.1
  apply crosses_adjoin _ _ _ (le_adjoin C D hz)
  rintro X (hx | hx)
  · exact Crosses.of_commute _ (hc X hx) (hc _ (star_mem hx))
  · exact Crosses.of_commute _ (hd X hx) (hd _ (star_mem hx))

theorem project_even (h : C ≤ localAlg R) (hc : Graded C) (hy : Y ∈ localAlg R)
    (he : IsEven Y) (hp : P ∈ C)
    (htr : ∀ Z ∈ C, normalizedTrace R (Z * P) = normalizedTrace R (Z * Y)) :
    IsEven P := by
  apply separate h (hc _ hp) hp
  intro Z hz
  rw [← grade_move (h hz) (h hp),htr _ (hc Z hz),grade_move (h hz) hy,show grade Y = Y from he,
    htr Z hz]

theorem project_commute (h : C ≤ localAlg R) (hy : Y ∈ localAlg R)
    (he : ∀ Z ∈ C, Commute Y Z) (hp : P ∈ C)
    (htr : ∀ Z ∈ C, normalizedTrace R (Z * P) = normalizedTrace R (Z * Y)) :
    ∀ X ∈ C, Commute P X := by
  intro X hx
  apply separate h (mul_mem hp hx) (mul_mem hx hp)
  intro Z hz
  rw [← mul_assoc,normalizedTrace_mul_comm (h (mul_mem hz hp)) (h hx),← mul_assoc,
    htr _ (mul_mem hx hz),mul_assoc,normalizedTrace_mul_comm (h hx) (mul_mem (h hz) hy),
    mul_assoc,(he X hx).eq,← mul_assoc Z X P,htr _ (mul_mem hz hx),mul_assoc]

theorem factor_even (h : C ⊔ D = localAlg R) (hc : Graded C) (hd : Graded D)
    (hs : Supercommute C D) (hx : X ∈ C) (hy : Y ∈ D) (he : IsEven Y) :
    normalizedTrace R (X * Y) = normalizedTrace R X * normalizedTrace R Y := by
  have c : C ≤ localAlg R := le_sup_left.trans h.le
  have d : D ≤ localAlg R := le_sup_right.trans h.le
  obtain ⟨P,hp,htr⟩ := project c Y
  have hP := project_even c hc (d hy) he hp htr
  have cp := project_commute c (d hy) (fun Z hz ↦ (hs Y hy Z hz).1 he) hp htr
  have dp : ∀ Z ∈ D, Commute P Z := fun Z hz ↦ ((hs.symm d hd) P hp Z hz).1 hP
  have hu := local_center_trace (c hp) (central h cp dp)
  have ht := htr 1 (one_mem C)
  rw [one_mul,one_mul] at ht
  rw [← htr X hx,hu,ht,mul_smul_comm,mul_one,normalizedTrace_smul,mul_comm]

theorem odd_zero (hc : C ≤ localAlg R) (hd : D ≤ localAlg R)
    (hs : Supercommute C D) (hx : X ∈ C) (hy : Y ∈ D) (ho : IsOdd Y) :
    normalizedTrace R (X * Y) = 0 := by
  have h := normalizedTrace_mul_comm (hc hx) (hd hy)
  rw [(hs Y hy X hx).2 ho,grade_move (hc hx) (hd hy),show grade Y = -Y from ho,mul_neg] at h
  have hn : normalizedTrace R (-(X * Y)) = - normalizedTrace R (X * Y) :=
    map_neg (traceLinear R) _
  rw [hn] at h
  apply (mul_right_inj' (by norm_num : (2:ℂ) ≠ 0)).mp
  rw [mul_zero,two_mul]
  exact eq_neg_iff_add_eq_zero.mp h

theorem factor (h : C ⊔ D = localAlg R) (hc : Graded C) (hd : Graded D)
    (hs : Supercommute C D) (hx : X ∈ C) (hy : Y ∈ D) :
    normalizedTrace R (X * Y) = normalizedTrace R X * normalizedTrace R Y := by
  have c : C ≤ localAlg R := le_sup_left.trans h.le
  have d : D ≤ localAlg R := le_sup_right.trans h.le
  obtain ⟨E,he,O,ho,hE,hO,rfl⟩ := split d hd hy
  have hz := odd_zero c d hs (one_mem C) ho hO
  rw [one_mul] at hz
  rw [mul_add,normalizedTrace_add,normalizedTrace_add,odd_zero c d hs hx ho hO,hz,add_zero,add_zero,
    factor_even h hc hd hs hx he hE]

end Onsiteability.Cut
