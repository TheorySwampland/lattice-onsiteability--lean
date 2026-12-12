import Onsiteability.BlockSign

/-!
# Correcting the parity sign at one end of a bond

Only an even bilinear of two Majoranas may be used. Each adjacent block
is preserved, and the sign at the other end can be handled at the next step.
-/

noncomputable section
namespace Onsiteability.Cut

variable {A B : Region} {u v : U}

theorem Normalizes.odd_external (h : Disjoint A B)
    (hu : u.val ∈ localAlg A) (ho : IsOdd u.val) : Normalizes u B := by
  have e (X : Op) (hx : X ∈ localAlg B) : conjugate u X = grade X := by
    rw [conjugate_apply,((local_pair h.symm) _ hu _ hx).2 ho,mul_assoc,u.property.2,mul_one]
  ext X
  rw [mem_image]
  constructor
  · rintro ⟨Y,hy,rfl⟩
    rw [e Y hy]
    exact graded_local B Y hy
  · intro hx
    exact ⟨_,graded_local B X hx,(e _ (graded_local B X hx)).trans (twice hx)⟩

theorem ParitySign.reverse (h : ParitySign u B) :
    conjugate u⁻¹ (regionParity B).val = conjugate u (regionParity B).val := by
  have e : conjugate u⁻¹ (conjugate u (regionParity B).val) = (regionParity B).val := by
    rw [← conjugate_mul,inv_mul_cancel,conjugate_one]
  rcases h with h|h
  · rw [h] at e ⊢
    exact e
  · rw [h,map_neg] at e
    rw [h]
    exact neg_eq_iff_eq_neg.mp e

theorem majorana_flips {x : Address} (hx : x ∈ A.1) :
    conjugate (majorana x) (regionParity A).val = -(regionParity A).val := by
  rw [conjugate_apply,parity_anti (majorana_mem hx) (majorana_odd x),neg_mul,
    mul_assoc,(majorana x).property.2,mul_one]

theorem bond (h : Disjoint A B) (a : A.1.Nonempty) (b : B.1.Nonempty) :
    ∃ t, LocalEven (A ⊔ B) t ∧ Normalizes t A ∧ Normalizes t B ∧
      conjugate t (regionParity B).val = -(regionParity B).val := by
  obtain ⟨x,hx⟩ := a
  obtain ⟨y,hy⟩ := b
  have mx := majorana_mem (R := A) hx
  have my := majorana_mem (R := B) hy
  have e := Normalizes.odd_external h mx (majorana_odd x)
  have f := Normalizes.odd_external h.symm my (majorana_odd y)
  have i : Normalizes (majorana x) A := image_inner mx
  have j : Normalizes (majorana y) B := image_inner my
  have g := pair_local (R := A ⊔ B)
    ((show A ≤ A ⊔ B from le_sup_left).1 hx) ((show B ≤ A ⊔ B from le_sup_right).1 hy)
  refine ⟨pairGate x y,g,i.mul f,e.mul j,?_⟩
  rw [pairGate,conjugate_mul,majorana_flips hy,map_neg,
    ad_fixed (parity_external h.symm mx).symm]

theorem bond_choice (h : Disjoint A B) (a : A.1.Nonempty) (b : B.1.Nonempty)
    (hu : ParitySign u B) (hv : ParitySign v B) :
    ∃ t, LocalEven (A ⊔ B) t ∧ Normalizes t A ∧ Normalizes t B ∧
      conjugate (t*u) (regionParity B).val = conjugate v (regionParity B).val := by
  by_cases e : conjugate u (regionParity B).val = conjugate v (regionParity B).val
  · exact ⟨1,LocalEven.one _,Normalizes.one _,Normalizes.one _,by rw [one_mul,e]⟩
  obtain ⟨t,ht,ta,tb,te⟩ := bond h a b
  refine ⟨t,ht,ta,tb,?_⟩
  rw [conjugate_mul]
  rcases hu with hu|hu <;> rcases hv with hv|hv
  · exact (e (hu.trans hv.symm)).elim
  · rw [hu,hv,te]
  · rw [hu,hv,map_neg,te,neg_neg]
  · exact (e (hu.trans hv.symm)).elim

end Onsiteability.Cut
