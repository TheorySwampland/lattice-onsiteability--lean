import Onsiteability.ParitySwitch

/-!
# Balancing the grading on both sides of a matrix alignment

The intermediate unitaries need not be homogeneous. Their final composite
fixes the full parity and is one even gate supported in the enlarged band.
-/

noncomputable section
namespace Onsiteability.Cut

variable {C D : Algebra} {R A B : Region} {p w : U}

theorem even_of_fixed (hw : w.val ∈ localAlg R)
    (h : conjugate w (regionParity R).val = (regionParity R).val) : LocalEven R w := by
  refine ⟨hw,?_⟩
  rw [IsEven,← regionParity_conjugate hw]
  exact ad_fixed (fixed_commute h).symm

theorem InternalParity.balance (c : C ≤ localAlg R) (h : InternalParity C p)
    (ra : Disjoint R A) (rb : Disjoint (R ⊔ A) B) (a : A.1.Nonempty) (b : B.1.Nonempty) :
    ∃ z : U, z.val ∈ localAlg (R ⊔ A ⊔ B) ∧ image z (C ⊔ localAlg A) = C ⊔ localAlg A ∧
      conjugate z (regionParity (R ⊔ A ⊔ B)).val = (regionParity A).val * (regionParity B).val := by
  obtain ⟨u,mu,eu⟩ := h.first_switch c ra a B
  obtain ⟨v,mv,fv,ev⟩ := h.second_switch c ra rb b
  have e : p.val * (regionParity R * p).val = (regionParity R).val :=
    congrArg (fun s : U ↦ s.val) (show p * (regionParity R * p) = regionParity R by
      rw [← mul_assoc,(h.localEven c).commutes_parity.symm.eq,mul_assoc,h.square,mul_one])
  have f : (regionParity R).val * (regionParity (R ⊔ A ⊔ B)).val =
      (regionParity A).val * (regionParity B).val :=
    congrArg (fun s : U ↦ s.val)
      (show regionParity R * regionParity (R ⊔ A ⊔ B) = regionParity A * regionParity B by
        rw [regionParity_sup rb,regionParity_sup ra,← mul_assoc,← mul_assoc,regionParity_square,one_mul])
  refine ⟨v*u,mul_mem mv (localAlg_mono le_sup_left (join_le c A mu)),?_,?_⟩
  · rw [image_mul,image_inner mu,image_fixed fv]
  · rw [conjugate_mul,eu,map_mul,fv _ ((show C ≤ C ⊔ localAlg A from le_sup_left) h.mem),
      ev,← mul_assoc,e,f]

theorem stabilize_alignment (ra : Disjoint R A) (rb : Disjoint (R ⊔ A) B)
    (a : A.1.Nonempty) (b : B.1.Nonempty)
    (c : C ≤ localAlg R) (d : D ≤ localAlg R) (hc : Graded C) (hd : Graded D)
    {q : U} (hp : InternalParity C p) (hq : InternalParity D q)
    (hw : w.val ∈ localAlg R) (e : image w C = D) :
    ∃ z : U, LocalEven (R ⊔ A ⊔ B) z ∧ image z (C ⊔ localAlg A) = D ⊔ localAlg A := by
  obtain ⟨x,mx,fx,ex⟩ := hp.balance c ra rb a b
  obtain ⟨y,my,fy,ey⟩ := hq.balance d ra rb a b
  let u := carry ra w
  have mu := localAlg_mono (show R ⊔ A ≤ R ⊔ A ⊔ B from le_sup_left) (carry_mem ra hw)
  have mu' : (y⁻¹ * u * x).val ∈ localAlg (R ⊔ A ⊔ B) :=
    mul_mem (mul_mem (star_mem my) mu) mx
  refine ⟨y⁻¹*u*x,even_of_fixed mu' ?_,?_⟩
  · rw [conjugate_mul,ex,conjugate_mul,show u = carry ra w from rfl,
      carry_parities ra rb hw,← ey,← conjugate_mul,inv_mul_cancel,conjugate_one]
  · have h' := image_inverse y (D ⊔ localAlg A)
    rw [fy] at h'
    rw [image_mul,fx,image_mul,show u = carry ra w from rfl,carry_image ra hw c d hc hd e,h']

end Onsiteability.Cut
