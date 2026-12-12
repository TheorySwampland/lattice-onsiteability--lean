import Onsiteability.SubParity
import Onsiteability.Majorana

/-!
# Two parity changes at a stabilized matrix factor

The first change is internal to the enlarged factor. The second fixes
that factor pointwise. They use one Majorana in each ancillary region.
-/

noncomputable section
namespace Onsiteability.Cut

variable {C D : Algebra} {R A B : Region} {p s t : U} {Z : Op}

theorem commute_join (c : ∀ X ∈ C, Commute Z X) (d : ∀ X ∈ D, Commute Z X) :
    ∀ X ∈ C ⊔ D, Commute Z X := by
  intro X hx
  suffices Crosses (StarAlgEquiv.refl ℂ Op) Z X from this.1
  apply crosses_adjoin _ _ _ (le_adjoin C D hx)
  rintro Y (hy|hy)
  · exact Crosses.of_commute _ (c Y hy) (c _ (star_mem hy))
  · exact Crosses.of_commute _ (d Y hy) (d _ (star_mem hy))

theorem Switch.changes_parity (g : Switch s t) (hs : LocalEven R s) (ht : t.val ∈ localAlg R)
    (ho : IsOdd t.val) :
    conjugate g.gate (regionParity R).val = s.val * (regionParity R).val := by
  apply g.toggle (parity_comm hs.1 hs.2).symm
  rw [parity_pass ht,ho,neg_mul]

theorem join_le (c : C ≤ localAlg R) (A : Region) :
    C ⊔ localAlg A ≤ localAlg (R ⊔ A) := (sup_le_sup c le_rfl).trans (local_sup R A).le

namespace InternalParity
variable (c : C ≤ localAlg R) (h : InternalParity C p)
  (ra : Disjoint R A) (rb : Disjoint (R ⊔ A) B)
include c h ra

theorem first_switch (a : A.1.Nonempty) (B : Region) :
    ∃ u : U, u.val ∈ C ⊔ localAlg A ∧
      conjugate u (regionParity (R ⊔ A ⊔ B)).val = p.val * (regionParity (R ⊔ A ⊔ B)).val := by
  obtain ⟨x,hx⟩ := a
  have m := majorana_mem (R := A) hx
  have e : Commute p (majorana x) := Subtype.ext (external ra (c h.mem) h.even m).eq
  let g : Switch p (majorana x) := ⟨h.square,majorana_self x,e⟩
  have v : (R ⊔ A) ≤ R ⊔ A ⊔ B := le_sup_left
  exact ⟨g.gate,g.mem ((show C ≤ C ⊔ localAlg A from le_sup_left) h.mem)
    ((show localAlg A ≤ C ⊔ localAlg A from le_sup_right) m),
    g.changes_parity ((h.localEven c).mono (le_sup_left.trans v))
      (localAlg_mono (le_sup_right.trans v) m) (majorana_odd _)⟩

theorem remainder_joint :
    ∀ X ∈ C ⊔ localAlg A, Commute (regionParity R * p).val X :=
  commute_join (h.remainder_commute c)
    (fun _ hx ↦ external ra (h.remainder c).1 (h.remainder c).2 hx)

include rb in
theorem second_switch (b : B.1.Nonempty) :
    ∃ u : U, u.val ∈ localAlg (R ⊔ A ⊔ B) ∧
      (∀ X ∈ C ⊔ localAlg A, conjugate u X = X) ∧
      conjugate u (regionParity (R ⊔ A ⊔ B)).val =
        (regionParity R * p).val * (regionParity (R ⊔ A ⊔ B)).val := by
  obtain ⟨x,hx⟩ := b
  let q := regionParity R * p
  let l := p * regionParity A
  let t := l * majorana x
  have hq : LocalEven (R ⊔ A) q := (h.remainder c).mono le_sup_left
  have hl : InternalParity (C ⊔ localAlg A) l := h.joint c ra
  have hl' := hl.localEven (join_le c A)
  have m := majorana_mem (R := B) hx
  have e : Commute l (majorana x) := Subtype.ext (external rb hl'.1 hl'.2 m).eq
  have k : Commute q l := Subtype.ext (h.remainder_joint c ra _ hl.mem).eq
  have j : Commute q (majorana x) := Subtype.ext (external rb hq.1 hq.2 m).eq
  let g : Switch q t := ⟨h.remainder_square c,involution_product hl.square (majorana_self _) e,
    k.mul_right j⟩
  have mt : t.val ∈ localAlg (R ⊔ A ⊔ B) :=
    mul_mem (localAlg_mono le_sup_left hl'.1) (localAlg_mono le_sup_right m)
  have ot : IsOdd t.val := odd_product hl.even (majorana_odd x)
  refine ⟨g.gate,g.mem (hq.mono le_sup_left).1 mt,fun X hx ↦ ?_,
    g.changes_parity (hq.mono le_sup_left) mt ot⟩
  exact g.fixed (h.remainder_joint c ra X hx)
    (hl.twist_commute (join_le c A) rb m (majorana_odd x) X hx)

end InternalParity
end Onsiteability.Cut
