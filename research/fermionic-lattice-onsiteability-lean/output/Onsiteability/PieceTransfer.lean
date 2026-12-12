import Onsiteability.LinkedResidue

/-!
# Transport a component without a map between external complements

Only the named local algebra, its parity and the induced action must
be carried to the new volume. The actual translated unitary can be used
as the component even when the destination chooser picks another phase.
-/

noncomputable section
namespace Onsiteability

variable {R S A B : Region} {u v x w : U} {b : Bit}

theorem Piece.of_corrected (n : Cut.Normalizes u R) (d : Disjoint R S)
    (l : LocalEven (R ⊔ S) u) (a : LocalDegree R x b)
    (f : Cut.AgreesOn u (x * parityPower (regionParity R) b) R) : Piece R S u x b := by
  obtain ⟨y,c,k⟩ := n.piece d l
  let P := parityPower (regionParity R) b
  have p : LocalEven R P := OddEndpoint.power_local (regionParity_local R) b
  have e := (k.degree d).congr (a.2.mul (EndDegree.even p)) f
  rw [mul_one] at e
  subst c
  have z : Cut.AgreesOn x y R := by
    intro X hx
    have m := p.inv.ad_mem hx
    have u := (f _ m).symm.trans (k.corrected d l _ m)
    change conjugate (x*P) (conjugate P⁻¹ X) = conjugate (y*P) (conjugate P⁻¹ X) at u
    rwa [← conjugate_mul,← conjugate_mul,mul_inv_cancel_right,mul_inv_cancel_right] at u
  obtain ⟨s,e,_⟩ := a.scalar_difference k.1 z
  rw [e]
  exact k.rephase s

theorem Piece.transfer (h : Piece R S u x b) (d : Disjoint R S) (l : LocalEven (R ⊔ S) u)
    (p : Reindexes w R A) (f : Cut.AgreesOn (act w u) v A)
    (n : Cut.Normalizes v A) (q : Disjoint A B) (t : LocalEven (A ⊔ B) v) :
    Piece A B v (act w x) b := by
  have a := h.1.transport (Cut.preserves_even p.1) p.2.1
  have c := p.agrees (h.corrected d l)
  rw [act_mul,OddEndpoint.power_act,p.2.2.2] at c
  exact of_corrected n q t a fun X hx ↦ (f X hx).symm.trans (c X hx)

theorem Piece.transfer_same (h : Piece R S u x b) (d : Disjoint R S)
    (l : LocalEven (R ⊔ S) u) (f : Cut.AgreesOn u v R)
    (n : Cut.Normalizes v R) (q : Disjoint R B) (t : LocalEven (R ⊔ B) v) :
    Piece R B v x b :=
  of_corrected n q t h.1 fun X hx ↦ (f X hx).symm.trans (h.corrected d l X hx)

end Onsiteability
