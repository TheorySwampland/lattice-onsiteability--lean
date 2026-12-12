import Onsiteability.GridMesh

/-!
# Comparison of local conjugations through one change of coordinates

All regions in the hypotheses refer to the source system. Only the
forward operator of a composed map has to follow the enlarged cone.
-/

noncomputable section
namespace Onsiteability

def Interlaces (w u v : U) (R : Region) :=
  ∀ X ∈ localAlg R, conjugate w (conjugate u X) = conjugate v (conjugate w X)

namespace Interlaces
variable {u v w a b : U} {R S : Region}

theorem iff_agree : Interlaces w u v R ↔ Cut.AgreesOn (w*u) (v*w) R := by
  simp only [Interlaces,Cut.AgreesOn,conjugate_mul]

theorem sup (h : Interlaces w u v R) (k : Interlaces w u v S) :
    Interlaces w u v (R ⊔ S) :=
  iff_agree.mpr ((iff_agree.mp h).sup (iff_agree.mp k))

theorem aggregate {A : Finset Site} {t : Site → Region}
    (h : ∀ x ∈ A, Interlaces w u v (t x)) : Interlaces w u v (A.sup t) :=
  iff_agree.mpr (Cut.AgreesOn.aggregate fun i hi ↦ iff_agree.mp (h i hi))

theorem mono (h : Interlaces w u v S) (e : R ≤ S) : Interlaces w u v R :=
  fun X hx ↦ h X (localAlg_mono e hx)

theorem of_act (e : act w u = v) (R : Region) : Interlaces w u v R := by
  rw [← e]
  intro X _
  rw [conjugate_act,← conjugate_mul w⁻¹ w,inv_mul_cancel,conjugate_one]

theorem compose (h : Interlaces w u v S) (k : Interlaces w a b R) (q : Carries a R S) :
    Interlaces w (u*a) (v*b) R := by
  intro X hx
  rw [conjugate_mul,conjugate_mul,h _ (q _ hx),k _ hx]

theorem inv (h : Interlaces w u v S) (m : Carries u⁻¹ R S) : Interlaces w u⁻¹ v⁻¹ R := by
  intro X hx
  have e := h _ (m X hx)
  rw [← conjugate_mul u u⁻¹,mul_inv_cancel,conjugate_one] at e
  rw [e,← conjugate_mul v⁻¹ v,inv_mul_cancel,conjugate_one]

theorem replace (h : Interlaces w u v R) (l : Cut.AgreesOn a u R)
    (k : Cut.AgreesOn b v S) (m : Carries w R S) : Interlaces w a b R := by
  intro X hx
  rw [l X hx,k _ (m X hx),h X hx]

theorem moved (h : Interlaces w u v R) (m : Carries w⁻¹ S R) :
    Cut.AgreesOn (act w u) v S := by
  intro X hx
  rw [conjugate_act,h _ (m X hx),← conjugate_mul w w⁻¹,mul_inv_cancel,conjugate_one]

theorem twist (h : Interlaces w u v R) (k : Interlaces w a b R)
    (p : Carries u⁻¹ R R) (q : Carries a R R) : Interlaces w (act u a) (act v b) R := by
  intro X hx
  rw [conjugate_act,conjugate_act,h _ (q _ (p _ hx)),k _ (p _ hx),h.inv p X hx]

end Interlaces
end Onsiteability
