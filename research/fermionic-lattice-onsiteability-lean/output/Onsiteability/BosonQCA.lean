import Onsiteability.CommonExchange
import Onsiteability.SpreadProduct

/-! # Two-sided propagation at exactly the same scale under a local recoding -/

noncomputable section
namespace Onsiteability
open scoped Classical

variable {n t : Site → Region} {A : Finset Site} {r R : ℕ} {w u : U}

namespace BosonChange
theorem inverse (h : BosonChange w) : w⁻¹ = w := inv_eq_of_mul_eq_one_right h.1

theorem move (h : BosonChange w) (u : U) (X : Op) :
    conjugate (act w u) X = conjugate w (conjugate u (conjugate w X)) := by
  rw [act,h.inverse,conjugate_mul,conjugate_mul]

theorem spreads (h : BosonChange w) (gn : Geometric n) (gt : Geometric t)
    (f : ∀ x ∈ A, Carries w (n x) (t x)) (b : ∀ x ∈ A, Carries w (t x) (n x))
    (l : LocalEven (A.sup n) u) (v : Spreads n A r u) :
    Spreads t A r (act w u) := by
  intro x hx X hX
  let S := A.filter (close r x)
  have c : Carries w (S.sup n) (S.sup t) :=
    Carries.aggregate (fun i hi ↦ f _ (Finset.mem_filter.mp hi).1)
  refine ⟨S.sup t,gt.located_sup (fun _ hi ↦ (Finset.mem_filter.mp hi).2),?_⟩
  rw [h.move]
  exact c _ (v.nearby gn l hx _ (b _ hx _ hX))

theorem disk (h : BosonChange w) (gn : Geometric n) (gt : Geometric t)
    (f : ∀ x ∈ A, Carries w (n x) (t x)) (b : ∀ x ∈ A, Carries w (t x) (n x))
    (z : DiskQCA n A r u) : DiskQCA t A r (act w u) := by
  have v := z.1.localEven
  refine ⟨(h.maps_even (Carries.aggregate f) v).supported,h.spreads gn gt f b v z.2.1,?_⟩
  have e : (act w u)⁻¹ = act w u⁻¹ := by simp [act,mul_assoc]
  rw [e]
  exact h.spreads gn gt f b v.inv z.2.2

end BosonChange

namespace CommonDevice
variable {d : Cut} {D : Disk} {c : Cell}

theorem keep_spreads (h : Spreads (d.net D r c) d.inside R u) :
    Spreads (keep d D r c) (D.outer r) R u := by
  intro x _ X hx
  rw [keep] at hx
  split at hx
  · next h' => exact h x h' X hx
  · exact ⟨⊥,located_bot _,Carries.bottom _ _ hx⟩

theorem keep_disk (hd : d.Valid D r) (hr : r ≤ R)
    (h : DiskQCA ((d.retain D r).net D R c) d.inside R u) :
    DiskQCA (keep d D r c) (D.outer r) R u := by
  rw [d.retain_net D c hr] at h
  exact ⟨by rw [keep_total hd]; exact h.1,keep_spreads h.2.1,keep_spreads h.2.2⟩

end CommonDevice
end Onsiteability
