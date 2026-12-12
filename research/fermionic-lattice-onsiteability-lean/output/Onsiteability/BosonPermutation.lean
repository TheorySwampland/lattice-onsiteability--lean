import Onsiteability.RimIndex

/-! # Realize a whole permutation of equal-dimensional bosonic factors -/

noncomputable section
namespace Onsiteability
open Cut

variable {A : Finset Site} {t : Site → Region}

theorem boson_swap (g : Geometric t) (f : ∀ i, (t i).1 = ∅) (x y : ↥A)
    (e : x ≠ y) (s : states (t x.val) = states (t y.val)) :
    ∃ u : U, LocalEven (A.sup t) u ∧ Permutes A t u (Equiv.swap x y) := by
  have d := g.separated x.val y.val (fun h ↦ e (Subtype.ext h))
  obtain ⟨u,loc,h,a,b⟩ := exchange_boson (f _) (f _) d s
  have v : u⁻¹ = u := inv_eq_of_mul_eq_one_right h
  refine ⟨u,loc.mono (sup_le (Finset.le_sup x.property) (Finset.le_sup y.property)),fun z ↦ ?_⟩
  by_cases p : z = x
  · subst z
    rw [Equiv.swap_apply_left]
    exact le_antisymm (image_le a) (le_image (by rw [v]; exact b))
  by_cases q : z = y
  · subst z
    rw [Equiv.swap_apply_right]
    exact le_antisymm (image_le b) (le_image (by rw [v]; exact a))
  rw [Equiv.swap_apply_of_ne_of_ne p q]
  have sep : Disjoint (t x.val ⊔ t y.val) (t z.val) :=
    disjoint_sup_left.mpr ⟨g.separated _ _ (fun h ↦ p (Subtype.ext h.symm)),
      g.separated _ _ (fun h ↦ q (Subtype.ext h.symm))⟩
  exact image_fixed (fun _ hx ↦ loc.fixes (Prod.disjoint_iff.mp sep) hx)

theorem boson_permutation (g : Geometric t) (f : ∀ i, (t i).1 = ∅) {d : ℕ}
    (sz : ∀ i, states (t i) = d) (σ : Equiv.Perm (↥A)) :
    ∃ u : U, LocalEven (A.sup t) u ∧ Permutes A t u σ := by
  classical
  induction σ using Equiv.Perm.swap_induction_on with
  | one => exact ⟨1,LocalEven.one _,Permutes.identity A t⟩
  | swap_mul _ x y h ih =>
    obtain ⟨u,l,k⟩ := ih
    obtain ⟨v,m,j⟩ := boson_swap g f x y h ((sz _).trans (sz _).symm)
    exact ⟨v*u,m.mul l,j.mul k⟩

namespace Tangent
variable {n : ℕ}

theorem boson_shift (h : Geometric t) (f : ∀ i, (t i).1 = ∅) {d : ℕ}
    (sz : ∀ i, states (t i) = d) (pn : 0 < n) (hn : threshold 8 ≤ n) :
    ∃ u : U, LocalEven ((rim n).sup t) u ∧ Permutes (rim n) t u (step n) ∧
      Bidirectional t (rim n) 1 u ∧ (belt n 1 h pn).Range u 8 ∧
      ∀ a, (belt n 1 h pn).flow u 8 a = (d:ℚ)^2 := by
  obtain ⟨u,l,k⟩ := boson_permutation h f sz (step n)
  exact ⟨u,l,k,k.propagation h l step_near,shift_range h pn hn l k,fun a ↦
    (shift_flow h pn hn l k a).trans (by rw [sz])⟩

end Tangent
end Onsiteability
