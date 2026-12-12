import Onsiteability.BosonPermutation
import Onsiteability.MajoranaShift
import Onsiteability.Subcircle

/-!
# Extend a finite QCA by the identity on arbitrary site factors

The new factors may include fermions at a site used by the old map.
The even support of the implementer makes the action on each of those
factors exactly trivial. The propagation bound does not grow.
-/

namespace Onsiteability
open scoped Classical
open CircleNet

variable {n t : Site → Region} {A B : Finset Site} {u : U} {j : ℕ}

theorem Geometric.center (g : Geometric t) (x : Site) {R : Region} (h : R ≤ t x) :
    Located (close j x) R := by
  have e : close j x x := by simp [close]
  exact ⟨fun _ ha ↦ ((g x).1 _ (h.1 ha)).symm ▸ e,
    fun _ ha ↦ ((g x).2 _ (h.2 ha)).symm ▸ e⟩

theorem Spreads.extend (h : Spreads n A j u) (l : LocalEven (A.sup n) u)
    (gn : Geometric n) (gt : Geometric t) (le : ∀ i, n i ≤ t i) :
    Spreads t B j u := by
  intro x _ X hX
  by_cases m : x ∈ A
  · let R := rest (t x) (n x)
    have sub : R ≤ t x := ⟨Finset.sdiff_subset,Finset.sdiff_subset⟩
    have d : Disjoint (A.sup n) R := by
      refine Finset.disjoint_sup_left.mpr fun i _ ↦ ?_
      by_cases e : i = x
      · subst i
        exact rest_disjoint _ _
      exact (gt.separated i x e).mono (le i) sub
    have fixed : Carries u R R := Carries.fixed fun _ hx ↦ l.fixes (Prod.disjoint_iff.mp d) hx
    have e : n x ⊔ R = t x := by
      simpa only [inf_eq_right.mpr (le x)] using split_rest (t x) (n x)
    have z := (h.nearby gn l m).sup fixed
    rw [e] at z
    have near : Located (close j x) ((A.filter (close j x)).sup n) :=
      gn.located_sup fun _ hi ↦ (Finset.mem_filter.mp hi).2
    exact ⟨_,near.sup (gt.center x sub),z _ hX⟩
  · have d : Disjoint (A.sup n) (t x) := Finset.disjoint_sup_left.mpr fun i hi ↦
      (gt.separated i x (fun e ↦ m (e ▸ hi))).mono_left (le i)
    rw [l.fixes (Prod.disjoint_iff.mp d) hX]
    exact ⟨_,gt.center x le_rfl,hX⟩

theorem Bidirectional.extend (h : Bidirectional n A j u) (gn : Geometric n) (gt : Geometric t)
    (le : ∀ i, n i ≤ t i) (sub : A ⊆ B) : Bidirectional t B j u :=
  ⟨h.localEven.mono ((Finset.sup_mono sub).trans (Finset.sup_mono_fun fun i _ ↦ le i)),
    h.forward.extend h.localEven gn gt le,h.backward.extend h.localEven.inv gn gt le⟩

end Onsiteability
