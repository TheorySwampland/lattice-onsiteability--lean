import Onsiteability.RecordedProduct
import Onsiteability.ModeExchange

/-!
# Changing one physical slot inside a larger auxiliary algebra

Both directions and the exact parity are carried. An even operator with
the same action on the source does the same job on the target.
-/

noncomputable section
namespace Onsiteability
namespace Reindexes
variable {u w : U} {R S T : Region}

theorem congr (h : Reindexes u R S) (e : IsEven w.val) (a : Cut.AgreesOn w u R) :
    Reindexes w R S := by
  refine ⟨e,fun X hx ↦ ?_,fun X hx ↦ ?_,?_⟩
  · rw [a _ hx]
    exact h.2.1 X hx
  · have y := a _ (h.2.2.1 X hx)
    rw [← conjugate_mul u u⁻¹,mul_inv_cancel,conjugate_one] at y
    have k := congrArg (conjugate w⁻¹) y
    rw [← conjugate_mul,inv_mul_cancel,conjugate_one] at k
    rw [← k]
    exact h.2.2.1 X hx
  · apply Subtype.ext
    rw [act_val,a _ (regionParity_local R).1,← act_val,h.2.2.2]

theorem fixed (e : IsEven w.val) (a : ∀ X ∈ localAlg R, conjugate w X = X) :
    Reindexes w R R := by
  have y : Reindexes 1 R R :=
    ⟨(LocalEven.one R).2,Carries.fixed (fun _ _ ↦ conjugate_one _),
      by rw [inv_one]; exact Carries.fixed (fun _ _ ↦ conjugate_one _),by simp [act]⟩
  exact y.congr e (fun X b ↦ (a X b).trans (conjugate_one X).symm)

theorem after (h : Reindexes w S T) (k : Reindexes u R S) : Reindexes (w*u) R T := by
  refine ⟨?_,fun X hx ↦ ?_,fun X hx ↦ ?_,?_⟩
  · change grade (w.val * u.val) = _
    rw [map_mul,h.1,k.1]
    rfl
  · rw [conjugate_mul]
    exact h.2.1 _ (k.2.1 X hx)
  · rw [mul_inv_rev,conjugate_mul]
    exact k.2.2.1 _ (h.2.2.1 X hx)
  · rw [← act_act,k.2.2.2,h.2.2.2]

theorem bosons (a : R.1 = ∅) (b : S.1 = ∅) (d : Disjoint R S) (p : states R = states S) :
    ∃ u, LocalEven (R ⊔ S) u ∧ Reindexes u R S := by
  obtain ⟨u,l,i,h,k⟩ := exchange_boson a b d p
  exact ⟨u,l,l.2,h,by rwa [show u⁻¹ = u from (eq_inv_of_mul_eq_one_left i).symm],
    by rw [parity_bosonic a,parity_bosonic b,act_one]⟩

open Majorana

theorem port_carries {x y : Address} (h : conjugate w (create x) = create y) :
    Carries w (port x) (port y) := by
  have l : localAlg (port x) ≤ (localAlg (port y)).comap (conjugate w).toStarAlgHom := by
    refine StarAlgebra.adjoin_le ?_
    rintro _ (⟨a,ha,rfl⟩|⟨a,ha,j,k,rfl⟩)
    · obtain rfl := Finset.mem_singleton.mp ha
      change conjugate w (create a) ∈ localAlg (port _)
      rw [h]
      exact create_mem (by simp [port])
    exact (Finset.notMem_empty _ ha).elim
  exact fun _ hx ↦ l hx

theorem fermion {x y : Address} (d : x ≠ y) :
    ∃ u, LocalEven (port x ⊔ port y) u ∧ Reindexes u (port x) (port y) := by
  obtain ⟨u,l,h,_⟩ := exchange d
  have k : conjugate u⁻¹ (create y) = create x := by
    rw [← h,← conjugate_mul,inv_mul_cancel,conjugate_one]
  refine ⟨u,l,l.2,port_carries h,port_carries k,?_⟩
  simp only [port,regionParity,Finset.toList_singleton,List.map_singleton,List.prod_singleton]
  apply Subtype.ext
  rw [act_val]
  change conjugate u (1 - occupied x - occupied x) = _
  rw [occupied,map_sub,map_sub,map_one,map_mul,map_star,h]
  rfl

end Reindexes
end Onsiteability
