import Onsiteability.SpareUnitary
import Onsiteability.RecodeCircuit

/-! # The same sitewise change on operators, circuits and onsite actions -/

noncomputable section
namespace Onsiteability

theorem ValidCircuit.change_slots {n t : Site → Region} {A : Finset Site} {L r : ℕ}
    {C : Circuit} {w : U} (h : ValidCircuit n A L r C) (hw : IsEven w.val)
    (hc : ∀ x ∈ A, Carries w (n x) (t x)) :
    ValidCircuit t A L r (recodeCircuit w C) := by
  refine ⟨by rw [recode_length]; exact h.1,?_⟩
  intro l hl
  obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hl
  constructor
  · rw [List.pairwise_map]
    exact (h.2 _ hk).1
  · intro g hg
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hg
    obtain ⟨e,p,s,y⟩ := (h.2 _ hk).2 a ha
    have m : a.support ⊆ A := Finset.coe_subset.mp p
    exact ⟨e,p,s,(Carries.aggregate (fun _ hi ↦ hc _ (m hi))).act_even hw y⟩

namespace Face.Bundle
variable {D L r : ℕ} {B : Type} [Finite B] [Nonempty B]

def single (L D d : ℕ) : Blocking L where
  anchor := torus L
  block x := {x}
  covers := by ext; simp
  separate := fun x _ y _ h ↦ by simp [h]
  rooted := fun _ _ ↦ Finset.mem_singleton_self _
  extra _ := device D d

theorem bounded (L D d : ℕ) (h : (device D d).dim ≤ r) : (single L D d).Bounded r := by
  refine fun x _ ↦ ⟨fun i hi j hj ↦ ?_,h⟩
  rw [Finset.mem_singleton.mp hi,Finset.mem_singleton.mp hj]
  exact Near.refl ..

theorem global (p : 0 < D) (B : Type) [Finite B] [Nonempty B] (L : ℕ) (c : Cell) :
    let b := single L D (Nat.card B)
    ∃ w : U, IsEven w.val ∧
      (∀ X ∈ localAlg ((torus L).sup c.net), conjugate w X = X) ∧
      ∀ x ∈ torus L, Reindexes w (spare D B x) (b.auxiliary x) ∧
        Reindexes w (recorded c D B x) (b.enlarged c x) ∧
        Carries w (recorded c D B x) (b.net c x) := by
  choose v hv t using unitary p B
  obtain ⟨w,m,y⟩ := local_product_action (geometric D B) (torus L) v hv
  have d : Disjoint ((torus L).sup (area D B)) ((torus L).sup c.net) :=
    Finset.disjoint_sup_left.mpr fun _ _ ↦ Finset.disjoint_sup_right.mpr fun _ _ ↦
      (fresh ..).symm
  have fixes := fun X hx ↦ m.fixes (Prod.disjoint_iff.mp d) (X := X) hx
  refine ⟨w,m.2,fixes,fun x hx ↦ ?_⟩
  have a := (t x).congr m.2 (fun X hX ↦ y x hx X
    (localAlg_mono (show spare D B x ≤ area D B x from le_trans le_sup_left le_sup_left) hX))
  have l := Reindexes.fixed (R := c.net x) m.2 (fun X hX ↦
    fixes X (localAlg_mono (Finset.le_sup hx) hX))
  have k := l.sup a (spare_fresh c D B x x) (Device.disjoint _ _ (Or.inr (by decide)))
  refine ⟨a,?_,?_⟩
  · rw [recorded_eq,Pi.sup_apply,Blocking.enlarged]
    simpa only [single,Finset.sup_singleton,Blocking.auxiliary,put] using k
  · rw [recorded_eq,Pi.sup_apply,Blocking.net,ite_eq_left (show x ∈ (single L D _).anchor from hx)]
    exact k.2.1

end Face.Bundle
end Onsiteability
