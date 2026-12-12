import Onsiteability.SpareShape

/-! # A local change of coordinates also valid for a trivial quotient -/

noncomputable section
namespace Onsiteability.Face.Bundle
open Tangent Majorana

variable {D d : ℕ}

theorem modes (x : Site) :
    ∃ w, LocalEven (start x ⊔ finish x) w ∧ Reindexes w (start x) (finish x) := by
  have a : (x,2,0) ≠ ((x,1,1) : Address) := by simp
  obtain ⟨w,l,h⟩ := Reindexes.fermion a
  have b : Disjoint (port (x,2,0) ⊔ port (x,1,1)) (port (x,1,0)) := by
    simp [port,Prod.disjoint_iff]
  have k := Reindexes.fixed l.2 (fun _ hx ↦ l.fixes (Prod.disjoint_iff.mp b) hx)
  exact ⟨w,l.mono (sup_le_sup (show _ ≤ start x from le_sup_right) le_sup_right),
    k.sup h (by simp [port,Prod.disjoint_iff]) (by simp [port,Prod.disjoint_iff])⟩

theorem labels (p : 0 < D) (q : 0 < d) (x : Site) :
    ∃ w, LocalEven (boson D d x ⊔ Carrier.pure (D*d*d) 1 x ⊔ temporary D d x) w ∧
      Reindexes w (boson D d x) (Carrier.pure (D*d*d) 1 x) := by
  let a := Carrier.pure (D*d*d) 1 x
  let t := temporary D d x
  have b : states t = D*d*d := Carrier.size (by positivity) _ _
  have c : states a = D*d*d := Carrier.size (by positivity) _ _
  have l : Disjoint (boson D d x) t := by simp [t,temporary,boson,Carrier.pure,Prod.disjoint_iff]
  have k : Disjoint t a := by simp [t,a,temporary,Carrier.pure,Prod.disjoint_iff]
  obtain ⟨u,hu,i⟩ := Reindexes.bosons rfl rfl l ((size p q x).trans b.symm)
  obtain ⟨v,hv,j⟩ := Reindexes.bosons rfl rfl k (b.trans c.symm)
  exact ⟨v*u,(hv.mono (sup_le le_sup_right (le_trans le_sup_right le_sup_left))).mul
    (hu.mono (sup_le (le_trans le_sup_left le_sup_left) le_sup_right)),j.after i⟩

theorem unitary (p : 0 < D) (B : Type) [Finite B] [Nonempty B] (x : Site) :
    ∃ w, LocalEven (area D B x) w ∧ Reindexes w (spare D B x) (put D (Nat.card B) x) := by
  let d := Nat.card B
  let z := Carrier.pure (D*d*d) 1 x
  obtain ⟨w,l,h⟩ := modes x
  obtain ⟨u,m,k⟩ := labels p (Nat.card_pos (α := B)) x
  have b : Disjoint (start x ⊔ finish x) (boson D d x ⊔ z ⊔ temporary D d x) := by
    simp [start,finish,port,boson,z,temporary,Carrier.pure,Prod.disjoint_iff]
  rw [area,Pi.sup_apply,Pi.sup_apply,raw,target]
  have f := (l.mono (sup_le_sup le_sup_left le_sup_left)).mono
    (show start x ⊔ boson D d x ⊔ (finish x ⊔ z) ≤
      start x ⊔ boson D d x ⊔ (finish x ⊔ z) ⊔ temporary D d x from le_sup_left)
  have g := m.mono (sup_le_sup
    (show boson D d x ⊔ z ≤ start x ⊔ boson D d x ⊔ (finish x ⊔ z) from
      sup_le_sup le_sup_right le_sup_right) le_rfl)
  have H := h.congr (f.mul g).2 (fun X hx ↦ by
    rw [conjugate_mul,m.fixes (Prod.disjoint_iff.mp (b.symm.mono_right le_sup_left)) hx])
  have K := k.congr (f.mul g).2 (fun X hx ↦ by
    rw [(l.commute m (Prod.disjoint_iff.mp b)).eq,conjugate_mul,l.fixes
      (Prod.disjoint_iff.mp (b.mono_right (le_trans le_sup_left le_sup_left))) hx])
  exact ⟨w*u,f.mul g,H.sup K (b.mono le_sup_left (le_trans le_sup_left le_sup_left))
    (b.mono le_sup_right (le_trans le_sup_right le_sup_left))⟩

end Onsiteability.Face.Bundle
