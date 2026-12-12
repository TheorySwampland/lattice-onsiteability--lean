import Onsiteability.DeviceRelabel
import Onsiteability.Grid

/-! # Even implementations of periodic site translations on actual registers -/

noncomputable section
namespace Onsiteability.Relabel
open scoped Classical

def move (L : ℕ) (z x : Site) := wrap L (x+z)

variable {L : ℕ} {z x y : Site}

theorem member (p : 0 < L) (z x : Site) : move L z x ∈ torus L := wrap_mem p _

theorem add (L : ℕ) (z y x : Site) : move L z (move L y x) = move L (y+z) x := by
  rw [move,move,wrap_add_wrap,add_assoc]
  rfl

theorem undo (z : Site) (h : x ∈ torus L) : move L (-z) (move L z x) = x := by
  rw [add,add_neg_cancel,move,add_zero,wrap_of_mem h]

theorem injective (z : Site) (a : x ∈ torus L) (b : y ∈ torus L)
    (h : move L z x = move L z y) : x = y := by
  have k := congrArg (move L (-z)) h
  rwa [undo z a,undo z b] at k

def perm (p : 0 < L) (z : Site) : Equiv.Perm (↥(torus L)) where
  toFun i := ⟨move L z i.val,member p _ _⟩
  invFun i := ⟨move L (-z) i.val,member p _ _⟩
  left_inv i := Subtype.ext (undo z i.property)
  right_inv i := Subtype.ext (by simpa using undo (-z) i.property)

theorem order (p : 0 < L) (z : Site) :
    ((torus L).toList.map (move L z)).Perm (torus L).toList := by
  have h := Finset.nodup_toList (torus L)
  refine (List.perm_ext_iff_of_nodup (h.map_on (fun _ hi _ hj ↦
    injective z (Finset.mem_toList.mp hi) (Finset.mem_toList.mp hj))) h).mpr fun i ↦ ?_
  rw [List.mem_map,Finset.mem_toList]
  constructor
  · rintro ⟨x,_,rfl⟩
    exact member p _ _
  intro hi
  exact ⟨_,Finset.mem_toList.mpr (member p (-z) i),by simpa using undo (-z) hi⟩

theorem wrapped (L : ℕ) (z x : Site) : move L z (wrap L x) = move L z x :=
  wrap_add_wrap _ _ _

theorem shift_wrap {q : ℕ} (dvd : q ∣ L) (x z : Site) :
    move L (shift q (wrap (L/q) z)) x = move L (shift q z) x := by
  obtain ⟨k,hk⟩ := wrap_eq_add (L/q) z
  conv_rhs => rw [hk,shift_add,← shift_mul,Nat.mul_div_cancel' dvd]
  rw [move,move,← add_assoc,wrap_add_period]

theorem cell_at {c : Cell} (dvd : c.q ∣ L) (z x : Site) :
    c.device (move L (shift c.q z) x) = c.device x := by
  obtain ⟨k,hk⟩ := wrap_eq_add L (x+shift c.q z)
  have u := congrArg c.device hk
  have t : shift L k = shift c.q (shift (L/c.q) k) := by rw [← shift_mul,Nat.mul_div_cancel' dvd]
  rw [t,c.periodic,c.periodic] at u
  exact u.symm

def Transports (c : Cell) (d : Device) (L : ℕ) (z : Site) (u : U) : Prop :=
  IsEven u.val ∧ ∀ x ∈ torus L,
    Moves u (c.device x) 0 x (move L z x) ∧ Moves u d 1 x (move L z x)

theorem transport (p : 0 < L) (c : Cell) (d : Device) (z : Site) :
    ∃ u, Transports c d L z u := by
  let K := (torus L).biUnion fun i ↦ slots (c.device i) 0 ∪ slots d 1
  obtain ⟨u,l,h⟩ := per_slot K (perm p z)
  refine ⟨u,l.2,fun i hi ↦ ⟨fun a ha ↦ ?_,fun a ha ↦ ?_⟩⟩
  · exact h a (Finset.mem_biUnion.mpr ⟨i,hi,Finset.mem_union_left _ ha⟩) ⟨i,hi⟩
  · exact h a (Finset.mem_biUnion.mpr ⟨i,hi,Finset.mem_union_right _ ha⟩) ⟨i,hi⟩

end Onsiteability.Relabel
