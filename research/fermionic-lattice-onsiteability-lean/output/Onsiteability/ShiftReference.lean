import Onsiteability.ShiftDevice
import Onsiteability.Reference

/-!
# Honest parity and invariant ray on the shift device

The same device also permits a site reference for the enlarged system.
The two representations need not agree on the ancillary factor.
-/

noncomputable section
namespace Onsiteability.Tangent.Carrier

variable {G B : Type} [Group G] [Group B] [Finite B] {e : Extension G B} {D : ℕ}

theorem reference_at (he : Central e) (p : 0 < D) (dv : Nat.card B ∣ D)
    (x : Site) {R : Region} (phys : ∀ a ∈ R.2, a.2.1 = 0) :
    ∃ v : G →* U, Onsite e (R ⊔ net D x) v ∧ Reference e (R ⊔ net D x) v := by
  obtain ⟨c,rfl⟩ := dv
  have hc := Nat.pos_of_mul_pos_left p
  have hn : 0 < Nat.card B := Nat.card_pos
  let M := R ⊔ Majorana.sites mode x
  let X := (x,2,Nat.card B - 1)
  have hm : ∀ a ∈ M.2, a.2.1 = 0 := by
    simpa [M,Majorana.sites,Majorana.port] using phys
  obtain ⟨k,hk,H⟩ := has_regular_padding he
  have levelX : level X = k := by change Nat.card B - 1 = k; omega
  have fresh : X ∉ (M ⊔ pure c 3 x).2 := by
    intro h
    rcases Finset.mem_union.mp h with l|l
    · exact (by decide : (2:ℕ) ≠ 0) (hm X l)
    · simp [pure,X] at l
  obtain ⟨V,hv,hr⟩ := H _ _ levelX fresh
  have eq : M ⊔ pure c 3 x ⊔ (∅,{X}) = M ⊔ pair (Nat.card B) c x := by
    change M ⊔ pure c 3 x ⊔ pure (Nat.card B) 2 x = _
    rw [sup_assoc,sup_comm (pure c 3 x),pair,Pi.sup_apply]
  rw [eq] at hv hr
  obtain ⟨w,l,f,b,t⟩ := swap hn hc x
  have hw : BosonChange w := ⟨f,_,l⟩
  have sep : Separate (pair (Nat.card B) c x ⊔ pure (Nat.card B*c) 1 x) M := by
    refine ⟨by simp [pair,pure],Finset.disjoint_left.mpr fun a ha h ↦ ?_⟩
    have z := hm a h
    simp [pair,pure] at ha
    rcases ha with rfl|rfl|rfl <;> contradiction
  have fix : Carries w M M := Carries.fixed fun _ hx ↦ l.fixes sep hx
  rw [split,← sup_assoc]
  exact ⟨_,hw.onsite (fix.sup b) rfl hv,hw.reference (fix.sup b) (fix.sup t) rfl hr⟩

theorem actions (he : Central e) (p : 0 < D) (dv : Nat.card B ∣ D) (c : Cell) :
    ∃ v R : Site → G →* U,
      (∀ x, Onsite e (net D x) (v x) ∧ Reference e (net D x) (v x)) ∧
      (∀ x, Onsite e (c.net x ⊔ net D x) (R x) ∧ Reference e (c.net x ⊔ net D x) (R x)) := by
  have h (x : Site) : ∃ v, Onsite e (net D x) v ∧ Reference e (net D x) v := by
    simpa using reference_at he p dv x (R := ⊥) (by simp)
  choose v hv using h
  choose R hr using fun x ↦ reference_at he p dv x (R := c.net x)
    (by simp [Cell.net,Device.region])
  exact ⟨v,R,hv,hr⟩

end Onsiteability.Tangent.Carrier
