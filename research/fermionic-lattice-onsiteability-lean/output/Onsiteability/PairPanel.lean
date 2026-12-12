import Onsiteability.PhysicalWord

/-! # Control each physical pair by one bit and retain the same order under masking -/

noncomputable section
namespace Onsiteability

open Density.Texture SignWord
open scoped Classical

namespace Resolution
variable {I : Type} [Fintype I] {R S : Region} {p : Resolution R I} {u : U}

def binary (c : ∀ i, Commute u.val (p.P i)) (f : I → F₂) :=
  select (powered (f := fun _ : Unit ↦ u) (i := ()) c (fun j _ ↦ f j))

theorem binary_right (c : ∀ i, Commute u.val (p.P i)) (f : I → F₂) (i : I) :
    OnColumn (p.P i) (binary c f) (parityPower u (Multiplicative.ofAdd (f i))) :=
  select_right (powered (f := fun _ : Unit ↦ u) (i := ()) c (fun j _ ↦ f j)) i

theorem binary_off (c : ∀ i, Commute u.val (p.P i)) {f : I → F₂} (h : ∀ i, f i = 0) :
    binary c f = 1 := by
  apply Subtype.ext
  apply p.ext_right
  intro i
  have t := binary_right c f i
  rw [h i] at t
  exact t.trans (congrArg (fun v : U ↦ v.val * p.P i) (parityPower_one u))

theorem binary_local (c : ∀ i, Commute u.val (p.P i)) (f : I → F₂) (m : LocalEven S u)
    (h : ∀ i j, f i ≠ f j → ∃ Z ∈ localAlg S, IsEven Z ∧ p.P i * Z = p.P i ∧ Z * p.P j = 0) :
    LocalEven S (binary c f) :=
  select_local (powered (f := fun _ : Unit ↦ u) (i := ()) c (fun j _ ↦ f j))
    (fun _ ↦ OddEndpoint.power_local m _)
    (power_distinguish (a := fun j (_ : Unit) ↦ f j) (i := ()) h)

end Resolution

/-- A fixed register bank, pair generators and a physical schedule for every bit field. -/
structure PairPanel {I T : Type} [Fintype I] [AddCommGroup T] [DecidableEq T] [Fintype T]
    {R : Region} (p : Resolution R I) (K : T → Region) (n : Site → Region)
    (L r : ℕ) (x y : T) (f : T → Address) where
  split : Disjoint (Finset.univ.sup K) R
  disjoint : ∀ i j, i ≠ j → Disjoint (K i) (K j)
  mode : ∀ i, f i ∈ (K i).1
  separate : Function.Injective f
  px : x ≠ 0
  py : y ≠ 0
  center : T → Site
  inj : Function.Injective (fun i ↦ wrap L (center i))
  pos : 0 < L
  colors : 2*r+1 ∣ L
  placed : ∀ i : Texture.Edge T, LocalEven ((window L r (center i.2)).sup n) (Texture.gate x y f i)

end Onsiteability
