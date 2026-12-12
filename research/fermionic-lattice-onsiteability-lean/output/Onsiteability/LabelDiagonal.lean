import Onsiteability.RimSum

/-! # Scalar columns on a common resolution and their transport -/

noncomputable section
namespace Onsiteability.Plaquette
open Density

variable {B L I : Type} [Group B] [MulAction B L] [Fintype I]
  {R : Region} {p : Resolution R I} {x : I → Config L}
  {D : B → U} {u v : U} {f g : Config L → Angle}

def Values (p : Resolution R I) (x : I → Config L) (u : U) (f : Config L → Angle) :=
  ∀ i, Eigen u (p.P i) (f (x i))

def Shifts (p : Resolution R I) (x : I → Config L) (D : B → U) :=
  ∀ g i, ∃ j, x j = g⁻¹ • x i ∧ conjugate (D g) (p.P j) = p.P i

namespace Values

theorem unique (h : Values p x u f) (k : Values p x v f) : u = v :=
  Subtype.ext (p.ext_right fun i ↦ (h i).trans (k i).symm)

theorem constant (h : Values p x u f) {z : Angle} (e : ∀ y, f y = z) : u = phase z.toMul := by
  apply Subtype.ext
  apply p.ext_right
  intro i
  have r := h i
  rw [e] at r
  exact r

theorem mul (h : Values p x u f) (k : Values p x v g) :
    Values p x (u*v) (fun y ↦ f y + g y) := fun i ↦ (h i).mul (k i)

theorem inv (h : Values p x u f) : Values p x u⁻¹ (fun y ↦ -f y) := by
  let z := p.gate (fun i ↦ -f (x i))
  have k : Values p x z (fun y ↦ -f y) := fun i ↦ p.diag_right _ i
  have eq : z*u = 1 := by
    have a := (k.mul h).constant (z := 0) (fun _ ↦ neg_add_cancel _)
    simpa using a
  rw [← eq_inv_of_mul_eq_one_left eq]
  exact k

theorem commute (h : Values p x u f) (k : Values p x v g) : Commute u v := by
  have e := k.mul h
  have z : (fun y ↦ g y + f y) = fun y ↦ f y + g y := funext fun _ ↦ add_comm _ _
  rw [z] at e
  exact (h.mul k).unique e

theorem conjugated (h : Values p x u f) (k : Values p x v g) : act u v = v :=
  Pentagon.act_comm (h.commute k)

theorem moved (h : Values p x u f) (m : Shifts p x D) (g : B) :
    Values p x (act (D g) u) (fun y ↦ f (g⁻¹ • y)) := by
  intro i
  obtain ⟨j,t,v⟩ := m g i
  change (act (D g) u).val * p.P i = scalar (f (g⁻¹ • x i)) * p.P i
  rw [← t,← v,act_val,← map_mul,show u.val * p.P j = _ from h j,map_mul,act_scale]

end Values
end Onsiteability.Plaquette
