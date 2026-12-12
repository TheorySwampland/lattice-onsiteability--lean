import Onsiteability.Endpoint
import Mathlib.Tactic.Abel

/-!
# Scalar rephasing of the very same endpoint factor

Atlas 96, clause 3. The phase in equation (57) is tested as an operator equality.
The proofs below turn the coboundary test into an actual rephasing preserving the
endpoint product, with the prescribed left half of the interval held fixed.
-/

namespace Onsiteability

variable {A B C : Type} [Group A] [Group B] [CommGroup C]

theorem d4_d3 (c : B → B → B → C) (g h k l m : B) :
    d4 (d3 c) g h k l m = 1 := by
  simp only [d4, d3, mul_assoc g, mul_assoc h, mul_assoc k]
  apply Additive.ofMul.injective
  simp only [ofMul_mul, ofMul_inv, ofMul_one]
  abel

/-- Centrality required of an inclusion of scalar phases. -/
def ScalarMap (ι : C →* A) : Prop := ∀ z u, Commute (ι z) u

variable (ι : C →* A) (hι : ScalarMap ι)

include hι in
theorem phase_act (z : C) (a b : A) : act a (ι z * b) = ι z * act a b := by
  rw [act, act, ← mul_assoc, (hι z a).symm.eq, mul_assoc, mul_assoc, mul_assoc]

include hι in
theorem phase_pair (z w : C) (a b : A) :
    ι z * a * (ι w * b) = ι (z*w) * (a*b) := by
  rw [map_mul, mul_assoc, ← mul_assoc a, (hι w a).symm.eq, mul_assoc, mul_assoc]

include hι in
theorem phase_inv (z : C) (a : A) : (ι z * a)⁻¹ = ι (z⁻¹) * a⁻¹ := by
  rw [mul_inv_rev, map_inv, (hι z a).inv_left.inv_right.symm.eq]

include hι in
theorem rephase_product (z : C) (a b : A) :
    ι z * a * (ι (z⁻¹) * b) = a * b := by
  rw [phase_pair ι hι, mul_inv_cancel, map_one, one_mul]

/-- A rephasing uses only a scalar three-cochain at the endpoint. -/
def rephase (c : B → B → B → C) (γ : B → B → B → A) (g h k : B) : A :=
  ι (c g h k) * γ g h k

variable (U : B → A) (O L : B → B → A) (γ : B → B → B → A)

include hι in
theorem nu_rephase (c : B → B → B → C) (g h k l : B) :
    nu U O L (rephase ι c γ) g h k l =
      ι (d3 c g h k l) * nu U O L γ g h k l := by
  simp only [nu, numerator, denominator, rephase, phase_act ι hι, phase_pair ι hι]
  rw [mul_assoc (ι (c (g*h) k l)), phase_pair ι hι, phase_inv ι hι, phase_pair ι hι]
  rfl

include hι in
theorem nu_rephase_trivial_iff (c : B → B → B → C) :
    (∀ g h k l, nu U O L γ g h k l = ι (d3 c g h k l)) ↔
      ∀ g h k l, nu U O L (rephase ι (fun g h k ↦ (c g h k)⁻¹) γ) g h k l = 1 := by
  have inv (g h k l : B) :
      d3 (fun g h k ↦ (c g h k)⁻¹) g h k l = (d3 c g h k l)⁻¹ := by
    apply Additive.ofMul.injective
    simp only [d3, ofMul_mul, ofMul_inv]
    abel
  simp only [nu_rephase ι hι, inv, map_inv, inv_mul_eq_one]
  exact ⟨fun h g a b l ↦ (h g a b l).symm, fun h g a b l ↦ (h g a b l).symm⟩

end Onsiteability
