import Onsiteability.FlowTable

/-!
# Equation (6) for the squared flow of a reference defect

The source defect has a belt circuit. The reference defect need
not have any such circuit. Its range follows from the product identity.
-/

noncomputable section
namespace Onsiteability

variable {B : Type} [Group B]

theorem positive_primitive_unique [Finite B] {j : B → B → ℚ} {x y : B → ℚ}
    (hx : ∀ g, 0 < x g) (hy : ∀ g, 0 < y g)
    (p : ∀ g h, x g * x h * j g h = x (g*h))
    (q : ∀ g h, y g * y h * j g h = y (g*h)) : x = y := by
  let d := fun g ↦ x g / y g
  have pos (a : B) : 0 < d a := div_pos (hx a) (hy a)
  have m (a b : B) : d (a*b) = d a * d b := by
    have ne : j a b ≠ 0 := by
      intro e
      have h := q a b
      rw [e,mul_zero] at h
      exact (hy _).ne h
    unfold d
    rw [← p,← q,mul_div_mul_right _ _ ne,div_mul_div_comm]
  have e : d 1 = 1 := by
    have h := m 1 1
    rw [one_mul] at h
    exact mul_left_cancel₀ (pos 1).ne' (h.symm.trans (mul_one _).symm)
  funext a
  have z := finite_positive_character (fun g ↦ (d g : ℝ))
    (fun b ↦ by exact_mod_cast pos b) (by exact_mod_cast e) (fun g k ↦ by exact_mod_cast m g k) a
  have t : d a = 1 := by exact_mod_cast z
  exact (div_eq_one_iff_eq (hy a).ne').mp t

namespace CircleNet
variable {s : CircleNet} {w : ℝ} {X T : B → U} {Ω Θ : B → B → U}

theorem primitive (hw : 0 ≤ w) (p : 48*w ≤ s.period)
    (hx : ∀ g, s.Range (X g) w) (ht : ∀ g, s.Range (T g) w)
    (hf : ∀ g h, s.Range (Ω g h) w) (hf' : ∀ g h t, s.flow (Ω g h) w t = 1)
    (eq : ∀ g h, Θ g h = X g * act (T g) (X h) * Ω g h * (X (g*h))⁻¹) (g h : B) :
    s.Range (Θ g h) (6*w) ∧
      ∀ t, s.flow (X g)⁻¹ w t * s.flow (X h)⁻¹ w t * s.flow (Θ g h) (6*w) t =
        s.flow (X (g*h))⁻¹ w t := by
  have v := (ht g).act (hx h) hw
  have m : s.Range (X g * act (T g) (X h) * Ω g h) (5*w) := by
    rw [show 5*w = w+3*w+w by ring]
    exact ((hx g).compose v hw (by linarith)).compose (hf g h) (by linarith) hw
  rw [eq,show 6*w = 5*w+w by ring]
  refine ⟨m.compose (hx (g*h)).inv (by linarith) hw,fun t ↦ ?_⟩
  rw [m.product (hx (g*h)).inv (by linarith) hw (by linarith),
    (hx g).five (hx h) (ht g) (hf g h) hw (by linarith),hf',mul_one,
    (hx g).flow_inv hw (by linarith),(hx h).flow_inv hw (by linarith),
    ← mul_assoc,mul_mul_mul_comm,inv_mul_cancel₀ (s.flow_pos _ _ _).ne',
    inv_mul_cancel₀ (s.flow_pos _ _ _).ne',one_mul,one_mul]

end CircleNet
end Onsiteability
