import Onsiteability.CircleFlow
import Onsiteability.Transport

/-! # The index at one fixed cut under widening, inversion and conjugation -/

noncomputable section
namespace Onsiteability.CircleNet

variable {s : CircleNet} {x y w : ℝ} {u v : U}

theorem range_one (s : CircleNet) (hw : 0 ≤ w) : s.Range 1 w := by
  have h : s.Expands 1 w := by
    intro a b _ X hx
    rw [conjugate_one]
    exact localAlg_mono (s.mono (by linarith) (by linarith)) hx
  exact ⟨Cut.preserves_even (LocalEven.one ⊥).2,h,by rw [inv_one]; exact h⟩

theorem flow_one (hw : 0 ≤ w) (p : 6*w ≤ s.period) (t : ℝ) :
    s.flow 1 w t = 1 :=
  untouched hw p (fun X _ ↦ conjugate_one X)

theorem Range.scale (h : s.Range u x) (hx : 0 ≤ x) (xy : x ≤ y) (p : 8*y ≤ s.period) (t : ℝ) :
    s.flow u y t = s.flow u x t := by
  have e := h.product (s.range_one (sub_nonneg.mpr xy)) hx
    (sub_nonneg.mpr xy) (by linarith) t
  rw [mul_one,add_sub_cancel,flow_one (sub_nonneg.mpr xy) (by linarith),mul_one] at e
  exact e

theorem Range.flow_inv (h : s.Range u w) (hw : 0 ≤ w) (p : 16*w ≤ s.period) (t : ℝ) :
    s.flow u⁻¹ w t = (s.flow u w t)⁻¹ := by
  have e := h.product h.inv hw hw (by linarith) t
  rw [mul_inv_cancel,flow_one (by linarith : 0 ≤ w+w) (by linarith)] at e
  exact eq_inv_of_mul_eq_one_right e.symm

theorem Range.act (h : s.Range u w) (k : s.Range v w) (hw : 0 ≤ w) :
    s.Range (Onsiteability.act u v) (3*w) := by
  rw [show 3*w = w+w+w by ring]
  exact (h.compose k hw hw).compose h.inv (by linarith) hw

theorem Range.flow_act (h : s.Range u w) (k : s.Range v w) (hw : 0 ≤ w)
    (p : 24*w ≤ s.period) (t : ℝ) :
    s.flow (Onsiteability.act u v) (3*w) t = s.flow v w t := by
  have ne := (s.flow_pos u w t).ne'
  rw [Onsiteability.act,show 3*w = w+w+w by ring,
    (h.compose k hw hw).product h.inv (by linarith) hw (by linarith),
    h.product k hw hw (by linarith),h.flow_inv hw (by linarith),mul_comm (s.flow u w t),
    mul_assoc,mul_inv_cancel₀ ne,mul_one]

theorem Range.five (h : s.Range u w) (k : s.Range v w) {a b : U}
    (h₁ : s.Range a w) (h₂ : s.Range b w) (hw : 0 ≤ w) (p : 40*w ≤ s.period) (t : ℝ) :
    s.flow (u * Onsiteability.act a v * b) (5*w) t =
      s.flow u w t * s.flow v w t * s.flow b w t := by
  have e := h₁.act k hw
  rw [show 5*w = w+3*w+w by ring,(h.compose e hw (by linarith)).product h₂
    (by linarith) hw (by linarith),h.product e hw (by linarith) (by linarith),
    h₁.flow_act k hw (by linarith)]

end Onsiteability.CircleNet
