import Onsiteability.FlowCalculus

/-!
# The finite-group argument on an actual circle

U and V are the two tables of defects. The conjugator T is only
required to agree on the specified transported difference. No index
value of that difference is assumed.
-/

noncomputable section
namespace Onsiteability.CircleNet

variable {s : CircleNet} {w : ℝ}

theorem flow_character {B : Type} [Group B] [Finite B] {x T : B → U} {f g : B → B → U}
    (hw : 0 ≤ w) (p : 40*w ≤ s.period)
    (hx : ∀ a, s.Range (x a) w) (ht : ∀ a, s.Range (T a) w)
    (hf : ∀ a b, s.Range (f a b) w) (hg : ∀ a b, s.Range (g a b) w)
    (t : ℝ) (uf : ∀ a b, s.flow (f a b) w t = 1)
    (ug : ∀ a b, s.flow (g a b) w t = 1)
    (e : ∀ a b, x a * act (T a) (x b) * f a b = g a b * x (a*b))
    (a : B) : s.flow (x a) w t = 1 := by
  let d := fun a ↦ s.flow (x a) w t
  have pos (b : B) : 0 < d b := s.flow_pos _ _ _
  have m (b c : B) : d (b*c) = d b * d c := by
    have f₁ := (hx b).five (hx c) (ht b) (hf b c) hw p t
    have f₂ := (hg b c).compose (hx (b*c)) hw hw
    rw [e b c,uf,mul_one,f₂.scale (by linarith) (by linarith) (by linarith),
      (hg b c).product (hx (b*c)) hw hw (by linarith),ug,one_mul] at f₁
    exact f₁
  have h : d 1 = 1 := by
    have eq := m 1 1
    rw [one_mul] at eq
    exact mul_left_cancel₀ (pos 1).ne' (eq.symm.trans (mul_one _).symm)
  have k := finite_positive_character (fun b ↦ (d b : ℝ))
    (fun b ↦ by exact_mod_cast pos b) (by exact_mod_cast h)
    (fun b c ↦ by exact_mod_cast m b c) a
  change d a = 1
  exact_mod_cast k

end Onsiteability.CircleNet
