import Onsiteability.GaugeFrame

/-! # The three reassociations in the numerator under an endpoint change -/

namespace Onsiteability.Pentagon
variable {A B : Type} [Group A] [Group B] (D : B → A) (O P : B → B → A)
  (γ : B → B → B → A)

theorem second_step (g h k l : B) :
    act (act (D g) (O h k)) (redefine D O γ P g (h*k) l) =
      act (act (D g) (O h k)) (P g (h*k)) *
        act (right D O g h k) (P (g*h*k) l) *
        act (act (D g) (O h k)) (γ g (h*k) l) *
        (act (D g) (act (O h k) (P (h*k) l)) *
          act (act (D g) (left O h k l)) (P g (h*(k*l))))⁻¹ := by
  unfold redefine
  rw [act_mul,act_mul,act_mul,act_inv,act_mul,
    act_act (act (D g) (O h k)) (O g (h*k)),
    ← act_interchange (D g) (O h k) (P (h*k) l),
    act_act (act (D g) (O h k)) (act (D g) (O (h*k) l)),
    ← act_mul, mul_assoc g, mul_assoc h]
  rfl

theorem third_step (g h k l : B) :
    act (D g) (redefine D O γ P h k l) =
      act (D g) (P h k) * act (D g) (act (O h k) (P (h*k) l)) *
        act (D g) (γ h k l) *
        (act (H D g h) (P k l) * act (D g) (act (act (D h) (O k l)) (P h (k*l))))⁻¹ := by
  rw [redefine,act_mul,act_mul,act_mul,act_inv,act_mul,act_act (D g) (D h)]
  rfl

theorem top_change (β : B → B → B → A) (g h k l : B)
    (e : ∀ a b c, γ a b c * β a b c = gamma D O a b c)
    (p : Commute (β g h k) (act (right D O g h k) (P (g*h*k) l)))
    (q : Commute (act (D g) (β h k l))
      (act (act (D g) (right D O h k l)) (P g (h*(k*l))))) :
    numerator D (adjusted O P) (redefine D O γ P) g h k l =
      targetChange O P g h k l * numerator D O γ g h k l * (sourceChange D O P g h k l)⁻¹ := by
  have f := endpoint_square (l := left O g h k) (r := right D O g h k) (e g h k) p
  have t := conjugated_square (l := left O h k l) (r := right D O h k l) (D g) (e h k l) q
  have m := congrArg (· * act (D g) (γ h k l)) t.symm
  rw [act_move] at m
  rw [numerator,adjusted,act_mul,← act_act,second_step,third_step]
  exact via_three f m _ _ _ _ _ _ _

end Onsiteability.Pentagon
