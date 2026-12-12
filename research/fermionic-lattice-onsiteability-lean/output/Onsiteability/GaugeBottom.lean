import Onsiteability.GaugeTop

/-! # The two reassociations in the denominator under an endpoint change -/

namespace Onsiteability.Pentagon
variable {A B : Type} [Group A] [Group B] (D : B → A) (O P : B → B → A)
  (γ : B → B → B → A)

theorem first_bottom_step (g h k l : B) :
    act (O g h) (redefine D O γ P (g*h) k l) =
      act (O g h) (P (g*h) k) * act (left O g h k) (P (g*h*k) l) *
        act (O g h) (γ (g*h) k l) *
        (act (F D O g h) (P k l) *
          act (act (F D O g h) (O k l)) (act (O g h) (P (g*h) (k*l))))⁻¹ := by
  rw [redefine,act_mul,act_mul,act_mul,act_inv,act_mul,
    act_act (O g h) (O (g*h) k),act_act (O g h) (D (g*h)),
    act_interchange (O g h) (act (D (g*h)) (O k l)),act_act (O g h) (D (g*h))]
  rfl

theorem source_tail (g h k l : B) :
    act (act (H D g h) (O k l))
      (act (D g) (P h (k*l)) * act (act (D g) (O h (k*l))) (P g (h*(k*l)))) =
    act (D g) (act (act (D h) (O k l)) (P h (k*l))) *
      act (act (D g) (right D O h k l)) (P g (h*(k*l))) := by
  rw [act_mul,act_interchange (D g) (act (D h) (O k l)),act_act (D g) (D h),
    right,act_mul (D g) (act (D h) (O k l)),act_act (D g) (D h),
    act_act (act (H D g h) _) (act (D g) (O h (k*l)))]
  rfl

theorem edge_change (g h k l : B) {u v : A} (e : O k l = u*v)
    (p : Commute (act (F D O g h) v) (act (O g h) (P (g*h) (k*l))))
    (q : Commute (act (H D g h) v) (act (D g) (P h (k*l))))
    (t : Commute (act (H D g h) v) (act (act (D g) (O h (k*l))) (P g (h*(k*l))))) :
    edge D (adjusted O P) (redefine D O γ P) g h (k*l) (P k l * u) =
      P g h * act (F D O g h) (P k l) *
        act (act (F D O g h) (O k l)) (act (O g h) (P (g*h) (k*l))) *
        edge D O γ g h (k*l) u * (sourceChange D O P g h k l)⁻¹ := by
  have a := move_right _ _ _ _ _ e p
  have b := move_right _ _ _ _ _ e (q.mul_right t)
  rw [sourceChange,mul_assoc (act (H D g h) (P k l)),← source_tail,edge,
    show F D (adjusted O P) g h = P g h * F D O g h by rw [F,adjusted,F,mul_assoc],
    ← act_act,act_mul (F D O g h),act_mul (H D g h),redefine,edge]
  exact edge_step _ _ _ _ _ _ _ _ _ _ a b

theorem bottom_change (g h k l : B) {u v : A} (e : O k l = u*v)
    (p : Commute (act (F D O g h) v) (act (O g h) (P (g*h) (k*l))))
    (q : Commute (act (H D g h) v) (act (D g) (P h (k*l))))
    (t : Commute (act (H D g h) v) (act (act (D g) (O h (k*l))) (P g (h*(k*l))))) :
    act (adjusted O P g h) (redefine D O γ P (g*h) k l) *
      edge D (adjusted O P) (redefine D O γ P) g h (k*l) (P k l * u) =
    targetChange O P g h k l *
      (act (O g h) (γ (g*h) k l) * edge D O γ g h (k*l) u) * (sourceChange D O P g h k l)⁻¹ := by
  rw [edge_change D O P γ g h k l e p q t,adjusted,← act_act,first_bottom_step]
  exact via_two _ _ _ _ _ _ _ _ _ _

end Onsiteability.Pentagon
