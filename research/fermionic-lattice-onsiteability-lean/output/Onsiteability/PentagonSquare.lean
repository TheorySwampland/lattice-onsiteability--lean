import Onsiteability.FourthObject

/-! # Naturality on the three quadrilateral faces -/

namespace Onsiteability.Pentagon
variable {A B : Type} [Group A] [Group B] {D : B → A} {O L : B → B → A}
  {γ : B → B → B → A}

theorem edge_interior (g h k : B) {x y : A}
    (f : act (F D O g h) (y⁻¹*x) = act (H D g h) (y⁻¹*x))
    (c : Commute (act (H D g h) (y⁻¹*x)) (γ g h k)) :
    edge D O γ g h k x = edge D O γ g h k y := by
  have e : edge D O γ g h k (y⁻¹*x) = γ g h k := by
    rw [edge,f,c.eq,mul_inv_cancel_right]
  have p := edge_product D O γ g h k y (y⁻¹*x)
  rw [e,mul_inv_cancel_left] at p
  exact p

/-- A change of the third input by an endpoint pair, using only
the localization of the discrepancy in the middle. -/
theorem inner_square (g h k l m : B)
    (f : act (F D O g h) ((γ k l m * right D L k l m)⁻¹ * left L k l m) =
      act (H D g h) ((γ k l m * right D L k l m)⁻¹ * left L k l m))
    (c : Commute (act (H D g h) ((γ k l m * right D L k l m)⁻¹ * left L k l m))
      (γ g h (k*(l*m)))) :
    act (F D O g h) (γ k l m) * edge D O γ g h (k*(l*m)) (right D L k l m) =
      edge D O γ g h (k*l*m) (left L k l m) * act (H D g h) (γ k l m) := by
  rw [mul_assoc k,edge_interior g h (k*(l*m)) f c,edge_product,inv_mul_cancel_right]

theorem middle_square (g h k l m : B) {b : A}
    (e : γ h k l * b = gamma D O h k l)
    (q : Commute (act (D g) b)
      (act (act (D g) (right D O h k l)) (γ g (h*(k*l)) m))) :
    act (D g) (γ h k l) * act (act (D g) (right D O h k l)) (γ g (h*(k*l)) m) =
      act (act (D g) (left O h k l)) (γ g (h*k*l) m) * act (D g) (γ h k l) := by
  have t := conjugated_square (l := left O h k l) (r := right D O h k l) (D g) e q
  rw [mul_assoc h,← t,act_move]

theorem outer_square (g h k l m : B) {b : A}
    (e : γ g h k * b = gamma D O g h k)
    (q : Commute b (act (right D O g h k) (γ (g*(h*k)) l m))) :
    act (O g h) (act (O (g*h) k) (γ (g*h*k) l m)) * γ g h k =
      γ g h k * act (act (D g) (O h k)) (act (O g (h*k)) (γ (g*(h*k)) l m)) := by
  rw [act_act,mul_assoc g,act_act]
  exact endpoint_square (l := left O g h k) (r := right D O g h k) e q

end Onsiteability.Pentagon
