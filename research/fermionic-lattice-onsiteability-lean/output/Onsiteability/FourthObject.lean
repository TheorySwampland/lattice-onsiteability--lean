import Onsiteability.ThirdObject

/-! # Pentagon with a composite fourth label, equation (10) -/

namespace Onsiteability.Pentagon
variable {A B C : Type} [Group A] [Group B] [CommGroup C]
  {ι : C →* A} {z : B → B → B → B → C}
  {D : B → A} {O L : B → B → A} {γ : B → B → B → A}

theorem shift_fourth (hc : ScalarMap ι) {a b c d e : A} {u : C}
    (eq : a*b*c = ι u * (d*e)) {p s : A} (m : s*a = a*p) (q r t : A) :
    a*(p*b*q⁻¹)*(q*c*r⁻¹) = ι u * ((s*d*t⁻¹)*(t*e*r⁻¹)) := by
  calc
    _ = (a*p)*(b*c)*r⁻¹ := by group
    _ = s*(a*b*c)*r⁻¹ := by rw [← m]; group
    _ = _ := by rw [eq,← mul_assoc s (ι u),(hc u s).symm.eq]; group

theorem move_edge (D : B → A) (O : B → B → A) (γ : B → B → B → A)
    (g h k : B) (w u : A) :
    act u (edge D O γ g h k w) =
      act (u * F D O g h) w * act u (γ g h k) * (act (u * H D g h) w)⁻¹ := by
  rw [edge,act_mul,act_mul,act_inv,act_act,act_act]

theorem Base.fourth (base : Base ι z D O L γ) (hc : ScalarMap ι)
    (g h k l : B) (w : A) {b : A} (e : γ g h k * b = gamma D O g h k)
    (q : Commute b (act (right D O g h k) (act (D (g*(h*k))) w))) :
    γ g h k * act (act (D g) (O h k)) (edge D O γ g (h*k) l w) *
        act (D g) (edge D O γ h k l w) =
      ι (z g h k l) * (act (O g h) (edge D O γ (g*h) k l w) *
        edge D O γ g h (k*l) (act (D k) w * L k l)) := by
  have link := endpoint_square (l := left O g h k) (r := right D O g h k) e q
  have f₁ : act (D g) (O h k) * F D O g (h*k) = right D O g h k * D (g*(h*k)) :=
    (mul_assoc _ _ _).symm
  have f₂ : O g h * F D O (g*h) k = left O g h k * D (g*(h*k)) := by
    rw [F,left,← mul_assoc,mul_assoc g]
  have h₁ : act (D g) (O h k) * H D g (h*k) = D g * F D O h k := by
    rw [H,F,← mul_assoc,act_move,mul_assoc]
  have h₂ : O g h * H D (g*h) k = F D O g h * D k := (mul_assoc _ _ _).symm
  have h₃ : D g * H D h k = H D g h * D k := (mul_assoc _ _ _).symm
  rw [move_edge,move_edge,move_edge,edge_product,f₁,f₂,h₁,h₂,h₃,
    ← act_act (right D O g h k),← act_act (left O g h k),
    act_act (F D O g h),act_act (H D g h)]
  exact shift_fourth hc (a := γ g h k) (b := act (act (D g) (O h k)) (γ g (h*k) l))
    (c := act (D g) (γ h k l)) (base g h k l) link _ _ _

end Onsiteability.Pentagon
