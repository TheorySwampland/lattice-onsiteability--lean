import Onsiteability.PentagonEdge

/-! # Pentagon with a composite third label, the first reduction in (10) -/

namespace Onsiteability.Pentagon
variable {A B C : Type} [Group A] [Group B] [CommGroup C]
  {ι : C →* A} {z : B → B → B → B → C}
  {D : B → A} {O L : B → B → A} {γ : B → B → B → A}

theorem edge_product (D : B → A) (O : B → B → A) (γ : B → B → B → A)
    (g h k : B) (x y : A) :
    edge D O γ g h k (x*y) =
      act (F D O g h) x * edge D O γ g h k y * (act (H D g h) x)⁻¹ := by
  simp only [edge,act_mul,mul_inv_rev,mul_assoc]

theorem shift_third (hc : ScalarMap ι) {a b c d e : A} {u : C}
    (eq : a*b*c = ι u * (d*e)) (x y : A) :
    x*a*y⁻¹ * act y b * act y c = ι u * (act x d * (x*e*y⁻¹)) := by
  calc
    _ = x*(a*b*c)*y⁻¹ := by unfold act; group
    _ = _ := by rw [eq,← mul_assoc x (ι u),(hc u x).symm.eq]; unfold act; group

theorem move_right (x y a b t : A) (p : y = a*b)
    (h : Commute (act x b) t) : act (act x y) t = act (act x a) t := by
  rw [p,act_mul,remove_right h]

/-- Third slot occupied by a two-letter object with total operator o and
factorization o = u v. -/
theorem Base.third (base : Base ι z D O L γ) (hc : ScalarMap ι) (g h k l : B)
    {o u v : A} (p : o = u*v)
    (q₁ : Commute (act (H D g h) v) (act (act (D g) (O h k)) (γ g (h*k) l)))
    (q₂ : Commute (act (H D g h) v) (act (D g) (γ h k l)))
    (q₃ : Commute (act (F D O g h) v) (act (O g h) (γ (g*h) k l))) :
    edge D O γ g h k u *
      act (act (D g) (act (D h) o * O h k)) (γ g (h*k) l) *
      act (D g) (act (act (D h) o) (γ h k l)) =
    ι (z g h k l) * (act (O g h) (act (act (D (g*h)) o) (γ (g*h) k l)) *
      edge D O γ g h (k*l) (u * L k l)) := by
  have m (x y t : A) : act x (act (act y o) t) = act (act (x*y) o) (act x t) := by
    rw [act_interchange x (act y o),act_act x y o]
  unfold H at q₁ q₂
  unfold F at q₃
  rw [act_mul (D g),act_act,← act_act (act (D g * D h) o),m (D g),m (O g h),
    move_right _ _ _ _ _ p q₁,move_right _ _ _ _ _ p q₂,move_right _ _ _ _ _ p q₃,
    edge_product]
  exact shift_third hc (a := γ g h k) (b := act (act (D g) (O h k)) (γ g (h*k) l))
    (c := act (D g) (γ h k l)) (base g h k l) _ _

end Onsiteability.Pentagon
