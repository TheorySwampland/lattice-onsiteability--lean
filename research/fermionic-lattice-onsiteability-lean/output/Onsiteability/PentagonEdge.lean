import Onsiteability.NinePaths

/-!
# Left reassociations and the scalar at four elementary labels

Use composition from right to left. A product of three labels has two
representatives and the full associator is their ordered quotient.
-/

namespace Onsiteability.Pentagon
variable {A B C : Type} [Group A] [Group B] [CommGroup C]

def left (O : B → B → A) (g h k : B) := O g h * O (g*h) k

def right (D : B → A) (O : B → B → A) (g h k : B) :=
  act (D g) (O h k) * O g (h*k)

def F (D : B → A) (O : B → B → A) (g h : B) := O g h * D (g*h)
def H (D : B → A) (g h : B) := D g * D h

/-- Equation (3) with the left factor supplied explicitly. -/
def edge (D : B → A) (O : B → B → A) (γ : B → B → B → A) (g h k : B) (t : A) :=
  act (F D O g h) t * γ g h k * (act (H D g h) t)⁻¹

theorem act_inv (x y : A) : act x y⁻¹ = (act x y)⁻¹ := by
  simp [act,mul_assoc]

theorem act_comm {u v : A} (e : Commute u v) : act u v = v := by
  rw [act,e.eq,mul_inv_cancel_right]

theorem act_move (x y : A) : act x y * x = x * y := by simp [act,mul_assoc]

theorem remove_right {a b u : A} (h : Commute b u) : act (a*b) u = act a u := by
  rw [← act_act,act_comm h]

theorem act_interchange (x y z : A) : act x (act y z) = act (act x y) (act x z) := by
  rw [act_act,act_act,act_move]

theorem endpoint_square {l r a b z : A} (e : a*b = l*r⁻¹)
    (h : Commute b (act r z)) : act l z * a = a * act r z := by
  have p : l = a*b*r := by rw [e,inv_mul_cancel_right]
  rw [p,← act_act,remove_right h,act_move]

theorem conjugated_square {l r a b z : A} (x : A) (e : a*b = l*r⁻¹)
    (h : Commute (act x b) (act (act x r) z)) :
    act (act x a) (act (act x r) z) = act (act x l) z := by
  rw [show act x l = act x a * act x b * act x r by
    rw [show l = a*b*r by rw [e,inv_mul_cancel_right],act_mul,act_mul]]
  rw [← act_act (act x a * _),remove_right h]

variable {D : B → A} {O L R : B → B → A} {γ : B → B → B → A}
  {ι : C →* A} {z : B → B → B → B → C}

theorem edge_eq (D : B → A) (O L R : B → B → A) (γ : B → B → B → A) (g h k l : B)
    (p : O k l = L k l * R k l)
    (q : Commute (act (H D g h) (R k l)) (γ g h (k*l))) :
    edge D O γ g h (k*l) (L k l) =
      delta D O L g h k l * act (act (H D g h) (O k l)) (γ g h (k*l)) := by
  rw [p,act_mul,remove_right q]
  change act (F D O g h) (L k l) * γ g h (k*l) * (act (H D g h) (L k l))⁻¹ =
    act (F D O g h) (L k l) * (act (H D g h) (L k l))⁻¹ * _
  unfold act
  group

/-- The scalar equation in the form used by the six pentagons. -/
def Base (ι : C →* A) (z : B → B → B → B → C) (D : B → A)
    (O L : B → B → A) (γ : B → B → B → A) : Prop :=
  ∀ g h k l, numerator D O γ g h k l =
    ι (z g h k l) * (act (O g h) (γ (g*h) k l) * edge D O γ g h (k*l) (L k l))

theorem base_of_nu (v : ∀ g h k l, nu D O L γ g h k l = ι (z g h k l))
    (p : ∀ k l, O k l = L k l * R k l)
    (q : ∀ g h k l, Commute (act (H D g h) (R k l)) (γ g h (k*l))) : Base ι z D O L γ := by
  intro g h k l
  rw [edge_eq D O L R γ g h k l (p k l) (q g h k l),← mul_assoc (act (O g h) _)]
  exact (mul_inv_eq_iff_eq_mul.mp (v g h k l))

theorem Base.transported (v : Base ι z D O L γ) (hc : ScalarMap ι) (x : A) (g h k l : B) :
    act x (γ g h k) * act x (act (act (D g) (O h k)) (γ g (h*k) l)) *
        act x (act (D g) (γ h k l)) =
      ι (z g h k l) * (act x (act (O g h) (γ (g*h) k l)) *
        act x (edge D O γ g h (k*l) (L k l))) := by
  have f := congrArg (act x) (v g h k l)
  rw [numerator,act_mul,act_mul,phase_act ι hc,act_mul] at f
  exact f

end Onsiteability.Pentagon
