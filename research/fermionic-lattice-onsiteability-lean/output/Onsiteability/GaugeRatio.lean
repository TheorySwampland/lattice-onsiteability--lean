import Onsiteability.GaugeBottom

/-! # The common change at the source and target of the two paths cancels -/

namespace Onsiteability.Pentagon

variable {A B : Type} [Group A] [Group B] (D : B → A) (O L : B → B → A)
  (γ : B → B → B → A)

def ratio (g h k l : B) :=
  numerator D O γ g h k l *
    (act (O g h) (γ (g*h) k l) * edge D O γ g h (k*l) (L k l))⁻¹

theorem ratio_nu (R : B → B → A) (g h k l : B)
    (p : O k l = L k l * R k l) (t : Commute (act (H D g h) (R k l)) (γ g h (k*l))) :
    ratio D O L γ g h k l = nu D O L γ g h k l := by
  rw [ratio,edge_eq D O L R γ _ _ _ _ p t,← mul_assoc (act (O g h) _)]
  rfl

theorem ratio_change (P : B → B → A) (β : B → B → B → A) (g h k l : B)
    (e : ∀ a b c, γ a b c * β a b c = gamma D O a b c)
    (f : Commute (β g h k) (act (right D O g h k) (P (g*h*k) l)))
    (m : Commute (act (D g) (β h k l))
      (act (act (D g) (right D O h k l)) (P g (h*(k*l)))))
    {v : A} (a : O k l = L k l * v)
    (p : Commute (act (F D O g h) v) (act (O g h) (P (g*h) (k*l))))
    (q : Commute (act (H D g h) v) (act (D g) (P h (k*l))))
    (t : Commute (act (H D g h) v) (act (act (D g) (O h (k*l))) (P g (h*(k*l)))))
    (z : Commute (ratio D O L γ g h k l) (targetChange O P g h k l)) :
    ratio D (adjusted O P) (adjusted L P) (redefine D O γ P) g h k l =
      ratio D O L γ g h k l := by
  unfold ratio
  rw [top_change D O P γ β _ _ _ _ e f m,
    show adjusted L P k l = P k l * L k l by rfl,
    bottom_change D O P γ g h k l a p q t]
  exact common_frame rfl z

/-- Removing a right adjustment is valid only on the displayed left inputs. -/
theorem ratio_remove (P Q : B → B → A) (g h k l : B)
    (p : Commute (act (D g) (Q h k)) (act (act (D g) (O h k)) (γ g (h*k) l)))
    (q : Commute (Q g h) (act (O g h) (γ (g*h) k l)))
    (t : Commute (Q g h) (act (F D O g h) (L k l))) :
    ratio D (adjusted O (fun a b ↦ P a b * Q a b)) L γ g h k l =
      ratio D (adjusted O P) L γ g h k l := by
  have left (x : A) (hx : Commute (Q g h) (act (O g h) x)) :
      act (P g h * Q g h * O g h) x = act (P g h * O g h) x := by
    rw [← act_act,remove_right hx,act_act]
  have hl : act (act (D g) (P h k * Q h k * O h k)) (γ g (h*k) l) =
      act (act (D g) (P h k * O h k)) (γ g (h*k) l) := by
    rw [act_mul,act_mul,← act_act (act (D g) (P h k) * _),remove_right p,
      act_mul (D g) (P h k),act_act]
  have he : act (F D (adjusted O (fun a b ↦ P a b * Q a b)) g h) (L k l) =
      act (F D (adjusted O P) g h) (L k l) := by
    unfold F adjusted
    rw [mul_assoc (P g h * Q g h),mul_assoc (P g h) (O g h),← act_act]
    exact (remove_right (a := P g h) t).trans (act_act _ _ _)
  rw [ratio,ratio,edge,edge,he]
  simp only [numerator,adjusted,hl,left _ q]

end Onsiteability.Pentagon
