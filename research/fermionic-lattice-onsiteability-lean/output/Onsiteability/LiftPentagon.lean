import Onsiteability.LiftPath

/-! # The path ratio for all four objects changed simultaneously -/

namespace Onsiteability.Pentagon

variable {A B C : Type} [Group A] [Group B] [CommGroup C]
  (D : B → A) (O L : B → B → A) (γ : B → B → B → A) (b u : B → A)

theorem lifts_top (g h k l : B) :
    numerator (lifts D b) (lifted D O b) (liftedLeft D O γ b u) g h k l =
    act (prefixOp D b g h)
      (edge D O γ g h k (u k) *
        act (act (H D g h) (b k)) (act (act (D g) (O h k)) (edge D O γ g (h*k) l (u l))) *
        act (act (H D g h) (b k)) (act (D g) (edge D O γ h k l (u l)))) := by
  rw [numerator,liftedLeft,liftedLeft,liftedLeft,act_act (act (lifts D b g) _),
    middle_prefix,act_act (lifts D b g),last_prefix,act_mul (prefixOp D b g h),
    act_mul (prefixOp D b g h)]
  simp only [act_act, mul_assoc]

theorem lifts_bottom (g h k l : B) :
    act (lifted D O b g h) (liftedLeft D O γ b u (g*h) k l) *
      edge (lifts D b) (lifted D O b) (liftedLeft D O γ b u) g h (k*l)
        (lifted D L u k l) =
    act (prefixOp D b g h)
      (act (act (F D O g h) (b k)) (act (O g h) (edge D O γ (g*h) k l (u l))) *
        edge D O γ g h (k*l) (u k * (act (D k) (u l) * L k l))) := by
  have e : lifted D L u k l * u (k*l) = u k * (act (D k) (u l) * L k l) := by
    rw [lifted,inv_mul_cancel_right,prefixOp,mul_assoc]
  rw [lifted_edge,e,liftedLeft,act_act (lifted D O b g h),first_prefix,
    act_mul (prefixOp D b g h)]
  simp only [act_act,mul_assoc]

variable {D O L γ b u} {ι : C →* A} {z : B → B → B → B → C}

theorem Base.lifts_at (base : Base ι z D O L γ) (hc : ScalarMap ι) (g h k l : B)
    {v β : A} (p : b k = u k * v) (e : γ g h k * β = gamma D O g h k)
    (q₀ : Commute β (act (right D O g h k) (act (D (g*(h*k))) (u l))))
    (q₁ : Commute (act (H D g h) v)
      (act (act (D g) (O h k)) (edge D O γ g (h*k) l (u l))))
    (q₂ : Commute (act (H D g h) v) (act (D g) (edge D O γ h k l (u l))))
    (q₃ : Commute (act (F D O g h) v) (act (O g h) (edge D O γ (g*h) k l (u l)))) :
    ratio (lifts D b) (lifted D O b) (lifted D L u) (liftedLeft D O γ b u) g h k l =
      ι (z g h k l) := by
  have h₀ := base.fourth hc g h k l (u l) e q₀
  have eq := shift_third hc h₀ (act (F D O g h) (u k)) (act (H D g h) (u k))
  rw [ratio,mul_inv_eq_iff_eq_mul,lifts_top,lifts_bottom,
    move_right _ _ _ _ _ p q₁,move_right _ _ _ _ _ p q₂,move_right _ _ _ _ _ p q₃,
    edge_product D O γ g h (k*l),← phase_act ι hc]
  exact congrArg (act (prefixOp D b g h)) eq

end Onsiteability.Pentagon
