import Onsiteability.PentagonSquare

/-!
# The cocycle equation from the actual bracketings

All terms below refer to the same products D, O, L and the same
left associator. The hypotheses are the local comparisons used at
the individual faces. They are verified geometrically on the disk.
-/

namespace Onsiteability.Pentagon
variable {A B C : Type} [Group A] [Group B] [CommGroup C]
  {ι : C →* A} {z : B → B → B → B → C}
  {D : B → A} {O L R : B → B → A} {γ β : B → B → B → A}

theorem Base.second (base : Base ι z D O L γ) (hc : ScalarMap ι) (g h k l m : B) :
    act (act (D g) (O h k)) (γ g (h*k) l) *
      act (act (D g) (left O h k l)) (γ g (h*k*l) m) * act (D g) (act (O h k) (γ (h*k) l m)) =
      ι (z g (h*k) l m) *
        (act (act (D g) (O h k)) (act (O g (h*k)) (γ (g*(h*k)) l m)) *
          act (act (D g) (O h k)) (edge D O γ g (h*k) (l*m) (L l m))) := by
  rw [left,act_mul,← act_act (act (D g) (O h k)),act_interchange (D g) (O h k)]
  exact base.transported hc (act (D g) (O h k)) g (h*k) l m

theorem Base.closed_at (base : Base ι z D O L γ) (hc : ScalarMap ι) (hi : Function.Injective ι)
    (p : ∀ x y, O x y = L x y * R x y)
    (e : ∀ x y t, γ x y t * β x y t = gamma D O x y t) (g h k l m : B)
    (f : act (F D O g h) ((γ k l m * right D L k l m)⁻¹ * left L k l m) =
      act (H D g h) ((γ k l m * right D L k l m)⁻¹ * left L k l m))
    (c : Commute (act (H D g h) ((γ k l m * right D L k l m)⁻¹ * left L k l m))
      (γ g h (k*(l*m))))
    (q₁ : Commute (act (H D g h) (R k l))
      (act (act (D g) (O h (k*l))) (γ g (h*(k*l)) m)))
    (q₂ : Commute (act (H D g h) (R k l)) (act (D g) (γ h (k*l) m)))
    (q₃ : Commute (act (F D O g h) (R k l)) (act (O g h) (γ (g*h) (k*l) m)))
    (q₄ : Commute (act (D g) (β h k l))
      (act (act (D g) (right D O h k l)) (γ g (h*(k*l)) m)))
    (q₅ : Commute (β g h k) (act (right D O g h k) (γ (g*(h*k)) l m)))
    (q₆ : Commute (β g h k) (act (right D O g h k) (act (D (g*(h*k))) (L l m)))) :
    d4 z g h k l m = 1 := by
  have h1 := base.transported hc (O g h) (g*h) k l m
  rw [act_act (O g h) (D (g*h))] at h1
  have h2 := inner_square g h k l m f c
  have h3 := base.third hc g h (k*l) m (p k l) q₁ q₂ q₃
  have h4 := base g h k l
  unfold numerator at h4
  have h5 := middle_square g h k l m (e h k l) q₄
  have h6 := base.transported hc (D g) h k l m
  rw [act_act (D g) (D h)] at h6
  have h7 := base.second hc g h k l m
  have h8 := outer_square g h k l m (e g h k) q₅
  have h9 := base.fourth hc g h k (l*m) (L l m) (e g h k) q₆
  have eq := nine_paths hc hi h1 h2 h3 h4 h5 h6 h7 h8 h9
  rw [d4,eq,mul_inv_cancel]

end Onsiteability.Pentagon
