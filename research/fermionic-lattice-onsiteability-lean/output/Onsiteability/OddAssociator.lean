import Onsiteability.Crossing

/-!
# Equation (45) for the graded regular comparison register

The binary carry is assigned to the right endpoint. The left endpoint is
then exactly the rotated Majorana sign of the graded regular action.
-/

noncomputable section
namespace Onsiteability.OddEndpoint

theorem quotient_sign {a l r : U} (ha : a*a = -1) (hl : l*l = 1) (hr : r*r = 1)
    (hc : Commute l r) {u v w d : Bit} (ht : u*v = w*d) :
    parityPower a u * parityPower a v *
        (parityPower (l*r*a) w * parityPower a d)⁻¹ =
      parityPower l w * (parityPower r w *
        phase (crossingSign u v * (crossingSign w d)⁻¹)) := by
  have h2 : parityPower (l*r) w * parityPower (l*r) w = 1 :=
    power_square (by rw [interchange hc.symm,hl,hr,mul_one]) _
  apply mul_right_cancel (b := parityPower (l*r*a) w * parityPower a d)
  rw [inv_mul_cancel_right, power_negative ha, ht, ← mul_assoc (parityPower l _),
    ← power_pair,power_pair (l*r) a,mul_assoc _ (parityPower a w),power_negative ha,
    mul_assoc _ (phase _) _,← mul_assoc (phase _) (parityPower (l*r) w) _,
    (phase_central _ (parityPower (l*r) w)).eq,mul_assoc (parityPower (l*r) w) (phase _),
    ← mul_assoc (parityPower (l*r) w),h2,one_mul,← mul_assoc,← map_mul,inv_mul_cancel_right]

variable {G B : Type} [Group G] [Group B] {e : Extension G B}
  (s : Section e) (V : G →* U) (χ : B → B → Bit)

/-- The actual left even endpoint for the interval between x and y. -/
def left (x : Address) (g h k : B) : U :=
  parityPower (majoranaTwist V x (lift s g)) (χ h k)

/-- The phase from reducing the sum of integer exponents modulo two. -/
def carry (g h k : B) : Phase :=
  crossingSign (χ g h) (χ (g*h) k) * (crossingSign (χ h k) (χ g (h*k)))⁻¹

/-- The complementary right endpoint, including the entire carry. -/
def right (y : Address) (g h k : B) : U :=
  parityPower (majoranaTwist V y (lift s g)) (χ h k) * phase (carry χ g h k)

variable {V χ} {x y z w : Address}

theorem even_left (h : SpinTwist V x z) (g a b : B) :
    LocalEven (∅,{z}) (left s V χ x g a b) := power_local (h _) _

theorem even_right (h : SpinTwist V y w) (g a b : B) :
    LocalEven (∅,{w}) (right s V χ y g a b) :=
  (power_local (h _) _).mul (phase_local _ _)

theorem associator (hx : SpinTwist V x z) (hy : SpinTwist V y w)
    (hd : z ≠ w) (hne : x ≠ y) (hχ : Closed χ) (g h k : B) :
    gamma (V ∘ lift s) (cord χ x y) g h k =
      left s V χ x g h k * right s V χ y g h k := by
  simp only [gamma,cord,Function.comp_apply,power_act,hy.rotate]
  exact quotient_sign (pair_square hne) (hx.square _) (hy.square _) (hx.other hy hd _ _)
    (hχ g h k)

end Onsiteability.OddEndpoint
