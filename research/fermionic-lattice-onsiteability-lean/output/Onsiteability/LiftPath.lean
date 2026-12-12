import Onsiteability.GaugeRatio

/-!
# A change of lifts on the interval

Equations (11) and (12) of the comparison argument. The one-cochain b
is the interval operator, not the full boundary change. Its left part
is supplied separately. No commutations are used in these identities.
-/

namespace Onsiteability.Pentagon

variable {A B : Type} [Group A] [Group B]
  (D : B → A) (O : B → B → A) (γ : B → B → B → A) (b u : B → A)

def lifts (g : B) := b g * D g
def prefixOp (g h : B) := b g * act (D g) (b h)
def lifted (g h : B) := prefixOp D b g h * O g h * (b (g*h))⁻¹
def liftedLeft (g h k : B) := act (prefixOp D b g h) (edge D O γ g h k (u k))

theorem lifts_F (g h : B) :
    F (lifts D b) (lifted D O b) g h = prefixOp D b g h * F D O g h := by
  unfold F lifted lifts
  group

omit [Group B] in
theorem lifts_H (g h : B) : H (lifts D b) g h = prefixOp D b g h * H D g h := by
  unfold H prefixOp lifts act
  group

theorem lifted_gamma (g h k : B) :
    gamma (lifts D b) (lifted D O b) g h k =
      act (prefixOp D b g h) (edge D O (gamma D O) g h k (b k)) := by
  unfold gamma lifted lifts prefixOp edge F H act
  rw [mul_assoc g]
  group

theorem lifted_edge (g h k : B) (z : A) :
    edge (lifts D b) (lifted D O b) (liftedLeft D O γ b u) g h k z =
      act (prefixOp D b g h) (edge D O γ g h k (z*u k)) := by
  rw [edge,lifts_F,lifts_H,liftedLeft,edge_product,
    ← act_act (prefixOp D b g h) (F D O g h),← act_act (prefixOp D b g h) (H D g h),
    act_mul (prefixOp D b g h),act_mul (prefixOp D b g h),act_inv]

theorem middle_prefix (g h k : B) :
    act (lifts D b g) (lifted D O b h k) * prefixOp D b g (h*k) =
      prefixOp D b g h * act (H D g h) (b k) * act (D g) (O h k) := by
  unfold lifts lifted prefixOp H act
  group

theorem first_prefix (g h k : B) :
    lifted D O b g h * prefixOp D b (g*h) k =
      prefixOp D b g h * act (F D O g h) (b k) * O g h := by
  unfold lifted prefixOp F act
  group

omit [Group B] in
theorem last_prefix (g h k : B) :
    lifts D b g * prefixOp D b h k =
      prefixOp D b g h * act (H D g h) (b k) * D g := by
  unfold lifts prefixOp H act
  group

end Onsiteability.Pentagon
