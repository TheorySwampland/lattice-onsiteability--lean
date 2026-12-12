import Onsiteability.OddAssociator
import Onsiteability.OddDiscrepancy

/-!
# The non-split four-phase of a pair of odd endpoints

Comparison (4)–(6). We use equation (57) literally, with its nested
conjugations and the discrepancy of the same factorization. The two
signs arise in different parts of that equation.
-/

noncomputable section
namespace Onsiteability.OddEndpoint

theorem numerator_step {a b c : U} (ha : a*a = 1) (hc : Commute a c)
    {i j k l t : Bit} (hi : i*j = k*l) (hb : b*a = phase (bitSign t)*c) :
    parityPower a i * parityPower a j * parityPower b k =
      phase (crossingSign t k) * parityPower c k * parityPower a l := by
  have hh := congrArg (fun u ↦ parityPower u k) hb
  change parityPower (b*a) k = parityPower (phase (bitSign t)*c) k at hh
  rw [power_pair,power_pair,power_sign] at hh
  apply mul_right_cancel (b := parityPower a k)
  rw [mul_assoc _ (parityPower b k),hh,power_add ha,hi,
    ((phase_central _ _).symm.mul_right (power_comm hc (k*l) k)).eq,
    mul_assoc _ (parityPower a l),power_add ha,mul_comm k l]

theorem sign_quotient (u v t : Bit) (a b : U) :
    phase (crossingSign t v) * a * b * (a * phase (crossingSign u v) * b)⁻¹ =
      phase (crossingSign u v * crossingSign t v) := by
  apply mul_right_cancel (b := a * phase (crossingSign u v) * b)
  rw [inv_mul_cancel_right, (phase_central _ a).symm.eq,
    ← mul_assoc,← mul_assoc,← map_mul, mul_comm (crossingSign u v) (crossingSign t v),
    mul_assoc (crossingSign t v),crossing_sq,mul_one]

variable {G B : Type} [Group G] [Group B] {e : Extension G B}
  (s : Section e) {V : G →* U} {R : Region} {x m y z t w : Address}

theorem rotated_fixes (hx : SpinTwist V x z) (hy : SpinTwist V y w) (hd : z ≠ w)
    (g k : G) (i j : Bit) :
    act (act (V g) (parityPower (pairGate x y) i)) (parityPower (majoranaTwist V x k) j) =
      parityPower (majoranaTwist V x k) j := by
  rw [power_act (V g),hy.rotate]
  exact power_fix (((hx.self _ _).mul_left (hx.other hy hd _ _).symm).mul_left
    (hx.pair k _ _).symm) i j

variable {χ : B → B → Bit}

theorem top (he : Central e) (hv : Onsite e R V)
    (hx : SpinTwist V x z) (hy : SpinTwist V y w) (hd : z ≠ w)
    (ix : x ∈ R.1) (hχ : Closed χ) (g h k l : B) :
    numerator (V ∘ lift s) (cord χ x y) (left s V χ x) g h k l =
      phase (crossingSign (omega s g h) (χ k l)) *
        left s V χ x (g*h) k l * left s V χ x g h (k*l) := by
  simp only [numerator,cord,left,Function.comp_apply]
  rw [rotated_fixes hx hy hd,power_act]
  exact numerator_step (hx.square _) (hx.self _ _) (hχ h k l) (twist_lift s he hv ix g h)

theorem bottom (he : Central e) (hv : Onsite e R V)
    (hx : SpinTwist V x z) (hy : SpinTwist V y w) (hm : SpinTwist V m t) (hd : z ≠ w)
    (ix : x ∈ R.1) (im : m ∈ R.1) (hxy : x ≠ y) (hxm : x ≠ m) (hym : y ≠ m)
    (g h k l : B) :
    denominator (V ∘ lift s) (cord χ x y) (cord χ x m) (left s V χ x) g h k l =
      left s V χ x (g*h) k l * phase (crossingSign (χ g h) (χ k l)) *
        left s V χ x g h (k*l) := by
  rw [denominator,discrepancy s χ he hv hx hm ix im hxy hxm hym]
  simp only [cord,left,Function.comp_apply]
  rw [power_fix (hx.pair _ _ _).symm,← map_mul V,rotated_fixes hx hy hd]

/-- Multiplicative form of (χ ∪ χ + ω ∪ χ)/2 in the circle. -/
def correction (χ : B → B → Bit) (g h k l : B) : Phase :=
  crossingSign (χ g h) (χ k l) * crossingSign (omega s g h) (χ k l)

/-- The complete scalar, including the kernel term of a nonsplit extension. -/
theorem four (he : Central e) (hv : Onsite e R V)
    (hx : SpinTwist V x z) (hy : SpinTwist V y w) (hm : SpinTwist V m t) (hd : z ≠ w)
    (ix : x ∈ R.1) (im : m ∈ R.1) (hxy : x ≠ y) (hxm : x ≠ m) (hym : y ≠ m)
    (hχ : Closed χ) (g h k l : B) :
    nu (V ∘ lift s) (cord χ x y) (cord χ x m) (left s V χ x) g h k l =
      phase (correction s χ g h k l) := by
  rw [nu,top s he hv hx hy hd ix hχ,bottom s he hv hx hy hm hd ix im hxy hxm hym]
  exact sign_quotient _ _ _ _ _

end Onsiteability.OddEndpoint
